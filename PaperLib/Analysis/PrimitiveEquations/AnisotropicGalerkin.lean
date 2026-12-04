module

public import PaperLib.Analysis.PrimitiveEquations.AnisotropicLeray
public import PaperLib.Analysis.PDE.PeriodicLoomis
public import PaperLib.Analysis.PrimitiveEquations.PeriodicPEEnergy
public import PaperLib.Analysis.PrimitiveEquations.PeriodicPEModal
public import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Spectral Galerkin Approximation for the 3D $\varepsilon$-Anisotropic Navier–Stokes System

This module establishes the finite-support $H^2 \times H^1 \to H^1$ spectral convection product
bound and the clamped finite-dimensional Galerkin ODE for the parity-symmetric periodic 3D
$\varepsilon$-anisotropic Navier–Stokes system under purely vertical Coriolis rotation
($\alpha = \beta = 0$).

## Main sections

1. **Product $H^2 \times H^1 \to H^1$ spectral convection bound**: using the Loomis–Whitney
   $H^1 \hookrightarrow L^6$ inequality (`integral_periodicBox_pow_six_le_h1`) and Parseval on
   finitely supported Hermitian sequences, gives an $H^2$-closed convective bound with no $H^3$
   dissipation on the right-hand side (`convect3DCoeff_h1_bound_h2_h2`).
2. **Clamped 3D $\varepsilon$-anisotropic Galerkin ODE**: `AnisoState`, `anisoGalerkinField`,
   Lipschitz continuity (`exists_lipschitz_anisoGalerkinField`), and exact invariance of Hermitian,
   even/odd vertical parity, and 3D divergence-free subspaces (`anisoGalerkinSol_symmetries`).
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set Topology PaperLib.Analysis.PDE
open PaperLib.Analysis.PDE.PrimitiveEquations
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Product $H^2 \times H^1 \to H^1$ spectral bound for finitely supported Hermitian modes -/

section FiniteSupportH1Product

private lemma modeBox_add_mem {N : ℕ} {m n : Mode3}
    (hm : m ∈ modeBox N) (hn : n ∈ modeBox N) : m + n ∈ modeBox (2 * N) := by
  rw [mem_modeBox_iff] at hm hn ⊢
  intro j
  have h1 := hm j
  have h2 := hn j
  have hadd : (m + n) j = m j + n j := rfl
  have h3 : |(m + n) j| ≤ |m j| + |n j| := by rw [hadd]; exact abs_add_le (m j) (n j)
  have h4 : ((2 * N : ℕ) : ℤ) = (N : ℤ) + (N : ℤ) := by push_cast; ring
  omega

/-- Convolution of two sequences supported in `modeBox N` vanishes outside `modeBox (2 * N)`. -/
theorem fourierConv_eq_zero_of_not_mem_two {N : ℕ} {f g : Mode3 → ℂ}
    (hf : ∀ k, k ∉ modeBox N → f k = 0) (hg : ∀ k, k ∉ modeBox N → g k = 0)
    {k : Mode3} (hk : k ∉ modeBox (2 * N)) : fourierConv f g k = 0 := by
  rw [fourierConv_def]
  have hzero : ∀ m : Mode3, f m * g (k - m) = 0 := fun m ↦ by
    by_cases hm : m ∈ modeBox N
    · by_cases hkm : k - m ∈ modeBox N
      · exfalso
        have hadd := modeBox_add_mem hm hkm
        rw [add_sub_cancel] at hadd
        exact hk hadd
      · simp [hg (k - m) hkm]
    · simp [hf m hm]
  simp [hzero]

/-- Any sequence supported in `modeBox N` is weighted-$H^s$ square-summable for every `s`. -/
theorem summable_modeWeight_of_finSupport {L₁ L₂ h : ℝ} {N : ℕ} (s : ℕ) {a : Mode3 → ℂ}
    (ha : ∀ k, k ∉ modeBox N → a k = 0) :
    Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h s k * ‖a k‖ ^ 2 :=
  summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [ha k hk]

private lemma integral_periodicBox_fourierEval_pow_four_le {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {N : ℕ} {a : Mode3 → ℂ}
    (ha_supp : ∀ k, k ∉ modeBox N → a k = 0)
    (ha_herm : ∀ k, a (-k) = starRingEnd ℂ (a k)) :
    ∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h a x ^ 4 ≤
      Real.sqrt (loomisSixConst L₁ L₂ h) * boxVolume L₁ L₂ h ^ 2 *
        (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖a k‖ ^ 2) ^ 2 := by
  have ha2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a k‖ ^ 2 :=
    summable_modeWeight_of_finSupport 2 ha_supp
  have hda2 : ∀ j : Fin 3, Summable fun k ↦
      modeWeight L₁ L₂ h 2 k * ‖fourierDerivCoeff L₁ L₂ h j a k‖ ^ 2 := fun j ↦
    summable_modeWeight_of_finSupport 2 fun k hk ↦ by rw [fourierDerivCoeff_def, ha_supp k hk]; simp
  have hda_herm : ∀ j : Fin 3, ∀ k,
      fourierDerivCoeff L₁ L₂ h j a (-k) = starRingEnd ℂ (fourierDerivCoeff L₁ L₂ h j a k) :=
    fun j ↦ fourierDerivCoeff_herm j ha_herm
  have ha_l1 : Summable fun k ↦ ‖a k‖ := summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh ha2
  have hda_l1 : ∀ j : Fin 3, Summable fun k ↦ ‖fourierDerivCoeff L₁ L₂ h j a k‖ := fun j ↦
    summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (hda2 j)
  have hcont_a : Continuous (fourierEval L₁ L₂ h a) := continuous_fourierEval ha_l1
  have hcont_da : ∀ j : Fin 3, Continuous (fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h j a)) :=
    fun j ↦ continuous_fourierEval (hda_l1 j)
  have hderiv : ∀ (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      HasDerivAt (fun s ↦ fourierEval L₁ L₂ h a (replaceCoord x j s))
        (fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h j a) (replaceCoord x j t)) t :=
    fun j x t ↦ hasDerivAt_fourierEval_axis j ha_l1 (hda_l1 j) x t
  have h6 := integral_periodicBox_pow_six_le_h1 hL₁ hL₂ hh hcont_a
    (hcont_da 0) (hcont_da 1) (hcont_da 2) (hderiv 0) (hderiv 1) (hderiv 2)
  have hp_a := setIntegral_periodicBox_fourierEval_sq hL₁ hL₂ hh ha_herm ha2
  have hp_d : ∀ j : Fin 3,
      ∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h j a) x ^ 2 =
        boxVolume L₁ L₂ h * ∑' k : Mode3, modeFreq L₁ L₂ h k j ^ 2 * ‖a k‖ ^ 2 := fun j ↦ by
    rw [setIntegral_periodicBox_fourierEval_sq hL₁ hL₂ hh (hda_herm j) (hda2 j)]
    congr 1; refine tsum_congr fun k ↦ ?_
    rw [norm_fourierDerivCoeff, mul_pow, sq_abs]
  have hsum_h1 : (∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h a x ^ 2) +
      (∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h 0 a) x ^ 2) +
      (∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h 1 a) x ^ 2) +
      (∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h 2 a) x ^ 2) =
      boxVolume L₁ L₂ h * ∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖a k‖ ^ 2 := by
    rw [hp_a, hp_d 0, hp_d 1, hp_d 2]
    have hs0 : Summable fun k ↦ ‖a k‖ ^ 2 :=
      summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [ha_supp k hk]
    have hsf : ∀ j : Fin 3, Summable fun k ↦ modeFreq L₁ L₂ h k j ^ 2 * ‖a k‖ ^ 2 := fun j ↦
      summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [ha_supp k hk]
    rw [← mul_add, ← mul_add, ← mul_add, ← hs0.tsum_add (hsf 0),
      ← (hs0.add (hsf 0)).tsum_add (hsf 1),
      ← ((hs0.add (hsf 0)).add (hsf 1)).tsum_add (hsf 2)]
    congr 1; refine tsum_congr fun k ↦ ?_
    rw [modeWeight_def, pow_one, modeFreqSq_def, Fin.sum_univ_three]; ring
  rw [hsum_h1] at h6
  have h2_le : ∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h a x ^ 2 ≤
      boxVolume L₁ L₂ h * ∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖a k‖ ^ 2 := by
    rw [hp_a]
    refine mul_le_mul_of_nonneg_left ?_ (boxVolume_pos hL₁ hL₂ hh).le
    have hs0 : Summable fun k ↦ ‖a k‖ ^ 2 :=
      summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [ha_supp k hk]
    exact hs0.tsum_le_tsum (fun k ↦ by
      have hge : 1 ≤ modeWeight L₁ L₂ h 1 k := by
        rw [modeWeight_def, pow_one]; linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]
      nlinarith [sq_nonneg ‖a k‖]) (summable_modeWeight_of_finSupport 1 ha_supp)
  have h4 := sq_integral_pow_four_le (μ := volume.restrict (periodicBox L₁ L₂ h))
    (integrableOn_periodicBox_of_continuous (hcont_a.pow 2))
    (integrableOn_periodicBox_of_continuous (hcont_a.pow 4))
    (integrableOn_periodicBox_of_continuous (hcont_a.pow 6))
  set E1 : ℝ := ∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖a k‖ ^ 2
  set V : ℝ := boxVolume L₁ L₂ h
  set K : ℝ := loomisSixConst L₁ L₂ h
  have hE1_nn : 0 ≤ E1 := tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _)
  have hV_nn : 0 ≤ V := (boxVolume_pos hL₁ hL₂ hh).le
  have hK_nn : 0 ≤ K := loomisSixConst_nonneg L₁ L₂ h
  have hI4_nn : 0 ≤ ∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h a x ^ 4 :=
    integral_nonneg fun _ ↦ by positivity
  have hsq_le : (∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h a x ^ 4) ^ 2 ≤
      (Real.sqrt K * V ^ 2 * E1 ^ 2) ^ 2 := by
    have hmul : (∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h a x ^ 2) *
        (∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h a x ^ 6) ≤
        (V * E1) * (K * (V * E1) ^ 3) :=
      mul_le_mul h2_le h6 (integral_nonneg fun _ ↦ by positivity) (mul_nonneg hV_nn hE1_nn)
    calc (∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h a x ^ 4) ^ 2
        ≤ (V * E1) * (K * (V * E1) ^ 3) := h4.trans hmul
      _ = K * V ^ 4 * E1 ^ 4 := by ring
      _ = (Real.sqrt K * V ^ 2 * E1 ^ 2) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hK_nn]; ring
  nlinarith [show 0 ≤ Real.sqrt K * V ^ 2 * E1 ^ 2 by positivity]

/-- Constant in the $H^2 \times H^1 \to H^1$ product convolution bound on finitely supported
Hermitian modes. -/
def h1ProdConst (L₁ L₂ h : ℝ) : ℝ :=
  2 * sobolevConst L₁ L₂ h + 2 * Real.sqrt (loomisSixConst L₁ L₂ h) * boxVolume L₁ L₂ h

@[simp] theorem h1ProdConst_def (L₁ L₂ h : ℝ) :
    h1ProdConst L₁ L₂ h =
      2 * sobolevConst L₁ L₂ h +
        2 * Real.sqrt (loomisSixConst L₁ L₂ h) * boxVolume L₁ L₂ h := rfl

theorem h1ProdConst_nonneg {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) :
    0 ≤ h1ProdConst L₁ L₂ h := by
  rw [h1ProdConst_def]
  have hS := sobolevConst_nonneg L₁ L₂ h
  have hV := (boxVolume_pos hL₁ hL₂ hh).le
  positivity

/-- $H^2 \times H^1 \to H^1$ product convolution bound for finitely supported Hermitian sequences
(using `integral_periodicBox_pow_six_le_h1`, requiring no $H^3$ dissipation). -/
theorem fourierConv_h1_bound_h2_h1 {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {N : ℕ} {f g : Mode3 → ℂ}
    (hf_supp : ∀ k, k ∉ modeBox N → f k = 0) (hg_supp : ∀ k, k ∉ modeBox N → g k = 0)
    (hf_herm : ∀ k, f (-k) = starRingEnd ℂ (f k))
    (hg_herm : ∀ k, g (-k) = starRingEnd ℂ (g k)) :
    (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖fourierConv f g k‖ ^ 2) ≤
      h1ProdConst L₁ L₂ h *
        (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2) *
        (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖g k‖ ^ 2) := by
  have hfg_supp : ∀ k, k ∉ modeBox (2 * N) → fourierConv f g k = 0 :=
    fun _ hk ↦ fourierConv_eq_zero_of_not_mem_two hf_supp hg_supp hk
  have hf2 := summable_modeWeight_of_finSupport (L₁ := L₁) (L₂ := L₂) (h := h) 2 hf_supp
  have hfl1 := summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh hf2
  have hgl1 : Summable fun k ↦ ‖g k‖ :=
    summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [hg_supp k hk]
  have hg0 : Summable fun k ↦ ‖g k‖ ^ 2 :=
    summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [hg_supp k hk]
  have hfg0 : Summable fun k ↦ ‖fourierConv f g k‖ ^ 2 :=
    summable_of_ne_finset_zero (s := modeBox (2 * N)) fun k hk ↦ by simp [hfg_supp k hk]
  have hfg_d : ∀ r : Fin 3, Summable fun k ↦
      ‖fourierDerivCoeff L₁ L₂ h r (fourierConv f g) k‖ ^ 2 := fun r ↦
    summable_of_ne_finset_zero (s := modeBox (2 * N)) fun k hk ↦ by
      simp [fourierDerivCoeff_def, hfg_supp k hk]
  have hsplit : (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖fourierConv f g k‖ ^ 2) =
      (∑' k : Mode3, ‖fourierConv f g k‖ ^ 2) +
        ∑ r : Fin 3, ∑' k : Mode3, ‖fourierDerivCoeff L₁ L₂ h r (fourierConv f g) k‖ ^ 2 := by
    rw [Fin.sum_univ_three, ← (hfg_d 0).tsum_add (hfg_d 1),
      ← ((hfg_d 0).add (hfg_d 1)).tsum_add (hfg_d 2),
      ← hfg0.tsum_add (((hfg_d 0).add (hfg_d 1)).add (hfg_d 2))]
    refine tsum_congr fun k ↦ ?_
    simp only [modeWeight_def, pow_one, modeFreqSq_def, Fin.sum_univ_three,
      norm_fourierDerivCoeff, mul_pow, sq_abs]
    ring
  have hl2_fg : (∑' k : Mode3, ‖fourierConv f g k‖ ^ 2) ≤
      sobolevConst L₁ L₂ h * (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2) *
        (∑' k : Mode3, ‖g k‖ ^ 2) := by
    have h1 := (summable_and_tsum_sq_fourierConv_l1_l2 hfl1 hg0).2.2
    have h2 := tsum_norm_sq_le_sobolevConst_mul hL₁ hL₂ hh hf2
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (tsum_nonneg fun _ ↦ sq_nonneg _))
  have hdg_bound : ∀ r : Fin 3,
      (∑' k : Mode3, ‖fourierConv f (fourierDerivCoeff L₁ L₂ h r g) k‖ ^ 2) ≤
        sobolevConst L₁ L₂ h * (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2) *
          (∑' k : Mode3, modeFreq L₁ L₂ h k r ^ 2 * ‖g k‖ ^ 2) := fun r ↦ by
    have hdg0 : Summable fun k ↦ ‖fourierDerivCoeff L₁ L₂ h r g k‖ ^ 2 :=
      summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by
        simp [fourierDerivCoeff_def, hg_supp k hk]
    have h1 := (summable_and_tsum_sq_fourierConv_l1_l2 hfl1 hdg0).2.2
    have h2 := tsum_norm_sq_le_sobolevConst_mul hL₁ hL₂ hh hf2
    have heq : (∑' k : Mode3, ‖fourierDerivCoeff L₁ L₂ h r g k‖ ^ 2) =
        ∑' k : Mode3, modeFreq L₁ L₂ h k r ^ 2 * ‖g k‖ ^ 2 :=
      tsum_congr fun k ↦ by rw [norm_fourierDerivCoeff, mul_pow, sq_abs]
    rw [heq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (tsum_nonneg fun _ ↦ by positivity))
  have hdf_bound : ∀ r : Fin 3,
      (∑' k : Mode3, ‖fourierConv (fourierDerivCoeff L₁ L₂ h r f) g k‖ ^ 2) ≤
        Real.sqrt (loomisSixConst L₁ L₂ h) * boxVolume L₁ L₂ h *
          (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * modeFreq L₁ L₂ h k r ^ 2 * ‖f k‖ ^ 2) *
          (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖g k‖ ^ 2) := fun r ↦ by
    let df := fourierDerivCoeff L₁ L₂ h r f
    have hdf_supp : ∀ k, k ∉ modeBox N → df k = 0 := fun k hk ↦ by
      simp [df, fourierDerivCoeff_def, hf_supp k hk]
    have hdf_herm : ∀ k, df (-k) = starRingEnd ℂ (df k) := fourierDerivCoeff_herm r hf_herm
    have hconv_supp : ∀ k, k ∉ modeBox (2 * N) → fourierConv df g k = 0 :=
      fun _ hk ↦ fourierConv_eq_zero_of_not_mem_two hdf_supp hg_supp hk
    have hconv_herm : ∀ k, fourierConv df g (-k) = starRingEnd ℂ (fourierConv df g k) := fun k ↦ by
      have h1 := fourierConv_conj_neg df g k
      have h2 : (fun m ↦ starRingEnd ℂ (df (-m))) = df := funext fun m ↦ by
        rw [hdf_herm, RingHomCompTriple.comp_apply, RingHom.id_apply]
      have h3 : (fun m ↦ starRingEnd ℂ (g (-m))) = g := funext fun m ↦ by
        rw [hg_herm, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [h2, h3] at h1
      have h4 := congrArg (starRingEnd ℂ) h1
      simpa using h4.symm
    have hparseval := setIntegral_periodicBox_fourierEval_sq hL₁ hL₂ hh hconv_herm
      (summable_modeWeight_of_finSupport 2 hconv_supp)
    have hfl1_df := summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
      (summable_modeWeight_of_finSupport 2 hdf_supp)
    have hmul_eq : (fun x ↦ fourierEval L₁ L₂ h (fourierConv df g) x ^ 2) =
        fun x ↦ fourierEval L₁ L₂ h df x ^ 2 * fourierEval L₁ L₂ h g x ^ 2 := funext fun x ↦ by
      rw [← fourierEval_mul hdf_herm hg_herm hfl1_df hgl1 x, mul_pow]
    rw [hmul_eq] at hparseval
    have hcs := sq_integral_mul_le (μ := volume.restrict (periodicBox L₁ L₂ h))
      (f := fun x ↦ fourierEval L₁ L₂ h df x ^ 2) (g := fun x ↦ fourierEval L₁ L₂ h g x ^ 2)
      (integrableOn_periodicBox_of_continuous (((continuous_fourierEval hfl1_df).pow 2).pow 2))
      (integrableOn_periodicBox_of_continuous (((continuous_fourierEval hgl1).pow 2).pow 2))
      (integrableOn_periodicBox_of_continuous
        (((continuous_fourierEval hfl1_df).pow 2).mul ((continuous_fourierEval hgl1).pow 2)))
    have h4df := integral_periodicBox_fourierEval_pow_four_le hL₁ hL₂ hh hdf_supp hdf_herm
    have h4g := integral_periodicBox_fourierEval_pow_four_le hL₁ hL₂ hh hg_supp hg_herm
    have hpow4 : ∀ (φ : EuclideanSpace ℝ (Fin 3) → ℝ),
        (fun x ↦ (φ x ^ 2) ^ 2) = fun x ↦ φ x ^ 4 := fun φ ↦ funext fun x ↦ by ring
    rw [hpow4, hpow4] at hcs
    set V := boxVolume L₁ L₂ h
    set K := loomisSixConst L₁ L₂ h
    set Adf := ∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖df k‖ ^ 2
    set Ag := ∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖g k‖ ^ 2
    have hV_pos : 0 < V := boxVolume_pos hL₁ hL₂ hh
    have hAdf_nn : 0 ≤ Adf := tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _)
    have hAg_nn : 0 ≤ Ag := tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _)
    have hI_nn : 0 ≤ ∫ x in periodicBox L₁ L₂ h,
        fourierEval L₁ L₂ h df x ^ 2 * fourierEval L₁ L₂ h g x ^ 2 :=
      integral_nonneg fun _ ↦ by positivity
    have hsq_le : (∫ x in periodicBox L₁ L₂ h,
          fourierEval L₁ L₂ h df x ^ 2 * fourierEval L₁ L₂ h g x ^ 2) ^ 2 ≤
        (Real.sqrt K * V ^ 2 * Adf * Ag) ^ 2 := by
      calc _ ≤ (Real.sqrt K * V ^ 2 * Adf ^ 2) * (Real.sqrt K * V ^ 2 * Ag ^ 2) :=
            hcs.trans (mul_le_mul h4df h4g (integral_nonneg fun _ ↦ by positivity) (by positivity))
        _ = (Real.sqrt K * V ^ 2 * Adf * Ag) ^ 2 := by ring
    have hI_le : ∫ x in periodicBox L₁ L₂ h,
          fourierEval L₁ L₂ h df x ^ 2 * fourierEval L₁ L₂ h g x ^ 2 ≤
        Real.sqrt K * V ^ 2 * Adf * Ag := by
      nlinarith [show 0 ≤ Real.sqrt K * V ^ 2 * Adf * Ag by positivity]
    rw [hparseval] at hI_le
    have hdiv : (∑' k : Mode3, ‖fourierConv df g k‖ ^ 2) ≤ Real.sqrt K * V * Adf * Ag := by
      nlinarith
    have hAdf_eq : Adf = ∑' k : Mode3, modeWeight L₁ L₂ h 1 k * modeFreq L₁ L₂ h k r ^ 2 *
        ‖f k‖ ^ 2 := tsum_congr fun k ↦ by
      dsimp only [df]; rw [norm_fourierDerivCoeff, mul_pow, sq_abs]; ring
    rwa [hAdf_eq] at hdiv
  have hr_bound : ∀ r : Fin 3,
      (∑' k : Mode3, ‖fourierDerivCoeff L₁ L₂ h r (fourierConv f g) k‖ ^ 2) ≤
        2 * (∑' k : Mode3, ‖fourierConv (fourierDerivCoeff L₁ L₂ h r f) g k‖ ^ 2) +
          2 * (∑' k : Mode3, ‖fourierConv f (fourierDerivCoeff L₁ L₂ h r g) k‖ ^ 2) := fun r ↦ by
    have hdf_s : ∀ m, m ∉ modeBox N → fourierDerivCoeff L₁ L₂ h r f m = 0 := fun m hm ↦ by
      rw [fourierDerivCoeff_def, hf_supp m hm, mul_zero]
    have hdg_s : ∀ m, m ∉ modeBox N → fourierDerivCoeff L₁ L₂ h r g m = 0 := fun m hm ↦ by
      rw [fourierDerivCoeff_def, hg_supp m hm, mul_zero]
    have hsA : Summable fun k ↦ ‖fourierConv (fourierDerivCoeff L₁ L₂ h r f) g k‖ ^ 2 :=
      summable_of_ne_finset_zero (s := modeBox (2 * N)) fun k hk ↦ by
        rw [fourierConv_eq_zero_of_not_mem_two hdf_s hg_supp hk]; simp
    have hsB : Summable fun k ↦ ‖fourierConv f (fourierDerivCoeff L₁ L₂ h r g) k‖ ^ 2 :=
      summable_of_ne_finset_zero (s := modeBox (2 * N)) fun k hk ↦ by
        rw [fourierConv_eq_zero_of_not_mem_two hf_supp hdg_s hk]; simp
    have hdfl1 : Summable fun k ↦ ‖fourierDerivCoeff L₁ L₂ h r f k‖ :=
      summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [hdf_s k hk]
    have hdgl1 : Summable fun k ↦ ‖fourierDerivCoeff L₁ L₂ h r g k‖ :=
      summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [hdg_s k hk]
    have hpt : ∀ k, ‖fourierDerivCoeff L₁ L₂ h r (fourierConv f g) k‖ ^ 2 ≤
        2 * ‖fourierConv (fourierDerivCoeff L₁ L₂ h r f) g k‖ ^ 2 +
          2 * ‖fourierConv f (fourierDerivCoeff L₁ L₂ h r g) k‖ ^ 2 := fun k ↦ by
      rw [fourierDerivCoeff_fourierConv r hfl1 hgl1 hdfl1 hdgl1 k]
      have hle := norm_add_le (fourierConv (fourierDerivCoeff L₁ L₂ h r f) g k)
        (fourierConv f (fourierDerivCoeff L₁ L₂ h r g) k)
      nlinarith [sq_nonneg (‖fourierConv (fourierDerivCoeff L₁ L₂ h r f) g k‖ -
        ‖fourierConv f (fourierDerivCoeff L₁ L₂ h r g) k‖),
        norm_nonneg (fourierConv (fourierDerivCoeff L₁ L₂ h r f) g k +
          fourierConv f (fourierDerivCoeff L₁ L₂ h r g) k)]
    have hdom := (hsA.mul_left 2).add (hsB.mul_left 2)
    have hle := (hfg_d r).tsum_le_tsum hpt hdom
    rwa [(hsA.mul_left 2).tsum_add (hsB.mul_left 2), tsum_mul_left, tsum_mul_left] at hle
  have hsum_df : (∑ r : Fin 3, ∑' k : Mode3,
        modeWeight L₁ L₂ h 1 k * modeFreq L₁ L₂ h k r ^ 2 * ‖f k‖ ^ 2) ≤
      ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2 := by
    have hsr : ∀ r : Fin 3, Summable fun k ↦
        modeWeight L₁ L₂ h 1 k * modeFreq L₁ L₂ h k r ^ 2 * ‖f k‖ ^ 2 := fun r ↦
      summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [hf_supp k hk]
    rw [Fin.sum_univ_three, ← (hsr 0).tsum_add (hsr 1),
      ← ((hsr 0).add (hsr 1)).tsum_add (hsr 2)]
    refine (((hsr 0).add (hsr 1)).add (hsr 2)).tsum_le_tsum (fun k ↦ ?_) hf2
    have hrew : modeWeight L₁ L₂ h 1 k * modeFreq L₁ L₂ h k 0 ^ 2 * ‖f k‖ ^ 2 +
        modeWeight L₁ L₂ h 1 k * modeFreq L₁ L₂ h k 1 ^ 2 * ‖f k‖ ^ 2 +
        modeWeight L₁ L₂ h 1 k * modeFreq L₁ L₂ h k 2 ^ 2 * ‖f k‖ ^ 2 =
        modeWeight L₁ L₂ h 1 k * modeFreqSq L₁ L₂ h k * ‖f k‖ ^ 2 := by
      rw [modeFreqSq_def, Fin.sum_univ_three]; ring
    rw [hrew]
    have hle : modeWeight L₁ L₂ h 1 k * modeFreqSq L₁ L₂ h k ≤ modeWeight L₁ L₂ h 2 k := by
      simp only [modeWeight_def]; nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hsum_dg : (∑' k : Mode3, ‖g k‖ ^ 2) +
      (∑ r : Fin 3, ∑' k : Mode3, modeFreq L₁ L₂ h k r ^ 2 * ‖g k‖ ^ 2) =
      ∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖g k‖ ^ 2 := by
    have hsr : ∀ r : Fin 3, Summable fun k ↦ modeFreq L₁ L₂ h k r ^ 2 * ‖g k‖ ^ 2 := fun r ↦
      summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [hg_supp k hk]
    rw [Fin.sum_univ_three, ← (hsr 0).tsum_add (hsr 1),
      ← ((hsr 0).add (hsr 1)).tsum_add (hsr 2),
      ← hg0.tsum_add (((hsr 0).add (hsr 1)).add (hsr 2))]
    refine tsum_congr fun k ↦ ?_
    rw [modeWeight_def, pow_one, modeFreqSq_def, Fin.sum_univ_three]; ring
  have hS_nn := sobolevConst_nonneg L₁ L₂ h
  have hV_nn := (boxVolume_pos hL₁ hL₂ hh).le
  have hF2_nn : 0 ≤ ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2 :=
    tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)
  have hG1_nn : 0 ≤ ∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖g k‖ ^ 2 :=
    tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _)
  have hG0_nn : 0 ≤ ∑' k : Mode3, ‖g k‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  rw [hsplit, h1ProdConst_def]
  have hsum3 : (∑ r : Fin 3, ∑' k : Mode3,
      ‖fourierDerivCoeff L₁ L₂ h r (fourierConv f g) k‖ ^ 2) ≤
      2 * Real.sqrt (loomisSixConst L₁ L₂ h) * boxVolume L₁ L₂ h *
        (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2) *
        (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖g k‖ ^ 2) +
      2 * sobolevConst L₁ L₂ h * (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2) *
        (∑ r : Fin 3, ∑' k : Mode3, modeFreq L₁ L₂ h k r ^ 2 * ‖g k‖ ^ 2) := by
    have hA : (∑ r : Fin 3, ∑' k : Mode3,
          ‖fourierDerivCoeff L₁ L₂ h r (fourierConv f g) k‖ ^ 2) ≤
        2 * (∑ r : Fin 3, ∑' k : Mode3, ‖fourierConv (fourierDerivCoeff L₁ L₂ h r f) g k‖ ^ 2) +
        2 * (∑ r : Fin 3, ∑' k : Mode3, ‖fourierConv f (fourierDerivCoeff L₁ L₂ h r g) k‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun r _ ↦ hr_bound r
    have hB : (∑ r : Fin 3, ∑' k : Mode3, ‖fourierConv (fourierDerivCoeff L₁ L₂ h r f) g k‖ ^ 2) ≤
        Real.sqrt (loomisSixConst L₁ L₂ h) * boxVolume L₁ L₂ h *
          (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2) *
          (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖g k‖ ^ 2) := by
      calc _ ≤ ∑ r : Fin 3, Real.sqrt (loomisSixConst L₁ L₂ h) * boxVolume L₁ L₂ h *
                (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * modeFreq L₁ L₂ h k r ^ 2 * ‖f k‖ ^ 2) *
                (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖g k‖ ^ 2) :=
              Finset.sum_le_sum fun r _ ↦ hdf_bound r
        _ = Real.sqrt (loomisSixConst L₁ L₂ h) * boxVolume L₁ L₂ h *
              (∑ r : Fin 3, ∑' k : Mode3,
                modeWeight L₁ L₂ h 1 k * modeFreq L₁ L₂ h k r ^ 2 * ‖f k‖ ^ 2) *
              (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖g k‖ ^ 2) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_df (by positivity)) hG1_nn
    have hC : (∑ r : Fin 3, ∑' k : Mode3, ‖fourierConv f (fourierDerivCoeff L₁ L₂ h r g) k‖ ^ 2) ≤
        sobolevConst L₁ L₂ h * (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2) *
          (∑ r : Fin 3, ∑' k : Mode3, modeFreq L₁ L₂ h k r ^ 2 * ‖g k‖ ^ 2) := by
      calc _ ≤ ∑ r : Fin 3, sobolevConst L₁ L₂ h *
                (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2) *
                (∑' k : Mode3, modeFreq L₁ L₂ h k r ^ 2 * ‖g k‖ ^ 2) :=
              Finset.sum_le_sum fun r _ ↦ hdg_bound r
        _ = _ := by rw [← Finset.mul_sum]
    linarith only [hA, hB, hC]
  have hS_comb : sobolevConst L₁ L₂ h * (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2) *
      (∑' k : Mode3, ‖g k‖ ^ 2) +
      2 * sobolevConst L₁ L₂ h * (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2) *
        (∑ r : Fin 3, ∑' k : Mode3, modeFreq L₁ L₂ h k r ^ 2 * ‖g k‖ ^ 2) ≤
      2 * sobolevConst L₁ L₂ h * (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2) *
        (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖g k‖ ^ 2) := by
    have hnn := mul_nonneg (mul_nonneg hS_nn hF2_nn) hG0_nn
    rw [← hsum_dg]; linarith
  linarith only [hl2_fg, hsum3, hS_comb]

private lemma norm_add3_sq_le (z₀ z₁ z₂ : ℂ) :
    ‖z₀ + z₁ + z₂‖ ^ 2 ≤ 3 * (‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) := by
  have h1 : ‖z₀ + z₁ + z₂‖ ≤ ‖z₀‖ + ‖z₁‖ + ‖z₂‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖z₀‖ - ‖z₁‖), sq_nonneg (‖z₀‖ - ‖z₂‖), sq_nonneg (‖z₁‖ - ‖z₂‖)]

/-- $H^2$-closed $H^1$ convection bound on finitely supported Hermitian modes:
$\|(u \cdot \nabla) g\|_{H^1}^2 \le 3 C_{\mathrm{prod}} \|u\|_{H^2}^2 \|g\|_{H^2}^2$. -/
theorem convect3DCoeff_h1_bound_h2_h2 {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {N : ℕ} {uh : Fin 2 → Mode3 → ℂ} {u3 g : Mode3 → ℂ}
    (huh_supp : ∀ i k, k ∉ modeBox N → uh i k = 0) (hu3_supp : ∀ k, k ∉ modeBox N → u3 k = 0)
    (hg_supp : ∀ k, k ∉ modeBox N → g k = 0)
    (huh_herm : ∀ i k, uh i (-k) = starRingEnd ℂ (uh i k))
    (hu3_herm : ∀ k, u3 (-k) = starRingEnd ℂ (u3 k))
    (hg_herm : ∀ k, g (-k) = starRingEnd ℂ (g k)) :
    (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2) ≤
      3 * h1ProdConst L₁ L₂ h *
        ((∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖uh 0 k‖ ^ 2) +
          (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖uh 1 k‖ ^ 2) +
          (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖u3 k‖ ^ 2)) *
        (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2) := by
  have hdg_le : ∀ j : Fin 3,
      (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖fourierDerivCoeff L₁ L₂ h j g k‖ ^ 2) ≤
        ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2 := fun j ↦ by
    have hs1 : Summable fun k ↦ modeWeight L₁ L₂ h 1 k * ‖fourierDerivCoeff L₁ L₂ h j g k‖ ^ 2 :=
      summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by
        simp [fourierDerivCoeff_def, hg_supp k hk]
    refine hs1.tsum_le_tsum (fun k ↦ ?_) (summable_modeWeight_of_finSupport 2 hg_supp)
    rw [norm_fourierDerivCoeff, mul_pow, sq_abs]
    have hfq : modeFreq L₁ L₂ h k j ^ 2 ≤ modeFreqSq L₁ L₂ h k := by
      rw [modeFreqSq_def]; exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have hmw : modeWeight L₁ L₂ h 1 k * modeFreq L₁ L₂ h k j ^ 2 ≤ modeWeight L₁ L₂ h 2 k := by
      simp only [modeWeight_def]; nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]
    have hm := mul_le_mul_of_nonneg_right hmw (sq_nonneg ‖g k‖)
    ring_nf at hm ⊢; linarith only [hm]
  have hcomp : ∀ (f : Mode3 → ℂ) (j : Fin 3),
      (∀ k, k ∉ modeBox N → f k = 0) → (∀ k, f (-k) = starRingEnd ℂ (f k)) →
      Summable (fun k ↦ modeWeight L₁ L₂ h 1 k *
          ‖fourierConv f (fourierDerivCoeff L₁ L₂ h j g) k‖ ^ 2) ∧
        (∑' k : Mode3, modeWeight L₁ L₂ h 1 k *
          ‖fourierConv f (fourierDerivCoeff L₁ L₂ h j g) k‖ ^ 2) ≤
          h1ProdConst L₁ L₂ h * (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2) *
            (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2) := fun f j hfs hfh ↦ by
    have hd_supp : ∀ k, k ∉ modeBox N → fourierDerivCoeff L₁ L₂ h j g k = 0 := fun k hk ↦ by
      simp [fourierDerivCoeff_def, hg_supp k hk]
    have hconv_supp : ∀ k, k ∉ modeBox (2 * N) →
        fourierConv f (fourierDerivCoeff L₁ L₂ h j g) k = 0 :=
      fun _ hk ↦ fourierConv_eq_zero_of_not_mem_two hfs hd_supp hk
    refine ⟨summable_modeWeight_of_finSupport 1 hconv_supp, ?_⟩
    have h1 := fourierConv_h1_bound_h2_h1 hL₁ hL₂ hh hfs hd_supp hfh
      (fourierDerivCoeff_herm j hg_herm)
    exact h1.trans (mul_le_mul_of_nonneg_left (hdg_le j)
      (mul_nonneg (h1ProdConst_nonneg hL₁ hL₂ hh)
        (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))))
  have hb0 := hcomp (uh 0) 0 (huh_supp 0) (huh_herm 0)
  have hb1 := hcomp (uh 1) 1 (huh_supp 1) (huh_herm 1)
  have hb2 := hcomp u3 2 hu3_supp hu3_herm
  have hpt : ∀ k, modeWeight L₁ L₂ h 1 k * ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2 ≤
      3 * (modeWeight L₁ L₂ h 1 k * ‖fourierConv (uh 0) (fourierDerivCoeff L₁ L₂ h 0 g) k‖ ^ 2 +
        modeWeight L₁ L₂ h 1 k * ‖fourierConv (uh 1) (fourierDerivCoeff L₁ L₂ h 1 g) k‖ ^ 2 +
        modeWeight L₁ L₂ h 1 k * ‖fourierConv u3 (fourierDerivCoeff L₁ L₂ h 2 g) k‖ ^ 2) := by
    intro k; rw [convect3DCoeff_def]
    have h3 := norm_add3_sq_le
      (fourierConv (uh 0) (fourierDerivCoeff L₁ L₂ h 0 g) k)
      (fourierConv (uh 1) (fourierDerivCoeff L₁ L₂ h 1 g) k)
      (fourierConv u3 (fourierDerivCoeff L₁ L₂ h 2 g) k)
    linarith only [mul_le_mul_of_nonneg_left h3
      (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 1 k).le]
  have hdom := ((hb0.1.add hb1.1).add hb2.1).mul_left 3
  have hs := Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _))
    hpt hdom
  have hle := hs.tsum_le_tsum hpt hdom
  rw [tsum_mul_left, (hb0.1.add hb1.1).tsum_add hb2.1, hb0.1.tsum_add hb1.1] at hle
  linarith only [hle, hb0.2, hb1.2, hb2.2]

end FiniteSupportH1Product

/-! ### 2. Clamped finite-dimensional 3D $\varepsilon$-anisotropic Galerkin ODE and symmetries -/

section AnisoGalerkinODE

/-- Finite-dimensional spectral Galerkin state space for 3D velocity on `modeBox N`. -/
abbrev AnisoState (N : ℕ) := Fin 3 → ModeBoxSub N → ℂ

/-- Zero-padded embedding of an `AnisoState N` into `Fin 3 → Mode3 → ℂ`. -/
def anisoEmbed (N : ℕ) (x : AnisoState N) (i : Fin 3) : Mode3 → ℂ := embedBox N (x i)

/-- Restriction of a 3D Fourier velocity sequence to `AnisoState N`. -/
def anisoTrunc (N : ℕ) (a : Fin 3 → Mode3 → ℂ) : AnisoState N := fun i ↦ truncBox N (a i)

@[simp] theorem anisoEmbed_apply_of_mem {N : ℕ} (x : AnisoState N) (i : Fin 3) {k : Mode3}
    (hk : k ∈ modeBox N) : anisoEmbed N x i k = x i ⟨k, hk⟩ :=
  embedBox_apply_of_mem (x i) hk

@[simp] theorem anisoEmbed_apply_of_not_mem {N : ℕ} (x : AnisoState N) (i : Fin 3) {k : Mode3}
    (hk : k ∉ modeBox N) : anisoEmbed N x i k = 0 :=
  embedBox_apply_of_not_mem (x i) hk

@[simp] theorem anisoTrunc_apply {N : ℕ} (a : Fin 3 → Mode3 → ℂ) (i : Fin 3) (k : ModeBoxSub N) :
    anisoTrunc N a i k = a i k.1 := rfl

@[simp] theorem anisoTrunc_anisoEmbed {N : ℕ} (x : AnisoState N) :
    anisoTrunc N (anisoEmbed N x) = x := by
  ext i ⟨k, hk⟩; exact anisoEmbed_apply_of_mem x i hk

theorem anisoEmbed_add {N : ℕ} (x y : AnisoState N) (i : Fin 3) (k : Mode3) :
    anisoEmbed N (x + y) i k = anisoEmbed N x i k + anisoEmbed N y i k :=
  embedBox_add (x i) (y i) k

theorem anisoEmbed_neg {N : ℕ} (x : AnisoState N) (i : Fin 3) (k : Mode3) :
    anisoEmbed N (-x) i k = -anisoEmbed N x i k := by
  by_cases hk : k ∈ modeBox N <;> simp [hk]

theorem anisoEmbed_smul_real {N : ℕ} (r : ℝ) (x : AnisoState N) (i : Fin 3) (k : Mode3) :
    anisoEmbed N (r • x) i k = (r : ℂ) * anisoEmbed N x i k := by
  by_cases hk : k ∈ modeBox N <;> simp [hk, Complex.real_smul]

theorem norm_anisoEmbed_le_norm {N : ℕ} (x : AnisoState N) (i : Fin 3) (k : Mode3) :
    ‖anisoEmbed N x i k‖ ≤ ‖x‖ := by
  by_cases hk : k ∈ modeBox N
  · rw [anisoEmbed_apply_of_mem x i hk]
    exact (norm_le_pi_norm (x i) ⟨k, hk⟩).trans (norm_le_pi_norm x i)
  · rw [anisoEmbed_apply_of_not_mem x i hk, norm_zero]; exact norm_nonneg x

/-- Linear part of the 3D $\varepsilon$-anisotropic Galerkin vector field: $\varepsilon$-Leray
projected anisotropic viscosity and vertical Coriolis coupling. -/
def anisoLinear (ν₁ ν₂ ν₃ γ L₁ L₂ h ε : ℝ) (N : ℕ) (x : AnisoState N) : AnisoState N :=
  fun i k ↦
    leray3DEps L₁ L₂ h ε k.1 (fun j ↦
      -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * x j k -
        coriolis3DCoeff γ (anisoEmbed N x) j k.1) i

@[simp] theorem anisoLinear_apply (ν₁ ν₂ ν₃ γ L₁ L₂ h ε : ℝ) (N : ℕ) (x : AnisoState N)
    (i : Fin 3) (k : ModeBoxSub N) :
    anisoLinear ν₁ ν₂ ν₃ γ L₁ L₂ h ε N x i k =
      leray3DEps L₁ L₂ h ε k.1 (fun j ↦
        -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * x j k -
          coriolis3DCoeff γ (anisoEmbed N x) j k.1) i := rfl

/-- Bilinear projected convection part of the 3D $\varepsilon$-anisotropic Galerkin field. -/
def anisoBilin (L₁ L₂ h ε : ℝ) (N : ℕ) (x y : AnisoState N) : AnisoState N :=
  fun i k ↦
    leray3DEps L₁ L₂ h ε k.1 (fun j ↦
      convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N x)) (anisoEmbed N x 2)
        (anisoEmbed N y j) k.1) i

@[simp] theorem anisoBilin_apply (L₁ L₂ h ε : ℝ) (N : ℕ) (x y : AnisoState N)
    (i : Fin 3) (k : ModeBoxSub N) :
    anisoBilin L₁ L₂ h ε N x y i k =
      leray3DEps L₁ L₂ h ε k.1 (fun j ↦
        convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N x)) (anisoEmbed N x 2)
          (anisoEmbed N y j) k.1) i := rfl

/-- Globally Lipschitz clamped Galerkin vector field for the 3D $\varepsilon$-anisotropic
Navier–Stokes ODE on `AnisoState N`. -/
def anisoGalerkinField (ν₁ ν₂ ν₃ γ L₁ L₂ h ε R : ℝ) (N : ℕ) (x : AnisoState N) : AnisoState N :=
  anisoLinear ν₁ ν₂ ν₃ γ L₁ L₂ h ε N x -
    anisoBilin L₁ L₂ h ε N (ballRetract R x) (ballRetract R x)

@[simp] theorem anisoGalerkinField_def (ν₁ ν₂ ν₃ γ L₁ L₂ h ε R : ℝ) (N : ℕ) (x : AnisoState N) :
    anisoGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h ε R N x =
      anisoLinear ν₁ ν₂ ν₃ γ L₁ L₂ h ε N x -
        anisoBilin L₁ L₂ h ε N (ballRetract R x) (ballRetract R x) := rfl

theorem anisoGalerkinField_eq_anisoModalRHS {ν₁ ν₂ ν₃ γ L₁ L₂ h ε R : ℝ} {N : ℕ}
    {x : AnisoState N} (hcl : ballRetract R x = x) (i : Fin 3) (k : ModeBoxSub N) :
    anisoGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h ε R N x i k =
      anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (anisoEmbed N x) i k.1 := by
  simp only [anisoGalerkinField_def, Pi.sub_apply, anisoLinear_apply, anisoBilin_apply, hcl]
  rw [← leray3DEps_sub, anisoModalRHS_apply, anisoPressureMode_apply]
  rw [leray3DEps_apply]
  have harg :
      ((fun j ↦ -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * x j k -
          coriolis3DCoeff γ (anisoEmbed N x) j k.1) -
        fun j ↦ convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N x)) (anisoEmbed N x 2)
          (anisoEmbed N x j) k.1) =
      fun j ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (anisoEmbed N x) j k.1 := by
    ext j
    simp only [Pi.sub_apply, anisoRawTerm_apply, anisoEmbed_apply_of_mem x j k.2]
  rw [harg]

theorem anisoLinear_add (ν₁ ν₂ ν₃ γ L₁ L₂ h ε : ℝ) (N : ℕ) (x y : AnisoState N) :
    anisoLinear ν₁ ν₂ ν₃ γ L₁ L₂ h ε N (x + y) =
      anisoLinear ν₁ ν₂ ν₃ γ L₁ L₂ h ε N x + anisoLinear ν₁ ν₂ ν₃ γ L₁ L₂ h ε N y := by
  ext i k
  have harg : (fun j ↦ -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * (x + y) j k -
        coriolis3DCoeff γ (anisoEmbed N (x + y)) j k.1) =
      (fun j ↦ -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * x j k -
        coriolis3DCoeff γ (anisoEmbed N x) j k.1) +
      (fun j ↦ -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * y j k -
        coriolis3DCoeff γ (anisoEmbed N y) j k.1) := by
    ext j; fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply,
        coriolis3DCoeff_zero, coriolis3DCoeff_one, coriolis3DCoeff_two, anisoEmbed_add] <;> ring
  rw [Pi.add_apply, Pi.add_apply, anisoLinear_apply, anisoLinear_apply, anisoLinear_apply, harg,
    leray3DEps_add]

private lemma convect3DCoeff_anisoEmbed_eq_sum (L₁ L₂ h : ℝ) (N : ℕ) (x y : AnisoState N)
    (j : Fin 3) (k : Mode3) :
    convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N x)) (anisoEmbed N x 2)
      (anisoEmbed N y j) k =
    ∑ m ∈ modeBox N,
      (anisoEmbed N x 0 m * fourierDerivCoeff L₁ L₂ h 0 (anisoEmbed N y j) (k - m) +
       anisoEmbed N x 1 m * fourierDerivCoeff L₁ L₂ h 1 (anisoEmbed N y j) (k - m) +
       anisoEmbed N x 2 m * fourierDerivCoeff L₁ L₂ h 2 (anisoEmbed N y j) (k - m)) := by
  have hsupp : ∀ (a b : Mode3 → ℂ), (∀ m, m ∉ modeBox N → a m = 0) →
      fourierConv a b k = ∑ m ∈ modeBox N, a m * b (k - m) := fun a b ha ↦ by
    rw [fourierConv_def, tsum_eq_sum_modeBox fun m hm ↦ by simp [ha m hm]]
  rw [convect3DCoeff_def, anisoHoriz_zero, anisoHoriz_one,
    hsupp _ _ (fun m hm ↦ anisoEmbed_apply_of_not_mem x 0 hm),
    hsupp _ _ (fun m hm ↦ anisoEmbed_apply_of_not_mem x 1 hm),
    hsupp _ _ (fun m hm ↦ anisoEmbed_apply_of_not_mem x 2 hm),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

theorem anisoBilin_add_left (L₁ L₂ h ε : ℝ) (N : ℕ) (x₁ x₂ y : AnisoState N) :
    anisoBilin L₁ L₂ h ε N (x₁ + x₂) y =
      anisoBilin L₁ L₂ h ε N x₁ y + anisoBilin L₁ L₂ h ε N x₂ y := by
  ext i k
  have hconv : (fun j ↦ convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N (x₁ + x₂)))
      (anisoEmbed N (x₁ + x₂) 2) (anisoEmbed N y j) k.1) =
      (fun j ↦ convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N x₁))
        (anisoEmbed N x₁ 2) (anisoEmbed N y j) k.1) +
      (fun j ↦ convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N x₂))
        (anisoEmbed N x₂ 2) (anisoEmbed N y j) k.1) := by
    ext j
    simp only [Pi.add_apply, convect3DCoeff_anisoEmbed_eq_sum, anisoEmbed_add,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [Pi.add_apply, Pi.add_apply, anisoBilin_apply, anisoBilin_apply, anisoBilin_apply, hconv,
    leray3DEps_add]

theorem anisoBilin_add_right (L₁ L₂ h ε : ℝ) (N : ℕ) (x y₁ y₂ : AnisoState N) :
    anisoBilin L₁ L₂ h ε N x (y₁ + y₂) =
      anisoBilin L₁ L₂ h ε N x y₁ + anisoBilin L₁ L₂ h ε N x y₂ := by
  ext i k
  have hfd : ∀ (r j : Fin 3) (m : Mode3),
      fourierDerivCoeff L₁ L₂ h r (anisoEmbed N (y₁ + y₂) j) m =
      fourierDerivCoeff L₁ L₂ h r (anisoEmbed N y₁ j) m +
        fourierDerivCoeff L₁ L₂ h r (anisoEmbed N y₂ j) m := fun r j m ↦ by
    simp only [fourierDerivCoeff_def, anisoEmbed_add]; ring
  have hconv : (fun j ↦ convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N x))
      (anisoEmbed N x 2) (anisoEmbed N (y₁ + y₂) j) k.1) =
      (fun j ↦ convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N x))
        (anisoEmbed N x 2) (anisoEmbed N y₁ j) k.1) +
      (fun j ↦ convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N x))
        (anisoEmbed N x 2) (anisoEmbed N y₂ j) k.1) := by
    ext j
    simp only [Pi.add_apply, convect3DCoeff_anisoEmbed_eq_sum, hfd, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [Pi.add_apply, Pi.add_apply, anisoBilin_apply, anisoBilin_apply, anisoBilin_apply, hconv,
    leray3DEps_add]

theorem anisoBilin_neg_left (L₁ L₂ h ε : ℝ) (N : ℕ) (x y : AnisoState N) :
    anisoBilin L₁ L₂ h ε N (-x) y = -anisoBilin L₁ L₂ h ε N x y := by
  ext i k
  have hconv : (fun j ↦ convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N (-x)))
      (anisoEmbed N (-x) 2) (anisoEmbed N y j) k.1) =
      -(fun j ↦ convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N x))
        (anisoEmbed N x 2) (anisoEmbed N y j) k.1) := by
    ext j
    simp only [Pi.neg_apply, convect3DCoeff_anisoEmbed_eq_sum, anisoEmbed_neg,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [Pi.neg_apply, Pi.neg_apply, anisoBilin_apply, anisoBilin_apply, hconv, leray3DEps_neg]

theorem anisoBilin_neg_right (L₁ L₂ h ε : ℝ) (N : ℕ) (x y : AnisoState N) :
    anisoBilin L₁ L₂ h ε N x (-y) = -anisoBilin L₁ L₂ h ε N x y := by
  ext i k
  have hfd : ∀ (r j : Fin 3) (m : Mode3),
      fourierDerivCoeff L₁ L₂ h r (anisoEmbed N (-y) j) m =
      -fourierDerivCoeff L₁ L₂ h r (anisoEmbed N y j) m := fun r j m ↦ by
    simp only [fourierDerivCoeff_def, anisoEmbed_neg]; ring
  have hconv : (fun j ↦ convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N x))
      (anisoEmbed N x 2) (anisoEmbed N (-y) j) k.1) =
      -(fun j ↦ convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N x))
        (anisoEmbed N x 2) (anisoEmbed N y j) k.1) := by
    ext j
    simp only [Pi.neg_apply, convect3DCoeff_anisoEmbed_eq_sum, hfd, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [Pi.neg_apply, Pi.neg_apply, anisoBilin_apply, anisoBilin_apply, hconv, leray3DEps_neg]

/-- For `0 ≤ ε ≤ 1`, every component weight `epsCompWeight ε i` is at least `ε ^ 2`. -/
theorem eps_sq_le_epsCompWeight {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (i : Fin 3) :
    ε ^ 2 ≤ epsCompWeight ε i := by
  fin_cases i
  · change ε ^ 2 ≤ epsCompWeight ε 0; rw [epsCompWeight_zero]; nlinarith
  · change ε ^ 2 ≤ epsCompWeight ε 1; rw [epsCompWeight_one]; nlinarith
  · change ε ^ 2 ≤ epsCompWeight ε 2; rw [epsCompWeight_two]

private lemma norm_leray3DEps_le {L₁ L₂ h ε : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (k : Mode3) (v : Fin 3 → ℂ) (i : Fin 3) :
    ‖leray3DEps L₁ L₂ h ε k v i‖ ≤ ε⁻¹ * (‖v 0‖ + ‖v 1‖ + ‖v 2‖) := by
  have h1 : ε ^ 2 * ‖leray3DEps L₁ L₂ h ε k v i‖ ^ 2 ≤
      ∑ j : Fin 3, epsCompWeight ε j * ‖leray3DEps L₁ L₂ h ε k v j‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right (eps_sq_le_epsCompWeight hε0.le hε1 i) (sq_nonneg _)).trans
      (Finset.single_le_sum
        (f := fun j : Fin 3 ↦ epsCompWeight ε j * ‖leray3DEps L₁ L₂ h ε k v j‖ ^ 2)
        (fun j _ ↦ mul_nonneg (epsCompWeight_nonneg ε j) (sq_nonneg _)) (Finset.mem_univ i))
  have h2 := h1.trans (leray3DEps_epsNorm_sq_le hL₁ hL₂ hh hε0 k v)
  have h3 : (∑ j : Fin 3, epsCompWeight ε j * ‖v j‖ ^ 2) ≤ (‖v 0‖ + ‖v 1‖ + ‖v 2‖) ^ 2 := by
    have hle : (∑ j : Fin 3, epsCompWeight ε j * ‖v j‖ ^ 2) ≤ ∑ j : Fin 3, ‖v j‖ ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_left (sq_nonneg _)
        (epsCompWeight_le_one hε0.le hε1 j)
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hle
    rw [Fin.sum_univ_three]
    nlinarith [norm_nonneg (v 0), norm_nonneg (v 1), norm_nonneg (v 2)]
  have hsq : (ε * ‖leray3DEps L₁ L₂ h ε k v i‖) ^ 2 ≤ (‖v 0‖ + ‖v 1‖ + ‖v 2‖) ^ 2 := by
    rw [mul_pow]; exact h2.trans h3
  have hlin : ε * ‖leray3DEps L₁ L₂ h ε k v i‖ ≤ ‖v 0‖ + ‖v 1‖ + ‖v 2‖ := by
    nlinarith [norm_nonneg (leray3DEps L₁ L₂ h ε k v i), norm_nonneg (v 0), norm_nonneg (v 1),
      norm_nonneg (v 2)]
  have hmul := mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr hε0.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hε0.ne', one_mul] at hmul

theorem exists_lipschitz_anisoGalerkinField {ν₁ ν₂ ν₃ γ L₁ L₂ h ε R : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hR : 0 ≤ R) (N : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (anisoGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h ε R N) := by
  let Mf : ℝ := ∑ m ∈ modeBox N, (1 + modeFreqSq L₁ L₂ h m)
  have hMf_nn : 0 ≤ Mf := Finset.sum_nonneg fun m _ ↦
    by linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) m]
  have hfreq_le : ∀ m ∈ modeBox N, ∀ j : Fin 3, |modeFreq L₁ L₂ h m j| ≤ Mf := fun m hm j ↦ by
    have h1 : |modeFreq L₁ L₂ h m j| ≤ 1 + modeFreqSq L₁ L₂ h m := by
      have hsq : modeFreq L₁ L₂ h m j ^ 2 ≤ modeFreqSq L₁ L₂ h m := by
        rw [modeFreqSq_def]; exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      nlinarith [sq_abs (modeFreq L₁ L₂ h m j), sq_nonneg (|modeFreq L₁ L₂ h m j| - 1)]
    exact h1.trans (Finset.single_le_sum (f := fun n ↦ 1 + modeFreqSq L₁ L₂ h n)
      (fun n _ ↦ by linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) n]) hm)
  let C_lin : ℝ := 3 * ε⁻¹ * ((|ν₁| + |ν₂| + |ν₃|) * Mf + |γ|)
  have hC_lin_nn : 0 ≤ C_lin := by positivity
  have hlip_lin : LipschitzWith ⟨C_lin, hC_lin_nn⟩ (anisoLinear ν₁ ν₂ ν₃ γ L₁ L₂ h ε N) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : anisoLinear ν₁ ν₂ ν₃ γ L₁ L₂ h ε N x - anisoLinear ν₁ ν₂ ν₃ γ L₁ L₂ h ε N y =
        anisoLinear ν₁ ν₂ ν₃ γ L₁ L₂ h ε N (x - y) := by
      have h1 := anisoLinear_add ν₁ ν₂ ν₃ γ L₁ L₂ h ε N (x - y) y
      rw [sub_add_cancel] at h1; rw [h1, add_sub_cancel_right]
    rw [hsub]
    set z := x - y
    change ‖anisoLinear ν₁ ν₂ ν₃ γ L₁ L₂ h ε N z‖ ≤ C_lin * ‖z‖
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC_lin_nn (norm_nonneg z))]
    intro i
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC_lin_nn (norm_nonneg z))]
    intro k
    have hvisc : |anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1| ≤ (|ν₁| + |ν₂| + |ν₃|) * Mf := by
      have hmfk : modeFreqSq L₁ L₂ h k.1 ≤ Mf :=
        (show modeFreqSq L₁ L₂ h k.1 ≤ 1 + modeFreqSq L₁ L₂ h k.1 by linarith).trans
          (Finset.single_le_sum (f := fun n ↦ 1 + modeFreqSq L₁ L₂ h n) (fun n _ ↦
            by linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) n]) k.2)
      rw [anisoViscCoeff_def]
      have hq : ∀ j : Fin 3, modeFreq L₁ L₂ h k.1 j ^ 2 ≤ modeFreqSq L₁ L₂ h k.1 := fun j ↦ by
        rw [modeFreqSq_def]; exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      calc |ν₁ * modeFreq L₁ L₂ h k.1 0 ^ 2 + ν₂ * modeFreq L₁ L₂ h k.1 1 ^ 2 +
              ν₃ * modeFreq L₁ L₂ h k.1 2 ^ 2|
          ≤ |ν₁ * modeFreq L₁ L₂ h k.1 0 ^ 2| + |ν₂ * modeFreq L₁ L₂ h k.1 1 ^ 2| +
              |ν₃ * modeFreq L₁ L₂ h k.1 2 ^ 2| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ = |ν₁| * modeFreq L₁ L₂ h k.1 0 ^ 2 + |ν₂| * modeFreq L₁ L₂ h k.1 1 ^ 2 +
              |ν₃| * modeFreq L₁ L₂ h k.1 2 ^ 2 := by simp only [abs_mul, abs_pow, sq_abs]
        _ ≤ (|ν₁| + |ν₂| + |ν₃|) * Mf := by
            nlinarith [hq 0, hq 1, hq 2, abs_nonneg ν₁, abs_nonneg ν₂, abs_nonneg ν₃]
    have hcomp : ∀ j : Fin 3, ‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * z j k -
        coriolis3DCoeff γ (anisoEmbed N z) j k.1‖ ≤
        ((|ν₁| + |ν₂| + |ν₃|) * Mf + |γ|) * ‖z‖ := fun j ↦ by
      have hzj : ‖z j k‖ ≤ ‖z‖ := (norm_le_pi_norm (z j) k).trans (norm_le_pi_norm z j)
      have hcj : ‖coriolis3DCoeff γ (anisoEmbed N z) j k.1‖ ≤ |γ| * ‖z‖ := by
        fin_cases j
        · simp only [Fin.zero_eta, coriolis3DCoeff_zero, norm_mul, norm_neg, Complex.norm_real,
            Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (norm_anisoEmbed_le_norm z 1 k.1) (abs_nonneg γ)
        · simp only [Fin.mk_one, coriolis3DCoeff_one, norm_mul, Complex.norm_real,
            Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (norm_anisoEmbed_le_norm z 0 k.1) (abs_nonneg γ)
        · simp only [Fin.reduceFinMk, coriolis3DCoeff_two, norm_zero]; positivity
      calc _ ≤ ‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * z j k‖ +
                ‖coriolis3DCoeff γ (anisoEmbed N z) j k.1‖ := norm_sub_le _ _
        _ = |anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1| * ‖z j k‖ +
              ‖coriolis3DCoeff γ (anisoEmbed N z) j k.1‖ := by
            rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ((|ν₁| + |ν₂| + |ν₃|) * Mf) * ‖z‖ + |γ| * ‖z‖ :=
            add_le_add (mul_le_mul hvisc hzj (norm_nonneg _) (by positivity)) hcj
        _ = _ := by ring
    let v_lin : Fin 3 → ℂ := fun j ↦
      -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * z j k - coriolis3DCoeff γ (anisoEmbed N z) j k.1
    refine (norm_leray3DEps_le hL₁ hL₂ hh hε0 hε1 k.1 v_lin i).trans ?_
    have hsum : ‖v_lin 0‖ + ‖v_lin 1‖ + ‖v_lin 2‖ ≤ 3 * (((|ν₁| + |ν₂| + |ν₃|) * Mf + |γ|) * ‖z‖) :=
      by linarith [hcomp 0, hcomp 1, hcomp 2]
    have hm := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hε0.le)
    dsimp only [C_lin]; linarith only [hm]
  let C_bil : ℝ := 9 * ε⁻¹ * ((modeBox N).card : ℝ) * Mf
  have hC_bil_nn : 0 ≤ C_bil := by positivity
  have hbil_bd : ∀ x y : AnisoState N, ‖anisoBilin L₁ L₂ h ε N x y‖ ≤ C_bil * ‖x‖ * ‖y‖ := by
    intro x y
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    have hcomp : ∀ j : Fin 3, ‖convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N x))
        (anisoEmbed N x 2) (anisoEmbed N y j) k.1‖ ≤
        3 * ((modeBox N).card : ℝ) * Mf * ‖x‖ * ‖y‖ := fun j ↦ by
      rw [convect3DCoeff_anisoEmbed_eq_sum]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ m ∈ modeBox N,
          ‖anisoEmbed N x 0 m * fourierDerivCoeff L₁ L₂ h 0 (anisoEmbed N y j) (k.1 - m) +
           anisoEmbed N x 1 m * fourierDerivCoeff L₁ L₂ h 1 (anisoEmbed N y j) (k.1 - m) +
           anisoEmbed N x 2 m * fourierDerivCoeff L₁ L₂ h 2 (anisoEmbed N y j) (k.1 - m)‖ ≤
          3 * Mf * ‖x‖ * ‖y‖ := fun m _ ↦ by
        have hdy : ∀ r : Fin 3,
            ‖fourierDerivCoeff L₁ L₂ h r (anisoEmbed N y j) (k.1 - m)‖ ≤ Mf * ‖y‖ := fun r ↦ by
          by_cases hkm : k.1 - m ∈ modeBox N
          · rw [norm_fourierDerivCoeff]
            exact mul_le_mul (hfreq_le (k.1 - m) hkm r) (norm_anisoEmbed_le_norm y j (k.1 - m))
              (norm_nonneg _) hMf_nn
          · rw [fourierDerivCoeff_def, anisoEmbed_apply_of_not_mem y j hkm, mul_zero, norm_zero]
            positivity
        calc _ ≤ ‖anisoEmbed N x 0 m * fourierDerivCoeff L₁ L₂ h 0 (anisoEmbed N y j) (k.1 - m)‖ +
                  ‖anisoEmbed N x 1 m * fourierDerivCoeff L₁ L₂ h 1 (anisoEmbed N y j) (k.1 - m)‖ +
                  ‖anisoEmbed N x 2 m *
                    fourierDerivCoeff L₁ L₂ h 2 (anisoEmbed N y j) (k.1 - m)‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ = ‖anisoEmbed N x 0 m‖ * ‖fourierDerivCoeff L₁ L₂ h 0 (anisoEmbed N y j) (k.1 - m)‖ +
              ‖anisoEmbed N x 1 m‖ * ‖fourierDerivCoeff L₁ L₂ h 1 (anisoEmbed N y j) (k.1 - m)‖ +
              ‖anisoEmbed N x 2 m‖ *
                ‖fourierDerivCoeff L₁ L₂ h 2 (anisoEmbed N y j) (k.1 - m)‖ := by
              simp only [norm_mul]
          _ ≤ ‖x‖ * (Mf * ‖y‖) + ‖x‖ * (Mf * ‖y‖) + ‖x‖ * (Mf * ‖y‖) := by
              have h0 := mul_le_mul (norm_anisoEmbed_le_norm x 0 m) (hdy 0) (norm_nonneg _)
                (norm_nonneg x)
              have h1 := mul_le_mul (norm_anisoEmbed_le_norm x 1 m) (hdy 1) (norm_nonneg _)
                (norm_nonneg x)
              have h2 := mul_le_mul (norm_anisoEmbed_le_norm x 2 m) (hdy 2) (norm_nonneg _)
                (norm_nonneg x)
              linarith
          _ = 3 * Mf * ‖x‖ * ‖y‖ := by ring
      exact (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
    let v_bil : Fin 3 → ℂ := fun j ↦ convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N x))
      (anisoEmbed N x 2) (anisoEmbed N y j) k.1
    refine (norm_leray3DEps_le hL₁ hL₂ hh hε0 hε1 k.1 v_bil i).trans ?_
    have hsum : ‖v_bil 0‖ + ‖v_bil 1‖ + ‖v_bil 2‖ ≤ 9 * ((modeBox N).card : ℝ) * Mf * ‖x‖ * ‖y‖ :=
      by linarith [hcomp 0, hcomp 1, hcomp 2]
    have hm := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hε0.le)
    dsimp only [C_bil]; linarith only [hm]
  have hlip_bil := lipschitzWith_bilinear_comp_ballRetract hC_bil_nn hR
    (anisoBilin_add_left L₁ L₂ h ε N) (anisoBilin_add_right L₁ L₂ h ε N)
    (anisoBilin_neg_left L₁ L₂ h ε N) (anisoBilin_neg_right L₁ L₂ h ε N) hbil_bd
  exact ⟨⟨C_lin, hC_lin_nn⟩ + ⟨4 * C_bil * R, by positivity⟩, hlip_lin.sub hlip_bil⟩

/-- Hermitian involution on `AnisoState N` as a continuous real-linear map. -/
def anisoHermCLM (N : ℕ) : AnisoState N →L[ℝ] AnisoState N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x i k ↦ starRingEnd ℂ (x i ⟨-k.1, neg_mem_modeBox k.2⟩)
      map_add' := fun x y ↦ by ext i k; simp
      map_smul' := fun r x ↦ by ext i k; simp [Complex.real_smul] }

@[simp] theorem anisoHermCLM_apply (N : ℕ) (x : AnisoState N) (i : Fin 3) (k : ModeBoxSub N) :
    anisoHermCLM N x i k = starRingEnd ℂ (x i ⟨-k.1, neg_mem_modeBox k.2⟩) := rfl

/-- Even/odd vertical-reflection involution on `AnisoState N` (even in `i = 0, 1`, odd in `i = 2`)
as a continuous real-linear map. -/
def anisoParityCLM (N : ℕ) : AnisoState N →L[ℝ] AnisoState N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x i k ↦
        if i = 2 then -x 2 ⟨modeVertReflect k.1, vertReflect_mem_modeBox k.2⟩
        else x i ⟨modeVertReflect k.1, vertReflect_mem_modeBox k.2⟩
      map_add' := fun x y ↦ by
        ext i k; by_cases hi : i = 2
        · simp only [hi, ↓reduceIte, Pi.add_apply]; ring
        · simp only [hi, ↓reduceIte, Pi.add_apply]
      map_smul' := fun r x ↦ by
        ext i k; by_cases hi : i = 2
        · simp only [hi, ↓reduceIte, Pi.smul_apply, Complex.real_smul, RingHom.id_apply]; ring
        · simp only [hi, ↓reduceIte, Pi.smul_apply, Complex.real_smul, RingHom.id_apply] }

@[simp] theorem anisoParityCLM_apply (N : ℕ) (x : AnisoState N) (i : Fin 3) (k : ModeBoxSub N) :
    anisoParityCLM N x i k =
      if i = 2 then -x 2 ⟨modeVertReflect k.1, vertReflect_mem_modeBox k.2⟩
      else x i ⟨modeVertReflect k.1, vertReflect_mem_modeBox k.2⟩ := rfl

/-- Full 3D divergence functional `ξ₀ x₀ + ξ₁ x₁ + ξ₂ x₂` on `AnisoState N` as a continuous
real-linear map. -/
def anisoDivCLM (L₁ L₂ h : ℝ) (N : ℕ) : AnisoState N →L[ℝ] (ModeBoxSub N → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x k ↦
        (modeFreq L₁ L₂ h k.1 0 : ℂ) * x 0 k + (modeFreq L₁ L₂ h k.1 1 : ℂ) * x 1 k +
          (modeFreq L₁ L₂ h k.1 2 : ℂ) * x 2 k
      map_add' := fun x y ↦ by ext k; simp only [Pi.add_apply]; ring
      map_smul' := fun r x ↦ by
        ext k; simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply]; ring }

@[simp] theorem anisoDivCLM_apply (L₁ L₂ h : ℝ) (N : ℕ) (x : AnisoState N) (k : ModeBoxSub N) :
    anisoDivCLM L₁ L₂ h N x k =
      (modeFreq L₁ L₂ h k.1 0 : ℂ) * x 0 k + (modeFreq L₁ L₂ h k.1 1 : ℂ) * x 1 k +
        (modeFreq L₁ L₂ h k.1 2 : ℂ) * x 2 k := rfl

theorem anisoHermCLM_norm (N : ℕ) (x : AnisoState N) : ‖anisoHermCLM N x‖ = ‖x‖ := by
  have hle : ∀ y : AnisoState N, ‖anisoHermCLM N y‖ ≤ ‖y‖ := fun y ↦ by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg y)]
    intro i; rw [pi_norm_le_iff_of_nonneg (norm_nonneg y)]; intro k
    rw [anisoHermCLM_apply, Complex.norm_conj]
    exact (norm_le_pi_norm (y i) _).trans (norm_le_pi_norm y i)
  have hinvol : anisoHermCLM N (anisoHermCLM N x) = x := by
    ext i k; simp [anisoHermCLM_apply]
  exact le_antisymm (hle x) (by simpa [hinvol] using hle (anisoHermCLM N x))

theorem anisoParityCLM_norm (N : ℕ) (x : AnisoState N) : ‖anisoParityCLM N x‖ = ‖x‖ := by
  have hle : ∀ y : AnisoState N, ‖anisoParityCLM N y‖ ≤ ‖y‖ := fun y ↦ by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg y)]
    intro i; rw [pi_norm_le_iff_of_nonneg (norm_nonneg y)]; intro k
    rw [anisoParityCLM_apply]
    split_ifs with hi
    · subst hi; rw [norm_neg]; exact (norm_le_pi_norm (y 2) _).trans (norm_le_pi_norm y 2)
    · exact (norm_le_pi_norm (y i) _).trans (norm_le_pi_norm y i)
  have hinvol : anisoParityCLM N (anisoParityCLM N x) = x := by
    ext i k; fin_cases i <;> simp [anisoParityCLM_apply, modeVertReflect_invol]
  exact le_antisymm (hle x) (by simpa [hinvol] using hle (anisoParityCLM N x))

theorem anisoEmbed_anisoHermCLM (N : ℕ) (y : AnisoState N) (i : Fin 3) (k : Mode3) :
    anisoEmbed N (anisoHermCLM N y) i k = starRingEnd ℂ (anisoEmbed N y i (-k)) := by
  by_cases hk : k ∈ modeBox N
  · rw [anisoEmbed_apply_of_mem _ i hk, anisoEmbed_apply_of_mem _ i (neg_mem_modeBox hk)]; rfl
  · have hk' : -k ∉ modeBox N := fun h' ↦ hk (by simpa using neg_mem_modeBox h')
    rw [anisoEmbed_apply_of_not_mem _ i hk, anisoEmbed_apply_of_not_mem _ i hk', map_zero]

theorem anisoEmbed_anisoParityCLM (N : ℕ) (y : AnisoState N) (i : Fin 3) (k : Mode3) :
    anisoEmbed N (anisoParityCLM N y) i k =
      if i = 2 then -anisoEmbed N y 2 (modeVertReflect k)
      else anisoEmbed N y i (modeVertReflect k) := by
  by_cases hk : k ∈ modeBox N
  · rw [anisoEmbed_apply_of_mem _ i hk, anisoParityCLM_apply]
    split_ifs with hi
    · rw [anisoEmbed_apply_of_mem _ 2 (vertReflect_mem_modeBox hk)]
    · rw [anisoEmbed_apply_of_mem _ i (vertReflect_mem_modeBox hk)]
  · have hk' : modeVertReflect k ∉ modeBox N :=
      fun h' ↦ hk (by simpa [modeVertReflect_invol] using vertReflect_mem_modeBox h')
    rw [anisoEmbed_apply_of_not_mem _ i hk]
    split_ifs with hi
    · rw [anisoEmbed_apply_of_not_mem _ 2 hk', neg_zero]
    · rw [anisoEmbed_apply_of_not_mem _ i hk']

theorem anisoHermCLM_comm_anisoGalerkinField (ν₁ ν₂ ν₃ γ L₁ L₂ h ε R : ℝ) (N : ℕ)
    (x : AnisoState N) :
    anisoHermCLM N (anisoGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h ε R N x) =
      anisoGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h ε R N (anisoHermCLM N x) := by
  have hclamp : anisoHermCLM N (ballRetract R x) = ballRetract R (anisoHermCLM N x) :=
    ballRetract_comm_norm_preserving (anisoHermCLM N).toLinearMap (anisoHermCLM_norm N) R x
  ext i k
  simp only [anisoHermCLM_apply, anisoGalerkinField_def, Pi.sub_apply, map_sub, ← hclamp]
  congr 1
  · simp only [anisoLinear_apply]
    have h1 := leray3DEps_conj L₁ L₂ h ε (-k.1)
      (fun j ↦ -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h (-k.1) : ℂ) * x j ⟨-k.1, neg_mem_modeBox k.2⟩ -
        coriolis3DCoeff γ (anisoEmbed N x) j (-k.1)) i
    rw [neg_neg] at h1; rw [← h1]; congr 1; ext j
    simp only [map_sub, map_mul, map_neg, Complex.conj_ofReal, anisoViscCoeff_neg]
    congr 1; fin_cases j
    · simp only [Fin.zero_eta, coriolis3DCoeff_zero, map_neg, map_mul, Complex.conj_ofReal,
        anisoEmbed_anisoHermCLM]
    · simp only [Fin.mk_one, coriolis3DCoeff_one, map_mul, Complex.conj_ofReal,
        anisoEmbed_anisoHermCLM]
    · simp only [Fin.reduceFinMk, coriolis3DCoeff_two, map_zero]
  · set c := ballRetract R x
    simp only [anisoBilin_apply]
    have h1 := leray3DEps_conj L₁ L₂ h ε (-k.1)
      (fun j ↦ convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N c)) (anisoEmbed N c 2)
        (anisoEmbed N c j) (-k.1)) i
    rw [neg_neg] at h1; rw [← h1]; congr 1; ext j
    have hem : ∀ r : Fin 3, anisoEmbed N (anisoHermCLM N c) r =
        fun m ↦ starRingEnd ℂ (anisoEmbed N c r (-m)) :=
      fun r ↦ funext fun m ↦ anisoEmbed_anisoHermCLM N c r m
    have hhz : anisoHoriz (anisoEmbed N (anisoHermCLM N c)) =
        fun r m ↦ starRingEnd ℂ (anisoHoriz (anisoEmbed N c) r (-m)) := by
      ext r m; fin_cases r <;> simp [anisoHoriz_zero, anisoHoriz_one, hem]
    rw [hhz, hem 2, hem j, convect3DCoeff_conj_neg]

theorem anisoParityCLM_comm_anisoGalerkinField (ν₁ ν₂ ν₃ γ L₁ L₂ h ε R : ℝ) (N : ℕ)
    (x : AnisoState N) :
    anisoParityCLM N (anisoGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h ε R N x) =
      anisoGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h ε R N (anisoParityCLM N x) := by
  have hclamp : anisoParityCLM N (ballRetract R x) = ballRetract R (anisoParityCLM N x) :=
    ballRetract_comm_norm_preserving (anisoParityCLM N).toLinearMap (anisoParityCLM_norm N) R x
  ext i k
  simp only [anisoParityCLM_apply, anisoGalerkinField_def, Pi.sub_apply, ← hclamp]
  have hsplit_sub : ∀ (a b c d : ℂ), (if i = 2 then -(a - b) else c - d) =
      (if i = 2 then -a else c) - (if i = 2 then -b else d) := fun _ _ _ _ ↦ by
    split_ifs <;> ring
  rw [hsplit_sub]
  congr 1
  · simp only [anisoLinear_apply]
    have h1 := leray3DEps_vertReflect L₁ L₂ h ε (modeVertReflect k.1)
      (fun j ↦ -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h (modeVertReflect k.1) : ℂ) *
        x j ⟨modeVertReflect k.1, vertReflect_mem_modeBox k.2⟩ -
        coriolis3DCoeff γ (anisoEmbed N x) j (modeVertReflect k.1)) i
    rw [modeVertReflect_invol] at h1
    rw [← h1]; congr 1; ext j
    have hv := anisoViscCoeff_vertReflect ν₁ ν₂ ν₃ L₁ L₂ h k.1
    fin_cases j
    · simp only [Fin.zero_eta, show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte, hv,
        coriolis3DCoeff_zero, anisoEmbed_anisoParityCLM, anisoParityCLM_apply,
        show (1 : Fin 3) ≠ 2 by decide]
    · simp only [Fin.mk_one, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte, hv,
        coriolis3DCoeff_one, anisoEmbed_anisoParityCLM, anisoParityCLM_apply,
        show (0 : Fin 3) ≠ 2 by decide]
    · simp only [Fin.reduceFinMk, ↓reduceIte, hv, coriolis3DCoeff_two, anisoParityCLM_apply]; ring
  · set c := ballRetract R x
    simp only [anisoBilin_apply]
    have h1 := leray3DEps_vertReflect L₁ L₂ h ε (modeVertReflect k.1)
      (fun j ↦ convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N c)) (anisoEmbed N c 2)
        (anisoEmbed N c j) (modeVertReflect k.1)) i
    rw [modeVertReflect_invol] at h1
    rw [← h1]; congr 1; ext j
    have hhz : anisoHoriz (anisoEmbed N (anisoParityCLM N c)) =
        fun r m ↦ anisoHoriz (anisoEmbed N c) r (modeVertReflect m) := by
      ext r m; fin_cases r <;> simp [anisoHoriz_zero, anisoHoriz_one, anisoEmbed_anisoParityCLM]
    have h2 : anisoEmbed N (anisoParityCLM N c) 2 =
        fun m ↦ -anisoEmbed N c 2 (modeVertReflect m) :=
      funext fun m ↦ by simp [anisoEmbed_anisoParityCLM]
    fin_cases j
    · have h0 : anisoEmbed N (anisoParityCLM N c) 0 =
          fun m ↦ anisoEmbed N c 0 (modeVertReflect m) :=
        funext fun m ↦ by simp [anisoEmbed_anisoParityCLM]
      simp only [Fin.zero_eta, show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte]
      rw [hhz, h2, h0, convect3DCoeff_vertReflect_even]
    · have h1' : anisoEmbed N (anisoParityCLM N c) 1 =
          fun m ↦ anisoEmbed N c 1 (modeVertReflect m) :=
        funext fun m ↦ by simp [anisoEmbed_anisoParityCLM]
      simp only [Fin.mk_one, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
      rw [hhz, h2, h1', convect3DCoeff_vertReflect_even]
    · simp only [Fin.reduceFinMk, ↓reduceIte]
      rw [hhz, h2, convect3DCoeff_vertReflect_odd]

theorem anisoDivCLM_anisoGalerkinField_eq_zero {ν₁ ν₂ ν₃ γ L₁ L₂ h ε R : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε : 0 < ε) (N : ℕ) (x : AnisoState N) :
    anisoDivCLM L₁ L₂ h N (anisoGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h ε R N x) = 0 := by
  ext k
  simp only [anisoDivCLM_apply, anisoGalerkinField_def, Pi.sub_apply, anisoLinear_apply,
    anisoBilin_apply, Pi.zero_apply]
  have h1 := leray3DEps_div3D_zero hL₁ hL₂ hh hε k.1 (fun j ↦
    -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * x j k -
      coriolis3DCoeff γ (anisoEmbed N x) j k.1)
  have h2 := leray3DEps_div3D_zero hL₁ hL₂ hh hε k.1 (fun j ↦
    convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N (ballRetract R x)))
      (anisoEmbed N (ballRetract R x) 2) (anisoEmbed N (ballRetract R x) j) k.1)
  linear_combination h1 - h2

/-- Global clamped Galerkin ODE solution on `AnisoState N` starting from `anisoTrunc N a₀`. -/
def anisoGalerkinSol {ν₁ ν₂ ν₃ γ L₁ L₂ h ε R : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hR : 0 ≤ R)
    (N : ℕ) (a₀ : Fin 3 → Mode3 → ℂ) : ℝ → AnisoState N :=
  ODE.globalSolution (anisoGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h ε R N)
    (exists_lipschitz_anisoGalerkinField hL₁ hL₂ hh hε0 hε1 hR N).choose_spec
    (anisoTrunc N a₀)

@[simp] theorem anisoGalerkinSol_zero {ν₁ ν₂ ν₃ γ L₁ L₂ h ε R : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hR : 0 ≤ R)
    (N : ℕ) (a₀ : Fin 3 → Mode3 → ℂ) :
    anisoGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ) hL₁ hL₂ hh hε0 hε1 hR N a₀ 0 =
      anisoTrunc N a₀ := by
  unfold anisoGalerkinSol; exact ODE.globalSolution_zero _ _ _

theorem hasDerivAt_anisoGalerkinSol {ν₁ ν₂ ν₃ γ L₁ L₂ h ε R : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hR : 0 ≤ R)
    (N : ℕ) (a₀ : Fin 3 → Mode3 → ℂ) (t : ℝ) :
    HasDerivAt
      (anisoGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ) hL₁ hL₂ hh hε0 hε1 hR N a₀)
      (anisoGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h ε R N
        (anisoGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ) hL₁ hL₂ hh hε0 hε1 hR N a₀ t))
      t := by
  unfold anisoGalerkinSol; exact ODE.hasDerivAt_globalSolution _ _ _ t

theorem continuous_anisoGalerkinSol {ν₁ ν₂ ν₃ γ L₁ L₂ h ε R : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hR : 0 ≤ R)
    (N : ℕ) (a₀ : Fin 3 → Mode3 → ℂ) :
    Continuous
      (anisoGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ) hL₁ hL₂ hh hε0 hε1 hR N a₀) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_anisoGalerkinSol hL₁ hL₂ hh hε0 hε1 hR N a₀ t).continuousAt

theorem anisoGalerkinSol_eq_add_integral {ν₁ ν₂ ν₃ γ L₁ L₂ h ε R : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hR : 0 ≤ R)
    (N : ℕ) (a₀ : Fin 3 → Mode3 → ℂ) (i : Fin 3) (k : ModeBoxSub N) {t : ℝ} (ht : 0 ≤ t) :
    anisoGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ) hL₁ hL₂ hh hε0 hε1 hR N a₀ t i k =
      a₀ i k.1 + ∫ s in Ioo 0 t,
        anisoGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h ε R N
          (anisoGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
            hL₁ hL₂ hh hε0 hε1 hR N a₀ s) i k := by
  let sol := anisoGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ) hL₁ hL₂ hh hε0 hε1 hR N a₀
  let f := anisoGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h ε R N
  have hlip := (exists_lipschitz_anisoGalerkinField (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
    hL₁ hL₂ hh hε0 hε1 hR N).choose_spec
  have hcont_f : Continuous (fun s ↦ f (sol s) i k) :=
    (continuous_apply_apply i k).comp
      (hlip.continuous.comp (continuous_anisoGalerkinSol hL₁ hL₂ hh hε0 hε1 hR N a₀))
  let L : AnisoState N →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ x i k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hderiv : ∀ s ∈ uIcc 0 t, HasDerivAt (fun r ↦ sol r i k) (f (sol s) i k) s := fun s _ ↦
    L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_anisoGalerkinSol hL₁ hL₂ hh hε0 hε1 hR N a₀ s)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont_f.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo] at hftc
  have h0 : sol 0 i k = a₀ i k.1 := by simp [sol]
  linear_combination -hftc + h0

theorem anisoGalerkinSol_symmetries {ν₁ ν₂ ν₃ γ L₁ L₂ h ε R : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hR : 0 ≤ R)
    (N : ℕ) {a₀ : Fin 3 → Mode3 → ℂ}
    (h0_herm : ∀ i k, a₀ i (-k) = starRingEnd ℂ (a₀ i k))
    (h0_even0 : ∀ k, a₀ 0 (modeVertReflect k) = a₀ 0 k)
    (h0_even1 : ∀ k, a₀ 1 (modeVertReflect k) = a₀ 1 k)
    (h0_odd2 : ∀ k, a₀ 2 (modeVertReflect k) = -a₀ 2 k)
    (h0_div : ∀ k : Mode3, (modeFreq L₁ L₂ h k 0 : ℂ) * a₀ 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * a₀ 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * a₀ 2 k = 0)
    (t : ℝ) :
    let u := anisoEmbed N
      (anisoGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ) hL₁ hL₂ hh hε0 hε1 hR N a₀ t)
    (∀ i k, u i (-k) = starRingEnd ℂ (u i k)) ∧
    (∀ k, u 0 (modeVertReflect k) = u 0 k) ∧
    (∀ k, u 1 (modeVertReflect k) = u 1 k) ∧
    (∀ k, u 2 (modeVertReflect k) = -u 2 k) ∧
    (∀ k : Mode3, (modeFreq L₁ L₂ h k 0 : ℂ) * u 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * u 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * u 2 k = 0) := by
  let hv := (exists_lipschitz_anisoGalerkinField (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
    hL₁ hL₂ hh hε0 hε1 hR N).choose_spec
  let sol := anisoGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ) hL₁ hL₂ hh hε0 hε1 hR N a₀
  have hH0 : anisoHermCLM N (anisoTrunc N a₀) = anisoTrunc N a₀ := by
    ext i k; simp only [anisoHermCLM_apply, anisoTrunc_apply]
    rw [h0_herm, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hP0 : anisoParityCLM N (anisoTrunc N a₀) = anisoTrunc N a₀ := by
    ext i k; fin_cases i <;>
      simp [anisoParityCLM_apply, anisoTrunc_apply, h0_even0, h0_even1, h0_odd2]
  have hD0 : anisoDivCLM L₁ L₂ h N (anisoTrunc N a₀) = 0 := by
    ext k; exact h0_div k.1
  have hHt : anisoHermCLM N (sol t) = sol t :=
    ode_comm_invariant hv (anisoHermCLM N)
      (anisoHermCLM_comm_anisoGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h ε R N)
      (fun s ↦ ODE.hasDerivAt_globalSolution _ hv (anisoTrunc N a₀) s)
      (by simpa [ODE.globalSolution_zero] using hH0) t
  have hPt : anisoParityCLM N (sol t) = sol t :=
    ode_comm_invariant hv (anisoParityCLM N)
      (anisoParityCLM_comm_anisoGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h ε R N)
      (fun s ↦ ODE.hasDerivAt_globalSolution _ hv (anisoTrunc N a₀) s)
      (by simpa [ODE.globalSolution_zero] using hP0) t
  have hDt : anisoDivCLM L₁ L₂ h N (sol t) = 0 :=
    ode_ker_invariant (anisoDivCLM L₁ L₂ h N)
      (anisoDivCLM_anisoGalerkinField_eq_zero hL₁ hL₂ hh hε0 N)
      (fun s ↦ ODE.hasDerivAt_globalSolution _ hv (anisoTrunc N a₀) s)
      (by simpa [ODE.globalSolution_zero] using hD0) t
  refine ⟨fun i k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · have h1 := anisoEmbed_anisoHermCLM N (sol t) i (-k)
    rw [hHt, neg_neg] at h1; exact h1
  · have h1 := anisoEmbed_anisoParityCLM N (sol t) 0 (modeVertReflect k)
    rw [hPt, modeVertReflect_invol] at h1; simpa using h1
  · have h1 := anisoEmbed_anisoParityCLM N (sol t) 1 (modeVertReflect k)
    rw [hPt, modeVertReflect_invol] at h1; simpa using h1
  · have h1 := anisoEmbed_anisoParityCLM N (sol t) 2 (modeVertReflect k)
    rw [hPt, modeVertReflect_invol] at h1; simpa using h1
  · by_cases hkm : k ∈ modeBox N
    · rw [anisoEmbed_apply_of_mem _ 0 hkm, anisoEmbed_apply_of_mem _ 1 hkm,
        anisoEmbed_apply_of_mem _ 2 hkm]
      exact congrFun hDt ⟨k, hkm⟩
    · rw [anisoEmbed_apply_of_not_mem _ 0 hkm, anisoEmbed_apply_of_not_mem _ 1 hkm,
        anisoEmbed_apply_of_not_mem _ 2 hkm]; ring

end AnisoGalerkinODE

end TauCeti.PDE

end

end
