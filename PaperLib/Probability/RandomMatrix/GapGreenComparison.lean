/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.HybridLindeberg
import Mathlib.Probability.Independence.Integration

/-!
# Green Function Comparison for Bulk Eigenvalue Gaps

This module proves `PaperLib.ProbabilityTheory.abs_integral_smoothGapTuple_step_le` and
`PaperLib.ProbabilityTheory.gap_green_comparison_gaussianDivisible` under standard Lean axioms:
for any smooth compactly supported observable `O : (Fin m → ℝ) → ℝ` on the rescaled bulk
eigenvalue gap tuple `bulkGapTuple` of a complex Hermitian asymptotic generalized Wigner matrix `H`,
its expectation agrees with that of its Gaussian-divisible counterpart
`gaussianDivisibleMatrix H P t` at times `0 ≤ t ≤ min (c₁ / 2) (1 / 2)` with `t ≤ N ^ (-1 + τ)`
(`τ < 1 / 2`) up to `N ^ (-ε)` (`0 < ε ≤ min (1 / 100) ((1 - 2 * τ) / 50)`), uniformly over all
ensembles with uniform entry moments `μ` and all bulk indices `i` for sufficiently large `N`.
-/

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open TauCeti.Probability (semicircleReal)
open scoped BigOperators ENNReal

public section

namespace PaperLib.ProbabilityTheory

/-! ### Section 3: Single-step Lindeberg comparison and telescoping -/

section LindebergComparison

private lemma integral_sub_taylor5_approx {Ω₂ : Type*} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₂] {E₀ : Set Ω₂} [DecidablePred (· ∈ E₀)]
    (hE₀_meas : MeasurableSet E₀)
    {q : ℕ} (hq : 5 ≤ q)
    {f : Ω₂ → ℝ → ℝ} {CO C_der B_der R p_bad : ℝ}
    (hCO_nn : 0 ≤ CO) (hCO : ∀ ω₂ y, |f ω₂ y| ≤ CO)
    (hC_der_nn : 0 ≤ C_der) (hB1 : 1 ≤ B_der) (hR : 0 < R) (hR1 : R ≤ 1)
    (hbad : P₂.real E₀ᶜ ≤ p_bad)
    (hcd : ∀ ω₂, ContDiff ℝ (⊤ : ℕ∞) (f ω₂))
    (hder_E₀ : ∀ ω₂ ∈ E₀, ∀ s : ℝ, |s| ≤ R → ∀ k ≤ 5,
      |iteratedDeriv k (f ω₂) s| ≤ C_der * B_der ^ k)
    (hg_meas : ∀ k : ℕ, Measurable fun ω₂ ↦ iteratedDeriv k (f ω₂) 0)
    {Z : Ω₂ → ℝ} (hZ_meas : Measurable Z) (hZq : MemLp Z q P₂)
    (hfZ_int : Integrable (fun ω₂ ↦ f ω₂ (Z ω₂)) P₂) :
    |(∫ ω₂, f ω₂ (Z ω₂) ∂P₂) -
      ∑ k ∈ Finset.range 5,
        ∫ ω₂, (if ω₂ ∈ E₀ then iteratedDeriv k (f ω₂) 0 else 0) /
          (k.factorial : ℝ) * Z ω₂ ^ k ∂P₂| ≤
      CO * p_bad +
      (CO + 5 * C_der * B_der ^ 4) * ((∫ ω₂, |Z ω₂| ^ q ∂P₂) / R ^ q) +
      C_der * B_der ^ 5 / 120 * (∫ ω₂, |Z ω₂| ^ 5 ∂P₂) := by
  let g : ℕ → Ω₂ → ℝ := fun k ω₂ ↦ iteratedDeriv k (f ω₂) 0
  have hg_ind_bound : ∀ k ≤ 5, ∀ ω₂,
      |(if ω₂ ∈ E₀ then g k ω₂ else 0)| ≤ C_der * B_der ^ k :=
    fun k hk ω₂ ↦ by
      split_ifs with hω₂
      · exact hder_E₀ ω₂ hω₂ 0 (by simpa using hR.le) k hk
      · rw [abs_zero]; exact mul_nonneg hC_der_nn (by positivity)
  have hpoly_int : ∀ k ≤ 4,
      Integrable (fun ω₂ ↦ (if ω₂ ∈ E₀ then g k ω₂ else 0) /
        (k.factorial : ℝ) * Z ω₂ ^ k) P₂ := by
    intro k hk
    have hZint : Integrable (fun ω₂ ↦ Z ω₂ ^ k) P₂ := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have hlp := hZq.mono_exponent
          (show (k : ℝ≥0∞) ≤ q by exact_mod_cast (by omega : k ≤ q))
        have h1 : Integrable (fun ω₂ ↦ |Z ω₂| ^ k) P₂ := by
          simpa only [Real.norm_eq_abs] using hlp.integrable_norm_pow (by omega)
        exact h1.mono' (hZ_meas.pow_const k).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω₂ ↦ by rw [Real.norm_eq_abs, abs_pow])
    have hmeas_t : Measurable fun ω₂ ↦
        (if ω₂ ∈ E₀ then g k ω₂ else 0) / (k.factorial : ℝ) * Z ω₂ ^ k :=
      ((Measurable.ite hE₀_meas (hg_meas k) measurable_const).div_const _).mul
        (hZ_meas.pow_const k)
    refine (hZint.norm.const_mul (C_der * B_der ^ k)).mono' hmeas_t.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω₂ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_pos (a := (k.factorial : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos k))]
    have hfac1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    calc |(if ω₂ ∈ E₀ then g k ω₂ else 0)| / (k.factorial : ℝ) * |Z ω₂ ^ k|
        ≤ C_der * B_der ^ k / 1 * ‖Z ω₂ ^ k‖ := by
          rw [Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right
            (div_le_div₀ (by positivity) (hg_ind_bound k (by omega) ω₂) zero_lt_one hfac1)
            (abs_nonneg _)
      _ = C_der * B_der ^ k * ‖Z ω₂ ^ k‖ := by rw [div_one]
  have hZabs : Measurable fun ω₂ ↦ |Z ω₂| := continuous_abs.measurable.comp hZ_meas
  have hsum_int : Integrable (fun ω₂ ↦ ∑ k ∈ Finset.range 5,
      (if ω₂ ∈ E₀ then g k ω₂ else 0) / (k.factorial : ℝ) * Z ω₂ ^ k) P₂ :=
    integrable_finsetSum _ fun k hk ↦ hpoly_int k (by simp at hk; omega)
  rw [← integral_finsetSum _ fun k hk ↦ hpoly_int k (by simp at hk; omega),
    ← integral_sub hfZ_int hsum_int]
  have hpt : ∀ ω₂, |f ω₂ (Z ω₂) - ∑ k ∈ Finset.range 5,
        (if ω₂ ∈ E₀ then g k ω₂ else 0) / (k.factorial : ℝ) * Z ω₂ ^ k| ≤
      (if ω₂ ∈ E₀ then 0 else CO) +
      (if R < |Z ω₂| then CO else 0) +
      (∑ k ∈ Finset.range 5, C_der * B_der ^ 4 * (if R < |Z ω₂| then |Z ω₂| ^ k else 0)) +
      C_der * B_der ^ 5 / 120 * |Z ω₂| ^ 5 := by
    intro ω₂
    by_cases hω₂ : ω₂ ∈ E₀
    · simp only [hω₂, ↓reduceIte, zero_add]
      by_cases hZ : R < |Z ω₂|
      · simp only [hZ, ↓reduceIte]
        have htri := abs_sub (f ω₂ (Z ω₂))
          (∑ k ∈ Finset.range 5, g k ω₂ / (k.factorial : ℝ) * Z ω₂ ^ k)
        have hsum_le : |∑ k ∈ Finset.range 5, g k ω₂ / (k.factorial : ℝ) * Z ω₂ ^ k| ≤
            ∑ k ∈ Finset.range 5, C_der * B_der ^ 4 * |Z ω₂| ^ k := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
          have hk4 : k ≤ 4 := by simp at hk; omega
          rw [abs_mul, abs_div,
            abs_of_pos (a := (k.factorial : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos k)),
            abs_pow]
          have hfac1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
          have hgk : |g k ω₂| / (k.factorial : ℝ) ≤ C_der * B_der ^ 4 := by
            calc |g k ω₂| / (k.factorial : ℝ) ≤ |g k ω₂| / 1 :=
                  div_le_div₀ (abs_nonneg _) le_rfl zero_lt_one hfac1
              _ = |g k ω₂| := div_one _
              _ ≤ C_der * B_der ^ k := hder_E₀ ω₂ hω₂ 0 (by simpa using hR.le) k (by omega)
              _ ≤ C_der * B_der ^ 4 :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 hk4) hC_der_nn
          exact mul_le_mul_of_nonneg_right hgk (by positivity)
        linarith [hCO ω₂ (Z ω₂),
          show (0 : ℝ) ≤ C_der * B_der ^ 5 / 120 * |Z ω₂| ^ 5 by positivity]
      · simp only [hZ, ↓reduceIte, zero_add, mul_zero, Finset.sum_const_zero, add_zero]
        have htay := abs_sub_taylor5_le (hcd ω₂) (x := Z ω₂) (B := C_der * B_der ^ 5)
          fun s hs ↦ hder_E₀ ω₂ hω₂ s (hs.trans (not_lt.mp hZ)) 5 le_rfl
        simpa only [mul_div_right_comm] using htay
    · simp only [hω₂, ↓reduceIte, zero_div, zero_mul, Finset.sum_const_zero, sub_zero]
      have h1 : |f ω₂ (Z ω₂)| ≤ CO := hCO _ _
      have h2 : 0 ≤ (if R < |Z ω₂| then CO else 0) := by split_ifs <;> linarith
      have h3 : 0 ≤ ∑ k ∈ Finset.range 5, C_der * B_der ^ 4 *
          (if R < |Z ω₂| then |Z ω₂| ^ k else 0) :=
        Finset.sum_nonneg fun k _ ↦ by split_ifs <;> positivity
      have h4 : 0 ≤ C_der * B_der ^ 5 / 120 * |Z ω₂| ^ 5 := by positivity
      linarith
  have hint_E : Integrable (fun ω₂ ↦ if ω₂ ∈ E₀ then (0 : ℝ) else CO) P₂ :=
    Integrable.of_bound
      (Measurable.ite hE₀_meas measurable_const measurable_const).aestronglyMeasurable
      CO (Filter.Eventually.of_forall fun ω₂ ↦ by
        split_ifs <;> simp [abs_of_nonneg hCO_nn, hCO_nn])
  have hint_R : Integrable (fun ω₂ ↦ if R < |Z ω₂| then CO else 0) P₂ :=
    Integrable.of_bound
      (Measurable.ite (measurableSet_lt measurable_const hZabs)
        measurable_const measurable_const).aestronglyMeasurable
      CO (Filter.Eventually.of_forall fun ω₂ ↦ by
        split_ifs <;> simp [abs_of_nonneg hCO_nn, hCO_nn])
  have hZq_int : Integrable (fun ω₂ ↦ |Z ω₂| ^ q) P₂ := by
    simpa only [Real.norm_eq_abs] using hZq.integrable_norm_pow (by omega)
  have hZ5_int : Integrable (fun ω₂ ↦ |Z ω₂| ^ 5) P₂ := by
    have h5 := hZq.mono_exponent (show (5 : ℝ≥0∞) ≤ q by exact_mod_cast hq)
    simpa only [Real.norm_eq_abs] using h5.integrable_norm_pow (by norm_num)
  have hint_k : ∀ k ≤ 4, Integrable (fun ω₂ ↦ if R < |Z ω₂| then |Z ω₂| ^ k else 0) P₂ := by
    intro k hk
    refine (hZq_int.div_const (R ^ (q - k))).mono'
      (Measurable.ite (measurableSet_lt measurable_const hZabs)
        (hZabs.pow_const k) measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω₂ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
    split_ifs with hgt
    · rw [le_div_iff₀ (pow_pos hR _)]
      calc |Z ω₂| ^ k * R ^ (q - k) ≤ |Z ω₂| ^ k * |Z ω₂| ^ (q - k) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hgt.le _) (by positivity)
        _ = |Z ω₂| ^ (k + (q - k)) := (pow_add _ _ _).symm
        _ = |Z ω₂| ^ q := by rw [Nat.add_sub_of_le (by omega)]
    · positivity
  have hint_sum_k : Integrable (fun ω₂ ↦ ∑ k ∈ Finset.range 5,
      C_der * B_der ^ 4 * (if R < |Z ω₂| then |Z ω₂| ^ k else 0)) P₂ :=
    integrable_finsetSum _ fun k hk ↦ (hint_k k (by simp at hk; omega)).const_mul _
  have hI_E : ∫ ω₂, (if ω₂ ∈ E₀ then (0 : ℝ) else CO) ∂P₂ ≤ CO * p_bad := by
    have hrew : (fun ω₂ ↦ if ω₂ ∈ E₀ then (0 : ℝ) else CO) =
        E₀ᶜ.indicator (fun _ ↦ CO) := funext fun ω₂ ↦ by by_cases h : ω₂ ∈ E₀ <;> simp [h]
    rw [hrew, integral_indicator_const _ hE₀_meas.compl, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hbad hCO_nn
  have hI_R : ∫ ω₂, (if R < |Z ω₂| then CO else 0) ∂P₂ ≤
      CO * ((∫ ω₂, |Z ω₂| ^ q ∂P₂) / R ^ q) := by
    have hrew : (fun ω₂ ↦ if R < |Z ω₂| then CO else 0) =
        fun ω₂ ↦ CO * (if R < |Z ω₂| then |Z ω₂| ^ 0 else 0) :=
      funext fun ω₂ ↦ by split_ifs <;> simp
    rw [hrew, integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (integral_indicator_abs_gt_mul_pow_le hR (Nat.zero_le q) hZq hZ_meas) hCO_nn
  have hI_k : ∫ ω₂, (∑ k ∈ Finset.range 5,
      C_der * B_der ^ 4 * (if R < |Z ω₂| then |Z ω₂| ^ k else 0)) ∂P₂ ≤
      5 * C_der * B_der ^ 4 * ((∫ ω₂, |Z ω₂| ^ q ∂P₂) / R ^ q) := by
    rw [integral_finsetSum _ fun k hk ↦ (hint_k k (by simp at hk; omega)).const_mul _]
    calc ∑ k ∈ Finset.range 5, ∫ ω₂, C_der * B_der ^ 4 *
            (if R < |Z ω₂| then |Z ω₂| ^ k else 0) ∂P₂
        ≤ ∑ _k ∈ Finset.range 5, C_der * B_der ^ 4 *
            ((∫ ω₂, |Z ω₂| ^ q ∂P₂) / R ^ q) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk4 : k ≤ 4 := by simp at hk; omega
          rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (integral_indicator_abs_gt_mul_pow_le (q := q) hR (by omega)
            hZq hZ_meas).trans ?_
          exact div_le_div_of_nonneg_left
            (integral_nonneg fun _ ↦ by positivity) (pow_pos hR _)
            (pow_le_pow_of_le_one hR.le hR1 (by omega))
      _ = 5 * C_der * B_der ^ 4 * ((∫ ω₂, |Z ω₂| ^ q ∂P₂) / R ^ q) := by
          simp [Finset.sum_const]; ring
  have h12 : Integrable (fun ω₂ ↦ (if ω₂ ∈ E₀ then (0 : ℝ) else CO) +
      (if R < |Z ω₂| then CO else 0)) P₂ := hint_E.add hint_R
  have h123 : Integrable (fun ω₂ ↦ ((if ω₂ ∈ E₀ then (0 : ℝ) else CO) +
      (if R < |Z ω₂| then CO else 0)) + ∑ k ∈ Finset.range 5,
        C_der * B_der ^ 4 * (if R < |Z ω₂| then |Z ω₂| ^ k else 0)) P₂ :=
    h12.add hint_sum_k
  have h4 : Integrable (fun ω₂ ↦ C_der * B_der ^ 5 / 120 * |Z ω₂| ^ 5) P₂ :=
    hZ5_int.const_mul _
  calc |∫ ω₂, (f ω₂ (Z ω₂) - ∑ k ∈ Finset.range 5,
          (if ω₂ ∈ E₀ then g k ω₂ else 0) / (k.factorial : ℝ) * Z ω₂ ^ k) ∂P₂|
      ≤ ∫ ω₂, |f ω₂ (Z ω₂) - ∑ k ∈ Finset.range 5,
          (if ω₂ ∈ E₀ then g k ω₂ else 0) / (k.factorial : ℝ) * Z ω₂ ^ k| ∂P₂ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω₂, (((if ω₂ ∈ E₀ then (0 : ℝ) else CO) +
          (if R < |Z ω₂| then CO else 0)) +
          (∑ k ∈ Finset.range 5, C_der * B_der ^ 4 *
            (if R < |Z ω₂| then |Z ω₂| ^ k else 0)) +
          C_der * B_der ^ 5 / 120 * |Z ω₂| ^ 5) ∂P₂ :=
        integral_mono (hfZ_int.sub hsum_int).abs (h123.add h4) hpt
    _ = (∫ ω₂, (if ω₂ ∈ E₀ then (0 : ℝ) else CO) ∂P₂) +
        (∫ ω₂, (if R < |Z ω₂| then CO else 0) ∂P₂) +
        (∫ ω₂, (∑ k ∈ Finset.range 5, C_der * B_der ^ 4 *
          (if R < |Z ω₂| then |Z ω₂| ^ k else 0)) ∂P₂) +
        C_der * B_der ^ 5 / 120 * (∫ ω₂, |Z ω₂| ^ 5 ∂P₂) := by
        rw [integral_add h123 h4, integral_add h12 hint_sum_k, integral_add hint_E hint_R,
          integral_const_mul]
    _ ≤ _ := by linarith [hI_E, hI_R, hI_k]

private lemma integral_sub_poly_term_factor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N m : ℕ} (hN : 1 ≤ N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ t : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hC : IsComplexHermitianEnsemble H P)
    (ht0 : 0 ≤ t) (ht1 : t ≤ min (c₁ / 2) (1 / 2))
    (i : Fin N) (S : Finset (Fin N × Fin N)) (p : Fin N × Fin N)
    {a b η M₀ : ℝ} {O : (Fin m → ℝ) → ℝ} (hO_smooth : ContDiff ℝ (⊤ : ℕ∞) O)
    (hη : 0 < η) (hA₀_meas : Measurable (baseMatrix H P t S p))
    (hX_meas : Measurable fun ω₂ : Ω × (Ω × (Fin N × Fin N → ℝ)) ↦
      hermitianRealCoords (H ω₂.1) p)
    (hY_meas : Measurable fun ω₂ : Ω × (Ω × (Fin N × Fin N → ℝ)) ↦
      hermitianRealCoords (gaussianDivisibleMatrix H P t ω₂.2) p)
    {E₀ : Set (Ω × (Ω × (Fin N × Fin N → ℝ)))} [DecidablePred (· ∈ E₀)]
    (hE₀ : ∀ ω₂, ω₂ ∈ E₀ ↔ GoodMatrix a b η (2 * M₀) (baseMatrix H P t S p ω₂))
    (k : ℕ) :
    (∫ ω₂, (if ω₂ ∈ E₀ then iteratedDeriv k
        (fun y : ℝ ↦ O (smoothGapTuple (baseMatrix H P t S p ω₂ + y • hermitianDir p)
          i m a b η))
        0 else 0) / (k.factorial : ℝ) *
        hermitianRealCoords (gaussianDivisibleMatrix H P t ω₂.2) p ^ k
        ∂(P.prod (P.prod (gaussianMatrixMeasure N)))) -
    (∫ ω₂, (if ω₂ ∈ E₀ then iteratedDeriv k
        (fun y : ℝ ↦ O (smoothGapTuple (baseMatrix H P t S p ω₂ + y • hermitianDir p)
          i m a b η))
        0 else 0) / (k.factorial : ℝ) *
        hermitianRealCoords (H ω₂.1) p ^ k
        ∂(P.prod (P.prod (gaussianMatrixMeasure N)))) =
    (∫ ω₂, (if ω₂ ∈ E₀ then iteratedDeriv k
        (fun y : ℝ ↦ O (smoothGapTuple (baseMatrix H P t S p ω₂ + y • hermitianDir p)
          i m a b η))
        0 else 0) / (k.factorial : ℝ)
        ∂(P.prod (P.prod (gaussianMatrixMeasure N)))) *
      ((∫ ωg, hermitianRealCoords (gaussianDivisibleMatrix H P t ωg) p ^ k
          ∂(P.prod (gaussianMatrixMeasure N))) -
       (∫ ω, hermitianRealCoords (H ω) p ^ k ∂P)) := by
  classical
  set P_G := P.prod (gaussianMatrixMeasure N); set P₂ := P.prod P_G
  set A₀ := baseMatrix H P t S p; set V := hermitianDir p
  have hind_XY := indepFun_baseMatrix_coords hN hW hC ht0 ht1 S p
  let G_fun : Matrix (Fin N) (Fin N) ℂ → ℝ := fun A ↦
    if _ : A.IsHermitian ∧ GoodMatrix a b η (2 * M₀) A then
      iteratedDeriv k (fun y : ℝ ↦ O (smoothGapTuple (A + y • V) i m a b η)) 0 /
        (k.factorial : ℝ)
    else 0
  have hG_meas : Measurable G_fun := by
    have hcl :=
      isClosed_isHermitian_and_goodMatrix (N := N) (a := a) (b := b) (M := 2 * M₀) hη.ne'
    have h1 := (measurable_iteratedDeriv_comp_smoothGapTuple (a := a) (b := b) i p hη hO_smooth k
      ).comp (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))
    let Hset := {A : Matrix (Fin N) (Fin N) ℂ | A.IsHermitian}
    have hHcl : IsClosed Hset := isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id
    let lift : Matrix (Fin N) (Fin N) ℂ → {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} :=
      fun A ↦ if h : A ∈ Hset then ⟨A, h⟩ else ⟨0, Matrix.isHermitian_zero⟩
    have hlift_meas : Measurable lift :=
      Measurable.dite (s := Hset) (f := id) measurable_id
        (g := fun _ ↦ ⟨0, Matrix.isHermitian_zero⟩) measurable_const hHcl.measurableSet
    have hG_eq2 : G_fun = fun A ↦
        if A ∈ {A | A.IsHermitian ∧ GoodMatrix a b η (2 * M₀) A} then
          (fun q : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} ↦
            iteratedDeriv k (fun y : ℝ ↦ O (smoothGapTuple (q.1 + y • V) i m a b η)) 0 /
              (k.factorial : ℝ)) (lift A)
        else 0 := by
      ext A; dsimp only [G_fun, lift, Hset, Set.mem_ofPred_eq]
      by_cases h : A.IsHermitian ∧ GoodMatrix a b η (2 * M₀) A <;> simp [h]
    rw [hG_eq2]
    exact Measurable.ite hcl.measurableSet ((h1.div_const _).comp hlift_meas) measurable_const
  have hGA : (fun ω₂ ↦ (if ω₂ ∈ E₀ then iteratedDeriv k
      (fun y : ℝ ↦ O (smoothGapTuple (A₀ ω₂ + y • V) i m a b η)) 0 else 0) /
        (k.factorial : ℝ)) =
      G_fun ∘ A₀ := by
    ext ω₂; dsimp only [Function.comp_apply, G_fun]
    by_cases h : ω₂ ∈ E₀
    · simp only [h, ↓reduceIte]
      split_ifs with h1
      · rfl
      · exact absurd ⟨isHermitian_baseMatrix H P t S p ω₂, (hE₀ ω₂).mp h⟩ h1
    · simp only [h, ↓reduceIte, zero_div]
      split_ifs with h1
      · exact absurd ((hE₀ ω₂).mpr h1.2) h
      · rfl
  have hindY : IndepFun (G_fun ∘ A₀)
      (fun ω₂ ↦ hermitianRealCoords (gaussianDivisibleMatrix H P t ω₂.2) p ^ k) P₂ :=
    hind_XY.2.comp hG_meas (measurable_id.pow_const k)
  have hindX : IndepFun (G_fun ∘ A₀) (fun ω₂ ↦ hermitianRealCoords (H ω₂.1) p ^ k) P₂ :=
    hind_XY.1.comp hG_meas (measurable_id.pow_const k)
  have hIY : ∫ ω₂, (G_fun ∘ A₀) ω₂ *
      hermitianRealCoords (gaussianDivisibleMatrix H P t ω₂.2) p ^ k ∂P₂ =
      (∫ ω₂, (G_fun ∘ A₀) ω₂ ∂P₂) *
      (∫ ω₂, hermitianRealCoords (gaussianDivisibleMatrix H P t ω₂.2) p ^ k ∂P₂) :=
    hindY.integral_fun_mul_eq_mul_integral
      (hG_meas.comp hA₀_meas).aestronglyMeasurable (hY_meas.pow_const k).aestronglyMeasurable
  have hIX : ∫ ω₂, (G_fun ∘ A₀) ω₂ * hermitianRealCoords (H ω₂.1) p ^ k ∂P₂ =
      (∫ ω₂, (G_fun ∘ A₀) ω₂ ∂P₂) * (∫ ω₂, hermitianRealCoords (H ω₂.1) p ^ k ∂P₂) :=
    hindX.integral_fun_mul_eq_mul_integral
      (hG_meas.comp hA₀_meas).aestronglyMeasurable (hX_meas.pow_const k).aestronglyMeasurable
  have hY_mp : ∫ ω₂, hermitianRealCoords (gaussianDivisibleMatrix H P t ω₂.2) p ^ k ∂P₂ =
      ∫ ωg, hermitianRealCoords (gaussianDivisibleMatrix H P t ωg) p ^ k ∂P_G := by
    rw [integral_fun_snd (μ := P) (ν := P_G)
      (f := fun ωg ↦ hermitianRealCoords (gaussianDivisibleMatrix H P t ωg) p ^ k),
      probReal_univ, one_smul]
  have hX_mp : ∫ ω₂, hermitianRealCoords (H ω₂.1) p ^ k ∂P₂ =
      ∫ ω, hermitianRealCoords (H ω) p ^ k ∂P := by
    rw [integral_fun_fst (μ := P) (ν := P_G)
      (f := fun ω ↦ hermitianRealCoords (H ω) p ^ k), probReal_univ, one_smul]
  simp_rw [congr_fun hGA]; rw [hIY, hIX, hY_mp, hX_mp]; ring

private lemma poly_diff_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ t C_der B_der : ℝ} {μ : ℕ → ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hC : IsComplexHermitianEnsemble H P)
    (ht0 : 0 ≤ t) (ht1 : t ≤ min (c₁ / 2) (1 / 2))
    (hMom : ∀ q : ℕ, 1 ≤ q → ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) q P ∧
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ q ∂P ≤ μ q)
    (p : Fin N × Fin N) (hC_der_nn : 0 ≤ C_der) (hB1 : 1 ≤ B_der)
    {SY SX G : ℕ → ℝ}
    (hfac : ∀ k ≤ 4, SY k - SX k = G k *
      ((∫ ωg, hermitianRealCoords (gaussianDivisibleMatrix H P t ωg) p ^ k
          ∂(P.prod (gaussianMatrixMeasure N))) -
       (∫ ω, hermitianRealCoords (H ω) p ^ k ∂P)))
    (hG : ∀ k ≤ 4, |G k| ≤ C_der * B_der ^ k / (k.factorial : ℝ)) :
    |(∑ k ∈ Finset.range 5, SY k) - (∑ k ∈ Finset.range 5, SX k)| ≤
      C_der * B_der ^ 2 / 2 * (if p.1 = p.2 then (c₂ + 1) * t / (N : ℝ) else 0) +
      C_der * B_der ^ 3 / 6 *
        (if p.1 = p.2 then (μ 3 + divisibleMomentBound μ 3) * (N : ℝ) ^ (-(3 : ℝ) / 2)
         else (3 * μ 3 / c₁) * t * (N : ℝ) ^ (-(3 : ℝ) / 2)) +
      C_der * B_der ^ 4 / 24 *
        (if p.1 = p.2 then (μ 4 + divisibleMomentBound μ 4) * (N : ℝ) ^ (-2 : ℝ)
         else (4 * μ 4 / c₁ + 2 * c₂ + 1) * t * (N : ℝ) ^ (-2 : ℝ)) := by
  have hWt := isAsymptoticWignerMatrix_gaussianDivisibleMatrix hN hW ht0 ht1
  have hMom_t := uniformMoments_gaussianDivisibleMatrix hN hW ht0 ht1 hMom
  have hmc := hermitianRealCoords_moment_comparison hN hW hC ht0 ht1 hMom p
  let Mdiff : ℕ → ℝ := fun k ↦
    (∫ ωg, hermitianRealCoords (gaussianDivisibleMatrix H P t ωg) p ^ k
      ∂(P.prod (gaussianMatrixMeasure N))) -
    (∫ ω, hermitianRealCoords (H ω) p ^ k ∂P)
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k hk ↦ hfac k (by simp at hk; omega)]
  have h0 : Mdiff 0 = 0 := by simp [Mdiff]
  have h1 : Mdiff 1 = 0 := by
    simp only [Mdiff, pow_one, integral_hermitianRealCoords_eq_zero hWt p,
      integral_hermitianRealCoords_eq_zero hW p, sub_self]
  have h2 : |Mdiff 2| ≤ if p.1 = p.2 then (c₂ + 1) * t / (N : ℝ) else 0 := by
    dsimp only [Mdiff]; split_ifs with heq
    · exact hmc.2.1 heq
    · rw [hmc.1 heq, sub_self, abs_zero]
  have h3 : |Mdiff 3| ≤
      if p.1 = p.2 then (μ 3 + divisibleMomentBound μ 3) * (N : ℝ) ^ (-(3 : ℝ) / 2)
      else (3 * μ 3 / c₁) * t * (N : ℝ) ^ (-(3 : ℝ) / 2) := by
    dsimp only [Mdiff]; split_ifs with heq
    · have hY3 : |∫ ωg, hermitianRealCoords (gaussianDivisibleMatrix H P t ωg) p ^ 3
          ∂(P.prod (gaussianMatrixMeasure N))| ≤
          divisibleMomentBound μ 3 * (N : ℝ) ^ (-(3 : ℝ) / 2) := by
        refine abs_integral_le_integral_abs.trans ?_
        simp_rw [abs_pow]
        simpa [show (-((3 : ℕ) : ℝ) / 2 : ℝ) = -(3 : ℝ) / 2 by norm_num] using
          (integral_abs_hermitianRealCoords_pow_le hN hMom_t p 3 (by omega)).2
      have hX3 : |∫ ω, hermitianRealCoords (H ω) p ^ 3 ∂P| ≤
          μ 3 * (N : ℝ) ^ (-(3 : ℝ) / 2) := by
        refine abs_integral_le_integral_abs.trans ?_
        simp_rw [abs_pow]
        simpa [show (-((3 : ℕ) : ℝ) / 2 : ℝ) = -(3 : ℝ) / 2 by norm_num] using
          (integral_abs_hermitianRealCoords_pow_le hN hMom p 3 (by omega)).2
      exact (abs_sub _ _).trans (by linarith only [hY3, hX3])
    · exact hmc.2.2.1 heq
  have h4 : |Mdiff 4| ≤ if p.1 = p.2 then (μ 4 + divisibleMomentBound μ 4) * (N : ℝ) ^ (-2 : ℝ)
      else (4 * μ 4 / c₁ + 2 * c₂ + 1) * t * (N : ℝ) ^ (-2 : ℝ) := by
    dsimp only [Mdiff]; split_ifs with heq
    · have hY4 : |∫ ωg, hermitianRealCoords (gaussianDivisibleMatrix H P t ωg) p ^ 4
          ∂(P.prod (gaussianMatrixMeasure N))| ≤
          divisibleMomentBound μ 4 * (N : ℝ) ^ (-2 : ℝ) := by
        refine abs_integral_le_integral_abs.trans ?_
        simp_rw [abs_pow]
        simpa only [show (-((4 : ℕ) : ℝ) / 2 : ℝ) = (-2 : ℝ) by norm_num] using
          (integral_abs_hermitianRealCoords_pow_le hN hMom_t p 4 (by omega)).2
      have hX4 : |∫ ω, hermitianRealCoords (H ω) p ^ 4 ∂P| ≤ μ 4 * (N : ℝ) ^ (-2 : ℝ) := by
        refine abs_integral_le_integral_abs.trans ?_
        simp_rw [abs_pow]
        simpa only [show (-((4 : ℕ) : ℝ) / 2 : ℝ) = (-2 : ℝ) by norm_num] using
          (integral_abs_hermitianRealCoords_pow_le hN hMom p 4 (by omega)).2
      exact (abs_sub _ _).trans (by linarith only [hY4, hX4])
    · exact hmc.2.2.2 heq
  change |∑ k ∈ Finset.range 5, G k * Mdiff k| ≤ _
  rw [show ∑ k ∈ Finset.range 5, G k * Mdiff k =
      G 2 * Mdiff 2 + G 3 * Mdiff 3 + G 4 * Mdiff 4 by
    simp [Finset.sum_range_succ, h0, h1]]
  have ht2 := mul_le_mul (hG 2 (by omega)) h2 (abs_nonneg _) (by positivity)
  have ht3 := mul_le_mul (hG 3 (by omega)) h3 (abs_nonneg _) (by positivity)
  have ht4 := mul_le_mul (hG 4 (by omega)) h4 (abs_nonneg _) (by positivity)
  rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num, ← abs_mul] at ht2
  rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num, ← abs_mul] at ht3
  rw [show ((4 : ℕ).factorial : ℝ) = 24 by norm_num, ← abs_mul] at ht4
  have htri : |G 2 * Mdiff 2 + G 3 * Mdiff 3 + G 4 * Mdiff 4| ≤
      |G 2 * Mdiff 2| + |G 3 * Mdiff 3| + |G 4 * Mdiff 4| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith only [htri, ht2, ht3, ht4]

/-- Single-step Lindeberg comparison for `O (smoothGapTuple ...)` when replacing coordinate `p ∉ S`
from `H` to `gaussianDivisibleMatrix H P t`, parameterized by arbitrary truncation moment order
`q ≥ 5`. -/
theorem abs_integral_smoothGapTuple_step_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N m : ℕ} (hN : 1 ≤ N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ t : ℝ} {μ : ℕ → ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hC : IsComplexHermitianEnsemble H P)
    (ht0 : 0 ≤ t) (ht1 : t ≤ min (c₁ / 2) (1 / 2))
    (hMom : ∀ q : ℕ, 1 ≤ q → ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) q P ∧
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ q ∂P ≤ μ q)
    (i : Fin N) (S : Finset (Fin N × Fin N)) (p : Fin N × Fin N) (hp : p ∉ S)
    {q : ℕ} (hq : 5 ≤ q)
    {a b η M₀ R CO C_der B_der p_bad : ℝ}
    {O : (Fin m → ℝ) → ℝ} (hO_smooth : ContDiff ℝ (⊤ : ℕ∞) O)
    (hCO_nn : 0 ≤ CO) (hCO : ∀ v, |O v| ≤ CO)
    (hC_der_nn : 0 ≤ C_der)
    (hDer : ∀ (A : Matrix (Fin N) (Fin N) ℂ), A.IsHermitian → ∀ (s : ℝ),
      GoodMatrix a b η (4 * M₀) (A + s • hermitianDir p) →
      ∀ k ≤ 5,
        |iteratedDeriv k (fun y ↦ O (smoothGapTuple (A + y • hermitianDir p) i m a b η)) s| ≤
          C_der * B_der ^ k)
    (hη : 0 < η) (hM₀ : 1 ≤ M₀) (hR : 0 < R) (hWood : 8 * R * M₀ ≤ 1) (hB1 : 1 ≤ B_der)
    (hbad : (P.prod (P.prod (gaussianMatrixMeasure N))).real
      {ω₂ | ¬ GoodMatrix a b η (2 * M₀) (baseMatrix H P t S p ω₂)} ≤ p_bad) :
    |(∫ ω₂, O (smoothGapTuple (hybridMatrix H P t (insert p S) ω₂) i m a b η)
        ∂(P.prod (P.prod (gaussianMatrixMeasure N)))) -
     (∫ ω₂, O (smoothGapTuple (hybridMatrix H P t S ω₂) i m a b η)
        ∂(P.prod (P.prod (gaussianMatrixMeasure N))))| ≤
      2 * CO * p_bad +
      (2 * CO + 10 * C_der * B_der ^ 4) *
        ((μ q + divisibleMomentBound μ q) * (N : ℝ) ^ (-(q : ℝ) / 2) / R ^ q) +
      C_der * B_der ^ 2 / 2 *
        (if p.1 = p.2 then (c₂ + 1) * t / (N : ℝ) else 0) +
      C_der * B_der ^ 3 / 6 *
        (if p.1 = p.2 then (μ 3 + divisibleMomentBound μ 3) * (N : ℝ) ^ (-(3 : ℝ) / 2)
         else (3 * μ 3 / c₁) * t * (N : ℝ) ^ (-(3 : ℝ) / 2)) +
      C_der * B_der ^ 4 / 24 *
        (if p.1 = p.2 then (μ 4 + divisibleMomentBound μ 4) * (N : ℝ) ^ (-2 : ℝ)
         else (4 * μ 4 / c₁ + 2 * c₂ + 1) * t * (N : ℝ) ^ (-2 : ℝ)) +
      C_der * B_der ^ 5 / 120 *
        ((μ 5 + divisibleMomentBound μ 5) * (N : ℝ) ^ (-(5 : ℝ) / 2)) := by
  classical
  let P_G := P.prod (gaussianMatrixMeasure N)
  let P₂ := P.prod P_G
  let A₀ := baseMatrix H P t S p
  let X : Ω × (Ω × (Fin N × Fin N → ℝ)) → ℝ := fun ω₂ ↦ hermitianRealCoords (H ω₂.1) p
  let Y : Ω × (Ω × (Fin N × Fin N → ℝ)) → ℝ :=
    fun ω₂ ↦ hermitianRealCoords (gaussianDivisibleMatrix H P t ω₂.2) p
  let V := hermitianDir p
  let f : Ω × (Ω × (Fin N × Fin N → ℝ)) → ℝ → ℝ :=
    fun ω₂ s ↦ O (smoothGapTuple (A₀ ω₂ + s • V) i m a b η)
  let g : ℕ → (Ω × (Ω × (Fin N × Fin N → ℝ)) → ℝ) :=
    fun k ω₂ ↦ iteratedDeriv k (f ω₂) 0
  let E₀ : Set (Ω × (Ω × (Fin N × Fin N → ℝ))) := {ω₂ | GoodMatrix a b η (2 * M₀) (A₀ ω₂)}
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hWt := isAsymptoticWignerMatrix_gaussianDivisibleMatrix hN hW ht0 ht1
  have hWtd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hWt
  have hX_meas : Measurable X :=
    (measurable_hermitianRealCoords hWd.2.2.2.2.1 p).comp measurable_fst
  have hY_meas : Measurable Y :=
    (measurable_hermitianRealCoords hWtd.2.2.2.2.1 p).comp measurable_snd
  have hA₀_meas : Measurable A₀ := by
    refine Matrix.measurable_iff.mpr fun u v ↦ ?_
    have hsub : (fun ω₂ ↦ A₀ ω₂ u v) = fun ω₂ ↦
        hybridMatrix H P t S ω₂ u v - ((X ω₂ : ℝ) : ℂ) * hermitianDir p u v := by
      ext ω₂
      have h := congr_fun (congr_fun (hybridMatrix_eq_baseMatrix_add H P t hp ω₂) u) v
      simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul] at h
      dsimp only [A₀, X]; linear_combination -h
    rw [hsub]
    exact (measurable_hybridMatrix_entry hN hW ht0 ht1 S u v).sub
      ((Complex.continuous_ofReal.measurable.comp hX_meas).mul measurable_const)
  have hE₀_meas : MeasurableSet E₀ := by
    have hcl :=
      isClosed_isHermitian_and_goodMatrix (N := N) (a := a) (b := b) (M := 2 * M₀) hη.ne'
    have hpre : E₀ = A₀ ⁻¹' {A | A.IsHermitian ∧ GoodMatrix a b η (2 * M₀) A} := by
      ext ω₂; simp [E₀, A₀, isHermitian_baseMatrix]
    rw [hpre]; exact hcl.measurableSet.preimage hA₀_meas
  have hA₀_sub_meas : Measurable fun ω₂ ↦
      (⟨A₀ ω₂, isHermitian_baseMatrix H P t S p ω₂⟩ :
        {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian}) :=
    hA₀_meas.subtype_mk
  have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k ↦ by
    have h1 := measurable_iteratedDeriv_comp_smoothGapTuple
      (N := N) (m := m) (a := a) (b := b) i p hη hO_smooth k
    have h2 : Measurable (fun ω₂ : Ω × (Ω × (Fin N × Fin N → ℝ)) ↦
        ((⟨A₀ ω₂, isHermitian_baseMatrix H P t S p ω₂⟩ :
          {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian}), (0 : ℝ))) :=
      hA₀_sub_meas.prodMk measurable_const
    simpa only [Function.comp_def] using h1.comp h2
  have hfX_eq : (fun ω₂ ↦ O (smoothGapTuple (hybridMatrix H P t S ω₂) i m a b η)) =
      fun ω₂ ↦ f ω₂ (X ω₂) := funext fun ω₂ ↦ by
    simp only [f, A₀, X, V, hybridMatrix_eq_baseMatrix_add H P t hp ω₂]
  have hfY_eq : (fun ω₂ ↦ O (smoothGapTuple (hybridMatrix H P t (insert p S) ω₂) i m a b η)) =
      fun ω₂ ↦ f ω₂ (Y ω₂) := funext fun ω₂ ↦ by
    simp only [f, A₀, Y, V, hybridMatrix_insert_eq_baseMatrix_add H P t hp ω₂]
  have hfX_int : Integrable (fun ω₂ ↦ f ω₂ (X ω₂)) P₂ := by
    rw [← hfX_eq]
    exact Integrable.of_bound
      (measurable_comp_smoothGapTuple (isHermitian_hybridMatrix H P t S)
        (measurable_hybridMatrix_entry hN hW ht0 ht1 S) i hη
        hO_smooth.continuous).aestronglyMeasurable
      CO (Filter.Eventually.of_forall fun ω₂ ↦ by simpa only [Real.norm_eq_abs] using hCO _)
  have hfY_int : Integrable (fun ω₂ ↦ f ω₂ (Y ω₂)) P₂ := by
    rw [← hfY_eq]
    exact Integrable.of_bound
      (measurable_comp_smoothGapTuple (isHermitian_hybridMatrix H P t (insert p S))
        (measurable_hybridMatrix_entry hN hW ht0 ht1 (insert p S)) i hη
        hO_smooth.continuous).aestronglyMeasurable
      CO (Filter.Eventually.of_forall fun ω₂ ↦ by simpa only [Real.norm_eq_abs] using hCO _)
  have hMom_t := uniformMoments_gaussianDivisibleMatrix hN hW ht0 ht1 hMom
  have hX_lp : ∀ r : ℕ, 1 ≤ r → MemLp X r P₂ ∧
      ∫ ω₂, |X ω₂| ^ r ∂P₂ ≤ μ r * (N : ℝ) ^ (-(r : ℝ) / 2) := fun r hr ↦ by
    have h1 := integral_abs_hermitianRealCoords_pow_le hN hMom p r hr
    dsimp only [P₂, X]; constructor
    · exact h1.1.comp_measurePreserving (measurePreserving_fst (μ := P) (ν := P_G))
    · rw [integral_fun_fst (μ := P) (ν := P_G)
        (f := fun ω ↦ |hermitianRealCoords (H ω) p| ^ r), probReal_univ, one_smul]
      exact h1.2
  have hY_lp : ∀ r : ℕ, 1 ≤ r → MemLp Y r P₂ ∧
      ∫ ω₂, |Y ω₂| ^ r ∂P₂ ≤ divisibleMomentBound μ r * (N : ℝ) ^ (-(r : ℝ) / 2) :=
    fun r hr ↦ by
      have h1 := integral_abs_hermitianRealCoords_pow_le hN hMom_t p r hr
      dsimp only [P₂, Y]; constructor
      · exact h1.1.comp_measurePreserving (measurePreserving_snd (μ := P) (ν := P_G))
      · rw [integral_fun_snd (μ := P) (ν := P_G)
          (f := fun ωg ↦ |hermitianRealCoords (gaussianDivisibleMatrix H P t ωg) p| ^ r),
          probReal_univ, one_smul]
        exact h1.2
  -- Derivative bound on `E₀` for `|s| ≤ R` via rank-2 Woodbury transfer
  have hder_E₀ : ∀ ω₂ ∈ E₀, ∀ s : ℝ, |s| ≤ R → ∀ k ≤ 5,
      |iteratedDeriv k (f ω₂) s| ≤ C_der * B_der ^ k := by
    intro ω₂ hω₂ s hs k hk
    have hgood4 : GoodMatrix a b η (4 * M₀) (A₀ ω₂ + s • V) := by
      have hsW : 4 * |s| * (2 * M₀) ≤ 1 := by nlinarith only [hs, hWood, hM₀]
      refine ⟨fun x hx u v ↦ ?_, fun u v ↦ ?_⟩
      · simpa only [show 2 * (2 * M₀) = 4 * M₀ by ring] using
          norm_perturbedResolvent_apply_le_of_woodbury (A₀ ω₂)
            (isHermitian_baseMatrix H P t S p ω₂) p (z := ⟨x, η⟩) (by simpa using hη.ne')
            (by linarith only [hM₀]) (hω₂.1 x hx) hsW u v
      · simpa only [show 2 * (2 * M₀) = 4 * M₀ by ring] using
          norm_perturbedResolvent_apply_le_of_woodbury (A₀ ω₂)
            (isHermitian_baseMatrix H P t S p ω₂) p (z := ⟨-4, η⟩) (by simpa using hη.ne')
            (by linarith only [hM₀]) hω₂.2 hsW u v
    exact hDer (A₀ ω₂) (isHermitian_baseMatrix H P t S p ω₂) s hgood4 k hk
  -- Key approximation of `E[f(·, Z)]` by the truncated Taylor expansion on `E₀`
  have hg_ind_bound : ∀ k ≤ 5, ∀ ω₂,
      |(if ω₂ ∈ E₀ then g k ω₂ else 0)| ≤ C_der * B_der ^ k := fun k hk ω₂ ↦ by
    split_ifs with hω₂
    · exact hder_E₀ ω₂ hω₂ 0 (by simpa using hR.le) k hk
    · rw [abs_zero]; exact mul_nonneg hC_der_nn (by positivity)
  have happrox : ∀ (Z : Ω × (Ω × (Fin N × Fin N → ℝ)) → ℝ),
      Measurable Z → MemLp Z q P₂ → Integrable (fun ω₂ ↦ f ω₂ (Z ω₂)) P₂ →
      |(∫ ω₂, f ω₂ (Z ω₂) ∂P₂) -
        ∑ k ∈ Finset.range 5,
          ∫ ω₂, (if ω₂ ∈ E₀ then g k ω₂ else 0) / (k.factorial : ℝ) * Z ω₂ ^ k ∂P₂| ≤
        CO * p_bad +
        (CO + 5 * C_der * B_der ^ 4) * ((∫ ω₂, |Z ω₂| ^ q ∂P₂) / R ^ q) +
        C_der * B_der ^ 5 / 120 * (∫ ω₂, |Z ω₂| ^ 5 ∂P₂) :=
    fun Z hZ_meas hZq hfZ_int ↦
      integral_sub_taylor5_approx hE₀_meas hq hCO_nn (fun _ _ ↦ hCO _) hC_der_nn hB1 hR
        (by nlinarith only [hWood, hM₀, hR]) hbad
        (fun ω₂ ↦ hO_smooth.comp (contDiff_smoothGapTuple_perturbed (A₀ ω₂) V
          (isHermitian_baseMatrix H P t S p ω₂) (isHermitian_hermitianDir p) i m hη))
        hder_E₀ hg_meas hZ_meas hZq hfZ_int
  -- Independence factorization of each polynomial term `k = 0..4`
  have hfactor : ∀ k ≤ 4,
      (∫ ω₂, (if ω₂ ∈ E₀ then g k ω₂ else 0) / (k.factorial : ℝ) * Y ω₂ ^ k ∂P₂) -
      (∫ ω₂, (if ω₂ ∈ E₀ then g k ω₂ else 0) / (k.factorial : ℝ) * X ω₂ ^ k ∂P₂) =
      (∫ ω₂, (if ω₂ ∈ E₀ then g k ω₂ else 0) / (k.factorial : ℝ) ∂P₂) *
        ((∫ ωg, hermitianRealCoords (gaussianDivisibleMatrix H P t ωg) p ^ k ∂P_G) -
         (∫ ω, hermitianRealCoords (H ω) p ^ k ∂P)) := fun k _ ↦
    integral_sub_poly_term_factor hN hW hC ht0 ht1 i S p hO_smooth hη hA₀_meas hX_meas hY_meas
      (fun _ ↦ Iff.rfl) k
  -- Bound each polynomial difference `k = 0..4`
  have hG_int_le : ∀ k ≤ 4,
      |∫ ω₂, (if ω₂ ∈ E₀ then g k ω₂ else 0) / (k.factorial : ℝ) ∂P₂| ≤
        C_der * B_der ^ k / (k.factorial : ℝ) := by
    intro k hk
    have hbound : ∀ ω₂, |(if ω₂ ∈ E₀ then g k ω₂ else 0) / (k.factorial : ℝ)| ≤
        C_der * B_der ^ k / (k.factorial : ℝ) := fun ω₂ ↦ by
      rw [abs_div, abs_of_pos (a := (k.factorial : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos k))]
      exact div_le_div_of_nonneg_right (hg_ind_bound k (by omega) ω₂) (Nat.cast_nonneg _)
    calc |∫ ω₂, (if ω₂ ∈ E₀ then g k ω₂ else 0) / (k.factorial : ℝ) ∂P₂|
        ≤ ∫ ω₂, |(if ω₂ ∈ E₀ then g k ω₂ else 0) / (k.factorial : ℝ)| ∂P₂ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ω₂, C_der * B_der ^ k / (k.factorial : ℝ) ∂P₂ :=
          integral_mono
            (Integrable.of_bound
              ((Measurable.ite hE₀_meas (hg_meas k) measurable_const).div_const
                _).aestronglyMeasurable
              (C_der * B_der ^ k / (k.factorial : ℝ))
              (Filter.Eventually.of_forall fun ω₂ ↦
                (Real.norm_eq_abs _).trans_le (hbound ω₂))).abs
            (integrable_const _) hbound
      _ = C_der * B_der ^ k / (k.factorial : ℝ) := by simp
  have hpoly_diff := poly_diff_bound hN hW hC ht0 ht1 hMom p hC_der_nn hB1 hfactor hG_int_le
  -- Combine `happrox Y`, `happrox X`, and `hpoly_diff` via triangle inequality
  rw [hfY_eq, hfX_eq]
  have hY_ap := happrox Y hY_meas (hY_lp q (by omega)).1 hfY_int
  have hX_ap := happrox X hX_meas (hX_lp q (by omega)).1 hfX_int
  have hYq := (hY_lp q (by omega)).2; have hXq := (hX_lp q (by omega)).2
  have h5e : (-((5 : ℕ) : ℝ) / 2 : ℝ) = (-(5 : ℝ) / 2) := by norm_num
  have hY5 := h5e ▸ (hY_lp 5 (by omega)).2; have hX5 := h5e ▸ (hX_lp 5 (by omega)).2
  have hq_sum :
      ((∫ ω₂, |Y ω₂| ^ q ∂P₂) / R ^ q) + ((∫ ω₂, |X ω₂| ^ q ∂P₂) / R ^ q) ≤
        ((μ q + divisibleMomentBound μ q) * (N : ℝ) ^ (-(q : ℝ) / 2)) / R ^ q := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith only [hYq, hXq]) (by positivity)
  have h5_sum : (∫ ω₂, |Y ω₂| ^ 5 ∂P₂) + (∫ ω₂, |X ω₂| ^ 5 ∂P₂) ≤
      (μ 5 + divisibleMomentBound μ 5) * (N : ℝ) ^ (-(5 : ℝ) / 2) := by linarith only [hY5, hX5]
  have hCq : (CO + 5 * C_der * B_der ^ 4) *
      (((∫ ω₂, |Y ω₂| ^ q ∂P₂) / R ^ q) + ((∫ ω₂, |X ω₂| ^ q ∂P₂) / R ^ q)) ≤
      (2 * CO + 10 * C_der * B_der ^ 4) *
      ((μ q + divisibleMomentBound μ q) * (N : ℝ) ^ (-(q : ℝ) / 2) / R ^ q) := by
    have hnn1 : 0 ≤ CO + 5 * C_der * B_der ^ 4 := by positivity
    have hnn2 : 0 ≤ (μ q + divisibleMomentBound μ q) * (N : ℝ) ^ (-(q : ℝ) / 2) / R ^ q :=
      (add_nonneg (div_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity))
        (div_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity))).trans hq_sum
    exact (mul_le_mul_of_nonneg_left hq_sum hnn1).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hnn1]) hnn2)
  have hC5 : C_der * B_der ^ 5 / 120 * ((∫ ω₂, |Y ω₂| ^ 5 ∂P₂) + (∫ ω₂, |X ω₂| ^ 5 ∂P₂)) ≤
      C_der * B_der ^ 5 / 120 * ((μ 5 + divisibleMomentBound μ 5) * (N : ℝ) ^ (-(5 : ℝ) / 2)) :=
    mul_le_mul_of_nonneg_left h5_sum (by positivity)
  have hcomb : ∀ {IY IX SY SX pB qY qX qB fY fX fB d2 d3 d4 c1 c2 c3 : ℝ},
      |IY - SY| ≤ c1 * pB + c2 * qY + c3 * fY →
      |IX - SX| ≤ c1 * pB + c2 * qX + c3 * fX →
      |SY - SX| ≤ d2 + d3 + d4 →
      c2 * (qY + qX) ≤ qB → c3 * (fY + fX) ≤ fB →
      |IY - IX| ≤ 2 * c1 * pB + qB + d2 + d3 + d4 + fB := by
    intro IY IX SY SX pB qY qX qB fY fX fB d2 d3 d4 c1 c2 c3 h1 h2 h3 h4 h5
    have ht : |IY - IX| ≤ |IY - SY| + |SY - SX| + |IX - SX| := by
      have ha := abs_sub_le IY SY IX; have hb := abs_sub_le SY SX IX
      rw [abs_sub_comm SX IX] at hb; linarith only [ha, hb]
    linarith only [ht, h1, h2, h3, h4, h5]
  exact hcomb hY_ap hX_ap hpoly_diff hCq hC5

end LindebergComparison

/-! ### Section 5: Main Green function comparison theorem -/

section MainTheorem

private lemma exists_nat_rpow_ge {C δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → C ≤ (N : ℝ) ^ δ := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((max 1 C) ^ (1 / δ))
  refine ⟨max 1 N₀, fun N hN ↦ ?_⟩
  have h1 : (max 1 C) ^ (1 / δ) ≤ (N : ℝ) :=
    hN₀.le.trans (Nat.cast_le.mpr ((le_max_right 1 N₀).trans hN))
  have h2 := Real.rpow_le_rpow (by positivity) h1 hδ.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one] at h2
  exact (le_max_right 1 C).trans h2

private lemma log_ten_div_rpow_le {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1 / 400) :
    Real.log (10 / (N : ℝ) ^ (-(1 : ℝ) + 2 * s)) ≤
      (10 + 1 / (10 * s)) * (N : ℝ) ^ (10 * s) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have harg : 10 / (N : ℝ) ^ (-(1 : ℝ) + 2 * s) ≤ 10 * (N : ℝ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hN_pos.le]
    exact mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans_eq (Real.rpow_one _))
      (by norm_num)
  have hlog10 : Real.log 10 ≤ 10 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hlogN : Real.log (N : ℝ) ≤ (1 / (10 * s)) * (N : ℝ) ^ (10 * s) := by
    have hpow : (N : ℝ) = ((N : ℝ) ^ (10 * s)) ^ (1 / (10 * s)) := by
      rw [← Real.rpow_mul hN_pos.le, mul_one_div_cancel (by positivity), Real.rpow_one]
    conv_lhs => rw [hpow]
    rw [Real.log_rpow (Real.rpow_pos_of_pos hN_pos _)]
    have hle : Real.log ((N : ℝ) ^ (10 * s)) ≤ (N : ℝ) ^ (10 * s) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos _)).trans (by linarith)
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have h1le : (1 : ℝ) ≤ (N : ℝ) ^ (10 * s) := Real.one_le_rpow hN1 (by positivity)
  calc Real.log (10 / (N : ℝ) ^ (-(1 : ℝ) + 2 * s))
      ≤ Real.log (10 * (N : ℝ)) := Real.log_le_log (by positivity) harg
    _ = Real.log 10 + Real.log (N : ℝ) := Real.log_mul (by norm_num) hN_pos.ne'
    _ ≤ 10 * (N : ℝ) ^ (10 * s) + (1 / (10 * s)) * (N : ℝ) ^ (10 * s) := by nlinarith
    _ = (10 + 1 / (10 * s)) * (N : ℝ) ^ (10 * s) := by ring

private lemma cdf_semicircle_sub_ge_of_Icc {κ a b : ℝ}
    (ha : -2 + κ ≤ a) (hb : b ≤ 2 - κ) (hab : a ≤ b) :
    stdSemicircleDensity (2 - κ) * (b - a) ≤
      cdf (semicircleReal 0 1) b - cdf (semicircleReal 0 1) a := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (cdf (semicircleReal 0 1)) (stdSemicircleDensity x) x :=
    fun x _ ↦ hasDerivAt_cdf_semicircleReal_zero_one x
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_stdSemicircleDensity.intervalIntegrable a b)]
  calc stdSemicircleDensity (2 - κ) * (b - a)
      = ∫ _x in a..b, stdSemicircleDensity (2 - κ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in a..b, stdSemicircleDensity x := by
          refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
            (continuous_stdSemicircleDensity.intervalIntegrable a b) fun x hx ↦ ?_
          rw [stdSemicircleDensity_def, stdSemicircleDensity_def]
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
          have h1 : |x| ≤ 2 - κ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have h2 : |x| ^ 2 ≤ (2 - κ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [sq_abs] at h2; linarith

private lemma lindeberg_numeric_bound {N q : ℕ} (hN1024 : 1024 ≤ N)
    {s τ t : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 400)
    (hqs : 6 ≤ 10 * (q : ℝ) * s) (hsτ : 86 * s ≤ 1 / 2 - τ)
    (ht_tau : t ≤ (N : ℝ) ^ (-(1 : ℝ) + τ))
    {c₁ c₂ CO C_der μ3 μ4 μ5 μq d3 d4 d5 dq : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hCO : 0 ≤ CO) (hC_der : 0 ≤ C_der)
    (hμ3 : 0 ≤ μ3) (hμ4 : 0 ≤ μ4) (hμ5 : 0 ≤ μ5) (hμq : 0 ≤ μq)
    (hd3 : 0 ≤ d3) (hd4 : 0 ≤ d4) (hd5 : 0 ≤ d5) (hdq : 0 ≤ dq) :
    let R : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 2 + 10 * s)
    let B_der : ℝ := 60 * (N : ℝ) ^ (27 * s)
    let B_common : ℝ :=
      2 * CO * (3 * (N : ℝ) ^ (-5 : ℝ)) +
      (2 * CO + 10 * C_der * B_der ^ 4) * ((μq + dq) * (N : ℝ) ^ (-(q : ℝ) / 2) / R ^ q) +
      C_der * B_der ^ 5 / 120 * ((μ5 + d5) * (N : ℝ) ^ (-(5 : ℝ) / 2))
    let B_diag : ℝ := B_common +
      C_der * B_der ^ 2 / 2 * ((c₂ + 1) * t / (N : ℝ)) +
      C_der * B_der ^ 3 / 6 * ((μ3 + d3) * (N : ℝ) ^ (-(3 : ℝ) / 2)) +
      C_der * B_der ^ 4 / 24 * ((μ4 + d4) * (N : ℝ) ^ (-2 : ℝ))
    let B_off : ℝ := B_common +
      C_der * B_der ^ 3 / 6 * ((3 * μ3 / c₁) * t * (N : ℝ) ^ (-(3 : ℝ) / 2)) +
      C_der * B_der ^ 4 / 24 * ((4 * μ4 / c₁ + 2 * c₂ + 1) * t * (N : ℝ) ^ (-2 : ℝ))
    (N : ℝ) * B_diag + (N : ℝ) ^ 2 * B_off ≤
      ((6 * CO + (2 * CO + 10 * C_der * 60 ^ 4) * (μq + dq)) +
       (C_der * 60 ^ 2 / 2 * (c₂ + 1) +
        C_der * 60 ^ 3 / 6 * (μ3 + d3 + 3 * μ3 / c₁) +
        C_der * 60 ^ 4 / 24 * (μ4 + d4 + (4 * μ4 / c₁ + 2 * c₂ + 1)) +
        C_der * 60 ^ 5 / 120 * (μ5 + d5))) * (N : ℝ) ^ (-5 * s) := by
  intro R B_der B_common B_diag B_off
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1r : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have h2N1 : (2 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]; exact_mod_cast (show 2 ≤ N by omega)
  have hN_add : (N : ℝ) + (N : ℝ) ^ 2 ≤ 2 * (N : ℝ) ^ 2 := by nlinarith
  have hle : ∀ e : ℝ, e ≤ -5 * s → (N : ℝ) ^ e ≤ (N : ℝ) ^ (-5 * s) :=
    fun _ he ↦ Real.rpow_le_rpow_of_exponent_le hN1r he
  have hRq_le : (N : ℝ) ^ (-(q : ℝ) / 2) / R ^ q ≤ (N : ℝ) ^ (-6 : ℝ) := by
    have hEq : (N : ℝ) ^ (-(q : ℝ) / 2) / R ^ q = (N : ℝ) ^ (-(10 * (q : ℝ) * s)) := by
      dsimp only [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le, ← Real.rpow_sub hN_pos]
      congr 1; ring
    rw [hEq]; exact Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
  have hBp (k : ℕ) : B_der ^ k = 60 ^ k * (N : ℝ) ^ ((k : ℝ) * (27 * s)) := by
    dsimp only [B_der]; rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le]
    congr 2; ring
  have hA1 : ((N : ℝ) + (N : ℝ) ^ 2) * (N : ℝ) ^ (-5 : ℝ) ≤ (N : ℝ) ^ (-5 * s) := by
    calc ((N : ℝ) + (N : ℝ) ^ 2) * (N : ℝ) ^ (-5 : ℝ)
        ≤ (2 * (N : ℝ) ^ 2) * (N : ℝ) ^ (-5 : ℝ) :=
          mul_le_mul_of_nonneg_right hN_add (by positivity)
      _ ≤ ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (2 : ℝ)) * (N : ℝ) ^ (-5 : ℝ) := by
          rw [Real.rpow_two]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2N1 (by positivity))
            (by positivity)
      _ = (N : ℝ) ^ (-2 : ℝ) := by rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; norm_num
      _ ≤ _ := hle _ (by linarith)
  have hA2 : ((N : ℝ) + (N : ℝ) ^ 2) *
      ((2 * CO + 10 * C_der * B_der ^ 4) * ((μq + dq) * (N : ℝ) ^ (-(q : ℝ) / 2) / R ^ q)) ≤
      (2 * CO + 10 * C_der * 60 ^ 4) * (μq + dq) * (N : ℝ) ^ (-5 * s) := by
    rw [mul_div_assoc, hBp 4]
    have hB4 : 2 * CO + 10 * C_der * (60 ^ 4 * (N : ℝ) ^ ((4 : ℕ) * (27 * s))) ≤
        (2 * CO + 10 * C_der * 60 ^ 4) * (N : ℝ) ^ (1 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hN1r
      have h2 := Real.rpow_le_rpow_of_exponent_le hN1r
        (show ((4 : ℕ) : ℝ) * (27 * s) ≤ 1 by push_cast; linarith)
      have hm1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * CO by positivity)
      have hm2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 10 * C_der * 60 ^ 4 by positivity)
      linarith
    have hp : ((N : ℝ) + (N : ℝ) ^ 2) * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-6 : ℝ)) ≤
        (N : ℝ) ^ (-5 * s) := by
      rw [← Real.rpow_add hN_pos, show (1 : ℝ) + (-6 : ℝ) = -5 by norm_num]; exact hA1
    calc _ ≤ ((N : ℝ) + (N : ℝ) ^ 2) * ((2 * CO + 10 * C_der * (60 ^ 4 *
                (N : ℝ) ^ ((4 : ℕ) * (27 * s)))) * ((μq + dq) * (N : ℝ) ^ (-6 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hRq_le (by positivity)) (by positivity)) (by positivity)
      _ ≤ ((N : ℝ) + (N : ℝ) ^ 2) * (((2 * CO + 10 * C_der * 60 ^ 4) * (N : ℝ) ^ (1 : ℝ)) *
              ((μq + dq) * (N : ℝ) ^ (-6 : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hB4 (by positivity)) (by positivity)
      _ = (2 * CO + 10 * C_der * 60 ^ 4) * (μq + dq) *
            (((N : ℝ) + (N : ℝ) ^ 2) * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-6 : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  have hA3 : ((N : ℝ) + (N : ℝ) ^ 2) *
      ((N : ℝ) ^ ((5 : ℕ) * (27 * s)) * (N : ℝ) ^ (-(5 : ℝ) / 2)) ≤ (N : ℝ) ^ (-5 * s) := by
    have h2N : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
      have h1 : (2 : ℝ) ^ (10 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) := by
        rw [Real.rpow_one, show (2 : ℝ) ^ (10 : ℝ) = 1024 by norm_num]; exact_mod_cast hN1024
      have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 10 by norm_num)
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul hN_pos.le] at h2
      simpa [show (10 : ℝ) * (1 / 10) = 1 by norm_num] using h2
    calc _ ≤ (2 * (N : ℝ) ^ 2) *
              ((N : ℝ) ^ ((5 : ℕ) * (27 * s)) * (N : ℝ) ^ (-(5 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right hN_add (by positivity)
      _ ≤ ((N : ℝ) ^ (1 / 10 : ℝ) * (N : ℝ) ^ (2 : ℝ)) *
            ((N : ℝ) ^ ((5 : ℕ) * (27 * s)) * (N : ℝ) ^ (-(5 : ℝ) / 2)) := by
            rw [Real.rpow_two]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2N (by positivity))
              (by positivity)
      _ = (N : ℝ) ^ (1 / 10 + 2 + ((5 : ℕ) : ℝ) * (27 * s) + -(5 : ℝ) / 2) := by
            rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
            congr 1; ring
      _ ≤ _ := hle _ (by push_cast; linarith)
  have hP2d : (N : ℝ) ^ ((2 : ℕ) * (27 * s)) * t ≤ (N : ℝ) ^ (-5 * s) := by
    refine (mul_le_mul_of_nonneg_left ht_tau (by positivity)).trans ?_
    rw [← Real.rpow_add hN_pos]; exact hle _ (by push_cast; linarith)
  have hP3d : (N : ℝ) * (N : ℝ) ^ ((3 : ℕ) * (27 * s)) * (N : ℝ) ^ (-(3 : ℝ) / 2) ≤
      (N : ℝ) ^ (-5 * s) := by
    rw [show (N : ℝ) * (N : ℝ) ^ ((3 : ℕ) * (27 * s)) * (N : ℝ) ^ (-(3 : ℝ) / 2) =
      (N : ℝ) ^ (1 + ((3 : ℕ) : ℝ) * (27 * s) + -(3 : ℝ) / 2) by
        rw [Real.rpow_add hN_pos, Real.rpow_add hN_pos, Real.rpow_one]]
    exact hle _ (by push_cast; linarith)
  have hP3o : (N : ℝ) ^ 2 * (N : ℝ) ^ ((3 : ℕ) * (27 * s)) * t *
      (N : ℝ) ^ (-(3 : ℝ) / 2) ≤ (N : ℝ) ^ (-5 * s) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_tau (by positivity))
      (by positivity)).trans ?_
    rw [← Real.rpow_two, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    exact hle _ (by push_cast; linarith)
  have hP4d : (N : ℝ) * (N : ℝ) ^ ((4 : ℕ) * (27 * s)) * (N : ℝ) ^ (-2 : ℝ) ≤
      (N : ℝ) ^ (-5 * s) := by
    rw [show (N : ℝ) * (N : ℝ) ^ ((4 : ℕ) * (27 * s)) * (N : ℝ) ^ (-2 : ℝ) =
      (N : ℝ) ^ (1 + ((4 : ℕ) : ℝ) * (27 * s) + -2) by
        rw [Real.rpow_add hN_pos, Real.rpow_add hN_pos, Real.rpow_one]]
    exact hle _ (by push_cast; linarith)
  have hP4o : (N : ℝ) ^ 2 * (N : ℝ) ^ ((4 : ℕ) * (27 * s)) * t * (N : ℝ) ^ (-2 : ℝ) ≤
      (N : ℝ) ^ (-5 * s) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_tau (by positivity))
      (by positivity)).trans ?_
    rw [← Real.rpow_two, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    exact hle _ (by push_cast; linarith)
  have h1 := mul_le_mul_of_nonneg_left hA1 (show 0 ≤ 6 * CO by positivity)
  have h3 := mul_le_mul_of_nonneg_left hA3 (show 0 ≤ C_der * 60 ^ 5 / 120 * (μ5 + d5) by positivity)
  have h4 := mul_le_mul_of_nonneg_left hP2d (show 0 ≤ C_der * 60 ^ 2 / 2 * (c₂ + 1) by positivity)
  have h5 := mul_le_mul_of_nonneg_left hP3d (show 0 ≤ C_der * 60 ^ 3 / 6 * (μ3 + d3) by positivity)
  have h6 := mul_le_mul_of_nonneg_left hP3o
    (show 0 ≤ C_der * 60 ^ 3 / 6 * (3 * μ3 / c₁) by positivity)
  have h7 := mul_le_mul_of_nonneg_left hP4d (show 0 ≤ C_der * 60 ^ 4 / 24 * (μ4 + d4) by positivity)
  have h8 := mul_le_mul_of_nonneg_left hP4o
    (show 0 ≤ C_der * 60 ^ 4 / 24 * (4 * μ4 / c₁ + 2 * c₂ + 1) by positivity)
  have hlhs : (N : ℝ) * B_diag + (N : ℝ) ^ 2 * B_off =
      6 * CO * (((N : ℝ) + (N : ℝ) ^ 2) * (N : ℝ) ^ (-5 : ℝ)) +
      ((N : ℝ) + (N : ℝ) ^ 2) * ((2 * CO + 10 * C_der * B_der ^ 4) *
        ((μq + dq) * (N : ℝ) ^ (-(q : ℝ) / 2) / R ^ q)) +
      C_der * 60 ^ 5 / 120 * (μ5 + d5) * (((N : ℝ) + (N : ℝ) ^ 2) *
        ((N : ℝ) ^ ((5 : ℕ) * (27 * s)) * (N : ℝ) ^ (-(5 : ℝ) / 2))) +
      C_der * 60 ^ 2 / 2 * (c₂ + 1) * ((N : ℝ) ^ ((2 : ℕ) * (27 * s)) * t) +
      C_der * 60 ^ 3 / 6 * (μ3 + d3) * ((N : ℝ) * (N : ℝ) ^ ((3 : ℕ) * (27 * s)) *
        (N : ℝ) ^ (-(3 : ℝ) / 2)) +
      C_der * 60 ^ 3 / 6 * (3 * μ3 / c₁) * ((N : ℝ) ^ 2 *
        (N : ℝ) ^ ((3 : ℕ) * (27 * s)) * t * (N : ℝ) ^ (-(3 : ℝ) / 2)) +
      C_der * 60 ^ 4 / 24 * (μ4 + d4) * ((N : ℝ) * (N : ℝ) ^ ((4 : ℕ) * (27 * s)) *
        (N : ℝ) ^ (-2 : ℝ)) +
      C_der * 60 ^ 4 / 24 * (4 * μ4 / c₁ + 2 * c₂ + 1) * ((N : ℝ) ^ 2 *
        (N : ℝ) ^ ((4 : ℕ) * (27 * s)) * t * (N : ℝ) ^ (-2 : ℝ)) := by
    dsimp only [B_diag, B_off, B_common]; rw [hBp 2, hBp 3, hBp 4, hBp 5]
    field_simp [hN_pos.ne']; ring
  rw [hlhs]; linarith

private lemma gap_green_scales_ok {N : ℕ} (hN4 : 4 ≤ N) {s a b : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1 / 400)
    (hbma : b - a ≤ 3 * (N : ℝ) ^ (-(1 : ℝ) + 5 * s))
    (hpsi : (3 : ℝ) ≤ (N : ℝ) ^ (s / 2))
    (hlog : 10 * (10 + 1 / (10 * s)) ≤ (N : ℝ) ^ (12 * s))
    (herr1 : (64 : ℝ) ≤ (N : ℝ) ^ (8 * s))
    (herr2 : 100 * (10 + 1 / (10 * s)) ≤ (N : ℝ) ^ (10 * s))
    (hwood : (40 : ℝ) ≤ (N : ℝ) ^ (1 / 2 - 32 * s)) :
    let η₀ : ℝ := (N : ℝ) ^ (-(1 : ℝ) + 2 * s)
    let ℓ : ℝ := (N : ℝ) ^ (-(1 : ℝ) - 10 * s)
    let η : ℝ := (N : ℝ) ^ (-(1 : ℝ) - 20 * s)
    let R : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 2 + 10 * s)
    let M₀ : ℝ := 5 * (N : ℝ) ^ (22 * s)
    let B_der : ℝ := 60 * (N : ℝ) ^ (27 * s)
    1 ≤ M₀ ∧ 4 * (η₀ / η) + 10 * Real.log (10 / η₀) ≤ M₀ ∧
    4 * (N : ℝ) * η₀ * (η / ℓ) + 10 * (N : ℝ) * η * Real.log (10 / η₀) < 1 / 4 ∧
    8 * R * M₀ ≤ 1 ∧ 1 ≤ B_der ∧ max 1 ((N : ℝ) * (b - a)) * (4 * M₀) ≤ B_der ∧
    ∀ z : ℂ, η₀ ≤ z.im → (N : ℝ) ^ (s / 2) * localLawPsi N z ≤ 1 := by
  intro η₀ ℓ η R M₀ B_der
  have hN1 : 1 ≤ N := (by omega); have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1r : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hlog_le : Real.log (10 / η₀) ≤ (10 + 1 / (10 * s)) * (N : ℝ) ^ (10 * s) :=
    log_ten_div_rpow_le hN1 hs0 hs1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (22 * s) := Real.one_le_rpow hN1r (by positivity)
    dsimp only [M₀]; linarith
  · have hrat : η₀ / η = (N : ℝ) ^ (22 * s) := by
      dsimp only [η₀, η]; rw [← Real.rpow_sub hN_pos]; congr 1; ring
    have hlog_mul : 10 * (10 + 1 / (10 * s)) * (N : ℝ) ^ (10 * s) ≤ (N : ℝ) ^ (22 * s) := by
      calc 10 * (10 + 1 / (10 * s)) * (N : ℝ) ^ (10 * s)
          ≤ (N : ℝ) ^ (12 * s) * (N : ℝ) ^ (10 * s) :=
            mul_le_mul_of_nonneg_right hlog (by positivity)
        _ = (N : ℝ) ^ (22 * s) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
    rw [hrat]; dsimp only [M₀]; linarith
  · have ht1 : 4 * (N : ℝ) * η₀ * (η / ℓ) ≤ 1 / 16 := by
      have heq : 4 * (N : ℝ) * η₀ * (η / ℓ) = 4 * ((N : ℝ) ^ (8 * s))⁻¹ := by
        dsimp only [η₀, η, ℓ]
        rw [← Real.rpow_sub hN_pos, ← Real.rpow_neg hN_pos.le]
        calc 4 * (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 2 * s) *
              (N : ℝ) ^ (-(1 : ℝ) - 20 * s - (-(1 : ℝ) - 10 * s))
            = 4 * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 2 * s) *
                (N : ℝ) ^ (-(1 : ℝ) - 20 * s - (-(1 : ℝ) - 10 * s))) := by
                rw [Real.rpow_one]; ring
          _ = 4 * (N : ℝ) ^ (-(8 * s)) := by
                rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 2; ring
      rw [heq]; have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 64) herr1; linarith
    have ht2 : 10 * (N : ℝ) * η * Real.log (10 / η₀) ≤ 1 / 10 := by
      let C_log : ℝ := 10 + 1 / (10 * s)
      have hC_pos : 0 < C_log := by dsimp only [C_log]; positivity
      have heq : 10 * (N : ℝ) * η * (C_log * (N : ℝ) ^ (10 * s)) =
          10 * C_log * ((N : ℝ) ^ (10 * s))⁻¹ := by
        dsimp only [η]; rw [← Real.rpow_neg hN_pos.le]
        calc 10 * (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) - 20 * s) * (C_log * (N : ℝ) ^ (10 * s))
            = 10 * C_log * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) - 20 * s) *
                (N : ℝ) ^ (10 * s)) := by rw [Real.rpow_one]; ring
          _ = 10 * C_log * (N : ℝ) ^ (-(10 * s)) := by
                rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 2; ring
      have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 100 * C_log) herr2
      calc 10 * (N : ℝ) * η * Real.log (10 / η₀)
          ≤ 10 * (N : ℝ) * η * (C_log * (N : ℝ) ^ (10 * s)) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = 10 * C_log * ((N : ℝ) ^ (10 * s))⁻¹ := heq
        _ ≤ 10 * C_log * (100 * C_log)⁻¹ := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = 1 / 10 := by field_simp [hC_pos.ne']; ring
    linarith
  · have heq : 8 * R * M₀ = 40 * ((N : ℝ) ^ (1 / 2 - 32 * s))⁻¹ := by
      dsimp only [R, M₀]; rw [← Real.rpow_neg hN_pos.le]
      calc 8 * (N : ℝ) ^ (-(1 : ℝ) / 2 + 10 * s) * (5 * (N : ℝ) ^ (22 * s))
          = 40 * ((N : ℝ) ^ (-(1 : ℝ) / 2 + 10 * s) * (N : ℝ) ^ (22 * s)) := by ring
        _ = 40 * (N : ℝ) ^ (-(1 / 2 - 32 * s)) := by
            rw [← Real.rpow_add hN_pos]; congr 2; ring
    rw [heq]; have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 40) hwood; linarith
  · have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (27 * s) := Real.one_le_rpow hN1r (by positivity)
    dsimp only [B_der]; linarith
  · have hNba : (N : ℝ) * (b - a) ≤ 3 * (N : ℝ) ^ (5 * s) := by
      calc (N : ℝ) * (b - a) ≤ (N : ℝ) * (3 * (N : ℝ) ^ (-(1 : ℝ) + 5 * s)) :=
            mul_le_mul_of_nonneg_left hbma hN_pos.le
        _ = 3 * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 5 * s)) := by
            rw [Real.rpow_one]; ring
        _ = 3 * (N : ℝ) ^ (5 * s) := by rw [← Real.rpow_add hN_pos]; congr 2; ring
    have hmax : max 1 ((N : ℝ) * (b - a)) ≤ 3 * (N : ℝ) ^ (5 * s) :=
      max_le (by have := Real.one_le_rpow hN1r (show 0 ≤ 5 * s by positivity); linarith) hNba
    calc max 1 ((N : ℝ) * (b - a)) * (4 * M₀)
        ≤ (3 * (N : ℝ) ^ (5 * s)) * (4 * (5 * (N : ℝ) ^ (22 * s))) :=
          mul_le_mul_of_nonneg_right hmax (by positivity)
      _ = 60 * ((N : ℝ) ^ (5 * s) * (N : ℝ) ^ (22 * s)) := by ring
      _ = B_der := by dsimp only [B_der]; rw [← Real.rpow_add hN_pos]; congr 2; ring
  · intro z hz
    have hNy : (N : ℝ) ^ (2 * s) ≤ (N : ℝ) * z.im := by
      calc (N : ℝ) ^ (2 * s)
          = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 2 * s) := by
            rw [← Real.rpow_add hN_pos]; congr 1; ring
        _ = (N : ℝ) * η₀ := by dsimp only [η₀]; rw [Real.rpow_one]
        _ ≤ (N : ℝ) * z.im := mul_le_mul_of_nonneg_left hz hN_pos.le
    have h1 := localLawPsi_le_three_rpow hN1 (γ := 2 * s) (by positivity) (by linarith)
      (lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) hz) hNy
    calc (N : ℝ) ^ (s / 2) * localLawPsi N z
        ≤ (N : ℝ) ^ (s / 2) * (3 * (N : ℝ) ^ (-(2 * s / 2))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 3 * ((N : ℝ) ^ (s / 2) * (N : ℝ) ^ (-(2 * s / 2))) := by ring
      _ = 3 * ((N : ℝ) ^ (s / 2))⁻¹ := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_neg hN_pos.le]; congr 2; ring
      _ ≤ 3 * (3 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hpsi) (by norm_num)
      _ = 1 := by norm_num

private lemma bulk_interval_geometry {N m : ℕ} (hN4 : 4 ≤ N) {s κ' : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (i : Fin N)
    (hi_lo : κ' * (N : ℝ) ≤ (i.val + 1 : ℝ)) (hi_hi : (i.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ))
    (hm_lt : i.val + m < N)
    (hidx : max (2 / (κ' / 2)) ((m : ℝ) / (κ' / 2)) ≤ (N : ℝ) ^ (1 : ℝ))
    (hκ_b : ((2 + semicircleQuantile (κ' / 4)) / 2)⁻¹ ≤ (N : ℝ) ^ (1 - 5 * s))
    (hgap_b : (m : ℝ) / stdSemicircleDensity (2 - (2 + semicircleQuantile (κ' / 4)) / 2) ≤
      (N : ℝ) ^ (5 * s)) :
    let κ'' := κ' / 2
    let κ := (2 + semicircleQuantile (κ'' / 2)) / 2
    let Δ := (N : ℝ) ^ (-(1 : ℝ) + 5 * s)
    let i_m : Fin N := ⟨i.val + m, hm_lt⟩
    let a := semicircleClassicalLocation N i.rev - Δ
    let b := semicircleClassicalLocation N i_m.rev + Δ
    κ'' * (N : ℝ) ≤ (i.val + 1 : ℝ) ∧ (i.val + 1 : ℝ) ≤ (1 - κ'') * (N : ℝ) ∧
    κ'' * (N : ℝ) ≤ (i_m.val + 1 : ℝ) ∧ (i_m.val + 1 : ℝ) ≤ (1 - κ'') * (N : ℝ) ∧
    a ≤ b ∧ (∀ x ∈ Set.Icc a b, |x| ≤ 2 - κ) ∧ |a| ≤ 2 ∧ |b| ≤ 2 ∧ b - a ≤ 3 * Δ := by
  intro κ'' κ Δ i_m a b
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hκ'' : κ'' ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by dsimp only [κ'']; linarith [hκ'.1],
    by dsimp only [κ'']; linarith [hκ'.2]⟩
  set q_lo : ℝ := semicircleQuantile (κ'' / 2)
  have hq_mem : q_lo ∈ Ioo (-2 : ℝ) 2 :=
    semicircleQuantile_mem_Ioo ⟨by linarith [hκ''.1], by linarith [hκ''.2]⟩
  have hq_neg : q_lo < 0 := by
    have h0 : semicircleQuantile (1 / 2) = 0 := by
      have h := semicircleQuantile_one_sub (u := 1 / 2) ⟨by norm_num, by norm_num⟩
      norm_num at h; linarith
    rw [← h0]; exact strictMonoOn_semicircleQuantile ⟨by linarith [hκ''.1], by linarith [hκ''.2]⟩
      ⟨by norm_num, by norm_num⟩ (by linarith [hκ''.2])
  have hκ_pos : 0 < κ := by dsimp only [κ]; linarith [hq_mem.1]
  have hκ_lt1 : κ < 1 := by dsimp only [κ]; linarith [hq_neg]
  set cρ : ℝ := stdSemicircleDensity (2 - κ)
  have hcρ_pos : 0 < cρ := stdSemicircleDensity_pos_iff.mpr ⟨by linarith, by linarith⟩
  have h2_le_κ''N : (2 : ℝ) ≤ κ'' * (N : ℝ) :=
    ((div_le_iff₀ hκ''.1).mp ((le_max_left _ _).trans (by simpa only [Real.rpow_one] using hidx))
      ).trans_eq (mul_comm _ _)
  have hm_le_κ''N : (m : ℝ) ≤ κ'' * (N : ℝ) :=
    ((div_le_iff₀ hκ''.1).mp ((le_max_right _ _).trans (by simpa only [Real.rpow_one] using hidx))
      ).trans_eq (mul_comm _ _)
  have hbulk_idx : ∀ k : Fin N, κ'' * (N : ℝ) ≤ (k.val + 1 : ℝ) →
      (k.val + 1 : ℝ) ≤ (1 - κ'') * (N : ℝ) →
      q_lo ≤ semicircleClassicalLocation N k.rev ∧ semicircleClassicalLocation N k.rev ≤ -q_lo ∧
      cdf (semicircleReal 0 1) (semicircleClassicalLocation N k.rev) =
        ((k.val : ℝ) + 1 / 2) / (N : ℝ) := by
    intro k hk_lo hk_hi
    have hrev : (k.rev.val : ℝ) = (N : ℝ) - 1 - (k.val : ℝ) := by
      rw [Fin.val_rev, Nat.cast_sub k.isLt, Nat.cast_succ]; ring
    set qk : ℝ := ((k.val : ℝ) + 1 / 2) / (N : ℝ)
    have hγ_eq : semicircleClassicalLocation N k.rev = semicircleQuantile qk := by
      rw [semicircleClassicalLocation_def, hrev]; dsimp only [qk]; congr 1
      field_simp [hN_pos.ne']; ring
    have hq_lo' : κ'' / 2 ≤ qk := by dsimp only [qk]; rw [le_div_iff₀ hN_pos]; linarith
    have hq_hi' : qk ≤ 1 - κ'' / 2 := by dsimp only [qk]; rw [div_le_iff₀ hN_pos]; linarith
    have hq_mem' : qk ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hκ''.1], by linarith [hκ''.1]⟩
    refine ⟨?_, ?_, by rw [hγ_eq, cdf_semicircleQuantile hq_mem']⟩
    · rw [hγ_eq]; exact strictMonoOn_semicircleQuantile.monotoneOn
        ⟨by linarith [hκ''.1], by linarith [hκ''.2]⟩ hq_mem' hq_lo'
    · rw [hγ_eq, ← semicircleQuantile_one_sub ⟨by linarith [hκ''.1], by linarith [hκ''.2]⟩]
      exact strictMonoOn_semicircleQuantile.monotoneOn hq_mem'
        ⟨by linarith [hκ''.2], by linarith [hκ''.1]⟩ hq_hi'
  have hi_bulk'' : κ'' * (N : ℝ) ≤ (i.val + 1 : ℝ) ∧ (i.val + 1 : ℝ) ≤ (1 - κ'') * (N : ℝ) := by
    have hκ'N : 0 ≤ κ' * (N : ℝ) := mul_nonneg hκ'.1.le hN_pos.le
    dsimp only [κ'']; exact ⟨by linarith, by linarith⟩
  have him_bulk'' : κ'' * (N : ℝ) ≤ (i_m.val + 1 : ℝ) ∧
      (i_m.val + 1 : ℝ) ≤ (1 - κ'') * (N : ℝ) := by
    have hval : (i_m.val : ℝ) = (i.val : ℝ) + (m : ℝ) := by dsimp only [i_m]; push_cast; ring
    have hm_le' : (m : ℝ) ≤ κ' / 2 * (N : ℝ) := by simpa only [κ''] using hm_le_κ''N
    exact ⟨by dsimp only [κ'']; linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity, hi_bulk''.1],
      by dsimp only [κ'']; linarith⟩
  have hγ_i := hbulk_idx i hi_bulk''.1 hi_bulk''.2
  have hγ_im := hbulk_idx i_m him_bulk''.1 him_bulk''.2
  have hγ_le : semicircleClassicalLocation N i.rev ≤ semicircleClassicalLocation N i_m.rev := by
    have hrev : (i_m.rev.val : ℝ) ≤ (i.rev.val : ℝ) := by
      simp only [Fin.val_rev, i_m]
      exact_mod_cast (show N - (i.val + m + 1) ≤ N - (i.val + 1) by omega)
    rw [semicircleClassicalLocation_def, semicircleClassicalLocation_def]
    refine strictMonoOn_semicircleQuantile.monotoneOn ?_ ?_ (div_le_div_of_nonneg_right
      (by linarith) hN_pos.le)
    · have hlt : (i.rev.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i.rev.isLt
      exact ⟨div_pos (by linarith) hN_pos, (div_lt_one hN_pos).mpr (by linarith)⟩
    · have hlt : (i_m.rev.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i_m.rev.isLt
      exact ⟨div_pos (by linarith) hN_pos, (div_lt_one hN_pos).mpr (by linarith)⟩
  have hΔ_le_κ : Δ ≤ κ := by
    have h1 : κ⁻¹ ≤ (N : ℝ) ^ (1 - 5 * s) := by
      simpa only [κ, κ'', show κ' / 2 / 2 = κ' / 4 by ring] using hκ_b
    rw [show Δ = ((N : ℝ) ^ (1 - 5 * s))⁻¹ by
      dsimp only [Δ]; rw [← Real.rpow_neg hN_pos.le]; congr 1; ring]
    exact (inv_anti₀ (by positivity) h1).trans_eq (inv_inv _)
  have hab : a ≤ b := by dsimp only [a, b]; linarith [show 0 < Δ from Real.rpow_pos_of_pos hN_pos _]
  have hab_in : ∀ x ∈ Set.Icc a b, |x| ≤ 2 - κ := fun x hx ↦ by
    have h2κ : 2 * κ = 2 + q_lo := by dsimp only [κ]; ring
    rw [abs_le]; exact ⟨by linarith [hx.1, hγ_i.1], by linarith [hx.2, hγ_im.2]⟩
  have hγ_diff :
      semicircleClassicalLocation N i_m.rev - semicircleClassicalLocation N i.rev ≤ Δ := by
    have h2κ : 2 * κ = 2 + q_lo := by dsimp only [κ]; ring
    have hcdf := cdf_semicircle_sub_ge_of_Icc
      (by linarith [hγ_i.1] : -2 + κ ≤ semicircleClassicalLocation N i.rev)
      (by linarith [hγ_im.2] : semicircleClassicalLocation N i_m.rev ≤ 2 - κ) hγ_le
    rw [hγ_i.2.2, hγ_im.2.2] at hcdf
    have hval : (i_m.val : ℝ) = (i.val : ℝ) + (m : ℝ) := by dsimp only [i_m]; push_cast; ring
    have hsub : ((i_m.val : ℝ) + 1 / 2) / (N : ℝ) - ((i.val : ℝ) + 1 / 2) / (N : ℝ) =
        (m : ℝ) / (N : ℝ) := by rw [hval]; ring
    rw [hsub] at hcdf
    have hle1 : semicircleClassicalLocation N i_m.rev - semicircleClassicalLocation N i.rev ≤
        ((m : ℝ) / cρ) * (N : ℝ)⁻¹ := by
      rw [show ((m : ℝ) / cρ) * (N : ℝ)⁻¹ = (m : ℝ) / (N : ℝ) / cρ by ring]
      exact (le_div_iff₀' hcρ_pos).mpr (by simpa only [cρ] using hcdf)
    have hgap : (m : ℝ) / cρ ≤ (N : ℝ) ^ (5 * s) := by
      simpa only [cρ, κ, κ'', show κ' / 2 / 2 = κ' / 4 by ring] using hgap_b
    calc semicircleClassicalLocation N i_m.rev - semicircleClassicalLocation N i.rev
        ≤ ((m : ℝ) / cρ) * (N : ℝ)⁻¹ := hle1
      _ ≤ (N : ℝ) ^ (5 * s) * (N : ℝ) ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one]; exact mul_le_mul_of_nonneg_right hgap (by positivity)
      _ = Δ := by dsimp only [Δ]; rw [← Real.rpow_add hN_pos]; congr 1; ring
  exact ⟨hi_bulk''.1, hi_bulk''.2, him_bulk''.1, him_bulk''.2, hab, hab_in,
    (hab_in a ⟨le_rfl, hab⟩).trans (by linarith), (hab_in b ⟨hab, le_rfl⟩).trans (by linarith),
    by dsimp only [a, b]; linarith⟩

/-- **Green function comparison theorem for bulk eigenvalue gaps**:
for every complex Hermitian asymptotic generalized Wigner ensemble `(H, P)` with uniform entry
moments `μ`, any bulk margin `κ' ∈ (0, 1 / 2)`, any tuple length `m ≥ 1`, any smooth compactly
supported observable `O : (Fin m → ℝ) → ℝ`, and any time-scale and error exponents `τ, ε` with
`τ < 1 / 2`, `0 < ε ≤ min (1 / 100) ((1 - 2 * τ) / 50)`, the expectation of
`O (bulkGapTuple H ... i m)` differs from that of the Gaussian-divisible matrix
`gaussianDivisibleMatrix H P t` by at most `N ^ (-ε)` uniformly over all
`0 ≤ t ≤ min (c₁ / 2) (1 / 2)` with `t ≤ N ^ (-1 + τ)`, all such ensembles, and all bulk indices
`i` once `N ≥ N₀(c₁, c₂, c₃, μ, κ', m, O, τ, ε)`. -/
theorem gap_green_comparison_gaussianDivisible.{u}
    (c₁ c₂ c₃ : ℝ) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (μ : ℕ → ℝ) (hμ : ∀ p, 1 ≤ p → 0 < μ p)
    (κ' : ℝ) (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (m : ℕ) (hm : 1 ≤ m)
    (O : (Fin m → ℝ) → ℝ) (hO_smooth : ContDiff ℝ (⊤ : ℕ∞) O) (hO_supp : HasCompactSupport O)
    (τ ε : ℝ) (hτ : τ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100)
    (hετ : ε ≤ (1 - 2 * τ) / 50) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ min (c₁ / 2) (1 / 2) → t ≤ (N : ℝ) ^ (-(1 : ℝ) + τ) →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (H : Ω → Matrix (Fin N) (Fin N) ℂ)
        (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃),
        IsComplexHermitianEnsemble H P →
        (∀ p : ℕ, 1 ≤ p → ∀ i j : Fin N,
          MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) p P ∧
          ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ p ∂P ≤ μ p) →
        ∀ (i : Fin N),
          κ' * (N : ℝ) ≤ (i.val + 1 : ℝ) →
          (i.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ) →
          i.val + 1 + m ≤ N →
          |(∫ ω, O (bulkGapTuple (H ω) (hW.isHermitian ω) i m) ∂P) -
           (∫ ωg, O (bulkGapTuple (gaussianDivisibleMatrix H P t ωg)
               (isHermitian_gaussianDivisibleMatrix hW.isHermitian P t ωg) i m)
             ∂(P.prod (gaussianMatrixMeasure N)))| ≤ (N : ℝ) ^ (-ε) := by
  have _ := hm; have _ := hτ; have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  let s : ℝ := ε / 4
  have hs0 : 0 < s := by dsimp only [s]; linarith
  have hs1 : s ≤ 1 / 400 := by dsimp only [s]; linarith
  have hsτ : 86 * s ≤ 1 / 2 - τ := by dsimp only [s]; linarith
  let q : ℕ := Nat.ceil (1 / s) + 5; have hq : 5 ≤ q := by dsimp only [q]; omega
  have hqs : 6 ≤ 10 * (q : ℝ) * s := by
    have hq_ge : 1 / s ≤ (q : ℝ) := by
      have hceil : 1 / s ≤ (Nat.ceil (1 / s) : ℝ) := Nat.le_ceil _
      dsimp only [q]; push_cast; linarith
    have h := mul_le_mul_of_nonneg_right hq_ge hs0.le
    rw [one_div_mul_cancel hs0.ne'] at h; linarith
  let c₁' : ℝ := min (c₁ / 2) 1; let c₂' : ℝ := max (2 * c₂) 1; let c₃' : ℝ := 2 * (c₃ + c₂ + 1)
  have hc₁' : 0 < c₁' := by dsimp only [c₁']; positivity
  have hc₂' : c₁' ≤ c₂' := le_trans (min_le_right _ _) (le_max_right _ _)
  have hc₃' : 0 ≤ c₃' := by dsimp only [c₃']; positivity
  let μ' : ℕ → ℝ := hybridMomentBound μ
  have hμ'_ge_μ : ∀ r, 1 ≤ r → μ r ≤ μ' r := fun r hr ↦ by
    change μ r ≤ (2 : ℝ) ^ (r + 1) * max (μ r) (divisibleMomentBound μ r)
    have h0 : 0 ≤ max (μ r) (divisibleMomentBound μ r) := (hμ r hr).le.trans (le_max_left _ _)
    nlinarith [le_max_left (μ r) (divisibleMomentBound μ r),
      one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := r + 1)]
  have hμ'_ge_div : ∀ r, 1 ≤ r → divisibleMomentBound μ r ≤ μ' r := fun r hr ↦ by
    change divisibleMomentBound μ r ≤ (2 : ℝ) ^ (r + 1) * max (μ r) (divisibleMomentBound μ r)
    have h0 : 0 ≤ divisibleMomentBound μ r := (divisibleMomentBound_pos hμ hr).le
    nlinarith [le_max_right (μ r) (divisibleMomentBound μ r),
      one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := r + 1)]
  let κ'' : ℝ := κ' / 2
  have hκ'' : κ'' ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by dsimp only [κ'']; linarith [hκ'.1],
    by dsimp only [κ'']; linarith [hκ'.2]⟩
  let q_lo : ℝ := semicircleQuantile (κ'' / 2)
  have hq_mem : q_lo ∈ Ioo (-2 : ℝ) 2 :=
    semicircleQuantile_mem_Ioo ⟨by linarith [hκ''.1], by linarith [hκ''.2]⟩
  have hq_neg : q_lo < 0 := by
    have h0 : semicircleQuantile (1 / 2) = 0 := by
      have h := semicircleQuantile_one_sub (u := 1 / 2) ⟨by norm_num, by norm_num⟩
      norm_num at h; linarith
    rw [← h0]; exact strictMonoOn_semicircleQuantile ⟨by linarith [hκ''.1], by linarith [hκ''.2]⟩
      ⟨by norm_num, by norm_num⟩ (by linarith [hκ''.2])
  let κ : ℝ := (2 + q_lo) / 2
  have hκ_pos : 0 < κ := by dsimp only [κ]; linarith [hq_mem.1]
  have hκ_lt1 : κ < 1 := by dsimp only [κ]; linarith [hq_neg]
  let cρ : ℝ := stdSemicircleDensity (2 - κ)
  obtain ⟨CO, LO, hCO_nn, hLO_nn, hCO, hLO⟩ :=
    exists_bound_and_lipschitz_of_hasCompactSupport hO_smooth hO_supp
  obtain ⟨C_der, hC_der_nn, hDer_all⟩ :=
    exists_bound_iteratedDeriv_comp_smoothGapTuple m 5 O hO_smooth hO_supp
  obtain ⟨N_ll, hN_ll1, hN_ll⟩ := bulk_uniform_local_law.{u} hc₁' hc₂' hc₃' μ'
    (κ := κ) (γ := 2 * s) (Y₀ := 10) (ε := s / 2) (D := 5)
    hκ_pos (by positivity) (by linarith) (by norm_num) (by positivity) (by norm_num)
  obtain ⟨N_rig, hN_rig1, hN_rig⟩ := bulk_eigenvalue_rigidity_uniform.{u} hc₁' hc₂' hc₃' μ'
    (κ' := κ'') (ε := 2 * s) (D := 5) hκ'' (by positivity) (by norm_num)
  obtain ⟨N_edge, hN_edge1, hN_edge⟩ := prob_exists_eigenvalue_gt_three_le.{u}
    hc₁' hc₂' hc₃' μ' (D := 5) (by norm_num)
  obtain ⟨N_psi, hN_psi⟩ := exists_nat_rpow_ge (C := 3) (δ := s / 2) (by positivity)
  obtain ⟨N_κ, hN_κ⟩ := exists_nat_rpow_ge (C := κ⁻¹) (δ := 1 - 5 * s) (by linarith)
  obtain ⟨N_gap, hN_gap⟩ := exists_nat_rpow_ge (C := (m : ℝ) / cρ) (δ := 5 * s) (by positivity)
  obtain ⟨N_idx, hN_idx⟩ :=
    exists_nat_rpow_ge (C := max (2 / κ'') ((m : ℝ) / κ'')) (δ := 1) zero_lt_one
  obtain ⟨N_log, hN_log⟩ :=
    exists_nat_rpow_ge (C := 10 * (10 + 1 / (10 * s))) (δ := 12 * s) (by positivity)
  obtain ⟨N_err1, hN_err1⟩ := exists_nat_rpow_ge (C := 64) (δ := 8 * s) (by positivity)
  obtain ⟨N_err2, hN_err2⟩ :=
    exists_nat_rpow_ge (C := 100 * (10 + 1 / (10 * s))) (δ := 10 * s) (by positivity)
  obtain ⟨N_wood, hN_wood⟩ := exists_nat_rpow_ge (C := 40) (δ := 1 / 2 - 32 * s) (by linarith)
  obtain ⟨N_tail, hN_tail⟩ := exists_nat_rpow_ge (C := μ q) (δ := 1) zero_lt_one
  let C_sm : ℝ := 80 * LO + 12 * CO
  let C_bad : ℝ := 6 * CO + (2 * CO + 10 * C_der * 60 ^ 4) * (μ q + divisibleMomentBound μ q)
  let C_mom : ℝ :=
    C_der * 60 ^ 2 / 2 * (c₂ + 1) +
    C_der * 60 ^ 3 / 6 * (μ 3 + divisibleMomentBound μ 3 + 3 * μ 3 / c₁) +
    C_der * 60 ^ 4 / 24 * (μ 4 + divisibleMomentBound μ 4 + (4 * μ 4 / c₁ + 2 * c₂ + 1)) +
    C_der * 60 ^ 5 / 120 * (μ 5 + divisibleMomentBound μ 5)
  obtain ⟨N_fin, hN_fin⟩ := exists_nat_rpow_ge (C := C_sm + C_bad + C_mom + 1) (δ := s) hs0
  let M1 := max (max 1024 N_ll) (max N_rig N_edge); let M2 := max N_psi (max N_κ N_gap)
  let M3 := max (max N_idx N_log) (max N_err1 N_err2); let M4 := max (max N_wood N_tail) N_fin
  let N₀ := max (max M1 M2) (max M3 M4)
  have h1024_le : 1024 ≤ N₀ := le_trans (le_trans (le_max_left 1024 N_ll) (le_max_left _ _))
    (le_trans (le_max_left M1 M2) (le_max_left _ _))
  refine ⟨N₀, le_trans (by norm_num : 1 ≤ 1024) h1024_le, fun N hN {t} ht0 ht1 ht_tau ↦ ?_⟩
  simp only [N₀, M1, M2, M3, M4, max_le_iff] at hN
  rcases hN with ⟨⟨⟨⟨hN1024, hge_ll⟩, hge_rig, hge_edge⟩, ⟨hge_psi, hge_κ, hge_gap⟩⟩,
    ⟨⟨hge_idx, hge_log⟩, hge_err1, hge_err2⟩, ⟨hge_wood, hge_tail⟩, hge_fin⟩
  have hN4 : 4 ≤ N := (by omega); have hN1 : 1 ≤ N := (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1r : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  intro Ω _ P _ H hW hC hMom i hi_lo hi_hi him
  have hm_lt : i.val + m < N := (by omega); let i_m : Fin N := ⟨i.val + m, hm_lt⟩
  set η₀ : ℝ := (N : ℝ) ^ (-(1 : ℝ) + 2 * s); set Δ : ℝ := (N : ℝ) ^ (-(1 : ℝ) + 5 * s)
  set a : ℝ := semicircleClassicalLocation N i.rev - Δ
  set b : ℝ := semicircleClassicalLocation N i_m.rev + Δ
  set ℓ : ℝ := (N : ℝ) ^ (-(1 : ℝ) - 10 * s); set η : ℝ := (N : ℝ) ^ (-(1 : ℝ) - 20 * s)
  set R : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 2 + 10 * s)
  set M₀ : ℝ := 5 * (N : ℝ) ^ (22 * s); set B_der : ℝ := 60 * (N : ℝ) ^ (27 * s)
  have hη_pos : 0 < η := (by positivity); have hℓ_pos : 0 < ℓ := (by positivity)
  have hη₀_pos : 0 < η₀ := (by positivity); have hR_pos : 0 < R := (by positivity)
  have hη_le_η₀ : η ≤ η₀ := Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
  have hℓ_le_η₀ : ℓ ≤ η₀ := Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
  have hη₀_le_half : η₀ ≤ 1 / 2 := by
    have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    have h1 : η₀ ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
    have h2 : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (4 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hN_pos.le, Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) h4 (by norm_num))
    have h3 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    linarith only [h1, h2, h3]
  obtain ⟨hi_bulk''1, hi_bulk''2, him_bulk''1, him_bulk''2, hab, hab_in, ha2, hb2, hbma_le⟩ :=
    bulk_interval_geometry hN4 hκ' i hi_lo hi_hi hm_lt (hN_idx N hge_idx)
      (by simpa only [κ, q_lo, κ'', show κ' / 2 / 2 = κ' / 4 by ring] using hN_κ N hge_κ)
      (by simpa only [cρ, κ, q_lo, κ'', show κ' / 2 / 2 = κ' / 4 by ring] using hN_gap N hge_gap)
  obtain ⟨hM₀_ge1, hM₀_ge, herr, hWood8, hB1, hBder_ge, hpsi_le1⟩ :=
    gap_green_scales_ok hN4 hs0 hs1 hbma_le (hN_psi N hge_psi) (hN_log N hge_log)
      (hN_err1 N hge_err1) (hN_err2 N hge_err2) (hN_wood N hge_wood)
  have hprob_suite : ∀ {Ω' : Type u} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
      (A : Ω' → Matrix (Fin N) (Fin N) ℂ) (hWA : IsAsymptoticWignerMatrix A Q c₁' c₂' c₃'),
      (∀ r : ℕ, 1 ≤ r → ∀ u v : Fin N,
        MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * A ω u v) r Q ∧
        ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * A ω u v‖ ^ r ∂Q ≤ μ' r) →
      Q.real {ω | ¬ (a ≤ eigAsc (A ω) (hWA.isHermitian ω) i ∧
          eigAsc (A ω) (hWA.isHermitian ω) i_m ≤ b)} ≤ (N : ℝ) ^ (-5 : ℝ) ∧
      Q.real {ω | ∃ k : Fin N, (3 : ℝ) < |(hWA.isHermitian ω).eigenvalues k|} ≤
        (N : ℝ) ^ (-5 : ℝ) ∧
      Q.real {ω | ¬ ∀ x ∈ Set.Icc a b, ∀ u : Fin N, ∀ y ∈ Set.Icc η₀ 10,
        ((A ω - (⟨x, y⟩ : ℂ) • 1)⁻¹ u u).im ≤ 2} ≤ (N : ℝ) ^ (-5 : ℝ) := by
    intro Ω' _ Q _ A hWA hMomA
    refine ⟨?_, ?_, ?_⟩
    · refine le_trans (measureReal_mono ?_) (hN_rig N hge_rig Q A hWA hMomA)
      intro ω hω hrig_all; apply hω
      have h1 := abs_le.mp (hrig_all i hi_bulk''1 hi_bulk''2)
      have h2 := abs_le.mp (hrig_all i_m him_bulk''1 him_bulk''2)
      have hε_le : (N : ℝ) ^ (-(1 : ℝ) + 2 * s) ≤ Δ :=
        Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
      exact ⟨by dsimp only [a]; rw [eigAsc_def]; linarith only [h1.1, hε_le],
        by dsimp only [b]; rw [eigAsc_def]; linarith only [h2.2, hε_le]⟩
    · refine le_trans (measureReal_mono ?_) (hN_edge N hge_edge Q A hWA hMomA)
      intro ω ⟨k, hk⟩
      exact ⟨(Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm k, hk⟩
    · refine le_trans (measureReal_mono ?_) (hN_ll N hge_ll Q A hWA hMomA)
      intro ω hω hll_all; apply hω; intro x hx u y hy
      have hη₀_eq : (N : ℝ) ^ (-((1 : ℝ) - 2 * s)) = η₀ := by dsimp only [η₀]; congr 1; ring
      have hz : ‖(A ω - (⟨x, y⟩ : ℂ) • 1)⁻¹ u u -
          resolventTransform (semicircleReal 0 1) ⟨x, y⟩‖ ≤
          (N : ℝ) ^ (s / 2) * localLawPsi N ⟨x, y⟩ :=
        (hll_all ⟨x, y⟩ (hab_in x hx) (hη₀_eq.trans_le hy.1) hy.2).1 u
      have hmsc : (resolventTransform (semicircleReal 0 1) (⟨x, y⟩ : ℂ)).im ≤ 1 :=
        im_resolventTransform_semicircleReal_zero_one_le_one (z := (⟨x, y⟩ : ℂ))
          (lt_of_lt_of_le hη₀_pos hy.1)
      have hsub := (abs_le.mp ((Complex.abs_im_le_norm _).trans (hz.trans (hpsi_le1 _ hy.1)))).2
      simp only [Complex.sub_im] at hsub; linarith only [hsub, hmsc]
  have hW' : IsAsymptoticWignerMatrix H P c₁' c₂' c₃' := by
    rcases (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW with
      ⟨_, _, _, h1, h2, h3, h4, h5, h6, h7, h8⟩
    rw [isAsymptoticWignerMatrix_def]
    refine ⟨hc₁', hc₂', hc₃', h1, h2, h3, h4, h5, fun u ↦ (h6 u).trans
      (div_le_div_of_nonneg_right (by dsimp only [c₃']; linarith only [hc₃, hc₂_pos]) hN_pos.le),
      fun u v huv ↦ le_trans (div_le_div_of_nonneg_right
        ((min_le_left _ _).trans (by linarith only [hc₁])) hN_pos.le) (h7 u v huv),
      fun u v ↦ (h8 u v).trans (div_le_div_of_nonneg_right
        (le_trans (by linarith only [hc₂_pos]) (le_max_left _ _)) hN_pos.le)⟩
  have hMomH' : ∀ r : ℕ, 1 ≤ r → ∀ u v : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω u v) r P ∧
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω u v‖ ^ r ∂P ≤ μ' r := fun r hr u v ↦
    ⟨(hMom r hr u v).1, (hMom r hr u v).2.trans (hμ'_ge_μ r hr)⟩
  have hWt' := isAsymptoticWignerMatrix_gaussianDivisibleMatrix hN1 hW ht0 ht1
  have hMomHt' : ∀ r : ℕ, 1 ≤ r → ∀ u v : Fin N,
      MemLp (fun ωg ↦ ((Real.sqrt N : ℝ) : ℂ) * gaussianDivisibleMatrix H P t ωg u v) r
        (P.prod (gaussianMatrixMeasure N)) ∧
      ∫ ωg, ‖((Real.sqrt N : ℝ) : ℂ) * gaussianDivisibleMatrix H P t ωg u v‖ ^ r
        ∂(P.prod (gaussianMatrixMeasure N)) ≤ μ' r := fun r hr u v ↦
    ⟨(uniformMoments_gaussianDivisibleMatrix hN1 hW ht0 ht1 hMom r hr u v).1,
     (uniformMoments_gaussianDivisibleMatrix hN1 hW ht0 ht1 hMom r hr u v).2.trans
       (hμ'_ge_div r hr)⟩
  have hps_H := hprob_suite P H hW' hMomH'
  have hps_Ht := hprob_suite (P.prod (gaussianMatrixMeasure N))
    (gaussianDivisibleMatrix H P t) hWt' hMomHt'
  have htr_from_diag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] (Q : Measure Ω')
      [IsProbabilityMeasure Q] (A : Ω' → Matrix (Fin N) (Fin N) ℂ),
      Q.real {ω | ¬ ∀ x ∈ Set.Icc a b, ∀ u : Fin N, ∀ y ∈ Set.Icc η₀ 10,
        ((A ω - (⟨x, y⟩ : ℂ) • 1)⁻¹ u u).im ≤ 2} ≤ (N : ℝ) ^ (-5 : ℝ) →
      Q.real {ω | ¬ ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc η₀ 10,
        ((A ω - (⟨x, y⟩ : ℂ) • 1)⁻¹.trace).im ≤ 2 * (N : ℝ)} ≤ (N : ℝ) ^ (-5 : ℝ) := by
    intro Ω' _ Q _ A hdiag
    refine le_trans (measureReal_mono ?_) hdiag
    intro ω hω hd; apply hω; intro x hx y hy
    simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
    exact (Finset.sum_le_sum fun u _ ↦ hd x hx u y hy).trans_eq (by simp [mul_comm])
  have hsm_H := abs_integral_bulkGapTuple_sub_smoothGapTuple_le hW.isHermitian
    ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW).2.2.2.2.1 i hm_lt hO_smooth.continuous
    hCO_nn hCO hLO_nn hLO hab ha2 hb2 hη_pos hℓ_pos hℓ_le_η₀ hη₀_le_half herr
    hps_H.1 hps_H.2.1 (htr_from_diag P H hps_H.2.2)
  have hsm_Ht := abs_integral_bulkGapTuple_sub_smoothGapTuple_le
    (isHermitian_gaussianDivisibleMatrix hW.isHermitian P t)
    ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp hWt').2.2.2.2.1 i hm_lt hO_smooth.continuous
    hCO_nn hCO hLO_nn hLO hab ha2 hb2 hη_pos hℓ_pos hℓ_le_η₀ hη₀_le_half herr
    hps_Ht.1 hps_Ht.2.1 (htr_from_diag (P.prod (gaussianMatrixMeasure N))
      (gaussianDivisibleMatrix H P t) hps_Ht.2.2)
  let P₂ := P.prod (P.prod (gaussianMatrixMeasure N))
  let B_common : ℝ :=
    2 * CO * (3 * (N : ℝ) ^ (-5 : ℝ)) +
    (2 * CO + 10 * C_der * B_der ^ 4) *
      ((μ q + divisibleMomentBound μ q) * (N : ℝ) ^ (-(q : ℝ) / 2) / R ^ q) +
    C_der * B_der ^ 5 / 120 * ((μ 5 + divisibleMomentBound μ 5) * (N : ℝ) ^ (-(5 : ℝ) / 2))
  let B_diag : ℝ := B_common +
    C_der * B_der ^ 2 / 2 * ((c₂ + 1) * t / (N : ℝ)) +
    C_der * B_der ^ 3 / 6 * ((μ 3 + divisibleMomentBound μ 3) * (N : ℝ) ^ (-(3 : ℝ) / 2)) +
    C_der * B_der ^ 4 / 24 * ((μ 4 + divisibleMomentBound μ 4) * (N : ℝ) ^ (-2 : ℝ))
  let B_off : ℝ := B_common +
    C_der * B_der ^ 3 / 6 * ((3 * μ 3 / c₁) * t * (N : ℝ) ^ (-(3 : ℝ) / 2)) +
    C_der * B_der ^ 4 / 24 * ((4 * μ 4 / c₁ + 2 * c₂ + 1) * t * (N : ℝ) ^ (-2 : ℝ))
  have hBoff_nn : 0 ≤ B_off := by
    have hB0 : 0 ≤ B_der := by linarith only [hB1]
    have hμ3 := (hμ 3 (by omega)).le; have hμ4 := (hμ 4 (by omega)).le
    have hμ5 := (hμ 5 (by omega)).le; have hμq := (hμ q (by omega)).le
    have hd5 := (divisibleMomentBound_pos hμ (by omega : 1 ≤ 5)).le
    have hdq := (divisibleMomentBound_pos hμ (by omega : 1 ≤ q)).le
    dsimp only [B_off, B_common]; positivity
  have hlind := abs_integral_smoothGapTuple_telescope (P := P) (H := H) (t := t) hW.isHermitian
    i (a := a) (b := b) (η := η) O (B_diag := B_diag) (B_off := B_off) hBoff_nn fun S p hp ↦ by
      have hps_S := hprob_suite P₂ (hybridMatrix H P t S)
        (isAsymptoticWignerMatrix_hybridMatrix hN1 hW hC ht0 ht1 hMom S)
        (uniformMoments_hybridMatrix hN1 hW ht0 ht1 hMom S)
      have htail_p : P₂.real {ω₂ | R < |hermitianRealCoords (H ω₂.1) p|} ≤ (N : ℝ) ^ (-5 : ℝ) := by
        have hX_meas : Measurable fun ω₂ : Ω × (Ω × (Fin N × Fin N → ℝ)) ↦
            hermitianRealCoords (H ω₂.1) p := (measurable_hermitianRealCoords
          ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW).2.2.2.2.1 p).comp measurable_fst
        have hXq := integral_abs_hermitianRealCoords_pow_le hN1 hMom p q (by omega)
        have hint_tail := integral_indicator_abs_gt_mul_pow_le (k := 0) (q := q) hR_pos
          (Nat.zero_le q) (hXq.1.comp_measurePreserving
            (measurePreserving_fst (μ := P) (ν := P.prod (gaussianMatrixMeasure N)))) hX_meas
        have hrew : (∫ ω₂, (if R < |hermitianRealCoords (H ω₂.1) p| then
            |hermitianRealCoords (H ω₂.1) p| ^ 0 else 0) ∂P₂) =
            P₂.real {ω₂ | R < |hermitianRealCoords (H ω₂.1) p|} := by
          simp_rw [show ∀ ω₂ : Ω × (Ω × (Fin N × Fin N → ℝ)),
              (if R < |hermitianRealCoords (H ω₂.1) p| then
                |hermitianRealCoords (H ω₂.1) p| ^ 0 else 0) =
              {ω₂ | R < |hermitianRealCoords (H ω₂.1) p|}.indicator (fun _ ↦ (1 : ℝ)) ω₂ from
            fun ω₂ ↦ by by_cases h : R < |hermitianRealCoords (H ω₂.1) p| <;> simp [h]]
          have hm : MeasurableSet {ω₂ : Ω × (Ω × (Fin N × Fin N → ℝ)) |
              R < |hermitianRealCoords (H ω₂.1) p|} :=
            measurableSet_lt measurable_const (continuous_abs.measurable.comp hX_meas)
          rw [integral_indicator_const _ hm, smul_eq_mul, mul_one]
        simp only [Function.comp_apply, Nat.sub_zero] at hint_tail
        dsimp only [P₂] at hrew ⊢; rw [hrew] at hint_tail
        have hq_int : ∫ ω₂, |hermitianRealCoords (H ω₂.1) p| ^ q ∂P₂ ≤
            μ q * (N : ℝ) ^ (-(q : ℝ) / 2) := by
          dsimp only [P₂]
          rw [integral_fun_fst (μ := P) (ν := P.prod (gaussianMatrixMeasure N))
            (f := fun ω ↦ |hermitianRealCoords (H ω) p| ^ q), probReal_univ, one_smul]
          exact hXq.2
        have hRq : (N : ℝ) ^ (-(q : ℝ) / 2) / R ^ q ≤ (N : ℝ) ^ (-6 : ℝ) := by
          have hRq_eq : (N : ℝ) ^ (-(q : ℝ) / 2) / R ^ q =
              (N : ℝ) ^ (-(10 * (q : ℝ) * s)) := by
            dsimp only [R]
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le, ← Real.rpow_sub hN_pos]
            congr 1; ring
          rw [hRq_eq]; exact Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
        calc P₂.real {ω₂ | R < |hermitianRealCoords (H ω₂.1) p|}
            ≤ (μ q * (N : ℝ) ^ (-(q : ℝ) / 2)) / R ^ q :=
              hint_tail.trans (div_le_div_of_nonneg_right hq_int (pow_nonneg hR_pos.le q))
          _ = μ q * ((N : ℝ) ^ (-(q : ℝ) / 2) / R ^ q) := mul_div_assoc _ _ _
          _ ≤ μ q * (N : ℝ) ^ (-6 : ℝ) := mul_le_mul_of_nonneg_left hRq (hμ q (by omega)).le
          _ ≤ (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-6 : ℝ) :=
              mul_le_mul_of_nonneg_right (hN_tail N hge_tail) (Real.rpow_nonneg hN_pos.le _)
          _ = (N : ℝ) ^ (-5 : ℝ) := by rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      have hbad_S : P₂.real {ω₂ | ¬ GoodMatrix a b η (2 * M₀) (baseMatrix H P t S p ω₂)} ≤
          3 * (N : ℝ) ^ (-5 : ℝ) := by
        have hRM : 0 ≤ R * M₀ := mul_nonneg hR_pos.le (by linarith only [hM₀_ge1])
        have hWood4 : 4 * R * M₀ ≤ 1 := by
          dsimp only [R, M₀] at hRM ⊢; linarith only [hWood8, hRM]
        have h := prob_not_goodMatrix_baseMatrix_le hN1 S p hp ha2 hb2 hη_pos hη_le_η₀
          hη₀_le_half hM₀_ge1 hM₀_ge hWood4 hps_S.2.2 hps_S.2.1 htail_p
        dsimp only [P₂, a, b, Δ, i_m, M₀]; linarith only [h]
      have hDer_p : ∀ (A : Matrix (Fin N) (Fin N) ℂ), A.IsHermitian → ∀ (s : ℝ),
          GoodMatrix a b η (4 * M₀) (A + s • hermitianDir p) → ∀ k ≤ 5,
            |iteratedDeriv k (fun y ↦ O (smoothGapTuple (A + y • hermitianDir p) i m a b η)) s| ≤
              C_der * B_der ^ k := fun A hA u hgs k hk ↦ by
        refine (hDer_all A hA i p hab hη_pos (by linarith only [hM₀_ge1]) hgs.1 hgs.2 k hk).trans ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hBder_ge k) hC_der_nn
      have hst := abs_integral_smoothGapTuple_step_le hN1 hW hC ht0 ht1 hMom i S p hp hq
        hO_smooth hCO_nn hCO hC_der_nn hDer_p hη_pos hM₀_ge1 hR_pos hWood8 hB1 hbad_S
      split_ifs at hst ⊢ with heq
      · dsimp only [B_diag, B_common]; linarith only [hst]
      · dsimp only [B_off, B_common]; linarith only [hst]
  have hmax_le : max η₀ (b - a + 2 * ℓ) ≤ 5 * Δ := by
    have hη₀_le_Δ : η₀ ≤ Δ := Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
    have hℓ_le_Δ : ℓ ≤ Δ := Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
    have hΔ_pos : 0 < Δ := Real.rpow_pos_of_pos hN_pos _
    exact max_le (by linarith only [hη₀_le_Δ, hΔ_pos])
      (by dsimp only [a, b, Δ] at hℓ_le_Δ ⊢; linarith only [hbma_le, hℓ_le_Δ])
  have hsm_det : 8 * (N : ℝ) ^ 2 * max η₀ (b - a + 2 * ℓ) * ℓ ≤ 40 * (N : ℝ) ^ (-5 * s) := by
    calc 8 * (N : ℝ) ^ 2 * max η₀ (b - a + 2 * ℓ) * ℓ
        ≤ 8 * (N : ℝ) ^ 2 * (5 * Δ) * ℓ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_le (by positivity)) hℓ_pos.le
      _ = 40 * ((N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 5 * s) *
            (N : ℝ) ^ (-(1 : ℝ) - 10 * s)) := by dsimp only [Δ, ℓ]; rw [Real.rpow_two]; ring
      _ = 40 * (N : ℝ) ^ (-5 * s) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 2; ring
  have hsm_sum : 2 * (LO * (8 * (N : ℝ) ^ 2 * max η₀ (b - a + 2 * ℓ) * ℓ) +
        2 * CO * ((N : ℝ) ^ (-5 : ℝ) + (N : ℝ) ^ (-5 : ℝ) + (N : ℝ) ^ (-5 : ℝ))) ≤
      C_sm * (N : ℝ) ^ (-5 * s) := by
    have h5le : (N : ℝ) ^ (-5 : ℝ) ≤ (N : ℝ) ^ (-5 * s) :=
      Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hsm_det hLO_nn
    have h2 := mul_le_mul_of_nonneg_left h5le hCO_nn
    dsimp only [C_sm]; linarith only [h1, h2]
  have hlind_bound : (N : ℝ) * B_diag + (N : ℝ) ^ 2 * B_off ≤
      (C_bad + C_mom) * (N : ℝ) ^ (-5 * s) :=
    lindeberg_numeric_bound hN1024 hs0 hs1 hqs hsτ ht_tau hc₁ hc₂_pos hCO_nn hC_der_nn
      (hμ 3 (by omega)).le (hμ 4 (by omega)).le (hμ 5 (by omega)).le (hμ q (by omega)).le
      (divisibleMomentBound_pos hμ (by omega)).le (divisibleMomentBound_pos hμ (by omega)).le
      (divisibleMomentBound_pos hμ (by omega)).le (divisibleMomentBound_pos hμ (by omega)).le
  set EH := ∫ ω, O (bulkGapTuple (H ω) (hW.isHermitian ω) i m) ∂P
  set EHs := ∫ ω, O (smoothGapTuple (H ω) i m a b η) ∂P
  set EHt := ∫ ωg, O (bulkGapTuple (gaussianDivisibleMatrix H P t ωg)
      (isHermitian_gaussianDivisibleMatrix hW.isHermitian P t ωg) i m)
      ∂(P.prod (gaussianMatrixMeasure N))
  set EHts := ∫ ωg, O (smoothGapTuple (gaussianDivisibleMatrix H P t ωg) i m a b η)
      ∂(P.prod (gaussianMatrixMeasure N))
  have htri : |EH - EHt| ≤ |EH - EHs| + |EHts - EHs| + |EHt - EHts| := by
    have h1 := abs_sub_le EH EHs EHt; have h2 := abs_sub_le EHs EHts EHt
    rw [abs_sub_comm EHs EHts, abs_sub_comm EHts EHt] at h2; linarith only [h1, h2]
  have hfin := hN_fin N hge_fin
  calc |EH - EHt|
      ≤ (C_sm + C_bad + C_mom) * (N : ℝ) ^ (-5 * s) := by
        have hsum := add_le_add (add_le_add hsm_H (hlind.trans hlind_bound)) hsm_Ht
        dsimp only [a, b, Δ] at hsm_sum; linarith only [htri, hsum, hsm_sum]
    _ ≤ (N : ℝ) ^ s * (N : ℝ) ^ (-5 * s) :=
        mul_le_mul_of_nonneg_right (by linarith only [hfin]) (by positivity)
    _ = (N : ℝ) ^ (-ε) := by rw [← Real.rpow_add hN_pos]; congr 1; dsimp only [s]; ring

end MainTheorem
end PaperLib.ProbabilityTheory
end
