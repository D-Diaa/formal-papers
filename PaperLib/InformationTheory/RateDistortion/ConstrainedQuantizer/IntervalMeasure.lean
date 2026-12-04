module

public import PaperLib.InformationTheory.RateDistortion.ConstrainedQuantizer.Basic
public import PaperLib.InformationTheory.RateDistortion.ConstrainedQuantizer.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Uniform Interval Probability Measure and Base-Case Constrained Quantizers

Uniform probability measure on `[A, B] ⊆ ℝ` together with exact constrained quadratic
quantization formulas in the non-overlapping and `1`-point overlapping regimes:

1. **Uniform interval probability measure**: definition and definitional unfolding of
   `intervalUniformMeasure A B`, specialization
   `intervalUniformMeasure 0 1 = unitIntervalUniformMeasure`, probability-measure verification,
   positive measure on nonempty open subintervals of `[A, B]`, finite $p$-th moments for all
   `p : ℝ≥0∞`, and interval-integral formulas for `constrainedDistortion`.
2. **Non-overlapping and $1$-point overlapping regimes**: exact error and optimal-set
   characterization when `B ≤ d` (optimal codebooks satisfy `d ∈ γ`, uniquely `{d}` for `n = 1`),
   when `e ≤ A` (optimal codebooks satisfy `e ∈ γ`, uniquely `{e}` for `n = 1`), and when `n = 1`
   with `d < B` and `A < e` (unique midpoint projection onto `[d, e]`).

## Main declarations

- `PaperLib.InformationTheory.intervalUniformMeasure`,
  `PaperLib.InformationTheory.isProbabilityMeasure_intervalUniformMeasure`,
  `PaperLib.InformationTheory.intervalUniformMeasure_real_univ`,
  `PaperLib.InformationTheory.intervalUniformMeasure_Ioo_pos`,
  `PaperLib.InformationTheory.hasFiniteMoment_intervalUniformMeasure`,
  `PaperLib.InformationTheory.constrainedDistortion_intervalUniformMeasure`,
  `PaperLib.InformationTheory.constrainedDistortion_intervalUniformMeasure_singleton`.
- `PaperLib.InformationTheory.constrainedQuantizationError_intervalUniformMeasure_of_le_left`,
  `PaperLib.InformationTheory.isConstrainedOptimalSet_intervalUniformMeasure_of_le_left`,
  `PaperLib.InformationTheory.isConstrainedOptimalSet_one_intervalUniformMeasure_of_le_left`,
  `PaperLib.InformationTheory.constrainedQuantizationError_intervalUniformMeasure_of_right_le`,
  `PaperLib.InformationTheory.isConstrainedOptimalSet_intervalUniformMeasure_of_right_le`,
  `PaperLib.InformationTheory.isConstrainedOptimalSet_one_intervalUniformMeasure_of_right_le`,
  `PaperLib.InformationTheory.constrainedQuantizationError_one_intervalUniformMeasure`,
  `PaperLib.InformationTheory.isConstrainedOptimalSet_one_intervalUniformMeasure`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

noncomputable section

namespace PaperLib.InformationTheory

/-! ### Uniform Probability Measure on `[A, B]` -/

section UniformMeasure

/-- The uniform probability measure on the compact interval `[A, B] ⊆ ℝ`. -/
def intervalUniformMeasure (A B : ℝ) : Measure ℝ :=
  ((1 : ℝ≥0∞) / ENNReal.ofReal (B - A)) • volume.restrict (Set.Icc A B)

/-- Definitional unfolding of `PaperLib.InformationTheory.intervalUniformMeasure`. -/
theorem intervalUniformMeasure_def (A B : ℝ) :
    intervalUniformMeasure A B =
      ((1 : ℝ≥0∞) / ENNReal.ofReal (B - A)) • volume.restrict (Set.Icc A B) := by rfl

/-- Specialization of `intervalUniformMeasure` to `[0, 1]` equals `unitIntervalUniformMeasure`. -/
@[simp, grind =]
theorem intervalUniformMeasure_zero_one :
    intervalUniformMeasure 0 1 = unitIntervalUniformMeasure := by
  rw [intervalUniformMeasure_def, unitIntervalUniformMeasure_def, sub_zero, ENNReal.ofReal_one,
    div_one, one_smul]

/-- For `A < B`, `intervalUniformMeasure A B` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_intervalUniformMeasure {A B : ℝ} (hAB : A < B) :
    IsProbabilityMeasure (intervalUniformMeasure A B) := by
  refine ⟨?_⟩
  have hpos : 0 < B - A := sub_pos.2 hAB
  rw [intervalUniformMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc]
  exact ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top

/-- For `A < B`, `intervalUniformMeasure A B` has total real mass `1`. -/
@[simp, grind =]
theorem intervalUniformMeasure_real_univ {A B : ℝ} (hAB : A < B) :
    (intervalUniformMeasure A B).real Set.univ = 1 := by
  have : IsProbabilityMeasure (intervalUniformMeasure A B) :=
    isProbabilityMeasure_intervalUniformMeasure hAB
  simp

/-- Any nonempty open subinterval `(a, b) ⊆ [A, B]` has strictly positive `intervalUniformMeasure`.
-/
theorem intervalUniformMeasure_Ioo_pos {A B a b : ℝ} (hAa : A ≤ a) (hab : a < b)
    (hbB : b ≤ B) :
    0 < intervalUniformMeasure A B (Set.Ioo a b) := by
  have hsub : Set.Ioo a b ⊆ Set.Icc A B := fun _ hx ↦ ⟨hAa.trans hx.1.le, hx.2.le.trans hbB⟩
  rw [intervalUniformMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.2 hsub, Real.volume_Ioo]
  exact ENNReal.mul_pos (ENNReal.div_ne_zero.2 ⟨one_ne_zero, ENNReal.ofReal_ne_top⟩)
    (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'

/-- For `A < B`, `intervalUniformMeasure A B` has finite `p`-th moment for every `p : ℝ≥0∞`. -/
theorem hasFiniteMoment_intervalUniformMeasure {A B : ℝ} (hAB : A < B) (p : ℝ≥0∞) :
    TauCeti.HasFiniteMoment p (intervalUniformMeasure A B) := by
  have : IsProbabilityMeasure (intervalUniformMeasure A B) :=
    isProbabilityMeasure_intervalUniformMeasure hAB
  refine TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (s := Set.Icc A B) 0
    isCompact_Icc.isBounded ?_
  rw [ae_iff, intervalUniformMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_Icc,
    show {a : ℝ | a ∉ Set.Icc A B} ∩ Set.Icc A B = ∅ by ext; simp, measure_empty, mul_zero]

/-- Explicit interval-integral expression for `constrainedDistortion 2` under
`intervalUniformMeasure A B` (`A < B`). -/
theorem constrainedDistortion_intervalUniformMeasure {A B : ℝ} (hAB : A < B) (γ : Finset ℝ) :
    constrainedDistortion 2 (intervalUniformMeasure A B) γ =
      (1 / (B - A)) * ∫ x in A..B, Metric.infDist x (γ : Set ℝ) ^ (2 : ℝ) := by
  have hpos : 0 < B - A := sub_pos.2 hAB
  rw [constrainedDistortion_def, intervalUniformMeasure_def, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofReal hpos.le,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hAB.le]

/-- Exact quadratic distortion of a singleton `{u}` under `intervalUniformMeasure A B` (`A < B`). -/
theorem constrainedDistortion_intervalUniformMeasure_singleton {A B : ℝ} (hAB : A < B) (u : ℝ) :
    constrainedDistortion 2 (intervalUniformMeasure A B) {u} =
      (u - (A + B) / 2) ^ 2 + (B - A) ^ 2 / 12 := by
  rw [constrainedDistortion_intervalUniformMeasure hAB]
  have hfun : (fun x : ℝ ↦ Metric.infDist x (({u} : Finset ℝ) : Set ℝ) ^ (2 : ℝ)) =
      fun x : ℝ ↦ (x - u) ^ 2 := by
    ext x
    simp [Real.dist_eq]
  rw [hfun, intervalIntegral_sub_sq_eq]
  have hne : B - A ≠ 0 := (sub_pos.2 hAB).ne'
  field_simp [hne]
  ring

end UniformMeasure

/-! ### Non-Overlapping and One-Point Overlapping Regimes -/

section NonOverlappingAndOnePoint

private theorem infDist_eq_min_sub_of_le {γ : Finset ℝ} (hγ : γ.Nonempty) {x : ℝ}
    (hle : ∀ a ∈ γ, x ≤ a) :
    Metric.infDist x (γ : Set ℝ) = γ.min' hγ - x := by
  rw [infDist_coe_finset_eq_inf' x hγ]
  refine le_antisymm ?_ ?_
  · have hm : γ.min' hγ ∈ γ := Finset.min'_mem γ hγ
    calc γ.inf' hγ (fun a ↦ dist x a) ≤ dist x (γ.min' hγ) := Finset.inf'_le _ hm
      _ = γ.min' hγ - x := by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (hle _ hm))]; ring
  · refine Finset.le_inf' hγ _ fun a ha ↦ ?_
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (hle a ha))]
    linarith [Finset.min'_le γ a ha]

private theorem infDist_eq_sub_max_of_ge {γ : Finset ℝ} (hγ : γ.Nonempty) {x : ℝ}
    (hle : ∀ a ∈ γ, a ≤ x) :
    Metric.infDist x (γ : Set ℝ) = x - γ.max' hγ := by
  rw [infDist_coe_finset_eq_inf' x hγ]
  refine le_antisymm ?_ ?_
  · have hm : γ.max' hγ ∈ γ := Finset.max'_mem γ hγ
    calc γ.inf' hγ (fun a ↦ dist x a) ≤ dist x (γ.max' hγ) := Finset.inf'_le _ hm
      _ = x - γ.max' hγ := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hle _ hm))]
  · refine Finset.le_inf' hγ _ fun a ha ↦ ?_
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hle a ha))]
    linarith [Finset.le_max' γ a ha]

private theorem constrainedDistortion_intervalUniformMeasure_of_le_left {A B d e : ℝ}
    (hAB : A < B) (hBd : B ≤ d) {γ : Finset ℝ} (hγ : γ.Nonempty)
    (hγS : (γ : Set ℝ) ⊆ Set.Icc d e) :
    constrainedDistortion 2 (intervalUniformMeasure A B) γ =
      (γ.min' hγ - (A + B) / 2) ^ 2 + (B - A) ^ 2 / 12 := by
  have hcongr : Set.EqOn (fun x : ℝ ↦ Metric.infDist x (γ : Set ℝ) ^ (2 : ℝ))
      (fun x : ℝ ↦ Metric.infDist x (({γ.min' hγ} : Finset ℝ) : Set ℝ) ^ (2 : ℝ))
      (Set.uIcc A B) := by
    intro x hx
    rw [Set.uIcc_of_le hAB.le] at hx
    dsimp only
    rw [infDist_eq_min_sub_of_le hγ fun a ha ↦ hx.2.trans (hBd.trans (hγS ha).1)]
    simp only [Finset.coe_singleton, Metric.infDist_singleton, Real.rpow_two, Real.dist_eq, sq_abs]
    ring
  rw [constrainedDistortion_intervalUniformMeasure hAB,
    intervalIntegral.integral_congr hcongr,
    ← constrainedDistortion_intervalUniformMeasure hAB {γ.min' hγ},
    constrainedDistortion_intervalUniformMeasure_singleton hAB]

private theorem constrainedDistortion_intervalUniformMeasure_of_right_le {A B d e : ℝ}
    (hAB : A < B) (heA : e ≤ A) {γ : Finset ℝ} (hγ : γ.Nonempty)
    (hγS : (γ : Set ℝ) ⊆ Set.Icc d e) :
    constrainedDistortion 2 (intervalUniformMeasure A B) γ =
      (γ.max' hγ - (A + B) / 2) ^ 2 + (B - A) ^ 2 / 12 := by
  have hcongr : Set.EqOn (fun x : ℝ ↦ Metric.infDist x (γ : Set ℝ) ^ (2 : ℝ))
      (fun x : ℝ ↦ Metric.infDist x (({γ.max' hγ} : Finset ℝ) : Set ℝ) ^ (2 : ℝ))
      (Set.uIcc A B) := by
    intro x hx
    rw [Set.uIcc_of_le hAB.le] at hx
    dsimp only
    rw [infDist_eq_sub_max_of_ge hγ fun a ha ↦ (hγS ha).2.trans (heA.trans hx.1)]
    simp only [Finset.coe_singleton, Metric.infDist_singleton, Real.rpow_two, Real.dist_eq, sq_abs]
  rw [constrainedDistortion_intervalUniformMeasure hAB,
    intervalIntegral.integral_congr hcongr,
    ← constrainedDistortion_intervalUniformMeasure hAB {γ.max' hγ},
    constrainedDistortion_intervalUniformMeasure_singleton hAB]

/-- Minimum `n`-point quadratic quantization error for `intervalUniformMeasure A B` on `[d, e]`
when `B ≤ d`: `V_{n,2} = (d - (A + B) / 2)^2 + (B - A)^2 / 12`. -/
theorem constrainedQuantizationError_intervalUniformMeasure_of_le_left {n : ℕ} (hn : 1 ≤ n)
    {A B d e : ℝ} (hAB : A < B) (hde : d ≤ e) (hBd : B ≤ d) :
    constrainedQuantizationError n 2 (intervalUniformMeasure A B) (Set.Icc d e) =
      (d - (A + B) / 2) ^ 2 + (B - A) ^ 2 / 12 := by
  have hS_ne : (Set.Icc d e).Nonempty := ⟨d, Set.left_mem_Icc.2 hde⟩
  refine le_antisymm ?_ ?_
  · refine (constrainedQuantizationError_le (Finset.singleton_nonempty d)
      (by rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact Set.left_mem_Icc.2 hde)
      (by simpa using hn)).trans_eq ?_
    exact constrainedDistortion_intervalUniformMeasure_singleton hAB d
  · refine le_constrainedQuantizationError hn hS_ne fun γ hγ hγS _ ↦ ?_
    rw [constrainedDistortion_intervalUniformMeasure_of_le_left hAB hBd hγ hγS]
    have hd_le : d ≤ γ.min' hγ := (hγS (Finset.min'_mem γ hγ)).1
    nlinarith [show (A + B) / 2 < d by linarith]

/-- Optimal `n`-point codebook characterization for `intervalUniformMeasure A B` on `[d, e]` when
`B ≤ d`: `γ` is optimal iff `γ ⊆ [d, e]`, `γ.card ≤ n`, and `d ∈ γ`. -/
theorem isConstrainedOptimalSet_intervalUniformMeasure_of_le_left {n : ℕ} (hn : 1 ≤ n)
    {A B d e : ℝ} (hAB : A < B) (hde : d ≤ e) (hBd : B ≤ d) (γ : Finset ℝ) :
    IsConstrainedOptimalSet n 2 (intervalUniformMeasure A B) (Set.Icc d e) γ ↔
      (γ : Set ℝ) ⊆ Set.Icc d e ∧ γ.card ≤ n ∧ d ∈ γ := by
  rw [isConstrainedOptimalSet_iff,
    constrainedQuantizationError_intervalUniformMeasure_of_le_left hn hAB hde hBd]
  constructor
  · rintro ⟨hγ, hγS, hγcard, hdist⟩
    rw [constrainedDistortion_intervalUniformMeasure_of_le_left hAB hBd hγ hγS] at hdist
    have hd_le : d ≤ γ.min' hγ := (hγS (Finset.min'_mem γ hγ)).1
    have hmin_eq : γ.min' hγ = d := by
      have hfac : (γ.min' hγ - d) * (γ.min' hγ + d - (A + B)) = 0 := by linarith
      rcases mul_eq_zero.1 hfac with h0 | h0 <;> linarith
    exact ⟨hγS, hγcard, hmin_eq ▸ Finset.min'_mem γ hγ⟩
  · rintro ⟨hγS, hγcard, hdγ⟩
    have hγ : γ.Nonempty := ⟨d, hdγ⟩
    refine ⟨hγ, hγS, hγcard, ?_⟩
    rw [constrainedDistortion_intervalUniformMeasure_of_le_left hAB hBd hγ hγS,
      le_antisymm (Finset.min'_le γ d hdγ) (hγS (Finset.min'_mem γ hγ)).1]

/-- For `n = 1` and `B ≤ d`, `{d}` is the unique optimal constrained quantizer on `[d, e]`. -/
theorem isConstrainedOptimalSet_one_intervalUniformMeasure_of_le_left {A B d e : ℝ} (hAB : A < B)
    (hde : d ≤ e) (hBd : B ≤ d) (γ : Finset ℝ) :
    IsConstrainedOptimalSet 1 2 (intervalUniformMeasure A B) (Set.Icc d e) γ ↔ γ = {d} := by
  rw [isConstrainedOptimalSet_intervalUniformMeasure_of_le_left le_rfl hAB hde hBd]
  constructor
  · rintro ⟨_, hcard, hdγ⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (le_antisymm hcard (Finset.card_pos.2 ⟨d, hdγ⟩))
    rw [Finset.mem_singleton] at hdγ
    rw [hdγ]
  · rintro rfl
    exact ⟨by rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact Set.left_mem_Icc.2 hde,
      le_rfl, Finset.mem_singleton_self d⟩

/-- Minimum `n`-point quadratic quantization error for `intervalUniformMeasure A B` on `[d, e]`
when `e ≤ A`: `V_{n,2} = ((A + B) / 2 - e)^2 + (B - A)^2 / 12`. -/
theorem constrainedQuantizationError_intervalUniformMeasure_of_right_le {n : ℕ} (hn : 1 ≤ n)
    {A B d e : ℝ} (hAB : A < B) (hde : d ≤ e) (heA : e ≤ A) :
    constrainedQuantizationError n 2 (intervalUniformMeasure A B) (Set.Icc d e) =
      ((A + B) / 2 - e) ^ 2 + (B - A) ^ 2 / 12 := by
  have hS_ne : (Set.Icc d e).Nonempty := ⟨e, Set.right_mem_Icc.2 hde⟩
  refine le_antisymm ?_ ?_
  · refine (constrainedQuantizationError_le (Finset.singleton_nonempty e)
      (by rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact Set.right_mem_Icc.2 hde)
      (by simpa using hn)).trans_eq ?_
    rw [constrainedDistortion_intervalUniformMeasure_singleton hAB e]
    ring
  · refine le_constrainedQuantizationError hn hS_ne fun γ hγ hγS _ ↦ ?_
    rw [constrainedDistortion_intervalUniformMeasure_of_right_le hAB heA hγ hγS]
    have hmax_le : γ.max' hγ ≤ e := (hγS (Finset.max'_mem γ hγ)).2
    have hsq : ((A + B) / 2 - e) ^ 2 ≤ (γ.max' hγ - (A + B) / 2) ^ 2 := by
      nlinarith [show e < (A + B) / 2 by linarith]
    linarith

/-- Optimal `n`-point codebook characterization for `intervalUniformMeasure A B` on `[d, e]` when
`e ≤ A`: `γ` is optimal iff `γ ⊆ [d, e]`, `γ.card ≤ n`, and `e ∈ γ`. -/
theorem isConstrainedOptimalSet_intervalUniformMeasure_of_right_le {n : ℕ} (hn : 1 ≤ n)
    {A B d e : ℝ} (hAB : A < B) (hde : d ≤ e) (heA : e ≤ A) (γ : Finset ℝ) :
    IsConstrainedOptimalSet n 2 (intervalUniformMeasure A B) (Set.Icc d e) γ ↔
      (γ : Set ℝ) ⊆ Set.Icc d e ∧ γ.card ≤ n ∧ e ∈ γ := by
  rw [isConstrainedOptimalSet_iff,
    constrainedQuantizationError_intervalUniformMeasure_of_right_le hn hAB hde heA]
  constructor
  · rintro ⟨hγ, hγS, hγcard, hdist⟩
    rw [constrainedDistortion_intervalUniformMeasure_of_right_le hAB heA hγ hγS] at hdist
    have hmax_le : γ.max' hγ ≤ e := (hγS (Finset.max'_mem γ hγ)).2
    have hmax_eq : γ.max' hγ = e := by
      have hfac : (e - γ.max' hγ) * ((A + B) - (γ.max' hγ + e)) = 0 := by linarith
      rcases mul_eq_zero.1 hfac with h0 | h0 <;> linarith
    exact ⟨hγS, hγcard, hmax_eq ▸ Finset.max'_mem γ hγ⟩
  · rintro ⟨hγS, hγcard, heγ⟩
    have hγ : γ.Nonempty := ⟨e, heγ⟩
    refine ⟨hγ, hγS, hγcard, ?_⟩
    rw [constrainedDistortion_intervalUniformMeasure_of_right_le hAB heA hγ hγS,
      le_antisymm (hγS (Finset.max'_mem γ hγ)).2 (Finset.le_max' γ e heγ)]
    ring

/-- For `n = 1` and `e ≤ A`, `{e}` is the unique optimal constrained quantizer on `[d, e]`. -/
theorem isConstrainedOptimalSet_one_intervalUniformMeasure_of_right_le {A B d e : ℝ} (hAB : A < B)
    (hde : d ≤ e) (heA : e ≤ A) (γ : Finset ℝ) :
    IsConstrainedOptimalSet 1 2 (intervalUniformMeasure A B) (Set.Icc d e) γ ↔ γ = {e} := by
  rw [isConstrainedOptimalSet_intervalUniformMeasure_of_right_le le_rfl hAB hde heA]
  constructor
  · rintro ⟨_, hcard, heγ⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (le_antisymm hcard (Finset.card_pos.2 ⟨e, heγ⟩))
    rw [Finset.mem_singleton] at heγ
    rw [heγ]
  · rintro rfl
    exact ⟨by rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact Set.right_mem_Icc.2 hde,
      le_rfl, Finset.mem_singleton_self e⟩

private theorem intervalUniformOne_proj_mem {d e μ : ℝ} (hde : d ≤ e) :
    min (max μ d) e ∈ Set.Icc d e :=
  ⟨le_min (le_max_right _ _) hde, min_le_right _ _⟩

private theorem intervalUniformOne_proj_sq_le {d e μ u : ℝ} (hde : d ≤ e)
    (hu : u ∈ Set.Icc d e) :
    (min (max μ d) e - μ) ^ 2 ≤ (u - μ) ^ 2 := by
  rcases le_or_gt μ d with hμd | hdμ
  · rw [max_eq_right hμd, min_eq_left hde]; nlinarith [hu.1]
  · rcases le_or_gt e μ with heμ | hμe
    · rw [max_eq_left hdμ.le, min_eq_right heμ]; nlinarith [hu.2]
    · rw [max_eq_left hdμ.le, min_eq_left hμe.le, sub_self, zero_pow two_ne_zero]
      exact sq_nonneg _

private theorem intervalUniformOne_proj_sq_eq_iff {d e μ u : ℝ} (hde : d ≤ e)
    (hu : u ∈ Set.Icc d e) :
    (u - μ) ^ 2 = (min (max μ d) e - μ) ^ 2 ↔ u = min (max μ d) e := by
  constructor
  · intro h
    rcases le_or_gt μ d with hμd | hdμ
    · rw [max_eq_right hμd, min_eq_left hde] at h ⊢
      have hfac : (u - d) * (u + d - 2 * μ) = 0 := by linarith
      rcases mul_eq_zero.1 hfac with h0 | h0 <;> linarith [hu.1]
    · rcases le_or_gt e μ with heμ | hμe
      · rw [max_eq_left hdμ.le, min_eq_right heμ] at h ⊢
        have hfac : (e - u) * (2 * μ - (u + e)) = 0 := by linarith
        rcases mul_eq_zero.1 hfac with h0 | h0 <;> linarith [hu.2]
      · rw [max_eq_left hdμ.le, min_eq_left hμe.le] at h ⊢
        rw [sub_self, zero_pow two_ne_zero] at h
        exact sub_eq_zero.1 (sq_eq_zero_iff.1 h)
  · rintro rfl; rfl

/-- Minimum `1`-point quadratic quantization error for `intervalUniformMeasure A B` on `[d, e]`. -/
theorem constrainedQuantizationError_one_intervalUniformMeasure {A B d e : ℝ}
    (hAB : A < B) (hde : d ≤ e) :
    constrainedQuantizationError 1 2 (intervalUniformMeasure A B) (Set.Icc d e) =
      (min (max ((A + B) / 2) d) e - (A + B) / 2) ^ 2 + (B - A) ^ 2 / 12 := by
  have hS_ne : (Set.Icc d e).Nonempty := ⟨d, Set.left_mem_Icc.2 hde⟩
  let a₁ := min (max ((A + B) / 2) d) e
  refine le_antisymm ?_ ?_
  · refine (constrainedQuantizationError_le (Finset.singleton_nonempty a₁)
      (by rw [Finset.coe_singleton, Set.singleton_subset_iff]
          exact intervalUniformOne_proj_mem hde) le_rfl).trans_eq ?_
    exact constrainedDistortion_intervalUniformMeasure_singleton hAB a₁
  · refine le_constrainedQuantizationError Nat.one_pos hS_ne fun γ hγ hγS hγcard ↦ ?_
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 (le_antisymm hγcard (Finset.Nonempty.card_pos hγ))
    rw [constrainedDistortion_intervalUniformMeasure_singleton hAB u]
    linarith [intervalUniformOne_proj_sq_le (μ := (A + B) / 2) hde
      (hγS (Finset.mem_singleton_self u))]

/-- Unique `1`-point optimal constrained quantizer for `intervalUniformMeasure A B` on `[d, e]`:
`γ = {min (max ((A + B) / 2) d) e}`. -/
theorem isConstrainedOptimalSet_one_intervalUniformMeasure {A B d e : ℝ} (hAB : A < B)
    (hde : d ≤ e) (γ : Finset ℝ) :
    IsConstrainedOptimalSet 1 2 (intervalUniformMeasure A B) (Set.Icc d e) γ ↔
      γ = {min (max ((A + B) / 2) d) e} := by
  let a₁ := min (max ((A + B) / 2) d) e
  rw [isConstrainedOptimalSet_iff,
    constrainedQuantizationError_one_intervalUniformMeasure hAB hde]
  constructor
  · rintro ⟨hγ, hγS, hγcard, hdist⟩
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 (le_antisymm hγcard (Finset.Nonempty.card_pos hγ))
    rw [constrainedDistortion_intervalUniformMeasure_singleton hAB u] at hdist
    have hsq : (u - (A + B) / 2) ^ 2 = (a₁ - (A + B) / 2) ^ 2 := by linarith
    rw [(intervalUniformOne_proj_sq_eq_iff hde (hγS (Finset.mem_singleton_self u))).1 hsq]
  · rintro rfl
    refine ⟨Finset.singleton_nonempty a₁, ?_, le_rfl, ?_⟩
    · rw [Finset.coe_singleton, Set.singleton_subset_iff]
      exact intervalUniformOne_proj_mem hde
    · exact constrainedDistortion_intervalUniformMeasure_singleton hAB a₁

end NonOverlappingAndOnePoint

end PaperLib.InformationTheory

end
