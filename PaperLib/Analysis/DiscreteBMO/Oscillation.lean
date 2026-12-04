module

public import PaperLib.Analysis.DiscreteHarmonic.SymmCube

/-!
# Discrete Mean Oscillation and Sharp Maximal Operator on `ℤ`

Discrete interval averages `discreteIntervalAvg`, discrete mean oscillation `discreteMeanOsc` on
finite subsets of `ℤ`, and the discrete sharp maximal operator `M^#` over nonempty discrete
intervals, including algebraic, order, and `|a|` comparison APIs.

## Main declarations

* `MeasureTheory.discreteIntervalAvg`: discrete interval average `|J|⁻¹ ∑_{k ∈ J} a(k)` (defaulting
  to `0` on the empty finset), with evaluation, linearity, and absolute-value bounds.
* `MeasureTheory.discreteMeanOsc`: discrete mean oscillation `|J|⁻¹ ∑_{k ∈ J} |a(k) - a_J|`, with
  nonnegativity, constant invariance, homogeneity, subadditivity, `|a|` comparison
  (`MeasureTheory.discreteMeanOsc_abs_le_two_mul`), and infimum comparison
  (`MeasureTheory.discreteMeanOsc_le_two_mul_inf`).
* `MeasureTheory.discreteSharpMaximalENorm`, `MeasureTheory.discreteSharpMaximal`: the `ℝ≥0∞`-valued
  and real-valued discrete sharp maximal operators `M^# a(m) = sup_{m ∈ J} osc_J(a)` over discrete
  intervals containing `m`, with supremum interface, constant invariance, homogeneity,
  subadditivity, and `|a|` comparisons (`MeasureTheory.discreteSharpMaximalENorm_abs_le_two_mul`,
  `MeasureTheory.discreteSharpMaximalENorm_abs_eq_of_nonneg`).
-/

@[expose] public section

open Finset Set
open scoped BigOperators ENNReal

namespace MeasureTheory

/-! ### 1. Discrete Interval Averages and Mean Oscillation -/

/-- The average `|J|⁻¹ ∑_{k ∈ J} a(k)` of `a : ℤ → ℝ` over a finite subset `J : Finset ℤ`,
defaulting to `0` when `J = ∅`. -/
noncomputable def discreteIntervalAvg (a : ℤ → ℝ) (J : Finset ℤ) : ℝ :=
  if J.Nonempty then (∑ k ∈ J, a k) / (J.card : ℝ) else 0

theorem discreteIntervalAvg_def (a : ℤ → ℝ) (J : Finset ℤ) :
    discreteIntervalAvg a J = if J.Nonempty then (∑ k ∈ J, a k) / (J.card : ℝ) else 0 := rfl

@[simp]
theorem discreteIntervalAvg_empty (a : ℤ → ℝ) : discreteIntervalAvg a ∅ = 0 := by
  simp [discreteIntervalAvg_def]

@[simp, grind =]
theorem discreteIntervalAvg_of_nonempty (a : ℤ → ℝ) {J : Finset ℤ} (hJ : J.Nonempty) :
    discreteIntervalAvg a J = (∑ k ∈ J, a k) / (J.card : ℝ) := by
  simp [discreteIntervalAvg_def, hJ]

@[simp]
theorem discreteIntervalAvg_zero (J : Finset ℤ) : discreteIntervalAvg 0 J = 0 := by
  by_cases hJ : J.Nonempty
  · simp [hJ]
  · simp [discreteIntervalAvg_def, hJ]

/-- The interval average of a constant sequence `c` over any nonempty finite set `J` is `c`. -/
theorem discreteIntervalAvg_const (c : ℝ) {J : Finset ℤ} (hJ : J.Nonempty) :
    discreteIntervalAvg (fun _ ↦ c) J = c := by
  have hcard : (J.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.card_pos.ne'
  rw [discreteIntervalAvg_of_nonempty _ hJ, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ c hcard]

/-- Additivity of the discrete interval average. -/
theorem discreteIntervalAvg_add (a b : ℤ → ℝ) (J : Finset ℤ) :
    discreteIntervalAvg (a + b) J = discreteIntervalAvg a J + discreteIntervalAvg b J := by
  by_cases hJ : J.Nonempty
  · simp [hJ, Finset.sum_add_distrib, add_div]
  · simp [discreteIntervalAvg_def, hJ]

/-- Homogeneity of the discrete interval average. -/
theorem discreteIntervalAvg_smul (c : ℝ) (a : ℤ → ℝ) (J : Finset ℤ) :
    discreteIntervalAvg (c • a) J = c * discreteIntervalAvg a J := by
  by_cases hJ : J.Nonempty
  · simp [hJ, ← Finset.mul_sum, mul_div_assoc]
  · simp [discreteIntervalAvg_def, hJ]

/-- Negation of the discrete interval average. -/
theorem discreteIntervalAvg_neg (a : ℤ → ℝ) (J : Finset ℤ) :
    discreteIntervalAvg (-a) J = -discreteIntervalAvg a J := by
  simpa [neg_one_smul] using discreteIntervalAvg_smul (-1) a J

/-- Adding a constant shifts the discrete interval average over a nonempty finset by that
constant. -/
theorem discreteIntervalAvg_add_const (a : ℤ → ℝ) (c : ℝ) {J : Finset ℤ} (hJ : J.Nonempty) :
    discreteIntervalAvg (fun k ↦ a k + c) J = discreteIntervalAvg a J + c := by
  rw [show (fun k ↦ a k + c) = a + fun _ ↦ c from rfl, discreteIntervalAvg_add,
    discreteIntervalAvg_const c hJ]

/-- Triangle inequality for the discrete interval average: `|a_J| ≤ (|a|)_J`. -/
theorem abs_discreteIntervalAvg_le (a : ℤ → ℝ) (J : Finset ℤ) :
    |discreteIntervalAvg a J| ≤ discreteIntervalAvg (fun k ↦ |a k|) J := by
  by_cases hJ : J.Nonempty
  · rw [discreteIntervalAvg_of_nonempty _ hJ, discreteIntervalAvg_of_nonempty _ hJ, abs_div,
      Nat.abs_cast]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs a J) (Nat.cast_nonneg _)
  · simp [discreteIntervalAvg_def, hJ]

/-- Uniform bound on the discrete interval average from a pointwise bound `|a k| ≤ C` (`0 ≤ C`). -/
theorem abs_discreteIntervalAvg_le_of_bdd {a : ℤ → ℝ} {J : Finset ℤ} {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ k ∈ J, |a k| ≤ C) : |discreteIntervalAvg a J| ≤ C := by
  by_cases hJ : J.Nonempty
  · refine (abs_discreteIntervalAvg_le a J).trans ?_
    have hcard : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
    rw [discreteIntervalAvg_of_nonempty _ hJ, div_le_iff₀ hcard]
    calc
      ∑ k ∈ J, |a k| ≤ ∑ _k ∈ J, C := Finset.sum_le_sum ha
      _ = C * (J.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · simp [discreteIntervalAvg_def, hJ, hC]

/-- The discrete mean oscillation `|J|⁻¹ ∑_{k ∈ J} |a(k) - a_J|` of `a : ℤ → ℝ` over
`J : Finset ℤ`, defaulting to `0` when `J = ∅`. -/
noncomputable def discreteMeanOsc (a : ℤ → ℝ) (J : Finset ℤ) : ℝ :=
  if J.Nonempty then (∑ k ∈ J, |a k - discreteIntervalAvg a J|) / (J.card : ℝ) else 0

theorem discreteMeanOsc_def (a : ℤ → ℝ) (J : Finset ℤ) :
    discreteMeanOsc a J =
      if J.Nonempty then (∑ k ∈ J, |a k - discreteIntervalAvg a J|) / (J.card : ℝ) else 0 := rfl

@[simp]
theorem discreteMeanOsc_empty (a : ℤ → ℝ) : discreteMeanOsc a ∅ = 0 := by
  simp [discreteMeanOsc_def]

@[simp, grind =]
theorem discreteMeanOsc_of_nonempty (a : ℤ → ℝ) {J : Finset ℤ} (hJ : J.Nonempty) :
    discreteMeanOsc a J = (∑ k ∈ J, |a k - discreteIntervalAvg a J|) / (J.card : ℝ) := by
  simp [discreteMeanOsc_def, hJ]

/-- Nonnegativity of discrete mean oscillation. -/
theorem discreteMeanOsc_nonneg (a : ℤ → ℝ) (J : Finset ℤ) : 0 ≤ discreteMeanOsc a J := by
  by_cases hJ : J.Nonempty
  · rw [discreteMeanOsc_of_nonempty _ hJ]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)
  · simp [discreteMeanOsc_def, hJ]

@[simp]
theorem discreteMeanOsc_zero (J : Finset ℤ) : discreteMeanOsc 0 J = 0 := by
  by_cases hJ : J.Nonempty
  · simp [hJ]
  · simp [discreteMeanOsc_def, hJ]

@[simp]
theorem discreteMeanOsc_const (c : ℝ) (J : Finset ℤ) : discreteMeanOsc (fun _ ↦ c) J = 0 := by
  by_cases hJ : J.Nonempty
  · rw [discreteMeanOsc_of_nonempty _ hJ, discreteIntervalAvg_const c hJ]
    simp
  · simp [discreteMeanOsc_def, hJ]

@[simp]
theorem discreteMeanOsc_add_const (a : ℤ → ℝ) (c : ℝ) (J : Finset ℤ) :
    discreteMeanOsc (fun k ↦ a k + c) J = discreteMeanOsc a J := by
  by_cases hJ : J.Nonempty
  · rw [discreteMeanOsc_of_nonempty _ hJ, discreteMeanOsc_of_nonempty _ hJ,
      discreteIntervalAvg_add_const a c hJ]
    simp [add_sub_add_right_eq_sub]
  · simp [discreteMeanOsc_def, hJ]

/-- Absolute homogeneity of discrete mean oscillation. -/
theorem discreteMeanOsc_smul (c : ℝ) (a : ℤ → ℝ) (J : Finset ℤ) :
    discreteMeanOsc (c • a) J = |c| * discreteMeanOsc a J := by
  by_cases hJ : J.Nonempty
  · rw [discreteMeanOsc_of_nonempty _ hJ, discreteMeanOsc_of_nonempty _ hJ,
      discreteIntervalAvg_smul]
    have hsum :
        ∑ k ∈ J, |(c • a) k - c * discreteIntervalAvg a J| =
          |c| * ∑ k ∈ J, |a k - discreteIntervalAvg a J| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
    rw [hsum, mul_div_assoc]
  · simp [discreteMeanOsc_def, hJ]

@[simp]
theorem discreteMeanOsc_neg (a : ℤ → ℝ) (J : Finset ℤ) :
    discreteMeanOsc (-a) J = discreteMeanOsc a J := by
  simpa [neg_one_smul] using discreteMeanOsc_smul (-1) a J

/-- Subadditivity of discrete mean oscillation. -/
theorem discreteMeanOsc_add_le (a b : ℤ → ℝ) (J : Finset ℤ) :
    discreteMeanOsc (a + b) J ≤ discreteMeanOsc a J + discreteMeanOsc b J := by
  by_cases hJ : J.Nonempty
  · rw [discreteMeanOsc_of_nonempty _ hJ, discreteMeanOsc_of_nonempty _ hJ,
      discreteMeanOsc_of_nonempty _ hJ, discreteIntervalAvg_add, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hsub :
        (a + b) k - (discreteIntervalAvg a J + discreteIntervalAvg b J) =
          (a k - discreteIntervalAvg a J) + (b k - discreteIntervalAvg b J) := by
      simp only [Pi.add_apply]; ring
    rw [hsub]
    exact abs_add_le _ _
  · simp [discreteMeanOsc_def, hJ]

/-- Replacing the interval average by any constant `b : ℝ` in the mean oscillation costs at most a
factor of `2` on any nonempty finset `J : Finset ℤ`. -/
theorem discreteMeanOsc_le_two_mul_sub (a : ℤ → ℝ) {J : Finset ℤ} (hJ : J.Nonempty) (b : ℝ) :
    discreteMeanOsc a J ≤ 2 * ((∑ k ∈ J, |a k - b|) / (J.card : ℝ)) := by
  have hcard : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
  have havg :
      (J.card : ℝ) * |b - discreteIntervalAvg a J| ≤ ∑ k ∈ J, |a k - b| := by
    rw [discreteIntervalAvg_of_nonempty a hJ]
    have hdiff :
        b - (∑ k ∈ J, a k) / (J.card : ℝ) = (∑ k ∈ J, (b - a k)) / (J.card : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm, sub_div,
        mul_div_cancel_right₀ b hcard.ne']
    rw [hdiff, abs_div, Nat.abs_cast, mul_div_cancel₀ _ hcard.ne']
    calc
      |∑ k ∈ J, (b - a k)| ≤ ∑ k ∈ J, |b - a k| := Finset.abs_sum_le_sum_abs _ J
      _ = ∑ k ∈ J, |a k - b| := Finset.sum_congr rfl fun k _ ↦ abs_sub_comm b (a k)
  have hsum : ∑ k ∈ J, |a k - discreteIntervalAvg a J| ≤ 2 * ∑ k ∈ J, |a k - b| := by
    calc
      ∑ k ∈ J, |a k - discreteIntervalAvg a J|
        ≤ ∑ k ∈ J, (|a k - b| + |b - discreteIntervalAvg a J|) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          simpa [sub_eq_add_neg, add_assoc] using abs_sub_le (a k) b (discreteIntervalAvg a J)
      _ = (∑ k ∈ J, |a k - b|) + (J.card : ℝ) * |b - discreteIntervalAvg a J| := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∑ k ∈ J, |a k - b|) + ∑ k ∈ J, |a k - b| := add_le_add le_rfl havg
      _ = 2 * ∑ k ∈ J, |a k - b| := by ring
  rw [discreteMeanOsc_of_nonempty a hJ, mul_div_assoc']
  exact div_le_div_of_nonneg_right hsum hcard.le

/-- On any nonempty finset `J : Finset ℤ`, the discrete mean oscillation is bounded by twice the
infimum over `b : ℝ` of the mean deviation from `b`. -/
theorem discreteMeanOsc_le_two_mul_inf (a : ℤ → ℝ) {J : Finset ℤ} (hJ : J.Nonempty) :
    discreteMeanOsc a J ≤
      2 * sInf (Set.range fun b : ℝ ↦ (∑ k ∈ J, |a k - b|) / (J.card : ℝ)) := by
  have hne : (Set.range fun b : ℝ ↦ (∑ k ∈ J, |a k - b|) / (J.card : ℝ)).Nonempty :=
    ⟨_, 0, rfl⟩
  have hle :
      (1 / 2 : ℝ) * discreteMeanOsc a J ≤
        sInf (Set.range fun b : ℝ ↦ (∑ k ∈ J, |a k - b|) / (J.card : ℝ)) := by
    refine le_csInf hne ?_
    rintro _ ⟨b, rfl⟩
    linarith [discreteMeanOsc_le_two_mul_sub a hJ b]
  linarith

/-- On any nonempty finset `J : Finset ℤ`, the infimum over `b : ℝ` of the mean deviation from `b`
is at most the discrete mean oscillation. -/
theorem sInf_avg_abs_sub_le_discreteMeanOsc (a : ℤ → ℝ) {J : Finset ℤ} (hJ : J.Nonempty) :
    sInf (Set.range fun b : ℝ ↦ (∑ k ∈ J, |a k - b|) / (J.card : ℝ)) ≤
      discreteMeanOsc a J := by
  have hbdd : BddBelow (Set.range fun b : ℝ ↦ (∑ k ∈ J, |a k - b|) / (J.card : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨b, rfl⟩
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)
  rw [discreteMeanOsc_of_nonempty a hJ]
  exact csInf_le hbdd ⟨discreteIntervalAvg a J, rfl⟩

/-- `ℝ≥0∞` infimum bound: on any nonempty finset `J : Finset ℤ`,
`ENNReal.ofReal (discreteMeanOsc a J) ≤ 2 * ⨅ b : ℝ, ENNReal.ofReal ((∑ k ∈ J, |a k - b|) / |J|)`.
-/
theorem ofReal_discreteMeanOsc_le_two_mul_iInf (a : ℤ → ℝ) {J : Finset ℤ} (hJ : J.Nonempty) :
    ENNReal.ofReal (discreteMeanOsc a J) ≤
      2 * ⨅ b : ℝ, ENNReal.ofReal ((∑ k ∈ J, |a k - b|) / (J.card : ℝ)) := by
  have hhalf :
      (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (discreteMeanOsc a J) ≤
        ⨅ b : ℝ, ENNReal.ofReal ((∑ k ∈ J, |a k - b|) / (J.card : ℝ)) := by
    refine le_iInf fun b ↦ ?_
    have hreal :
        (1 / 2 : ℝ) * discreteMeanOsc a J ≤ (∑ k ∈ J, |a k - b|) / (J.card : ℝ) := by
      linarith [discreteMeanOsc_le_two_mul_sub a hJ b]
    have hhalf_eq : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [one_div, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    rw [hhalf_eq, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hreal
  calc
    ENNReal.ofReal (discreteMeanOsc a J)
      = 2 * ((1 / 2 : ℝ≥0∞) * ENNReal.ofReal (discreteMeanOsc a J)) := by
        rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * ⨅ b : ℝ, ENNReal.ofReal ((∑ k ∈ J, |a k - b|) / (J.card : ℝ)) :=
        mul_le_mul' le_rfl hhalf

/-- `ℝ≥0∞` infimum lower bound: on any nonempty finset `J : Finset ℤ`,
`⨅ b : ℝ, ENNReal.ofReal ((∑ k ∈ J, |a k - b|) / |J|) ≤ ENNReal.ofReal (discreteMeanOsc a J)`. -/
theorem iInf_ofReal_avg_abs_sub_le_discreteMeanOsc (a : ℤ → ℝ) {J : Finset ℤ} (hJ : J.Nonempty) :
    (⨅ b : ℝ, ENNReal.ofReal ((∑ k ∈ J, |a k - b|) / (J.card : ℝ))) ≤
      ENNReal.ofReal (discreteMeanOsc a J) := by
  rw [discreteMeanOsc_of_nonempty a hJ]
  exact iInf_le (fun b : ℝ ↦ ENNReal.ofReal ((∑ k ∈ J, |a k - b|) / (J.card : ℝ)))
    (discreteIntervalAvg a J)

/-- Mean oscillation of `|a|` is bounded by twice the mean oscillation of `a`. (The factor `2` is
sharp in general.) -/
theorem discreteMeanOsc_abs_le_two_mul (a : ℤ → ℝ) (J : Finset ℤ) :
    discreteMeanOsc (fun k ↦ |a k|) J ≤ 2 * discreteMeanOsc a J := by
  by_cases hJ : J.Nonempty
  · refine (discreteMeanOsc_le_two_mul_sub (fun k ↦ |a k|) hJ |discreteIntervalAvg a J|).trans ?_
    rw [discreteMeanOsc_of_nonempty a hJ]
    refine mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ ?_) (Nat.cast_nonneg _))
      zero_le_two
    exact abs_abs_sub_abs_le_abs_sub (a k) (discreteIntervalAvg a J)
  · simp [discreteMeanOsc_def, hJ]

/-- Pointwise bound `|a k| ≤ C` (`0 ≤ C`) on `J` implies `discreteMeanOsc a J ≤ 2 * C`. -/
theorem discreteMeanOsc_le_two_mul_of_bdd {a : ℤ → ℝ} {J : Finset ℤ} {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ k ∈ J, |a k| ≤ C) : discreteMeanOsc a J ≤ 2 * C := by
  by_cases hJ : J.Nonempty
  · have havg : |discreteIntervalAvg a J| ≤ C := abs_discreteIntervalAvg_le_of_bdd hC ha
    have hcard : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
    rw [discreteMeanOsc_of_nonempty a hJ, div_le_iff₀ hcard]
    calc
      ∑ k ∈ J, |a k - discreteIntervalAvg a J|
        ≤ ∑ k ∈ J, (|a k| + |discreteIntervalAvg a J|) :=
          Finset.sum_le_sum fun k _ ↦ abs_sub (a k) (discreteIntervalAvg a J)
      _ ≤ ∑ _k ∈ J, (2 * C) :=
          Finset.sum_le_sum fun k hk ↦ by linarith [ha k hk, havg]
      _ = 2 * C * (J.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · simp [discreteMeanOsc_def, hJ, hC]

/-! ### 2. The Discrete Sharp Maximal Operator `M^#` -/

/-- The `ℝ≥0∞`-valued discrete sharp maximal operator on `ℤ`:
`M^# a(m) = sup_{m ∈ J} |J|⁻¹ ∑_{k ∈ J} |a(k) - a_J|`, taken over all discrete intervals `J ⊂ ℤ`
containing `m`. -/
noncomputable def discreteSharpMaximalENorm (a : ℤ → ℝ) (m : ℤ) : ℝ≥0∞ :=
  ⨆ (J : Finset ℤ) (_ : IsDiscreteInterval J) (_ : m ∈ J),
    ENNReal.ofReal (discreteMeanOsc a J)

theorem discreteSharpMaximalENorm_def (a : ℤ → ℝ) (m : ℤ) :
    discreteSharpMaximalENorm a m =
      ⨆ (J : Finset ℤ) (_ : IsDiscreteInterval J) (_ : m ∈ J),
        ENNReal.ofReal (discreteMeanOsc a J) := rfl

/-- The real-valued discrete sharp maximal operator on `ℤ`, given by
`(discreteSharpMaximalENorm a m).toReal`. -/
noncomputable def discreteSharpMaximal (a : ℤ → ℝ) (m : ℤ) : ℝ :=
  (discreteSharpMaximalENorm a m).toReal

theorem discreteSharpMaximal_def (a : ℤ → ℝ) (m : ℤ) :
    discreteSharpMaximal a m = (discreteSharpMaximalENorm a m).toReal := rfl

theorem discreteSharpMaximal_nonneg (a : ℤ → ℝ) (m : ℤ) : 0 ≤ discreteSharpMaximal a m :=
  ENNReal.toReal_nonneg

/-- The mean oscillation on any discrete interval containing `m` is at most
`discreteSharpMaximalENorm a m`. -/
theorem discreteMeanOsc_le_discreteSharpMaximalENorm {a : ℤ → ℝ} {J : Finset ℤ}
    (hJ : IsDiscreteInterval J) {m : ℤ} (hm : m ∈ J) :
    ENNReal.ofReal (discreteMeanOsc a J) ≤ discreteSharpMaximalENorm a m :=
  le_iSup₂_of_le J hJ (le_iSup_of_le hm le_rfl)

/-- Real-valued bound on mean oscillation by `discreteSharpMaximal a m` when
`discreteSharpMaximalENorm a m < ⊤`. -/
theorem discreteMeanOsc_le_discreteSharpMaximal {a : ℤ → ℝ} {J : Finset ℤ}
    (hJ : IsDiscreteInterval J) {m : ℤ} (hm : m ∈ J)
    (ha : discreteSharpMaximalENorm a m < ⊤) :
    discreteMeanOsc a J ≤ discreteSharpMaximal a m := by
  have h := ENNReal.toReal_mono ha.ne (discreteMeanOsc_le_discreteSharpMaximalENorm hJ hm)
  rwa [ENNReal.toReal_ofReal (discreteMeanOsc_nonneg a J)] at h

/-- A uniform bound on `ENNReal.ofReal (discreteMeanOsc a J)` across all discrete intervals `J`
containing `m` bounds `discreteSharpMaximalENorm a m`. -/
theorem discreteSharpMaximalENorm_le {a : ℤ → ℝ} {m : ℤ} {C : ℝ≥0∞}
    (h : ∀ J : Finset ℤ, IsDiscreteInterval J → m ∈ J →
      ENNReal.ofReal (discreteMeanOsc a J) ≤ C) :
    discreteSharpMaximalENorm a m ≤ C :=
  iSup₂_le fun J hJ ↦ iSup_le (h J hJ)

theorem discreteSharpMaximalENorm_le_iff {a : ℤ → ℝ} {m : ℤ} {C : ℝ≥0∞} :
    discreteSharpMaximalENorm a m ≤ C ↔
      ∀ J : Finset ℤ, IsDiscreteInterval J → m ∈ J →
        ENNReal.ofReal (discreteMeanOsc a J) ≤ C :=
  ⟨fun hC _ hJ hm ↦ (discreteMeanOsc_le_discreteSharpMaximalENorm hJ hm).trans hC,
    discreteSharpMaximalENorm_le⟩

/-- `C < discreteSharpMaximalENorm a m` if and only if some discrete interval containing `m` has
mean oscillation strictly exceeding `C`. -/
theorem lt_discreteSharpMaximalENorm_iff {a : ℤ → ℝ} {m : ℤ} {C : ℝ≥0∞} :
    C < discreteSharpMaximalENorm a m ↔
      ∃ J : Finset ℤ, IsDiscreteInterval J ∧ m ∈ J ∧ C < ENNReal.ofReal (discreteMeanOsc a J) := by
  simp only [discreteSharpMaximalENorm_def, lt_iSup_iff, exists_prop]

@[simp]
theorem discreteSharpMaximalENorm_zero (m : ℤ) : discreteSharpMaximalENorm 0 m = 0 := by
  refine le_antisymm (discreteSharpMaximalENorm_le fun _ _ _ ↦ by simp) bot_le

@[simp]
theorem discreteSharpMaximal_zero (m : ℤ) : discreteSharpMaximal 0 m = 0 := by
  rw [discreteSharpMaximal_def, discreteSharpMaximalENorm_zero, ENNReal.toReal_zero]

@[simp]
theorem discreteSharpMaximalENorm_const (c : ℝ) (m : ℤ) :
    discreteSharpMaximalENorm (fun _ ↦ c) m = 0 := by
  refine le_antisymm (discreteSharpMaximalENorm_le fun _ _ _ ↦ by simp) bot_le

@[simp]
theorem discreteSharpMaximal_const (c : ℝ) (m : ℤ) :
    discreteSharpMaximal (fun _ ↦ c) m = 0 := by
  rw [discreteSharpMaximal_def, discreteSharpMaximalENorm_const, ENNReal.toReal_zero]

@[simp]
theorem discreteSharpMaximalENorm_add_const (a : ℤ → ℝ) (c : ℝ) (m : ℤ) :
    discreteSharpMaximalENorm (fun k ↦ a k + c) m = discreteSharpMaximalENorm a m := by
  simp only [discreteSharpMaximalENorm_def, discreteMeanOsc_add_const]

@[simp]
theorem discreteSharpMaximal_add_const (a : ℤ → ℝ) (c : ℝ) (m : ℤ) :
    discreteSharpMaximal (fun k ↦ a k + c) m = discreteSharpMaximal a m := by
  rw [discreteSharpMaximal_def, discreteSharpMaximalENorm_add_const, discreteSharpMaximal_def]

/-- Absolute homogeneity of `discreteSharpMaximalENorm`. -/
theorem discreteSharpMaximalENorm_smul (c : ℝ) (a : ℤ → ℝ) (m : ℤ) :
    discreteSharpMaximalENorm (c • a) m = ENNReal.ofReal |c| * discreteSharpMaximalENorm a m := by
  simp only [discreteSharpMaximalENorm_def, discreteMeanOsc_smul,
    ENNReal.ofReal_mul (abs_nonneg c), ENNReal.mul_iSup]

/-- Absolute homogeneity of `discreteSharpMaximal`. -/
theorem discreteSharpMaximal_smul (c : ℝ) (a : ℤ → ℝ) (m : ℤ) :
    discreteSharpMaximal (c • a) m = |c| * discreteSharpMaximal a m := by
  rw [discreteSharpMaximal_def, discreteSharpMaximalENorm_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c), discreteSharpMaximal_def]

@[simp]
theorem discreteSharpMaximalENorm_neg (a : ℤ → ℝ) (m : ℤ) :
    discreteSharpMaximalENorm (-a) m = discreteSharpMaximalENorm a m := by
  simp only [discreteSharpMaximalENorm_def, discreteMeanOsc_neg]

@[simp]
theorem discreteSharpMaximal_neg (a : ℤ → ℝ) (m : ℤ) :
    discreteSharpMaximal (-a) m = discreteSharpMaximal a m := by
  rw [discreteSharpMaximal_def, discreteSharpMaximalENorm_neg, discreteSharpMaximal_def]

/-- Subadditivity of `discreteSharpMaximalENorm`. -/
theorem discreteSharpMaximalENorm_add_le (a b : ℤ → ℝ) (m : ℤ) :
    discreteSharpMaximalENorm (a + b) m ≤
      discreteSharpMaximalENorm a m + discreteSharpMaximalENorm b m := by
  refine discreteSharpMaximalENorm_le fun J hJ hm ↦ ?_
  calc
    ENNReal.ofReal (discreteMeanOsc (a + b) J)
      ≤ ENNReal.ofReal (discreteMeanOsc a J + discreteMeanOsc b J) :=
        ENNReal.ofReal_le_ofReal (discreteMeanOsc_add_le a b J)
    _ = ENNReal.ofReal (discreteMeanOsc a J) + ENNReal.ofReal (discreteMeanOsc b J) :=
        ENNReal.ofReal_add (discreteMeanOsc_nonneg a J) (discreteMeanOsc_nonneg b J)
    _ ≤ discreteSharpMaximalENorm a m + discreteSharpMaximalENorm b m :=
        add_le_add (discreteMeanOsc_le_discreteSharpMaximalENorm hJ hm)
          (discreteMeanOsc_le_discreteSharpMaximalENorm hJ hm)

/-- Subadditivity of `discreteSharpMaximal` when both terms are finite at `m`. -/
theorem discreteSharpMaximal_add_le {a b : ℤ → ℝ} {m : ℤ}
    (ha : discreteSharpMaximalENorm a m < ⊤) (hb : discreteSharpMaximalENorm b m < ⊤) :
    discreteSharpMaximal (a + b) m ≤ discreteSharpMaximal a m + discreteSharpMaximal b m := by
  rw [discreteSharpMaximal_def, discreteSharpMaximal_def, discreteSharpMaximal_def,
    ← ENNReal.toReal_add ha.ne hb.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha.ne, hb.ne⟩)
    (discreteSharpMaximalENorm_add_le a b m)

/-- Subadditivity of `discreteSharpMaximalENorm` for differences. -/
theorem discreteSharpMaximalENorm_sub_le (a b : ℤ → ℝ) (m : ℤ) :
    discreteSharpMaximalENorm (a - b) m ≤
      discreteSharpMaximalENorm a m + discreteSharpMaximalENorm b m := by
  simpa [sub_eq_add_neg] using discreteSharpMaximalENorm_add_le a (-b) m

/-- Sharp maximal comparison for `|a|`: `M^#(|a|)(m) ≤ 2 M^# a(m)`. -/
theorem discreteSharpMaximalENorm_abs_le_two_mul (a : ℤ → ℝ) (m : ℤ) :
    discreteSharpMaximalENorm (fun k ↦ |a k|) m ≤ 2 * discreteSharpMaximalENorm a m := by
  refine discreteSharpMaximalENorm_le fun J hJ hm ↦ ?_
  calc
    ENNReal.ofReal (discreteMeanOsc (fun k ↦ |a k|) J)
      ≤ ENNReal.ofReal (2 * discreteMeanOsc a J) :=
        ENNReal.ofReal_le_ofReal (discreteMeanOsc_abs_le_two_mul a J)
    _ = 2 * ENNReal.ofReal (discreteMeanOsc a J) := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    _ ≤ 2 * discreteSharpMaximalENorm a m :=
        mul_le_mul' le_rfl (discreteMeanOsc_le_discreteSharpMaximalENorm hJ hm)

/-- Real-valued sharp maximal comparison for `|a|` when `M^# a(m) < ⊤`. -/
theorem discreteSharpMaximal_abs_le_two_mul {a : ℤ → ℝ} {m : ℤ}
    (ha : discreteSharpMaximalENorm a m < ⊤) :
    discreteSharpMaximal (fun k ↦ |a k|) m ≤ 2 * discreteSharpMaximal a m := by
  have h := ENNReal.toReal_mono (ENNReal.mul_lt_top (by norm_num) ha).ne
    (discreteSharpMaximalENorm_abs_le_two_mul a m)
  simpa [discreteSharpMaximal_def, ENNReal.toReal_mul] using h

/-- For a nonnegative sequence `a`, `M^#(|a|)(m) = M^# a(m)`. -/
theorem discreteSharpMaximalENorm_abs_eq_of_nonneg {a : ℤ → ℝ} (ha : ∀ k, 0 ≤ a k) (m : ℤ) :
    discreteSharpMaximalENorm (fun k ↦ |a k|) m = discreteSharpMaximalENorm a m := by
  have habs : (fun k ↦ |a k|) = a := funext fun k ↦ abs_of_nonneg (ha k)
  rw [habs]

/-- For a nonnegative sequence `a`, the real-valued sharp maximal functions agree:
`discreteSharpMaximal (fun k ↦ |a k|) m = discreteSharpMaximal a m`. -/
theorem discreteSharpMaximal_abs_eq_of_nonneg {a : ℤ → ℝ} (ha : ∀ k, 0 ≤ a k) (m : ℤ) :
    discreteSharpMaximal (fun k ↦ |a k|) m = discreteSharpMaximal a m := by
  rw [discreteSharpMaximal_def, discreteSharpMaximalENorm_abs_eq_of_nonneg ha,
    discreteSharpMaximal_def]


end MeasureTheory
