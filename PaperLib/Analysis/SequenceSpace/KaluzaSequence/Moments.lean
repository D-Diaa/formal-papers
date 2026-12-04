/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SequenceSpace.KaluzaSequence.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Power Moments of Probability Measures on $[0, 1]$ as Kaluza Sequences

This module studies the power-moment sequence
`PaperLib.MeasureTheory.unitIntervalMoment μ n = ∫ t in Set.Icc (0 : ℝ) 1, t ^ n ∂μ`
of a Borel measure `μ` on `ℝ`, proves logarithmic convexity via the nonnegative quadratic-form
discriminant, characterizes strict positivity of all moments for probability measures supported on
`[0, 1]`, and establishes that every probability measure on `[0, 1]` other than the Dirac mass at
`0` has a Kaluza moment sequence (`PaperLib.Real.IsKaluzaSeq`) with ratio bound `1`.

## Main definitions

* `PaperLib.MeasureTheory.unitIntervalMoment`: $n$-th power moment of a Borel measure on `ℝ`
  restricted to $[0, 1]$.

## Main results

* `PaperLib.MeasureTheory.unitIntervalMoment_def`,
  `PaperLib.MeasureTheory.unitIntervalMoment_zero`,
  `PaperLib.MeasureTheory.unitIntervalMoment_zero_of_prob`,
  `PaperLib.MeasureTheory.unitIntervalMoment_nonneg`,
  `PaperLib.MeasureTheory.unitIntervalMoment_le_one`,
  `PaperLib.MeasureTheory.unitIntervalMoment_antitone`: basic bounds and monotonicity of
  unit-interval power moments.
* `PaperLib.MeasureTheory.unitIntervalMoment_sq_le_mul`: discrete logarithmic convexity
  `(unitIntervalMoment μ (n + 1)) ^ 2 ≤ unitIntervalMoment μ n * unitIntervalMoment μ (n + 2)`
  for every finite measure `μ` on `ℝ`.
* `PaperLib.MeasureTheory.unitIntervalMoment_pos_iff`: four-way equivalence characterizing strict
  positivity of all moments of a probability measure supported on `[0, 1]` (`∀ n, 0 < m n` ↔
  `0 < m 1` ↔ `μ ≠ Measure.dirac 0` ↔ `μ (Set.Ioc 0 1) ≠ 0`).
* `PaperLib.MeasureTheory.isKaluzaSeq_unitIntervalMoment`,
  `PaperLib.MeasureTheory.isKaluzaSeq_moment_unitInterval`: every probability measure on `[0, 1]`
  (or on `unitInterval`) other than `Measure.dirac 0` yields a Kaluza sequence with ratio bound `1`.
* `PaperLib.MeasureTheory.unitIntervalMoment_dirac_zero_succ`,
  `PaperLib.MeasureTheory.not_isKaluzaSeq_unitIntervalMoment_dirac_zero`: sharpness counterexample
  at `Measure.dirac 0`.
* `PaperLib.MeasureTheory.unitIntervalMoment_volume_restrict`,
  `PaperLib.MeasureTheory.isKaluzaSeq_inv_add_one`: Lebesgue measure witness recovering
  `n ↦ 1 / (n + 1)` as a Kaluza sequence.

## References

* James Alexander Shohat and Jacob David Tamarkin, *The Problem of Moments*,
  Mathematical Surveys, vol. 1, American Mathematical Society, 1943,
  DOI: `10.1090/surv/001`.
* John Lamperti, *On the Coefficients of Reciprocal Power Series*,
  The American Mathematical Monthly (1958),
  DOI: `10.1080/00029890.1958.11989146`.
* Árpád Baricz, Jetro Vesti, and Matti Vuorinen,
  *On Kaluza's sign criterion for reciprocal power series*,
  Annales UMCS, Mathematica (2011),
  DOI: `10.2478/v10062-011-0009-2`.
-/

public section

open Set MeasureTheory
open Real (volume_Icc)
open scoped unitInterval

namespace PaperLib.MeasureTheory

/-! ### Section 1: Power Moments on $[0, 1]$ and Basic Bounds -/

section UnitIntervalMoment

/-- The $n$-th power moment of a measure $\mu$ on $\mathbb{R}$ restricted to $[0, 1]$:
$$\int_{t \in [0, 1]} t^n \, \mathrm{d}\mu(t).$$ -/
noncomputable def unitIntervalMoment (μ : Measure ℝ) (n : ℕ) : ℝ :=
  ∫ t in Set.Icc (0 : ℝ) 1, t ^ n ∂μ

/-- Definitional unfolding of `PaperLib.MeasureTheory.unitIntervalMoment`. -/
lemma unitIntervalMoment_def (μ : Measure ℝ) (n : ℕ) :
    unitIntervalMoment μ n = ∫ t in Set.Icc (0 : ℝ) 1, t ^ n ∂μ := by
  rfl

private lemma integrableOn_pow_Icc (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ n) (Set.Icc (0 : ℝ) 1) μ :=
  (continuous_pow n).continuousOn.integrableOn_compact isCompact_Icc

/-- The $0$-th unit-interval moment of $\mu$ equals the real mass $\mu([0, 1])$. -/
@[simp, grind =]
lemma unitIntervalMoment_zero (μ : Measure ℝ) :
    unitIntervalMoment μ 0 = μ.real (Set.Icc (0 : ℝ) 1) := by
  simp [unitIntervalMoment]

/-- If $\mu$ is a probability measure supported on $[0, 1]$, then its $0$-th moment is $1$. -/
lemma unitIntervalMoment_zero_of_prob (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    unitIntervalMoment μ 0 = 1 := by
  rw [unitIntervalMoment_zero, Measure.real, (prob_compl_eq_zero_iff measurableSet_Icc).mp hsupp]
  simp

/-- Every unit-interval moment of any measure $\mu$ on $\mathbb{R}$ is nonnegative. -/
lemma unitIntervalMoment_nonneg (μ : Measure ℝ) (n : ℕ) :
    0 ≤ unitIntervalMoment μ n := by
  rw [unitIntervalMoment_def]
  exact setIntegral_nonneg measurableSet_Icc fun t ht ↦ pow_nonneg ht.1 n

/-- For a probability measure $\mu$ on $\mathbb{R}$, every unit-interval moment satisfies
`unitIntervalMoment μ n ≤ 1`. -/
lemma unitIntervalMoment_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    unitIntervalMoment μ n ≤ 1 := by
  rw [unitIntervalMoment_def]
  calc ∫ t in Set.Icc (0 : ℝ) 1, t ^ n ∂μ
      ≤ ∫ _t in Set.Icc (0 : ℝ) 1, (1 : ℝ) ∂μ := by
        refine setIntegral_mono_on (integrableOn_pow_Icc μ n)
          (integrableOn_const (measure_ne_top μ _)) measurableSet_Icc fun t ht ↦ ?_
        exact pow_le_one₀ ht.1 ht.2
    _ = μ.real (Set.Icc (0 : ℝ) 1) := by simp
    _ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
    _ = 1 := by simp [Measure.real]

/-- For any finite measure $\mu$ on $\mathbb{R}$, the unit-interval moment sequence
$n \mapsto \int_{[0, 1]} t^n \, \mathrm{d}\mu(t)$ is antitone (nonincreasing). -/
lemma unitIntervalMoment_antitone (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Antitone (unitIntervalMoment μ) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [unitIntervalMoment_def, unitIntervalMoment_def]
  refine setIntegral_mono_on (integrableOn_pow_Icc μ (n + 1)) (integrableOn_pow_Icc μ n)
    measurableSet_Icc fun t ht ↦ ?_
  rw [pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg ht.1 n) ht.2

end UnitIntervalMoment

/-! ### Section 2: Logarithmic Convexity of Power Moments -/

section LogConvexity

/-- Discrete logarithmic convexity of power moments on $[0, 1]$: for any finite measure $\mu$ on
$\mathbb{R}$ and every $n \in \mathbb{N}$,
$$\left(\int_{[0, 1]} t^{n+1} \, \mathrm{d}\mu(t)\right)^2
  \le \left(\int_{[0, 1]} t^n \, \mathrm{d}\mu(t)\right)
      \left(\int_{[0, 1]} t^{n+2} \, \mathrm{d}\mu(t)\right).$$ -/
theorem unitIntervalMoment_sq_le_mul (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    unitIntervalMoment μ (n + 1) ^ 2 ≤
      unitIntervalMoment μ n * unitIntervalMoment μ (n + 2) := by
  by_cases h0 : unitIntervalMoment μ n = 0
  · have hle : unitIntervalMoment μ (n + 1) ≤ 0 := by
      simpa [h0] using unitIntervalMoment_antitone μ (Nat.le_succ n)
    have h1 : unitIntervalMoment μ (n + 1) = 0 :=
      le_antisymm hle (unitIntervalMoment_nonneg μ (n + 1))
    rw [h0, h1]
    simp
  · have hpos : 0 < unitIntervalMoment μ n :=
      lt_of_le_of_ne (unitIntervalMoment_nonneg μ n) (Ne.symm h0)
    let a : ℝ := -unitIntervalMoment μ (n + 1)
    let b : ℝ := unitIntervalMoment μ n
    have hint0 : IntegrableOn (fun t : ℝ ↦ a ^ 2 * t ^ n) (Set.Icc (0 : ℝ) 1) μ :=
      (integrableOn_pow_Icc μ n).const_mul (a ^ 2)
    have hint1 : IntegrableOn (fun t : ℝ ↦ (2 * a * b) * t ^ (n + 1)) (Set.Icc (0 : ℝ) 1) μ :=
      (integrableOn_pow_Icc μ (n + 1)).const_mul (2 * a * b)
    have hint2 : IntegrableOn (fun t : ℝ ↦ b ^ 2 * t ^ (n + 2)) (Set.Icc (0 : ℝ) 1) μ :=
      (integrableOn_pow_Icc μ (n + 2)).const_mul (b ^ 2)
    have hquad_nn :
        0 ≤ ∫ t in Set.Icc (0 : ℝ) 1,
          (a ^ 2 * t ^ n + (2 * a * b) * t ^ (n + 1) + b ^ 2 * t ^ (n + 2)) ∂μ := by
      refine setIntegral_nonneg measurableSet_Icc fun t ht ↦ ?_
      have heq : a ^ 2 * t ^ n + (2 * a * b) * t ^ (n + 1) + b ^ 2 * t ^ (n + 2) =
          t ^ n * (a + b * t) ^ 2 := by
        rw [pow_succ, pow_succ]
        ring
      rw [heq]
      exact mul_nonneg (pow_nonneg ht.1 n) (sq_nonneg _)
    have hexpand :
        ∫ t in Set.Icc (0 : ℝ) 1,
            (a ^ 2 * t ^ n + (2 * a * b) * t ^ (n + 1) + b ^ 2 * t ^ (n + 2)) ∂μ =
          a ^ 2 * unitIntervalMoment μ n +
            (2 * a * b) * unitIntervalMoment μ (n + 1) +
            b ^ 2 * unitIntervalMoment μ (n + 2) := by
      have hint01 : IntegrableOn (fun t : ℝ ↦ a ^ 2 * t ^ n + (2 * a * b) * t ^ (n + 1))
          (Set.Icc (0 : ℝ) 1) μ := hint0.add hint1
      rw [integral_add hint01 hint2, integral_add hint0 hint1,
        integral_const_mul, integral_const_mul, integral_const_mul]
      rfl
    rw [hexpand] at hquad_nn
    have hfactor :
        a ^ 2 * unitIntervalMoment μ n +
            (2 * a * b) * unitIntervalMoment μ (n + 1) +
            b ^ 2 * unitIntervalMoment μ (n + 2) =
          unitIntervalMoment μ n *
            (unitIntervalMoment μ n * unitIntervalMoment μ (n + 2) -
              unitIntervalMoment μ (n + 1) ^ 2) := by
      dsimp only [a, b]
      ring
    rw [hfactor] at hquad_nn
    have hdiff : 0 ≤ unitIntervalMoment μ n * unitIntervalMoment μ (n + 2) -
        unitIntervalMoment μ (n + 1) ^ 2 :=
      nonneg_of_mul_nonneg_right hquad_nn hpos
    linarith

end LogConvexity

/-! ### Section 3: Strict Positivity Criterion and Main Moment-Kaluza Theorem -/

section MomentKaluza

/-- Four-way characterization of strict positivity of unit-interval moments for a probability
measure $\mu$ on $\mathbb{R}$ supported on $[0, 1]$:
1. every moment `unitIntervalMoment μ n` is strictly positive;
2. the first moment `unitIntervalMoment μ 1` is strictly positive;
3. $\mu \neq \delta_0$;
4. $\mu((0, 1]) \neq 0$. -/
theorem unitIntervalMoment_pos_iff (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    ((∀ n : ℕ, 0 < unitIntervalMoment μ n) ↔ 0 < unitIntervalMoment μ 1) ∧
    (0 < unitIntervalMoment μ 1 ↔ μ ≠ Measure.dirac 0) ∧
    (μ ≠ Measure.dirac 0 ↔ μ (Set.Ioc (0 : ℝ) 1) ≠ 0) := by
  have hIoc_eq : ∀ n : ℕ,
      (0 < unitIntervalMoment μ (n + 1)) ↔ μ (Set.Ioc (0 : ℝ) 1) ≠ 0 := fun n ↦ by
    rw [unitIntervalMoment_def]
    have hnn : (0 : ℝ → ℝ) ≤ᵐ[μ.restrict (Set.Icc (0 : ℝ) 1)] fun t ↦ t ^ (n + 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact pow_nonneg ht.1 (n + 1)
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn (integrableOn_pow_Icc μ (n + 1))]
    have hsupp_eq : Function.support (fun t : ℝ ↦ t ^ (n + 1)) ∩ Set.Icc (0 : ℝ) 1 =
        Set.Ioc (0 : ℝ) 1 := by
      ext t
      simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, pow_eq_zero_iff',
        Nat.succ_ne_zero, not_false_eq_true, and_true, Set.mem_Icc, Set.mem_Ioc]
      constructor
      · rintro ⟨ht0, h0t, ht1⟩
        exact ⟨lt_of_le_of_ne h0t (Ne.symm ht0), ht1⟩
      · rintro ⟨h0t, ht1⟩
        exact ⟨h0t.ne', h0t.le, ht1⟩
    rw [hsupp_eq, pos_iff_ne_zero]
  have hdirac : μ ≠ Measure.dirac 0 ↔ μ (Set.Ioc (0 : ℝ) 1) ≠ 0 := by
    constructor
    · intro hne hzero
      apply hne
      have hcompl0 : μ ({(0 : ℝ)}ᶜ) = 0 := by
        have hsub : ({(0 : ℝ)}ᶜ : Set ℝ) ⊆ Set.Ioc (0 : ℝ) 1 ∪ (Set.Icc (0 : ℝ) 1)ᶜ := by
          intro t ht
          by_cases hmem : t ∈ Set.Icc (0 : ℝ) 1
          · left
            have ht0 : t ≠ 0 := by simpa using ht
            exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm ht0), hmem.2⟩
          · exact Or.inr hmem
        exact measure_mono_null hsub (measure_union_null hzero hsupp)
      have hsing : μ {(0 : ℝ)} = 1 :=
        (prob_compl_eq_zero_iff (measurableSet_singleton (0 : ℝ))).mp hcompl0
      ext s hs
      by_cases h0s : (0 : ℝ) ∈ s
      · rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem h0s]
        have hle1 : μ s ≤ 1 := by
          calc μ s ≤ μ Set.univ := measure_mono (Set.subset_univ s)
            _ = 1 := measure_univ
        have hge1 : 1 ≤ μ s := by
          rw [← hsing]
          exact measure_mono (Set.singleton_subset_iff.mpr h0s)
        exact le_antisymm hle1 hge1
      · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem h0s]
        have hsub : s ⊆ ({(0 : ℝ)}ᶜ : Set ℝ) := fun t ht ↦ by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          rintro rfl
          exact h0s ht
        exact measure_mono_null hsub hcompl0
    · intro hne heq
      apply hne
      rw [heq, Measure.dirac_apply' _ measurableSet_Ioc]
      simp
  have h1 : 0 < unitIntervalMoment μ 1 ↔ μ (Set.Ioc (0 : ℝ) 1) ≠ 0 := hIoc_eq 0
  refine ⟨⟨fun h ↦ h 1, fun h1pos n ↦ ?_⟩, h1.trans hdirac.symm, hdirac⟩
  cases n with
  | zero =>
    rw [unitIntervalMoment_zero_of_prob μ hsupp]
    exact one_pos
  | succ n =>
    exact (hIoc_eq n).mpr (h1.mp h1pos)

/-- Every probability measure $\mu$ on $\mathbb{R}$ supported on $[0, 1]$ other than $\delta_0$
has a Kaluza moment sequence with ratio bound $1$. -/
theorem isKaluzaSeq_unitIntervalMoment (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (hne : μ ≠ Measure.dirac 0) :
    PaperLib.Real.IsKaluzaSeq 1 (unitIntervalMoment μ) := by
  have hpos_iff := unitIntervalMoment_pos_iff μ hsupp
  have hpos : ∀ n : ℕ, 0 < unitIntervalMoment μ n :=
    hpos_iff.1.mpr (hpos_iff.2.1.mpr hne)
  rw [PaperLib.Real.isKaluzaSeq_iff_sq_le_mul]
  refine ⟨one_pos, unitIntervalMoment_zero_of_prob μ hsupp, hpos,
    unitIntervalMoment_sq_le_mul μ, fun n ↦ ?_⟩
  rw [div_le_one (hpos n)]
  exact unitIntervalMoment_antitone μ (Nat.le_succ n)

/-- Subtype version on `unitInterval` ($I = [0, 1]$): for every probability measure $\mu$ on
`unitInterval` other than `Measure.dirac 0`, the power-moment sequence
$n \mapsto \int_{t \in I} t^n \, \mathrm{d}\mu(t)$ is a Kaluza sequence with ratio bound $1$. -/
theorem isKaluzaSeq_moment_unitInterval (μ : Measure I) [IsProbabilityMeasure μ]
    (hne : μ ≠ Measure.dirac 0) :
    PaperLib.Real.IsKaluzaSeq 1 (fun n : ℕ ↦ ∫ t : I, (t : ℝ) ^ n ∂μ) := by
  let ν : Measure ℝ := μ.map (Subtype.val : I → ℝ)
  have hprob : IsProbabilityMeasure ν := ⟨by
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
    simp⟩
  have hsupp : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.map_apply measurable_subtype_coe measurableSet_Icc.compl]
    have hpre : (Subtype.val : I → ℝ) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ = ∅ := by
      ext t; simp
    simp [hpre]
  have hne_ν : ν ≠ Measure.dirac 0 := by
    intro heq
    apply hne
    refine unitInterval.measurableEmbedding_coe.map_injective ?_
    have hmap_dirac : (Measure.dirac (0 : I)).map (Subtype.val : I → ℝ) = Measure.dirac (0 : ℝ) :=
      Measure.map_dirac' measurable_subtype_coe (0 : I)
    exact heq.trans hmap_dirac.symm
  have hmom : unitIntervalMoment ν = fun n : ℕ ↦ ∫ t : I, (t : ℝ) ^ n ∂μ := by
    funext n
    rw [unitIntervalMoment_def,
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp),
      unitInterval.measurableEmbedding_coe.integral_map]
  rw [← hmom]
  exact isKaluzaSeq_unitIntervalMoment ν hsupp hne_ν

end MomentKaluza

/-! ### Section 4: Sharpness at $\delta_0$ and Lebesgue Measure Witness -/

section Witnesses

/-- Every positive-order unit-interval moment of the Dirac mass $\delta_0$ vanishes. -/
@[simp, grind =]
theorem unitIntervalMoment_dirac_zero_succ (n : ℕ) :
    unitIntervalMoment (Measure.dirac (0 : ℝ)) (n + 1) = 0 := by
  rw [unitIntervalMoment_def, ← integral_indicator measurableSet_Icc, integral_dirac]
  simp

/-- Sharpness counterexample: the moment sequence of $\delta_0$ is not a Kaluza sequence (for any
ratio bound $1$), because its moments of order $n \ge 1$ vanish. -/
theorem not_isKaluzaSeq_unitIntervalMoment_dirac_zero :
    ¬ PaperLib.Real.IsKaluzaSeq 1 (unitIntervalMoment (Measure.dirac (0 : ℝ))) := by
  intro hc
  have hpos := hc.pos 1
  rw [unitIntervalMoment_dirac_zero_succ 0] at hpos
  exact lt_irrefl 0 hpos

/-- The $n$-th unit-interval moment of Lebesgue measure restricted to $[0, 1]$ equals
$1 / (n + 1)$. -/
theorem unitIntervalMoment_volume_restrict (n : ℕ) :
    unitIntervalMoment (volume.restrict (Set.Icc (0 : ℝ) 1)) n = 1 / ((n : ℝ) + 1) := by
  rw [unitIntervalMoment_def, Measure.restrict_restrict measurableSet_Icc, Set.inter_self,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  have h0 : (0 : ℝ) ^ (n + 1) = 0 := zero_pow (Nat.succ_ne_zero n)
  rw [one_pow, h0, sub_zero]

/-- Lebesgue measure witness: the harmonic-moment sequence $n \mapsto 1 / (n + 1)$ is a Kaluza
sequence with ratio bound $1$, obtained directly as the power-moment sequence of Lebesgue measure
on $[0, 1]$. -/
theorem isKaluzaSeq_inv_add_one :
    PaperLib.Real.IsKaluzaSeq 1 (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp [μ, volume_Icc]⟩
  have hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    simp [μ, Measure.restrict_apply measurableSet_Icc.compl]
  have hne : μ ≠ Measure.dirac 0 := by
    intro heq
    have h0 := congr_arg (fun ρ : Measure ℝ ↦ ρ {(0 : ℝ)}) heq
    simp [μ, Measure.restrict_apply (measurableSet_singleton (0 : ℝ))] at h0
  have hfun : unitIntervalMoment μ = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) :=
    funext unitIntervalMoment_volume_restrict
  rw [← hfun]
  exact isKaluzaSeq_unitIntervalMoment μ hsupp hne

end Witnesses

end PaperLib.MeasureTheory
