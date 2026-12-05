module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Renewal.IntegratedTail.Laplace
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Competing Exponential Clocks and Minimum Exponential Survival

Probability theory of competing exponential clocks and general nonnegative service times against
an exponential hazard:
1. **Two-clock competition**: independent `X ~ expMeasure r`, `Y ~ expMeasure s` (`0 < r, s`)
   are a.s. distinct, `P.real {ω | t < X ω ∧ X ω < Y ω} = (r / (r + s)) * exp (-(r + s) * t)`
   for `0 ≤ t`, and `P.real {ω | X ω < Y ω} = P.real {ω | X ω ≤ Y ω} = r / (r + s)`.
2. **Finite-family competition**: for independent `T : ι → Ω → ℝ` with `T i ~ expMeasure (r i)`
   (`0 < r i`) on nonempty finite linear order `ι`, `PaperLib.ProbabilityTheory.minClock T` has law
   `expMeasure (∑ i, r i)`, clocks are a.s. pairwise distinct,
   `PaperLib.ProbabilityTheory.winningClock T` satisfies
   `P.real {ω | winningClock T ω = i ∧ t < minClock T ω} = (r i / ∑ j, r j) *
   exp (-(∑ j, r j) * t)` for `0 ≤ t`, `P.real {ω | winningClock T ω = i} = r i / ∑ j, r j`, and
   `winningClock T` and `minClock T` are independent.
3. **General service vs. exponential clock**: for independent `X ~ B` (`B (Set.Iio 0) = 0`) and
   `E ~ expMeasure Λ` (`0 < Λ`), we evaluate `P.real {ω | X ω ≤ E ω}` and
   `P.real {ω | E ω < X ω}`, prove `Integrable (fun ω ↦ min (X ω) (E ω)) P`, and prove
   `∫ ω, min (X ω) (E ω) ∂P = (1 - ∫ x, Real.exp (-Λ * x) ∂B) / Λ`.

## Main declarations

* `PaperLib.ProbabilityTheory.ae_ne_of_indepFun_expMeasure`,
  `PaperLib.ProbabilityTheory.measureReal_lt_and_gt_of_indepFun_expMeasure`,
  `PaperLib.ProbabilityTheory.measureReal_lt_of_indepFun_expMeasure`,
  `PaperLib.ProbabilityTheory.measureReal_le_of_indepFun_expMeasure`: two-clock competing
  exponentials.
* `PaperLib.ProbabilityTheory.minClock`, `PaperLib.ProbabilityTheory.winningClock`,
  `PaperLib.ProbabilityTheory.measurable_minClock`,
  `PaperLib.ProbabilityTheory.measurable_winningClock`,
  `PaperLib.ProbabilityTheory.hasLaw_minClock_expMeasure`,
  `PaperLib.ProbabilityTheory.ae_pairwise_ne_of_indepFun_expMeasure`,
  `PaperLib.ProbabilityTheory.measureReal_gt_minClock_and_winningClock_eq`,
  `PaperLib.ProbabilityTheory.measureReal_winningClock_eq`,
  `PaperLib.ProbabilityTheory.indepFun_winningClock_minClock`: finite-family competing exponential
  clocks.
* `PaperLib.ProbabilityTheory.measureReal_le_expMeasure_of_indepFun`,
  `PaperLib.ProbabilityTheory.measureReal_expMeasure_lt_of_indepFun`,
  `PaperLib.ProbabilityTheory.integrable_min_of_indepFun_expMeasure`,
  `PaperLib.ProbabilityTheory.integral_min_of_indepFun_expMeasure`: general nonnegative random time
  competing against an exponential clock.

## References

* J. R. Norris, *Markov Chains*, Cambridge Series in Statistical and Probabilistic Mathematics,
  Cambridge University Press, 1997, DOI `10.1017/cbo9780511810633`.
* Søren Asmussen, *Applied Probability and Queues*, 2nd ed., Stochastic Modelling and Applied
  Probability **51**, Springer, New York, 2003, DOI `10.1007/b97236`.
* Frank P. Kelly, *Loss Networks*, Ann. Appl. Probab. **1** (1991), 319–378,
  DOI `10.1214/aoap/1177005872`.
* Lajos Takács, *On Erlang's Formula*, Ann. Math. Statist. **40** (1969), 71–78,
  DOI `10.1214/aoms/1177697805`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### Two-clock competing exponential distributions -/

section TwoClockCompeting

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}

private lemma ae_ne_of_indepFun_nullSingleton {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hXY : IndepFun X Y P) (hX : HasLaw X μ P) (hY : HasLaw Y ν P) :
    ∀ᵐ ω ∂P, X ω ≠ Y ω := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure_iff.mpr inferInstance
  have hpair : HasLaw (fun ω ↦ (X ω, Y ω)) (μ.prod ν) P := hXY.hasLaw_prod hX hY
  have hdiag_meas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hdiag : (μ.prod ν) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply hdiag_meas]
    have hsec : ∀ x : ℝ, ν (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun x ↦ by
      rw [show Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = ({x} : Set ℝ) by ext y; simp [eq_comm],
        measure_singleton]
    simp_rw [hsec]; simp
  rw [ae_iff]; simpa [not_not, hpair.measure_eq hdiag_meas] using hdiag

variable {r s : ℝ}

/-- Two independent exponential clocks with positive rates are almost surely distinct. -/
theorem ae_ne_of_indepFun_expMeasure (hr : 0 < r) (hs : 0 < s)
    (hXY : IndepFun X Y P) (hX : HasLaw X (expMeasure r) P) (hY : HasLaw Y (expMeasure s) P) :
    ∀ᵐ ω ∂P, X ω ≠ Y ω := by
  have _ := isProbabilityMeasure_expMeasure hr; have _ := isProbabilityMeasure_expMeasure hs
  exact ae_ne_of_indepFun_nullSingleton hXY hX hY

/-- Joint winning-and-survival probability for two independent exponential clocks: for `0 ≤ t`,
`P.real {ω | t < X ω ∧ X ω < Y ω} = (r / (r + s)) * Real.exp (-(r + s) * t)`. -/
theorem measureReal_lt_and_gt_of_indepFun_expMeasure (hr : 0 < r) (hs : 0 < s)
    (hXY : IndepFun X Y P) (hX : HasLaw X (expMeasure r) P) (hY : HasLaw Y (expMeasure s) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < X ω ∧ X ω < Y ω} = (r / (r + s)) * Real.exp (-(r + s) * t) := by
  have hrP := isProbabilityMeasure_expMeasure hr
  have hsP := isProbabilityMeasure_expMeasure hs
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure_iff.mpr hrP
  have hpair : HasLaw (fun ω ↦ (X ω, Y ω)) ((expMeasure r).prod (expMeasure s)) P :=
    hXY.hasLaw_prod hX hY
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | t < p.1 ∧ p.1 < p.2}
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)
  rw [hpair.measureReal_eq hA,
    show ((expMeasure r).prod (expMeasure s)).real A =
      ∫ p, A.indicator (fun _ ↦ (1 : ℝ)) p ∂((expMeasure r).prod (expMeasure s)) by
      rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one],
    integral_prod _ ((integrable_const (1 : ℝ)).indicator hA)]
  have hinner : (fun x : ℝ ↦ ∫ y : ℝ, A.indicator (fun _ ↦ (1 : ℝ)) (x, y) ∂(expMeasure s)) =
      (Set.Ioi t).indicator (fun x ↦ Real.exp (-(s * x))) := by
    ext x; by_cases hx : t < x
    · have hsec : (fun y : ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ)) (x, y)) =
          (Set.Ioi x).indicator (fun _ ↦ (1 : ℝ)) := by
        ext y; by_cases hxy : x < y <;> simp [A, hx, hxy]
      rw [hsec, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
        TauCeti.Probability.measureReal_Ioi_expMeasure hs x, ite_eq_left (ht.trans hx.le),
        Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]
    · have hsec : (fun y : ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ)) (x, y)) = fun _ ↦ (0 : ℝ) := by
        ext y; simp [A, hx]
      rw [hsec, integral_zero, Set.indicator_of_notMem (mt Set.mem_Ioi.mp hx)]
  rw [hinner, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr]
  have hsub : Set.Ioi t ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi ht
  have hcongr : ∫ x in Set.Ioi (0 : ℝ),
        (r * Real.exp (-(r * x))) • (Set.Ioi t).indicator (fun y ↦ Real.exp (-(s * y))) x =
      ∫ x in Set.Ioi (0 : ℝ),
        (Set.Ioi t).indicator (fun y ↦ (r / (r + s)) * ((r + s) * Real.exp (-((r + s) * y))))
          x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    by_cases hx : t < x
    · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hx), smul_eq_mul]
      have hrs_ne : r + s ≠ 0 := (add_pos hr hs).ne'
      have hexp : -(r * x) + -(s * x) = -((r + s) * x) := by ring
      calc r * Real.exp (-(r * x)) * Real.exp (-(s * x))
          = r * (Real.exp (-(r * x)) * Real.exp (-(s * x))) := by ring
        _ = r * Real.exp (-((r + s) * x)) := by rw [← Real.exp_add, hexp]
        _ = r / (r + s) * ((r + s) * Real.exp (-((r + s) * x))) := by field_simp [hrs_ne]
    · simp [show x ∉ Set.Ioi t from fun hm ↦ hx (Set.mem_Ioi.mp hm)]
  rw [hcongr, setIntegral_indicator measurableSet_Ioi, integral_const_mul,
    Set.inter_eq_right.mpr hsub]
  have htail_ind : ∫ x in Set.Ioi t, (r + s) * Real.exp (-((r + s) * x)) =
      ∫ x in Set.Ioi (0 : ℝ),
        ((r + s) * Real.exp (-((r + s) * x))) • (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) x := by
    have hmul : (fun x : ℝ ↦ ((r + s) * Real.exp (-((r + s) * x))) •
          (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) x) =
        (Set.Ioi t).indicator (fun x ↦ (r + s) * Real.exp (-((r + s) * x))) := by
      ext x; by_cases hx : t < x <;> simp [Set.mem_Ioi, hx]
    rw [hmul, setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr hsub]
  rw [htail_ind, ← TauCeti.Probability.integral_expMeasure_eq_integral_Ioi (add_pos hr hs),
    integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
    TauCeti.Probability.measureReal_Ioi_expMeasure (add_pos hr hs) t, ite_eq_left ht, neg_mul]

/-- Winning probability `P.real {ω | X ω < Y ω} = r / (r + s)` for two independent exponential
clocks of positive rates `r` and `s`. -/
theorem measureReal_lt_of_indepFun_expMeasure (hr : 0 < r) (hs : 0 < s)
    (hXY : IndepFun X Y P) (hX : HasLaw X (expMeasure r) P) (hY : HasLaw Y (expMeasure s) P) :
    P.real {ω | X ω < Y ω} = r / (r + s) := by
  have hae : {ω | X ω < Y ω} =ᵐ[P] {ω | 0 < X ω ∧ X ω < Y ω} := by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hX] with ω hω
    exact ⟨fun h ↦ ⟨hω, h⟩, fun h ↦ h.2⟩
  rw [measureReal_congr hae, measureReal_lt_and_gt_of_indepFun_expMeasure hr hs hXY hX hY le_rfl]
  simp

/-- Non-strict winning probability `P.real {ω | X ω ≤ Y ω} = r / (r + s)` for two independent
exponential clocks of positive rates `r` and `s`. -/
theorem measureReal_le_of_indepFun_expMeasure (hr : 0 < r) (hs : 0 < s)
    (hXY : IndepFun X Y P) (hX : HasLaw X (expMeasure r) P) (hY : HasLaw Y (expMeasure s) P) :
    P.real {ω | X ω ≤ Y ω} = r / (r + s) := by
  have hae : {ω | X ω ≤ Y ω} =ᵐ[P] {ω | X ω < Y ω} := by
    filter_upwards [ae_ne_of_indepFun_expMeasure hr hs hXY hX hY] with ω hω
    exact ⟨fun h ↦ lt_of_le_of_ne h hω, fun h ↦ h.le⟩
  rw [measureReal_congr hae, measureReal_lt_of_indepFun_expMeasure hr hs hXY hX hY]

end TwoClockCompeting

/-! ### Finite-family competing exponential clocks -/
section FiniteFamilyCompeting

/-- Minimum of a nonempty finite family of real-valued clocks `T : ι → Ω → ℝ`. -/
noncomputable def minClock {Ω ι : Type*} [Fintype ι] [Nonempty ι] (T : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ T i ω)

/-- Definitional equation for `PaperLib.ProbabilityTheory.minClock`. -/
lemma minClock_def {Ω ι : Type*} [Fintype ι] [Nonempty ι] (T : ι → Ω → ℝ) :
    minClock T = fun ω ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ T i ω) := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.minClock` at a sample point `ω`. -/
@[grind =]
lemma minClock_apply {Ω ι : Type*} [Fintype ι] [Nonempty ι] (T : ι → Ω → ℝ) (ω : Ω) :
    minClock T ω = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ T i ω) := by rfl

/-- The minimum clock is bounded above by every clock in the family. -/
lemma minClock_le {Ω ι : Type*} [Fintype ι] [Nonempty ι] (T : ι → Ω → ℝ) (ω : Ω) (i : ι) :
    minClock T ω ≤ T i ω := Finset.inf'_le (fun j ↦ T j ω) (Finset.mem_univ i)

/-- A threshold `t` lies strictly below `minClock T ω` iff it lies strictly below every clock. -/
lemma lt_minClock_iff {Ω ι : Type*} [Fintype ι] [Nonempty ι] {T : ι → Ω → ℝ} {ω : Ω} {t : ℝ} :
    t < minClock T ω ↔ ∀ i : ι, t < T i ω := by
  simp only [minClock_apply, Finset.lt_inf'_iff, Finset.mem_univ, forall_true_left]

/-- A threshold `t` lies at or below `minClock T ω` iff it lies at or below every clock. -/
lemma le_minClock_iff {Ω ι : Type*} [Fintype ι] [Nonempty ι] {T : ι → Ω → ℝ} {ω : Ω} {t : ℝ} :
    t ≤ minClock T ω ↔ ∀ i : ι, t ≤ T i ω := by
  simp only [minClock_apply, Finset.le_inf'_iff, Finset.mem_univ, forall_true_left]

/-- At every sample point `ω`, some clock achieves `PaperLib.ProbabilityTheory.minClock`. -/
lemma exists_eq_minClock {Ω ι : Type*} [Fintype ι] [Nonempty ι] (T : ι → Ω → ℝ) (ω : Ω) :
    ∃ i : ι, T i ω = minClock T ω := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ T i ω)
  exact ⟨i, hi.symm⟩

/-- Nonemptiness of the set of indices achieving `PaperLib.ProbabilityTheory.minClock`. -/
lemma filter_eq_minClock_nonempty {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    (T : ι → Ω → ℝ) (ω : Ω) [DecidablePred fun i ↦ T i ω = minClock T ω] :
    (Finset.univ.filter fun i ↦ T i ω = minClock T ω).Nonempty := by
  obtain ⟨i, hi⟩ := exists_eq_minClock T ω
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- Winning clock index (the least index achieving `PaperLib.ProbabilityTheory.minClock`) for a
nonempty finite linearly ordered index type `ι`. -/
noncomputable def winningClock {Ω ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (T : ι → Ω → ℝ) (ω : Ω) : ι :=
  (@Finset.filter ι (fun i ↦ T i ω = minClock T ω) (Classical.decPred _) Finset.univ).min'
    (@filter_eq_minClock_nonempty Ω ι _ _ T ω (Classical.decPred _))

/-- Definitional equation for `PaperLib.ProbabilityTheory.winningClock`. -/
lemma winningClock_def {Ω ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι] (T : ι → Ω → ℝ) :
    winningClock T = fun ω ↦
      (@Finset.filter ι (fun i ↦ T i ω = minClock T ω) (Classical.decPred _) Finset.univ).min'
        (@filter_eq_minClock_nonempty Ω ι _ _ T ω (Classical.decPred _)) := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.winningClock` at a sample point `ω`. -/
@[grind =]
lemma winningClock_apply {Ω ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (T : ι → Ω → ℝ) (ω : Ω) :
    winningClock T ω =
      (@Finset.filter ι (fun i ↦ T i ω = minClock T ω) (Classical.decPred _) Finset.univ).min'
        (@filter_eq_minClock_nonempty Ω ι _ _ T ω (Classical.decPred _)) := by rfl

/-- The winning clock realizes `PaperLib.ProbabilityTheory.minClock`. -/
lemma T_winningClock_eq_minClock {Ω ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (T : ι → Ω → ℝ) (ω : Ω) : T (winningClock T ω) ω = minClock T ω := by
  simp only [winningClock_apply]
  exact (Finset.mem_filter.mp (Finset.min'_mem
    (@Finset.filter ι (fun i ↦ T i ω = minClock T ω) (Classical.decPred _) Finset.univ)
    (@filter_eq_minClock_nonempty Ω ι _ _ T ω (Classical.decPred _)))).2

/-- Any clock achieving `PaperLib.ProbabilityTheory.minClock` is at least
`PaperLib.ProbabilityTheory.winningClock`. -/
lemma winningClock_le_of_eq_minClock {Ω ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    {T : ι → Ω → ℝ} {ω : Ω} {j : ι} (hj : T j ω = minClock T ω) : winningClock T ω ≤ j :=
  Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

/-- Characterization of `winningClock T ω = i` in terms of pointwise clock comparisons. -/
theorem winningClock_eq_iff {Ω ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    {T : ι → Ω → ℝ} {ω : Ω} {i : ι} :
    winningClock T ω = i ↔ (∀ j : ι, T i ω ≤ T j ω) ∧ (∀ j : ι, j < i → T i ω < T j ω) := by
  constructor
  · intro hwin
    have hmin : T i ω = minClock T ω := hwin ▸ T_winningClock_eq_minClock T ω
    refine ⟨fun j ↦ hmin.symm ▸ minClock_le T ω j, fun j hj ↦ lt_of_le_of_ne
      (hmin.symm ▸ minClock_le T ω j) (Ne.symm (hmin ▸ fun hjeq ↦
        hj.not_ge (hwin ▸ winningClock_le_of_eq_minClock hjeq)))⟩
  · rintro ⟨hle, hlt⟩
    refine le_antisymm (winningClock_le_of_eq_minClock
      (le_antisymm (le_minClock_iff.mpr hle) (minClock_le T ω i))) ?_
    by_contra hlt_win; push Not at hlt_win
    linarith [hlt (winningClock T ω) hlt_win, T_winningClock_eq_minClock T ω, minClock_le T ω i]

/-- A strict unique minimum at `i` forces `winningClock T ω = i`. -/
lemma winningClock_eq_of_lt {Ω ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    {T : ι → Ω → ℝ} {ω : Ω} {i : ι} (hlt : ∀ j : ι, j ≠ i → T i ω < T j ω) :
    winningClock T ω = i :=
  winningClock_eq_iff.mpr
    ⟨fun j ↦ if hji : j = i then hji ▸ le_rfl else (hlt j hji).le, fun j hj ↦ hlt j hj.ne⟩

/-- `PaperLib.ProbabilityTheory.minClock` of a finite family of measurable clocks is measurable. -/
theorem measurable_minClock {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {T : ι → Ω → ℝ} (hT : ∀ i : ι, Measurable (T i)) : Measurable (minClock T) := by
  rw [show minClock T = fun ω ↦ ⨅ i : ι, T i ω from
    funext fun ω ↦ by rw [minClock_apply, Finset.inf'_univ_eq_ciInf]]
  exact Measurable.iInf hT

/-- For measurable clocks, each level set `{ω | winningClock T ω = i}` is measurable. -/
theorem measurableSet_winningClock_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    [LinearOrder ι] {T : ι → Ω → ℝ} (hT : ∀ i : ι, Measurable (T i)) (i : ι) :
    MeasurableSet {ω | winningClock T ω = i} := by
  rw [show {ω | winningClock T ω = i} =
      (⋂ j : ι, {ω | T i ω ≤ T j ω}) ∩ (⋂ (j : ι) (_ : j < i), {ω | T i ω < T j ω}) by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, winningClock_eq_iff]]
  exact (MeasurableSet.iInter fun j ↦ measurableSet_le (hT i) (hT j)).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ measurableSet_lt (hT i) (hT j))

/-- `PaperLib.ProbabilityTheory.winningClock` of a finite family of measurable clocks is measurable
for any measurable space structure on `ι`. -/
theorem measurable_winningClock {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    [LinearOrder ι] [MeasurableSpace ι] {T : ι → Ω → ℝ} (hT : ∀ i : ι, Measurable (T i)) :
    Measurable (winningClock T) := by
  classical
  intro s _
  have hpre : winningClock T ⁻¹' s =
      ⋃ i ∈ Finset.univ.filter (· ∈ s), {ω | winningClock T ω = i} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨winningClock T ω, h, rfl⟩, fun ⟨_, hi, h⟩ ↦ h ▸ hi⟩
  rw [hpre]; exact Finset.measurableSet_biUnion _ fun i _ ↦ measurableSet_winningClock_eq hT i

private lemma ae_minClock_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {T T' : ι → Ω → ℝ} (hT_ae : ∀ k : ι, T k =ᵐ[P] T' k) :
    minClock T =ᵐ[P] minClock T' := by
  filter_upwards [ae_all_iff.mpr hT_ae] with ω hTeq
  simp only [minClock_apply]; exact congrArg (Finset.univ.inf' Finset.univ_nonempty) (funext hTeq)

private lemma ae_winningClock_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    [LinearOrder ι] {P : Measure Ω} {T T' : ι → Ω → ℝ} (hT_ae : ∀ k : ι, T k =ᵐ[P] T' k) :
    winningClock T =ᵐ[P] winningClock T' := by
  classical
  filter_upwards [ae_all_iff.mpr hT_ae] with ω hTeq
  have hmin_eq : minClock T ω = minClock T' ω := by
    simp only [minClock_apply]
    exact congrArg (Finset.univ.inf' Finset.univ_nonempty) (funext hTeq)
  have hfilt :
      (@Finset.filter ι (fun k ↦ T k ω = minClock T ω) (Classical.decPred _) Finset.univ) =
      (@Finset.filter ι (fun k ↦ T' k ω = minClock T' ω) (Classical.decPred _) Finset.univ) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hTeq k, hmin_eq]
  simp only [winningClock_apply, hfilt]

private lemma indepFun_eval_finset_inf' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ι → Ω → ℝ} (hT : ∀ i, Measurable (T i)) (hindep : iIndepFun T P)
    {i : ι} {s : Finset ι} (hi : i ∉ s) (hs : s.Nonempty) :
    IndepFun (T i) (fun ω ↦ s.inf' hs (fun j ↦ T j ω)) P := by
  classical
  have hind_sets := hindep.indepFun_finset {i} s (Finset.disjoint_singleton_left.mpr hi) hT
  have hs_ne : Nonempty s := hs.to_subtype
  let φ : (↥({i} : Finset ι) → ℝ) → ℝ := fun z ↦ z ⟨i, Finset.mem_singleton_self i⟩
  let ψ : (↥s → ℝ) → ℝ := fun z ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ z j)
  have hφ : Measurable φ := measurable_pi_apply _
  have hψ : Measurable ψ := by
    rw [show ψ = fun z ↦ ⨅ j : s, z j from funext fun z ↦ Finset.inf'_univ_eq_ciInf z]
    exact Measurable.iInf fun j ↦ measurable_pi_apply j
  refine (hind_sets.comp hφ hψ).congr (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Function.comp_apply, ψ]
  exact le_antisymm
    (Finset.le_inf' _ _ fun j hj ↦ Finset.inf'_le (fun k : s ↦ T k ω) (Finset.mem_univ ⟨j, hj⟩))
    (Finset.le_inf' _ _ fun j _ ↦ Finset.inf'_le (fun k : ι ↦ T k ω) j.2)

private lemma hasLaw_finset_inf'_expMeasure {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ι → Ω → ℝ} {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hT : ∀ i, Measurable (T i))
    (hindep : iIndepFun T P) (hlaw : ∀ i, HasLaw (T i) (expMeasure (r i)) P) :
    ∀ (s : Finset ι) (hs : s.Nonempty),
      HasLaw (fun ω ↦ s.inf' hs (fun j ↦ T j ω)) (expMeasure (∑ j ∈ s, r j)) P := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
      intro _; by_cases hs0 : s = ∅
      · subst hs0; simpa [Finset.inf'_singleton] using hlaw a
      · have hs : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
        have hmin := TauCeti.Probability.hasLaw_min_expMeasure_of_indepFun (hr a)
          (Finset.sum_pos (fun j _ ↦ hr j) hs) (indepFun_eval_finset_inf' hT hindep ha hs)
          (hlaw a) (ih hs)
        rw [← Finset.sum_insert ha] at hmin
        exact hmin.congr (ae_of_all _ fun ω ↦ Finset.inf'_insert hs (fun j ↦ T j ω))

/-- **Minimum of independent exponential clocks is exponential** with rate equal to the sum of
the component rates: `HasLaw (minClock T) (expMeasure (∑ i, r i)) P`. -/
theorem hasLaw_minClock_expMeasure {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {T : ι → Ω → ℝ} {r : ι → ℝ} (hr : ∀ i : ι, 0 < r i)
    (hindep : iIndepFun T P) (hlaw : ∀ i : ι, HasLaw (T i) (expMeasure (r i)) P) :
    HasLaw (minClock T) (expMeasure (∑ i : ι, r i)) P := by
  let T' : ι → Ω → ℝ := fun i ↦ (hlaw i).aemeasurable.mk (T i)
  have hT_ae : ∀ i : ι, T i =ᵐ[P] T' i := fun i ↦ (hlaw i).aemeasurable.ae_eq_mk
  exact (hasLaw_finset_inf'_expMeasure hr (fun i ↦ (hlaw i).aemeasurable.measurable_mk)
    (hindep.congr hT_ae) (fun i ↦ (hlaw i).congr (hT_ae i).symm) Finset.univ
    Finset.univ_nonempty).congr (ae_minClock_eq hT_ae)

/-- Distinct clocks in an independent exponential family are almost surely pairwise distinct. -/
theorem ae_pairwise_ne_of_indepFun_expMeasure {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ι → Ω → ℝ} {r : ι → ℝ}
    (hr : ∀ i : ι, 0 < r i) (hindep : iIndepFun T P)
    (hlaw : ∀ i : ι, HasLaw (T i) (expMeasure (r i)) P) (i j : ι) (hij : i ≠ j) :
    ∀ᵐ ω ∂P, T i ω ≠ T j ω :=
  ae_ne_of_indepFun_expMeasure (hr i) (hr j) (hindep.indepFun hij) (hlaw i) (hlaw j)

/-- Joint winning-clock and minimum-survival probability: for every `i : ι` and `0 ≤ t`,
`P.real {ω | winningClock T ω = i ∧ t < minClock T ω} =
  (r i / ∑ j, r j) * Real.exp (-(∑ j, r j) * t)`. -/
theorem measureReal_gt_minClock_and_winningClock_eq {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] [LinearOrder ι] {P : Measure Ω} {T : ι → Ω → ℝ} {r : ι → ℝ}
    (hr : ∀ i : ι, 0 < r i) (hindep : iIndepFun T P)
    (hlaw : ∀ i : ι, HasLaw (T i) (expMeasure (r i)) P) (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | winningClock T ω = i ∧ t < minClock T ω} =
      (r i / ∑ j : ι, r j) * Real.exp (-(∑ j : ι, r j) * t) := by
  classical
  let s : Finset ι := Finset.univ.erase i
  by_cases hs0 : s = ∅
  · have hsub : ∀ j : ι, j = i := fun j ↦ by
      by_contra hji
      have hj : j ∈ s := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      rw [hs0] at hj; exact Finset.notMem_empty j hj
    have hsum : ∑ j : ι, r j = r i := by
      rw [← Finset.add_sum_erase Finset.univ r (Finset.mem_univ i),
        show Finset.univ.erase i = s from rfl, hs0, Finset.sum_empty, add_zero]
    have hevent : {ω | winningClock T ω = i ∧ t < minClock T ω} = {ω | t < T i ω} := by
      ext ω
      have hmin : minClock T ω = T i ω := by
        rw [minClock_apply]
        exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ i))
          (Finset.le_inf' _ _ fun j _ ↦ by rw [hsub j])
      simp only [Set.mem_ofPred_eq, hsub (winningClock T ω), hmin, true_and]
    have _ := isProbabilityMeasure_expMeasure (hr i)
    rw [hevent, hsum, div_self (hr i).ne', one_mul, (hlaw i).measureReal_eq measurableSet_Ioi,
      show {x : ℝ | t < x} = Set.Ioi t from rfl,
      TauCeti.Probability.measureReal_Ioi_expMeasure (hr i) t, ite_eq_left ht, neg_mul]
  · have hs : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
    let T' : ι → Ω → ℝ := fun k ↦ (hlaw k).aemeasurable.mk (T k)
    have hT'_meas : ∀ k : ι, Measurable (T' k) := fun k ↦ (hlaw k).aemeasurable.measurable_mk
    have hT_ae : ∀ k : ι, T k =ᵐ[P] T' k := fun k ↦ (hlaw k).aemeasurable.ae_eq_mk
    have hindep' : iIndepFun T' P := hindep.congr hT_ae
    have hlaw' : ∀ k : ι, HasLaw (T' k) (expMeasure (r k)) P :=
      fun k ↦ (hlaw k).congr (hT_ae k).symm
    let Y' : Ω → ℝ := fun ω ↦ s.inf' hs (fun j ↦ T' j ω)
    have hae_ne : ∀ᵐ ω ∂P, ∀ j ∈ s, T' i ω ≠ T' j ω := by
      have hae_all : ∀ᵐ ω ∂P, ∀ j : ι, i ≠ j → T' i ω ≠ T' j ω := by
        rw [ae_all_iff]; intro j; by_cases hij : i = j
        · exact ae_of_all _ fun _ h_eq ↦ absurd hij h_eq
        · exact (ae_pairwise_ne_of_indepFun_expMeasure hr hindep' hlaw' i j hij).mono fun _ h _ ↦ h
      exact hae_all.mono fun ω hω j hj ↦ hω j (Finset.mem_erase.mp hj).1.symm
    have hae_ev : {ω | winningClock T ω = i ∧ t < minClock T ω} =ᵐ[P]
        {ω | t < T' i ω ∧ T' i ω < Y' ω} := by
      filter_upwards [ae_winningClock_eq hT_ae, ae_minClock_eq hT_ae, hae_ne] with
        ω hwin_eq hmin_eq hne
      rw [hwin_eq, hmin_eq]; refine ⟨?_, ?_⟩
      · rintro ⟨hwin, ht_min⟩
        have hTi_min : T' i ω = minClock T' ω := hwin ▸ T_winningClock_eq_minClock T' ω
        exact ⟨hTi_min.symm ▸ ht_min, (Finset.lt_inf'_iff hs).mpr fun j hj ↦
          lt_of_le_of_ne (hTi_min.symm ▸ minClock_le T' ω j) (hne j hj)⟩
      · rintro ⟨ht_Ti, hTi_Y⟩
        have hwin : winningClock T' ω = i := winningClock_eq_of_lt fun j hji ↦
          lt_of_lt_of_le hTi_Y (Finset.inf'_le (fun k ↦ T' k ω)
            (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))
        exact ⟨hwin, (hwin ▸ T_winningClock_eq_minClock T' ω).symm ▸ ht_Ti⟩
    rw [measureReal_congr hae_ev,
      measureReal_lt_and_gt_of_indepFun_expMeasure (hr i) (Finset.sum_pos (fun j _ ↦ hr j) hs)
        (indepFun_eval_finset_inf' hT'_meas hindep' (Finset.notMem_erase i Finset.univ) hs)
        (hlaw' i) (hasLaw_finset_inf'_expMeasure hr hT'_meas hindep' hlaw' s hs) ht,
      Finset.add_sum_erase Finset.univ r (Finset.mem_univ i)]

/-- Winning probability for clock `i` in a finite independent exponential family:
`P.real {ω | winningClock T ω = i} = r i / ∑ j, r j`. -/
theorem measureReal_winningClock_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    [LinearOrder ι] {P : Measure Ω} {T : ι → Ω → ℝ} {r : ι → ℝ}
    (hr : ∀ i : ι, 0 < r i) (hindep : iIndepFun T P)
    (hlaw : ∀ i : ι, HasLaw (T i) (expMeasure (r i)) P) (i : ι) :
    P.real {ω | winningClock T ω = i} = r i / ∑ j : ι, r j := by
  have hae : {ω | winningClock T ω = i} =ᵐ[P] {ω | winningClock T ω = i ∧ 0 < minClock T ω} := by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
      (hasLaw_minClock_expMeasure hr hindep hlaw)] with ω hω
    exact ⟨fun h ↦ ⟨h, hω⟩, fun h ↦ h.1⟩
  rw [measureReal_congr hae, measureReal_gt_minClock_and_winningClock_eq hr hindep hlaw i le_rfl]
  simp

private lemma indepFun_winningClock_minClock_of_measurable {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] [LinearOrder ι] [MeasurableSpace ι]
    {P : Measure Ω} {T : ι → Ω → ℝ} {r : ι → ℝ} (hr : ∀ i : ι, 0 < r i)
    (hT : ∀ i : ι, Measurable (T i)) (hindep : iIndepFun T P)
    (hlaw : ∀ i : ι, HasLaw (T i) (expMeasure (r i)) P) :
    IndepFun (winningClock T) (minClock T) P := by
  classical
  have hsum_pos : 0 < ∑ j : ι, r j := Finset.sum_pos (fun j _ ↦ hr j) Finset.univ_nonempty
  have hmin_law : HasLaw (minClock T) (expMeasure (∑ j : ι, r j)) P :=
    hasLaw_minClock_expMeasure hr hindep hlaw
  have hP : IsProbabilityMeasure P :=
    hmin_law.isProbabilityMeasure_iff.mpr (isProbabilityMeasure_expMeasure hsum_pos)
  have hmin_meas : Measurable (minClock T) := measurable_minClock hT
  have hmin_pos : ∀ᵐ ω ∂P, 0 < minClock T ω :=
    TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hmin_law
  have hcell : ∀ (i : ι) {B : Set ℝ}, MeasurableSet B →
      P ({ω | winningClock T ω = i} ∩ minClock T ⁻¹' B) =
        P {ω | winningClock T ω = i} * P (minClock T ⁻¹' B) := fun i B hB ↦ by
    let A : Set Ω := {ω | winningClock T ω = i}
    let μ₁ : Measure ℝ := (P.restrict A).map (minClock T)
    let μ₂ : Measure ℝ := P A • P.map (minClock T)
    have hfin₁ : IsFiniteMeasure μ₁ := Measure.isFiniteMeasure_map (P.restrict A) (minClock T)
    have hfin₂ : IsFiniteMeasure μ₂ := ⟨by
      simp only [μ₂, smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (measure_lt_top P A) (measure_lt_top _ _)⟩
    have huniv : μ₁ Set.univ = μ₂ Set.univ := by
      rw [Measure.map_apply hmin_meas MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_apply, smul_eq_mul,
        Measure.map_apply hmin_meas MeasurableSet.univ, Set.preimage_univ, measure_univ, mul_one]
    have hIoi : ∀ t : ℝ, μ₁ (Set.Ioi t) = μ₂ (Set.Ioi t) := fun t ↦ by
      rw [Measure.map_apply hmin_meas measurableSet_Ioi,
        Measure.restrict_apply (hmin_meas measurableSet_Ioi), Set.inter_comm,
        smul_apply, smul_eq_mul, Measure.map_apply hmin_meas measurableSet_Ioi]
      by_cases ht : 0 ≤ t
      · have hL : (P (A ∩ minClock T ⁻¹' Set.Ioi t)).toReal =
            (r i / ∑ j : ι, r j) * Real.exp (-(∑ j : ι, r j) * t) := by
          simpa only [A, measureReal_def, Set.inter_def, Set.mem_ofPred_eq, Set.mem_preimage,
            Set.mem_Ioi] using measureReal_gt_minClock_and_winningClock_eq hr hindep hlaw i ht
        have hA_real : (P A).toReal = r i / ∑ j : ι, r j := by
          simpa only [A, measureReal_def] using measureReal_winningClock_eq hr hindep hlaw i
        have hM_real : (P (minClock T ⁻¹' Set.Ioi t)).toReal =
            Real.exp (-(∑ j : ι, r j) * t) := by
          have hmeq := hmin_law.measureReal_eq measurableSet_Ioi (p := fun x ↦ t < x)
          rw [show {x : ℝ | t < x} = Set.Ioi t from rfl,
            TauCeti.Probability.measureReal_Ioi_expMeasure hsum_pos t, ite_eq_left ht,
            ← neg_mul, show {ω | t < minClock T ω} = minClock T ⁻¹' Set.Ioi t from rfl,
            measureReal_def] at hmeq
          exact hmeq
        rw [← ENNReal.ofReal_toReal (measure_ne_top P _),
          ← ENNReal.ofReal_toReal (measure_ne_top P A),
          ← ENNReal.ofReal_toReal (measure_ne_top P (minClock T ⁻¹' Set.Ioi t)),
          hL, hA_real, hM_real, ← ENNReal.ofReal_mul (div_nonneg (hr i).le hsum_pos.le)]
      · have ht_neg : t < 0 := not_le.mp ht
        have hae_M : minClock T ⁻¹' Set.Ioi t =ᵐ[P] Set.univ := by
          filter_upwards [hmin_pos] with ω hω
          exact ⟨fun _ ↦ trivial, fun _ ↦ ht_neg.trans hω⟩
        have hae_AM : (A ∩ minClock T ⁻¹' Set.Ioi t : Set Ω) =ᵐ[P] A := by
          filter_upwards [hmin_pos] with ω hω
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ht_neg.trans hω⟩⟩
        rw [measure_congr hae_AM, measure_congr hae_M, measure_univ, mul_one]
    have hμ : μ₁ = μ₂ := Measure.ext_of_Iic μ₁ μ₂ fun t ↦ by
      rw [← Set.compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top μ₁ _),
        measure_compl measurableSet_Ioi (measure_ne_top μ₂ _), huniv, hIoi t]
    simpa only [μ₁, μ₂, Measure.map_apply hmin_meas hB,
      Measure.restrict_apply (hmin_meas hB), Set.inter_comm, smul_apply, smul_eq_mul] using
      congrArg (fun ν : Measure ℝ ↦ ν B) hμ
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s B _ hB
  let S : Finset ι := Finset.univ.filter (· ∈ s)
  have hpre : winningClock T ⁻¹' s = ⋃ i ∈ S, {ω | winningClock T ω = i} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_ofPred_eq, S]
    exact ⟨fun h ↦ ⟨winningClock T ω, h, rfl⟩, fun ⟨_, hi, h⟩ ↦ h ▸ hi⟩
  have hdisj : Set.PairwiseDisjoint (S : Set ι) (fun i ↦ {ω | winningClock T ω = i}) :=
    fun i _ j _ hij ↦ Set.disjoint_left.mpr fun ω hi hj ↦ hij (hi.symm.trans hj)
  rw [show winningClock T ⁻¹' s ∩ minClock T ⁻¹' B =
      ⋃ i ∈ S, ({ω | winningClock T ω = i} ∩ minClock T ⁻¹' B) by rw [hpre, Set.iUnion₂_inter],
    measure_biUnion_finset (fun i hi j hj hij ↦ (hdisj hi hj hij).mono
      Set.inter_subset_left Set.inter_subset_left)
      (fun i _ ↦ (measurableSet_winningClock_eq hT i).inter (hmin_meas hB)),
    hpre, measure_biUnion_finset hdisj (fun i _ ↦ measurableSet_winningClock_eq hT i),
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ hcell i hB

/-- **Independence of winner and minimum**: for an independent finite family of exponential clocks
with positive rates, `winningClock T` and `minClock T` are independent. -/
theorem indepFun_winningClock_minClock {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] [LinearOrder ι] [MeasurableSpace ι]
    {P : Measure Ω} {T : ι → Ω → ℝ} {r : ι → ℝ}
    (hr : ∀ i : ι, 0 < r i) (hindep : iIndepFun T P)
    (hlaw : ∀ i : ι, HasLaw (T i) (expMeasure (r i)) P) :
    IndepFun (winningClock T) (minClock T) P := by
  let T' : ι → Ω → ℝ := fun k ↦ (hlaw k).aemeasurable.mk (T k)
  have hT_ae : ∀ k : ι, T k =ᵐ[P] T' k := fun k ↦ (hlaw k).aemeasurable.ae_eq_mk
  have hind' := indepFun_winningClock_minClock_of_measurable hr
    (fun k ↦ (hlaw k).aemeasurable.measurable_mk) (hindep.congr hT_ae)
    (fun k ↦ (hlaw k).congr (hT_ae k).symm)
  exact hind'.congr (ae_winningClock_eq hT_ae).symm (ae_minClock_eq hT_ae).symm

end FiniteFamilyCompeting

/-! ### General nonnegative service time competing against an exponential clock -/

section GeneralCompeting

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X E : Ω → ℝ} {B : Measure ℝ} {Λ : ℝ}

/-- Winning probability of a nonnegative random time `X ~ B` competing against an independent
exponential clock `E ~ expMeasure Λ` (`0 < Λ`):
`P.real {ω | X ω ≤ E ω} = ∫ x, Real.exp (-Λ * x) ∂B`. -/
theorem measureReal_le_expMeasure_of_indepFun [IsProbabilityMeasure B] (hΛ : 0 < Λ)
    (hXE : IndepFun X E P) (hX : HasLaw X B P) (hE : HasLaw E (expMeasure Λ) P)
    (hB : B (Set.Iio 0) = 0) :
    P.real {ω | X ω ≤ E ω} = ∫ x : ℝ, Real.exp (-Λ * x) ∂B := by
  have hΛP := isProbabilityMeasure_expMeasure hΛ
  have hP : IsProbabilityMeasure P := hE.isProbabilityMeasure_iff.mpr hΛP
  have hpair : HasLaw (fun ω ↦ (X ω, E ω)) (B.prod (expMeasure Λ)) P := hXE.hasLaw_prod hX hE
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  have hA : MeasurableSet A := measurableSet_le measurable_fst measurable_snd
  rw [hpair.measureReal_eq hA,
    show (B.prod (expMeasure Λ)).real A =
      ∫ p, A.indicator (fun _ ↦ (1 : ℝ)) p ∂(B.prod (expMeasure Λ)) by
      rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one],
    integral_prod _ ((integrable_const (1 : ℝ)).indicator hA)]
  have hinner : ∀ x : ℝ, (∫ y : ℝ, A.indicator (fun _ ↦ (1 : ℝ)) (x, y) ∂(expMeasure Λ)) =
      (expMeasure Λ).real (Set.Ioi x) := fun x ↦ by
    have hsec : (fun y : ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ)) (x, y)) =
        (Set.Ici x).indicator (fun _ ↦ (1 : ℝ)) := by ext y; by_cases hxy : x ≤ y <;> simp [A, hxy]
    have hIci_ae : (Set.Ici x : Set ℝ) =ᵐ[expMeasure Λ] Set.Ioi x := by
      have hsing : ∀ᵐ y ∂(expMeasure Λ), y ≠ x := by rw [ae_iff]; simp [measure_singleton]
      filter_upwards [hsing] with y hy
      exact ⟨fun h ↦ lt_of_le_of_ne h hy.symm, fun h ↦ h.le⟩
    rw [hsec, integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_congr hIci_ae]
  simp_rw [hinner]
  have hnn : ∀ᵐ x ∂B, 0 ≤ x := by simpa [ae_iff, Set.Iio_def] using hB
  refine integral_congr_ae ?_
  filter_upwards [hnn] with x hx
  rw [TauCeti.Probability.measureReal_Ioi_expMeasure hΛ x, ite_eq_left hx, neg_mul]

/-- Winning probability of the exponential clock `E ~ expMeasure Λ` (`0 < Λ`) against an
independent nonnegative random time `X ~ B`:
`P.real {ω | E ω < X ω} = 1 - ∫ x, Real.exp (-Λ * x) ∂B`. -/
theorem measureReal_expMeasure_lt_of_indepFun [IsProbabilityMeasure B] (hΛ : 0 < Λ)
    (hXE : IndepFun X E P) (hX : HasLaw X B P) (hE : HasLaw E (expMeasure Λ) P)
    (hB : B (Set.Iio 0) = 0) :
    P.real {ω | E ω < X ω} = 1 - ∫ x : ℝ, Real.exp (-Λ * x) ∂B := by
  have hP : IsProbabilityMeasure P :=
    hE.isProbabilityMeasure_iff.mpr (isProbabilityMeasure_expMeasure hΛ)
  have hnull : NullMeasurableSet {ω | X ω ≤ E ω} P :=
    (hX.aemeasurable.prodMk hE.aemeasurable).nullMeasurable
      (measurableSet_le measurable_fst measurable_snd)
  rw [show {ω | E ω < X ω} = {ω | X ω ≤ E ω}ᶜ by ext ω; simp [not_le],
    measureReal_compl₀ hnull, probReal_univ, measureReal_le_expMeasure_of_indepFun hΛ hXE hX hE hB]

/-- Integrability of `min (X ω) (E ω)` when `X ~ B` is nonnegative and independent of
`E ~ expMeasure Λ` (`0 < Λ`). -/
theorem integrable_min_of_indepFun_expMeasure [IsProbabilityMeasure B] (hΛ : 0 < Λ)
    (hXE : IndepFun X E P) (hX : HasLaw X B P) (hE : HasLaw E (expMeasure Λ) P)
    (hB : B (Set.Iio 0) = 0) :
    Integrable (fun ω ↦ min (X ω) (E ω)) P := by
  have hΛP := isProbabilityMeasure_expMeasure hΛ
  have hP : IsProbabilityMeasure P := hE.isProbabilityMeasure_iff.mpr hΛP
  have hpair : HasLaw (fun ω ↦ (X ω, E ω)) (B.prod (expMeasure Λ)) P := hXE.hasLaw_prod hX hE
  have hsnd_int : Integrable (fun p : ℝ × ℝ ↦ p.2) (B.prod (expMeasure Λ)) :=
    Integrable.comp_snd (μ := B) (by simpa using TauCeti.Probability.integrable_pow_expMeasure hΛ 1)
  have hmin_int : Integrable (fun p : ℝ × ℝ ↦ min p.1 p.2) (B.prod (expMeasure Λ)) := by
    have hnn_B : ∀ᵐ x ∂B, 0 ≤ x := by simpa [ae_iff, Set.Iio_def] using hB
    have hae_nn : ∀ᵐ p ∂(B.prod (expMeasure Λ)), 0 ≤ p.1 :=
      (measurePreserving_fst (μ := B) (ν := expMeasure Λ)).quasiMeasurePreserving.ae hnn_B
    have hae_pos : ∀ᵐ p ∂(B.prod (expMeasure Λ)), 0 < p.2 :=
      (measurePreserving_snd (μ := B) (ν := expMeasure Λ)).quasiMeasurePreserving.ae
        (TauCeti.Probability.ae_pos_expMeasure Λ)
    refine hsnd_int.mono' (measurable_fst.min measurable_snd).aestronglyMeasurable ?_
    filter_upwards [hae_nn, hae_pos] with p hp1 hp2
    rw [Real.norm_of_nonneg (le_min hp1 hp2.le)]; exact min_le_right p.1 p.2
  exact (integrable_map_measure (hpair.map_eq.symm ▸ hmin_int.aestronglyMeasurable)
    hpair.aemeasurable).mp (by rwa [hpair.map_eq])

/-- Expected minimum `∫ ω, min (X ω) (E ω) ∂P = (1 - ∫ x, Real.exp (-Λ * x) ∂B) / Λ` for a
nonnegative random time `X ~ B` competing against an independent exponential clock
`E ~ expMeasure Λ` (`0 < Λ`). -/
theorem integral_min_of_indepFun_expMeasure [IsProbabilityMeasure B] (hΛ : 0 < Λ)
    (hXE : IndepFun X E P) (hX : HasLaw X B P) (hE : HasLaw E (expMeasure Λ) P)
    (hB : B (Set.Iio 0) = 0) :
    ∫ ω : Ω, min (X ω) (E ω) ∂P = (1 - ∫ x : ℝ, Real.exp (-Λ * x) ∂B) / Λ := by
  have hΛP := isProbabilityMeasure_expMeasure hΛ
  have _ : IsProbabilityMeasure P := hE.isProbabilityMeasure_iff.mpr hΛP
  have hint := integrable_min_of_indepFun_expMeasure hΛ hXE hX hE hB
  have hnn_X : ∀ᵐ ω ∂P, 0 ≤ X ω :=
    (hX.ae_iff measurableSet_Ici.mem).mpr (by simpa [ae_iff, Set.Iio_def] using hB)
  have hnn : 0 ≤ᵐ[P] fun ω ↦ min (X ω) (E ω) := by
    filter_upwards [hnn_X, TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hE] with ω hω1 hω2
    exact le_min hω1 hω2.le
  have hlint : ENNReal.ofReal (∫ ω : Ω, min (X ω) (E ω) ∂P) =
      ∫⁻ t : ℝ in Set.Ioi (0 : ℝ), P {ω | t < min (X ω) (E ω)} := by
    rw [ofReal_integral_eq_lintegral_ofReal hint hnn,
      lintegral_eq_lintegral_meas_lt P hnn (hX.aemeasurable.min hE.aemeasurable)]
  have hlint_eq : ∫⁻ t : ℝ in Set.Ioi (0 : ℝ), P {ω | t < min (X ω) (E ω)} =
      ∫⁻ t : ℝ in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-Λ * t) * B.real (Set.Ioi t)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hX_meas : P (X ⁻¹' Set.Ioi t) = ENNReal.ofReal (B.real (Set.Ioi t)) := by
      have hmx : P (X ⁻¹' Set.Ioi t) = B (Set.Ioi t) := by
        rw [← hX.map_eq, Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Ioi]
      rw [hmx, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top B _)]
    have hE_meas : P (E ⁻¹' Set.Ioi t) = ENNReal.ofReal (Real.exp (-Λ * t)) := by
      have hme : P (E ⁻¹' Set.Ioi t) = (expMeasure Λ) (Set.Ioi t) := by
        rw [← hE.map_eq, Measure.map_apply_of_aemeasurable hE.aemeasurable measurableSet_Ioi]
      rw [hme, TauCeti.Probability.measure_Ioi_expMeasure hΛ t,
        ite_eq_left (Set.mem_Ioi.mp ht).le, neg_mul]
    rw [show {ω | t < min (X ω) (E ω)} = X ⁻¹' Set.Ioi t ∩ E ⁻¹' Set.Ioi t by
        ext ω; simp [lt_min_iff],
      hXE.measure_inter_preimage_eq_mul (Set.Ioi t) (Set.Ioi t) measurableSet_Ioi measurableSet_Ioi,
      hX_meas, hE_meas, ← ENNReal.ofReal_mul measureReal_nonneg, mul_comm]
  have hint_tail : IntegrableOn (fun t : ℝ ↦ Real.exp (-Λ * t) * B.real (Set.Ioi t))
      (Set.Ioi (0 : ℝ)) := by
    have h1 := ((TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi
      hΛ (fun _ ↦ (1 : ℝ))).mp (integrable_const 1)).const_mul Λ⁻¹
    have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-Λ * t)) (Set.Ioi (0 : ℝ)) := by
      refine IntegrableOn.congr_fun h1 (fun t _ ↦ ?_) measurableSet_Ioi
      simp only [smul_eq_mul, mul_one, ← mul_assoc, inv_mul_cancel₀ hΛ.ne', one_mul, neg_mul]
    have hB_anti : Antitone (fun t : ℝ ↦ B.real (Set.Ioi t)) :=
      fun _ _ hab ↦ measureReal_mono (Set.Ioi_subset_Ioi hab)
    refine hexp_int.mono' (((by fun_prop : Measurable fun t : ℝ ↦ Real.exp (-Λ * t)).mul
      hB_anti.measurable).aestronglyMeasurable) (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) measureReal_nonneg)]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) measureReal_le_one
  rw [hlint_eq, ← ofReal_integral_eq_lintegral_ofReal hint_tail
    (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_nonneg _) measureReal_nonneg),
    ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn)
      (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
        mul_nonneg (Real.exp_nonneg _) measureReal_nonneg)] at hlint
  exact hlint.trans (MeasureTheory.Measure.setIntegral_Ioi_exp_neg_mul_measureReal_Ioi hB hΛ)

end GeneralCompeting

/-! ### Concrete witnesses -/

section Witnesses

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : α × β → α) Prod.snd (μ.prod ν) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t hs ht
  rw [show Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t = s ×ˢ t by ext ⟨x, y⟩; simp,
    measurePreserving_fst.measure_preimage hs.nullMeasurableSet,
    measurePreserving_snd.measure_preimage ht.nullMeasurableSet, Measure.prod_prod]

private lemma witness_prod_hasLaw_fst {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    HasLaw (Prod.fst : ℝ × ℝ → ℝ) (expMeasure r) ((expMeasure r).prod (expMeasure s)) := by
  have _ := isProbabilityMeasure_expMeasure hr; have _ := isProbabilityMeasure_expMeasure hs
  exact ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩

private lemma witness_prod_hasLaw_snd {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    HasLaw (Prod.snd : ℝ × ℝ → ℝ) (expMeasure s) ((expMeasure r).prod (expMeasure s)) := by
  have _ := isProbabilityMeasure_expMeasure hr; have _ := isProbabilityMeasure_expMeasure hs
  exact ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩

private lemma witness_prod_indepFun {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd ((expMeasure r).prod (expMeasure s)) := by
  have _ := isProbabilityMeasure_expMeasure hr; have _ := isProbabilityMeasure_expMeasure hs
  exact indepFun_fst_snd_prod (expMeasure r) (expMeasure s)

/-- Concrete two-clock witness on `(expMeasure 1).prod (expMeasure 2)`:
the first clock beats the second with probability `1 / 3`. -/
private theorem witness_prod_expMeasure_lt :
    ((expMeasure 1).prod (expMeasure 2)).real {p : ℝ × ℝ | p.1 < p.2} = 1 / 3 := by
  have hres := measureReal_lt_of_indepFun_expMeasure one_pos two_pos
    (witness_prod_indepFun one_pos two_pos)
    (witness_prod_hasLaw_fst one_pos two_pos) (witness_prod_hasLaw_snd one_pos two_pos)
  norm_num at hres; exact hres

/-- Concrete two-clock survival-and-winning witness on `(expMeasure 1).prod (expMeasure 2)`. -/
private theorem witness_prod_expMeasure_lt_and_gt {t : ℝ} (ht : 0 ≤ t) :
    ((expMeasure 1).prod (expMeasure 2)).real {p : ℝ × ℝ | t < p.1 ∧ p.1 < p.2} =
      (1 / 3) * Real.exp (-3 * t) := by
  have hres := measureReal_lt_and_gt_of_indepFun_expMeasure one_pos two_pos
    (witness_prod_indepFun one_pos two_pos)
    (witness_prod_hasLaw_fst one_pos two_pos) (witness_prod_hasLaw_snd one_pos two_pos) ht
  norm_num at hres; rw [neg_mul]; exact hres

/-- Concrete expected-minimum witness on `(expMeasure 1).prod (expMeasure 2)`:
`∫ p, min p.1 p.2 ∂((expMeasure 1).prod (expMeasure 2)) = 1 / 3`. -/
private theorem witness_prod_expMeasure_integral_min :
    ∫ p : ℝ × ℝ, min p.1 p.2 ∂((expMeasure 1).prod (expMeasure 2)) = 1 / 3 := by
  have _ := isProbabilityMeasure_expMeasure one_pos
  have hB : (expMeasure 1) (Set.Iio 0) = 0 :=
    measure_mono_null (fun _ hx ↦ not_lt.mpr hx.le)
      (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure 1))
  have hint := integral_min_of_indepFun_expMeasure two_pos (witness_prod_indepFun one_pos two_pos)
    (witness_prod_hasLaw_fst one_pos two_pos) (witness_prod_hasLaw_snd one_pos two_pos) hB
  have hmgf : ∫ x : ℝ, Real.exp (-2 * x) ∂(expMeasure 1) = 1 / 3 := by
    have h := TauCeti.Probability.mgf_id_expMeasure (r := 1) (t := -2) one_pos (by norm_num)
    simp only [mgf, id_eq] at h; norm_num at h ⊢; exact h
  rw [hint, hmgf]; norm_num

private lemma witness_fin2_rates_pos (i : Fin 2) : 0 < (i : ℝ) + 1 := by fin_cases i <;> norm_num

private lemma witness_fin2_rates_sum : (∑ i : Fin 2, ((i : ℝ) + 1)) = 3 := by
  rw [Fin.sum_univ_two]; norm_num

private lemma witness_fin2_iIndepFun : iIndepFun (fun (i : Fin 2) (x : Fin 2 → ℝ) ↦ x i)
    (Measure.pi fun i : Fin 2 ↦ expMeasure ((i : ℝ) + 1)) := by
  have _ := fun i ↦ isProbabilityMeasure_expMeasure (witness_fin2_rates_pos i)
  exact iIndepFun_pi (μ := fun i : Fin 2 ↦ expMeasure ((i : ℝ) + 1))
    fun _ ↦ measurable_id.aemeasurable

private lemma witness_fin2_hasLaw (i : Fin 2) :
    HasLaw (fun x : Fin 2 → ℝ ↦ x i) (expMeasure ((i : ℝ) + 1))
      (Measure.pi fun j : Fin 2 ↦ expMeasure ((j : ℝ) + 1)) := by
  have _ := fun j ↦ isProbabilityMeasure_expMeasure (witness_fin2_rates_pos j)
  exact ⟨(measurable_pi_apply i).aemeasurable,
    (measurePreserving_eval (fun j : Fin 2 ↦ expMeasure ((j : ℝ) + 1)) i).map_eq⟩

/-- Concrete `Fin 2` witness: the minimum of independent rate-`1` and rate-`2` exponential
clocks has law `expMeasure 3`. -/
private theorem witness_fin2_hasLaw_minClock :
    HasLaw (minClock fun (i : Fin 2) (x : Fin 2 → ℝ) ↦ x i) (expMeasure 3)
      (Measure.pi fun i : Fin 2 ↦ expMeasure ((i : ℝ) + 1)) := by
  simpa only [witness_fin2_rates_sum] using
    hasLaw_minClock_expMeasure witness_fin2_rates_pos witness_fin2_iIndepFun witness_fin2_hasLaw

/-- Concrete `Fin 2` witness: clock `0` (rate `1`) wins against clock `1` (rate `2`) with
probability `1 / 3`. -/
private theorem witness_fin2_winningClock_zero :
    (Measure.pi fun i : Fin 2 ↦ expMeasure ((i : ℝ) + 1)).real
      {x | winningClock (fun (i : Fin 2) (y : Fin 2 → ℝ) ↦ y i) x = 0} = 1 / 3 := by
  rw [measureReal_winningClock_eq witness_fin2_rates_pos witness_fin2_iIndepFun
    witness_fin2_hasLaw 0, witness_fin2_rates_sum]; norm_num

/-- Concrete `Fin 2` witness: clock `1` (rate `2`) wins against clock `0` (rate `1`) with
probability `2 / 3`. -/
private theorem witness_fin2_winningClock_one :
    (Measure.pi fun i : Fin 2 ↦ expMeasure ((i : ℝ) + 1)).real
      {x | winningClock (fun (i : Fin 2) (y : Fin 2 → ℝ) ↦ y i) x = 1} = 2 / 3 := by
  rw [measureReal_winningClock_eq witness_fin2_rates_pos witness_fin2_iIndepFun
    witness_fin2_hasLaw 1, witness_fin2_rates_sum]; norm_num

/-- Concrete `Fin 2` witness: `winningClock` and `minClock` are independent on the two-clock
product space. -/
private theorem witness_fin2_indepFun_winningClock_minClock :
    IndepFun (winningClock fun (i : Fin 2) (x : Fin 2 → ℝ) ↦ x i)
      (minClock fun (i : Fin 2) (x : Fin 2 → ℝ) ↦ x i)
      (Measure.pi fun i : Fin 2 ↦ expMeasure ((i : ℝ) + 1)) :=
  indepFun_winningClock_minClock witness_fin2_rates_pos witness_fin2_iIndepFun witness_fin2_hasLaw

end Witnesses
end PaperLib.ProbabilityTheory
