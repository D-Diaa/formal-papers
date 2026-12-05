module

public import PaperLib.Geometry.Euclidean.PeriodicTorus
public import PaperLib.Probability.RandomWalk.IntermittentSearch
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.RandomWalk.LevyWalkAsymptotics
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Independence.Integration

/-!
# Kolmogorov Maximal Inequality and Random Walk Ball-Exit Bounds

This module establishes Kolmogorov's maximal inequality for partial sums of independent centered
square-integrable real random variables, together with maximal displacement tail and expectation
bounds and ball-exit step and time lower bounds for finite-dimensional additive random walks on
`EuclideanSpace ℝ ι` and their projections onto `PeriodicTorus ι L`.

## Main declarations

* `PaperLib.ProbabilityTheory.kolmogorov_maximal_ineq`: Kolmogorov's maximal inequality for
  partial sums of independent centered `MemLp · 2 P` real random variables.
* `PaperLib.ProbabilityTheory.maxDisp`: running maximal Euclidean displacement over steps
  `0, ..., m`.
* `PaperLib.ProbabilityTheory.prob_maxDisp_ge_le_of_pos`,
  `PaperLib.ProbabilityTheory.prob_maxDisp_ge_le`,
  `PaperLib.ProbabilityTheory.lintegral_maxDisp_le`: coordinatewise Kolmogorov union tail bounds
  `(Fintype.card ι) ^ 2 * m * σ ^ 2 / t ^ 2` and `(Fintype.card ι) ^ 2 / r ^ 2` and explicit
  expectation bound `2 * (Fintype.card ι) * Real.sqrt m * σ` for zero-mean finite-dimensional
  walks.
* `PaperLib.ProbabilityTheory.meanExitBallStep_euclidean_ge`,
  `PaperLib.ProbabilityTheory.exitBallStep_torus_ge_euclidean`,
  `PaperLib.ProbabilityTheory.meanExitBallStep_torus_ge`,
  `PaperLib.ProbabilityTheory.meanExitBallTime_euclidean_ge`,
  `PaperLib.ProbabilityTheory.meanExitBallTime_torus_ge`: quadratic ball-exit step and travel-time
  lower bounds `d ^ 2 / (32 * (Fintype.card ι) ^ 2 * σ ^ 2)` on `EuclideanSpace ℝ ι` and on
  `PeriodicTorus ι L`.
* `PaperLib.ProbabilityTheory.integral_coord_sq_le_bound_mul_norm`: coordinate second-moment
  bound by step-norm essential supremum times expected step norm.
-/

public section

noncomputable section

open EuclideanGeometry MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Running Maximal Displacement -/

section RunningMaxDisp

/-- Running maximal Euclidean displacement `max_{s ≤ m} ‖additivePath 0 V s‖`. -/
def maxDisp {E : Type*} [SeminormedAddCommGroup E] (V : ℕ → E) (m : ℕ) : ℝ :=
  (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one fun s ↦ ‖additivePath (0 : E) V s‖

/-- Definitional unfolding of `maxDisp`. -/
theorem maxDisp_def {E : Type*} [SeminormedAddCommGroup E] (V : ℕ → E) (m : ℕ) :
    maxDisp V m =
      (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
        fun s ↦ ‖additivePath (0 : E) V s‖ := by
  rfl

/-- At horizon `0`, `maxDisp` vanishes. -/
@[simp]
theorem maxDisp_zero {E : Type*} [SeminormedAddCommGroup E] (V : ℕ → E) :
    maxDisp V 0 = 0 := by
  rw [maxDisp_def]
  simp [additivePath_zero]

/-- Nonnegativity of `maxDisp`. -/
theorem maxDisp_nonneg {E : Type*} [SeminormedAddCommGroup E] (V : ℕ → E) (m : ℕ) :
    0 ≤ maxDisp V m := by
  rw [maxDisp_def]
  exact Finset.le_sup'_of_le _ (Finset.mem_range.mpr (Nat.zero_lt_succ m)) (norm_nonneg _)

/-- Monotonicity of `maxDisp` in the step horizon `m`. -/
theorem maxDisp_mono {E : Type*} [SeminormedAddCommGroup E] (V : ℕ → E) :
    Monotone (maxDisp V) := by
  intro m n hmn
  rw [maxDisp_def, maxDisp_def]
  exact Finset.sup'_le _ _ fun k hk ↦
    Finset.le_sup'_of_le _ (Finset.range_mono (Nat.add_le_add_right hmn 1) hk) le_rfl

/-- Every step norm up to horizon `m` is bounded by `maxDisp V m`. -/
theorem le_maxDisp_of_le {E : Type*} [SeminormedAddCommGroup E] (V : ℕ → E) {k m : ℕ}
    (hk : k ≤ m) :
    ‖additivePath (0 : E) V k‖ ≤ maxDisp V m := by
  rw [maxDisp_def]
  exact Finset.le_sup'_of_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) le_rfl

private lemma toENNReal_withTop_top : ENat.toENNReal (⊤ : WithTop ℕ) = ⊤ := ENat.toENNReal_top

private lemma toENNReal_withTop_coe (n : ℕ) : ENat.toENNReal (n : WithTop ℕ) = n :=
  ENat.toENNReal_coe n

/-- One-step recurrence for `maxDisp`. -/
theorem maxDisp_succ {E : Type*} [SeminormedAddCommGroup E] (V : ℕ → E) (m : ℕ) :
    maxDisp V (m + 1) = max (maxDisp V m) ‖additivePath (0 : E) V (m + 1)‖ := by
  refine le_antisymm ?_ (max_le (maxDisp_mono V (Nat.le_succ m)) (le_maxDisp_of_le V le_rfl))
  rw [maxDisp_def]
  refine Finset.sup'_le _ _ fun k hk ↦ ?_
  rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hk) with hlt | rfl
  · exact le_max_of_le_left (le_maxDisp_of_le V (Nat.lt_succ_iff.mp hlt))
  · exact le_max_of_le_right le_rfl

/-- Measurability of `fun ω ↦ maxDisp (fun s ↦ V s ω) m`. -/
@[fun_prop]
theorem measurable_maxDisp {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableAdd₂ E]
    {V : ℕ → Ω → E} (hV : ∀ s, Measurable (V s)) (m : ℕ) :
    Measurable (fun ω ↦ maxDisp (fun s ↦ V s ω) m) := by
  induction m with
  | zero =>
    simp_rw [maxDisp_zero]
    exact measurable_const
  | succ m ih =>
    simp_rw [maxDisp_succ]
    refine ih.max ?_
    have hsum : Measurable (fun ω ↦ additivePath (0 : E) (fun s ↦ V s ω) (m + 1)) := by
      simp_rw [additivePath_def, zero_add]
      exact Finset.measurable_sum (Finset.range (m + 1)) fun s _ ↦ hV s
    exact continuous_norm.measurable.comp hsum

end RunningMaxDisp

/-! ### 2. Kolmogorov Maximal Inequality -/

section KolmogorovMaximal

private def partialSum {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ s ∈ Finset.range k, X s ω

private lemma partialSum_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    partialSum X 0 ω = 0 := by
  simp [partialSum]

private lemma partialSum_succ {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    partialSum X (k + 1) ω = partialSum X k ω + X k ω := by
  simp [partialSum, Finset.sum_range_succ]

private lemma measurable_partialSum {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ s, Measurable (X s)) (k : ℕ) :
    Measurable (partialSum X k) :=
  Finset.measurable_sum (Finset.range k) fun s _ ↦ hX s

private lemma memLp_partialSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hL2 : ∀ s, MemLp (X s) 2 P) (k : ℕ) :
    MemLp (partialSum X k) 2 P := by
  induction k with
  | zero =>
    have heq : partialSum X 0 = 0 := funext (partialSum_zero X)
    rw [heq]
    exact MemLp.zero
  | succ k ih =>
    have heq : partialSum X (k + 1) = partialSum X k + X k :=
      funext (partialSum_succ X k)
    rw [heq]
    exact ih.add (hL2 k)

private lemma integral_partialSum_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ s, Measurable (X s))
    (hindep : iIndepFun X P) (hL2 : ∀ s, MemLp (X s) 2 P)
    (hmean : ∀ s, ∫ ω, X s ω ∂P = 0) (m : ℕ) :
    ∫ ω, (partialSum X m ω) ^ 2 ∂P = ∑ s ∈ Finset.range m, ∫ ω, (X s ω) ^ 2 ∂P := by
  induction m with
  | zero =>
    simp [partialSum_zero]
  | succ m ih =>
    have hSm_L2 : MemLp (partialSum X m) 2 P := memLp_partialSum hL2 m
    have hXm_L2 : MemLp (X m) 2 P := hL2 m
    have hSm_sq : Integrable (fun ω ↦ (partialSum X m ω) ^ 2) P := hSm_L2.integrable_sq
    have hXm_sq : Integrable (fun ω ↦ (X m ω) ^ 2) P := hXm_L2.integrable_sq
    have hcross_int : Integrable (fun ω ↦ 2 * (partialSum X m ω * X m ω)) P :=
      (hSm_L2.integrable_mul hXm_L2).const_mul 2
    have hind : IndepFun (partialSum X m) (X m) P := by
      have hfin := hindep.indepFun_finset (Finset.range m) {m}
        (by simp [Finset.disjoint_singleton_right]) hX
      let φ : (↥(Finset.range m) → ℝ) → ℝ := fun g ↦ ∑ s : ↥(Finset.range m), g s
      let ψ : (↥({m} : Finset ℕ) → ℝ) → ℝ := fun g ↦ g ⟨m, Finset.mem_singleton_self m⟩
      have hφ : Measurable φ := Finset.measurable_sum Finset.univ fun s _ ↦ measurable_pi_apply s
      have hψ : Measurable ψ := measurable_pi_apply _
      have hcomp := hfin.comp hφ hψ
      have h1 : (φ ∘ fun ω (s : ↥(Finset.range m)) ↦ X s.1 ω) = partialSum X m := by
        ext ω
        simp only [Function.comp_def, φ, partialSum]
        exact Finset.sum_coe_sort (Finset.range m) (fun s ↦ X s ω)
      have h2 : (ψ ∘ fun ω (s : ↥({m} : Finset ℕ)) ↦ X s.1 ω) = X m := by
        ext ω; rfl
      rwa [h1, h2] at hcomp
    have hcross_zero : ∫ ω, 2 * (partialSum X m ω * X m ω) ∂P = 0 := by
      rw [integral_const_mul]
      change 2 * ∫ ω, (partialSum X m * X m) ω ∂P = 0
      rw [hind.integral_mul_eq_mul_integral (measurable_partialSum hX m).aestronglyMeasurable
          (hX m).aestronglyMeasurable,
        hmean m, mul_zero, mul_zero]
    have hsum1 : Integrable (fun ω ↦ partialSum X m ω ^ 2 + 2 * (partialSum X m ω * X m ω)) P :=
      hSm_sq.add hcross_int
    have hfun : ∀ ω, (partialSum X (m + 1) ω) ^ 2 =
        ((partialSum X m ω) ^ 2 + 2 * (partialSum X m ω * X m ω)) + (X m ω) ^ 2 := fun ω ↦ by
      rw [partialSum_succ]
      ring
    simp_rw [hfun]
    rw [integral_add hsum1 hXm_sq, integral_add hSm_sq hcross_int, hcross_zero, add_zero, ih,
      Finset.sum_range_succ]

private def firstExceed {Ω : Type*} (X : ℕ → Ω → ℝ) (r : ℝ) (k : ℕ) : Set Ω :=
  {ω | (∀ j < k, |partialSum X j ω| < r) ∧ r ≤ |partialSum X k ω|}

private lemma pairwiseDisjoint_firstExceed {Ω : Type*} (X : ℕ → Ω → ℝ) (r : ℝ) :
    Pairwise (Function.onFun Disjoint (firstExceed X r)) := by
  intro j k hjk
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro ω hj hk
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact not_lt.mpr hj.2 (hk.1 j hlt)
  · exact not_lt.mpr hk.2 (hj.1 k hgt)

private lemma measurableSet_firstExceed {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ s, Measurable (X s)) (r : ℝ) (k : ℕ) :
    MeasurableSet (firstExceed X r k) := by
  have heq : firstExceed X r k =
      (⋂ j ∈ Finset.range k, {ω | |partialSum X j ω| < r}) ∩
        {ω | r ≤ |partialSum X k ω|} := by
    ext ω
    simp [firstExceed, Finset.mem_range]
  rw [heq]
  refine (MeasurableSet.biInter (Finset.range k).countable_toSet fun j _ ↦ ?_).inter ?_
  · exact (continuous_abs.measurable.comp (measurable_partialSum hX j)) measurableSet_Iio
  · exact (continuous_abs.measurable.comp (measurable_partialSum hX k)) measurableSet_Ici

private lemma sup'_ge_eq_biUnion_firstExceed {Ω : Type*} (X : ℕ → Ω → ℝ) (r : ℝ) (m : ℕ) :
    {ω | r ≤ (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ |partialSum X k ω|)} =
      ⋃ k ∈ Finset.range (m + 1), firstExceed X r k := by
  classical
  ext ω
  simp only [Set.mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_range, Set.mem_iUnion,
    exists_prop]
  constructor
  · rintro ⟨k, hk, hge⟩
    have hex : ∃ n, r ≤ |partialSum X n ω| := ⟨k, hge⟩
    let k₀ := Nat.find hex
    have hk₀_le : k₀ ≤ k := Nat.find_min' hex hge
    refine ⟨k₀, lt_of_le_of_lt hk₀_le hk, ?_, Nat.find_spec hex⟩
    intro j hj
    exact not_le.mp (Nat.find_min hex hj)
  · rintro ⟨k, hk, hmem⟩
    exact ⟨k, hk, hmem.2⟩

private lemma indepFun_firstExceed_indicator_mul_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : ∀ s, Measurable (X s)) (hindep : iIndepFun X P)
    (r : ℝ) {k m : ℕ} (hk : k ≤ m) :
    IndepFun ((firstExceed X r k).indicator (partialSum X k))
      (fun ω ↦ partialSum X m ω - partialSum X k ω) P := by
  have hdisj : Disjoint (Finset.range k) (Finset.Ico k m) :=
    Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at hs1 hs2
      omega
  have hfin := hindep.indepFun_finset (Finset.range k) (Finset.Ico k m) hdisj hX
  let T : ℕ → (↥(Finset.range k) → ℝ) → ℝ := fun j g ↦
    ∑ s ∈ Finset.range j, if hs : s ∈ Finset.range k then g ⟨s, hs⟩ else 0
  have hT : ∀ j, Measurable (T j) := fun j ↦
    Finset.measurable_sum (Finset.range j) fun s _ ↦ by
      by_cases hs : s ∈ Finset.range k
      · simp only [hs, ↓reduceDIte]
        exact measurable_pi_apply _
      · simp only [hs, ↓reduceDIte]
        exact measurable_const
  let G : Set (↥(Finset.range k) → ℝ) :=
    (⋂ j ∈ Finset.range k, {g | |T j g| < r}) ∩ {g | r ≤ |T k g|}
  have hG : MeasurableSet G :=
    (MeasurableSet.biInter (Finset.range k).countable_toSet fun j _ ↦
      (continuous_abs.measurable.comp (hT j)) measurableSet_Iio).inter
      ((continuous_abs.measurable.comp (hT k)) measurableSet_Ici)
  let φ : (↥(Finset.range k) → ℝ) → ℝ := G.indicator (T k)
  let ψ : (↥(Finset.Ico k m) → ℝ) → ℝ := fun h ↦ ∑ s : ↥(Finset.Ico k m), h s
  have hφ : Measurable φ := (hT k).indicator hG
  have hψ : Measurable ψ := Finset.measurable_sum Finset.univ fun s _ ↦ measurable_pi_apply s
  have hcomp := hfin.comp hφ hψ
  have h1 : (φ ∘ fun ω (s : ↥(Finset.range k)) ↦ X s.1 ω) =
      (firstExceed X r k).indicator (partialSum X k) := by
    ext ω
    have hT_eq : ∀ {j}, j ≤ k →
        T j (fun s : ↥(Finset.range k) ↦ X s.1 ω) = partialSum X j ω := by
      intro j hj
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsk : s ∈ Finset.range k :=
        Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hs) hj)
      simp [hsk]
    have hmem : (fun s : ↥(Finset.range k) ↦ X s.1 ω) ∈ G ↔ ω ∈ firstExceed X r k := by
      simp only [G, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq,
        firstExceed]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun j hj ↦ ?_, ?_⟩
        · simpa [hT_eq hj.le] using h1 j hj
        · simpa [hT_eq le_rfl] using h2
      · rintro ⟨h1, h2⟩
        refine ⟨fun j hj ↦ ?_, ?_⟩
        · simpa [hT_eq hj.le] using h1 j hj
        · simpa [hT_eq le_rfl] using h2
    by_cases hω : ω ∈ firstExceed X r k
    · simp only [Function.comp_def, φ, Set.indicator_of_mem (hmem.mpr hω),
        Set.indicator_of_mem hω, hT_eq le_rfl]
    · simp only [Function.comp_def, φ, Set.indicator_of_notMem (mt hmem.mp hω),
        Set.indicator_of_notMem hω]
  have h2 : (ψ ∘ fun ω (s : ↥(Finset.Ico k m)) ↦ X s.1 ω) =
      fun ω ↦ partialSum X m ω - partialSum X k ω := by
    ext ω
    simp only [Function.comp_def, ψ, partialSum]
    rw [Finset.sum_coe_sort (Finset.Ico k m) (fun s ↦ X s ω),
      ← Finset.sum_range_add_sum_Ico (fun s ↦ X s ω) hk]
    ring
  rwa [h1, h2] at hcomp

private lemma integrable_finset_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hint : ∀ s, Integrable (X s) P) (I : Finset ℕ) :
    Integrable (fun ω ↦ ∑ s ∈ I, X s ω) P := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hint a).add ih

private lemma integral_finset_sum_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hint : ∀ s, Integrable (X s) P)
    (hmean : ∀ s, ∫ ω, X s ω ∂P = 0) (I : Finset ℕ) :
    ∫ ω, (∑ s ∈ I, X s ω) ∂P = 0 := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert s I hs ih =>
    have hadd := integral_add (hint s) (integrable_finset_sum hint I)
    simpa [Finset.sum_insert hs, hmean s, ih] using hadd

/-- **Kolmogorov's maximal inequality** for partial sums of independent centered square-integrable
real random variables. -/
theorem kolmogorov_maximal_ineq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ s, Measurable (X s))
    (hindep : iIndepFun X P) (hL2 : ∀ s, MemLp (X s) 2 P)
    (hmean : ∀ s, ∫ ω, X s ω ∂P = 0) {r : ℝ} (hr : 0 < r) (m : ℕ) :
    P {ω | r ≤ (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ |∑ s ∈ Finset.range k, X s ω|)} ≤
      ENNReal.ofReal ((∑ s ∈ Finset.range m, ∫ ω, (X s ω) ^ 2 ∂P) / r ^ 2) := by
  let E : Set Ω := {ω | r ≤ (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
    (fun k ↦ |partialSum X k ω|)}
  change P E ≤ _
  have hE_eq : E = ⋃ k ∈ Finset.range (m + 1), firstExceed X r k :=
    sup'_ge_eq_biUnion_firstExceed X r m
  have hA_meas : ∀ k, MeasurableSet (firstExceed X r k) := measurableSet_firstExceed hX r
  have hA_disj : Pairwise (Function.onFun Disjoint (firstExceed X r)) :=
    pairwiseDisjoint_firstExceed X r
  have hSm_sq_int : Integrable (fun ω ↦ (partialSum X m ω) ^ 2) P :=
    (memLp_partialSum hL2 m).integrable_sq
  have hpiece : ∀ k ∈ Finset.range (m + 1),
      r ^ 2 * P.real (firstExceed X r k) ≤
        ∫ ω in firstExceed X r k, (partialSum X m ω) ^ 2 ∂P := by
    intro k hk_range
    have hk : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_range)
    have hAk := hA_meas k
    have hSk_L2 : MemLp (partialSum X k) 2 P := memLp_partialSum hL2 k
    have hSm_L2 : MemLp (partialSum X m) 2 P := memLp_partialSum hL2 m
    have hdiff_L2 : MemLp (fun ω ↦ partialSum X m ω - partialSum X k ω) 2 P :=
      hSm_L2.sub hSk_L2
    have hInd_L2 : MemLp ((firstExceed X r k).indicator (partialSum X k)) 2 P :=
      MemLp.mono' hSk_L2.norm
        ((measurable_partialSum hX k).indicator hAk).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          by_cases hω : ω ∈ firstExceed X r k <;> simp [hω])
    have hcross_int : Integrable (fun ω ↦
        (firstExceed X r k).indicator (partialSum X k) ω *
          (partialSum X m ω - partialSum X k ω)) P :=
      hInd_L2.integrable_mul hdiff_L2
    have hind := indepFun_firstExceed_indicator_mul_tail hX hindep r hk
    have hdiff_mean : ∫ ω, (partialSum X m ω - partialSum X k ω) ∂P = 0 := by
      have heq : (fun ω ↦ partialSum X m ω - partialSum X k ω) =
          fun ω ↦ ∑ s ∈ Finset.Ico k m, X s ω := by
        ext ω; simp only [partialSum]
        rw [← Finset.sum_range_add_sum_Ico (fun s ↦ X s ω) hk]; ring
      rw [heq]
      exact integral_finset_sum_zero (fun s ↦ (hL2 s).integrable one_le_two) hmean _
    have hcross_zero : ∫ ω in firstExceed X r k,
        partialSum X k ω * (partialSum X m ω - partialSum X k ω) ∂P = 0 := by
      rw [← integral_indicator hAk]
      have hfun : (firstExceed X r k).indicator
            (fun ω ↦ partialSum X k ω * (partialSum X m ω - partialSum X k ω)) =
          ((firstExceed X r k).indicator (partialSum X k) *
            fun ω ↦ partialSum X m ω - partialSum X k ω) := by
        ext ω; simp only [Pi.mul_apply]
        by_cases hω : ω ∈ firstExceed X r k <;> simp [hω]
      rw [hfun, hind.integral_mul_eq_mul_integral
        ((measurable_partialSum hX k).indicator hAk).aestronglyMeasurable
        ((measurable_partialSum hX m).sub (measurable_partialSum hX k)).aestronglyMeasurable,
        hdiff_mean, mul_zero]
    have hSk_sq_int : Integrable (fun ω ↦ (partialSum X k ω) ^ 2) P := hSk_L2.integrable_sq
    have hprod_int_on : IntegrableOn
        (fun ω ↦ 2 * (partialSum X k ω * (partialSum X m ω - partialSum X k ω)))
        (firstExceed X r k) P := by
      have hfun : (firstExceed X r k).indicator
            (fun ω ↦ 2 * (partialSum X k ω * (partialSum X m ω - partialSum X k ω))) =
          fun ω ↦ 2 * ((firstExceed X r k).indicator (partialSum X k) ω *
            (partialSum X m ω - partialSum X k ω)) := by
        ext ω; by_cases hω : ω ∈ firstExceed X r k <;> simp [hω]
      exact (integrable_indicator_iff hAk).mp (by rw [hfun]; exact hcross_int.const_mul 2)
    calc r ^ 2 * P.real (firstExceed X r k)
        = ∫ _ in firstExceed X r k, r ^ 2 ∂P := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in firstExceed X r k, (partialSum X k ω) ^ 2 ∂P := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P _))
            hSk_sq_int.integrableOn hAk fun ω hω ↦ ?_
          rw [← sq_abs (partialSum X k ω)]
          exact pow_le_pow_left₀ hr.le hω.2 2
      _ = ∫ ω in firstExceed X r k, (partialSum X k ω) ^ 2 +
            2 * (partialSum X k ω * (partialSum X m ω - partialSum X k ω)) ∂P := by
          rw [integral_add hSk_sq_int.integrableOn hprod_int_on, integral_const_mul, hcross_zero,
            mul_zero, add_zero]
      _ ≤ ∫ ω in firstExceed X r k, (partialSum X m ω) ^ 2 ∂P := by
          refine setIntegral_mono_on (hSk_sq_int.integrableOn.add hprod_int_on)
            hSm_sq_int.integrableOn hAk fun ω _ ↦ ?_
          have hid : (partialSum X m ω) ^ 2 = (partialSum X k ω) ^ 2 +
              2 * (partialSum X k ω * (partialSum X m ω - partialSum X k ω)) +
              (partialSum X m ω - partialSum X k ω) ^ 2 := by ring
          linarith [sq_nonneg (partialSum X m ω - partialSum X k ω)]
  have hsum_real : r ^ 2 * P.real E ≤ ∑ s ∈ Finset.range m, ∫ ω, (X s ω) ^ 2 ∂P := by
    have hE_real : P.real E = ∑ k ∈ Finset.range (m + 1), P.real (firstExceed X r k) := by
      rw [hE_eq, measureReal_biUnion_finset (fun k _ j _ hne ↦ hA_disj hne)
        fun k _ ↦ hA_meas k]
    calc r ^ 2 * P.real E
        = ∑ k ∈ Finset.range (m + 1), r ^ 2 * P.real (firstExceed X r k) := by
          rw [hE_real, Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.range (m + 1), ∫ ω in firstExceed X r k, (partialSum X m ω) ^ 2 ∂P :=
          Finset.sum_le_sum hpiece
      _ = ∫ ω in E, (partialSum X m ω) ^ 2 ∂P := by
          rw [hE_eq, ← integral_biUnion_finset (Finset.range (m + 1)) (fun k _ ↦ hA_meas k)
            (fun k _ j _ hne ↦ hA_disj hne) (fun _ _ ↦ hSm_sq_int.integrableOn)]
      _ ≤ ∫ ω, (partialSum X m ω) ^ 2 ∂P :=
          setIntegral_le_integral hSm_sq_int (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _)
      _ = ∑ s ∈ Finset.range m, ∫ ω, (X s ω) ^ 2 ∂P :=
          integral_partialSum_sq_eq hX hindep hL2 hmean m
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  rw [← ENNReal.ofReal_toReal (measure_ne_top P E)]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hr2).mpr hsum_real)

end KolmogorovMaximal

/-! ### 3. Finite-Dimensional Maximal Displacement Tail and Expectation Bounds -/

section MaxDispBounds

/-- Unnormalized Kolmogorov union tail bound for the running maximal Euclidean displacement of a
finite-dimensional zero-mean independent walk. -/
theorem prob_maxDisp_ge_le_of_pos {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : ℕ → Ω → EuclideanSpace ℝ ι}
    (hV : ∀ s, Measurable (V s)) (hindep : iIndepFun V P)
    (hL2 : ∀ s i, MemLp (fun ω ↦ V s ω i) 2 P)
    (hmean : ∀ s i, ∫ ω, V s ω i ∂P = 0)
    {σ : ℝ} (hvar : ∀ s i, ∫ ω, (V s ω i) ^ 2 ∂P ≤ σ ^ 2)
    {t : ℝ} (ht : 0 < t) (m : ℕ) :
    P {ω | t ≤ maxDisp (fun s ↦ V s ω) m} ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) ^ 2 * (m : ℝ) * σ ^ 2 / t ^ 2) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hzero : ∀ ω, maxDisp (fun s ↦ V s ω) m = 0 := fun ω ↦ by
      rw [maxDisp_def]
      refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_) (Finset.le_sup'_of_le _
        (Finset.mem_range.mpr (Nat.zero_lt_succ m)) (norm_nonneg _))
      have h0 : additivePath (0 : EuclideanSpace ℝ ι) (fun s ↦ V s ω) k = 0 := by
        ext i
        exact (hι.false i).elim
      simp [h0]
    have hempty : {ω | t ≤ maxDisp (fun s ↦ V s ω) m} = ∅ := by
      ext ω
      simp [hzero ω, ht]
    rw [hempty, measure_empty]
    exact bot_le
  let d : ℝ := Fintype.card ι
  have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hsub : {ω | t ≤ maxDisp (fun s ↦ V s ω) m} ⊆
      ⋃ i : ι, {ω | t / √d ≤ (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ |∑ s ∈ Finset.range k, V s ω i|)} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, maxDisp_def, Finset.le_sup'_iff] at hω
    obtain ⟨k, hk, hnorm⟩ := hω
    rw [Set.mem_iUnion]
    have hsq : t ^ 2 ≤ ∑ i : ι, |∑ s ∈ Finset.range k, V s ω i| ^ 2 := by
      have h1 : t ^ 2 ≤ ‖additivePath (0 : EuclideanSpace ℝ ι) (fun s ↦ V s ω) k‖ ^ 2 :=
        pow_le_pow_left₀ ht.le hnorm 2
      rw [additivePath_def, zero_add, EuclideanSpace.norm_sq_eq] at h1
      simpa [Real.norm_eq_abs] using h1
    by_contra! hnot
    have hlt : ∀ i : ι, |∑ s ∈ Finset.range k, V s ω i| < t / √d := fun i ↦ by
      have hi := hnot i
      rw [Set.mem_ofPred_eq, not_le] at hi
      exact (Finset.le_sup'_of_le (fun k' ↦ |∑ s ∈ Finset.range k', V s ω i|) hk le_rfl).trans_lt
        hi
    have hsum_lt : ∑ i : ι, |∑ s ∈ Finset.range k, V s ω i| ^ 2 <
        ∑ _i : ι, (t / √d) ^ 2 :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
        pow_lt_pow_left₀ (hlt i) (abs_nonneg _) two_ne_zero
    have h3 : ∑ _i : ι, (t / √d) ^ 2 = t ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_pow, Real.sq_sqrt hd_pos.le]
      change d * (t ^ 2 / d) = t ^ 2
      field_simp [hd_pos.ne']
    linarith
  have hcoord : ∀ i : ι,
      P {ω | t / √d ≤ (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
          (fun k ↦ |∑ s ∈ Finset.range k, V s ω i|)} ≤
        ENNReal.ofReal (d * (m : ℝ) * σ ^ 2 / t ^ 2) := by
    intro i
    have hi_meas : ∀ s, Measurable (fun ω ↦ V s ω i) := fun s ↦
      (EuclideanSpace.proj i).continuous.measurable.comp (hV s)
    have hi_indep : iIndepFun (fun s ω ↦ V s ω i) P :=
      hindep.comp (fun _ v ↦ v i) fun _ ↦ (EuclideanSpace.proj i).continuous.measurable
    have htd : 0 < t / √d := div_pos ht (Real.sqrt_pos.mpr hd_pos)
    refine (kolmogorov_maximal_ineq hi_meas hi_indep (fun s ↦ hL2 s i) (fun s ↦ hmean s i)
      htd m).trans (ENNReal.ofReal_le_ofReal ?_)
    have hsum_le : ∑ s ∈ Finset.range m, ∫ ω, (V s ω i) ^ 2 ∂P ≤ (m : ℝ) * σ ^ 2 := by
      calc ∑ s ∈ Finset.range m, ∫ ω, (V s ω i) ^ 2 ∂P
          ≤ ∑ _s ∈ Finset.range m, σ ^ 2 := Finset.sum_le_sum fun s _ ↦ hvar s i
        _ = (m : ℝ) * σ ^ 2 := by simp
    have hden : 0 < (t / √d) ^ 2 := pow_pos htd 2
    calc (∑ s ∈ Finset.range m, ∫ ω, (V s ω i) ^ 2 ∂P) / (t / √d) ^ 2
        ≤ ((m : ℝ) * σ ^ 2) / (t / √d) ^ 2 := div_le_div_of_nonneg_right hsum_le hden.le
      _ = d * (m : ℝ) * σ ^ 2 / t ^ 2 := by
          rw [div_pow, Real.sq_sqrt hd_pos.le]
          field_simp [ht.ne', hd_pos.ne']
  calc P {ω | t ≤ maxDisp (fun s ↦ V s ω) m}
      ≤ P (⋃ i : ι, {ω | t / √d ≤ (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
          (fun k ↦ |∑ s ∈ Finset.range k, V s ω i|)}) := measure_mono hsub
    _ ≤ ∑' i : ι, P {ω | t / √d ≤ (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
          (fun k ↦ |∑ s ∈ Finset.range k, V s ω i|)} := measure_iUnion_le _
    _ = ∑ i : ι, P {ω | t / √d ≤ (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
          (fun k ↦ |∑ s ∈ Finset.range k, V s ω i|)} := tsum_fintype _
    _ ≤ ∑ _i : ι, ENNReal.ofReal (d * (m : ℝ) * σ ^ 2 / t ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = ENNReal.ofReal ((Fintype.card ι : ℝ) ^ 2 * (m : ℝ) * σ ^ 2 / t ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast (Fintype.card ι),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        dsimp only [d]
        ring

/-- Normalized Kolmogorov union tail bound `(Fintype.card ι) ^ 2 / r ^ 2` for the running maximal
displacement of a finite-dimensional zero-mean independent walk with `0 < m` and `0 < σ`. -/
theorem prob_maxDisp_ge_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : ℕ → Ω → EuclideanSpace ℝ ι}
    (hV : ∀ s, Measurable (V s)) (hindep : iIndepFun V P)
    (hL2 : ∀ s i, MemLp (fun ω ↦ V s ω i) 2 P)
    (hmean : ∀ s i, ∫ ω, V s ω i ∂P = 0)
    {σ : ℝ} (hσ : 0 < σ) (hvar : ∀ s i, ∫ ω, (V s ω i) ^ 2 ∂P ≤ σ ^ 2)
    {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 0 < m) :
    P {ω | r * Real.sqrt m * σ ≤ maxDisp (fun s ↦ V s ω) m} ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) ^ 2 / r ^ 2) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ht : 0 < r * Real.sqrt m * σ := mul_pos (mul_pos hr (Real.sqrt_pos.mpr hm0)) hσ
  refine (prob_maxDisp_ge_le_of_pos hV hindep hL2 hmean hvar ht m).trans
    (le_of_eq (congrArg ENNReal.ofReal ?_))
  rw [mul_pow, mul_pow, Real.sq_sqrt hm0.le]
  field_simp [hr.ne', hm0.ne', hσ.ne']

/-- Layer-cake expectation bound
`∫⁻ ω, ENNReal.ofReal (maxDisp V m) ∂P ≤ ENNReal.ofReal (2 * Fintype.card ι * √m * σ)`
for a finite-dimensional zero-mean independent walk. -/
theorem lintegral_maxDisp_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : ℕ → Ω → EuclideanSpace ℝ ι}
    (hV : ∀ s, Measurable (V s)) (hindep : iIndepFun V P)
    (hL2 : ∀ s i, MemLp (fun ω ↦ V s ω i) 2 P)
    (hmean : ∀ s i, ∫ ω, V s ω i ∂P = 0)
    {σ : ℝ} (hσ : 0 ≤ σ) (hvar : ∀ s i, ∫ ω, (V s ω i) ^ 2 ∂P ≤ σ ^ 2) (m : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (maxDisp (fun s ↦ V s ω) m) ∂P ≤
      ENNReal.ofReal (2 * (Fintype.card ι : ℝ) * Real.sqrt m * σ) := by
  have hm_meas : Measurable (fun ω ↦ maxDisp (fun s ↦ V s ω) m) := measurable_maxDisp hV m
  have hm_nn : 0 ≤ᵐ[P] fun ω ↦ maxDisp (fun s ↦ V s ω) m :=
    Filter.Eventually.of_forall fun ω ↦ maxDisp_nonneg _ m
  rw [MeasureTheory.lintegral_eq_lintegral_meas_le P hm_nn hm_meas.aemeasurable]
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hzero : ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t ≤ maxDisp (fun s ↦ V s ω) m} = 0 := by
      refine le_antisymm ?_ bot_le
      calc ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t ≤ maxDisp (fun s ↦ V s ω) m}
          ≤ ∫⁻ _t in Set.Ioi (0 : ℝ), (0 : ℝ≥0∞) := by
            refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
            have h := prob_maxDisp_ge_le_of_pos hV hindep hL2 hmean hvar ht m
            simpa using h
        _ = 0 := lintegral_zero
    rw [hzero]
    exact bot_le
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hzero : ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t ≤ maxDisp (fun s ↦ V s ω) 0} = 0 := by
      refine le_antisymm ?_ bot_le
      calc ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t ≤ maxDisp (fun s ↦ V s ω) 0}
          ≤ ∫⁻ _t in Set.Ioi (0 : ℝ), (0 : ℝ≥0∞) := by
            refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
            have h := prob_maxDisp_ge_le_of_pos hV hindep hL2 hmean hvar ht 0
            simpa using h
        _ = 0 := lintegral_zero
    rw [hzero]
    exact bot_le
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hcard | hcard_pos
  · have hzero : ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t ≤ maxDisp (fun s ↦ V s ω) m} = 0 := by
      refine le_antisymm ?_ bot_le
      calc ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t ≤ maxDisp (fun s ↦ V s ω) m}
          ≤ ∫⁻ _t in Set.Ioi (0 : ℝ), (0 : ℝ≥0∞) := by
            refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
            have h := prob_maxDisp_ge_le_of_pos hV hindep hL2 hmean hvar ht m
            simpa [hcard] using h
        _ = 0 := lintegral_zero
    rw [hzero]
    exact bot_le
  let a : ℝ := (Fintype.card ι : ℝ) * Real.sqrt m * σ
  have ha_pos : 0 < a := by positivity
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 a ∪ Set.Ioi a := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun ht ↦ (le_or_gt t a).imp (fun hle ↦ ⟨ht, hle⟩) id,
      fun h ↦ h.elim And.left fun hgt ↦ lt_trans ha_pos hgt⟩
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) a) (Set.Ioi a) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2
  have hIoc : ∫⁻ t in Set.Ioc (0 : ℝ) a, P {ω | t ≤ maxDisp (fun s ↦ V s ω) m} ≤
      ENNReal.ofReal a := by
    calc ∫⁻ t in Set.Ioc (0 : ℝ) a, P {ω | t ≤ maxDisp (fun s ↦ V s ω) m}
        ≤ ∫⁻ _t in Set.Ioc (0 : ℝ) a, (1 : ℝ≥0∞) :=
          setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ prob_le_one
      _ = ENNReal.ofReal a := by rw [setLIntegral_one, Real.volume_Ioc, sub_zero]
  have hIoi : ∫⁻ t in Set.Ioi a, P {ω | t ≤ maxDisp (fun s ↦ V s ω) m} ≤
      ENNReal.ofReal a := by
    have hcoeff_nn : 0 ≤ (Fintype.card ι : ℝ) ^ 2 * (m : ℝ) * σ ^ 2 := by positivity
    have hpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Set.Ioi a) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha_pos
    have hpow_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi a)] fun t : ℝ ↦ t ^ (-2 : ℝ) :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        Real.rpow_nonneg (ha_pos.trans ht).le _
    have hpow_lint : ∫⁻ t in Set.Ioi a, ENNReal.ofReal (t ^ (-2 : ℝ)) = ENNReal.ofReal (a⁻¹) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hpow_int hpow_nn,
        integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha_pos]
      congr 1
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
      ring
    calc ∫⁻ t in Set.Ioi a, P {ω | t ≤ maxDisp (fun s ↦ V s ω) m}
        ≤ ∫⁻ t in Set.Ioi a, ENNReal.ofReal ((Fintype.card ι : ℝ) ^ 2 * (m : ℝ) * σ ^ 2) *
            ENNReal.ofReal (t ^ (-2 : ℝ)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
          have ht_pos : 0 < t := lt_trans ha_pos ht
          refine (prob_maxDisp_ge_le_of_pos hV hindep hL2 hmean hvar ht_pos m).trans
            (le_of_eq ?_)
          rw [← ENNReal.ofReal_mul hcoeff_nn]
          congr 1
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le,
            Real.rpow_natCast, div_eq_mul_inv]
      _ = ENNReal.ofReal ((Fintype.card ι : ℝ) ^ 2 * (m : ℝ) * σ ^ 2) *
            ∫⁻ t in Set.Ioi a, ENNReal.ofReal (t ^ (-2 : ℝ)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal ((Fintype.card ι : ℝ) ^ 2 * (m : ℝ) * σ ^ 2) *
            ENNReal.ofReal (a⁻¹) := by
          rw [hpow_lint]
      _ = ENNReal.ofReal a := by
          rw [← ENNReal.ofReal_mul hcoeff_nn]
          congr 1
          have hsq : (Real.sqrt m) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
          have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcard_pos)
          dsimp only [a]
          field_simp [hσ_pos.ne', (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm_pos)).ne', hcard_ne]
          nlinarith [hsq]
  rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
  calc (∫⁻ t in Set.Ioc 0 a, P {ω | t ≤ maxDisp (fun s ↦ V s ω) m}) +
        (∫⁻ t in Set.Ioi a, P {ω | t ≤ maxDisp (fun s ↦ V s ω) m})
      ≤ ENNReal.ofReal a + ENNReal.ofReal a := add_le_add hIoc hIoi
    _ = ENNReal.ofReal (2 * (Fintype.card ι : ℝ) * Real.sqrt m * σ) := by
        rw [← ENNReal.ofReal_add ha_pos.le ha_pos.le]
        congr 1
        dsimp only [a]
        ring

end MaxDispBounds

/-! ### 4. Ball-Exit Step and Time Lower Bounds on `EuclideanSpace` and `PeriodicTorus` -/

section ExitBallLowerBounds

/-- Quadratic lower bound `d ^ 2 / (32 * (Fintype.card ι) ^ 2 * σ ^ 2)` on the expected ball-exit
step for a finite-dimensional zero-mean independent additive walk. -/
theorem meanExitBallStep_euclidean_ge {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] (x₀ : Ω → EuclideanSpace ℝ ι)
    {V : ℕ → Ω → EuclideanSpace ℝ ι}
    (hV : ∀ s, Measurable (V s)) (hindep : iIndepFun V P)
    (hL2 : ∀ s i, MemLp (fun ω ↦ V s ω i) 2 P)
    (hmean : ∀ s i, ∫ ω, V s ω i ∂P = 0)
    {σ : ℝ} (hσ : 0 < σ) (hvar : ∀ s i, ∫ ω, (V s ω i) ^ 2 ∂P ≤ σ ^ 2)
    {d : ℝ} (hd : 0 < d) :
    ENNReal.ofReal (d ^ 2 / (32 * (Fintype.card ι : ℝ) ^ 2 * σ ^ 2)) ≤
      meanExitBallTime P (fun m ω ↦ x₀ ω + additivePath 0 (fun s ↦ V s ω) m) d := by
  by_cases hcard : Fintype.card ι = 0
  · rw [hcard]
    simp
  have hcard_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
  let Z : ℕ → Ω → EuclideanSpace ℝ ι :=
    fun m ω ↦ x₀ ω + additivePath 0 (fun s ↦ V s ω) m
  let Z₀ : ℕ → Ω → EuclideanSpace ℝ ι :=
    fun m ω ↦ additivePath 0 (fun s ↦ V s ω) m
  have hZ_eq : exitBallStep Z d = exitBallStep Z₀ d := by
    ext ω
    simp only [exitBallStep_apply, Z, Z₀]
    congr 1
    ext m ω'
    rw [dist_add_left]
  change ENNReal.ofReal (d ^ 2 / (32 * (Fintype.card ι : ℝ) ^ 2 * σ ^ 2)) ≤
    meanExitBallTime P Z d
  rw [meanExitBallTime_def, hZ_eq]
  set E : ℝ≥0∞ := ∫⁻ ω, ENat.toENNReal (exitBallStep Z₀ d ω) ∂P
  by_cases hE_top : E = ⊤
  · rw [hE_top]
    exact le_top
  have hZ₀_meas : ∀ m, Measurable (Z₀ m) := fun m ↦ by
    simp_rw [Z₀, additivePath_def, zero_add]
    exact Finset.measurable_sum (Finset.range m) fun s _ ↦ hV s
  have hτ_meas : Measurable (exitBallStep Z₀ d) := measurable_exitBallStep hZ₀_meas d
  have h1_le_τ : ∀ ω, 1 ≤ exitBallStep Z₀ d ω := one_le_exitBallStep_of_pos Z₀ hd
  have h1_le_E : (1 : ℝ≥0∞) ≤ E := by
    calc (1 : ℝ≥0∞) = ∫⁻ _ω, (1 : ℝ≥0∞) ∂P := by rw [lintegral_one, measure_univ]
      _ ≤ E := lintegral_mono fun ω ↦ by
          have hle : ((1 : ℕ) : WithTop ℕ) ≤ exitBallStep Z₀ d ω := h1_le_τ ω
          have h := ENat.toENNReal_mono hle
          rwa [toENNReal_withTop_coe, Nat.cast_one] at h
  have hE_real_ge_one : 1 ≤ E.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top hE_top).mpr h1_le_E
  let M : ℕ := Nat.floor (2 * E.toReal)
  have hM_le : (M : ℝ) ≤ 2 * E.toReal := Nat.floor_le (by linarith)
  have h2E_lt : 2 * E.toReal < (M : ℝ) + 1 := Nat.lt_floor_add_one (2 * E.toReal)
  have hmarkov : ((M + 1 : ℕ) : ℝ≥0∞) *
      P {ω | ((M + 1 : ℕ) : WithTop ℕ) ≤ exitBallStep Z₀ d ω} ≤ E := by
    have hset : {ω | ((M + 1 : ℕ) : WithTop ℕ) ≤ exitBallStep Z₀ d ω} =
        {ω | ((M + 1 : ℕ) : ℝ≥0∞) ≤ ENat.toENNReal (exitBallStep Z₀ d ω)} := by
      ext ω
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      rcases eq_or_ne (exitBallStep Z₀ d ω) ⊤ with htop | hne
      · rw [htop, toENNReal_withTop_top]
        simp
      · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
        rw [← hk, ENat.some_eq_natCast, toENNReal_withTop_coe, Nat.cast_le, Nat.cast_le]
    rw [hset]
    have hf_meas : Measurable (fun ω ↦ ENat.toENNReal (exitBallStep Z₀ d ω)) :=
      (measurable_of_countable fun t : WithTop ℕ ↦ ENat.toENNReal t).comp hτ_meas
    exact mul_meas_ge_le_lintegral₀ hf_meas.aemeasurable ((M + 1 : ℕ) : ℝ≥0∞)
  have htail_le : P.real {ω | ((M + 1 : ℕ) : WithTop ℕ) ≤ exitBallStep Z₀ d ω} ≤ 1 / 2 := by
    have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hreal : ((M : ℝ) + 1) *
        P.real {ω | ((M + 1 : ℕ) : WithTop ℕ) ≤ exitBallStep Z₀ d ω} ≤ E.toReal := by
      have h' := (ENNReal.toReal_le_toReal
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (M + 1)) (measure_ne_top P _)) hE_top).mpr
        hmarkov
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one] at h'
      exact h'
    have hle : ((M : ℝ) + 1) * P.real {ω | ((M + 1 : ℕ) : WithTop ℕ) ≤ exitBallStep Z₀ d ω} ≤
        ((M : ℝ) + 1) / 2 := by linarith
    nlinarith
  have hhalf_eq : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have hcompl_ge : (2⁻¹ : ℝ≥0∞) ≤ P {ω | exitBallStep Z₀ d ω ≤ (M : WithTop ℕ)} := by
    let S : Set Ω := {ω | ((M + 1 : ℕ) : WithTop ℕ) ≤ exitBallStep Z₀ d ω}
    have hS_meas : MeasurableSet S := hτ_meas measurableSet_Ici
    have hcompl_eq : Sᶜ = {ω | exitBallStep Z₀ d ω ≤ (M : WithTop ℕ)} := by
      ext ω
      rw [Set.mem_compl_iff]
      change ¬ ((M + 1 : ℕ) : WithTop ℕ) ≤ exitBallStep Z₀ d ω ↔
        exitBallStep Z₀ d ω ≤ (M : WithTop ℕ)
      rw [not_le]
      rcases eq_or_ne (exitBallStep Z₀ d ω) ⊤ with htop | hne
      · rw [htop]
        simp
      · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
        rw [← hk, ENat.some_eq_natCast, Nat.cast_lt, Nat.cast_le]
        omega
    rw [← hcompl_eq]
    have hadd := measure_add_measure_compl (μ := P) hS_meas
    rw [measure_univ, add_comm] at hadd
    have hS_le : P S ≤ 2⁻¹ := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P S), hhalf_eq]
      exact ENNReal.ofReal_le_ofReal htail_le
    have hsum_le : 2⁻¹ + P S ≤ 1 := by
      calc (2⁻¹ : ℝ≥0∞) + P S ≤ 2⁻¹ + 2⁻¹ := add_le_add_right hS_le _
        _ = 1 := by simpa [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)
    have hS_ne_top : P S ≠ ⊤ := measure_ne_top P S
    rw [← hadd] at hsum_le
    exact ENNReal.le_of_add_le_add_right hS_ne_top hsum_le
  have hdisp_sub : {ω | exitBallStep Z₀ d ω ≤ (M : WithTop ℕ)} ⊆
      {ω | d ≤ maxDisp (fun s ↦ V s ω) M} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, exitBallStep_le_iff] at hω
    obtain ⟨j, hj, hdist⟩ := hω
    have hnorm : d ≤ ‖additivePath (0 : EuclideanSpace ℝ ι) (fun s ↦ V s ω) j‖ := by
      simpa [Z₀, additivePath_zero, dist_zero_right] using hdist
    exact hnorm.trans (le_maxDisp_of_le (fun s ↦ V s ω) hj)
  have hd_le_lint : ENNReal.ofReal d * 2⁻¹ ≤
      ∫⁻ ω, ENNReal.ofReal (maxDisp (fun s ↦ V s ω) M) ∂P := by
    calc ENNReal.ofReal d * 2⁻¹
        ≤ ENNReal.ofReal d * P {ω | exitBallStep Z₀ d ω ≤ (M : WithTop ℕ)} :=
          mul_le_mul_of_nonneg_left hcompl_ge bot_le
      _ ≤ ENNReal.ofReal d * P {ω | d ≤ maxDisp (fun s ↦ V s ω) M} :=
          mul_le_mul_of_nonneg_left (measure_mono hdisp_sub) bot_le
      _ ≤ ENNReal.ofReal d *
            P {ω | ENNReal.ofReal d ≤ ENNReal.ofReal (maxDisp (fun s ↦ V s ω) M)} := by
          refine mul_le_mul_of_nonneg_left (measure_mono fun ω hω ↦ ?_) bot_le
          exact ENNReal.ofReal_le_ofReal hω
      _ ≤ ∫⁻ ω, ENNReal.ofReal (maxDisp (fun s ↦ V s ω) M) ∂P :=
          mul_meas_ge_le_lintegral₀
            (ENNReal.measurable_ofReal.comp (measurable_maxDisp hV M)).aemeasurable
            (ENNReal.ofReal d)
  have hd_real : d / 2 ≤ 2 * (Fintype.card ι : ℝ) * Real.sqrt M * σ := by
    have hbound := hd_le_lint.trans (lintegral_maxDisp_le hV hindep hL2 hmean hσ.le hvar M)
    rw [hhalf_eq, ← ENNReal.ofReal_mul hd.le] at hbound
    have hbound' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound
    linarith
  have hd_sq : d ^ 2 ≤ 16 * (Fintype.card ι : ℝ) ^ 2 * (M : ℝ) * σ ^ 2 := by
    have h1 : d ≤ 4 * (Fintype.card ι : ℝ) * Real.sqrt M * σ := by linarith
    have h2 : d ^ 2 ≤ (4 * (Fintype.card ι : ℝ) * Real.sqrt M * σ) ^ 2 :=
      pow_le_pow_left₀ hd.le h1 2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)] at h2
    linarith
  have hE_real_lb : d ^ 2 / (32 * (Fintype.card ι : ℝ) ^ 2 * σ ^ 2) ≤ E.toReal := by
    have h1 : d ^ 2 ≤ E.toReal * (32 * (Fintype.card ι : ℝ) ^ 2 * σ ^ 2) := by
      have hnonneg : 0 ≤ (Fintype.card ι : ℝ) ^ 2 * σ ^ 2 := by positivity
      nlinarith [hM_le, hnonneg]
    exact (div_le_iff₀ (by positivity)).mpr h1
  rw [← ENNReal.ofReal_toReal hE_top]
  exact ENNReal.ofReal_le_ofReal hE_real_lb

/-- Pointwise comparison: the ball-exit step of an additive walk projected onto
`PeriodicTorus ι L` is at least that of the corresponding Euclidean additive walk. -/
theorem exitBallStep_torus_ge_euclidean {Ω ι : Type*} [Fintype ι] (L : ℝ)
    (x₀ : Ω → PeriodicTorus ι L) (y₀ : Ω → EuclideanSpace ℝ ι)
    (V : ℕ → Ω → EuclideanSpace ℝ ι) (d : ℝ) (ω : Ω) :
    exitBallStep (fun m ω ↦ y₀ ω + additivePath 0 (fun s ↦ V s ω) m) d ω ≤
      exitBallStep
        (fun m ω ↦ x₀ ω + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) m)) d ω := by
  rcases eq_or_ne
      (exitBallStep (fun m ω ↦ x₀ ω + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) m)) d ω)
      ⊤ with htop | hne
  · rw [htop]
    exact le_top
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
  have hle : exitBallStep
      (fun m ω ↦ x₀ ω + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) m)) d ω ≤
      (k : WithTop ℕ) := by rw [← hk, ENat.some_eq_natCast]
  rw [exitBallStep_le_iff] at hle
  obtain ⟨j, hj, hdist⟩ := hle
  rw [← hk, ENat.some_eq_natCast, exitBallStep_le_iff]
  refine ⟨j, hj, hdist.trans ?_⟩
  rw [additivePath_zero, periodicTorusMk_zero, dist_add_left, dist_add_left]
  simpa [dist_zero_right] using
    (dist_periodicTorusMk_le L (additivePath (0 : EuclideanSpace ℝ ι) (fun s ↦ V s ω) j) 0)

/-- Quadratic lower bound `d ^ 2 / (32 * (Fintype.card ι) ^ 2 * σ ^ 2)` on the expected ball-exit
step for a finite-dimensional zero-mean independent additive walk projected onto
`PeriodicTorus ι L`. -/
theorem meanExitBallStep_torus_ge {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] (L : ℝ) (x₀ : Ω → PeriodicTorus ι L)
    {V : ℕ → Ω → EuclideanSpace ℝ ι}
    (hV : ∀ s, Measurable (V s)) (hindep : iIndepFun V P)
    (hL2 : ∀ s i, MemLp (fun ω ↦ V s ω i) 2 P)
    (hmean : ∀ s i, ∫ ω, V s ω i ∂P = 0)
    {σ : ℝ} (hσ : 0 < σ) (hvar : ∀ s i, ∫ ω, (V s ω i) ^ 2 ∂P ≤ σ ^ 2)
    {d : ℝ} (hd : 0 < d) :
    ENNReal.ofReal (d ^ 2 / (32 * (Fintype.card ι : ℝ) ^ 2 * σ ^ 2)) ≤
      meanExitBallTime P
        (fun m ω ↦ x₀ ω + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) m)) d := by
  refine (meanExitBallStep_euclidean_ge (fun _ ↦ 0) hV hindep hL2 hmean hσ hvar hd).trans ?_
  rw [meanExitBallTime_def, meanExitBallTime_def]
  exact lintegral_mono fun ω ↦
    ENat.toENNReal_mono (exitBallStep_torus_ge_euclidean L x₀ (fun _ ↦ 0) V d ω)

/-- Quadratic lower bound on the expected variable-cost ball-exit time for an i.i.d.
finite-dimensional walk on `EuclideanSpace ℝ ι` via Wald's identity
(`meanExitBallTime_additivePath_eq_mul`). -/
theorem meanExitBallTime_euclidean_ge {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {x₀ : Ω → EuclideanSpace ℝ ι}
    {V : ℕ → Ω → EuclideanSpace ℝ ι}
    {ν : Measure (EuclideanSpace ℝ ι)} {c : EuclideanSpace ℝ ι → ℝ≥0∞}
    (hx₀ : Measurable x₀) (hV : ∀ s, Measurable (V s)) (hindep : iIndepFun V P)
    (hindep₀ : IndepFun x₀ (fun ω k ↦ V k ω) P)
    (hlaw : ∀ s, HasLaw (V s) ν P) (hc : Measurable c)
    (hL2 : ∀ s i, MemLp (fun ω ↦ V s ω i) 2 P)
    (hmean : ∀ s i, ∫ ω, V s ω i ∂P = 0)
    {σ : ℝ} (hσ : 0 < σ) (hvar : ∀ s i, ∫ ω, (V s ω i) ^ 2 ∂P ≤ σ ^ 2)
    {d : ℝ} (hd : 0 < d) :
    ENNReal.ofReal (d ^ 2 / (32 * (Fintype.card ι : ℝ) ^ 2 * σ ^ 2)) * ∫⁻ v, c v ∂ν ≤
      meanDetectionTime P (fun s ω ↦ c (V s ω))
        (exitBallStep (fun m ω ↦ x₀ ω + additivePath 0 (fun s ↦ V s ω) m) d) := by
  by_cases hc0 : ∫⁻ v, c v ∂ν = 0
  · rw [hc0, mul_zero]
    exact bot_le
  have hc_pos : 0 < ∫⁻ v, c v ∂ν := pos_iff_ne_zero.mpr hc0
  have hwald := meanExitBallTime_additivePath_eq_mul (f := id) d hx₀ hV measurable_id hindep
    hindep₀ hlaw hc hc_pos
  simp only [id_eq] at hwald
  rw [hwald]
  exact mul_le_mul_of_nonneg_right
    (meanExitBallStep_euclidean_ge x₀ hV hindep hL2 hmean hσ hvar hd) bot_le

/-- Quadratic lower bound on the expected variable-cost ball-exit time for an i.i.d.
finite-dimensional walk projected onto `PeriodicTorus ι L` via Wald's identity. -/
theorem meanExitBallTime_torus_ge {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] (L : ℝ) {x₀ : Ω → PeriodicTorus ι L}
    {V : ℕ → Ω → EuclideanSpace ℝ ι}
    {ν : Measure (EuclideanSpace ℝ ι)} {c : EuclideanSpace ℝ ι → ℝ≥0∞}
    (hx₀ : Measurable x₀) (hV : ∀ s, Measurable (V s)) (hindep : iIndepFun V P)
    (hindep₀ : IndepFun x₀ (fun ω k ↦ V k ω) P)
    (hlaw : ∀ s, HasLaw (V s) ν P) (hc : Measurable c)
    (hL2 : ∀ s i, MemLp (fun ω ↦ V s ω i) 2 P)
    (hmean : ∀ s i, ∫ ω, V s ω i ∂P = 0)
    {σ : ℝ} (hσ : 0 < σ) (hvar : ∀ s i, ∫ ω, (V s ω i) ^ 2 ∂P ≤ σ ^ 2)
    {d : ℝ} (hd : 0 < d) :
    ENNReal.ofReal (d ^ 2 / (32 * (Fintype.card ι : ℝ) ^ 2 * σ ^ 2)) * ∫⁻ v, c v ∂ν ≤
      meanDetectionTime P (fun s ω ↦ c (V s ω))
        (exitBallStep
          (fun m ω ↦ x₀ ω + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) m)) d) := by
  by_cases hc0 : ∫⁻ v, c v ∂ν = 0
  · rw [hc0, mul_zero]
    exact bot_le
  have hc_pos : 0 < ∫⁻ v, c v ∂ν := pos_iff_ne_zero.mpr hc0
  rw [meanExitBallTime_additivePath_eq_mul d hx₀ hV (measurable_periodicTorusMk L) hindep hindep₀
    hlaw hc hc_pos]
  exact mul_le_mul_of_nonneg_right
    (meanExitBallStep_torus_ge L x₀ hV hindep hL2 hmean hσ hvar hd) bot_le

/-- Coordinate second-moment bound by step-norm essential supremum times expected step norm. -/
theorem integral_coord_sq_le_bound_mul_norm {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {V : Ω → EuclideanSpace ℝ ι} (hV : Integrable V P)
    {L : ℝ} (hbound : ∀ᵐ ω ∂P, ‖V ω‖ ≤ L) (i : ι) :
    ∫ ω, (V ω i) ^ 2 ∂P ≤ L * ∫ ω, ‖V ω‖ ∂P := by
  have hi_meas : AEStronglyMeasurable (fun ω ↦ V ω i) P :=
    (EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hV.aestronglyMeasurable
  have hRHS_int : Integrable (fun ω ↦ L * ‖V ω‖) P := hV.norm.const_mul L
  have hae : ∀ᵐ ω ∂P, (V ω i) ^ 2 ≤ L * ‖V ω‖ := by
    filter_upwards [hbound] with ω hω
    have hi : |V ω i| ≤ ‖V ω‖ := PiLp.norm_apply_le (V ω) i
    calc (V ω i) ^ 2 = |V ω i| ^ 2 := (sq_abs _).symm
      _ ≤ ‖V ω‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hi 2
      _ = ‖V ω‖ * ‖V ω‖ := sq _
      _ ≤ L * ‖V ω‖ := mul_le_mul_of_nonneg_right hω (norm_nonneg _)
  have hLHS_int : Integrable (fun ω ↦ (V ω i) ^ 2) P := by
    refine hRHS_int.mono' (hi_meas.pow 2) ?_
    filter_upwards [hae] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hω
  calc ∫ ω, (V ω i) ^ 2 ∂P ≤ ∫ ω, L * ‖V ω‖ ∂P := integral_mono_ae hLHS_int hRHS_int hae
    _ = L * ∫ ω, ‖V ω‖ ∂P := integral_const_mul L _

end ExitBallLowerBounds

end PaperLib.ProbabilityTheory

end
