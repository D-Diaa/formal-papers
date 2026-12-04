/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Dynamics.BirkhoffSum.Cyclic
public import TauCeti.Dynamics.Ergodic.MeasurePreserving
public import PaperLib.Dynamics.Ergodic.AtkinsonRecurrence
public import PaperLib.Dynamics.Ergodic.BouschMane

import PaperLib.Analysis.ErgodicDualityPrinciple.ErgodicOptimization
import Mathlib.Dynamics.BirkhoffSum.QuasiMeasurePreserving
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cyclic Birkhoff Cohomology, Bousch--Mañé Subactions, and Atkinson Recurrence

This module bridges cyclic Birkhoff cohomology, periodic-orbit invariant probability measures,
ergodic optimization duality, Bousch--Mañé Lipschitz subactions, and Atkinson's recurrence
theorem for zero-mean cocycles under standard Lean axioms.

## Main declarations

1. **Coboundary vanishing and cyclic Birkhoff averages**:
   - `Dynamics.ErgodicBirkhoffInterop.birkhoffSum_sub_comp` and
     `Dynamics.ErgodicBirkhoffInterop.birkhoffSum_sub_apply_comp`: telescoping Birkhoff sums of
     coboundaries.
   - `Dynamics.ErgodicBirkhoffInterop.coboundary_vanishes_on_all_periodicOrbits`,
     `Dynamics.ErgodicBirkhoffInterop.coboundary_sub_apply_vanishes_on_periodicOrbits`,
     `Dynamics.ErgodicBirkhoffInterop.coboundary_birkhoffAverage_eq_zero_of_isPeriodicPt`:
     vanishing of coboundary Birkhoff sums and averages on every periodic orbit.
   - `Dynamics.ErgodicBirkhoffInterop.exists_coboundary_iff_forall_birkhoffSum_eq_zero` and
     `Dynamics.ErgodicBirkhoffInterop.cyclicCorrection_sub_add_invariant_of_cohomologous`:
     cyclic-map Livšic-style characterization and invariance of `TauCeti.cyclicCorrection`.

2. **Periodic-orbit invariant probability measures and ergodic optimization duality**:
   - `Dynamics.ErgodicBirkhoffInterop.periodicOrbitMeasure`,
     `Dynamics.ErgodicBirkhoffInterop.isProbabilityMeasure_periodicOrbitMeasure`,
     `Dynamics.ErgodicBirkhoffInterop.measurePreserving_periodicOrbitMeasure`,
     `Dynamics.ErgodicBirkhoffInterop.periodicOrbitProbMeasure`,
     `Dynamics.ErgodicBirkhoffInterop.integral_periodicOrbitMeasure`: periodic-orbit empirical
     measures, `T`-invariance via `Function.IsPeriodicPt.birkhoffSum_apply_eq`, and integral
     identification with `birkhoffAverage`.
   - `Dynamics.ErgodicBirkhoffInterop.ergodicMaximalMean`,
     `Dynamics.ErgodicBirkhoffInterop.ergodicMaximalMean_eq_sInf_subaction_sup`,
     `Dynamics.ErgodicBirkhoffInterop.minErgodicAvg_eq_sSup_subaction_inf`,
     `Dynamics.ErgodicBirkhoffInterop.ergodicMaximalMean_periodic_lowerBound`,
     `Dynamics.ErgodicBirkhoffInterop.minErgodicAvg_le_periodic_birkhoffAverage`,
     `Dynamics.ErgodicBirkhoffInterop.birkhoffAverage_le_ciSup_subaction`,
     `Dynamics.ErgodicBirkhoffInterop.ergodicMaximalMean_eq_ciSup_birkhoffAverage_of_iterate_eq_id`.

3. **Bousch--Mañé subaction equivalence and cyclic Birkhoff characterization**:
   - `Dynamics.ErgodicBirkhoffInterop.bouschMane_nonneg_iff_invariantMeasure_nonneg`,
     `Dynamics.ErgodicBirkhoffInterop.cyclicBirkhoff_invariantMeasure_zero_iff_bouschMane`,
     `Dynamics.ErgodicBirkhoffInterop.bouschMane_implies_periodic_birkhoffSum_zero`, and the
     cyclic three-way equivalence
     `cyclic_birkhoffSum_zero_iff_invariantMeasure_zero_iff_continuousCoboundary`.

4. **Atkinson recurrence transfer for zero-mean cocycles and factors**:
   - `Dynamics.ErgodicBirkhoffInterop.atkinsonRecurrence_zeroMean_cocycle_bridge`,
     `Dynamics.ErgodicBirkhoffInterop.atkinsonRecurrence_coboundary_poincare`,
     `Dynamics.ErgodicBirkhoffInterop.atkinsonRecurrence_factor_transfer`,
     `Dynamics.ErgodicBirkhoffInterop.bouschMane_subaction_ae_coboundary_and_atkinson`,
     `Dynamics.ErgodicBirkhoffInterop.exists_lipschitz_subaction_ae_coboundary_and_atkinson`.

5. **Concrete non-vacuity witnesses**:
   - `Dynamics.ErgodicBirkhoffInterop.bool_not_cyclic_bouschMane_atkinson_witness` and
     `Dynamics.ErgodicBirkhoffInterop.bool_not_indicator_ergodicMeans_eq_half`: explicit witnesses
     on `Bool` with `Bool.not`, `MeasureTheory.uniformBoolMeasure`, `MeasureTheory.boolSignObs`,
     and the indicator observable `fun b ↦ if b then 1 else 0`.
-/

public section

open Filter Finset Function MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Dynamics.ErgodicBirkhoffInterop

/-! ### Section 1: Coboundary vanishing and cyclic Birkhoff averages -/

section CoboundaryVanishing

/-- Telescoping identity for the Birkhoff sum of a forward coboundary `x ↦ u (T x) - u x`. -/
theorem birkhoffSum_sub_comp {X E : Type*} [AddCommGroup E]
    (T : X → X) (u : X → E) (n : ℕ) (x : X) :
    birkhoffSum T (fun y ↦ u (T y) - u y) n x = u (T^[n] x) - u x := by
  have h :
      (∑ k ∈ Finset.range n, (u (T (T^[k] x)) - u (T^[k] x))) =
        ∑ k ∈ Finset.range n, (u (T^[k + 1] x) - u (T^[k] x)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Function.iterate_succ_apply']
  rw [birkhoffSum, h, Finset.sum_range_sub (fun k ↦ u (T^[k] x)) n]
  simp only [Function.iterate_zero, id_eq]

/-- Telescoping identity for the Birkhoff sum of a backward coboundary `x ↦ u x - u (T x)`. -/
theorem birkhoffSum_sub_apply_comp {X E : Type*} [AddCommGroup E]
    (T : X → X) (u : X → E) (n : ℕ) (x : X) :
    birkhoffSum T (fun y ↦ u y - u (T y)) n x = u x - u (T^[n] x) := by
  have h :
      (∑ k ∈ Finset.range n, (u (T^[k] x) - u (T (T^[k] x)))) =
        ∑ k ∈ Finset.range n, (u (T^[k] x) - u (T^[k + 1] x)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Function.iterate_succ_apply']
  rw [birkhoffSum, h, Finset.sum_range_sub' (fun k ↦ u (T^[k] x)) n]
  simp only [Function.iterate_zero, id_eq]

/-- Every forward coboundary `f = u ∘ T - u` has vanishing Birkhoff sum along every periodic
orbit. -/
theorem coboundary_vanishes_on_all_periodicOrbits {X E : Type*} [AddCommGroup E]
    {T : X → X} {f u : X → E} (hf : ∀ x, f x = u (T x) - u x)
    {m : ℕ} {x : X} (hx : Function.IsPeriodicPt T m x) :
    birkhoffSum T f m x = 0 := by
  have hfeq : f = fun y ↦ u (T y) - u y := funext hf
  rw [hfeq, birkhoffSum_sub_comp, hx.eq, sub_self]

/-- Every backward coboundary `f = u - u ∘ T` has vanishing Birkhoff sum along every periodic
orbit. -/
theorem coboundary_sub_apply_vanishes_on_periodicOrbits {X E : Type*} [AddCommGroup E]
    {T : X → X} {f u : X → E} (hf : ∀ x, f x = u x - u (T x))
    {m : ℕ} {x : X} (hx : Function.IsPeriodicPt T m x) :
    birkhoffSum T f m x = 0 := by
  have hfeq : f = fun y ↦ u y - u (T y) := funext hf
  rw [hfeq, birkhoffSum_sub_apply_comp, hx.eq, sub_self]

/-- Every forward coboundary `f = u ∘ T - u` has vanishing Birkhoff average along every periodic
orbit. -/
theorem coboundary_birkhoffAverage_eq_zero_of_isPeriodicPt {𝕜 X E : Type*}
    [DivisionSemiring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {T : X → X} {f u : X → E} (hf : ∀ x, f x = u (T x) - u x)
    {m : ℕ} {x : X} (hx : Function.IsPeriodicPt T m x) :
    birkhoffAverage 𝕜 T f m x = 0 := by
  simp only [birkhoffAverage, coboundary_vanishes_on_all_periodicOrbits hf hx, smul_zero]

/-- Cohomologous observables have equal Birkhoff sums along every periodic orbit. -/
theorem birkhoffSum_eq_of_cohomologous_isPeriodicPt {X E : Type*} [AddCommGroup E]
    {T : X → X} {f g u : X → E} (hcoh : ∀ x, g x = f x + u (T x) - u x)
    {m : ℕ} {x : X} (hx : Function.IsPeriodicPt T m x) :
    birkhoffSum T g m x = birkhoffSum T f m x := by
  have hgeq : g = f + fun y ↦ u (T y) - u y := by
    ext y
    simp only [Pi.add_apply, hcoh y]
    abel
  rw [hgeq, birkhoffSum_add_apply, birkhoffSum_sub_comp, hx.eq, sub_self, add_zero]

/-- On a cyclic map `T^[m] = id` with `m` invertible in `𝕜`, an observable `f : X → E` is a
coboundary `f = u ∘ T - u` if and only if all its `m`-step Birkhoff sums vanish. -/
theorem exists_coboundary_iff_forall_birkhoffSum_eq_zero {𝕜 X E : Type*}
    [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {T : X → X} (f : X → E) {m : ℕ} (hT : T^[m] = id) (hm : (m : 𝕜) ≠ 0) :
    (∃ u : X → E, ∀ x, f x = u (T x) - u x) ↔ ∀ x, birkhoffSum T f m x = 0 := by
  have hiff := TauCeti.exists_add_apply_sub_eq_iff (𝕜 := 𝕜) T f (0 : X → E) hT hm rfl
  simp only [Pi.zero_apply, smul_zero] at hiff
  rw [← hiff]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨-u, fun x ↦ ?_⟩
    simp only [Pi.neg_apply, hu x]
    abel
  · rintro ⟨c, hc⟩
    refine ⟨-c, fun x ↦ ?_⟩
    have hcx := hc x
    simp only [Pi.neg_apply]
    have : f x - (-c (T x) - -c x) = f x + c (T x) - c x := by abel
    rw [← sub_eq_zero, this, hcx]

/-- Cohomology invariance of `TauCeti.cyclicCorrection`: if `g x = f x + u (T x) - u x` on a
cyclic map `T^[m] = id` with `(m : 𝕜) ≠ 0`, then
`cyclicCorrection 𝕜 T g m - cyclicCorrection 𝕜 T f m + u` is `T`-invariant. -/
theorem cyclicCorrection_sub_add_invariant_of_cohomologous {𝕜 X E : Type*}
    [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {T : X → X} {f g u : X → E} {m : ℕ} (hT : T^[m] = id) (hm : (m : 𝕜) ≠ 0)
    (hcoh : ∀ x, g x = f x + u (T x) - u x) :
    (TauCeti.cyclicCorrection 𝕜 T g m - TauCeti.cyclicCorrection 𝕜 T f m + u) ∘ T =
      TauCeti.cyclicCorrection 𝕜 T g m - TauCeti.cyclicCorrection 𝕜 T f m + u := by
  ext x
  have hx : Function.IsPeriodicPt T m x := congrFun hT x
  have havg : birkhoffAverage 𝕜 T g m x = birkhoffAverage 𝕜 T f m x := by
    simp only [birkhoffAverage, birkhoffSum_eq_of_cohomologous_isPeriodicPt hcoh hx]
  have hcg := TauCeti.cyclicCorrection_apply_sub_cyclicCorrection (𝕜 := 𝕜) T g hx hm
  have hcf := TauCeti.cyclicCorrection_apply_sub_cyclicCorrection (𝕜 := 𝕜) T f hx hm
  have hgx := hcoh x
  simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply]
  have hdiff :
      (TauCeti.cyclicCorrection 𝕜 T g m (T x) - TauCeti.cyclicCorrection 𝕜 T f m (T x) + u (T x)) -
        (TauCeti.cyclicCorrection 𝕜 T g m x - TauCeti.cyclicCorrection 𝕜 T f m x + u x) = 0 := by
    calc
      (TauCeti.cyclicCorrection 𝕜 T g m (T x) - TauCeti.cyclicCorrection 𝕜 T f m (T x) + u (T x)) -
          (TauCeti.cyclicCorrection 𝕜 T g m x - TauCeti.cyclicCorrection 𝕜 T f m x + u x)
          = (TauCeti.cyclicCorrection 𝕜 T g m (T x) - TauCeti.cyclicCorrection 𝕜 T g m x) -
              (TauCeti.cyclicCorrection 𝕜 T f m (T x) - TauCeti.cyclicCorrection 𝕜 T f m x) +
              (u (T x) - u x) := by abel
      _ = (birkhoffAverage 𝕜 T g m x - g x) - (birkhoffAverage 𝕜 T f m x - f x) +
            (u (T x) - u x) := by rw [hcg, hcf]
      _ = 0 := by rw [havg, hgx]; abel
  exact sub_eq_zero.mp hdiff

end CoboundaryVanishing

/-! ### Section 2: Periodic-orbit invariant probability measures and ergodic optimization duality -/

section PeriodicOrbitAndDuality

private lemma measure_finset_sum_apply {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (μ : ι → Measure X) (A : Set X) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]

private lemma integrable_finset_sum_measure' {X ι E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] (s : Finset ι) (μ : ι → Measure X) (f : X → E)
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure' {X ι E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (μ : ι → Measure X) (f : X → E)
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable f (μ a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Integrable f (μ i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure hfa (integrable_finset_sum_measure' s μ f hfs), ih hfs]

private lemma continuous_finset_sum' {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (continuous_const : Continuous (fun _ : X ↦ (0 : ℝ)))
  | insert a s ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum' {X ι : Type*} [MeasurableSpace X]
    {μ : Measure X} (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero X ℝ μ
  | insert a s ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {X ι : Type*} [MeasurableSpace X]
    {μ : Measure X} (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hEq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hEq, Finset.sum_insert ha,
      integral_add hfa (integrable_finset_sum' s f hfs), ih hfs]

/-- The uniform empirical measure supported on the `m`-step orbit segment
`x, T x, ..., T^[m - 1] x`. -/
@[expose]
noncomputable def periodicOrbitMeasure {X : Type*} [MeasurableSpace X]
    (T : X → X) (m : ℕ) (x : X) : Measure X :=
  (m : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range m, Measure.dirac (T^[j] x)

/-- Definitional formula for `periodicOrbitMeasure`. -/
lemma periodicOrbitMeasure_def {X : Type*} [MeasurableSpace X]
    (T : X → X) (m : ℕ) (x : X) :
    periodicOrbitMeasure T m x =
      (m : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range m, Measure.dirac (T^[j] x) := rfl

/-- Evaluation of `periodicOrbitMeasure` on a set. -/
@[simp]
lemma periodicOrbitMeasure_apply {X : Type*} [MeasurableSpace X]
    (T : X → X) (m : ℕ) (x : X) (s : Set X) :
    periodicOrbitMeasure T m x s =
      (m : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.range m, Measure.dirac (T^[j] x) s := by
  rw [periodicOrbitMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    measure_finset_sum_apply]

/-- For `m ≠ 0`, `periodicOrbitMeasure T m x` is a probability measure. -/
theorem isProbabilityMeasure_periodicOrbitMeasure {X : Type*} [MeasurableSpace X]
    (T : X → X) {m : ℕ} (hm : m ≠ 0) (x : X) :
    IsProbabilityMeasure (periodicOrbitMeasure T m x) := by
  constructor
  rw [periodicOrbitMeasure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hm) (ENNReal.natCast_ne_top m)

private lemma map_finset_sum_measure {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) (s : Finset ι) (μ : ι → Measure X) :
    Measure.map f (∑ i ∈ s, μ i) = ∑ i ∈ s, Measure.map f (μ i) := by
  ext A hA
  rw [Measure.map_apply hf hA, measure_finset_sum_apply, measure_finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.map_apply hf hA]

/-- At a periodic point `IsPeriodicPt T m x`, `periodicOrbitMeasure T m x` is `T`-invariant,
proved via `Function.IsPeriodicPt.birkhoffSum_apply_eq` on `Measure X`. -/
theorem measurePreserving_periodicOrbitMeasure {X : Type*} [MeasurableSpace X]
    {T : X → X} (hT : Measurable T) {m : ℕ} {x : X} (hx : Function.IsPeriodicPt T m x) :
    MeasurePreserving T (periodicOrbitMeasure T m x) (periodicOrbitMeasure T m x) := by
  refine ⟨hT, ?_⟩
  rw [periodicOrbitMeasure_def, Measure.map_smul _ hT.aemeasurable, map_finset_sum_measure hT]
  have hsum :
      (∑ j ∈ Finset.range m, Measure.map T (Measure.dirac (T^[j] x))) =
        birkhoffSum T Measure.dirac m (T x) := by
    rw [birkhoffSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Measure.map_dirac' hT, ← Function.iterate_succ_apply' T j x,
      Function.iterate_succ_apply T j x]
  rw [hsum, hx.birkhoffSum_apply_eq Measure.dirac, birkhoffSum]

/-- The periodic-orbit empirical measure packaged as a `ProbabilityMeasure X` for `m ≠ 0`. -/
@[expose]
noncomputable def periodicOrbitProbMeasure {X : Type*} [MeasurableSpace X]
    (T : X → X) {m : ℕ} (hm : m ≠ 0) (x : X) : ProbabilityMeasure X :=
  ⟨periodicOrbitMeasure T m x, isProbabilityMeasure_periodicOrbitMeasure T hm x⟩

/-- Coercion of `periodicOrbitProbMeasure` to `Measure X`. -/
@[simp]
lemma periodicOrbitProbMeasure_coe {X : Type*} [MeasurableSpace X]
    (T : X → X) {m : ℕ} (hm : m ≠ 0) (x : X) :
    (periodicOrbitProbMeasure T hm x : Measure X) = periodicOrbitMeasure T m x := rfl

/-- At a periodic point of period `m ≠ 0`, `periodicOrbitProbMeasure` lies in
`Dynamics.invariantProbMeasures T`. -/
theorem periodicOrbitProbMeasure_mem_invariantProbMeasures {X : Type*} [MeasurableSpace X]
    {T : X → X} (hT : Measurable T) {m : ℕ} (hm : m ≠ 0) {x : X}
    (hx : Function.IsPeriodicPt T m x) :
    periodicOrbitProbMeasure T hm x ∈ Dynamics.invariantProbMeasures T :=
  measurePreserving_periodicOrbitMeasure hT hx

/-- Integrating any function `f : X → E` against `periodicOrbitMeasure T m x` recovers the
`m`-step Birkhoff average `birkhoffAverage ℝ T f m x`. -/
theorem integral_periodicOrbitMeasure {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : X → X) (m : ℕ) (x : X) (f : X → E) :
    ∫ y, f y ∂periodicOrbitMeasure T m x = birkhoffAverage ℝ T f m x := by
  have hfin : ∀ j ∈ Finset.range m, Integrable f (Measure.dirac (T^[j] x)) := fun j _ ↦
    integrable_dirac (by simp)
  rw [periodicOrbitMeasure_def, integral_smul_measure,
    integral_finset_sum_measure' _ _ _ hfin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    birkhoffAverage, birkhoffSum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_dirac]

/-- Maximal ergodic mean of `f : X → ℝ` over all `T`-invariant Borel probability measures. -/
@[expose]
noncomputable def ergodicMaximalMean {X : Type*} [MeasurableSpace X]
    (T : X → X) (f : X → ℝ) : ℝ :=
  sSup ((fun μ : ProbabilityMeasure X ↦ ∫ x, f x ∂(μ : Measure X)) ''
    Dynamics.invariantProbMeasures T)

/-- Definitional formula for `ergodicMaximalMean`. -/
lemma ergodicMaximalMean_def {X : Type*} [MeasurableSpace X]
    (T : X → X) (f : X → ℝ) :
    ergodicMaximalMean T f =
      sSup ((fun μ : ProbabilityMeasure X ↦ ∫ x, f x ∂(μ : Measure X)) ''
        Dynamics.invariantProbMeasures T) := rfl

private lemma integrable_of_continuous_compact' {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → ℝ} (hf : Continuous f) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma integral_comp_of_measurePreserving {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : X → X} (hT : MeasurePreserving T μ μ) {f : X → ℝ}
    (hf : Integrable f μ) :
    ∫ x, f (T x) ∂μ = ∫ x, f x ∂μ := by
  have hfm : AEStronglyMeasurable f (Measure.map T μ) := by
    rw [hT.map_eq]
    exact hf.aestronglyMeasurable
  have h := integral_map hT.measurable.aemeasurable hfm
  rw [hT.map_eq] at h
  exact h.symm

/-- On a compact Borel space, the integral of a continuous observable against any `T`-invariant
probability measure is bounded above by `ergodicMaximalMean T f`. -/
theorem integral_le_ergodicMaximalMean {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} {f : X → ℝ} (hf : Continuous f)
    {μ : ProbabilityMeasure X} (hμ : μ ∈ Dynamics.invariantProbMeasures T) :
    ∫ x, f x ∂(μ : Measure X) ≤ ergodicMaximalMean T f := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine le_csSup ⟨C, ?_⟩ ⟨μ, hμ, rfl⟩
  rintro _ ⟨ν, -, rfl⟩
  have hle : ∫ x, f x ∂(ν : Measure X) ≤ ∫ _, C ∂(ν : Measure X) :=
    integral_mono (integrable_of_continuous_compact' hf _) (integrable_const _) fun x ↦
      (abs_le.mp (by simpa [Real.norm_eq_abs] using hC x (Set.mem_univ x))).2
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using hle

/-- Negation duality between `ergodicMaximalMean` and `Dynamics.minErgodicAvg`. -/
theorem ergodicMaximalMean_neg_eq_neg_minErgodicAvg {X : Type*} [MeasurableSpace X]
    (T : X → X) (f : X → ℝ) :
    ergodicMaximalMean T (fun x ↦ -f x) = -Dynamics.minErgodicAvg T f := by
  rw [ergodicMaximalMean_def, Dynamics.minErgodicAvg_def]
  have himg :
      ((fun μ : ProbabilityMeasure X ↦ ∫ x, -f x ∂(μ : Measure X)) ''
        Dynamics.invariantProbMeasures T) =
        -((fun μ : ProbabilityMeasure X ↦ ∫ x, f x ∂(μ : Measure X)) ''
          Dynamics.invariantProbMeasures T) := by
    ext r
    simp only [Set.mem_image, Set.mem_neg, integral_neg]
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      exact ⟨μ, hμ, by ring⟩
    · rintro ⟨μ, hμ, h⟩
      exact ⟨μ, hμ, by linarith⟩
  rw [himg, Real.sSup_neg]

/-- On a compact Borel space, `Dynamics.minErgodicAvg T f` is bounded above by the integral of a
continuous observable against any `T`-invariant probability measure. -/
theorem minErgodicAvg_le_integral_compact {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} {f : X → ℝ} (hf : Continuous f)
    {μ : ProbabilityMeasure X} (hμ : μ ∈ Dynamics.invariantProbMeasures T) :
    Dynamics.minErgodicAvg T f ≤ ∫ x, f x ∂(μ : Measure X) := by
  have h := integral_le_ergodicMaximalMean (f := fun x ↦ -f x) hf.neg hμ
  rw [integral_neg, ergodicMaximalMean_neg_eq_neg_minErgodicAvg] at h
  linarith

/-- Any continuous upper subaction `f + u - u ∘ T ≤ c` upper-bounds `ergodicMaximalMean T f`. -/
theorem ergodicMaximalMean_le_of_subaction {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {f u : X → ℝ} (hf : Continuous f) (hu : Continuous u)
    {c : ℝ} (hsub : ∀ x, f x + u x - u (T x) ≤ c) :
    ergodicMaximalMean T f ≤ c := by
  have hne := Dynamics.nonempty_invariantProbMeasures hT
  rw [ergodicMaximalMean_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨μ, hμ, rfl⟩
  dsimp only
  have hf_int := integrable_of_continuous_compact' hf (μ : Measure X)
  have hu_int := integrable_of_continuous_compact' hu (μ : Measure X)
  have hfu_int : Integrable (fun x ↦ f x + u x) (μ : Measure X) := hf_int.add hu_int
  have huT_int : Integrable (fun x ↦ u (T x)) (μ : Measure X) :=
    integrable_of_continuous_compact' (hu.comp hT) (μ : Measure X)
  have hcomp : ∫ x, u (T x) ∂(μ : Measure X) = ∫ x, u x ∂(μ : Measure X) :=
    integral_comp_of_measurePreserving hμ hu_int
  have hmono :
      ∫ x, (f x + u x - u (T x)) ∂(μ : Measure X) ≤ ∫ _, c ∂(μ : Measure X) :=
    integral_mono (hfu_int.sub huT_int) (integrable_const _) hsub
  rw [integral_sub hfu_int huT_int, integral_add hf_int hu_int, hcomp,
    add_sub_cancel_right, integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
  exact hmono

private lemma image_invariantProbMeasures_eq_setOf {X : Type*} [MeasurableSpace X]
    (T : X → X) (f : X → ℝ) :
    ((fun μ : ProbabilityMeasure X ↦ ∫ x, f x ∂(μ : Measure X)) ''
      Dynamics.invariantProbMeasures T) =
      {r : ℝ | ∃ μ : Measure X, MeasurePreserving T μ μ ∧ IsProbabilityMeasure μ ∧
        r = ∫ x, f x ∂μ} := by
  ext r
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    exact ⟨(μ : Measure X), hμ, μ.prop, rfl⟩
  · rintro ⟨μ, hmp, hprob, rfl⟩
    exact ⟨⟨μ, hprob⟩, hmp, rfl⟩

/-- **Ergodic optimization subaction duality (maximal mean)**: on a nonempty compact Hausdorff
Borel space, `ergodicMaximalMean T f` equals the infimum of `⨆ x, (f x + u x - u (T x))` over
all continuous potentials `u : C(X, ℝ)`. -/
theorem ergodicMaximalMean_eq_sInf_subaction_sup {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (T : C(X, X)) (f : C(X, ℝ)) :
    ergodicMaximalMean T f =
      sInf ((fun u : C(X, ℝ) ↦ ⨆ x : X, (f x + u x - u (T x))) '' Set.univ) := by
  rw [ergodicMaximalMean_def, image_invariantProbMeasures_eq_setOf,
    MeasureTheory.sSup_integral_measurePreserving_eq_sInf_coboundary_ciSup T f]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_univ, true_and]
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨-g, ?_⟩
    congr 1
    ext x
    simp only [ContinuousMap.neg_apply]
    ring
  · rintro ⟨u, rfl⟩
    refine ⟨-u, ?_⟩
    congr 1
    ext x
    simp only [ContinuousMap.neg_apply]
    ring

/-- **Ergodic optimization subaction duality (minimal mean)**: on a nonempty compact Hausdorff
Borel space, `Dynamics.minErgodicAvg T f` equals the supremum of `⨅ x, (f x + u (T x) - u x)`
over all continuous potentials `u : C(X, ℝ)`. -/
theorem minErgodicAvg_eq_sSup_subaction_inf {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (T : C(X, X)) (f : C(X, ℝ)) :
    Dynamics.minErgodicAvg T f =
      sSup ((fun u : C(X, ℝ) ↦ ⨅ x : X, (f x + u (T x) - u x)) '' Set.univ) := by
  rw [Dynamics.minErgodicAvg_def, image_invariantProbMeasures_eq_setOf,
    MeasureTheory.sInf_integral_measurePreserving_eq_sSup_coboundary_ciInf T f]

/-- Every periodic-orbit Birkhoff average of a continuous observable bounds `ergodicMaximalMean`
from below. -/
theorem ergodicMaximalMean_periodic_lowerBound {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {f : X → ℝ} (hf : Continuous f)
    {m : ℕ} (hm : m ≠ 0) {x : X} (hx : Function.IsPeriodicPt T m x) :
    birkhoffAverage ℝ T f m x ≤ ergodicMaximalMean T f := by
  rw [← integral_periodicOrbitMeasure T m x f]
  exact integral_le_ergodicMaximalMean hf
    (periodicOrbitProbMeasure_mem_invariantProbMeasures hT.measurable hm hx)

/-- `Dynamics.minErgodicAvg T f` bounds every periodic-orbit Birkhoff average from below. -/
theorem minErgodicAvg_le_periodic_birkhoffAverage {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {f : X → ℝ} (hf : Continuous f)
    {m : ℕ} (hm : m ≠ 0) {x : X} (hx : Function.IsPeriodicPt T m x) :
    Dynamics.minErgodicAvg T f ≤ birkhoffAverage ℝ T f m x := by
  rw [← integral_periodicOrbitMeasure T m x f]
  exact minErgodicAvg_le_integral_compact hf
    (periodicOrbitProbMeasure_mem_invariantProbMeasures hT.measurable hm hx)

/-- Pointwise subaction upper bound on periodic-orbit Birkhoff averages: for any potential `u`
such that `y ↦ f y + u y - u (T y)` is bounded above, every periodic-orbit Birkhoff average is at
most `⨆ y, (f y + u y - u (T y))`. -/
theorem birkhoffAverage_le_ciSup_subaction {X : Type*}
    {T : X → X} {f u : X → ℝ} {m : ℕ} (hm : m ≠ 0) {x : X}
    (hx : Function.IsPeriodicPt T m x)
    (hbdd : BddAbove (Set.range fun y ↦ f y + u y - u (T y))) :
    birkhoffAverage ℝ T f m x ≤ ⨆ y : X, (f y + u y - u (T y)) := by
  have hsum_eq :
      birkhoffSum T f m x = birkhoffSum T (fun y ↦ f y + u y - u (T y)) m x := by
    have hcoh : ∀ y, (f y + u y - u (T y)) = f y + (-u) (T y) - (-u) y := fun y ↦ by
      simp only [Pi.neg_apply]; ring
    exact (birkhoffSum_eq_of_cohomologous_isPeriodicPt hcoh hx).symm
  have hsum_le :
      birkhoffSum T f m x ≤ (m : ℝ) * ⨆ y : X, (f y + u y - u (T y)) := by
    rw [hsum_eq, birkhoffSum]
    calc
      ∑ j ∈ Finset.range m, (f (T^[j] x) + u (T^[j] x) - u (T (T^[j] x)))
          ≤ ∑ _j ∈ Finset.range m, ⨆ y : X, (f y + u y - u (T y)) :=
        Finset.sum_le_sum fun j _ ↦ le_ciSup hbdd (T^[j] x)
      _ = (m : ℝ) * ⨆ y : X, (f y + u y - u (T y)) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  rw [birkhoffAverage, smul_eq_mul]
  calc
    (m : ℝ)⁻¹ * birkhoffSum T f m x
        ≤ (m : ℝ)⁻¹ * ((m : ℝ) * ⨆ y : X, (f y + u y - u (T y))) :=
      mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hm_pos.le)
    _ = ⨆ y : X, (f y + u y - u (T y)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]

/-- For a cyclic continuous map `T^[m] = id` (`m ≠ 0`) on a nonempty compact Hausdorff Borel space,
the maximal ergodic mean equals the supremum of the `m`-step Birkhoff average over `X`. -/
theorem ergodicMaximalMean_eq_ciSup_birkhoffAverage_of_iterate_eq_id {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {f : X → ℝ} (hf : Continuous f)
    {m : ℕ} (hm : m ≠ 0) (hTm : T^[m] = id) :
    ergodicMaximalMean T f = ⨆ x : X, birkhoffAverage ℝ T f m x := by
  have havg_cont : Continuous (fun x ↦ birkhoffAverage ℝ T f m x) := by
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    exact continuous_const.mul
      (continuous_finset_sum' _ (fun j x ↦ f (T^[j] x)) fun j _ ↦ hf.comp (hT.iterate j))
  have hbdd : BddAbove (Set.range fun x ↦ birkhoffAverage ℝ T f m x) :=
    (isCompact_univ.image havg_cont).bddAbove.mono (by simp)
  apply le_antisymm
  · have hne : (Dynamics.invariantProbMeasures T).Nonempty :=
      ⟨periodicOrbitProbMeasure T hm (Classical.arbitrary X),
        periodicOrbitProbMeasure_mem_invariantProbMeasures hT.measurable hm
          (congrFun hTm (Classical.arbitrary X))⟩
    rw [ergodicMaximalMean_def]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨μ, hμ, rfl⟩
    dsimp only
    have hf_int : Integrable f (μ : Measure X) :=
      integrable_of_continuous_compact' hf (μ : Measure X)
    have hsum_int :
        ∫ x, birkhoffSum T f m x ∂(μ : Measure X) = (m : ℝ) * ∫ x, f x ∂(μ : Measure X) := by
      unfold birkhoffSum
      rw [integral_finset_sum' _ (fun j x ↦ f (T^[j] x)) fun j _ ↦
        integrable_of_continuous_compact' (hf.comp (hT.iterate j)) (μ : Measure X)]
      have hterm : ∀ j ∈ Finset.range m,
          ∫ x, f (T^[j] x) ∂(μ : Measure X) = ∫ x, f x ∂(μ : Measure X) := fun j _ ↦
        integral_comp_of_measurePreserving (hμ.iterate j) hf_int
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have havg_int :
        ∫ x, birkhoffAverage ℝ T f m x ∂(μ : Measure X) = ∫ x, f x ∂(μ : Measure X) := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      simp only [birkhoffAverage, smul_eq_mul, integral_const_mul, hsum_int]
      rw [← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]
    rw [← havg_int]
    have hmono :
        ∫ x, birkhoffAverage ℝ T f m x ∂(μ : Measure X) ≤
          ∫ _, (⨆ y : X, birkhoffAverage ℝ T f m y) ∂(μ : Measure X) :=
      integral_mono (integrable_of_continuous_compact' havg_cont _) (integrable_const _)
        fun x ↦ le_ciSup hbdd x
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using hmono
  · exact ciSup_le fun x ↦
      ergodicMaximalMean_periodic_lowerBound hT hf hm (congrFun hTm x)

end PeriodicOrbitAndDuality

/-! ### Section 3: Bousch--Mañé subaction equivalence and cyclic Birkhoff characterization -/

section BouschManeBridge

/-- **Bousch--Mañé nonnegative subaction equivalence**: on a nonempty compact metric Borel space
with continuous `L`-rectifiable `T` (`0 < L`) and `M`-Lipschitz `f`, `f` has nonnegative integral
against every `T`-invariant probability measure if and only if there exists a Lipschitz potential
`v` with `0 ≤ f x + v (T x) - v x` everywhere. -/
theorem bouschMane_nonneg_iff_invariantMeasure_nonneg {X : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {L : ℝ≥0∞} (hL : 0 < L) {T : X → X} (hT : Continuous T)
    (hrect : Dynamics.IsRectifiableWith L id T) {M : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith M f) :
    (∀ μ ∈ Dynamics.invariantProbMeasures T, 0 ≤ ∫ x, f x ∂(μ : Measure X)) ↔
      ∃ (K : ℝ≥0) (v : X → ℝ), LipschitzWith K v ∧ ∀ x, 0 ≤ f x + v (T x) - v x := by
  constructor
  · intro hinv
    obtain ⟨K, -, hmain⟩ := Dynamics.exists_coboundary_lipschitz_of_isRectifiableWith hL hT hrect
    obtain ⟨v, hv_lip, -, hsub⟩ := hmain f hf hinv (Classical.arbitrary X)
    exact ⟨K * M, v, hv_lip, hsub⟩
  · rintro ⟨_, v, hv_lip, hsub⟩ μ hμ
    have hf_int := integrable_of_continuous_compact' hf.continuous (μ : Measure X)
    have hv_int := integrable_of_continuous_compact' hv_lip.continuous (μ : Measure X)
    have hvT_int : Integrable (fun x ↦ v (T x)) (μ : Measure X) :=
      integrable_of_continuous_compact' (hv_lip.continuous.comp hT) (μ : Measure X)
    have hfvT_int : Integrable (fun x ↦ f x + v (T x)) (μ : Measure X) := hf_int.add hvT_int
    have hcomp : ∫ x, v (T x) ∂(μ : Measure X) = ∫ x, v x ∂(μ : Measure X) :=
      integral_comp_of_measurePreserving hμ hv_int
    have hnonneg : 0 ≤ ∫ x, (f x + v (T x) - v x) ∂(μ : Measure X) :=
      integral_nonneg hsub
    rw [integral_sub hfvT_int hv_int, integral_add hf_int hvT_int, hcomp,
      add_sub_cancel_right] at hnonneg
    exact hnonneg

/-- **Bilateral Bousch--Mañé zero-mean equivalence**: under the rectifiability hypotheses of
Bousch--Mañé, a Lipschitz observable `f` integrates to `0` under every `T`-invariant probability
measure if and only if it admits bilateral Lipschitz subactions `v₁, v₂` satisfying
`0 ≤ f x + v₁ (T x) - v₁ x` and `f x + v₂ (T x) - v₂ x ≤ 0`. -/
theorem cyclicBirkhoff_invariantMeasure_zero_iff_bouschMane {X : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {L : ℝ≥0∞} (hL : 0 < L) {T : X → X} (hT : Continuous T)
    (hrect : Dynamics.IsRectifiableWith L id T) {M : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith M f) :
    (∀ μ ∈ Dynamics.invariantProbMeasures T, ∫ x, f x ∂(μ : Measure X) = 0) ↔
      ∃ (K : ℝ≥0) (v₁ v₂ : X → ℝ),
        LipschitzWith K v₁ ∧ LipschitzWith K v₂ ∧
        (∀ x, 0 ≤ f x + v₁ (T x) - v₁ x) ∧ (∀ x, f x + v₂ (T x) - v₂ x ≤ 0) := by
  have hneg_lip : LipschitzWith M (-f) := hf.neg
  constructor
  · intro hzero
    obtain ⟨K₁, v₁, hv₁_lip, hv₁_sub⟩ :=
      (bouschMane_nonneg_iff_invariantMeasure_nonneg hL hT hrect hf).mp
        fun μ hμ ↦ (hzero μ hμ).ge
    obtain ⟨K₂, w₂, hw₂_lip, hw₂_sub⟩ :=
      (bouschMane_nonneg_iff_invariantMeasure_nonneg hL hT hrect hneg_lip).mp
        fun μ hμ ↦ by
          change 0 ≤ ∫ x, -f x ∂(μ : Measure X)
          rw [integral_neg, hzero μ hμ, neg_zero]
    refine ⟨max K₁ K₂, v₁, -w₂, hv₁_lip.weaken (le_max_left _ _),
      hw₂_lip.neg.weaken (le_max_right _ _), hv₁_sub, fun x ↦ ?_⟩
    have hx := hw₂_sub x
    simp only [Pi.neg_apply] at hx ⊢
    linarith
  · rintro ⟨K, v₁, v₂, hv₁_lip, hv₂_lip, hv₁_sub, hv₂_sub⟩ μ hμ
    have hge : 0 ≤ ∫ x, f x ∂(μ : Measure X) :=
      (bouschMane_nonneg_iff_invariantMeasure_nonneg hL hT hrect hf).mpr
        ⟨K, v₁, hv₁_lip, hv₁_sub⟩ μ hμ
    have hneg_ge : 0 ≤ ∫ x, (-f) x ∂(μ : Measure X) :=
      (bouschMane_nonneg_iff_invariantMeasure_nonneg hL hT hrect hneg_lip).mpr
        ⟨K, -v₂, hv₂_lip.neg, fun x ↦ by
          have hx := hv₂_sub x
          simp only [Pi.neg_apply]
          linarith⟩ μ hμ
    change 0 ≤ ∫ x, -f x ∂(μ : Measure X) at hneg_ge
    rw [integral_neg] at hneg_ge
    linarith

/-- Bilateral subactions force vanishing Birkhoff sums along every periodic orbit. -/
theorem bouschMane_implies_periodic_birkhoffSum_zero {X : Type*}
    {T : X → X} {f v₁ v₂ : X → ℝ}
    (h₁ : ∀ x, 0 ≤ f x + v₁ (T x) - v₁ x)
    (h₂ : ∀ x, f x + v₂ (T x) - v₂ x ≤ 0)
    {m : ℕ} {x : X} (hx : Function.IsPeriodicPt T m x) :
    birkhoffSum T f m x = 0 := by
  have heq₁ : birkhoffSum T f m x = birkhoffSum T (fun y ↦ f y + v₁ (T y) - v₁ y) m x :=
    (birkhoffSum_eq_of_cohomologous_isPeriodicPt (fun _ ↦ rfl) hx).symm
  have heq₂ : birkhoffSum T f m x = birkhoffSum T (fun y ↦ f y + v₂ (T y) - v₂ y) m x :=
    (birkhoffSum_eq_of_cohomologous_isPeriodicPt (fun _ ↦ rfl) hx).symm
  have hge : 0 ≤ birkhoffSum T f m x := by
    rw [heq₁, birkhoffSum]
    exact Finset.sum_nonneg fun j _ ↦ h₁ (T^[j] x)
  have hle : birkhoffSum T f m x ≤ 0 := by
    rw [heq₂, birkhoffSum]
    exact Finset.sum_nonpos fun j _ ↦ h₂ (T^[j] x)
  exact le_antisymm hle hge

/-- For a continuous cyclic map `T^[m] = id` (`m ≠ 0`) on a compact Hausdorff Borel space and a
continuous observable `f : X → ℝ`, vanishing `m`-step Birkhoff sums, vanishing integrals under all
`T`-invariant probability measures, and exact continuous coboundary representation (explicitly via
`TauCeti.cyclicCorrection`) are pairwise equivalent. -/
theorem cyclic_birkhoffSum_zero_iff_invariantMeasure_zero_iff_continuousCoboundary {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {f : X → ℝ} (hf : Continuous f)
    {m : ℕ} (hm : m ≠ 0) (hTm : T^[m] = id) :
    ((∀ x, birkhoffSum T f m x = 0) ↔
      (∀ μ ∈ Dynamics.invariantProbMeasures T, ∫ x, f x ∂(μ : Measure X) = 0)) ∧
      ((∀ μ ∈ Dynamics.invariantProbMeasures T, ∫ x, f x ∂(μ : Measure X) = 0) ↔
        ∃ u : C(X, ℝ), ∀ x, f x = u (T x) - u x) := by
  have h13 : (∀ x, birkhoffSum T f m x = 0) → ∃ u : C(X, ℝ), ∀ x, f x = u (T x) - u x := by
    intro hsum
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hu_cont : Continuous (fun x ↦ -TauCeti.cyclicCorrection ℝ T f m x) := by
      have hfun : (fun x ↦ -TauCeti.cyclicCorrection ℝ T f m x) =
          fun x ↦ (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, (j : ℝ) * f (T^[j] x) := by
        ext x
        rw [TauCeti.cyclicCorrection_apply, neg_smul, neg_neg, smul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by rw [nsmul_eq_mul]
      rw [hfun]
      exact continuous_const.mul
        (continuous_finset_sum' _ (fun (j : ℕ) x ↦ (j : ℝ) * f (T^[j] x)) fun j _ ↦
          continuous_const.mul (hf.comp (hT.iterate j)))
    refine ⟨⟨fun x ↦ -TauCeti.cyclicCorrection ℝ T f m x, hu_cont⟩, fun x ↦ ?_⟩
    have hnorm := TauCeti.add_cyclicCorrection_apply_sub (𝕜 := ℝ) T f (a := 0)
      (congrFun hTm x) hmR (by simpa only [smul_zero] using hsum x)
    change f x = -TauCeti.cyclicCorrection ℝ T f m (T x) - -TauCeti.cyclicCorrection ℝ T f m x
    linarith
  have h32 :
      (∃ u : C(X, ℝ), ∀ x, f x = u (T x) - u x) →
        ∀ μ ∈ Dynamics.invariantProbMeasures T, ∫ x, f x ∂(μ : Measure X) = 0 := by
    rintro ⟨u, hu⟩ μ hμ
    have hu_int := integrable_of_continuous_compact' u.continuous (μ : Measure X)
    have huT_int : Integrable (fun x ↦ u (T x)) (μ : Measure X) :=
      integrable_of_continuous_compact' (u.continuous.comp hT) (μ : Measure X)
    have hfeq : f = fun x ↦ u (T x) - u x := funext hu
    rw [hfeq]
    dsimp only
    rw [integral_sub huT_int hu_int,
      integral_comp_of_measurePreserving hμ hu_int, sub_self]
  have h21 :
      (∀ μ ∈ Dynamics.invariantProbMeasures T, ∫ x, f x ∂(μ : Measure X) = 0) →
        ∀ x, birkhoffSum T f m x = 0 := by
    intro hinv x
    have hμ_mem := periodicOrbitProbMeasure_mem_invariantProbMeasures hT.measurable hm
      (congrFun hTm x)
    have hint := hinv (periodicOrbitProbMeasure T hm x) hμ_mem
    rw [periodicOrbitProbMeasure_coe, integral_periodicOrbitMeasure T m x f,
      birkhoffAverage, smul_eq_mul] at hint
    have hm_inv_ne : ((m : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hm)
    exact (mul_eq_zero.mp hint).resolve_left hm_inv_ne
  exact ⟨⟨fun h ↦ h32 (h13 h), h21⟩, ⟨fun h ↦ h13 (h21 h), h32⟩⟩

end BouschManeBridge

/-! ### Section 4: Atkinson recurrence transfer for zero-mean cocycles and factors -/

section AtkinsonBridge

/-- **Zero-mean cocycle bridge for Atkinson recurrence**: adding an integrable coboundary
`u ∘ T - u` to a zero-mean integrable observable `f` preserves integrability, zero mean, and
almost-everywhere infinite Atkinson recurrence to `(-ε, ε)`. -/
theorem atkinsonRecurrence_zeroMean_cocycle_bridge {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    (hT : Ergodic T μ) {f g u : X → ℝ}
    (hf_int : Integrable f μ) (hu_int : Integrable u μ) (hf_mean : ∫ x, f x ∂μ = 0)
    (hcoh : ∀ x, g x = f x + u (T x) - u x) {ε : ℝ} (hε : 0 < ε) :
    Integrable g μ ∧ ∫ x, g x ∂μ = 0 ∧
      ∀ᵐ x ∂μ, {n : ℕ | 1 ≤ n ∧ |birkhoffSum T g n x| < ε}.Infinite := by
  have huT_int : Integrable (fun x ↦ u (T x)) μ :=
    hT.toMeasurePreserving.integrable_comp_of_integrable hu_int
  have hfuT_int : Integrable (fun x ↦ f x + u (T x)) μ := hf_int.add huT_int
  have hgeq : g = fun x ↦ f x + u (T x) - u x := funext hcoh
  have hg_int : Integrable g μ := by
    rw [hgeq]
    exact hfuT_int.sub hu_int
  have hg_mean : ∫ x, g x ∂μ = 0 := by
    rw [hgeq]
    dsimp only
    rw [integral_sub hfuT_int hu_int, integral_add hf_int huT_int,
      hf_mean, zero_add, integral_comp_of_measurePreserving hT.toMeasurePreserving hu_int,
      sub_self]
  exact ⟨hg_int, hg_mean, hT.ae_infinite_birkhoffSum_abs_lt hg_int hg_mean hε⟩

/-- **Poincaré-type quantitative recurrence for integrable observables via Atkinson**: for any
integrable `u : X → ℝ` on an ergodic probability system, `|u (T^[n] x) - u x| < ε` holds for
infinitely many positive times `n ≥ 1` almost everywhere. -/
theorem atkinsonRecurrence_coboundary_poincare {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    (hT : Ergodic T μ) {u : X → ℝ} (hu_int : Integrable u μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, {n : ℕ | 1 ≤ n ∧ |u (T^[n] x) - u x| < ε}.Infinite := by
  have hbridge := atkinsonRecurrence_zeroMean_cocycle_bridge hT
    (f := fun _ ↦ (0 : ℝ)) (g := fun x ↦ u (T x) - u x) (u := u)
    (integrable_zero X ℝ μ) hu_int (integral_zero X ℝ) (fun x ↦ by ring) hε
  filter_upwards [hbridge.2.2] with x hx
  simpa only [birkhoffSum_sub_comp] using hx

private lemma birkhoffSum_comp_of_semiconj {X Y E : Type*} [AddCommMonoid E]
    {T : X → X} {S : Y → Y} {π : X → Y} (hconj : Function.Semiconj π T S)
    (f : Y → E) (n : ℕ) (x : X) :
    birkhoffSum T (f ∘ π) n x = birkhoffSum S f n (π x) := by
  rw [birkhoffSum, birkhoffSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Function.comp_apply, hconj.iterate_right j x]

/-- **Factor transfer of Atkinson recurrence and trimmed `comap`-σ-algebra factor**: along a
measure-preserving semiconjugacy `π : (X, μ, T) → (Y, ν, S)` from an ergodic probability system,
the factor measure `ν` is finite (via `MeasurePreserving.isFiniteMeasure`), `S` is ergodic on
`(Y, ν)`, `π` preserves the trimmed sub-σ-algebra `(m.comap π, m)` (via
`MeasurePreserving.trim_comap`), and Atkinson recurrence for a zero-mean integrable `f : Y → ℝ`
holds both on `(Y, ν, S)` and for the lifted observable `f ∘ π` on `(X, μ, T)`. -/
theorem atkinsonRecurrence_factor_transfer {X Y : Type*}
    {m : MeasurableSpace Y} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y}
    {T : X → X} {S : Y → Y} {π : X → Y}
    (hT : Ergodic T μ) (hπ : MeasurePreserving π μ ν)
    (hS_meas : Measurable S) (hconj : Function.Semiconj π T S)
    (hm : m ≤ mY)
    {f : Y → ℝ} (hf_int : Integrable f ν) (hf_mean : ∫ y, f y ∂ν = 0)
    {ε : ℝ} (hε : 0 < ε) :
    IsFiniteMeasure ν ∧ Ergodic S ν ∧
      @MeasurePreserving X Y (m.comap π) m π
        (μ.trim ((MeasurableSpace.comap_mono hm).trans hπ.measurable.comap_le)) (ν.trim hm) ∧
      (∀ᵐ y ∂ν, {n : ℕ | 1 ≤ n ∧ |birkhoffSum S f n y| < ε}.Infinite) ∧
      (∀ᵐ x ∂μ, {n : ℕ | 1 ≤ n ∧ |birkhoffSum T (f ∘ π) n x| < ε}.Infinite) := by
  have hfin : IsFiniteMeasure ν := hπ.isFiniteMeasure
  have hprob : IsProbabilityMeasure ν := ⟨by
    rw [← hπ.map_eq, Measure.map_apply hπ.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hS_mp : MeasurePreserving S ν ν := by
    refine ⟨hS_meas, ?_⟩
    rw [← hπ.map_eq, Measure.map_map hS_meas hπ.measurable, ← hconj.comp_eq,
      ← Measure.map_map hπ.measurable hT.measurable, hT.map_eq]
  have hS_erg : Ergodic S ν := by
    refine ⟨hS_mp, ⟨fun s hs hpre ↦ ?_⟩⟩
    have hs' : NullMeasurableSet (π ⁻¹' s) μ := hs.preimage hπ.quasiMeasurePreserving
    have hpre' : T ⁻¹' (π ⁻¹' s) =ᵐ[μ] π ⁻¹' s := by
      have hset : T ⁻¹' (π ⁻¹' s) = π ⁻¹' (S ⁻¹' s) := by
        ext x
        simp only [Set.mem_preimage, hconj x]
      rw [hset]
      exact hπ.quasiMeasurePreserving.preimage_ae_eq hpre
    have hor := hT.toPreErgodic.ae_empty_or_univ hs' hpre'
    rw [Filter.eventuallyEmptyOrUniv_iff]
    rcases hor with h0 | h1
    · right
      rw [ae_eq_empty, hπ.measure_preimage hs] at h0
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using h0
    · left
      rw [ae_eq_univ] at h1
      have hc : (π ⁻¹' s)ᶜ = π ⁻¹' sᶜ := rfl
      rw [hc, hπ.measure_preimage hs.compl] at h1
      rw [ae_iff]
      exact h1
  have htrim := hπ.trim_comap hm
  have hatk_Y : ∀ᵐ y ∂ν, {n : ℕ | 1 ≤ n ∧ |birkhoffSum S f n y| < ε}.Infinite :=
    hS_erg.ae_infinite_birkhoffSum_abs_lt hf_int hf_mean hε
  have hatk_X : ∀ᵐ x ∂μ, {n : ℕ | 1 ≤ n ∧ |birkhoffSum T (f ∘ π) n x| < ε}.Infinite := by
    have hae : ∀ᵐ x ∂μ, {n : ℕ | 1 ≤ n ∧ |birkhoffSum S f n (π x)| < ε}.Infinite :=
      hπ.quasiMeasurePreserving.ae hatk_Y
    filter_upwards [hae] with x hx
    simpa only [birkhoffSum_comp_of_semiconj hconj f] using hx
  exact ⟨hfin, hS_erg, htrim, hatk_Y, hatk_X⟩

/-- **Bousch--Mañé subaction rigidity and Atkinson recurrence**: if `0 ≤ f x + v (T x) - v x`
everywhere and `μ` is an ergodic probability measure for which `f` has zero mean (with `f, v`
integrable), then `f x + v (T x) - v x = 0` holds `μ`-almost everywhere, the Birkhoff sums of `f`
telescope to `v x - v (T^[n] x)` almost everywhere, and `f` satisfies Atkinson recurrence. -/
theorem bouschMane_subaction_ae_coboundary_and_atkinson {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    (hT : Ergodic T μ) {f v : X → ℝ}
    (hf_int : Integrable f μ) (hv_int : Integrable v μ) (hf_mean : ∫ x, f x ∂μ = 0)
    (hsub : ∀ x, 0 ≤ f x + v (T x) - v x) {ε : ℝ} (hε : 0 < ε) :
    (∀ᵐ x ∂μ, f x + v (T x) - v x = 0) ∧
      (∀ᵐ x ∂μ, ∀ n : ℕ, birkhoffSum T f n x = v x - v (T^[n] x)) ∧
      (∀ᵐ x ∂μ, {n : ℕ | 1 ≤ n ∧ |birkhoffSum T f n x| < ε}.Infinite) := by
  have hvT_int : Integrable (fun x ↦ v (T x)) μ :=
    hT.toMeasurePreserving.integrable_comp_of_integrable hv_int
  have hfvT_int : Integrable (fun x ↦ f x + v (T x)) μ := hf_int.add hvT_int
  have hr_int : Integrable (fun x ↦ f x + v (T x) - v x) μ := hfvT_int.sub hv_int
  have hr_mean : ∫ x, (f x + v (T x) - v x) ∂μ = 0 := by
    rw [integral_sub hfvT_int hv_int, integral_add hf_int hvT_int,
      hf_mean, zero_add, integral_comp_of_measurePreserving hT.toMeasurePreserving hv_int,
      sub_self]
  have hr_ae : (fun x ↦ f x + v (T x) - v x) =ᵐ[μ] (0 : X → ℝ) :=
    (integral_eq_zero_iff_of_nonneg hsub hr_int).mp hr_mean
  have hcob_ae : f =ᵐ[μ] fun x ↦ v x - v (T x) := by
    filter_upwards [hr_ae] with x hx
    change f x + v (T x) - v x = 0 at hx
    linarith
  have hsum_ae : ∀ᵐ x ∂μ, ∀ n : ℕ, birkhoffSum T f n x = v x - v (T^[n] x) := by
    have hall : ∀ᵐ x ∂μ, ∀ n : ℕ,
        birkhoffSum T f n x = birkhoffSum T (fun y ↦ v y - v (T y)) n x :=
      ae_all_iff.mpr fun n ↦
        hT.toMeasurePreserving.quasiMeasurePreserving.birkhoffSum_ae_eq_of_ae_eq hcob_ae n
    filter_upwards [hall] with x hx n
    rw [hx n, birkhoffSum_sub_apply_comp]
  exact ⟨hr_ae, hsum_ae, hT.ae_infinite_birkhoffSum_abs_lt hf_int hf_mean hε⟩

/-- Compact-metric Bousch--Mañé + Atkinson synthesis: on a nonempty compact metric Borel space
with continuous `L`-rectifiable `T` (`0 < L`), if an `M`-Lipschitz observable `f` has nonnegative
integral under every `T`-invariant probability measure and zero integral under an ergodic
probability measure `μ`, then there exists a Lipschitz subaction `v` that realizes `f` as a
`μ`-a.e. coboundary and `f` satisfies Atkinson recurrence for `μ`. -/
theorem exists_lipschitz_subaction_ae_coboundary_and_atkinson {X : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {L : ℝ≥0∞} (hL : 0 < L) {T : X → X} (hT_cont : Continuous T)
    (hrect : Dynamics.IsRectifiableWith L id T) {M : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith M f)
    (hinv : ∀ ν ∈ Dynamics.invariantProbMeasures T, 0 ≤ ∫ x, f x ∂(ν : Measure X))
    {μ : Measure X} [IsProbabilityMeasure μ] (hT_erg : Ergodic T μ)
    (hf_mean : ∫ x, f x ∂μ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℝ≥0) (v : X → ℝ),
      LipschitzWith K v ∧ (∀ x, 0 ≤ f x + v (T x) - v x) ∧
      (∀ᵐ x ∂μ, f x + v (T x) - v x = 0) ∧
      (∀ᵐ x ∂μ, {n : ℕ | 1 ≤ n ∧ |birkhoffSum T f n x| < ε}.Infinite) := by
  obtain ⟨K, v, hv_lip, hsub⟩ :=
    (bouschMane_nonneg_iff_invariantMeasure_nonneg hL hT_cont hrect hf).mp hinv
  have hf_int := integrable_of_continuous_compact' hf.continuous μ
  have hv_int := integrable_of_continuous_compact' hv_lip.continuous μ
  have hba := bouschMane_subaction_ae_coboundary_and_atkinson hT_erg hf_int hv_int hf_mean hsub hε
  exact ⟨K, v, hv_lip, hsub, hba.1, hba.2.2⟩

end AtkinsonBridge

/-! ### Section 5: Concrete non-vacuity witnesses on `Bool` with `Bool.not` -/

section ConcreteWitnesses

private lemma bool_not_iterate_two : Bool.not^[2] = id := by
  ext b
  cases b <;> rfl

private lemma bool_not_invariantProbMeasures_unique (μ : ProbabilityMeasure Bool)
    (hμ : μ ∈ Dynamics.invariantProbMeasures Bool.not) :
    (μ : Measure Bool) = uniformBoolMeasure := by
  classical
  have hpre : Bool.not ⁻¹' {true} = {false} := by
    ext b; cases b <;> simp
  have heq : (μ : Measure Bool) {false} = (μ : Measure Bool) {true} := by
    have h1 := hμ.measure_preimage (measurableSet_singleton true).nullMeasurableSet
    rwa [hpre] at h1
  have huniv : (μ : Measure Bool) {false} + (μ : Measure Bool) {true} = 1 := by
    have hpair : ({false} : Set Bool) ∪ {true} = Set.univ := by
      ext b; cases b <;> simp
    have hdisj : Disjoint ({false} : Set Bool) {true} := by simp
    rw [← measure_union hdisj (measurableSet_singleton true), hpair, measure_univ]
  have hhalf_true : (μ : Measure Bool) {true} = (2 : ℝ≥0∞)⁻¹ := by
    rw [heq, ← two_mul] at huniv
    have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2t : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
    calc
      (μ : Measure Bool) {true} = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * (μ : Measure Bool) {true}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h20 h2t, one_mul]
      _ = (2 : ℝ≥0∞)⁻¹ := by rw [huniv, mul_one]
  have hhalf_false : (μ : Measure Bool) {false} = (2 : ℝ≥0∞)⁻¹ := heq.trans hhalf_true
  ext s _
  have hsum : (μ : Measure Bool) s =
      ∑ b ∈ Finset.univ.filter (· ∈ s), (μ : Measure Bool) {b} := by
    have hEq : s = ⋃ b ∈ Finset.univ.filter (· ∈ s), ({b} : Set Bool) := by
      ext b; simp
    conv_lhs => rw [hEq]
    rw [measure_biUnion_finset]
    · intro a _ b _ hab
      exact Set.disjoint_singleton.mpr hab
    · intro b _
      exact measurableSet_singleton b
  have hsumU : uniformBoolMeasure s =
      ∑ b ∈ Finset.univ.filter (· ∈ s), uniformBoolMeasure {b} := by
    have hEq : s = ⋃ b ∈ Finset.univ.filter (· ∈ s), ({b} : Set Bool) := by
      ext b; simp
    conv_lhs => rw [hEq]
    rw [measure_biUnion_finset]
    · intro a _ b _ hab
      exact Set.disjoint_singleton.mpr hab
    · intro b _
      exact measurableSet_singleton b
  rw [hsum, hsumU]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [uniformBoolMeasure_singleton]
  cases b
  · exact hhalf_false
  · exact hhalf_true

/-- **Concrete witness for the cyclic Birkhoff--Bousch--Mañé--Atkinson bridge on `Bool`**:
equipping `Bool` with its discrete metric (a compact metric Borel space), the 2-periodic map
`Bool.not` is `1`-rectifiable, `periodicOrbitMeasure Bool.not 2 true = uniformBoolMeasure`,
`boolSignObs` has zero integral against `uniformBoolMeasure`, admits the explicit coboundary
potential `u b = if b then -1/2 else 1/2`, satisfies bilateral Bousch--Mañé inequalities, and
exhibits infinite Atkinson recurrence for every `ε > 0`. -/
theorem bool_not_cyclic_bouschMane_atkinson_witness :
    ∃ (instM : MetricSpace Bool) (u : Bool → ℝ),
      @CompactSpace Bool instM.toUniformSpace.toTopologicalSpace ∧
      @BorelSpace Bool instM.toUniformSpace.toTopologicalSpace inferInstance ∧
      Bool.not^[2] = id ∧
      @Dynamics.IsRectifiableWith Bool Bool instM instM 1 id Bool.not ∧
      periodicOrbitMeasure Bool.not 2 true = uniformBoolMeasure ∧
      (∀ b : Bool, boolSignObs b = u (Bool.not b) - u b) ∧
      (∀ b : Bool, birkhoffSum Bool.not boolSignObs 2 b = 0) ∧
      (∫ b, boolSignObs b ∂uniformBoolMeasure = 0) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᵐ b ∂uniformBoolMeasure,
        {n : ℕ | 1 ≤ n ∧ |birkhoffSum Bool.not boolSignObs n b| < ε}.Infinite) := by
  let instM : MetricSpace Bool :=
    { dist := fun a b ↦ if a = b then 0 else 1
      dist_self := fun a ↦ by simp
      dist_comm := fun a b ↦ by cases a <;> cases b <;> simp
      dist_triangle := fun a b c ↦ by cases a <;> cases b <;> cases c <;> norm_num
      eq_of_dist_eq_zero := fun {a b} h ↦ by
        cases a <;> cases b <;> simp_all
      edist_dist := fun _ _ ↦ rfl
      toUniformSpace := ⊥
      uniformity_dist := by
        apply le_antisymm
        · refine le_iInf₂ fun ε hε ↦ Filter.principal_mono.mpr ?_
          intro ⟨a, b⟩ hab
          change a = b at hab
          subst hab
          simp [hε]
        · refine iInf₂_le_of_le (1 / 2 : ℝ) (by norm_num) (Filter.principal_mono.mpr ?_)
          intro ⟨a, b⟩ hab
          change (if a = b then (0 : ℝ) else 1) < 1 / 2 at hab
          change a = b
          cases a <;> cases b <;> first | rfl | (simp at hab; linarith) }
  let u : Bool → ℝ := fun b ↦ if b then -(1 / 2 : ℝ) else (1 / 2 : ℝ)
  have htop : instM.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace Bool) :=
    DiscreteTopology.eq_bot.symm
  have hcomp : @CompactSpace Bool instM.toUniformSpace.toTopologicalSpace := by
    rw [htop]
    infer_instance
  have hborel : @BorelSpace Bool instM.toUniformSpace.toTopologicalSpace inferInstance := by
    rw [htop]
    infer_instance
  have hrect : @Dynamics.IsRectifiableWith Bool Bool instM instM 1 id Bool.not := by
    intro a b hab
    have hEq : Bool.not a = b := by
      change ENNReal.ofReal (if Bool.not a = b then (0 : ℝ) else 1) < 1 at hab
      cases a <;> cases b <;> simp at hab ⊢
    refine ⟨a, b, hEq, ?_⟩
    simp [dist_self, hEq]
  have hper_meas : periodicOrbitMeasure Bool.not 2 true = uniformBoolMeasure := by
    rw [periodicOrbitMeasure_def, uniformBoolMeasure_def]
    simp only [Nat.cast_ofNat, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, Function.iterate_zero, id_eq, Function.iterate_one, Bool.not_true, add_comm]
  have hcob : ∀ b : Bool, boolSignObs b = u (Bool.not b) - u b := by
    intro b
    cases b <;> norm_num [u, boolSignObs_true, boolSignObs_false]
  have hsum : ∀ b : Bool, birkhoffSum Bool.not boolSignObs 2 b = 0 := fun b ↦
    coboundary_vanishes_on_all_periodicOrbits hcob (congrFun bool_not_iterate_two b)
  refine ⟨instM, u, hcomp, hborel, bool_not_iterate_two, hrect, hper_meas, hcob, hsum,
    integral_boolSignObs_uniformBoolMeasure, fun ε hε ↦ ?_⟩
  exact (atkinsonRecurrence_zeroMean_cocycle_bridge ergodic_not_uniformBoolMeasure
    .of_finite (integrable_zero Bool ℝ uniformBoolMeasure)
    integral_boolSignObs_uniformBoolMeasure (fun x ↦ by simp) hε).2.2

/-- **Nonzero-mean witness on `Bool` with `Bool.not`**: for the indicator observable
`f b = if b then 1 else 0`, `uniformBoolMeasure` is the unique `Bool.not`-invariant probability
measure, and both `ergodicMaximalMean Bool.not f` and `Dynamics.minErgodicAvg Bool.not f` equal
`1 / 2`. -/
theorem bool_not_indicator_ergodicMeans_eq_half :
    let f : Bool → ℝ := fun b ↦ if b then (1 : ℝ) else 0
    (∀ μ ∈ Dynamics.invariantProbMeasures Bool.not, ∫ b, f b ∂(μ : Measure Bool) = 1 / 2) ∧
      ergodicMaximalMean Bool.not f = 1 / 2 ∧
      Dynamics.minErgodicAvg Bool.not f = 1 / 2 := by
  intro f
  have hint_unif : ∫ b, f b ∂uniformBoolMeasure = 1 / 2 := by
    rw [integral_fintype .of_finite]
    simp only [Fintype.sum_bool, smul_eq_mul, measureReal_uniformBoolMeasure_singleton, f,
      ↓reduceIte, Bool.false_eq_true]
    norm_num
  have hall : ∀ μ ∈ Dynamics.invariantProbMeasures Bool.not,
      ∫ b, f b ∂(μ : Measure Bool) = 1 / 2 := fun μ hμ ↦ by
    rw [bool_not_invariantProbMeasures_unique μ hμ, hint_unif]
  have hunif_mem :
      (⟨uniformBoolMeasure, inferInstance⟩ : ProbabilityMeasure Bool) ∈
        Dynamics.invariantProbMeasures Bool.not :=
    measurePreserving_not_uniformBoolMeasure
  have himg :
      ((fun μ : ProbabilityMeasure Bool ↦ ∫ b, f b ∂(μ : Measure Bool)) ''
        Dynamics.invariantProbMeasures Bool.not) = {(1 / 2 : ℝ)} := by
    ext r
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      exact hall μ hμ
    · rintro rfl
      exact ⟨⟨uniformBoolMeasure, inferInstance⟩, hunif_mem, hint_unif⟩
  refine ⟨hall, ?_, ?_⟩
  · rw [ergodicMaximalMean_def, himg, csSup_singleton]
  · rw [Dynamics.minErgodicAvg_def, himg, csInf_singleton]

end ConcreteWitnesses

end Dynamics.ErgodicBirkhoffInterop
