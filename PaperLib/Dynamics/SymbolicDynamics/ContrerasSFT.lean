/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.SymbolicDynamics.ShiftMetric

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Typical Periodic Optimization for One-Sided Shifts of Finite Type (Contreras / HLMXZ / Bochi)

This module proves Contreras's (2016) Typical Periodic Optimization (TPO) theorem for Lipschitz
observables (`TauCeti.HolderSpace 1 Z ℝ`) on every nonempty one-sided subshift of finite type
`Z : Subshift A ℕ` equipped with the shift metric
$d_\alpha(x, y) = \alpha^{\mathrm{firstDiff}(x, y)}$ ($0 < \alpha < 1$,
`SymbolicDynamics.FullShift.shiftMetricSpace`), following the simplified proof
of Huang--Lian--Ma--Xu--Zhang (2019) and Bochi (2019):

1. **Periodic probability measures and unique periodic maximizers**: `periodicProbMeasure` and
   `HasUniquePeriodicMaximizer`.
2. **Periodic-orbit splitting, Bochi strong induction, and locking on Markov shifts**:
   `exists_periodicOrbit_split`, `exists_perturbed_periodic_maximizer`, `exists_locking_ball`,
   and `exists_open_dense_periodicOpt_oneSidedMarkovShift`.
3. **Bi-Lipschitz higher-block SFT transfer and binary full-shift witness**:
   `lipschitzWith_higherBlockProj`, `lipschitzWith_higherBlockMap`,
   `exists_open_dense_periodicOpt_of_isOfFiniteType`, and
   `exists_open_dense_periodicOpt_fullShift_bool`.

## Main declarations

* `SymbolicDynamics.FullShift.periodicProbMeasure`,
  `SymbolicDynamics.FullShift.HasUniquePeriodicMaximizer`,
  `SymbolicDynamics.FullShift.exists_periodicOrbit_split`,
  `SymbolicDynamics.FullShift.exists_perturbed_periodic_maximizer`,
  `SymbolicDynamics.FullShift.exists_locking_ball`,
  `SymbolicDynamics.FullShift.exists_open_dense_periodicOpt_oneSidedMarkovShift`.
* `SymbolicDynamics.FullShift.lipschitzWith_higherBlockProj`,
  `SymbolicDynamics.FullShift.lipschitzWith_higherBlockMap`,
  `SymbolicDynamics.FullShift.exists_open_dense_periodicOpt_of_isOfFiniteType`,
  `SymbolicDynamics.FullShift.exists_open_dense_periodicOpt_fullShift_bool`.

## Source correspondence

* `\label{thm:symdyn-contreras-sft}` (Contreras 2016, *Invent. Math.* 205;
  Huang--Lian--Ma--Xu--Zhang 2019, *J. Eur. Math. Soc.*; Bochi 2019, *Proc. ICM 2018*):
  `SymbolicDynamics.FullShift.exists_open_dense_periodicOpt_oneSidedMarkovShift`,
  `SymbolicDynamics.FullShift.exists_open_dense_periodicOpt_of_isOfFiniteType`.
* `\label{prop:symdyn-contreras-witness}`:
  `SymbolicDynamics.FullShift.exists_open_dense_periodicOpt_fullShift_bool`.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal

namespace SymbolicDynamics.FullShift

/-! ### 4. Contreras--Bochi Perturbation, Locking, and TPO for One-Sided SFTs -/

section PeriodicMeasures

/-- The Borel probability measure equidistributed along `z, T z, ..., T^[q - 1] z` (`q ≥ 1`). -/
noncomputable def periodicProbMeasure {X : Type*} [MeasurableSpace X]
    (T : X → X) (z : X) (q : ℕ) (hq : 1 ≤ q) : ProbabilityMeasure X :=
  ⟨((q : ℝ≥0∞)⁻¹) • ∑ i ∈ Finset.range q, Measure.dirac (T^[i] z), ⟨by
    simp only [smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top q)⟩⟩

/-- Definitional expansion of the underlying measure of `periodicProbMeasure`. -/
theorem coe_periodicProbMeasure {X : Type*} [MeasurableSpace X]
    (T : X → X) (z : X) (q : ℕ) (hq : 1 ≤ q) :
    (periodicProbMeasure T z q hq : Measure X) =
      ((q : ℝ≥0∞)⁻¹) • ∑ i ∈ Finset.range q, Measure.dirac (T^[i] z) := rfl

/-- `HasUniquePeriodicMaximizer T f` means `f` has a unique maximizing `T`-invariant probability
measure, and this measure is supported on a periodic orbit of `T`. -/
def HasUniquePeriodicMaximizer {X : Type*} [MeasurableSpace X] (T : X → X) (f : X → ℝ) : Prop :=
  ∃ (z : X) (q : ℕ) (hq : 1 ≤ q), Function.IsPeriodicPt T q z ∧
    ∀ μ ∈ Dynamics.invariantProbMeasures T,
      (∀ ν ∈ Dynamics.invariantProbMeasures T,
        ∫ x, f x ∂(ν : Measure X) ≤ ∫ x, f x ∂(μ : Measure X)) ↔
      μ = periodicProbMeasure T z q hq

/-- Definitional expansion of `HasUniquePeriodicMaximizer`. -/
theorem hasUniquePeriodicMaximizer_def {X : Type*} [MeasurableSpace X] (T : X → X) (f : X → ℝ) :
    HasUniquePeriodicMaximizer T f =
      ∃ (z : X) (q : ℕ) (hq : 1 ≤ q), Function.IsPeriodicPt T q z ∧
        ∀ μ ∈ Dynamics.invariantProbMeasures T,
          (∀ ν ∈ Dynamics.invariantProbMeasures T,
            ∫ x, f x ∂(ν : Measure X) ≤ ∫ x, f x ∂(μ : Measure X)) ↔
          μ = periodicProbMeasure T z q hq := rfl

/-- Characterization of `HasUniquePeriodicMaximizer`. -/
@[simp, grind =]
theorem hasUniquePeriodicMaximizer_iff {X : Type*} [MeasurableSpace X] {T : X → X} {f : X → ℝ} :
    HasUniquePeriodicMaximizer T f ↔
      ∃ (z : X) (q : ℕ) (hq : 1 ≤ q), Function.IsPeriodicPt T q z ∧
        ∀ μ ∈ Dynamics.invariantProbMeasures T,
          (∀ ν ∈ Dynamics.invariantProbMeasures T,
            ∫ x, f x ∂(ν : Measure X) ≤ ∫ x, f x ∂(μ : Measure X)) ↔
          μ = periodicProbMeasure T z q hq := Iff.rfl

/-- Integration against `periodicProbMeasure T z q hq` equals the Birkhoff average over `q`. -/
theorem integral_periodicProbMeasure {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {T : X → X} {z : X} {q : ℕ} (hq : 1 ≤ q) (φ : X → ℝ) :
    ∫ x, φ x ∂(periodicProbMeasure T z q hq : Measure X) =
      (q : ℝ)⁻¹ * ∑ i ∈ Finset.range q, φ (T^[i] z) := by
  rw [coe_periodicProbMeasure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, integral_finsetSum_measure (fun _ _ ↦ integrable_dirac (by simp))]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ integral_dirac φ (T^[i] z)

/-- `periodicProbMeasure T z q hq` is `T`-invariant whenever `T` is measurable and `T^[q] z = z`. -/
theorem periodicProbMeasure_mem_invariantProbMeasures {X : Type*} [MeasurableSpace X]
    {T : X → X} (hT : Measurable T) {z : X} {q : ℕ} (hq : 1 ≤ q)
    (hper : Function.IsPeriodicPt T q z) :
    periodicProbMeasure T z q hq ∈ Dynamics.invariantProbMeasures T := ⟨hT, by
  ext s hs; rw [Measure.map_apply hT hs, coe_periodicProbMeasure]
  simp only [smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]; congr 1
  have hst : ∀ i, Measure.dirac (T^[i] z) (T ⁻¹' s) = Measure.dirac (T^[i + 1] z) s := fun i ↦ by
    rw [← Measure.map_apply hT hs, Measure.map_dirac' hT, ← Function.iterate_succ_apply' T]
  simp_rw [hst]
  have h1 := Finset.sum_range_succ (fun i ↦ Measure.dirac (T^[i] z) s) q
  have h2 := Finset.sum_range_succ' (fun i ↦ Measure.dirac (T^[i] z) s) q
  rw [show Measure.dirac (T^[q] z) s = Measure.dirac (T^[0] z) s by simp [hper.eq]] at h1
  exact (ENNReal.add_left_inj (measure_ne_top _ _)).mp (h1.symm.trans h2).symm⟩

/-- Every `T`-invariant probability measure concentrated on a periodic orbit `{T^[i] z | i < q}`
coincides with `periodicProbMeasure T z q hq`. -/
theorem eq_periodicProbMeasure_of_measure_orbit_compl_eq_zero
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {T : X → X} (hT : Measurable T) {z : X} {q : ℕ} (hq : 1 ≤ q)
    (hper : Function.IsPeriodicPt T q z) {μ : ProbabilityMeasure X}
    (hμ : μ ∈ Dynamics.invariantProbMeasures T)
    (hsupp : (μ : Measure X) (((fun i : Fin q ↦ T^[i.1] z) '' univ)ᶜ) = 0) :
    μ = periodicProbMeasure T z q hq := by
  classical
  let p := Function.minimalPeriod T z
  obtain ⟨hp_pos, -, hp_dvd, hmod, hinj⟩ := minimalPeriod_orbit_facts hq hper
  let O : Set X := (fun i : Fin q ↦ T^[i.1] z) '' univ
  have hO_eq : O = (fun i : Fin p ↦ T^[i.1] z) '' univ := by
    ext x; simp only [O, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i.1 % p, Nat.mod_lt _ hp_pos⟩, by rw [← hmod, hi]⟩,
      fun ⟨i, hi⟩ ↦ ⟨⟨i.1, lt_of_lt_of_le i.isLt (Nat.le_of_dvd hq hp_dvd)⟩, hi⟩⟩
  have hO_meas : MeasurableSet O := by rw [hO_eq]; exact (finite_univ.image _).measurableSet
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin p))
      (fun i : Fin p ↦ ({T^[i.1] z} : Set X)) := fun i _ j _ hij ↦
    disjoint_singleton.mpr fun heq ↦ hij (Fin.ext (hinj i.1 j.1 i.isLt j.isLt heq))
  have huniq : ∀ ν ∈ Dynamics.invariantProbMeasures T, (ν : Measure X) Oᶜ = 0 →
      ∀ s : Set X, MeasurableSet s → (ν : Measure X) s =
        ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ T^[i.1] z ∈ s), (p : ℝ≥0∞)⁻¹ := by
    intro ν hν hνc
    have hinter : ∀ t : Set X, (ν : Measure X) (t ∩ O) = (ν : Measure X) t := fun t ↦ by
      have h1 := measure_inter_add_sdiff t hO_meas (μ := (ν : Measure X))
      have h2 : (ν : Measure X) (t \ O) = 0 :=
        measure_mono_null (fun x hx ↦ hx.2) hνc
      rw [h2, add_zero] at h1; exact h1
    have hstep : ∀ i : Fin p,
        (ν : Measure X) {T^[(i.1 + 1) % p] z} = (ν : Measure X) {T^[i.1] z} := fun i ↦ by
      have hpre : T ⁻¹' {T^[(i.1 + 1) % p] z} ∩ O = {T^[i.1] z} := by
        ext y; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, hO_eq, mem_image,
          mem_univ, true_and]
        refine ⟨?_, fun hy ↦ ⟨by rw [hy, ← Function.iterate_succ_apply' T, hmod], ⟨i, hy.symm⟩⟩⟩
        rintro ⟨hTy, j, rfl⟩; rw [← Function.iterate_succ_apply' T, hmod] at hTy
        have heq := hinj _ _ (Nat.mod_lt _ hp_pos) (Nat.mod_lt _ hp_pos) hTy
        simp only [Nat.succ_eq_add_one] at heq
        have hj1 : j.1 + 1 ≤ p := Nat.succ_le_of_lt j.isLt
        have hi1 : i.1 + 1 ≤ p := Nat.succ_le_of_lt i.isLt
        have hji : j.1 = i.1 := by
          rcases lt_or_eq_of_le hj1 with hj | hj <;> rcases lt_or_eq_of_le hi1 with hi | hi
          · rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hi] at heq; omega
          · rw [Nat.mod_eq_of_lt hj, hi, Nat.mod_self] at heq; omega
          · rw [hj, Nat.mod_self, Nat.mod_eq_of_lt hi] at heq; omega
          · omega
        rw [hji]
      calc (ν : Measure X) {T^[(i.1 + 1) % p] z}
          = (ν : Measure X) (T ⁻¹' {T^[(i.1 + 1) % p] z} ∩ O) := by
            rw [hinter, hν.measure_preimage (measurableSet_singleton _).nullMeasurableSet]
        _ = (ν : Measure X) {T^[i.1] z} := by rw [hpre]
    have hconst : ∀ k : ℕ, k < p → (ν : Measure X) {T^[k] z} = (ν : Measure X) {z} := fun k ↦ by
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk; have h1 := hstep ⟨k, by omega⟩; rw [Nat.mod_eq_of_lt hk] at h1
        exact h1.trans (ih (by omega))
    have hval0 : (ν : Measure X) {z} = (p : ℝ≥0∞)⁻¹ := by
      have hbi : O = ⋃ i ∈ (Finset.univ : Finset (Fin p)), ({T^[i.1] z} : Set X) := by
        rw [hO_eq]; ext x; simp [eq_comm]
      have h1 : (1 : ℝ≥0∞) = (p : ℝ≥0∞) * (ν : Measure X) {z} := by
        have hO1 : (ν : Measure X) O = 1 := by
          rw [← univ_inter O, hinter univ]; exact measure_univ
        rw [← hO1, hbi, measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _),
          Finset.sum_congr rfl fun i _ ↦ hconst i.1 i.isLt, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      calc (ν : Measure X) {z} = (p : ℝ≥0∞)⁻¹ * ((p : ℝ≥0∞) * (ν : Measure X) {z}) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega))
              (ENNReal.natCast_ne_top p), one_mul]
        _ = (p : ℝ≥0∞)⁻¹ := by rw [← h1, mul_one]
    intro s _
    have hsi : s ∩ O =
        ⋃ i ∈ Finset.univ.filter (fun i : Fin p ↦ T^[i.1] z ∈ s), ({T^[i.1] z} : Set X) := by
      rw [hO_eq]; ext x; simp only [mem_inter_iff, mem_image, mem_univ, true_and,
        Finset.mem_filter, mem_iUnion, mem_singleton_iff]
      exact ⟨fun ⟨hxs, i, hi⟩ ↦ ⟨i, ⟨Finset.mem_univ i, hi.symm ▸ hxs⟩, hi.symm⟩,
        fun ⟨i, hi, hx⟩ ↦ ⟨hx ▸ hi.2, i, hx.symm⟩⟩
    rw [← hinter s, hsi, measure_biUnion_finset
      (hdisj.subset (Finset.filter_subset _ _)) (fun _ _ ↦ measurableSet_singleton _)]
    exact Finset.sum_congr rfl fun i _ ↦ (hconst i.1 i.isLt).trans hval0
  have hper_supp : (periodicProbMeasure T z q hq : Measure X) Oᶜ = 0 := by
    rw [coe_periodicProbMeasure]
    simp only [smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]
    rw [Finset.sum_eq_zero fun i hi ↦ by
      rw [Measure.dirac_apply' _ hO_meas.compl, indicator_of_notMem]
      simp only [mem_compl_iff, not_not, O, mem_image, mem_univ, true_and]
      exact ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩, mul_zero]
  apply ProbabilityMeasure.toMeasure_injective; ext s hs
  rw [huniq μ hμ hsupp s hs,
    huniq _ (periodicProbMeasure_mem_invariantProbMeasures hT hq hper) hper_supp s hs]

end PeriodicMeasures

section SplittingAndBochi
variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]

private lemma sum_pow_sub_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ) :
    ∑ r ∈ Finset.range n, α ^ (n - r) ≤ α / (1 - α) := by
  have heq : ∀ m : ℕ, ∑ r ∈ Finset.range m, α ^ (m - r) = α * (1 - α ^ m) / (1 - α) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ']; simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, ih]
      have hne : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.ne'; field_simp [hne]; ring
  rw [heq n]
  exact div_le_div_of_nonneg_right (by
    have := mul_le_mul_of_nonneg_left (show 1 - α ^ n ≤ 1 by linarith [pow_nonneg hα0.le n]) hα0.le
    linarith) (sub_pos.mpr hα1).le

private lemma mod_succ_of_lt_or_eq {q n : ℕ} (hq : 1 ≤ q) :
    (n % q + 1 < q → (n + 1) % q = n % q + 1) ∧ (n % q + 1 = q → (n + 1) % q = 0) :=
  ⟨fun hlt ↦ by rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < q), Nat.mod_eq_of_lt hlt],
   fun heq ↦ by
     rw [Nat.add_mod]; have : (n % q + 1 % q) % q = (n % q + 1) % q := by simp [Nat.add_mod]
     rw [this, heq, Nat.mod_self]⟩

/-- **Periodic-orbit splitting lemma on one-sided topological Markov shifts**: if `z` has period
`q ≥ 2` and `0 ≤ i < j < q` satisfy `(T^[i] z).1 0 = (T^[j] z).1 0`, then splicing at `i, j`
produces two periodic orbits of periods `q₁ = j - i` and `q₂ = q - (j - i)` (`q₁ + q₂ = q`) whose
combined action defect exceeds that of `z` by at most
`(2 * L * α / (1 - α)) * dist (T^[i] z) (T^[j] z)`. -/
theorem exists_periodicOrbit_split (M : Matrix A A ℕ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let _ : MetricSpace (ℕ → A) := shiftMetricSpace A hα0 hα1
    let Z : Subshift A ℕ := oneSidedMarkovShift M
    let T : Z → Z := Z.restrictShift 1
    ∀ {L : ℝ}, 0 ≤ L → ∀ {g : Z → ℝ}, LipschitzWith L.toNNReal g →
      ∀ {z : Z} {q i j : ℕ}, 2 ≤ q → Function.IsPeriodicPt T q z →
        i < j → j < q → (T^[i] z).1 0 = (T^[j] z).1 0 →
        ∃ (z₁ z₂ : Z) (q₁ q₂ : ℕ), 1 ≤ q₁ ∧ 1 ≤ q₂ ∧ q₁ + q₂ = q ∧
          Function.IsPeriodicPt T q₁ z₁ ∧ Function.IsPeriodicPt T q₂ z₂ ∧
          (∑ r ∈ Finset.range q₁, (-g (T^[r] z₁))) +
            (∑ r ∈ Finset.range q₂, (-g (T^[r] z₂))) ≤
          (∑ r ∈ Finset.range q, (-g (T^[r] z))) +
            (2 * L * α / (1 - α)) * dist (T^[i] z) (T^[j] z) := by
  intro _ Z T L hL g hg_lip z q i j hq2 hper hij hjq hsym
  have hz_add : ∀ n : ℕ, z.1 (q + n) = z.1 n := fun n ↦ by
    have h1 := congrArg Subtype.val hper.eq
    rw [Subshift.iterate_restrictShift_one, Subshift.coe_restrictShift] at h1; exact congrFun h1 n
  have hsym' : z.1 i = z.1 j := by
    simpa [T, Subshift.iterate_restrictShift_one, shift_apply] using hsym
  let q₁ : ℕ := j - i; let q₂ : ℕ := q - q₁
  have hq₁ : 1 ≤ q₁ := by omega
  have hq₂ : 1 ≤ q₂ := by omega
  let z₁_val : ℕ → A := fun n ↦ z.1 (i + n % q₁); let z₂_val : ℕ → A := fun n ↦ z.1 (j + n % q₂)
  have hz₁_mem : z₁_val ∈ Z := fun n ↦ by
    have hr := Nat.mod_lt n hq₁; dsimp only [z₁_val]; by_cases hlt : n % q₁ + 1 < q₁
    · rw [(mod_succ_of_lt_or_eq hq₁).1 hlt, ← add_assoc]; exact z.2 _
    · rw [(mod_succ_of_lt_or_eq hq₁).2 (by omega), add_zero, hsym',
        show j = (i + n % q₁) + 1 by dsimp only [q₁] at *; omega]; exact z.2 _
  have hz₂_mem : z₂_val ∈ Z := fun n ↦ by
    have hr := Nat.mod_lt n hq₂; dsimp only [z₂_val]; by_cases hlt : n % q₂ + 1 < q₂
    · rw [(mod_succ_of_lt_or_eq hq₂).1 hlt, ← add_assoc]; exact z.2 _
    · rw [(mod_succ_of_lt_or_eq hq₂).2 (by omega), add_zero, ← hsym', ← hz_add i,
        show q + i = (j + n % q₂) + 1 by dsimp only [q₂, q₁] at *; omega]; exact z.2 _
  let z₁ : Z := ⟨z₁_val, hz₁_mem⟩; let z₂ : Z := ⟨z₂_val, hz₂_mem⟩
  have hz₁_per : Function.IsPeriodicPt T q₁ z₁ := Subtype.ext <| by
    rw [Subshift.iterate_restrictShift_one, Subshift.coe_restrictShift]
    ext n; simp [z₁, z₁_val, shift_apply, Nat.add_mod_left]
  have hz₂_per : Function.IsPeriodicPt T q₂ z₂ := Subtype.ext <| by
    rw [Subshift.iterate_restrictShift_one, Subshift.coe_restrictShift]
    ext n; simp [z₂, z₂_val, shift_apply, Nat.add_mod_left]
  have hagree : ∀ m : ℕ, (∀ u < m, z.1 (i + u) = z.1 (j + u)) →
      (∀ t < q₁ + m, z₁_val t = z.1 (i + t)) ∧ (∀ t < q₂ + m, z₂_val t = z.1 (j + t)) := fun m hm ↦
    ⟨fun t ↦ by
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro ht; by_cases hlt : t < q₁; · simp [z₁_val, Nat.mod_eq_of_lt hlt]
        have h1 : z₁_val t = z₁_val (t - q₁) := by
          simp only [z₁_val]; conv_lhs => rw [show t = q₁ + (t - q₁) by omega, Nat.add_mod_left]
        rw [h1, ih (t - q₁) (by omega) (by omega), hm (t - q₁) (by omega)]
        exact congrArg z.1 (by dsimp only [q₁] at *; omega),
     fun t ↦ by
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro ht; by_cases hlt : t < q₂; · simp [z₂_val, Nat.mod_eq_of_lt hlt]
        have h1 : z₂_val t = z₂_val (t - q₂) := by
          simp only [z₂_val]; conv_lhs => rw [show t = q₂ + (t - q₂) by omega, Nat.add_mod_left]
        rw [h1, ih (t - q₂) (by omega) (by omega), ← hm (t - q₂) (by omega),
          ← hz_add (i + (t - q₂))]
        exact congrArg z.1 (by dsimp only [q₂, q₁] at *; omega)⟩
  have hdist_est :
      (∀ r < q₁, dist (T^[r] z₁) (T^[i + r] z) ≤ α ^ (q₁ - r) * dist (T^[i] z) (T^[j] z)) ∧
      (∀ r < q₂, dist (T^[r] z₂) (T^[j + r] z) ≤ α ^ (q₂ - r) * dist (T^[i] z) (T^[j] z)) := by
    rcases eq_or_ne (T^[i] z) (T^[j] z) with heq | hne
    · have hall : ∀ u : ℕ, z.1 (i + u) = z.1 (j + u) := fun u ↦ by
        simpa [T, Subshift.iterate_restrictShift_one, shift_apply] using
          congrFun (congrArg Subtype.val heq) u
      refine ⟨fun r _ ↦ ?_, fun r _ ↦ ?_⟩
      · have h1 : T^[r] z₁ = T^[i + r] z := Subtype.ext <| funext fun t ↦ by
          simpa [T, Subshift.iterate_restrictShift_one, shift_apply, z₁, add_assoc] using
            (hagree (r + t + 1) (fun u _ ↦ hall u)).1 (r + t) (by omega)
        rw [h1, dist_self]; positivity
      · have h1 : T^[r] z₂ = T^[j + r] z := Subtype.ext <| funext fun t ↦ by
          simpa [T, Subshift.iterate_restrictShift_one, shift_apply, z₂, add_assoc] using
            (hagree (r + t + 1) (fun u _ ↦ hall u)).2 (r + t) (by omega)
        rw [h1, dist_self]; positivity
    · have hne' : shift i z.1 ≠ shift j z.1 := fun h ↦ hne (Subtype.ext <| by
        simpa [T, Subshift.iterate_restrictShift_one] using h)
      let m := PiNat.firstDiff (shift i z.1) (shift j z.1)
      have hd_eq : dist (T^[i] z) (T^[j] z) = α ^ m := by
        rw [Subtype.dist_eq, Subshift.iterate_restrictShift_one, Subshift.iterate_restrictShift_one,
          Subshift.coe_restrictShift, Subshift.coe_restrictShift, dist_shiftMetricSpace,
          shiftDist_of_ne α hne']
      obtain ⟨ha1, ha2⟩ := hagree m (fun u hu ↦ PiNat.apply_eq_of_lt_firstDiff hu)
      refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
      · rw [hd_eq, ← pow_add, Subtype.dist_eq, Subshift.iterate_restrictShift_one,
          Subshift.iterate_restrictShift_one, Subshift.coe_restrictShift,
          Subshift.coe_restrictShift, dist_shiftMetricSpace, shiftDist_le_pow_iff hα0 hα1]
        intro t ht; simpa [z₁, shift_apply, add_assoc] using ha1 (r + t) (by omega)
      · rw [hd_eq, ← pow_add, Subtype.dist_eq, Subshift.iterate_restrictShift_one,
          Subshift.iterate_restrictShift_one, Subshift.coe_restrictShift,
          Subshift.coe_restrictShift, dist_shiftMetricSpace, shiftDist_le_pow_iff hα0 hα1]
        intro t ht; simpa [z₂, shift_apply, add_assoc] using ha2 (r + t) (by omega)
  have hsum_split : (∑ r ∈ Finset.range q₁, (-g (T^[i + r] z))) +
      (∑ s ∈ Finset.range q₂, (-g (T^[j + s] z))) = ∑ k ∈ Finset.range q, (-g (T^[k] z)) := by
    have h1 : ∑ r ∈ Finset.range q₁, (-g (T^[i + r] z)) =
        ∑ k ∈ Finset.Ico i j, (-g (T^[k] z)) := by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_Ico_add (fun k ↦ -g (T^[k] z)) 0 q₁ i,
        zero_add, add_comm q₁ i, show i + q₁ = j by dsimp only [q₁]; omega]
    have h2 : ∑ s ∈ Finset.range q₂, (-g (T^[j + s] z)) =
        (∑ k ∈ Finset.Ico j q, (-g (T^[k] z))) + ∑ k ∈ Finset.Ico 0 i, (-g (T^[k] z)) := by
      rw [show q₂ = (q - j) + i by dsimp only [q₂, q₁]; omega, Finset.sum_range_add]; congr 1
      · rw [← Nat.Ico_zero_eq_range, Finset.sum_Ico_add (fun k ↦ -g (T^[k] z)) 0 (q - j) j,
          zero_add, add_comm (q - j) j, show j + (q - j) = q by omega]
      · rw [Nat.Ico_zero_eq_range]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [show j + (q - j + t) = t + q by omega, Function.iterate_add_apply, hper.eq]
    have hc1 := Finset.sum_Ico_consecutive (fun k ↦ -g (T^[k] z)) (Nat.zero_le i) hij.le
    have hc2 := Finset.sum_Ico_consecutive (fun k ↦ -g (T^[k] z)) (Nat.zero_le j) hjq.le
    have h1' : ∑ r ∈ Finset.range q₁, (-g (T^[i + r] z)) +
        ∑ s ∈ Finset.range q₂, (-g (T^[j + s] z)) =
        (∑ k ∈ Finset.Ico 0 i, (-g (T^[k] z)) + ∑ k ∈ Finset.Ico i j, (-g (T^[k] z))) +
          ∑ k ∈ Finset.Ico j q, (-g (T^[k] z)) := by rw [h1, h2]; ring
    rw [h1', hc1, hc2, Nat.Ico_zero_eq_range]
  have hbound_part : ∀ (y : Z) (p s : ℕ),
      (∀ r < p, dist (T^[r] y) (T^[s + r] z) ≤ α ^ (p - r) * dist (T^[i] z) (T^[j] z)) →
      ∑ r ∈ Finset.range p, (-g (T^[r] y)) ≤ (∑ r ∈ Finset.range p, (-g (T^[s + r] z))) +
        (L * α / (1 - α)) * dist (T^[i] z) (T^[j] z) := fun y p s hdist ↦ by
    calc ∑ r ∈ Finset.range p, (-g (T^[r] y))
        ≤ ∑ r ∈ Finset.range p, (-g (T^[s + r] z) +
            L * (α ^ (p - r) * dist (T^[i] z) (T^[j] z))) := Finset.sum_le_sum fun r hr ↦ by
          have hl := hg_lip.dist_le_mul (T^[r] y) (T^[s + r] z)
          rw [Real.coe_toNNReal L hL, Real.dist_eq] at hl
          linarith [(abs_le.mp hl).1,
            mul_le_mul_of_nonneg_left (hdist r (Finset.mem_range.mp hr)) hL]
      _ = (∑ r ∈ Finset.range p, (-g (T^[s + r] z))) +
            L * (∑ r ∈ Finset.range p, α ^ (p - r)) * dist (T^[i] z) (T^[j] z) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
          congr 1; exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ ≤ _ := by
          have h1 : L * (∑ r ∈ Finset.range p, α ^ (p - r)) * dist (T^[i] z) (T^[j] z) ≤
              L * (α / (1 - α)) * dist (T^[i] z) (T^[j] z) := by
            gcongr; exact sum_pow_sub_le hα0 hα1 p
          have h2 : L * (α / (1 - α)) * dist (T^[i] z) (T^[j] z) =
              (L * α / (1 - α)) * dist (T^[i] z) (T^[j] z) := by ring
          linarith
  have hb1 := hbound_part z₁ q₁ i hdist_est.1; have hb2 := hbound_part z₂ q₂ j hdist_est.2
  refine ⟨z₁, z₂, q₁, q₂, hq₁, hq₂, by omega, hz₁_per, hz₂_per, ?_⟩
  have h2C : (L * α / (1 - α)) * dist (T^[i] z) (T^[j] z) +
      (L * α / (1 - α)) * dist (T^[i] z) (T^[j] z) =
      (2 * L * α / (1 - α)) * dist (T^[i] z) (T^[j] z) := by ring
  linarith

private lemma orbit_sum_lower_bound {X : Type*} {T : X → X} {z : X} {q : ℕ}
    (hq : 1 ≤ q) (hper : Function.IsPeriodicPt T q z) {φ : X → ℝ} (hφ : ∀ x, 0 ≤ φ x)
    {u : X} (hu : u ∈ (fun r : Fin q ↦ T^[r.1] z) '' univ) (n : ℕ) :
    let S := ∑ r ∈ Finset.range q, φ (T^[r] z)
    (n : ℝ) * (S / q) - S ≤ ∑ k ∈ Finset.range n, φ (T^[k] u) := by
  intro S; obtain ⟨r₀, -, rfl⟩ := hu
  have hper_eq : ∀ m : ℕ, ∑ k ∈ Finset.range q, φ (T^[k] (T^[m] z)) = S := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      have h1 := Finset.sum_range_succ (fun k ↦ φ (T^[k] (T^[m] z))) q
      have h2 := Finset.sum_range_succ' (fun k ↦ φ (T^[k] (T^[m] z))) q
      rw [show T^[q] (T^[m] z) = T^[0] (T^[m] z) by
        rw [Function.iterate_zero_apply, ← Function.iterate_add_apply, add_comm,
          Function.iterate_add_apply, hper.eq]] at h1
      have hst : ∑ k ∈ Finset.range q, φ (T^[k + 1] (T^[m] z)) =
          ∑ k ∈ Finset.range q, φ (T^[k] (T^[m + 1] z)) := Finset.sum_congr rfl fun k _ ↦ by
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
      linarith
  have hmul_eq : ∀ a : ℕ, ∑ k ∈ Finset.range (a * q), φ (T^[k] (T^[r₀.1] z)) = (a : ℝ) * S := by
    intro a; induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      simp_rw [show ∀ x : ℕ, T^[a * q + x] (T^[r₀.1] z) = T^[x] (T^[r₀.1] z) from fun x ↦ by
        rw [← Function.iterate_add_apply, show a * q + x + r₀.1 = (x + r₀.1) + a * q by ring,
          Function.iterate_add_apply, isPeriodicPt_mul hper a, Function.iterate_add_apply]]
      rw [hper_eq r₀.1]; push_cast; ring
  have hge_a : ((n / q : ℕ) : ℝ) * S ≤ ∑ k ∈ Finset.range n, φ (T^[k] (T^[r₀.1] z)) := by
    rw [← hmul_eq (n / q)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.div_mul_le_self n q))
      fun _ _ _ ↦ hφ _
  have hrem : (n : ℝ) ≤ ((n / q : ℕ) : ℝ) * (q : ℝ) + (q : ℝ) := by
    have : n < (n / q) * q + q := by have := Nat.div_add_mod' n q; have := Nat.mod_lt n hq; omega
    exact_mod_cast this.le
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ hφ _
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha_eq : ((n / q : ℕ) : ℝ) * S = (((n / q : ℕ) : ℝ) * (q : ℝ)) * (S / q) := by
    field_simp [hq_ne]
  have hq_eq : (q : ℝ) * (S / q) = S := by field_simp [hq_ne]
  linarith [mul_le_mul_of_nonneg_right hrem (div_nonneg hS_nn (Nat.cast_nonneg q))]

/-- **Contreras--Bochi perturbation theorem**: on any nonempty one-sided Markov shift
`Z = oneSidedMarkovShift M`, every `f : TauCeti.HolderSpace 1 Z ℝ` can be approximated within
arbitrary `ε > 0` by a Lipschitz function `f'` admitting a periodic maximizing measure. -/
theorem exists_perturbed_periodic_maximizer [Finite A] (M : Matrix A A ℕ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    [Nonempty (oneSidedMarkovShift M)]
    [MeasurableSpace (oneSidedMarkovShift M)] [BorelSpace (oneSidedMarkovShift M)] :
    let _ : MetricSpace (ℕ → A) := shiftMetricSpace A hα0 hα1
    let Z : Subshift A ℕ := oneSidedMarkovShift M
    let T : Z → Z := Z.restrictShift 1
    ∀ (f : TauCeti.HolderSpace 1 Z ℝ) {ε : ℝ}, 0 < ε →
      ∃ (f' : TauCeti.HolderSpace 1 Z ℝ) (z : Z) (q : ℕ) (hq : 1 ≤ q),
        ‖f' - f‖ < ε ∧ Function.IsPeriodicPt T q z ∧
        ∀ μ ∈ Dynamics.invariantProbMeasures T,
          ∫ x, f' x ∂(μ : Measure Z) ≤
            ∫ x, f' x ∂(periodicProbMeasure T z q hq : Measure Z) := by
  intro _ Z T f ε hε
  have hT_cont : Continuous T := Z.continuous_restrictShift 1
  let L_T : ℝ≥0 := ⟨α⁻¹, inv_nonneg.mpr hα0.le⟩
  have hT_lip : LipschitzWith L_T T :=
    LipschitzWith.of_dist_le_mul fun x y ↦ shiftDist_shift_one_le hα0 hα1 x.1 y.1
  let β : ℝ := sSup ((fun μ : ProbabilityMeasure Z ↦ ∫ x, f x ∂(μ : Measure Z)) ''
    Dynamics.invariantProbMeasures T)
  obtain ⟨w, hw⟩ := exists_coboundary_oneSidedMarkovShift M hα0 hα1 f
  let g_fun : Z → ℝ := fun x ↦ f x - β + w x - w (T x); have hg_le : ∀ x : Z, g_fun x ≤ 0 := hw
  let L : ℝ := max (‖f‖ + ‖w‖ + ‖w‖ * α⁻¹) 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hg_lip : LipschitzWith L.toNNReal g_fun := by
    have h1 := (((holderWith_one.mp f.holderWith_nnnorm).sub (LipschitzWith.const' (K := 0) β)).add
      (holderWith_one.mp w.holderWith_nnnorm)).sub
      ((holderWith_one.mp w.holderWith_nnnorm).comp hT_lip)
    refine h1.weaken ?_; rw [← NNReal.coe_le_coe, Real.coe_toNNReal L hL_pos.le]
    push_cast; simp only [add_zero, L_T]; exact le_max_left _ _
  let K : Set Z := {x : Z | ∀ n : ℕ, g_fun (T^[n] x) = 0}
  have hK_ne : K.Nonempty := by
    have hcont : Continuous (fun μ : ProbabilityMeasure Z ↦ ∫ x, f x ∂(μ : Measure Z)) := by
      simpa only [TauCeti.HolderSpace.toBoundedContinuousFunction_apply] using
        ProbabilityMeasure.continuous_integral_boundedContinuousFunction
          f.toBoundedContinuousFunction
    obtain ⟨μ₀, hμ₀_inv, hμ₀_max⟩ :=
      (Dynamics.isCompact_invariantProbMeasures hT_cont).exists_isMaxOn
        (Dynamics.nonempty_invariantProbMeasures hT_cont) hcont.continuousOn
    have hμ₀_β : ∫ x, f x ∂(μ₀ : Measure Z) = β := le_antisymm
      (le_csSup (bddAbove_holder_integrals T f) ⟨μ₀, hμ₀_inv, rfl⟩)
      (csSup_le ((Dynamics.nonempty_invariantProbMeasures hT_cont).image _)
        (by rintro _ ⟨ν, hν, rfl⟩; exact hμ₀_max hν))
    have hg_int0 : ∫ x, (-g_fun x) ∂(μ₀ : Measure Z) = 0 := by
      rw [integral_neg, integral_coboundary_sub hT_cont hμ₀_inv f.continuous w.continuous β,
        hμ₀_β, sub_self, neg_zero]
    have hunion : (μ₀ : Measure Z) (⋃ n : ℕ, {x : Z | g_fun (T^[n] x) ≠ 0}) = 0 :=
      measure_iUnion_null fun n ↦ by
        have h0_n := (integral_comp_inv (hμ₀_inv.iterate n) hg_lip.continuous.neg).trans hg_int0
        have hae : (fun x ↦ -g_fun (T^[n] x)) =ᵐ[(μ₀ : Measure Z)] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun _ ↦ neg_nonneg.mpr (hg_le _))
            (integrable_of_cont (hg_lip.continuous.neg.comp (hT_cont.iterate n)) _)).mp h0_n
        exact measure_mono_null (fun x hx ↦ by
          simp only [mem_ofPred_eq, Pi.zero_apply, neg_eq_zero] at hx ⊢; exact hx) hae
    by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
    have huniv : (⋃ n : ℕ, {x : Z | g_fun (T^[n] x) ≠ 0}) = univ := by
      ext x; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
      by_contra hall; push Not at hall; have hxK : x ∈ K := hall; rw [hempty] at hxK; exact hxK
    rw [huniv, measure_univ] at hunion; exact one_ne_zero hunion
  have hK_closed : IsClosed K := by
    rw [show K = ⋂ n : ℕ, (fun x ↦ g_fun (T^[n] x)) ⁻¹' {0} by ext x; simp [K]]
    exact isClosed_iInter fun n ↦ isClosed_singleton.preimage
      (hg_lip.continuous.comp (hT_cont.iterate n))
  have hK_inv : MapsTo T K K := fun x hx n ↦ by simpa [Function.iterate_succ_apply] using hx (n + 1)
  let δ : ℝ := ε / 3; have hδ : 0 < δ := by positivity
  let C_split : ℝ := 2 * L * α / (1 - α)
  have hC_pos : 0 < C_split := div_pos (by positivity) (sub_pos.mpr hα1)
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < (δ / 2) * (1 - α) / L by have := sub_pos.mpr hα1; positivity) hα1
  have hm₀_bound : L * α ^ m₀ / (1 - α) ≤ δ / 2 := by
    rw [div_le_iff₀ (sub_pos.mpr hα1)]; linarith [(lt_div_iff₀ hL_pos).mp hm₀]
  obtain ⟨D₀, hD₀⟩ := exists_nat_gt (2 * ((m₀ + 2 : ℕ) : ℝ) * C_split / (δ * α))
  let D : ℕ := D₀ + 1
  have hD_bound : 2 * ((m₀ + 2 : ℕ) : ℝ) * C_split / (δ * α) ≤ (2 : ℝ) ^ D := by
    have : (D₀ : ℝ) ≤ (2 : ℝ) ^ D := by
      exact_mod_cast le_trans (Nat.le_succ D₀) (Nat.le_of_lt Nat.lt_two_pow_self)
    linarith
  let η : ℝ := δ * α ^ 2 / (2 * ((m₀ + 2 : ℕ) : ℝ)); have hη : 0 < η := by positivity
  let s : Z → ℕ → ℝ := fun y p ↦ ∑ r ∈ Finset.range p, (-g_fun (T^[r] y))
  have hs_nn : ∀ y p, 0 ≤ s y p := fun y p ↦ Finset.sum_nonneg fun _ _ ↦ neg_nonneg.mpr (hg_le _)
  have hP_ne : ∃ p : ℕ, 1 ≤ p ∧ ∃ y : Z, Function.IsPeriodicPt T p y ∧ (p : ℝ) ^ D * s y p ≤ η := by
    obtain ⟨z₀, q₀, hq₀, hz₀, hbd⟩ := exists_periodicPt_superexp_approx M hα0 hα1
      hK_ne hK_closed hK_inv D hη hL_pos.le hg_lip hg_le (fun x hx ↦ hx 0)
    exact ⟨q₀, hq₀, z₀, hz₀, hbd⟩
  classical
  let q : ℕ := Nat.find hP_ne; obtain ⟨hq1, z, hz_per, hzq_bd⟩ := Nat.find_spec hP_ne
  have hq1_r : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq1
  have hq_min : ∀ p : ℕ, 1 ≤ p → p < q → ∀ y : Z, Function.IsPeriodicPt T p y →
      η < (p : ℝ) ^ D * s y p := fun p hp1 hpq y hy ↦
    by_contra fun hle ↦ Nat.find_min hP_ne hpq ⟨hp1, y, hy, not_lt.mp hle⟩
  let O : Set Z := (fun r : Fin q ↦ T^[r.1] z) '' univ
  have hO_ne : O.Nonempty := ⟨z, ⟨⟨0, hq1⟩, mem_univ _, rfl⟩⟩
  have hO_comp : IsCompact O := (finite_univ.image _).isCompact
  have hO_maps : ∀ u ∈ O, T u ∈ O := by
    rintro _ ⟨r, -, rfl⟩; refine ⟨⟨(r.1 + 1) % q, Nat.mod_lt _ hq1⟩, mem_univ _, ?_⟩
    change T^[(r.1 + 1) % q] z = T (T^[r.1] z)
    rw [← Function.iterate_succ_apply' T, Nat.succ_eq_add_one]
    by_cases hlt : r.1 + 1 < q; · rw [Nat.mod_eq_of_lt hlt]
    rw [show r.1 + 1 = q by omega, Nat.mod_self, Function.iterate_zero_apply, hz_per.eq]
  let ρ : ℝ := min α ((2 : ℝ) ^ D * η / (C_split * (q : ℝ) ^ D)); let ρ₁ : ℝ := α * ρ
  have hρ_pos : 0 < ρ := lt_min hα0 (by positivity)
  have hρ_le_α : ρ ≤ α := min_le_left _ _
  have hρ₁_pos : 0 < ρ₁ := mul_pos hα0 hρ_pos
  have hqD_pos : (0 : ℝ) < (q : ℝ) ^ D := pow_pos (by linarith) D
  have hsz_le : s z q ≤ η / (q : ℝ) ^ D := (le_div_iff₀ hqD_pos).mpr (by linarith)
  have hδρ₁ : ((m₀ + 2 : ℕ) : ℝ) * s z q ≤ (δ / 2) * ρ₁ := by
    have hb1 : ((m₀ + 2 : ℕ) : ℝ) * s z q ≤ (δ / 2) * (α * α) := by
      have hne : (((m₀ + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
      calc ((m₀ + 2 : ℕ) : ℝ) * s z q
          ≤ ((m₀ + 2 : ℕ) : ℝ) * η :=
            mul_le_mul_of_nonneg_left (hsz_le.trans (div_le_self hη.le (one_le_pow₀ hq1_r)))
              (by positivity)
        _ = (δ / 2) * (α * α) := by dsimp only [η]; field_simp [hne]
    have hb2 : ((m₀ + 2 : ℕ) : ℝ) * s z q ≤
        (δ / 2) * (α * ((2 : ℝ) ^ D * η / (C_split * (q : ℝ) ^ D))) := by
      have h1 := (div_le_iff₀ (mul_pos hδ hα0)).mp hD_bound
      have h2 : ((m₀ + 2 : ℕ) : ℝ) ≤ (δ / 2) * α * (2 : ℝ) ^ D / C_split := by
        rw [le_div_iff₀ hC_pos]; linarith
      calc _ ≤ ((m₀ + 2 : ℕ) : ℝ) * (η / (q : ℝ) ^ D) := by gcongr
        _ ≤ ((δ / 2) * α * (2 : ℝ) ^ D / C_split) * (η / (q : ℝ) ^ D) := by gcongr
        _ = _ := by ring
    dsimp only [ρ₁, ρ]; rw [mul_min_of_nonneg _ _ hα0.le, mul_min_of_nonneg _ _ (by positivity)]
    exact le_min hb1 hb2
  have hO_sep : ∀ u ∈ O, ∀ v ∈ O, u ≠ v → ρ < dist u v := by
    rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ huv
    wlog hij : i.1 < j.1 generalizing i j
    · rw [dist_comm]; exact this j i (Ne.symm huv) (by
        have : i.1 ≠ j.1 := fun h ↦ huv (by rw [Fin.ext h]); omega)
    by_cases h0 : (T^[i.1] z).1 0 = (T^[j.1] z).1 0
    · obtain ⟨z₁, z₂, q₁, q₂, hq₁, hq₂, hq_sum, hz₁, hz₂, hsplit⟩ :=
        exists_periodicOrbit_split M hα0 hα1 hL_pos.le hg_lip (by omega : 2 ≤ q) hz_per
          hij j.isLt h0
      have hs1 : η / (q₁ : ℝ) ^ D < s z₁ q₁ :=
        (div_lt_iff₀ (pow_pos (Nat.cast_pos.mpr hq₁) D)).mpr
          (by linarith [hq_min q₁ hq₁ (by omega) z₁ hz₁])
      have hs2 : η / (q₂ : ℝ) ^ D < s z₂ q₂ :=
        (div_lt_iff₀ (pow_pos (Nat.cast_pos.mpr hq₂) D)).mpr
          (by linarith [hq_min q₂ hq₂ (by omega) z₂ hz₂])
      have hhalf : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b = q → 2 * a ≤ q →
          ((2 : ℝ) ^ D + 1) * (η / (q : ℝ) ^ D) ≤ η / (a : ℝ) ^ D + η / (b : ℝ) ^ D := by
        intro a b ha hb hab h2a
        have haD : (0 : ℝ) < (a : ℝ) ^ D := pow_pos (Nat.cast_pos.mpr ha) D
        have hbD : (0 : ℝ) < (b : ℝ) ^ D := pow_pos (Nat.cast_pos.mpr hb) D
        have h1 : (2 : ℝ) ^ D * (a : ℝ) ^ D ≤ (q : ℝ) ^ D := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2a) D
        have h3 : (2 : ℝ) ^ D * (η / (q : ℝ) ^ D) ≤ η / (a : ℝ) ^ D := by
          rw [mul_div_assoc', div_le_div_iff₀ hqD_pos haD]
          linarith [mul_le_mul_of_nonneg_left h1 hη.le]
        have h4 : η / (q : ℝ) ^ D ≤ η / (b : ℝ) ^ D := div_le_div_of_nonneg_left hη.le hbD
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : b ≤ q)) D)
        linarith
      have hsum_inv : ((2 : ℝ) ^ D + 1) * (η / (q : ℝ) ^ D) ≤
          η / (q₁ : ℝ) ^ D + η / (q₂ : ℝ) ^ D := by
        rcases le_or_gt (2 * q₁) q with hle | hgt
        · exact hhalf q₁ q₂ hq₁ hq₂ hq_sum hle
        · rw [add_comm (η / (q₁ : ℝ) ^ D)]; exact hhalf q₂ q₁ hq₂ hq₁ (by omega) (by omega)
      have hsp : s z₁ q₁ + s z₂ q₂ ≤ s z q + C_split * dist (T^[i.1] z) (T^[j.1] z) := hsplit
      have halg : ((2 : ℝ) ^ D + 1) * (η / (q : ℝ) ^ D) - η / (q : ℝ) ^ D =
          (2 : ℝ) ^ D * η / (q : ℝ) ^ D := by ring
      refine lt_of_le_of_lt (min_le_right _ _) ((div_lt_iff₀ (mul_pos hC_pos hqD_pos)).mpr ?_)
      linarith [(div_lt_iff₀ hqD_pos).mp (show (2 : ℝ) ^ D * η / (q : ℝ) ^ D <
        C_split * dist (T^[i.1] z) (T^[j.1] z) by linarith)]
    · have hd1 : dist (T^[i.1] z) (T^[j.1] z) = 1 := by
        rw [Subtype.dist_eq, dist_shiftMetricSpace, shiftDist_of_ne α (fun h ↦ h0 (congrFun h 0))]
        have hfd0 : PiNat.firstDiff (T^[i.1] z).1 (T^[j.1] z).1 = 0 :=
          by_contra fun hne0 ↦ h0 (PiNat.apply_eq_of_lt_firstDiff (Nat.pos_of_ne_zero hne0))
        simp [hfd0]
      rw [hd1]; exact lt_of_le_of_lt hρ_le_α hα1
  have hinf_eq : ∀ y u : Z, u ∈ O → dist y u ≤ ρ → Metric.infDist y O = dist y u := fun y u hu hle ↦
    le_antisymm (Metric.infDist_le_dist_of_mem hu) <| by
      obtain ⟨v, hv, hdv⟩ := hO_comp.exists_infDist_eq_dist hO_ne y; rw [hdv]
      rcases eq_or_ne u v with rfl | huv; · exact le_rfl
      have hsep := hO_sep u hu v hv huv
      have htri : dist u v ≤ max (dist u y) (dist y v) :=
        shiftDist_triangle_le_max hα0 hα1 u.1 y.1 v.1
      rw [dist_comm u y] at htri; rcases le_max_iff.mp htri with h1 | h2 <;> linarith
  have hstep : ∀ y u : Z, u ∈ O → dist y u ≤ ρ₁ →
      dist (T y) (T u) = α⁻¹ * dist y u ∧ Metric.infDist (T y) O = dist (T y) (T u) := by
    intro y u hu hle
    have hlt1 : shiftDist α y.1 u.1 < 1 :=
      lt_of_le_of_lt (hle.trans ((mul_le_of_le_one_left hρ_pos.le hα1.le).trans hρ_le_α)) hα1
    have h0 : y.1 0 = u.1 0 := apply_eq_of_shiftDist_lt_pow hα0 hα1
      (by simpa using hlt1 : shiftDist α y.1 u.1 < α ^ 0) le_rfl
    have hscale : dist y u = α * dist (T y) (T u) := by
      have h1 := shiftDist_prepend_eq (x := y.1) (y := u.1) (k := 1) hα0 hα1
        (fun i hi ↦ by cases i with | zero => exact h0 | succ _ => omega)
      rw [pow_one] at h1
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_shiftMetricSpace, dist_shiftMetricSpace]; exact h1
    have hTd : dist (T y) (T u) = α⁻¹ * dist y u := by
      rw [hscale, ← mul_assoc, inv_mul_cancel₀ hα0.ne', one_mul]
    have hTd_le : dist (T y) (T u) ≤ ρ := by
      rw [hTd]; calc α⁻¹ * dist y u ≤ α⁻¹ * (α * ρ) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = ρ := by field_simp [hα0.ne']
    exact ⟨hTd, hinf_eq (T y) (T u) (hO_maps u hu) hTd_le⟩
  have hshadow : ∀ (x u : Z) (m : ℕ), u ∈ O → dist x u ≤ ρ₁ →
      (∀ k < m, Metric.infDist (T^[k] x) O ≤ ρ₁) →
      ∀ k ≤ m, dist (T^[k] x) (T^[k] u) = α ^ (m - k) * Metric.infDist (T^[m] x) O := by
    intro x u m hu hxu hstay
    have hu_it : ∀ j : ℕ, T^[j] u ∈ O := fun j ↦ by
      induction j with
      | zero => exact hu
      | succ j ih => rw [Function.iterate_succ_apply']; exact hO_maps _ ih
    have hpow : ∀ k ≤ m, dist (T^[k] x) (T^[k] u) = Metric.infDist (T^[k] x) O ∧
        dist (T^[k] x) (T^[k] u) = (α⁻¹) ^ k * dist x u := fun k ↦ by
      induction k with
      | zero =>
        intro _; have h0 := hinf_eq x u hu (hxu.trans (mul_le_of_le_one_left hρ_pos.le hα1.le))
        exact ⟨h0.symm, by simp⟩
      | succ k ih =>
        intro hk; obtain ⟨heqk, hpowk⟩ := ih (by omega)
        have hst := hstep (T^[k] x) (T^[k] u) (hu_it k) (heqk.symm ▸ hstay k (by omega))
        refine ⟨by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hst.2], ?_⟩
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hst.1, hpowk, pow_succ']
        ring
    intro k hk; have h1 := (hpow m le_rfl).2; rw [(hpow m le_rfl).1] at h1
    rw [(hpow k hk).2, h1, show (α⁻¹) ^ m = (α⁻¹) ^ (m - k) * (α⁻¹) ^ k by
      rw [← pow_add, show m - k + k = m by omega], ← mul_assoc, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hα0.ne', one_pow, one_mul]
  let A₀ : ℝ := s z q / (q : ℝ); have hA₀_nn : 0 ≤ A₀ := div_nonneg (hs_nn z q) (Nat.cast_nonneg q)
  have hA₀_le : A₀ ≤ s z q := div_le_self (hs_nn z q) hq1_r
  let h_cost : Z → ℝ := fun x ↦ -g_fun x + δ * Metric.infDist x O
  have hh_nn : ∀ x : Z, 0 ≤ h_cost x := fun x ↦
    add_nonneg (neg_nonneg.mpr (hg_le x)) (mul_nonneg hδ.le Metric.infDist_nonneg)
  let B₀ : ℝ := s z q + (L / (1 - α)) * ρ₁
  have hB₀_nn : 0 ≤ B₀ := add_nonneg (hs_nn z q) (by have := sub_pos.mpr hα1; positivity)
  have hlip_tail : ∀ (x u : Z) (L_len sh : ℕ) (M_d : ℝ), 0 ≤ M_d →
      (∀ k < L_len, dist (T^[k] x) (T^[k] u) ≤ α ^ (L_len + sh - 1 - k) * M_d) →
      ∑ k ∈ Finset.range L_len, (-g_fun (T^[k] u) - (-g_fun (T^[k] x))) ≤
        (L * α ^ sh / (1 - α)) * M_d := fun x u L_len sh M_d hMd hdk ↦ by
    have h1 : ∑ k ∈ Finset.range L_len, (-g_fun (T^[k] u) - (-g_fun (T^[k] x))) ≤
        L * (∑ k ∈ Finset.range L_len, α ^ (L_len + sh - 1 - k)) * M_d := by
      calc _ ≤ ∑ k ∈ Finset.range L_len, L * (α ^ (L_len + sh - 1 - k) * M_d) :=
            Finset.sum_le_sum fun k hk ↦ by
              have hl := hg_lip.dist_le_mul (T^[k] x) (T^[k] u)
              rw [Real.coe_toNNReal L hL_pos.le, Real.dist_eq] at hl
              linarith [(abs_le.mp hl).2,
                mul_le_mul_of_nonneg_left (hdk k (Finset.mem_range.mp hk)) hL_pos.le]
        _ = _ := by
            rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hgeom : ∑ k ∈ Finset.range L_len, α ^ (L_len + sh - 1 - k) ≤ α ^ sh / (1 - α) := by
      have hfac : α * ∑ k ∈ Finset.range L_len, α ^ (L_len + sh - 1 - k) =
          α ^ sh * ∑ k ∈ Finset.range L_len, α ^ (L_len - k) := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have := Finset.mem_range.mp hk; rw [← pow_succ', ← pow_add]; congr 1; omega
      have hle := mul_le_mul_of_nonneg_left (sum_pow_sub_le hα0 hα1 L_len) (pow_nonneg hα0.le sh)
      rw [← hfac] at hle; exact le_of_mul_le_mul_left (hle.trans_eq (by ring)) hα0
    calc _ ≤ L * (α ^ sh / (1 - α)) * M_d := h1.trans (by gcongr)
      _ = (L * α ^ sh / (1 - α)) * M_d := by ring
  have hbochi : ∀ (n : ℕ) (x : Z), (n : ℝ) * A₀ - B₀ ≤ ∑ k ∈ Finset.range n, h_cost (T^[k] x) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x; rcases Nat.eq_zero_or_pos n with rfl | hn; · simp; linarith
      by_cases hx_far : ρ₁ < Metric.infDist x O
      · have h0 : A₀ ≤ h_cost x := by
          have : (1 : ℝ) * s z q ≤ ((m₀ + 2 : ℕ) : ℝ) * s z q :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ m₀ + 2)) (hs_nn z q)
          dsimp only [h_cost]
          linarith [neg_nonneg.mpr (hg_le x), mul_lt_mul_of_pos_left hx_far hδ, mul_pos hδ hρ₁_pos]
        have htail := ih (n - 1) (by omega) (T x)
        have hsplit : ∑ k ∈ Finset.range n, h_cost (T^[k] x) =
            h_cost x + ∑ k ∈ Finset.range (n - 1), h_cost (T^[k] (T x)) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ']
          simp only [Function.iterate_zero_apply, Function.iterate_succ_apply]; ring
        rw [hsplit, show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [Nat.cast_sub hn]; simp] at *
        linarith
      · push Not at hx_far
        obtain ⟨u, huO, hxu⟩ := hO_comp.exists_infDist_eq_dist hO_ne x; rw [hxu] at hx_far
        by_cases hstay : ∀ k < n, Metric.infDist (T^[k] x) O ≤ ρ₁
        · have hsh := hshadow x u (n - 1) huO hx_far (fun k hk ↦ hstay k (by omega))
          have hlip := hlip_tail x u n 0 ρ₁ hρ₁_pos.le fun k hk ↦ by
            rw [hsh k (by omega), add_zero]
            exact mul_le_mul_of_nonneg_left (hstay (n - 1) (by omega)) (pow_nonneg hα0.le _)
          rw [pow_zero, mul_one, Finset.sum_sub_distrib] at hlip
          have hge_g : ∑ k ∈ Finset.range n, (-g_fun (T^[k] x)) ≤
              ∑ k ∈ Finset.range n, h_cost (T^[k] x) := Finset.sum_le_sum fun k _ ↦ by
            dsimp only [h_cost]; have := Metric.infDist_nonneg (x := T^[k] x) (s := O); nlinarith
          linarith [orbit_sum_lower_bound hq1 hz_per (fun y ↦ neg_nonneg.mpr (hg_le y)) huO n]
        · push Not at hstay
          let t : ℕ := Nat.find hstay; obtain ⟨htn, ht_far⟩ := Nat.find_spec hstay
          have ht_stay : ∀ k < t, Metric.infDist (T^[k] x) O ≤ ρ₁ := fun k hk ↦
            not_lt.mp fun hlt ↦ Nat.find_min hstay hk ⟨by omega, hlt⟩
          have hblock : ((t + 1 : ℕ) : ℝ) * A₀ ≤ ∑ k ∈ Finset.range (t + 1), h_cost (T^[k] x) := by
            by_cases htm : t < m₀
            · have hsingle := Finset.single_le_sum (fun k _ ↦ hh_nn (T^[k] x))
                (Finset.mem_range.mpr (Nat.lt_succ_self t))
              have h1 : ((t + 1 : ℕ) : ℝ) * A₀ ≤ ((m₀ + 2 : ℕ) : ℝ) * s z q :=
                (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : t + 1 ≤ m₀ + 2))
                  hA₀_nn).trans (mul_le_mul_of_nonneg_left hA₀_le (by positivity))
              have h2 : δ * ρ₁ < h_cost (T^[t] x) := by
                dsimp only [h_cost]
                linarith [neg_nonneg.mpr (hg_le (T^[t] x)), mul_lt_mul_of_pos_left ht_far hδ]
              linarith [mul_pos hδ hρ₁_pos]
            · push Not at htm; let dt := Metric.infDist (T^[t] x) O
              have hsh := hshadow x u t huO hx_far ht_stay
              have hlip := (hlip_tail x u (t - m₀) (m₀ + 1) dt Metric.infDist_nonneg fun k hk ↦ by
                rw [hsh k (by omega), show t - m₀ + (m₀ + 1) - 1 - k = t - k by omega]).trans <| by
                have hαm : L * α ^ (m₀ + 1) / (1 - α) ≤ L * α ^ m₀ / (1 - α) :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                    (pow_le_pow_of_le_one hα0.le hα1.le (Nat.le_succ m₀)) hL_pos.le)
                    (sub_pos.mpr hα1).le
                exact mul_le_mul_of_nonneg_right (hαm.trans hm₀_bound) Metric.infDist_nonneg
              rw [Finset.sum_sub_distrib] at hlip
              have hsplit_t : (∑ k ∈ Finset.range (t - m₀), (-g_fun (T^[k] x))) + δ * dt ≤
                  ∑ k ∈ Finset.range (t + 1), h_cost (T^[k] x) := by
                have h1 : ∑ k ∈ Finset.range (t - m₀), (-g_fun (T^[k] x)) ≤
                    ∑ k ∈ Finset.range t, h_cost (T^[k] x) :=
                  (Finset.sum_le_sum fun k _ ↦ by
                    dsimp only [h_cost]; have := Metric.infDist_nonneg (x := T^[k] x) (s := O)
                    nlinarith).trans (Finset.sum_le_sum_of_subset_of_nonneg
                      (Finset.range_mono (by omega)) fun _ _ _ ↦ hh_nn _)
                rw [Finset.sum_range_succ]; dsimp only [h_cost, dt] at *
                linarith [neg_nonneg.mpr (hg_le (T^[t] x))]
              have horb_e := orbit_sum_lower_bound hq1 hz_per
                (fun y ↦ neg_nonneg.mpr (hg_le y)) huO (t - m₀)
              have hstep_alg : ((t + 1 : ℕ) : ℝ) * A₀ - ((t - m₀ : ℕ) : ℝ) * A₀ =
                  ((m₀ + 1 : ℕ) : ℝ) * A₀ := by
                rw [← sub_mul, Nat.cast_sub htm]; push_cast; ring
              have hloss : ((m₀ + 1 : ℕ) : ℝ) * A₀ + s z q ≤ ((m₀ + 2 : ℕ) : ℝ) * s z q := by
                have := mul_le_mul_of_nonneg_left hA₀_le
                  (show (0 : ℝ) ≤ ((m₀ + 1 : ℕ) : ℝ) by positivity)
                push_cast at this ⊢; linarith
              linarith [mul_le_mul_of_nonneg_left ht_far.le (show (0 : ℝ) ≤ δ / 2 by positivity)]
          have htail := ih (n - (t + 1)) (by omega) (T^[t + 1] x)
          have hsum_add : ∑ k ∈ Finset.range n, h_cost (T^[k] x) =
              (∑ k ∈ Finset.range (t + 1), h_cost (T^[k] x)) +
                ∑ k ∈ Finset.range (n - (t + 1)), h_cost (T^[k] (T^[t + 1] x)) := by
            conv_lhs => rw [show n = (t + 1) + (n - (t + 1)) by omega, Finset.sum_range_add]
            congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
              rw [← Function.iterate_add_apply, add_comm]
          have hcast_n : ((t + 1 : ℕ) : ℝ) * A₀ + ((n - (t + 1) : ℕ) : ℝ) * A₀ = (n : ℝ) * A₀ := by
            rw [← add_mul]; congr 1; exact_mod_cast Nat.add_sub_of_le (show t + 1 ≤ n by omega)
          rw [hsum_add]; linarith
  let d_O : TauCeti.HolderSpace 1 Z ℝ := infDistHolder O
  let f' : TauCeti.HolderSpace 1 Z ℝ := f - δ • d_O
  have hnorm : ‖f' - f‖ < ε := by
    rw [show f' - f = -(δ • d_O) by simp [f'], norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    have := norm_infDistHolder_le_two hO_ne fun x y ↦ shiftDist_le_one hα0.le hα1.le x.1 y.1
    dsimp only [δ]; nlinarith
  refine ⟨f', z, q, hq1, hnorm, hz_per, fun μ hμ ↦ ?_⟩
  have hh_cont : Continuous h_cost :=
    hg_lip.continuous.neg.add (continuous_const.mul (Metric.continuous_infDist_pt O))
  have hμ_h : A₀ ≤ ∫ x, h_cost x ∂(μ : Measure Z) := by
    refine le_of_forall_pos_le_add fun γ hγ ↦ ?_; obtain ⟨N, hN⟩ := exists_nat_gt (B₀ / γ)
    let n : ℕ := max N 1; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_max_right N 1)
    have hint_k : ∀ k : ℕ, Integrable (fun x ↦ h_cost (T^[k] x)) (μ : Measure Z) := fun k ↦
      integrable_of_cont (hh_cont.comp (hT_cont.iterate k)) _
    have hsum_int : ∫ x, (∑ k ∈ Finset.range n, h_cost (T^[k] x)) ∂(μ : Measure Z) =
        (n : ℝ) * ∫ x, h_cost x ∂(μ : Measure Z) := by
      rw [integral_finsetSum (Finset.range n) (fun k _ ↦ hint_k k),
        Finset.sum_congr rfl fun k _ ↦ integral_comp_inv (hμ.iterate k) hh_cont,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hmono := integral_mono (integrable_const ((n : ℝ) * A₀ - B₀))
      (integrable_finsetSum (Finset.range n) fun k _ ↦ hint_k k) (hbochi n)
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul, hsum_int] at hmono
    have hBn : B₀ / (n : ℝ) ≤ γ := (div_le_iff₀ hn_pos).mpr <| by
      linarith [(div_lt_iff₀ hγ).mp (lt_of_lt_of_le hN (Nat.cast_le.mpr (le_max_left N 1)))]
    have hdiv : ((n : ℝ) * A₀ - B₀) / (n : ℝ) ≤ ∫ x, h_cost x ∂(μ : Measure Z) :=
      (div_le_iff₀ hn_pos).mpr (by linarith)
    have hdiv_eq : ((n : ℝ) * A₀ - B₀) / (n : ℝ) = A₀ - B₀ / (n : ℝ) := by field_simp [hn_pos.ne']
    linarith
  have hrel : ∀ ν ∈ Dynamics.invariantProbMeasures T,
      ∫ x, f' x ∂(ν : Measure Z) = β - ∫ x, h_cost x ∂(ν : Measure Z) := fun ν hν ↦ by
    have hid : Integrable (fun x ↦ δ * Metric.infDist x O) (ν : Measure Z) :=
      integrable_of_cont (continuous_const.mul (Metric.continuous_infDist_pt O)) _
    have hf'_eq : ∫ x, f' x ∂(ν : Measure Z) =
        ∫ x, f x ∂(ν : Measure Z) - ∫ x, δ * Metric.infDist x O ∂(ν : Measure Z) := by
      simp_rw [show ∀ x : Z, f' x = f x - δ * Metric.infDist x O from
        fun x ↦ by simp [f', d_O, infDistHolder_apply]]
      exact integral_sub (integrable_of_cont f.continuous _) hid
    have hh_eq : ∫ x, h_cost x ∂(ν : Measure Z) =
        -(∫ x, g_fun x ∂(ν : Measure Z)) + ∫ x, δ * Metric.infDist x O ∂(ν : Measure Z) := by
      have hg_neg : Integrable (fun x ↦ -g_fun x) (ν : Measure Z) :=
        integrable_of_cont hg_lip.continuous.neg _
      dsimp only [h_cost]; rw [integral_add hg_neg hid, integral_neg]
    have hg_eq : ∫ x, g_fun x ∂(ν : Measure Z) = ∫ x, f x ∂(ν : Measure Z) - β :=
      integral_coboundary_sub hT_cont hν f.continuous w.continuous β
    linarith
  have hμO_h : ∫ x, h_cost x ∂(periodicProbMeasure T z q hq1 : Measure Z) = A₀ := by
    rw [integral_periodicProbMeasure hq1]
    have h0 : ∀ r ∈ Finset.range q, h_cost (T^[r] z) = -g_fun (T^[r] z) := fun r hr ↦ by
      simp [h_cost, Metric.infDist_zero_of_mem (x := T^[r] z) (s := O)
        ⟨⟨r, Finset.mem_range.mp hr⟩, mem_univ _, rfl⟩]
    rw [Finset.sum_congr rfl h0]; dsimp only [A₀, s]; ring
  have hper_inv := periodicProbMeasure_mem_invariantProbMeasures hT_cont.measurable hq1 hz_per
  rw [hrel μ hμ, hrel _ hper_inv, hμO_h]; linarith

/-- **Lipschitz locking lemma**: if `f'` is maximized by a periodic measure `μ_O` on
`Z = oneSidedMarkovShift M`, then for every `δ > 0`, `f' - δ • infDist(·, O)` has an open ball in
`TauCeti.HolderSpace 1 Z ℝ` on which every observable is uniquely maximized by `μ_O`. -/
theorem exists_locking_ball [Finite A] (M : Matrix A A ℕ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    [MeasurableSpace (oneSidedMarkovShift M)] [BorelSpace (oneSidedMarkovShift M)] :
    let _ : MetricSpace (ℕ → A) := shiftMetricSpace A hα0 hα1
    let Z : Subshift A ℕ := oneSidedMarkovShift M
    let T : Z → Z := Z.restrictShift 1
    ∀ (f' : TauCeti.HolderSpace 1 Z ℝ) (z : Z) (q : ℕ) (hq : 1 ≤ q),
      Function.IsPeriodicPt T q z →
      (∀ μ ∈ Dynamics.invariantProbMeasures T,
        ∫ x, f' x ∂(μ : Measure Z) ≤ ∫ x, f' x ∂(periodicProbMeasure T z q hq : Measure Z)) →
      ∀ {δ : ℝ}, 0 < δ →
        ∃ (f'' : TauCeti.HolderSpace 1 Z ℝ) (r : ℝ), 0 < r ∧ ‖f'' - f'‖ ≤ 2 * δ ∧
          ∀ φ : TauCeti.HolderSpace 1 Z ℝ, ‖φ - f''‖ < r →
            ∀ μ ∈ Dynamics.invariantProbMeasures T,
              (∀ ν ∈ Dynamics.invariantProbMeasures T,
                ∫ x, φ x ∂(ν : Measure Z) ≤ ∫ x, φ x ∂(μ : Measure Z)) ↔
              μ = periodicProbMeasure T z q hq := by
  classical
  intro _ Z T f' z q hq hper hmax δ hδ
  have hT_cont : Continuous T := Z.continuous_restrictShift 1
  let L_T : ℝ≥0 := ⟨α⁻¹, inv_nonneg.mpr hα0.le⟩
  have hT_lip : LipschitzWith L_T T :=
    LipschitzWith.of_dist_le_mul fun x y ↦ shiftDist_shift_one_le hα0 hα1 x.1 y.1
  let μ_O := periodicProbMeasure T z q hq
  have hμO_inv := periodicProbMeasure_mem_invariantProbMeasures hT_cont.measurable hq hper
  let O : Set Z := (fun i : Fin q ↦ T^[i.1] z) '' univ
  have hO_ne : O.Nonempty := ⟨z, ⟨⟨0, hq⟩, mem_univ _, rfl⟩⟩
  have hO_comp : IsCompact O := (finite_univ.image _).isCompact
  let β' : ℝ := ∫ x, f' x ∂(μ_O : Measure Z); let p := Function.minimalPeriod T z
  obtain ⟨hp_pos, hp_per, -, hmod, hinj⟩ := minimalPeriod_orbit_facts hq hper
  have hμO_eq_p : μ_O = periodicProbMeasure T z p hp_pos :=
    eq_periodicProbMeasure_of_measure_orbit_compl_eq_zero hT_cont.measurable hp_pos hp_per
      hμO_inv <| by
      rw [coe_periodicProbMeasure]
      simp only [smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]
      rw [Finset.sum_eq_zero fun i _ ↦ by
        rw [Measure.dirac_apply' _ ((finite_univ.image _).isClosed.measurableSet.compl),
          indicator_of_notMem]
        simp only [mem_compl_iff, not_not, mem_image, mem_univ, true_and]
        exact ⟨⟨i % p, Nat.mod_lt _ hp_pos⟩, (hmod i).symm⟩, mul_zero]
  let pairs := ((Finset.range p).product (Finset.range p)).filter (fun ab ↦ ab.1 ≠ ab.2)
  let r_O : ℝ := if h : pairs.Nonempty then
    pairs.inf' h (fun ab ↦ dist (T^[ab.1] z) (T^[ab.2] z)) else 1
  have hrO_pos : 0 < r_O := by
    dsimp only [r_O]; split_ifs with h
    · rw [Finset.lt_inf'_iff]; rintro ⟨a, b⟩ hab
      obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hab; obtain ⟨ha, hb⟩ := Finset.mem_product.mp hmem
      exact dist_pos.mpr fun heq ↦
        hne (hinj a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) heq)
    · exact zero_lt_one
  have hrO_le : ∀ r₁ r₂ : ℕ, r₁ < p → r₂ < p → r₁ ≠ r₂ → r_O ≤ dist (T^[r₁] z) (T^[r₂] z) :=
    fun r₁ r₂ hr₁ hr₂ hne ↦ by
      have hmem : (r₁, r₂) ∈ pairs := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hr₁, Finset.mem_range.mpr hr₂⟩, hne⟩
      dsimp only [r_O]; rw [dite_eq_left ⟨(r₁, r₂), hmem⟩]
      exact Finset.inf'_le (fun ab ↦ dist (T^[ab.1] z) (T^[ab.2] z)) hmem
  let C_O : ℝ := 1 + (4 * (p : ℝ) / r_O) * (1 + α⁻¹); have hCO_pos : 0 < C_O := by positivity
  let d_O : TauCeti.HolderSpace 1 Z ℝ := infDistHolder O
  let f'' : TauCeti.HolderSpace 1 Z ℝ := f' - δ • d_O
  have hnorm_f'' : ‖f'' - f'‖ ≤ 2 * δ := by
    rw [show f'' - f' = -(δ • d_O) by simp [f''], norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos hδ]
    have := norm_infDistHolder_le_two hO_ne fun x y ↦ shiftDist_le_one hα0.le hα1.le x.1 y.1
    nlinarith
  refine ⟨f'', δ / (2 * C_O), by positivity, hnorm_f'', fun φ hφ μ hμ ↦ ?_⟩
  let ψ : TauCeti.HolderSpace 1 Z ℝ := φ - f''
  let c_ψ : ℝ := ∫ x, ψ x ∂(μ_O : Measure Z); let ψ₀ : Z → ℝ := fun x ↦ ψ x - c_ψ
  have hψ₀_sum : ∑ j ∈ Finset.range p, ψ₀ (T^[j] z) = 0 := by
    have hint_c : ∫ x, ψ x ∂(periodicProbMeasure T z p hp_pos : Measure Z) = c_ψ := by
      rw [← hμO_eq_p]
    rw [integral_periodicProbMeasure hp_pos] at hint_c
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [ψ₀, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hmul : ∑ j ∈ Finset.range p, ψ (T^[j] z) = (p : ℝ) * c_ψ := by
      rw [← hint_c]; dsimp only [p] at hp_ne ⊢; field_simp [hp_ne]
    linarith
  have hψ₀_abs : ∀ x : Z, |ψ₀ x| ≤ 2 * ‖ψ‖ := fun x ↦ by
    have hc : |c_ψ| ≤ ‖ψ‖ := (abs_integral_le_integral_abs).trans <|
      (integral_mono (integrable_of_cont ψ.continuous.abs _) (integrable_const _) fun y ↦ by
        simpa using ψ.norm_apply_le y).trans (by simp)
    have := abs_sub (ψ x) c_ψ; have := ψ.norm_apply_le x; rw [Real.norm_eq_abs] at this; linarith
  let v_idx : ℕ → ℝ := fun r ↦ ∑ j ∈ Finset.range r, ψ₀ (T^[j] z)
  have hv_abs : ∀ r < p, |v_idx r| ≤ (p : ℝ) * (2 * ‖ψ‖) := fun r hr ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun j _ ↦ hψ₀_abs _).trans <| by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr.le) (by positivity)
  let K_v : ℝ := (4 * (p : ℝ) / r_O) * ‖ψ‖; have hKv_nn : 0 ≤ K_v := by positivity
  have hp_ne_fin : (Finset.range p).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  let V : Z → ℝ := fun x ↦ (Finset.range p).inf' hp_ne_fin fun r ↦ v_idx r + K_v * dist x (T^[r] z)
  have hV_lip : LipschitzWith K_v.toNNReal V := LipschitzWith.of_dist_le_mul fun x y ↦ by
    have hle : ∀ a b : Z, V a - V b ≤ K_v * dist a b := fun a b ↦ by
      obtain ⟨r, hr, hr_eq⟩ := Finset.exists_mem_eq_inf' hp_ne_fin
        (fun s ↦ v_idx s + K_v * dist b (T^[s] z))
      have h1 : V a ≤ v_idx r + K_v * dist a (T^[r] z) := Finset.inf'_le _ hr
      have htri := mul_le_mul_of_nonneg_left (dist_triangle a b (T^[r] z)) hKv_nn
      change V a - (Finset.range p).inf' hp_ne_fin _ ≤ _; rw [hr_eq]; linarith
    rw [Real.coe_toNNReal K_v hKv_nn, Real.dist_eq, abs_le]
    exact ⟨by have := hle y x; rw [dist_comm] at this; linarith, hle x y⟩
  have hV_on : ∀ r < p, V (T^[r] z) = v_idx r := fun r hr ↦ le_antisymm
    ((Finset.inf'_le (fun s ↦ v_idx s + K_v * dist (T^[r] z) (T^[s] z))
      (Finset.mem_range.mpr hr)).trans_eq (by simp))
    (Finset.le_inf' hp_ne_fin _ fun s hs ↦ by
      have hsp := Finset.mem_range.mp hs; rcases eq_or_ne r s with rfl | hrs; · simp
      have hdiff : v_idx r - v_idx s ≤ 4 * (p : ℝ) * ‖ψ‖ := by
        linarith [(le_abs_self _).trans (abs_sub (v_idx r) (v_idx s)), hv_abs r hr, hv_abs s hsp]
      have hKv_sep : 4 * (p : ℝ) * ‖ψ‖ ≤ K_v * dist (T^[r] z) (T^[s] z) := by
        calc 4 * (p : ℝ) * ‖ψ‖ = K_v * r_O := by dsimp only [K_v]; field_simp [hrO_pos.ne']
          _ ≤ K_v * dist (T^[r] z) (T^[s] z) :=
              mul_le_mul_of_nonneg_left (hrO_le r s hr hsp hrs) hKv_nn
      linarith)
  let h_ψ : Z → ℝ := fun x ↦ ψ x - c_ψ + V x - V (T x)
  have hh_ψ_zero : ∀ u ∈ O, h_ψ u = 0 := by
    rintro _ ⟨i, -, rfl⟩; let r := i.1 % p; have hr : r < p := Nat.mod_lt _ hp_pos
    have hV1 : V (T^[i.1] z) = v_idx r := by rw [hmod i.1]; exact hV_on r hr
    by_cases hlt : r + 1 < p
    · have hV2 : V (T (T^[i.1] z)) = v_idx (r + 1) := by
        rw [hmod i.1, ← Function.iterate_succ_apply' T]; exact hV_on (r + 1) hlt
      dsimp only [h_ψ]; rw [hV1, hV2, hmod i.1]; dsimp only [v_idx]; rw [Finset.sum_range_succ]
      dsimp only [ψ₀]; ring
    · have heq : r + 1 = p := by omega
      have hV2 : V (T (T^[i.1] z)) = v_idx 0 := by
        rw [hmod i.1, ← Function.iterate_succ_apply' T, Nat.succ_eq_add_one, heq, hp_per.eq]
        simpa [Function.iterate_zero_apply] using hV_on 0 hp_pos
      dsimp only [h_ψ]; rw [hV1, hV2, hmod i.1]
      have hsum' : v_idx r + ψ₀ (T^[r] z) = 0 := by
        dsimp only [v_idx]; rw [← Finset.sum_range_succ, heq]; exact hψ₀_sum
      simp only [v_idx, Finset.range_zero, Finset.sum_empty] at hsum' ⊢
      dsimp only [ψ₀] at hsum'; linarith
  have hh_ψ_le : ∀ x : Z, h_ψ x ≤ C_O * ‖ψ‖ * Metric.infDist x O := fun x ↦ by
    obtain ⟨u, huO, hxu⟩ := hO_comp.exists_infDist_eq_dist hO_ne x
    have hψ_lip := (holderWith_one.mp ψ.holderWith_nnnorm).dist_le_mul x u
    have hV1_lip := hV_lip.dist_le_mul x u; have hV2_lip := (hV_lip.comp hT_lip).dist_le_mul x u
    rw [Real.dist_eq, coe_nnNorm] at hψ_lip
    rw [Real.dist_eq, Real.coe_toNNReal K_v hKv_nn] at hV1_lip
    rw [Real.dist_eq, NNReal.coe_mul, Real.coe_toNNReal K_v hKv_nn] at hV2_lip
    change |V (T x) - V (T u)| ≤ K_v * α⁻¹ * dist x u at hV2_lip
    have hsub : h_ψ x = (ψ x - ψ u) + (V x - V u) - (V (T x) - V (T u)) := by
      have := hh_ψ_zero u huO; dsimp only [h_ψ] at this ⊢; linarith
    rw [hsub, hxu]
    have hCO_mul : ‖ψ‖ * dist x u + K_v * dist x u + K_v * α⁻¹ * dist x u =
        C_O * ‖ψ‖ * dist x u := by dsimp only [C_O, K_v]; ring
    linarith [(le_abs_self (ψ x - ψ u)).trans hψ_lip, (le_abs_self (V x - V u)).trans hV1_lip,
      (neg_le_abs (V (T x) - V (T u))).trans hV2_lip]
  have hkey : ∀ ν ∈ Dynamics.invariantProbMeasures T,
      ∫ x, φ x ∂(ν : Measure Z) - ∫ x, φ x ∂(μ_O : Measure Z) ≤
        -(δ / 2) * ∫ x, Metric.infDist x O ∂(ν : Measure Z) := fun ν hν ↦ by
    have hφ_int : ∀ ρ : ProbabilityMeasure Z, ∫ x, φ x ∂(ρ : Measure Z) =
        ∫ x, f' x ∂(ρ : Measure Z) - δ * ∫ x, Metric.infDist x O ∂(ρ : Measure Z) +
          ∫ x, ψ x ∂(ρ : Measure Z) := fun ρ ↦ by
      have hid : Integrable (fun x ↦ δ * Metric.infDist x O) (ρ : Measure Z) :=
        integrable_of_cont (continuous_const.mul (Metric.continuous_infDist_pt O)) _
      have hfd : Integrable (fun x ↦ f' x - δ * Metric.infDist x O) (ρ : Measure Z) :=
        (integrable_of_cont f'.continuous _).sub hid
      simp_rw [show ∀ x : Z, φ x = (f' x - δ * Metric.infDist x O) + ψ x from fun x ↦ by
        have : ψ x = φ x - (f' x - δ * Metric.infDist x O) := by
          simp [ψ, f'', d_O, infDistHolder_apply]
        linarith]
      rw [integral_add hfd (integrable_of_cont ψ.continuous _),
        integral_sub (integrable_of_cont f'.continuous _) hid, integral_const_mul]
    have hd_O0 : ∫ x, Metric.infDist x O ∂(μ_O : Measure Z) = 0 := by
      rw [integral_periodicProbMeasure hq, Finset.sum_eq_zero fun i hi ↦
        Metric.infDist_zero_of_mem (x := T^[i] z) (s := O)
          ⟨⟨i, Finset.mem_range.mp hi⟩, mem_univ _, rfl⟩, mul_zero]
    have hψ_diff : ∫ x, ψ x ∂(ν : Measure Z) - c_ψ ≤
        C_O * ‖ψ‖ * ∫ x, Metric.infDist x O ∂(ν : Measure Z) := by
      have h1 := integral_coboundary_sub hT_cont hν ψ.continuous hV_lip.continuous c_ψ
      have hlhs_int : Integrable h_ψ (ν : Measure Z) := integrable_of_cont
        (((ψ.continuous.sub continuous_const).add hV_lip.continuous).sub
          (hV_lip.continuous.comp hT_cont)) _
      have hrhs_int : Integrable (fun x ↦ C_O * ‖ψ‖ * Metric.infDist x O) (ν : Measure Z) :=
        integrable_of_cont (continuous_const.mul (Metric.continuous_infDist_pt O)) _
      have h2 := integral_mono hlhs_int hrhs_int hh_ψ_le
      rw [integral_const_mul] at h2; linarith
    have hgap : C_O * ‖ψ‖ ≤ δ / 2 := by
      have := (lt_div_iff₀ (mul_pos zero_lt_two hCO_pos)).mp hφ; linarith
    have hd_nn : 0 ≤ ∫ x, Metric.infDist x O ∂(ν : Measure Z) :=
      integral_nonneg fun _ ↦ Metric.infDist_nonneg
    have hmul := mul_le_mul_of_nonneg_right hgap hd_nn
    have hf'_le : ∫ x, f' x ∂(ν : Measure Z) ≤ β' := hmax ν hν
    rw [hφ_int ν, hφ_int μ_O, hd_O0]; dsimp only [β', c_ψ] at *; linarith
  constructor
  · intro hμ_max
    have hle := hkey μ hμ; have hge := hμ_max μ_O hμO_inv
    have hd_nn : 0 ≤ ∫ x, Metric.infDist x O ∂(μ : Measure Z) :=
      integral_nonneg fun _ ↦ Metric.infDist_nonneg
    have hd0 : ∫ x, Metric.infDist x O ∂(μ : Measure Z) = 0 := by nlinarith
    have hae : (fun x ↦ Metric.infDist x O) =ᵐ[(μ : Measure Z)] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ Metric.infDist_nonneg)
        (integrable_of_cont (Metric.continuous_infDist_pt O) _)).mp hd0
    have hsupp : (μ : Measure Z) Oᶜ = 0 := measure_mono_null (fun x hx ↦ by
      simp only [mem_compl_iff, mem_ofPred_eq, Pi.zero_apply] at hx ⊢
      exact mt (hO_comp.isClosed.mem_iff_infDist_zero hO_ne).mpr hx) hae
    exact eq_periodicProbMeasure_of_measure_orbit_compl_eq_zero hT_cont.measurable hq hper hμ hsupp
  · rintro rfl ν hν
    have := hkey ν hν
    have : 0 ≤ ∫ x, Metric.infDist x O ∂(ν : Measure Z) :=
      integral_nonneg fun _ ↦ Metric.infDist_nonneg
    nlinarith

/-- **Typical Periodic Optimization (TPO) for one-sided topological Markov shifts**: on any nonempty
`Z = oneSidedMarkovShift M` equipped with `shiftMetricSpace A hα0 hα1`, there exists an open dense
subset `P ⊆ TauCeti.HolderSpace 1 Z ℝ` such that every `f ∈ P` has a unique maximizing measure
in `Dynamics.invariantProbMeasures (Z.restrictShift 1)`, and this measure is periodic. -/
theorem exists_open_dense_periodicOpt_oneSidedMarkovShift [Finite A] (M : Matrix A A ℕ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    [Nonempty (oneSidedMarkovShift M)]
    [MeasurableSpace (oneSidedMarkovShift M)] [BorelSpace (oneSidedMarkovShift M)] :
    let _ : MetricSpace (ℕ → A) := shiftMetricSpace A hα0 hα1
    let Z : Subshift A ℕ := oneSidedMarkovShift M
    ∃ P : Set (TauCeti.HolderSpace 1 Z ℝ), IsOpen P ∧ Dense P ∧
      ∀ f ∈ P, HasUniquePeriodicMaximizer (Z.restrictShift 1) f := by
  intro _ Z
  let S : Set (TauCeti.HolderSpace 1 Z ℝ) := {f | HasUniquePeriodicMaximizer (Z.restrictShift 1) f}
  refine ⟨interior S, isOpen_interior, Metric.dense_iff.mpr fun f ε hε ↦ ?_,
    fun f hf ↦ interior_subset hf⟩
  obtain ⟨f', z, q, hq, hnorm1, hper, hmax⟩ :=
    exists_perturbed_periodic_maximizer M hα0 hα1 f (half_pos hε)
  obtain ⟨f'', r, hr, hnorm2, hball⟩ :=
    exists_locking_ball M hα0 hα1 f' z q hq hper hmax (show 0 < ε / 5 by positivity)
  have hf''_int : f'' ∈ interior S := mem_interior.mpr
    ⟨Metric.ball f'' r, fun φ hφ ↦ ⟨z, q, hq, hper, hball φ (by simpa [dist_eq_norm] using hφ)⟩,
      Metric.isOpen_ball, Metric.mem_ball_self hr⟩
  refine ⟨f'', ?_, hf''_int⟩; rw [Metric.mem_ball, dist_eq_norm]
  calc ‖f'' - f‖ = ‖(f'' - f') + (f' - f)‖ := by congr 1; abel
    _ ≤ ‖f'' - f'‖ + ‖f' - f‖ := norm_add_le _ _
    _ < ε := by linarith

end SplittingAndBochi

/-! ### 5. Bi-Lipschitz Higher-Block Transfer to General One-Sided SFTs and Witness -/

section SFTTransferAndWitness
variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]

/-- `higherBlockProj hN` is `1`-Lipschitz in `shiftMetricSpace`. -/
theorem lipschitzWith_higherBlockProj {N : ℕ} (hN : 0 < N) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let _ : MetricSpace (ℕ → A) := shiftMetricSpace A hα0 hα1
    let _ : MetricSpace (ℕ → (Fin N → A)) := shiftMetricSpace (Fin N → A) hα0 hα1
    LipschitzWith 1 (higherBlockProj (A := A) hN) := by
  intro _ _; refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_shiftMetricSpace, dist_shiftMetricSpace]
  rcases eq_or_ne w₁ w₂ with rfl | hne; · simp
  rw [shiftDist_of_ne α hne, shiftDist_le_pow_iff hα0 hα1]
  exact fun i hi ↦ congrFun (PiNat.apply_eq_of_lt_firstDiff hi) ⟨0, hN⟩

/-- `higherBlockMap N` is `(α ^ (N - 1))⁻¹`-Lipschitz in `shiftMetricSpace` for `0 < N`. -/
theorem lipschitzWith_higherBlockMap {N : ℕ} (hN : 0 < N) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let _ : MetricSpace (ℕ → A) := shiftMetricSpace A hα0 hα1
    let _ : MetricSpace (ℕ → (Fin N → A)) := shiftMetricSpace (Fin N → A) hα0 hα1
    LipschitzWith ⟨(α ^ (N - 1))⁻¹, inv_nonneg.mpr (pow_nonneg hα0.le _)⟩
      (higherBlockMap (A := A) N) := by
  intro _ _; refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_shiftMetricSpace, dist_shiftMetricSpace]
  rcases eq_or_ne x y with rfl | hne; · simp
  rw [shiftDist_of_ne α hne]; let m := PiNat.firstDiff x y
  change shiftDist α (higherBlockMap N x) (higherBlockMap N y) ≤ (α ^ (N - 1))⁻¹ * α ^ m
  by_cases hlt : m < N
  · calc shiftDist α (higherBlockMap N x) (higherBlockMap N y)
        ≤ 1 := shiftDist_le_one hα0.le hα1.le _ _
      _ = (α ^ (N - 1))⁻¹ * α ^ (N - 1) := (inv_mul_cancel₀ (pow_ne_zero _ hα0.ne')).symm
      _ ≤ (α ^ (N - 1))⁻¹ * α ^ m := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hα0.le hα1.le (by omega)) (inv_nonneg.mpr (pow_nonneg hα0.le _))
  · have hle : shiftDist α (higherBlockMap N x) (higherBlockMap N y) ≤ α ^ (m - (N - 1)) := by
      rw [shiftDist_le_pow_iff hα0 hα1]; intro n hn; ext i
      exact PiNat.apply_eq_of_lt_firstDiff (by have := i.isLt; omega : n + i.1 < m)
    have heq : (α ^ (N - 1))⁻¹ * α ^ m = α ^ (m - (N - 1)) := by
      conv_lhs => rw [show m = (N - 1) + (m - (N - 1)) by omega]
      rw [pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hα0.ne'), one_mul]
    linarith

/-- **Contreras's (2016) / HLMXZ (2019) / Bochi (2019) Typical Periodic Optimization Theorem for
one-sided shifts of finite type**: for any finite inhabited discrete alphabet `A`, `0 < α < 1`, and
nonempty one-sided SFT `Z : Subshift A ℕ` equipped with `shiftMetricSpace A hα0 hα1`, there exists
an open dense subset `P ⊆ TauCeti.HolderSpace 1 Z ℝ` such that every `f ∈ P` has a unique maximizing
measure in `Dynamics.invariantProbMeasures (Z.restrictShift 1)`, and this measure is periodic. -/
theorem exists_open_dense_periodicOpt_of_isOfFiniteType [Finite A] [Inhabited A]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (Z : Subshift A ℕ) [Nonempty Z] (hZ : Z.IsOfFiniteType)
    [MeasurableSpace Z] [BorelSpace Z] :
    let _ : MetricSpace (ℕ → A) := shiftMetricSpace A hα0 hα1
    ∃ P : Set (TauCeti.HolderSpace 1 Z ℝ), IsOpen P ∧ Dense P ∧
      ∀ f ∈ P, HasUniquePeriodicMaximizer (Z.restrictShift 1) f := by
  intro _; let T : Z → Z := Z.restrictShift 1
  obtain ⟨W, F, hFW, hZF⟩ := hZ.exists_hasWindow
  let N : ℕ := W.sup id + 1; have hN : 0 < N := Nat.succ_pos _
  have hF_range : ∀ p ∈ F, p.support ⊆ Finset.range (N + 1) := fun p hp h hh ↦
    Finset.mem_range.mpr (by
      have := Finset.le_sup (f := id) (hFW p hp hh); dsimp only [N, id_eq] at *; omega)
  let M : Matrix (Fin N → A) (Fin N → A) ℕ := sftMarkovMatrix hN F
  let Y : Subshift (Fin N → A) ℕ := oneSidedMarkovShift M
  have heq_sub : Z.higherBlock hN = Y := by
    rw [hZF]; exact higherBlock_ofForbidden_eq_oneSidedMarkovShift hN hF_range
  let e : Z ≃ₜ Y := (Z.higherBlockHomeomorph hN).trans
    (Homeomorph.setCongr (congrArg SetLike.coe heq_sub))
  let T_Y : Y → Y := Y.restrictShift 1
  have he_comm : ∀ x : Z, e (T x) = T_Y (e x) := fun x ↦
    Subtype.ext (higherBlockMap_shift N 1 x.1)
  have he_symm_comm : ∀ y : Y, e.symm (T_Y y) = T (e.symm y) := fun y ↦
    e.injective (by rw [e.apply_symm_apply, he_comm, e.apply_symm_apply])
  let _ : MetricSpace (ℕ → (Fin N → A)) := shiftMetricSpace (Fin N → A) hα0 hα1
  let _ : Nonempty Y := ⟨e (Classical.arbitrary Z)⟩
  let _ : MeasurableSpace Y := borel Y; have _ : BorelSpace Y := ⟨rfl⟩
  let L_e : ℝ≥0 := ⟨(α ^ (N - 1))⁻¹, inv_nonneg.mpr (pow_nonneg hα0.le _)⟩
  have he_lip : LipschitzWith L_e e := LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    rw [Subtype.dist_eq, Subtype.dist_eq]
    exact (lipschitzWith_higherBlockMap (A := A) hN hα0 hα1).dist_le_mul x₁.1 x₂.1
  have he_symm_lip : LipschitzWith 1 e.symm := LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    rw [Subtype.dist_eq, Subtype.dist_eq]
    exact (lipschitzWith_higherBlockProj (A := A) hN hα0 hα1).dist_le_mul y₁.1 y₂.1
  obtain ⟨P_Y, hPY_open, hPY_dense, hPY_prop⟩ :=
    exists_open_dense_periodicOpt_oneSidedMarkovShift M hα0 hα1
  let Ψ := TauCeti.HolderSpace.compLipschitzL (α := 1) (Y := ℝ) e.symm he_symm_lip
  let Φ := TauCeti.HolderSpace.compLipschitzL (α := 1) (Y := ℝ) e he_lip
  have hΨΦ : ∀ g, Ψ (Φ g) = g := fun g ↦ TauCeti.HolderSpace.ext fun y ↦ by
    dsimp only [Ψ, Φ]; rw [TauCeti.HolderSpace.compLipschitzL_apply,
      TauCeti.HolderSpace.compLipschitzL_apply, e.apply_symm_apply]
  have hΦΨ : ∀ f, Φ (Ψ f) = f := fun f ↦ TauCeti.HolderSpace.ext fun x ↦ by
    dsimp only [Ψ, Φ]; rw [TauCeti.HolderSpace.compLipschitzL_apply,
      TauCeti.HolderSpace.compLipschitzL_apply, e.symm_apply_apply]
  refine ⟨Ψ ⁻¹' P_Y, hPY_open.preimage Ψ.continuous, ?_, fun f hf ↦ ?_⟩
  · rw [dense_iff_inter_open]; intro U hU ⟨f₀, hf₀⟩
    obtain ⟨g, hgU, hgPY⟩ := dense_iff_inter_open.mp hPY_dense (Φ ⁻¹' U) (hU.preimage Φ.continuous)
      ⟨Ψ f₀, by simpa [hΦΨ] using hf₀⟩
    exact ⟨Φ g, hgU, by simpa [hΨΦ] using hgPY⟩
  · obtain ⟨w, q, hq, hw_per, hw_uniq⟩ := hPY_prop (Ψ f) hf; let z : Z := e.symm w
    have hz_per : Function.IsPeriodicPt T q z := by
      have hiter : ∀ k : ℕ, T^[k] (e.symm w) = e.symm (T_Y^[k] w) := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply' T, ih, ← he_symm_comm,
            ← Function.iterate_succ_apply' T_Y]
      change T^[q] (e.symm w) = e.symm w; rw [hiter q, hw_per.eq]
    have hmap_inv : ∀ μ ∈ Dynamics.invariantProbMeasures T,
        μ.map e ∈ Dynamics.invariantProbMeasures T_Y := fun μ hμ ↦
      ⟨(Y.continuous_restrictShift 1).measurable, by
        change ((μ : Measure Z).map e).map T_Y = (μ : Measure Z).map e
        rw [Measure.map_map (Y.continuous_restrictShift 1).measurable e.continuous.measurable,
          show T_Y ∘ e = e ∘ T from funext fun x ↦ (he_comm x).symm,
          ← Measure.map_map e.continuous.measurable (Z.continuous_restrictShift 1).measurable,
          hμ.map_eq]⟩
    have hsymm_inv : ∀ ν ∈ Dynamics.invariantProbMeasures T_Y,
        ν.map e.symm ∈ Dynamics.invariantProbMeasures T := fun ν hν ↦
      ⟨(Z.continuous_restrictShift 1).measurable, by
        change ((ν : Measure Y).map e.symm).map T = (ν : Measure Y).map e.symm
        rw [Measure.map_map (Z.continuous_restrictShift 1).measurable e.symm.continuous.measurable,
          show T ∘ e.symm = e.symm ∘ T_Y from funext fun y ↦ (he_symm_comm y).symm,
          ← Measure.map_map e.symm.continuous.measurable (Y.continuous_restrictShift 1).measurable,
          hν.map_eq]⟩
    have hint_push : ∀ μ : ProbabilityMeasure Z,
        ∫ y, (Ψ f) y ∂((μ.map e : ProbabilityMeasure Y) : Measure Y) =
          ∫ x, f x ∂(μ : Measure Z) := fun μ ↦ by
      have hΨf : ∀ y : Y, (Ψ f) y = f (e.symm y) := fun y ↦
        TauCeti.HolderSpace.compLipschitzL_apply he_symm_lip f y
      simp_rw [hΨf]
      change ∫ y, f (e.symm y) ∂((μ : Measure Z).map e) = _
      have hfm : AEStronglyMeasurable (fun y : Y ↦ f (e.symm y)) ((μ : Measure Z).map e) :=
        (f.continuous.comp e.symm.continuous).aestronglyMeasurable
      rw [integral_map e.continuous.measurable.aemeasurable hfm]; simp
    have hper_push : (periodicProbMeasure T z q hq).map e = periodicProbMeasure T_Y w q hq := by
      apply ProbabilityMeasure.toMeasure_injective
      change ((periodicProbMeasure T z q hq : Measure Z).map e) = _
      ext s hs; rw [Measure.map_apply e.continuous.measurable hs, coe_periodicProbMeasure,
        coe_periodicProbMeasure]
      simp only [smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]; congr 1
      have hi : ∀ j : ℕ, e (T^[j] z) = T_Y^[j] w := fun j ↦ by
        induction j with
        | zero => simp [z]
        | succ j ih =>
          rw [Function.iterate_succ_apply' T, he_comm, ih, ← Function.iterate_succ_apply' T_Y]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Measure.map_apply e.continuous.measurable hs,
        Measure.map_dirac' e.continuous.measurable, hi i]
    refine ⟨z, q, hq, hz_per, fun μ hμ ↦ ?_⟩
    have hiff := hw_uniq (μ.map e) (hmap_inv μ hμ)
    have hlhs : (∀ ν ∈ Dynamics.invariantProbMeasures T,
          ∫ x, f x ∂(ν : Measure Z) ≤ ∫ x, f x ∂(μ : Measure Z)) ↔
        (∀ ν' ∈ Dynamics.invariantProbMeasures T_Y,
          ∫ y, (Ψ f) y ∂(ν' : Measure Y) ≤
            ∫ y, (Ψ f) y ∂((μ.map e : ProbabilityMeasure Y) : Measure Y)) :=
      ⟨fun h ν' hν' ↦ by
        have hback := h (ν'.map e.symm) (hsymm_inv ν' hν')
        have hround : (ν'.map e.symm).map e = ν' := by
          apply ProbabilityMeasure.toMeasure_injective
          change ((ν' : Measure Y).map e.symm).map e = (ν' : Measure Y)
          rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable]; simp
        rw [← hint_push (ν'.map e.symm), hround, ← hint_push μ] at hback; exact hback,
       fun h ν hν ↦ by
        have h1 := h (ν.map e) (hmap_inv ν hν); rwa [hint_push ν, hint_push μ] at h1⟩
    have hrhs : μ.map e = periodicProbMeasure T_Y w q hq ↔ μ = periodicProbMeasure T z q hq := by
      rw [← hper_push]; refine ⟨fun h ↦ ProbabilityMeasure.toMeasure_injective ?_, fun h ↦ h ▸ rfl⟩
      have h1 := congrArg (fun ρ : ProbabilityMeasure Y ↦ (ρ : Measure Y).map e.symm) h
      simpa [Measure.map_map e.symm.continuous.measurable e.continuous.measurable] using h1
    exact hlhs.trans (hiff.trans hrhs)

/-- **`[Nontrivial]` witness on the binary full shift `⊤ : Subshift Bool ℕ`**: for `α = 1 / 2`,
`⊤ : Subshift Bool ℕ` is a nontrivial one-sided SFT admitting an open dense subset of Lipschitz
observables (`TauCeti.HolderSpace 1 (⊤ : Subshift Bool ℕ) ℝ`) each uniquely maximized by a
periodic invariant probability measure. -/
theorem exists_open_dense_periodicOpt_fullShift_bool :
    let hα0 : (0 : ℝ) < 1 / 2 := by norm_num
    let hα1 : (1 / 2 : ℝ) < 1 := by norm_num
    let _ : MetricSpace (ℕ → Bool) := shiftMetricSpace Bool hα0 hα1
    let Z : Subshift Bool ℕ := ⊤
    let _ : MeasurableSpace Z := borel Z
    Nontrivial Z ∧ Z.IsOfFiniteType ∧
      ∃ P : Set (TauCeti.HolderSpace 1 Z ℝ), IsOpen P ∧ Dense P ∧
        ∀ f ∈ P, HasUniquePeriodicMaximizer (Z.restrictShift 1) f := by
  intro hα0 hα1 _ Z _
  have _ : BorelSpace Z := ⟨rfl⟩
  have hnt : Nontrivial Z :=
    ⟨⟨⟨fun _ ↦ false, Subshift.mem_top _⟩, ⟨fun _ ↦ true, Subshift.mem_top _⟩,
      fun h ↦ by have := congrFun (congrArg Subtype.val h) 0; simp at this⟩⟩
  have hSFT : Z.IsOfFiniteType := Subshift.isOfFiniteType_top
  exact ⟨hnt, hSFT, exists_open_dense_periodicOpt_of_isOfFiniteType hα0 hα1 Z hSFT⟩

end SFTTransferAndWitness

end SymbolicDynamics.FullShift
