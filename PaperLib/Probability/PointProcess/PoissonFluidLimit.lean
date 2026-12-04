/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.PointProcess.OccurrenceTime.Gap
public import TauCeti.Probability.PointProcess.OccurrenceTime.Stopping
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.PointProcess.Poisson.Count
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.OccurrenceTime
import TauCeti.Probability.Process.Poisson.Microscopic

/-!
# Fluid Limits, Functional Laws of Large Numbers, and Multi-Clock Spaces for Poisson Processes

Provides the core point-process infrastructure for fluid and mean-field scaling limits of
time-changed Poisson-driven systems:

1. **Cumulative counting process on `ℝ`**: `unitPoissonCount` and its nonnegativity, zeroing on
   nonpositive times, measurability, pathwise monotonicity, simplicity, and interval-increment
   identities between or across isolated atoms.
2. **Strong law of large numbers**: almost-sure convergence `unitPoissonCount N n ω / n → 1` via
   unit-interval Poisson increments.
3. **Unit-rate Poisson functional law of large numbers (FLLN)**: deterministic Pólya-type uniform
   convergence on compact intervals `[0, T]` and its almost-sure realization
   `ae_tendstoUniformlyOn_unitPoissonCount_div`.
4. **Time-changed Poisson FLLN**: uniform convergence to zero of compensated time-changed counts
   `unitPoissonCount N (η * A η t) ω / η - A η t` on `[0, T]` uniformly over bounded nonnegative
   time-changes `A`.
5. **Canonical multi-clock Poisson product space and simultaneous-atom avoidance**: the infinite
   product probability space `canonicalPoissonProductSpace ι`, Poisson and independence laws for
   coordinate projections, and a Fubini/occurrence-time theorem showing that two independent
   unit-rate Poisson random measures almost surely never simultaneously hit atoms along any
   countable family of nondegenerate affine time-changes.

## Main declarations

- `ProbabilityTheory.unitPoissonCount`, `ProbabilityTheory.unitPoissonCount_apply`,
  `ProbabilityTheory.unitPoissonCount_nonneg`,
  `ProbabilityTheory.unitPoissonCount_eq_zero_of_nonpos`,
  `ProbabilityTheory.measurable_unitPoissonCount`,
  `ProbabilityTheory.ae_monotone_unitPoissonCount`,
  `ProbabilityTheory.ae_measure_singleton_zero`,
  `ProbabilityTheory.ae_measure_singleton_le_one`,
  `ProbabilityTheory.unitPoissonCount_eq_of_no_atoms`,
  `ProbabilityTheory.unitPoissonCount_eq_add_one_of_atom`
- `ProbabilityTheory.ae_tendsto_unitPoissonCount_div_natCast`
- `ProbabilityTheory.tendstoUniformlyOn_div_of_monotone_tendsto_nat`,
  `ProbabilityTheory.ae_tendstoUniformlyOn_unitPoissonCount_div`
- `ProbabilityTheory.tendstoUniformlyOn_comp_of_tendstoUniformlyOn_div`,
  `ProbabilityTheory.ae_tendstoUniformlyOn_unitPoissonCount_comp`
- `ProbabilityTheory.canonicalPoissonProductSpace`,
  `ProbabilityTheory.canonicalPoissonProductSpace_def`,
  `ProbabilityTheory.isProbabilityMeasure_canonicalPoissonProductSpace`,
  `ProbabilityTheory.isPoissonRandomMeasure_eval_canonicalPoissonProductSpace`,
  `ProbabilityTheory.iIndepFun_eval_canonicalPoissonProductSpace`,
  `ProbabilityTheory.indepFun_eval_canonicalPoissonProductSpace`,
  `ProbabilityTheory.exists_occurrenceTime_eq_of_measure_singleton_ne_zero`,
  `ProbabilityTheory.ae_no_simultaneous_linear_atoms_of_indep`,
  `ProbabilityTheory.ae_no_simultaneous_affine_hits_of_indep`
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Unit-Rate Poisson Cumulative Counting Process -/

/-- Cumulative count of a counting measure `N ω` on `(0, t]`, returning `0` for `t ≤ 0`. -/
noncomputable def unitPoissonCount {Ω : Type*} (N : Ω → Measure ℝ≥0) (t : ℝ) (ω : Ω) : ℝ :=
  (⌊(N ω (Set.Ioc 0 t.toNNReal)).toNNReal⌋₊ : ℝ)

/-- Evaluation formula for `unitPoissonCount`. -/
@[simp, grind =]
theorem unitPoissonCount_apply {Ω : Type*} (N : Ω → Measure ℝ≥0) (t : ℝ) (ω : Ω) :
    unitPoissonCount N t ω = (⌊(N ω (Set.Ioc 0 t.toNNReal)).toNNReal⌋₊ : ℝ) :=
  rfl

/-- The cumulative count `unitPoissonCount N t ω` is everywhere nonnegative. -/
theorem unitPoissonCount_nonneg {Ω : Type*} (N : Ω → Measure ℝ≥0) (t : ℝ) (ω : Ω) :
    0 ≤ unitPoissonCount N t ω :=
  Nat.cast_nonneg _

/-- The cumulative count `unitPoissonCount N t ω` vanishes for all `t ≤ 0`. -/
theorem unitPoissonCount_eq_zero_of_nonpos {Ω : Type*} (N : Ω → Measure ℝ≥0)
    {t : ℝ} (ht : t ≤ 0) (ω : Ω) : unitPoissonCount N t ω = 0 := by
  rw [unitPoissonCount_apply, Real.toNNReal_of_nonpos ht, Set.Ioc_self, measure_empty,
    ENNReal.toNNReal_zero, Nat.floor_zero, Nat.cast_zero]

/-- For a measurable random measure `N` on `ℝ≥0` and any `t : ℝ`, `unitPoissonCount N t` is
measurable. -/
@[fun_prop]
theorem measurable_unitPoissonCount {Ω : Type*} [MeasurableSpace Ω]
    {N : Ω → Measure ℝ≥0} (hN : Measurable N) (t : ℝ) :
    Measurable (unitPoissonCount N t) := by
  change Measurable fun ω ↦ (⌊(N ω (Set.Ioc 0 t.toNNReal)).toNNReal⌋₊ : ℝ)
  exact Measurable.of_discrete.comp
    (((Measure.measurable_coe measurableSet_Ioc).comp hN).ennreal_toNNReal.nat_floor)

/-- Sample paths `t ↦ unitPoissonCount N t ω` of a unit-rate Poisson random measure are almost
surely monotone nondecreasing on `ℝ`. -/
theorem ae_monotone_unitPoissonCount {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure ℝ≥0} (h : IsPoissonRandomMeasure P N nnvolume) :
    ∀ᵐ ω ∂P, Monotone (fun t : ℝ ↦ unitPoissonCount N t ω) := by
  filter_upwards [h.ae_monotone_nat_count] with ω hω s t hst
  exact Nat.cast_le.mpr (hω (Real.toNNReal_le_toNNReal hst))

/-- A unit-rate Poisson random measure on `ℝ≥0` almost surely has no atom at the origin. -/
theorem ae_measure_singleton_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure ℝ≥0} (h : IsPoissonRandomMeasure P N nnvolume) :
    ∀ᵐ ω ∂P, N ω {0} = 0 := by
  have hlaw := h.hasLaw (measurableSet_singleton (0 : ℝ≥0)) (by simp)
  have hmap : ((poissonMeasure (nnvolume {(0 : ℝ≥0)}).toNNReal).map
      (Nat.cast : ℕ → ℝ≥0∞)) = Measure.dirac 0 := by
    simp [poissonMeasure_zero, Measure.map_dirac' Measurable.of_discrete]
  rw [hmap] at hlaw
  rw [ae_iff]
  have hpre : {ω | ¬ N ω {0} = 0} = (fun ω ↦ N ω {0}) ⁻¹' {(0 : ℝ≥0∞)}ᶜ := by
    ext ω
    simp
  have hm : Measurable (fun ω ↦ N ω {0}) :=
    (Measure.measurable_coe (measurableSet_singleton 0)).comp h.measurable
  rw [hpre, ← Measure.map_apply hm (measurableSet_singleton (0 : ℝ≥0∞)).compl, hlaw.map_eq]
  simp

/-- A unit-rate Poisson random measure on `ℝ≥0` almost surely assigns mass at most `1` to every
singleton (pathwise simplicity). -/
theorem ae_measure_singleton_le_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure ℝ≥0} (h : IsPoissonRandomMeasure P N nnvolume) :
    ∀ᵐ ω ∂P, ∀ x : ℝ≥0, N ω {x} ≤ 1 := by
  have h1 : IsPoissonRandomMeasure P N ((1 : ℝ≥0∞) • nnvolume) := by simpa using h
  have hsimple := ae_count_le_add_one_of_hasLaw_sub_poissonMeasure h.ae_monotone_nat_count 1
    (fun s t hst ↦ h1.hasLaw_nat_count_sub_smul_nnvolume hst)
  filter_upwards [hsimple, ae_measure_singleton_zero h, h.ae_isLocallyFiniteMeasure,
    h.ae_isIntegerValued] with ω hsim h0 hlf hint x
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ x) with rfl | hx
  · simp [h0]
  · obtain ⟨s, hsx, hle⟩ := hsim x hx
    obtain ⟨a, ha⟩ := hint.exists_eq_natCast (A := Set.Ioc 0 s) measurableSet_Ioc
      (measure_Ioc_lt_top (μ := N ω))
    obtain ⟨b, hb⟩ := hint.exists_eq_natCast (A := Set.Ioc 0 x) measurableSet_Ioc
      (measure_Ioc_lt_top (μ := N ω))
    have hba : b ≤ a + 1 := by
      simpa [ha, hb] using hle
    have hunion : N ω (Set.Ioc 0 x) = N ω (Set.Ioc 0 s) + N ω (Set.Ioc s x) := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ s) hsx.le,
        measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
    have hIoc : N ω (Set.Ioc s x) ≤ 1 := by
      have hadd : (a : ℝ≥0∞) + N ω (Set.Ioc s x) ≤ (a : ℝ≥0∞) + 1 := by
        calc
          (a : ℝ≥0∞) + N ω (Set.Ioc s x) = N ω (Set.Ioc 0 s) + N ω (Set.Ioc s x) := by rw [ha]
          _ = N ω (Set.Ioc 0 x) := hunion.symm
          _ = (b : ℝ≥0∞) := hb
          _ ≤ ((a + 1 : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr hba
          _ = (a : ℝ≥0∞) + 1 := by simp
      exact (ENNReal.add_le_add_iff_left (ENNReal.natCast_ne_top a)).mp hadd
    have hsub : ({x} : Set ℝ≥0) ⊆ Set.Ioc s x := by
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact ⟨hsx, le_rfl⟩
    exact (measure_mono hsub).trans hIoc

private lemma measure_eq_zero_of_forall_singleton_eq_zero {ξ : Measure ℝ≥0}
    [IsLocallyFiniteMeasure ξ] (hint : ξ.IsIntegerValued) {A : Set ℝ≥0}
    (hA : MeasurableSet A) {B : ℝ≥0} (hAB : A ⊆ Set.Iic B)
    (hzero : ∀ x ∈ A, ξ {x} = 0) : ξ A = 0 := by
  let ν : Measure ℝ≥0 := ξ.restrict (Set.Iic B)
  have hfin : IsFiniteMeasure ν := ⟨by simpa [ν] using measure_Iic_lt_top (μ := ξ)⟩
  have hν_int : ν.IsIntegerValued := hint.restrict
  have hsum := hν_int.eq_sum_smul_dirac
  have hξA : ξ A = ν A := by
    rw [Measure.restrict_apply hA, Set.inter_eq_left.mpr hAB]
  rw [hξA, hsum, Measure.sum_apply _ hA, tsum_eq_zero_iff]
  rintro ⟨x, hx⟩
  have hx_not : x ∉ A := fun hxA ↦ (Measure.mem_positiveSingletons_iff ν x).mp hx
    (le_antisymm ((Measure.restrict_apply_le _ _).trans (hzero x hxA).le) bot_le)
  simp [Measure.dirac_apply' _ hA, hx_not]

/-- If a locally finite integer-valued measure `ξ` on `ℝ≥0` has no atoms in `(u, v]`, then
`unitPoissonCount (fun _ ↦ ξ) v () = unitPoissonCount (fun _ ↦ ξ) u ()`. -/
theorem unitPoissonCount_eq_of_no_atoms {ξ : Measure ℝ≥0} [IsLocallyFiniteMeasure ξ]
    (hint : ξ.IsIntegerValued) {u v : ℝ} (huv : u ≤ v)
    (hno : ∀ x : ℝ≥0, x ∈ Set.Ioc u.toNNReal v.toNNReal → ξ {x} = 0) :
    unitPoissonCount (fun _ ↦ ξ) v () = unitPoissonCount (fun _ ↦ ξ) u () := by
  have hIoc0 : ξ (Set.Ioc u.toNNReal v.toNNReal) = 0 :=
    measure_eq_zero_of_forall_singleton_eq_zero hint measurableSet_Ioc
      Set.Ioc_subset_Iic_self hno
  have hunion : ξ (Set.Ioc 0 v.toNNReal) = ξ (Set.Ioc 0 u.toNNReal) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ u.toNNReal)
        (Real.toNNReal_le_toNNReal huv),
      measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc, hIoc0, add_zero]
  simp only [unitPoissonCount_apply, hunion]

/-- If a locally finite integer-valued measure `ξ` on `ℝ≥0` has a single unit atom at `v` in
`(u, v]` and no atoms in `(u, v)`, then
`unitPoissonCount (fun _ ↦ ξ) v () = unitPoissonCount (fun _ ↦ ξ) u () + 1`. -/
theorem unitPoissonCount_eq_add_one_of_atom {ξ : Measure ℝ≥0} [IsLocallyFiniteMeasure ξ]
    (hint : ξ.IsIntegerValued) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hatom : ξ {v.toNNReal} = 1)
    (hno : ∀ x : ℝ≥0, x ∈ Set.Ioo u.toNNReal v.toNNReal → ξ {x} = 0) :
    unitPoissonCount (fun _ ↦ ξ) v () = unitPoissonCount (fun _ ↦ ξ) u () + 1 := by
  have huv_nn : u.toNNReal < v.toNNReal :=
    (Real.toNNReal_lt_toNNReal_iff (hu.trans_lt huv)).mpr huv
  have hIoo0 : ξ (Set.Ioo u.toNNReal v.toNNReal) = 0 :=
    measure_eq_zero_of_forall_singleton_eq_zero hint measurableSet_Ioo
      (Set.Ioo_subset_Iio_self.trans Set.Iio_subset_Iic_self) hno
  have hsplit : Set.Ioo u.toNNReal v.toNNReal ∪ {v.toNNReal} = Set.Ioc u.toNNReal v.toNNReal := by
    ext x
    simp only [Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · rintro (⟨h1, h2⟩ | rfl)
      · exact ⟨h1, h2.le⟩
      · exact ⟨huv_nn, le_rfl⟩
    · rintro ⟨h1, h2⟩
      rcases h2.lt_or_eq with hlt | rfl
      · exact Or.inl ⟨h1, hlt⟩
      · exact Or.inr rfl
  have hdisj : Disjoint (Set.Ioo u.toNNReal v.toNNReal) {v.toNNReal} :=
    Set.disjoint_singleton_right.mpr fun h ↦ lt_irrefl _ h.2
  have hIoc1 : ξ (Set.Ioc u.toNNReal v.toNNReal) = 1 := by
    rw [← hsplit, measure_union hdisj (measurableSet_singleton _), hIoo0, hatom, zero_add]
  obtain ⟨k, hk⟩ := hint.exists_eq_natCast (A := Set.Ioc 0 u.toNNReal) measurableSet_Ioc
    (measure_Ioc_lt_top (μ := ξ))
  have hunion : ξ (Set.Ioc 0 v.toNNReal) = ((k + 1 : ℕ) : ℝ≥0∞) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ u.toNNReal) huv_nn.le,
      measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc, hk, hIoc1]
    simp
  rw [unitPoissonCount_apply, unitPoissonCount_apply, hk, hunion,
    ENNReal.toNNReal_natCast, ENNReal.toNNReal_natCast, Nat.floor_natCast, Nat.floor_natCast,
    Nat.cast_add, Nat.cast_one]

/-! ### 2. Strong Law of Large Numbers for Unit-Rate Poisson Counts -/

private lemma measure_Ioc_natCast_eq_sum {μ : Measure ℝ≥0} (n : ℕ) :
    μ (Set.Ioc (0 : ℝ≥0) (n : ℝ≥0)) =
      ∑ k ∈ Finset.range n, μ (Set.Ioc (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih,
      ← Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ (n : ℝ≥0))
        (by exact_mod_cast Nat.le_succ n),
      measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]

/-- Strong law of large numbers for unit-rate Poisson counts: `unitPoissonCount N n ω / n → 1`
almost surely as `n → ∞`. -/
theorem ae_tendsto_unitPoissonCount_div_natCast {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure ℝ≥0} (h : IsPoissonRandomMeasure P N nnvolume) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ ↦ unitPoissonCount N n ω / (n : ℝ))
      Filter.atTop (𝓝 1) := by
  have hprob : IsProbabilityMeasure P := h.isProbabilityMeasure
  let I (k : ℕ) : Set ℝ≥0 := Set.Ioc (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0)
  let X (k : ℕ) (ω : Ω) : ℝ := (⌊(N ω (I k)).toNNReal⌋₊ : ℝ)
  have h1 : IsPoissonRandomMeasure P N ((1 : ℝ≥0∞) • nnvolume) := by simpa using h
  have hnat (k : ℕ) : HasLaw (fun ω ↦ ⌊(N ω (I k)).toNNReal⌋₊) (poissonMeasure 1) P := by
    simpa [I, Nat.cast_add, Nat.cast_one] using
      h1.hasLaw_nat_count_Ioc_smul_nnvolume (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0)
  have hlaw (k : ℕ) : HasLaw (X k) ((poissonMeasure 1).map (Nat.cast : ℕ → ℝ)) P :=
    (hasLaw_map (P := poissonMeasure 1) (X := (Nat.cast : ℕ → ℝ))
      Measurable.of_discrete.aemeasurable).fun_comp (hnat k)
  have hident : ∀ k, IdentDistrib (X k) (X 0) P P := fun k ↦ (hlaw k).identDistrib (hlaw 0)
  have hint : Integrable (X 0) P :=
    (hnat 0).integrable_comp (f := (Nat.cast : ℕ → ℝ))
      (by simpa using integrable_natCast_rpow_poissonMeasure 1 zero_le_one)
  have hexp : ∫ ω, X 0 ω ∂P = 1 := by
    simpa using integral_of_hasLaw_map_cast_poissonMeasure (hlaw 0)
  have hindep : Pairwise ((· ⟂ᵢ[P] ·) on X) := by
    intro i j hij
    let A : Fin 2 → Set ℝ≥0 := ![I i, I j]
    have hd : Pairwise (Disjoint on A) := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact (hab rfl).elim
      · rcases lt_or_gt_of_ne hij with hlt | hlt
        · exact Set.Ioc_disjoint_Ioc_of_le (Nat.cast_le.mpr hlt)
        · exact (Set.Ioc_disjoint_Ioc_of_le (Nat.cast_le.mpr hlt)).symm
      · rcases lt_or_gt_of_ne hij with hlt | hlt
        · exact (Set.Ioc_disjoint_Ioc_of_le (Nat.cast_le.mpr hlt)).symm
        · exact Set.Ioc_disjoint_Ioc_of_le (Nat.cast_le.mpr hlt)
      · exact (hab rfl).elim
    have hmA (m : Fin 2) : MeasurableSet (A m) := by
      fin_cases m <;> exact measurableSet_Ioc
    have hfA (m : Fin 2) : nnvolume (A m) < ∞ := by
      fin_cases m <;> exact measure_Ioc_lt_top
    have hi := h.iIndepFun hmA hfA hd
    have hi' := hi.comp (fun _ (x : ℝ≥0∞) ↦ (⌊x.toNNReal⌋₊ : ℝ))
      (fun _ ↦ Measurable.of_discrete.comp measurable_id.ennreal_toNNReal.nat_floor)
    exact hi'.indepFun (i := 0) (j := 1) (by decide)
  have hslln := ProbabilityTheory.strong_law_ae X hint hindep hident
  have hnat_ae : ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ m : ℕ, N ω (I k) = m :=
    ae_all_iff.mpr fun k ↦ h.ae_exists_eq_natCast measurableSet_Ioc measure_Ioc_lt_top
  filter_upwards [hslln, hnat_ae] with ω hω hnat_ω
  choose m hm using hnat_ω
  have hsum (n : ℕ) : unitPoissonCount N n ω = ∑ k ∈ Finset.range n, X k ω := by
    have hmeas_sum : N ω (Set.Ioc (0 : ℝ≥0) (n : ℝ≥0)) =
        ((∑ k ∈ Finset.range n, m k : ℕ) : ℝ≥0∞) := by
      rw [measure_Ioc_natCast_eq_sum]
      simp only [I, hm, ← Nat.cast_sum]
    have hX (k : ℕ) : X k ω = (m k : ℝ) := by simp [X, hm k]
    rw [unitPoissonCount_apply, Real.toNNReal_natCast, hmeas_sum,
      ENNReal.toNNReal_natCast, Nat.floor_natCast, Nat.cast_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (hX k).symm
  rw [hexp] at hω
  refine hω.congr fun n ↦ ?_
  simp only [hsum n, smul_eq_mul, inv_mul_eq_div]

/-! ### 3. Unit-Rate Poisson Functional Law of Large Numbers (FLLN) -/

/-- Deterministic Pólya-type uniform convergence theorem: if `g : ℝ → ℝ` is monotone
nondecreasing on `[0, ∞)` with `g 0 = 0` and `g n / n → 1` as `n → ∞`, then
`t ↦ g (η * t) / η` converges uniformly to `t ↦ t` on `[0, T]` for every `T ≥ 0`. -/
theorem tendstoUniformlyOn_div_of_monotone_tendsto_nat {g : ℝ → ℝ}
    (hg : MonotoneOn g (Set.Ici 0)) (hg0 : g 0 = 0)
    (hlim : Filter.Tendsto (fun n : ℕ ↦ g n / (n : ℝ)) Filter.atTop (𝓝 1))
    {T : ℝ} (hT : 0 ≤ T) :
    TendstoUniformlyOn (fun (η : ℕ) (t : ℝ) ↦ g ((η : ℝ) * t) / (η : ℝ))
      (fun t : ℝ ↦ t) Filter.atTop (Set.Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hT1 : (0 : ℝ) < T + 1 := by linarith
  let δ : ℝ := ε / (2 * (T + 1))
  have hδ : 0 < δ := by positivity
  have hδT : δ * T < ε / 2 := by
    have hfrac : T / (T + 1) < 1 := (div_lt_one hT1).mpr (lt_add_one T)
    calc
      δ * T = (ε / 2) * (T / (T + 1)) := by
        dsimp only [δ]
        field_simp
      _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left hfrac (half_pos hε)
      _ = ε / 2 := mul_one _
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim δ hδ
  let M : ℕ := max N₀ 1
  let C : ℝ := ∑ j ∈ Finset.Ico 1 M, |g (j : ℝ) - (j : ℝ)|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have herr (m : ℕ) : |g (m : ℝ) - (m : ℝ)| ≤ C + δ * (m : ℝ) := by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [hg0, hC]
    · by_cases hmM : m < M
      · have hmem : m ∈ Finset.Ico 1 M := Finset.mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr hm0, hmM⟩
        have hle : |g (m : ℝ) - (m : ℝ)| ≤ C :=
          Finset.single_le_sum (f := fun j : ℕ ↦ |g (j : ℝ) - (j : ℝ)|)
            (fun _ _ ↦ abs_nonneg _) hmem
        exact hle.trans (le_add_of_nonneg_right (mul_nonneg hδ.le (Nat.cast_nonneg m)))
      · have hm_ge : M ≤ m := Nat.le_of_not_lt hmM
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
        have hdist : |g (m : ℝ) / (m : ℝ) - 1| ≤ δ := by
          simpa [Real.dist_eq] using (hN₀ m ((le_max_left N₀ 1).trans hm_ge)).le
        have hmul : |g (m : ℝ) - (m : ℝ)| ≤ δ * (m : ℝ) := by
          calc
            |g (m : ℝ) - (m : ℝ)| = |(g (m : ℝ) / (m : ℝ) - 1) * (m : ℝ)| := by
              congr 1
              field_simp
            _ = |g (m : ℝ) / (m : ℝ) - 1| * (m : ℝ) := by
              rw [abs_mul, abs_of_pos hm_pos]
            _ ≤ δ * (m : ℝ) := mul_le_mul_of_nonneg_right hdist hm_pos.le
        exact hmul.trans (le_add_of_nonneg_left hC)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max 1 ((2 * (1 + C + δ)) / ε))
  rw [Filter.eventually_atTop]
  refine ⟨N₁, fun η hη t ht ↦ ?_⟩
  have hη_gt : max 1 ((2 * (1 + C + δ)) / ε) < (η : ℝ) :=
    hN₁.trans_le (Nat.cast_le.mpr hη)
  have hη_pos : (0 : ℝ) < (η : ℝ) := (zero_lt_one.trans_le (le_max_left _ _)).trans hη_gt
  have hdiv_lt : (1 + C + δ) / (η : ℝ) < ε / 2 := by
    have h2 : (2 * (1 + C + δ)) / ε < (η : ℝ) := (le_max_right _ _).trans_lt hη_gt
    rw [div_lt_iff₀ hη_pos]
    rw [div_lt_iff₀ hε] at h2
    linarith
  let x : ℝ := (η : ℝ) * t
  have hx0 : 0 ≤ x := mul_nonneg hη_pos.le ht.1
  let k : ℕ := ⌊x⌋₊
  have hkx : (k : ℝ) ≤ x := Nat.floor_le hx0
  have hx_lt : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  have hk_le_T : (k : ℝ) ≤ (η : ℝ) * T :=
    hkx.trans (mul_le_mul_of_nonneg_left ht.2 hη_pos.le)
  have hδk : δ * (k : ℝ) ≤ δ * T * (η : ℝ) := by
    calc
      δ * (k : ℝ) ≤ δ * ((η : ℝ) * T) := mul_le_mul_of_nonneg_left hk_le_T hδ.le
      _ = δ * T * (η : ℝ) := by ring
  have hgk_le : g (k : ℝ) ≤ g x := hg (Nat.cast_nonneg k) hx0 hkx
  have hgx_le : g x ≤ g ((k : ℝ) + 1) := by
    have hle : x ≤ ((k + 1 : ℕ) : ℝ) := by
      push_cast
      exact hx_lt.le
    simpa using hg hx0 (Nat.cast_nonneg (k + 1)) hle
  have hup : g x - x ≤ (1 + C + δ) + δ * T * (η : ℝ) := by
    have h1 : g x - x ≤ (g ((k : ℝ) + 1) - ((k : ℝ) + 1)) + 1 := by linarith
    have h2 : g ((k : ℝ) + 1) - ((k : ℝ) + 1) ≤
        |g ((k : ℝ) + 1) - ((k : ℝ) + 1)| := le_abs_self _
    have h3 : |g ((k : ℝ) + 1) - ((k : ℝ) + 1)| ≤ C + δ * ((k : ℝ) + 1) := by
      simpa using herr (k + 1)
    linarith
  have hdn : x - g x ≤ (1 + C + δ) + δ * T * (η : ℝ) := by
    have h1 : x - g x ≤ ((k : ℝ) - g (k : ℝ)) + 1 := by linarith
    have h2 : (k : ℝ) - g (k : ℝ) ≤ |g (k : ℝ) - (k : ℝ)| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    have h3 := herr k
    linarith
  have habs : |g x - x| ≤ (1 + C + δ) + δ * T * (η : ℝ) :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  rw [Real.dist_eq]
  have hdist_eq : |t - g x / (η : ℝ)| = |g x - x| / (η : ℝ) := by
    rw [abs_sub_comm]
    have heq : g x / (η : ℝ) - t = (g x - x) / (η : ℝ) := by
      simp only [x]
      field_simp
    rw [heq, abs_div, abs_of_pos hη_pos]
  rw [hdist_eq]
  calc
    |g x - x| / (η : ℝ) ≤ ((1 + C + δ) + δ * T * (η : ℝ)) / (η : ℝ) :=
      div_le_div_of_nonneg_right habs hη_pos.le
    _ = (1 + C + δ) / (η : ℝ) + δ * T := by
      field_simp
    _ < ε / 2 + ε / 2 := add_lt_add hdiv_lt hδT
    _ = ε := add_halves ε

/-- Functional law of large numbers for unit-rate Poisson counts: almost surely,
`t ↦ unitPoissonCount N (η * t) ω / η` converges uniformly to `t ↦ t` on `[0, T]`
simultaneously for all `T ≥ 0`. -/
theorem ae_tendstoUniformlyOn_unitPoissonCount_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure ℝ≥0} (h : IsPoissonRandomMeasure P N nnvolume) :
    ∀ᵐ ω ∂P, ∀ T : ℝ, 0 ≤ T →
      TendstoUniformlyOn
        (fun (η : ℕ) (t : ℝ) ↦ unitPoissonCount N ((η : ℝ) * t) ω / (η : ℝ))
        (fun t : ℝ ↦ t) Filter.atTop (Set.Icc 0 T) := by
  filter_upwards [ae_monotone_unitPoissonCount h,
    ae_tendsto_unitPoissonCount_div_natCast h] with ω hmono hlim T hT
  exact tendstoUniformlyOn_div_of_monotone_tendsto_nat (hmono.monotoneOn _)
    (unitPoissonCount_eq_zero_of_nonpos N le_rfl ω) hlim hT

/-! ### 4. Time-Changed Poisson Functional Law of Large Numbers -/

/-- Deterministic composition lemma for uniform convergence along bounded nonnegative time-changes:
if `u ↦ g (η * u) / η` converges uniformly to `u ↦ u` on `[0, M]` and `A η t ∈ [0, M]` for all
`η` and all `t ∈ [0, T]`, then `t ↦ g (η * A η t) / η - A η t` converges uniformly to `0` on
`[0, T]`. -/
theorem tendstoUniformlyOn_comp_of_tendstoUniformlyOn_div {g : ℝ → ℝ} {M T : ℝ}
    (hunif : TendstoUniformlyOn (fun (η : ℕ) (u : ℝ) ↦ g ((η : ℝ) * u) / (η : ℝ))
      (fun u : ℝ ↦ u) Filter.atTop (Set.Icc 0 M))
    {A : ℕ → ℝ → ℝ} (hA : ∀ η t, t ∈ Set.Icc 0 T → 0 ≤ A η t ∧ A η t ≤ M) :
    TendstoUniformlyOn (fun (η : ℕ) (t : ℝ) ↦ g ((η : ℝ) * A η t) / (η : ℝ) - A η t)
      (fun _ : ℝ ↦ 0) Filter.atTop (Set.Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  filter_upwards [hunif ε hε] with η hη t ht
  simpa [Real.dist_eq, abs_sub_comm] using hη (A η t) (hA η t ht)

/-- Almost-sure time-changed Poisson functional law of large numbers: on a single full-measure
event, for every `M`, `T`, and family `A : ℕ → ℝ → ℝ` taking values in `[0, M]` on `[0, T]`,
`t ↦ unitPoissonCount N (η * A η t) ω / η - A η t` converges uniformly to `0` on `[0, T]`. -/
theorem ae_tendstoUniformlyOn_unitPoissonCount_comp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure ℝ≥0} (h : IsPoissonRandomMeasure P N nnvolume) :
    ∀ᵐ ω ∂P, ∀ (M T : ℝ) (A : ℕ → ℝ → ℝ),
      (∀ η t, t ∈ Set.Icc 0 T → 0 ≤ A η t ∧ A η t ≤ M) →
        TendstoUniformlyOn
          (fun (η : ℕ) (t : ℝ) ↦ unitPoissonCount N ((η : ℝ) * A η t) ω / (η : ℝ) - A η t)
          (fun _ : ℝ ↦ 0) Filter.atTop (Set.Icc 0 T) := by
  filter_upwards [ae_tendstoUniformlyOn_unitPoissonCount_div h] with ω hω M T A hA
  rcases le_or_gt 0 T with hT | hT
  · have hM : 0 ≤ M := (hA 0 0 ⟨le_rfl, hT⟩).1.trans (hA 0 0 ⟨le_rfl, hT⟩).2
    exact tendstoUniformlyOn_comp_of_tendstoUniformlyOn_div
      (g := fun u ↦ unitPoissonCount N u ω) (hω M hM) hA
  · rw [Set.Icc_eq_empty_of_lt hT]
    exact tendstoUniformlyOn_empty

/-! ### 5. Canonical Multi-Clock Poisson Product Space and Simultaneous-Atom Avoidance -/

/-- Canonical product probability space carrying independent unit-rate Poisson random measures on
`ℝ≥0` indexed by `ι`. -/
noncomputable def canonicalPoissonProductSpace (ι : Type*) : Measure (ι → Measure ℝ≥0) :=
  Measure.infinitePi (fun _ : ι ↦ nnvolume.poissonLaw)

/-- Defining product-measure formula for `canonicalPoissonProductSpace`. -/
theorem canonicalPoissonProductSpace_def (ι : Type*) :
    canonicalPoissonProductSpace ι =
      Measure.infinitePi (fun _ : ι ↦ nnvolume.poissonLaw) :=
  rfl

/-- The canonical Poisson product space is a probability space. -/
instance isProbabilityMeasure_canonicalPoissonProductSpace (ι : Type*) :
    IsProbabilityMeasure (canonicalPoissonProductSpace ι) := by
  rw [canonicalPoissonProductSpace_def]
  infer_instance

/-- Each coordinate projection on `canonicalPoissonProductSpace ι` is a unit-rate Poisson random
measure on `ℝ≥0`. -/
theorem isPoissonRandomMeasure_eval_canonicalPoissonProductSpace (ι : Type*) (i : ι) :
    IsPoissonRandomMeasure (canonicalPoissonProductSpace ι)
      (fun ω : ι → Measure ℝ≥0 ↦ ω i) nnvolume := by
  refine isPoissonRandomMeasure_of_laplaceFunctional (measurable_pi_apply i) fun f hf ↦ ?_
  have hmap : (canonicalPoissonProductSpace ι).laplaceFunctional
      (fun ω : ι → Measure ℝ≥0 ↦ ω i) f =
      ((canonicalPoissonProductSpace ι).map (fun ω : ι → Measure ℝ≥0 ↦ ω i)).laplaceFunctional
        id f :=
    (Measure.laplaceFunctional_map (canonicalPoissonProductSpace ι)
      (measurable_pi_apply i) measurable_id hf).symm
  rw [hmap, canonicalPoissonProductSpace_def, Measure.infinitePi_map_eval]
  exact Measure.laplaceFunctional_poissonLaw nnvolume hf

/-- The coordinate Poisson random measures on `canonicalPoissonProductSpace ι` are mutually
independent. -/
theorem iIndepFun_eval_canonicalPoissonProductSpace (ι : Type*) :
    iIndepFun (fun (i : ι) (ω : ι → Measure ℝ≥0) ↦ ω i)
      (canonicalPoissonProductSpace ι) := by
  rw [canonicalPoissonProductSpace_def]
  exact iIndepFun_eval_infinitePi (fun _ : ι ↦ nnvolume.poissonLaw)

/-- Distinct coordinate projections on `canonicalPoissonProductSpace ι` are independent Poisson
random measures. -/
theorem indepFun_eval_canonicalPoissonProductSpace {ι : Type*} {i j : ι} (hij : i ≠ j) :
    IndepFun (fun ω : ι → Measure ℝ≥0 ↦ ω i) (fun ω : ι → Measure ℝ≥0 ↦ ω j)
      (canonicalPoissonProductSpace ι) :=
  (iIndepFun_eval_canonicalPoissonProductSpace ι).indepFun hij

/-- Every atom `u : ℝ≥0` of a locally finite integer-valued measure `μ` on `ℝ≥0` is realized as
`μ.occurrenceTime m = u` for some index `m : ℕ`. -/
theorem exists_occurrenceTime_eq_of_measure_singleton_ne_zero {μ : Measure ℝ≥0}
    [IsLocallyFiniteMeasure μ] (hint : μ.IsIntegerValued) {u : ℝ≥0} (hu : μ {u} ≠ 0) :
    ∃ m : ℕ, μ.occurrenceTime m = (u : ℝ≥0∞) := by
  have hIio_lt : μ (Set.Iio u) < ∞ :=
    (measure_mono Set.Iio_subset_Iic_self).trans_lt (measure_Iic_lt_top (μ := μ))
  obtain ⟨m, hm⟩ := hint.exists_eq_natCast measurableSet_Iio hIio_lt
  have hsplit : Set.Iio u ∪ {u} = Set.Iic u := by
    ext x
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Iic]
    exact le_iff_lt_or_eq.symm
  refine ⟨m, le_antisymm ?_ (not_lt.mp ?_)⟩
  · apply μ.occurrenceTime_le_of_le
    rw [← hsplit,
      measure_union (Set.disjoint_singleton_right.mpr (notMem_Iio.mpr le_rfl))
        (measurableSet_singleton u),
      hm]
    have h1 : (1 : ℝ≥0∞) ≤ μ {u} := hint.one_le_apply hu
    have hle : (m : ℝ≥0∞) + 1 ≤ (m : ℝ≥0∞) + μ {u} := add_le_add_right h1 (m : ℝ≥0∞)
    simpa only [Nat.cast_add, Nat.cast_one] using hle
  · intro hlt
    obtain ⟨s, hsu, hs⟩ := (μ.occurrenceTime_lt_iff m u).mp hlt
    have hsu' : s < u := ENNReal.coe_lt_coe.mp hsu
    have hle : μ (Set.Iic s) ≤ (m : ℝ≥0∞) := hm ▸ measure_mono (Set.Iic_subset_Iio.mpr hsu')
    have hbad : ((m + 1 : ℕ) : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by
      simpa using hs.trans hle
    exact Nat.not_succ_le_self m (Nat.cast_le.mp hbad)

private lemma ae_toReal_occurrenceTime_ne_affine {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M₁ M₂ : Ω → Measure ℝ≥0}
    (h₁ : IsPoissonRandomMeasure P M₁ nnvolume)
    (h₂ : IsPoissonRandomMeasure P M₂ nnvolume)
    (hind : IndepFun M₁ M₂ P) (m n : ℕ) (c d : ℝ) :
    ∀ᵐ ω ∂P, ((M₂ ω).occurrenceTime n).toReal ≠
      c * ((M₁ ω).occurrenceTime m).toReal + d := by
  have hprob : IsProbabilityMeasure P := h₁.isProbabilityMeasure
  let X : Ω → ℝ := fun ω ↦ ((M₁ ω).occurrenceTime m).toReal
  let Y : Ω → ℝ := fun ω ↦ ((M₂ ω).occurrenceTime n).toReal
  have hX : Measurable X :=
    ENNReal.measurable_toReal.comp ((Measure.measurable_occurrenceTime m).comp h₁.measurable)
  have hY : Measurable Y :=
    ENNReal.measurable_toReal.comp ((Measure.measurable_occurrenceTime n).comp h₂.measurable)
  have hindXY : IndepFun X Y P :=
    hind.comp (ENNReal.measurable_toReal.comp (Measure.measurable_occurrenceTime m))
      (ENNReal.measurable_toReal.comp (Measure.measurable_occurrenceTime n))
  have h2' : IsPoissonRandomMeasure P M₂ ((1 : ℝ≥0∞) • nnvolume) := by simpa using h₂
  have hlawY : HasLaw Y (gammaMeasure (n + 1) 1) P := by
    simpa [Y] using h2'.hasLaw_toReal_occurrenceTime zero_lt_one n
  have hY_atomless (y : ℝ) : (P.map Y) {y} = 0 := by
    have hprobG : IsProbabilityMeasure (gammaMeasure (n + 1 : ℝ) 1) :=
      isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
    rw [hlawY.map_eq, ← MeasureTheory.Measure.continuousAt_cdf_iff]
    exact (continuous_cdf_gammaMeasure (by positivity) zero_lt_one).continuousAt
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 = c * p.1 + d}
  have hS : MeasurableSet S :=
    measurableSet_eq_fun measurable_snd ((measurable_const.mul measurable_fst).add measurable_const)
  rw [ae_iff]
  have hpre : {ω | ¬ Y ω ≠ c * X ω + d} = (fun ω ↦ (X ω, Y ω)) ⁻¹' S := by
    ext ω
    simp [S]
  rw [hpre, ← Measure.map_apply (hX.prodMk hY) hS,
    hindXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, Measure.prod_apply hS]
  refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x ↦ ?_)
  have hslice : Prod.mk x ⁻¹' S = {c * x + d} := by
    ext y
    simp [S]
  change (P.map Y) (Prod.mk x ⁻¹' S) = 0
  rw [hslice, hY_atomless]

/-- Two independent unit-rate Poisson random measures almost surely have no simultaneous atoms
along any countable family of nondegenerate affine time-changes. -/
theorem ae_no_simultaneous_linear_atoms_of_indep
    {Ω κ : Type*} [MeasurableSpace Ω] [Countable κ]
    {P : Measure Ω} {M₁ M₂ : Ω → Measure ℝ≥0}
    (h₁ : IsPoissonRandomMeasure P M₁ nnvolume)
    (h₂ : IsPoissonRandomMeasure P M₂ nnvolume)
    (hind : IndepFun M₁ M₂ P)
    (a₁ a₂ b₁ b₂ : κ → ℝ) (ha : ∀ k, a₁ k ≠ 0 ∨ a₂ k ≠ 0) :
    ∀ᵐ ω ∂P, ∀ (k : κ) (u v : ℝ≥0),
      M₁ ω {u} ≠ 0 → M₂ ω {v} ≠ 0 →
        a₁ k * ((u : ℝ) - b₁ k) ≠ a₂ k * ((v : ℝ) - b₂ k) := by
  have hpair (k : κ) (m n : ℕ) :
      ∀ᵐ ω ∂P, a₁ k * (((M₁ ω).occurrenceTime m).toReal - b₁ k) ≠
        a₂ k * (((M₂ ω).occurrenceTime n).toReal - b₂ k) := by
    rcases ha k with ha1 | ha2
    · have hae := ae_toReal_occurrenceTime_ne_affine h₂ h₁ hind.symm n m
        (a₂ k / a₁ k) (b₁ k - (a₂ k / a₁ k) * b₂ k)
      filter_upwards [hae] with ω hω heq
      apply hω
      field_simp
      linarith
    · have hae := ae_toReal_occurrenceTime_ne_affine h₁ h₂ hind m n
        (a₁ k / a₂ k) (b₂ k - (a₁ k / a₂ k) * b₁ k)
      filter_upwards [hae] with ω hω heq
      apply hω
      field_simp
      linarith
  have hall : ∀ᵐ ω ∂P, ∀ (k : κ) (m n : ℕ),
      a₁ k * (((M₁ ω).occurrenceTime m).toReal - b₁ k) ≠
        a₂ k * (((M₂ ω).occurrenceTime n).toReal - b₂ k) :=
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun n ↦ hpair k m n
  filter_upwards [hall, h₁.ae_isLocallyFiniteMeasure, h₁.ae_isIntegerValued,
    h₂.ae_isLocallyFiniteMeasure, h₂.ae_isIntegerValued] with
      ω hω hlf1 hint1 hlf2 hint2 k u v hu hv
  obtain ⟨m, hm⟩ := exists_occurrenceTime_eq_of_measure_singleton_ne_zero hint1 hu
  obtain ⟨n, hn⟩ := exists_occurrenceTime_eq_of_measure_singleton_ne_zero hint2 hv
  have hmn := hω k m n
  simpa [hm, hn] using hmn

/-- Two independent unit-rate Poisson random measures almost surely never simultaneously hit
atoms at the same real time `t` along any countable family of affine time-changes
`t ↦ v₁ k * t + c₁ k` and `t ↦ v₂ k * t + c₂ k` with `(v₁ k, v₂ k) ≠ (0, 0)`. -/
theorem ae_no_simultaneous_affine_hits_of_indep
    {Ω κ : Type*} [MeasurableSpace Ω] [Countable κ]
    {P : Measure Ω} {M₁ M₂ : Ω → Measure ℝ≥0}
    (h₁ : IsPoissonRandomMeasure P M₁ nnvolume)
    (h₂ : IsPoissonRandomMeasure P M₂ nnvolume)
    (hind : IndepFun M₁ M₂ P)
    (v₁ v₂ c₁ c₂ : κ → ℝ) (hv : ∀ k, v₁ k ≠ 0 ∨ v₂ k ≠ 0) :
    ∀ᵐ ω ∂P, ∀ (k : κ) (t : ℝ),
      0 ≤ v₁ k * t + c₁ k → 0 ≤ v₂ k * t + c₂ k →
        ¬ (M₁ ω {(v₁ k * t + c₁ k).toNNReal} ≠ 0 ∧
           M₂ ω {(v₂ k * t + c₂ k).toNNReal} ≠ 0) := by
  have hae := ae_no_simultaneous_linear_atoms_of_indep h₁ h₂ hind v₂ v₁ c₁ c₂
    (fun k ↦ (hv k).symm)
  filter_upwards [hae] with ω hω k t ht1 ht2 ⟨h1, h2⟩
  apply hω k _ _ h1 h2
  rw [Real.coe_toNNReal _ ht1, Real.coe_toNNReal _ ht2]
  ring

end ProbabilityTheory
