/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import PaperLib.Dynamics.Ergodic.SubadditiveOptimization.Basic

import PaperLib.Dynamics.Ergodic.UniqueMaximizer

/-!
# Morris's Subordination Principle and Density of Ergodic Maximizing Measures

This module develops continuous-observable ergodic optimization on compact metric Borel spaces
`(X, T)` and formalizes foundational structural results of I. D. Morris:

1. **Continuous-observable ergodic optimization API**: maximum ergodic average `maxErgodicAvgC`
   and maximizing probability measures `maximizingProbMeasuresC` on `C(X, ℝ)`, constant-shift
   invariance, weak-$*$ compactness, existence of ergodic maximizers, and strict invariance of
   topological supports of invariant probability measures.
2. **Morris (2007) Theorem 1 & Proposition 1**: uniform upper boundedness of centered Birkhoff
   sums implies the subordination property, and the subordination property yields a nonempty
   closed strictly `T`-invariant subordination set `Y` characterizing maximizing measures by
   `supp ν ⊆ Y`.
3. **Morris (2010) Lemma 3.4**: for any uniformly dense subset `D ⊆ C(X, ℝ)`, the ergodic
   measures maximizing observables in `D` are weak-$*$ dense in `Dynamics.ergodicProbMeasures T`.

## Main definitions

* `Dynamics.maxErgodicAvgC`: maximum ergodic average `sup_{μ ∈ invariantProbMeasures T} ∫ f dμ`
  for `f : C(X, ℝ)`.
* `Dynamics.maximizingProbMeasuresC`: set of `T`-invariant probability measures maximizing
  `∫ f dμ`.

## Main results

* `Dynamics.integral_le_maxErgodicAvgC`, `Dynamics.maxErgodicAvgC_add_const`,
  `Dynamics.maximizingProbMeasuresC_add_const`: basic bounds and constant-shift laws.
* `Dynamics.nonempty_maximizingProbMeasuresC`, `Dynamics.isCompact_maximizingProbMeasuresC`,
  `Dynamics.nonempty_ergodicProbMeasures_inter_maximizingProbMeasuresC`: nonemptiness, weak-$*$
  compactness, and existence of ergodic maximizing measures.
* `Dynamics.isClosed_support_measure`, `Dynamics.nonempty_support_probMeasure`,
  `Dynamics.support_subset_iff_compl_eq_zero`,
  `Dynamics.image_support_eq_of_mem_invariantProbMeasures`: closedness, nonemptiness, and
  strict `T`-invariance of topological supports.
* `Dynamics.mem_maximizingProbMeasuresC_of_support_subset_of_bddAbove_birkhoffSum`,
  `Dynamics.exists_subordination_set_of_subordination`,
  `Dynamics.exists_subordination_set_of_bddAbove_birkhoffSum`: Morris's subordination criterion
  and subordination-set existence (Morris 2007, Theorem 1 & Proposition 1).
* `Dynamics.ergodicProbMeasures_subset_closure_maximizing_of_dense`: weak-$*$ density of ergodic
  maximizing measures for any uniformly dense family of observables (Morris 2010, Lemma 3.4).

## References

* I. D. Morris, *A sufficient condition for the subordination principle in ergodic optimization*,
  Bull. Lond. Math. Soc. **39** (2007), 214–220, `doi:10.1112/blms/bdl030`.
* I. D. Morris, *Ergodic optimization for generic continuous functions*,
  Discrete Contin. Dyn. Syst. **27** (2010), 383–388, `doi:10.3934/dcds.2010.27.383`.
* O. Jenkinson, *Ergodic optimization*,
  Discrete Contin. Dyn. Syst. **16** (2006), 197–224, `doi:10.3934/dcds.2006.15.197`.
* O. Jenkinson, *Ergodic optimization in dynamical systems*,
  Ergodic Theory Dynam. Systems **39** (2019), 2593–2618, `doi:10.1017/etds.2017.142`.
* P. Walters, *An Introduction to Ergodic Theory*, Springer, New York, 1982,
  `doi:10.1007/978-1-4612-5775-2`.
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, 1995, `doi:10.1017/cbo9780511809187`.

## Tags

ergodic theory, ergodic optimization, subordination principle, maximizing measure, weak-* density
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Dynamics

/-! ### 1. Continuous-Observable Ergodic Optimization API -/

section ContinuousErgodicOptimization

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Maximum ergodic average `sup_{μ ∈ invariantProbMeasures T} ∫ f dμ` of a continuous observable
`f : C(X, ℝ)`. -/
@[expose] noncomputable def maxErgodicAvgC (T : X → X) (f : C(X, ℝ)) : ℝ :=
  sSup ((fun μ : ProbabilityMeasure X ↦ ∫ x, f x ∂(μ : Measure X)) '' invariantProbMeasures T)

/-- Definitional formula for `Dynamics.maxErgodicAvgC`. -/
lemma maxErgodicAvgC_def (T : X → X) (f : C(X, ℝ)) :
    maxErgodicAvgC T f =
      sSup ((fun μ : ProbabilityMeasure X ↦ ∫ x, f x ∂(μ : Measure X)) ''
        invariantProbMeasures T) :=
  rfl

/-- Set of `T`-invariant probability measures maximizing `∫ f dμ` for `f : C(X, ℝ)`. -/
@[expose] def maximizingProbMeasuresC (T : X → X) (f : C(X, ℝ)) : Set (ProbabilityMeasure X) :=
  {μ ∈ invariantProbMeasures T | ∫ x, f x ∂(μ : Measure X) = maxErgodicAvgC T f}

/-- Definitional formula for `Dynamics.maximizingProbMeasuresC`. -/
lemma maximizingProbMeasuresC_def (T : X → X) (f : C(X, ℝ)) :
    maximizingProbMeasuresC T f =
      {μ ∈ invariantProbMeasures T | ∫ x, f x ∂(μ : Measure X) = maxErgodicAvgC T f} :=
  rfl

/-- Membership characterization for `Dynamics.maximizingProbMeasuresC`. -/
@[simp, grind =]
lemma mem_maximizingProbMeasuresC_iff {T : X → X} {f : C(X, ℝ)} {μ : ProbabilityMeasure X} :
    μ ∈ maximizingProbMeasuresC T f ↔
      μ ∈ invariantProbMeasures T ∧ ∫ x, f x ∂(μ : Measure X) = maxErgodicAvgC T f :=
  Iff.rfl

private lemma integral_add_const_continuousMap [CompactSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) (f : C(X, ℝ)) (c : ℝ) :
    ∫ x, (f + ContinuousMap.const X c) x ∂(μ : Measure X) =
      (∫ x, f x ∂(μ : Measure X)) + c := by
  change ∫ x, (f x + c) ∂(μ : Measure X) = _
  rw [integral_add (MeasureTheory.integrable_continuousMap f) (integrable_const c)]
  simp only [integral_const, probReal_univ, one_smul]

private lemma bddAbove_image_integral_invariantProbMeasures [CompactSpace X] [BorelSpace X]
    (T : X → X) (f : C(X, ℝ)) :
    BddAbove
      ((fun μ : ProbabilityMeasure X ↦ ∫ x, f x ∂(μ : Measure X)) '' invariantProbMeasures T) := by
  rcases isEmpty_or_nonempty X with hEmpty | _
  · refine ⟨0, ?_⟩
    rintro _ ⟨μ, -, rfl⟩
    exact absurd (nonempty_of_isProbabilityMeasure (μ : Measure X)) (not_nonempty_iff.mpr hEmpty)
  · obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image f.continuous.continuousOn
    refine ⟨M, ?_⟩
    rintro _ ⟨μ, -, rfl⟩
    have hi : ∫ x, f x ∂(μ : Measure X) ≤ ∫ _x : X, M ∂(μ : Measure X) :=
      integral_mono (MeasureTheory.integrable_continuousMap f) (integrable_const M)
        fun x ↦ hM ⟨x, Set.mem_univ x, rfl⟩
    simpa only [integral_const, probReal_univ, one_smul] using hi

/-- The integral of `f : C(X, ℝ)` against any `T`-invariant probability measure is at most
`Dynamics.maxErgodicAvgC T f`. -/
theorem integral_le_maxErgodicAvgC [CompactSpace X] [BorelSpace X] {T : X → X} (f : C(X, ℝ))
    {μ : ProbabilityMeasure X} (hμ : μ ∈ invariantProbMeasures T) :
    ∫ x, f x ∂(μ : Measure X) ≤ maxErgodicAvgC T f :=
  le_csSup (bddAbove_image_integral_invariantProbMeasures T f) ⟨μ, hμ, rfl⟩

/-- Shifting a continuous observable by a constant shifts `Dynamics.maxErgodicAvgC` by the same
constant whenever `invariantProbMeasures T` is nonempty. -/
theorem maxErgodicAvgC_add_const [CompactSpace X] [BorelSpace X] {T : X → X}
    (hne : (invariantProbMeasures T).Nonempty) (f : C(X, ℝ)) (c : ℝ) :
    maxErgodicAvgC T (f + ContinuousMap.const X c) = maxErgodicAvgC T f + c := by
  have hne_f : ((fun μ : ProbabilityMeasure X ↦ ∫ x, f x ∂(μ : Measure X)) ''
      invariantProbMeasures T).Nonempty := hne.image _
  have hne_fc : ((fun μ : ProbabilityMeasure X ↦
      ∫ x, (f + ContinuousMap.const X c) x ∂(μ : Measure X)) ''
      invariantProbMeasures T).Nonempty := hne.image _
  refine le_antisymm ?_ ?_
  · rw [maxErgodicAvgC_def]
    refine csSup_le hne_fc ?_
    rintro _ ⟨μ, hμ, rfl⟩
    dsimp only
    rw [integral_add_const_continuousMap μ f c]
    exact add_le_add_left (integral_le_maxErgodicAvgC f hμ) c
  · have hle : maxErgodicAvgC T f ≤ maxErgodicAvgC T (f + ContinuousMap.const X c) - c := by
      rw [maxErgodicAvgC_def]
      refine csSup_le hne_f ?_
      rintro _ ⟨μ, hμ, rfl⟩
      have hμ_le := integral_le_maxErgodicAvgC (f + ContinuousMap.const X c) hμ
      rw [integral_add_const_continuousMap μ f c] at hμ_le
      linarith
    linarith

/-- Shifting a continuous observable by a constant preserves `Dynamics.maximizingProbMeasuresC`. -/
theorem maximizingProbMeasuresC_add_const [CompactSpace X] [BorelSpace X] (T : X → X)
    (f : C(X, ℝ)) (c : ℝ) :
    maximizingProbMeasuresC T (f + ContinuousMap.const X c) = maximizingProbMeasuresC T f := by
  ext μ
  simp only [mem_maximizingProbMeasuresC_iff]
  refine and_congr_right fun hμ ↦ ?_
  rw [integral_add_const_continuousMap μ f c, maxErgodicAvgC_add_const ⟨μ, hμ⟩ f c, add_left_inj]

/-- Every continuous self-map `T` on a nonempty compact Hausdorff Borel space and every observable
`f : C(X, ℝ)` admits an ergodic maximizing probability measure. -/
theorem nonempty_ergodicProbMeasures_inter_maximizingProbMeasuresC
    [CompactSpace X] [T2Space X] [Nonempty X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) (f : C(X, ℝ)) :
    (ergodicProbMeasures T ∩ maximizingProbMeasuresC T f).Nonempty := by
  let τ : C(X, X) := ⟨T, hT⟩
  obtain ⟨μ, hμ_erg, -, hμ_prob, hμ_int⟩ :=
    MeasureTheory.exists_ergodic_regular_isProbabilityMeasure_integral_eq_ergodicUpperEnvelope τ f
  have hset :
      (fun ν : ProbabilityMeasure X ↦ ∫ x, f x ∂(ν : Measure X)) '' invariantProbMeasures T =
        {r : ℝ | ∃ m : Measure X, MeasurePreserving τ m m ∧ IsProbabilityMeasure m ∧
          r = ∫ x, f x ∂m} := by
    ext r
    simp only [Set.mem_image, mem_invariantProbMeasures_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨ν, hν, hr⟩ ↦ ⟨(ν : Measure X), hν, inferInstance, hr.symm⟩,
      fun ⟨m, hm, hm_prob, hr⟩ ↦ ⟨⟨m, hm_prob⟩, hm, hr.symm⟩⟩
  have hsup : maxErgodicAvgC T f =
      PositiveLinearMap.ergodicUpperEnvelope (ContinuousMap.koopman τ) 1 f := by
    rw [maxErgodicAvgC_def, hset]
    exact MeasureTheory.sSup_integral_measurePreserving_eq_ergodicUpperEnvelope τ f
  exact ⟨⟨μ, hμ_prob⟩, hμ_erg, hμ_erg.toMeasurePreserving, hμ_int.trans hsup.symm⟩

/-- Every continuous self-map `T` on a nonempty compact Hausdorff Borel space and every observable
`f : C(X, ℝ)` admits a maximizing invariant probability measure. -/
theorem nonempty_maximizingProbMeasuresC
    [CompactSpace X] [T2Space X] [Nonempty X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) (f : C(X, ℝ)) :
    (maximizingProbMeasuresC T f).Nonempty :=
  (nonempty_ergodicProbMeasures_inter_maximizingProbMeasuresC hT f).imp fun _ h ↦ h.2

/-- The topological support of a probability measure is closed. -/
theorem isClosed_support_measure (μ : ProbabilityMeasure X) :
    IsClosed (μ : Measure X).support :=
  Measure.isClosed_support

end ContinuousErgodicOptimization

section CompactMetricSupport

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma continuous_integral_continuousMap_prob (f : C(X, ℝ)) :
    Continuous (fun μ : ProbabilityMeasure X ↦ ∫ x, f x ∂(μ : Measure X)) := by
  let g : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact f
  have hg : (fun μ : ProbabilityMeasure X ↦ ∫ x, f x ∂(μ : Measure X)) =
      fun μ : ProbabilityMeasure X ↦ ∫ x, g x ∂(μ : Measure X) := rfl
  rw [hg]
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction g

/-- Weak-$*$ compactness of `Dynamics.maximizingProbMeasuresC T f` on a compact metric Borel
space. -/
theorem isCompact_maximizingProbMeasuresC {T : X → X} (hT : Continuous T) (f : C(X, ℝ)) :
    IsCompact (maximizingProbMeasuresC T f) := by
  have heq : maximizingProbMeasuresC T f =
      invariantProbMeasures T ∩
        {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = maxErgodicAvgC T f} := rfl
  rw [heq]
  exact (isCompact_invariantProbMeasures hT).inter_right
    (isClosed_eq (continuous_integral_continuousMap_prob f) continuous_const)

omit [BorelSpace X] in
/-- The topological support of any probability measure on a compact metric space is nonempty. -/
theorem nonempty_support_probMeasure (μ : ProbabilityMeasure X) :
    (μ : Measure X).support.Nonempty :=
  Measure.nonempty_support (IsProbabilityMeasure.ne_zero (μ : Measure X))

omit [BorelSpace X] in
/-- For any closed subset `Y` of a compact metric space and any probability measure `μ`,
`supp μ ⊆ Y` if and only if `μ(Yᶜ) = 0`. -/
theorem support_subset_iff_compl_eq_zero (μ : ProbabilityMeasure X) {Y : Set X} (hY : IsClosed Y) :
    (μ : Measure X).support ⊆ Y ↔ (μ : Measure X) Yᶜ = 0 := by
  refine ⟨fun hsub ↦ ?_, fun h0 ↦ Measure.support_subset_of_isClosed hY h0⟩
  exact measure_mono_null (Set.compl_subset_compl.mpr hsub) Measure.measure_compl_support

/-- For a continuous self-map `T` on a compact metric Borel space, the topological support of any
`T`-invariant probability measure `μ` satisfies `T '' (supp μ) = supp μ`. -/
theorem image_support_eq_of_mem_invariantProbMeasures {T : X → X} (hT : Continuous T)
    {μ : ProbabilityMeasure X} (hμ : μ ∈ invariantProbMeasures T) :
    T '' (μ : Measure X).support = (μ : Measure X).support := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [Measure.support_eq_forall_isOpen] at hx ⊢
    intro U hTxU hU
    have hpre_open : IsOpen (T ⁻¹' U) := hU.preimage hT
    have hpos : 0 < (μ : Measure X) (T ⁻¹' U) := hx (T ⁻¹' U) hTxU hpre_open
    rwa [hμ.measure_preimage hU.measurableSet.nullMeasurableSet] at hpos
  · have hclosed : IsClosed (T '' (μ : Measure X).support) :=
      ((isClosed_support_measure μ).isCompact.image hT).isClosed
    rw [support_subset_iff_compl_eq_zero μ hclosed]
    have hpre_sub : T ⁻¹' (T '' (μ : Measure X).support)ᶜ ⊆ (μ : Measure X).supportᶜ := by
      rw [Set.preimage_compl]
      exact Set.compl_subset_compl.mpr (Set.subset_preimage_image T _)
    have hmeas : MeasurableSet (T '' (μ : Measure X).support)ᶜ := hclosed.isOpen_compl.measurableSet
    rw [← hμ.measure_preimage hmeas.nullMeasurableSet]
    exact measure_mono_null hpre_sub Measure.measure_compl_support

end CompactMetricSupport

/-! ### 2. Morris (2007) Theorem 1 & Proposition 1 -/

section MorrisSubordination

private lemma birkhoffSum_le_sub_inv_mul_sum_indicator
    {X : Type*} {T : X → X} {g : X → ℝ} {U : Set X} {C : ℝ} {N : ℕ}
    (hN : 1 ≤ N)
    (hC : ∀ n : ℕ, ∀ x : X, birkhoffSum T g n x ≤ C)
    (hU : ∀ x ∈ U, birkhoffSum T g N x ≤ -(C + 1)) :
    ∀ L : ℕ, ∀ x : X,
      birkhoffSum T g L x ≤
        C - (N : ℝ)⁻¹ * ∑ i ∈ Finset.range (L + 1 - N), U.indicator (1 : X → ℝ) (T^[i] x) := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro x
    classical
    set M : ℕ := L + 1 - N
    by_cases hex : ∃ i < M, T^[i] x ∈ U
    · -- Step 1: Split the orbit at the first hit `k < M` of `U` and apply the IH to the tail `R`.
      let k : ℕ := Nat.find hex
      have hk_spec : k < M ∧ T^[k] x ∈ U := Nat.find_spec hex
      have hk_lt : k < M := hk_spec.1
      have hk_mem : T^[k] x ∈ U := hk_spec.2
      have hk_min : ∀ i < k, T^[i] x ∉ U := fun i hi hmem ↦
        Nat.find_min hex hi ⟨hi.trans hk_lt, hmem⟩
      set R : ℕ := L - (k + N)
      have hR_lt : R < L := by omega
      have hL_eq : k + N + R = L := by omega
      have hR_sub : R + 1 - N = M - (k + N) := by omega
      have hsplit : birkhoffSum T g L x =
          birkhoffSum T g k x + birkhoffSum T g N (T^[k] x) +
            birkhoffSum T g R (T^[k + N] x) := by
        rw [← hL_eq, birkhoffSum_add_right_apply, birkhoffSum_add_right_apply]
      have h1 : birkhoffSum T g k x ≤ C := hC k x
      have h2 : birkhoffSum T g N (T^[k] x) ≤ -(C + 1) := hU _ hk_mem
      have h3 := ih R hR_lt (T^[k + N] x)
      -- Step 2: Bound the indicator sum over `[0, M)` by `N` plus the shifted tail indicator sum.
      let φ : ℕ → ℝ := fun i ↦ U.indicator (1 : X → ℝ) (T^[i] x)
      have hφ_le_one : ∀ i : ℕ, φ i ≤ 1 := fun i ↦ by
        by_cases hi : T^[i] x ∈ U <;> simp [φ, hi]
      have hico_le : ∀ a b : ℕ, ∑ i ∈ Finset.Ico a b, φ i ≤ ((b - a : ℕ) : ℝ) := fun a b ↦
        calc ∑ i ∈ Finset.Ico a b, φ i
            ≤ ∑ _i ∈ Finset.Ico a b, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hφ_le_one i
          _ = ((b - a : ℕ) : ℝ) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      have hsum_zero : ∑ i ∈ Finset.range k, φ i = 0 :=
        Finset.sum_eq_zero fun i hi ↦
          Set.indicator_of_notMem (hk_min i (Finset.mem_range.mp hi)) _
      have hshift_eq :
          ∑ j ∈ Finset.range (R + 1 - N), U.indicator (1 : X → ℝ) (T^[j] (T^[k + N] x)) =
            ∑ j ∈ Finset.range (M - (k + N)), φ (k + N + j) := by
        rw [hR_sub]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [φ]
        rw [← Function.iterate_add_apply, add_comm j (k + N)]
      have hsum_bound :
          ∑ i ∈ Finset.range M, φ i ≤
            (N : ℝ) + ∑ j ∈ Finset.range (R + 1 - N),
              U.indicator (1 : X → ℝ) (T^[j] (T^[k + N] x)) := by
        rw [← Finset.sum_range_add_sum_Ico φ hk_lt.le, hsum_zero, zero_add, hshift_eq]
        by_cases hkNM : k + N ≤ M
        · rw [← Finset.sum_Ico_consecutive φ (Nat.le_add_right k N) hkNM]
          have hmid : ∑ i ∈ Finset.Ico k (k + N), φ i ≤ (N : ℝ) := by
            simpa only [Nat.add_sub_cancel_left] using hico_le k (k + N)
          have htail : ∑ i ∈ Finset.Ico (k + N) M, φ i =
              ∑ j ∈ Finset.range (M - (k + N)), φ (k + N + j) :=
            Finset.sum_Ico_eq_sum_range φ (k + N) M
          linarith
        · have hzero : M - (k + N) = 0 := by omega
          rw [hzero, Finset.range_zero, Finset.sum_empty, add_zero]
          exact (hico_le k M).trans (by exact_mod_cast (by omega : M - k ≤ N))
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hscaled : (N : ℝ)⁻¹ * ∑ i ∈ Finset.range M, φ i ≤
          1 + (N : ℝ)⁻¹ * ∑ j ∈ Finset.range (R + 1 - N),
            U.indicator (1 : X → ℝ) (T^[j] (T^[k + N] x)) := by
        calc (N : ℝ)⁻¹ * ∑ i ∈ Finset.range M, φ i
            ≤ (N : ℝ)⁻¹ * ((N : ℝ) + ∑ j ∈ Finset.range (R + 1 - N),
                U.indicator (1 : X → ℝ) (T^[j] (T^[k + N] x))) :=
              mul_le_mul_of_nonneg_left hsum_bound (inv_nonneg.mpr hN_pos.le)
          _ = 1 + (N : ℝ)⁻¹ * ∑ j ∈ Finset.range (R + 1 - N),
                U.indicator (1 : X → ℝ) (T^[j] (T^[k + N] x)) := by
              rw [mul_add, inv_mul_cancel₀ hN_pos.ne']
      linarith
    · push Not at hex
      have hsum0 : ∑ i ∈ Finset.range M, U.indicator (1 : X → ℝ) (T^[i] x) = 0 :=
        Finset.sum_eq_zero fun i hi ↦
          Set.indicator_of_notMem (hex i (Finset.mem_range.mp hi)) _
      rw [hsum0, mul_zero, sub_zero]
      exact hC L x

private lemma continuous_birkhoffSum_continuousMap {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : Continuous T) (g : C(X, ℝ)) (n : ℕ) :
    Continuous (fun x : X ↦ birkhoffSum T g n x) := by
  simp only [birkhoffSum]
  fun_prop

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma integral_birkhoffSum_eq_mul_of_mem_invariantProbMeasures
    {T : X → X} (hT : Continuous T) {μ : ProbabilityMeasure X}
    (hμ : μ ∈ invariantProbMeasures T) (f : C(X, ℝ)) (n : ℕ) :
    ∫ x, birkhoffSum T f n x ∂(μ : Measure X) = (n : ℝ) * ∫ x, f x ∂(μ : Measure X) := by
  simp only [birkhoffSum]
  rw [integral_finsetSum]
  · have hterm : ∀ k ∈ Finset.range n,
        ∫ x, f (T^[k] x) ∂(μ : Measure X) = ∫ x, f x ∂(μ : Measure X) := fun k _ ↦ by
      have hk := hμ.iterate k
      rw [← integral_map hk.measurable.aemeasurable f.continuous.aestronglyMeasurable, hk.map_eq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · intro k _
    exact MeasureTheory.integrable_continuousMap
      (⟨fun x ↦ f (T^[k] x), f.continuous.comp (hT.iterate k)⟩ : C(X, ℝ))

/-- **Morris (2007) Theorem 1**: if `T : X → X` is continuous on a compact metric Borel space `X`
and the centered Birkhoff sums `birkhoffSum T f n x - n * maxErgodicAvgC T f` are uniformly
bounded above, then every `T`-invariant probability measure `ν` whose support is contained in the
support of a maximizing measure `μ ∈ maximizingProbMeasuresC T f` is itself maximizing. -/
theorem mem_maximizingProbMeasuresC_of_support_subset_of_bddAbove_birkhoffSum
    {T : X → X} (hT : Continuous T) {f : C(X, ℝ)}
    (hbdd : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x : X,
      birkhoffSum T f n x - (n : ℝ) * maxErgodicAvgC T f ≤ C)
    {μ ν : ProbabilityMeasure X}
    (hμ : μ ∈ maximizingProbMeasuresC T f)
    (hν : ν ∈ invariantProbMeasures T)
    (hsupp : (ν : Measure X).support ⊆ (μ : Measure X).support) :
    ν ∈ maximizingProbMeasuresC T f := by
  refine ⟨hν, ?_⟩
  -- Step 1: Center the observable `g := f - β` so `∫ g dμ = 0` and `S_n g ≤ C` for all `n`.
  let β : ℝ := maxErgodicAvgC T f
  let g : C(X, ℝ) := f + ContinuousMap.const X (-β)
  have hg_birk : ∀ n : ℕ, ∀ x : X, birkhoffSum T g n x = birkhoffSum T f n x - (n : ℝ) * β := by
    intro n x
    simp only [birkhoffSum, g, ContinuousMap.add_apply, ContinuousMap.const_apply,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  obtain ⟨C₀, hC₀⟩ := hbdd
  let C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right C₀ 0
  have hC_all : ∀ n : ℕ, ∀ x : X, birkhoffSum T g n x ≤ C := fun n x ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simpa only [birkhoffSum_zero, Pi.zero_apply] using hC_nonneg
    · rw [hg_birk n x]
      exact (hC₀ n (Nat.pos_of_ne_zero hn0) x).trans (le_max_left C₀ 0)
  have hg_int : ∀ ρ : ProbabilityMeasure X,
      ∫ x, g x ∂(ρ : Measure X) = (∫ x, f x ∂(ρ : Measure X)) - β := fun ρ ↦ by
    rw [integral_add_const_continuousMap ρ f (-β), sub_eq_add_neg]
  have hμ_g : ∫ x, g x ∂(μ : Measure X) = 0 := by
    rw [hg_int μ, hμ.2, sub_self]
  -- Step 2: Assuming `∫ f dν < β`, locate an open set `U` with `μ U > 0` where `S_N g < -(C + 1)`.
  have hν_le : ∫ x, f x ∂(ν : Measure X) ≤ β := integral_le_maxErgodicAvgC f hν
  by_contra hne
  have hν_lt : ∫ x, f x ∂(ν : Measure X) < β := lt_of_le_of_ne hν_le hne
  let ε : ℝ := -(∫ x, g x ∂(ν : Measure X))
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    rw [hg_int ν]
    linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((C + 1) / ε)
  let N : ℕ := N₀ + 1
  have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le N₀)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hNε : C + 1 < (N : ℝ) * ε := by
    have hlt : (C + 1) / ε < (N : ℝ) := hN₀.trans (by push_cast [N]; linarith)
    exact (div_lt_iff₀ hε_pos).mp hlt
  have hSN_cont : Continuous (fun x : X ↦ birkhoffSum T g N x) :=
    continuous_birkhoffSum_continuousMap hT g N
  let SN : C(X, ℝ) := ⟨fun x ↦ birkhoffSum T g N x, hSN_cont⟩
  have hSN_int_ν : ∫ x, birkhoffSum T g N x ∂(ν : Measure X) < -(C + 1) := by
    rw [integral_birkhoffSum_eq_mul_of_mem_invariantProbMeasures hT hν g N]
    have hneg : ∫ x, g x ∂(ν : Measure X) = -ε := by simp only [ε, neg_neg]
    rw [hneg]
    linarith
  have hex_y : ∃ y ∈ (ν : Measure X).support, birkhoffSum T g N y < -(C + 1) := by
    by_contra hall
    push Not at hall
    have hae : ∀ᵐ y ∂(ν : Measure X), -(C + 1) ≤ birkhoffSum T g N y := by
      filter_upwards [Measure.support_mem_ae (μ := (ν : Measure X))] with y hy
      exact hall y hy
    have hmono : ∫ _y : X, -(C + 1) ∂(ν : Measure X) ≤
        ∫ y, birkhoffSum T g N y ∂(ν : Measure X) :=
      integral_mono_ae (integrable_const _) (MeasureTheory.integrable_continuousMap SN) hae
    simp only [integral_const, probReal_univ, one_smul] at hmono
    linarith
  obtain ⟨y, hy_supp, hy_lt⟩ := hex_y
  let U : Set X := {x : X | birkhoffSum T g N x < -(C + 1)}
  have hU_open : IsOpen U := isOpen_lt hSN_cont continuous_const
  have hμU_pos_enn : 0 < (μ : Measure X) U := by
    have hy_μ : y ∈ (μ : Measure X).support := hsupp hy_supp
    rw [Measure.support_eq_forall_isOpen] at hy_μ
    exact hy_μ U hy_lt hU_open
  have hμU_pos : 0 < (μ : Measure X).real U :=
    ENNReal.toReal_pos hμU_pos_enn.ne' (measure_ne_top _ U)
  -- Step 3: Integrate the greedy Birkhoff-sum bound against `μ` for a large horizon `L`.
  have hgreedy := birkhoffSum_le_sub_inv_mul_sum_indicator (U := U) hN1 hC_all
    (fun x hx ↦ le_of_lt hx)
  have hstep_pos : 0 < (N : ℝ)⁻¹ * (μ : Measure X).real U := mul_pos (inv_pos.mpr hN_pos) hμU_pos
  obtain ⟨K, hK⟩ := exists_nat_gt (C / ((N : ℝ)⁻¹ * (μ : Measure X).real U))
  let L : ℕ := K + N
  let SL : C(X, ℝ) := ⟨fun x ↦ birkhoffSum T g L x, continuous_birkhoffSum_continuousMap hT g L⟩
  have hind_eq : ∀ i : ℕ, (fun x : X ↦ U.indicator (1 : X → ℝ) (T^[i] x)) =
      (T^[i] ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) := fun i ↦ by
    ext x
    by_cases hx : T^[i] x ∈ U <;> simp [hx]
  have hind_intble : ∀ i : ℕ,
      Integrable (fun x : X ↦ U.indicator (1 : X → ℝ) (T^[i] x)) (μ : Measure X) := fun i ↦ by
    rw [hind_eq i]
    exact (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator
      ((hU_open.preimage (hT.iterate i)).measurableSet)
  have hind_int : ∀ i : ℕ,
      ∫ x, U.indicator (1 : X → ℝ) (T^[i] x) ∂(μ : Measure X) = (μ : Measure X).real U := fun i ↦ by
    rw [hind_eq i, integral_indicator ((hU_open.preimage (hT.iterate i)).measurableSet),
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      (hμ.1.iterate i).measure_preimage hU_open.measurableSet.nullMeasurableSet, measureReal_def]
  have hrhs_intble : Integrable
      (fun x : X ↦ C - (N : ℝ)⁻¹ * ∑ i ∈ Finset.range (L + 1 - N),
        U.indicator (1 : X → ℝ) (T^[i] x))
      (μ : Measure X) :=
    (integrable_const C).sub
      ((integrable_finsetSum _ fun i _ ↦ hind_intble i).const_mul (N : ℝ)⁻¹)
  have hint_mono :=
    integral_mono (MeasureTheory.integrable_continuousMap SL) hrhs_intble (hgreedy L)
  -- Step 4: Evaluate both integrals to contradict `0 ≤ C - (L + 1 - N) * N⁻¹ * μ(U) < 0`.
  have hlhs_val : ∫ x, SL x ∂(μ : Measure X) = 0 := by
    change ∫ x, birkhoffSum T g L x ∂(μ : Measure X) = 0
    rw [integral_birkhoffSum_eq_mul_of_mem_invariantProbMeasures hT hμ.1 g L, hμ_g, mul_zero]
  have hrhs_val :
      ∫ x, (C - (N : ℝ)⁻¹ * ∑ i ∈ Finset.range (L + 1 - N),
        U.indicator (1 : X → ℝ) (T^[i] x)) ∂(μ : Measure X) =
        C - ((L + 1 - N : ℕ) : ℝ) * ((N : ℝ)⁻¹ * (μ : Measure X).real U) := by
    rw [integral_sub (integrable_const C)
        ((integrable_finsetSum _ fun i _ ↦ hind_intble i).const_mul (N : ℝ)⁻¹),
      integral_const_mul, integral_finsetSum _ fun i _ ↦ hind_intble i]
    simp only [integral_const, probReal_univ, one_smul]
    rw [Finset.sum_congr rfl fun i _ ↦ hind_int i, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    ring
  rw [hlhs_val, hrhs_val] at hint_mono
  have hK_lt : C < ((L + 1 - N : ℕ) : ℝ) * ((N : ℝ)⁻¹ * (μ : Measure X).real U) := by
    have h1 : C / ((N : ℝ)⁻¹ * (μ : Measure X).real U) < ((L + 1 - N : ℕ) : ℝ) := by
      have hKL : K < L + 1 - N := by omega
      exact hK.trans (Nat.cast_lt.mpr hKL)
    exact (div_lt_iff₀ hstep_pos).mp h1
  linarith

private lemma tsum_inv_two_pow_succ_ennreal :
    (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) = 1 := by
  have hpow : (fun k : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) =
      fun k : ℕ ↦ (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ k := funext fun k ↦ pow_succ' _ k
  rw [hpow, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have h2top : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr two_ne_zero
  have h2nz : (2 : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (by norm_num)
  have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ :=
    ENNReal.sub_eq_of_eq_add h2top ENNReal.inv_two_add_inv_two.symm
  rw [hsub, ENNReal.mul_inv_cancel h2nz h2top]

private lemma tsum_inv_two_pow_succ_real :
    (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1)) = 1 := by
  have hpow : (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) =
      fun k : ℕ ↦ (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ k := funext fun k ↦ pow_succ' _ k
  rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  norm_num

/-- **Morris (2007) Proposition 1**: if a continuous observable `f : C(X, ℝ)` satisfies the
subordination property (every `T`-invariant probability measure supported inside the support of
some maximizing measure is itself maximizing), then there exists a nonempty closed `T`-invariant
subset `Y ⊆ X` (`T '' Y = Y`) such that a `T`-invariant probability measure `ν` is maximizing if
and only if `(ν : Measure X).support ⊆ Y`. -/
theorem exists_subordination_set_of_subordination [Nonempty X] {T : X → X} (hT : Continuous T)
    (f : C(X, ℝ))
    (hsub : ∀ μ ∈ maximizingProbMeasuresC T f, ∀ ν ∈ invariantProbMeasures T,
      (ν : Measure X).support ⊆ (μ : Measure X).support → ν ∈ maximizingProbMeasuresC T f) :
    ∃ Y : Set X, IsClosed Y ∧ Y.Nonempty ∧ T '' Y = Y ∧
      ∀ ν ∈ invariantProbMeasures T,
        ν ∈ maximizingProbMeasuresC T f ↔ (ν : Measure X).support ⊆ Y := by
  -- Step 1: Enumerate basic open sets given positive measure by some maximizing measure.
  let B : Set (Set X) := countableBasis X
  let I : Set (Set X) :=
    {U ∈ B | ∃ μ ∈ maximizingProbMeasuresC T f, 0 < (μ : Measure X) U}
  have hI_cnt : I.Countable := (countable_countableBasis X).mono fun _ h ↦ h.1
  have hI_ne : I.Nonempty := by
    obtain ⟨μ₀, hμ₀⟩ := nonempty_maximizingProbMeasuresC hT f
    obtain ⟨x₀, hx₀⟩ := nonempty_support_probMeasure μ₀
    obtain ⟨U₀, hU₀B, hx₀U₀, -⟩ :=
      (isBasis_countableBasis X).mem_nhds_iff.mp (Filter.univ_mem : Set.univ ∈ 𝓝 x₀)
    have hU₀_open : IsOpen U₀ := isOpen_of_mem_countableBasis hU₀B
    rw [Measure.support_eq_forall_isOpen] at hx₀
    exact ⟨U₀, hU₀B, μ₀, hμ₀, hx₀ U₀ hx₀U₀ hU₀_open⟩
  obtain ⟨u, hu_range⟩ := hI_cnt.exists_eq_range hI_ne
  have hu_mem : ∀ k : ℕ, ∃ μ ∈ maximizingProbMeasuresC T f, 0 < (μ : Measure X) (u k) := fun k ↦ by
    have hkI : u k ∈ I := hu_range ▸ Set.mem_range_self k
    exact hkI.2
  choose μ hμ_max hμ_pos using hu_mem
  -- Step 2: Form the dyadic convex combination `μStar = ∑' k, 2^{-(k+1)} μ k` and verify it is
  -- a maximizing `T`-invariant probability measure.
  let w : ℕ → ℝ≥0∞ := fun k ↦ (2 : ℝ≥0∞)⁻¹ ^ (k + 1)
  have hw_pos : ∀ k : ℕ, 0 < w k := fun k ↦
    ENNReal.pow_pos (ENNReal.inv_pos.mpr (by norm_num)) (k + 1)
  let mStar : Measure X := Measure.sum fun k : ℕ ↦ w k • (μ k : Measure X)
  have hmStar_prob : IsProbabilityMeasure mStar := by
    refine ⟨?_⟩
    simp only [mStar, Measure.sum_apply _ MeasurableSet.univ, smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    exact tsum_inv_two_pow_succ_ennreal
  let μStar : ProbabilityMeasure X := ⟨mStar, hmStar_prob⟩
  have hμStar_inv : μStar ∈ invariantProbMeasures T := by
    refine ⟨hT.measurable, ?_⟩
    change mStar.map T = mStar
    rw [Measure.map_sum hT.measurable.aemeasurable]
    congr 1
    ext k s _
    rw [Measure.map_smul (w k) hT.measurable.aemeasurable, (hμ_max k).1.map_eq]
  have hμStar_max : μStar ∈ maximizingProbMeasuresC T f := by
    refine ⟨hμStar_inv, ?_⟩
    change ∫ x, f x ∂mStar = maxErgodicAvgC T f
    rw [integral_sum_measure (MeasureTheory.integrable_continuousMap f)]
    have hterm : ∀ k : ℕ,
        ∫ x, f x ∂(w k • (μ k : Measure X)) =
          ((2 : ℝ)⁻¹ ^ (k + 1)) * maxErgodicAvgC T f := fun k ↦ by
      rw [integral_smul_measure, (hμ_max k).2, smul_eq_mul]
      simp only [w, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    simp_rw [hterm]
    rw [tsum_mul_right, tsum_inv_two_pow_succ_real, one_mul]
  -- Step 3: Take `Y := supp μStar`; every maximizing measure has support in `Y`, and conversely
  -- subordination implies every invariant measure supported in `Y` is maximizing.
  refine ⟨(μStar : Measure X).support, isClosed_support_measure μStar,
    nonempty_support_probMeasure μStar,
    image_support_eq_of_mem_invariantProbMeasures hT hμStar_inv, fun ν hν ↦ ?_⟩
  refine ⟨fun hν_max ↦ ?_, fun hν_sub ↦ hsub μStar hμStar_max ν hν hν_sub⟩
  intro x hx
  rw [Measure.support_eq_forall_isOpen] at hx ⊢
  intro V hxV hV
  obtain ⟨U, hUB, hxU, hUV⟩ := (isBasis_countableBasis X).mem_nhds_iff.mp (hV.mem_nhds hxV)
  have hU_open : IsOpen U := isOpen_of_mem_countableBasis hUB
  have hνU_pos : 0 < (ν : Measure X) U := hx U hxU hU_open
  have hUI : U ∈ I := ⟨hUB, ν, hν_max, hνU_pos⟩
  rw [hu_range] at hUI
  obtain ⟨k, rfl⟩ := hUI
  have hterm_pos : 0 < w k * (μ k : Measure X) (u k) :=
    ENNReal.mul_pos (hw_pos k).ne' (hμ_pos k).ne'
  have hle_sum : w k * (μ k : Measure X) (u k) ≤ (μStar : Measure X) (u k) := by
    change w k * (μ k : Measure X) (u k) ≤ mStar (u k)
    rw [Measure.sum_apply _ hU_open.measurableSet]
    simp only [smul_apply, smul_eq_mul]
    exact le_tsum (fun i ↦ w i * (μ i : Measure X) (u k)) k
  exact hterm_pos.trans_le (hle_sum.trans (measure_mono hUV))

/-- Combination of Morris (2007) Theorem 1 and Proposition 1: if the centered Birkhoff sums of
`f : C(X, ℝ)` are uniformly bounded above, then there exists a nonempty closed `T`-invariant
subordination set `Y` characterizing maximizing measures by `supp ν ⊆ Y`. -/
theorem exists_subordination_set_of_bddAbove_birkhoffSum [Nonempty X] {T : X → X}
    (hT : Continuous T) (f : C(X, ℝ))
    (hbdd : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x : X,
      birkhoffSum T f n x - (n : ℝ) * maxErgodicAvgC T f ≤ C) :
    ∃ Y : Set X, IsClosed Y ∧ Y.Nonempty ∧ T '' Y = Y ∧
      ∀ ν ∈ invariantProbMeasures T,
        ν ∈ maximizingProbMeasuresC T f ↔ (ν : Measure X).support ⊆ Y :=
  exists_subordination_set_of_subordination hT f fun _ hμ _ hν hsupp ↦
    mem_maximizingProbMeasuresC_of_support_subset_of_bddAbove_birkhoffSum hT hbdd hμ hν hsupp

end MorrisSubordination

/-! ### 3. Morris (2010) Lemma 3.4 -/

section MorrisDensity

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma abs_integral_sub_le_dist (ρ : ProbabilityMeasure X) (g h : C(X, ℝ)) :
    |∫ x, g x ∂(ρ : Measure X) - ∫ x, h x ∂(ρ : Measure X)| ≤ dist g h := by
  have hsub : ∫ x, g x ∂(ρ : Measure X) - ∫ x, h x ∂(ρ : Measure X) =
      ∫ x, (g x - h x) ∂(ρ : Measure X) :=
    (integral_sub (MeasureTheory.integrable_continuousMap g)
      (MeasureTheory.integrable_continuousMap h)).symm
  rw [hsub]
  calc |∫ x, (g x - h x) ∂(ρ : Measure X)|
      ≤ ∫ x, |g x - h x| ∂(ρ : Measure X) := abs_integral_le_integral_abs
    _ ≤ ∫ _x : X, dist g h ∂(ρ : Measure X) := by
        refine integral_mono
          ((MeasureTheory.integrable_continuousMap g).sub
            (MeasureTheory.integrable_continuousMap h)).abs
          (integrable_const (dist g h)) fun x ↦ ?_
        simpa only [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := g) (g := h) x
    _ = dist g h := by simp only [integral_const, probReal_univ, one_smul]

/-- **Morris (2010) Lemma 3.4**: for any continuous self-map `T : X → X` of a compact metric Borel
space `X` and any dense subset `D ⊆ C(X, ℝ)`, the ergodic measures maximizing some observable in
`D` are weak-$*$ dense in `Dynamics.ergodicProbMeasures T`. -/
theorem ergodicProbMeasures_subset_closure_maximizing_of_dense {T : X → X} (hT : Continuous T)
    {D : Set C(X, ℝ)} (hD : Dense D) :
    ergodicProbMeasures T ⊆
      closure (ergodicProbMeasures T ∩ ⋃ f ∈ D, maximizingProbMeasuresC T f) := by
  intro μ hμ
  have hNonempty : Nonempty X := nonempty_of_isProbabilityMeasure (μ : Measure X)
  rw [mem_closure_iff]
  intro W hW hμW
  -- Step 1: Pick `h ∈ C(X, ℝ)` uniquely maximized by `μ`, and split on `K := M(X, T) \ W`.
  obtain ⟨h, hh⟩ := exists_continuousMap_unique_maximizer_of_ergodic hT hμ
  let K : Set (ProbabilityMeasure X) := invariantProbMeasures T \ W
  have hK_comp : IsCompact K :=
    (isCompact_invariantProbMeasures hT).inter_right hW.isClosed_compl
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · obtain ⟨g, hgD⟩ := hD.nonempty
    obtain ⟨ν, hν_erg, hν_max⟩ :=
      nonempty_ergodicProbMeasures_inter_maximizingProbMeasuresC hT g
    have hνW : ν ∈ W := by
      by_contra hν_notW
      have hmemK : ν ∈ K := ⟨hν_max.1, hν_notW⟩
      rw [hK_empty] at hmemK
      exact hmemK
    exact ⟨ν, hνW, hν_erg, Set.mem_iUnion₂.mpr ⟨g, hgD, hν_max⟩⟩
  · -- Step 2: Use compactness of `K` to obtain a spectral gap `2δ > 0`, approximate `h` by
    -- `g ∈ D` within `δ`, and deduce every ergodic `g`-maximizer lies in `W`.
    obtain ⟨ν₀, hν₀K, hν₀_max⟩ :=
      hK_comp.exists_isMaxOn hK_ne (continuous_integral_continuousMap_prob h).continuousOn
    have hν₀_ne : ν₀ ≠ μ := fun heq ↦ hν₀K.2 (heq ▸ hμW)
    have hgap : ∫ x, h x ∂(ν₀ : Measure X) < ∫ x, h x ∂(μ : Measure X) :=
      hh ν₀ hν₀K.1 hν₀_ne
    let δ : ℝ := (∫ x, h x ∂(μ : Measure X) - ∫ x, h x ∂(ν₀ : Measure X)) / 2
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      linarith
    obtain ⟨g, hgh_dist, hgD⟩ := Metric.dense_iff.mp hD h δ hδ_pos
    rw [Metric.mem_ball] at hgh_dist
    obtain ⟨ν, hν_erg, hν_max⟩ :=
      nonempty_ergodicProbMeasures_inter_maximizingProbMeasuresC hT g
    have hνW : ν ∈ W := by
      by_contra hν_notW
      have hνK : ν ∈ K := ⟨hν_max.1, hν_notW⟩
      have hν_le : ∫ x, h x ∂(ν : Measure X) ≤ ∫ x, h x ∂(ν₀ : Measure X) := hν₀_max hνK
      have hdiff_ν : |∫ x, g x ∂(ν : Measure X) - ∫ x, h x ∂(ν : Measure X)| < δ :=
        (abs_integral_sub_le_dist ν g h).trans_lt hgh_dist
      have hdiff_μ : |∫ x, g x ∂(μ : Measure X) - ∫ x, h x ∂(μ : Measure X)| < δ :=
        (abs_integral_sub_le_dist μ g h).trans_lt hgh_dist
      have hg_lt : ∫ x, g x ∂(ν : Measure X) < ∫ x, g x ∂(μ : Measure X) := by
        have h1 := (abs_lt.mp hdiff_ν).2
        have h2 := (abs_lt.mp hdiff_μ).1
        dsimp only [δ] at h1 h2
        linarith
      have hμ_le : ∫ x, g x ∂(μ : Measure X) ≤ ∫ x, g x ∂(ν : Measure X) := by
        rw [hν_max.2]
        exact integral_le_maxErgodicAvgC g hμ.toMeasurePreserving
      linarith
    exact ⟨ν, hνW, hν_erg, Set.mem_iUnion₂.mpr ⟨g, hgD, hν_max⟩⟩

end MorrisDensity

/-! ### 4. Sharpness Example on `Bool` -/

section BoolWitnesses

private def boolIndicatorTrue : C(Bool, ℝ) :=
  ⟨fun b ↦ if b then (1 : ℝ) else 0, continuous_of_discreteTopology⟩

private noncomputable def boolDiracProb (b : Bool) : ProbabilityMeasure Bool :=
  ⟨Measure.dirac b, Measure.dirac.isProbabilityMeasure⟩

private lemma compl_singleton_false : ({false} : Set Bool)ᶜ = {true} := by
  ext b; cases b <;> simp

private lemma compl_singleton_true : ({true} : Set Bool)ᶜ = {false} := by
  ext b; cases b <;> simp

private lemma bool_measure_eq_zero_of_real_eq_zero (ν : ProbabilityMeasure Bool) (s : Set Bool)
    (h0 : (ν : Measure Bool).real s = 0) : (ν : Measure Bool) s = 0 :=
  (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)

private lemma support_dirac_bool (b : Bool) :
    (boolDiracProb b : Measure Bool).support = {b} := by
  ext x
  rw [Measure.support_eq_forall_isOpen]
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hpos := hx {x} (Set.mem_singleton x) (isOpen_discrete _)
    change 0 < Measure.dirac b {x} at hpos
    rw [Measure.dirac_apply' _ (measurableSet_singleton x)] at hpos
    by_contra hne
    simp [hne] at hpos
  · intro hx U hxU _
    subst hx
    change 0 < Measure.dirac x U
    rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_mem hxU, Pi.one_apply]
    exact zero_lt_one

private lemma integral_bool_prob (μ : ProbabilityMeasure Bool) (f : C(Bool, ℝ)) :
    ∫ b, f b ∂(μ : Measure Bool) =
      (μ : Measure Bool).real {false} * f false + (μ : Measure Bool).real {true} * f true := by
  have hsplit := integral_add_compl (μ := (μ : Measure Bool)) (measurableSet_singleton false)
    (MeasureTheory.integrable_continuousMap f)
  rw [compl_singleton_false] at hsplit
  have h0 : ∫ b in ({false} : Set Bool), f b ∂(μ : Measure Bool) =
      (μ : Measure Bool).real {false} * f false := by
    have hcon : EqOn f (fun _ ↦ f false) {false} := fun b hb ↦ by
      rw [Set.mem_singleton_iff.mp hb]
    rw [setIntegral_congr_fun (measurableSet_singleton false) hcon, setIntegral_const, smul_eq_mul]
  have h1 : ∫ b in ({true} : Set Bool), f b ∂(μ : Measure Bool) =
      (μ : Measure Bool).real {true} * f true := by
    have hcon : EqOn f (fun _ ↦ f true) {true} := fun b hb ↦ by
      rw [Set.mem_singleton_iff.mp hb]
    rw [setIntegral_congr_fun (measurableSet_singleton true) hcon, setIntegral_const, smul_eq_mul]
  rw [← hsplit, h0, h1]

private lemma bool_prob_real_add (μ : ProbabilityMeasure Bool) :
    (μ : Measure Bool).real {false} + (μ : Measure Bool).real {true} = 1 := by
  have hcompl := measureReal_compl (μ := (μ : Measure Bool)) (measurableSet_singleton false)
  rw [compl_singleton_false, probReal_univ] at hcompl
  linarith

private lemma dirac_ergodic_id_bool (b : Bool) :
    boolDiracProb b ∈ ergodicProbMeasures (id : Bool → Bool) := by
  refine Ergodic.of_preimage_eq (MeasurePreserving.id _) fun s _ _ ↦
    eventuallyEmptyOrUniv_iff'.mpr ?_
  by_cases hb : b ∈ s
  · right
    have h0 : (boolDiracProb b : Measure Bool) sᶜ = 0 := by
      change Measure.dirac b sᶜ = 0
      simp [Measure.dirac_apply' _ MeasurableSet.of_discrete.compl, hb]
    exact ae_eq_univ.mpr h0
  · left
    have h0 : (boolDiracProb b : Measure Bool) s = 0 := by
      change Measure.dirac b s = 0
      simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, hb]
    exact ae_eq_empty.mpr h0

/-- Sharpness example for Morris (2010) Lemma 3.4 on `(Bool, id)`: the nonempty open set
`D = {f : C(Bool, ℝ) | f false < f true}` is not dense in `C(Bool, ℝ)`, and
`ergodicProbMeasures id` is not contained in
`closure (ergodicProbMeasures id ∩ ⋃ f ∈ D, maximizingProbMeasuresC id f)`. -/
theorem bool_id_not_dense_not_subset_closure_maximizing_witness :
    Nontrivial Bool ∧
      ∃ D : Set C(Bool, ℝ), D.Nonempty ∧ IsOpen D ∧ ¬ Dense D ∧
        ¬ (ergodicProbMeasures (id : Bool → Bool) ⊆
          closure (ergodicProbMeasures (id : Bool → Bool) ∩
            ⋃ f ∈ D, maximizingProbMeasuresC (id : Bool → Bool) f)) := by
  let D : Set C(Bool, ℝ) := {f : C(Bool, ℝ) | f false < f true}
  have hD_ne : D.Nonempty := ⟨boolIndicatorTrue, by simp [D, boolIndicatorTrue]⟩
  have hD_open : IsOpen D :=
    isOpen_lt (continuous_eval_const false) (continuous_eval_const true)
  have hD_not_dense : ¬ Dense D := by
    intro hD
    let U : Set C(Bool, ℝ) := {f : C(Bool, ℝ) | f true < f false}
    have hU_open : IsOpen U :=
      isOpen_lt (continuous_eval_const true) (continuous_eval_const false)
    have hU_ne : U.Nonempty :=
      ⟨⟨fun b ↦ if b then (0 : ℝ) else 1, continuous_of_discreteTopology⟩, by simp [U]⟩
    obtain ⟨f, hfU, hfD⟩ := hD.inter_open_nonempty U hU_open hU_ne
    have hlt1 : f true < f false := hfU
    have hlt2 : f false < f true := hfD
    linarith
  have hsub_singleton :
      (ergodicProbMeasures (id : Bool → Bool) ∩
        ⋃ f ∈ D, maximizingProbMeasuresC (id : Bool → Bool) f) ⊆ {boolDiracProb true} := by
    rintro ν ⟨-, hU⟩
    obtain ⟨f, hfD, hν_max⟩ := Set.mem_iUnion₂.mp hU
    rw [Set.mem_singleton_iff]
    have hf_lt : f false < f true := hfD
    have hle_ft : maxErgodicAvgC (id : Bool → Bool) f = f true := by
      refine le_antisymm ?_ ?_
      · rw [maxErgodicAvgC_def]
        refine csSup_le ⟨∫ b, f b ∂(boolDiracProb true : Measure Bool),
          boolDiracProb true, MeasurePreserving.id _, rfl⟩ ?_
        rintro _ ⟨ρ, -, rfl⟩
        dsimp only
        rw [integral_bool_prob ρ f]
        have h1 : (ρ : Measure Bool).real {false} * f false ≤
            (ρ : Measure Bool).real {false} * f true :=
          mul_le_mul_of_nonneg_left hf_lt.le measureReal_nonneg
        have h2 : (ρ : Measure Bool).real {false} * f true +
            (ρ : Measure Bool).real {true} * f true = f true := by
          rw [← add_mul, bool_prob_real_add ρ, one_mul]
        linarith
      · have hdir : ∫ b, f b ∂(boolDiracProb true : Measure Bool) = f true := by
          change ∫ b, f b ∂(Measure.dirac true) = f true
          simp
        rw [← hdir]
        exact integral_le_maxErgodicAvgC f (MeasurePreserving.id _)
    have hν_int : ∫ b, f b ∂(ν : Measure Bool) = f true := hν_max.2.trans hle_ft
    rw [integral_bool_prob ν f] at hν_int
    have hadd := bool_prob_real_add ν
    have hfalse_real : (ν : Measure Bool).real {false} = 0 := by
      have hmul : (ν : Measure Bool).real {false} * (f true - f false) = 0 := by
        linear_combination (f true) * hadd - hν_int
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hf_lt.ne')
    have hfalse_zero : (ν : Measure Bool) {false} = 0 :=
      bool_measure_eq_zero_of_real_eq_zero ν {false} hfalse_real
    apply ProbabilityMeasure.toMeasure_injective
    ext s _
    change (ν : Measure Bool) s = Measure.dirac true s
    rw [Measure.dirac_apply' _ MeasurableSet.of_discrete]
    by_cases ht : true ∈ s
    · rw [Set.indicator_of_mem ht, Pi.one_apply]
      have hsc : sᶜ ⊆ {false} := fun b hb ↦ by
        cases b
        · rfl
        · exact absurd ht hb
      have hsc0 : (ν : Measure Bool) sᶜ = 0 := measure_mono_null hsc hfalse_zero
      have hcompl := measure_compl (μ := (ν : Measure Bool)) MeasurableSet.of_discrete
        (measure_ne_top _ s)
      rw [hsc0, measure_univ] at hcompl
      have h1 : (ν : Measure Bool) s = 1 - (1 - (ν : Measure Bool) s) := by
        rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
      rw [h1, ← hcompl, tsub_zero]
    · rw [Set.indicator_of_notMem ht]
      have hs : s ⊆ {false} := fun b hb ↦ by
        cases b
        · rfl
        · exact absurd hb ht
      exact measure_mono_null hs hfalse_zero
  have hnot_sub : ¬ (ergodicProbMeasures (id : Bool → Bool) ⊆
      closure (ergodicProbMeasures (id : Bool → Bool) ∩
        ⋃ f ∈ D, maximizingProbMeasuresC (id : Bool → Bool) f)) := by
    intro hsub
    have hmem :
        boolDiracProb false ∈ closure ({boolDiracProb true} : Set (ProbabilityMeasure Bool)) :=
      closure_mono hsub_singleton (hsub (dirac_ergodic_id_bool false))
    rw [isClosed_singleton.closure_eq, Set.mem_singleton_iff] at hmem
    have hval := congrArg (fun m : ProbabilityMeasure Bool ↦ (m : Measure Bool) {false}) hmem
    change Measure.dirac false {false} = Measure.dirac true {false} at hval
    simp [Measure.dirac_apply' _ (measurableSet_singleton false)] at hval
  exact ⟨inferInstance, D, hD_ne, hD_open, hD_not_dense, hnot_sub⟩

end BoolWitnesses

end Dynamics
