module

public import PaperLib.Dynamics.Ergodic.EmpiricalMeasure.ClusterSet
public import PaperLib.Dynamics.Ergodic.EmpiricalMeasure.Transitivity
public import PaperLib.Dynamics.Topological.Recurrence

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.Topological.AlmostWeakSpecification
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Approximate Product Property, Minimal-Support Ergodic Density, and Measure Center

Develops the topological and ergodic-theoretic consequences of the approximate product property
(`PaperLib.Dynamics.HasApproxProductProperty`) on a compact metric Borel dynamical system
`(X, T)`:

1. **Minimal-support ergodic measures and uniform recurrence**: defines
   `PaperLib.Dynamics.minimalSupportErgodicProbMeasures`, establishes forward `T`-invariance of
   topological supports of invariant probability measures
   (`PaperLib.Dynamics.mapsTo_support_of_mem_invariantProbMeasures`),
   the union-of-minimal-sets characterization of uniform recurrence
   (`PaperLib.Dynamics.uniformlyRecurrentSet_eq_sUnion_isMinimalSubset`),
   and the baseline inclusion `closure (uniformlyRecurrentSet T) ⊆ measureCenter T`.
2. **Weak-$*$ density of minimal-support ergodic measures and residuality of ergodicity**: proves
   elementary weak-$*$ density of `minimalSupportErgodicProbMeasures T` in
   `invariantProbMeasures T` under `HasApproxProductProperty T` via Krein--Milman convex
   combinations, Birkhoff pointwise averages, block-averaging shadowing estimates, and minimal-set
   ergodic pushforwards, deducing residuality of `ergodicProbMeasures T` in
   `invariantProbMeasures T`.
3. **Measure center and universal empirical saturation**: proves
   `measureCenter T = closure (uniformlyRecurrentSet T)` under `HasApproxProductProperty T`, and
   when `measureCenter T = Set.univ` deduces residuality of full-support ergodic measures in
   `invariantProbMeasures T`, topological transitivity,
   `denseEmpiricalMeasures T = invariantProbMeasures T`, and residuality of
   `supEmpiricalTargetSet T (invariantProbMeasures T)` in `X`.
4. **`[Nontrivial]` concrete witnesses**: positive and sharpness witnesses on `Bool`.

## Main declarations

* `PaperLib.Dynamics.minimalSupportErgodicProbMeasures`,
  `PaperLib.Dynamics.minimalSupportErgodicProbMeasures_def`,
  `PaperLib.Dynamics.mem_minimalSupportErgodicProbMeasures_iff`,
  `PaperLib.Dynamics.minimalSupportErgodicProbMeasures_subset_ergodicProbMeasures`,
  `PaperLib.Dynamics.minimalSupportErgodicProbMeasures_subset_invariantProbMeasures`.
* `PaperLib.Dynamics.mapsTo_support_of_mem_invariantProbMeasures`,
  `PaperLib.Dynamics.uniformlyRecurrentSet_eq_sUnion_isMinimalSubset`,
  `PaperLib.Dynamics.closure_uniformlyRecurrentSet_subset_measureCenter`.
* `PaperLib.Dynamics.closure_minimalSupportErgodicProbMeasures_of_approxProduct`,
  `PaperLib.Dynamics.dense_minimalSupportErgodicProbMeasures_of_approxProduct`,
  `PaperLib.Dynamics.residual_ergodicProbMeasures_of_approxProduct`,
  `PaperLib.Dynamics.measureCenter_eq_closure_uniformlyRecurrentSet_of_approxProduct`.
* `PaperLib.Dynamics.residual_ergodic_inter_fullSupport_of_approxProduct`,
  `PaperLib.Dynamics.isTopologicallyTransitive_of_approxProduct`,
  `PaperLib.Dynamics.denseEmpiricalMeasures_eq_invariant_of_approxProduct`,
  `PaperLib.Dynamics.residual_supEmpiricalTargetSet_invariant_of_approxProduct`.
-/

public section

open Filter MeasureTheory Set Topology Dynamics
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace PaperLib.Dynamics

/-! ### 1. Minimal-Support Ergodic Measures and Uniform Recurrence -/

section MinimalSupportAndRecurrence

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- The set $\mathcal{M}^e_{\min}(X, T)$ of ergodic `T`-invariant Borel probability measures
whose topological support `(ω : Measure X).support` is a minimal closed invariant subset for
`T`. -/
@[expose] def minimalSupportErgodicProbMeasures (T : X → X) : Set (ProbabilityMeasure X) :=
  {ω ∈ ergodicProbMeasures T | IsMinimalSubset T (ω : Measure X).support}

/-- Definitional unfolding of `PaperLib.Dynamics.minimalSupportErgodicProbMeasures`. -/
lemma minimalSupportErgodicProbMeasures_def (T : X → X) :
    minimalSupportErgodicProbMeasures T =
      {ω ∈ ergodicProbMeasures T | IsMinimalSubset T (ω : Measure X).support} := rfl

/-- Membership characterization for `PaperLib.Dynamics.minimalSupportErgodicProbMeasures`. -/
@[simp, grind =]
lemma mem_minimalSupportErgodicProbMeasures_iff {T : X → X} {ω : ProbabilityMeasure X} :
    ω ∈ minimalSupportErgodicProbMeasures T ↔
      ω ∈ ergodicProbMeasures T ∧ IsMinimalSubset T (ω : Measure X).support := Iff.rfl

/-- Every minimal-support ergodic probability measure belongs to `ergodicProbMeasures T`. -/
lemma minimalSupportErgodicProbMeasures_subset_ergodicProbMeasures (T : X → X) :
    minimalSupportErgodicProbMeasures T ⊆ ergodicProbMeasures T := fun _ hω ↦ hω.1

/-- Every minimal-support ergodic probability measure belongs to `invariantProbMeasures T`. -/
lemma minimalSupportErgodicProbMeasures_subset_invariantProbMeasures (T : X → X) :
    minimalSupportErgodicProbMeasures T ⊆ invariantProbMeasures T :=
  (minimalSupportErgodicProbMeasures_subset_ergodicProbMeasures T).trans
    (ergodicProbMeasures_subset_invariantProbMeasures T)

/-- For continuous `T`, the topological support of every `T`-invariant probability measure is
forward `T`-invariant. -/
theorem mapsTo_support_of_mem_invariantProbMeasures [OpensMeasurableSpace X] {T : X → X}
    (hT : Continuous T) {μ : ProbabilityMeasure X} (hμ : μ ∈ invariantProbMeasures T) :
    Set.MapsTo T (μ : Measure X).support (μ : Measure X).support := by
  intro x hx
  rw [Measure.support_eq_forall_isOpen]
  intro U hTxU hU
  have hpre_open : IsOpen (T ⁻¹' U) := hU.preimage hT
  have hpos : 0 < (μ : Measure X) (T ⁻¹' U) :=
    (Measure.mem_support_iff_forall x).mp hx (T ⁻¹' U) (hpre_open.mem_nhds hTxU)
  rwa [hμ.measure_preimage hU.measurableSet.nullMeasurableSet] at hpos

omit [MeasurableSpace X] in
/-- On a compact regular space, the uniformly recurrent set `uniformlyRecurrentSet T` of a
continuous map `T` equals the union of all minimal closed forward-invariant subsets of `X`. -/
theorem uniformlyRecurrentSet_eq_sUnion_isMinimalSubset [CompactSpace X] [RegularSpace X]
    {T : X → X} (hT : Continuous T) :
    uniformlyRecurrentSet T = ⋃₀ {M : Set X | IsMinimalSubset T M} := by
  ext x
  simp only [mem_uniformlyRecurrentSet_iff, mem_sUnion, mem_ofPred_eq]
  refine ⟨fun hx ↦ ?_, fun ⟨M, hM, hxM⟩ ↦ ?_⟩
  · exact ⟨closure (Set.range fun n : ℕ ↦ T^[n] x),
      hx.isMinimalSubset_closure_orbit hT, subset_closure ⟨0, rfl⟩⟩
  · exact hM.isUniformlyRecurrentPt_of_isCompact hT hM.isClosed.isCompact hxM

private lemma exists_ergodicProbMeasure_support_eq_of_isMinimalSubset [CompactSpace X]
    [T2Space X] [BorelSpace X] {T : X → X} (hT : Continuous T) {M : Set X}
    (hM : IsMinimalSubset T M) :
    ∃ ω ∈ ergodicProbMeasures T, (ω : Measure X).support = M := by
  have : CompactSpace M := isCompact_iff_compactSpace.mp hM.isClosed.isCompact
  have : Nonempty M := hM.nonempty.to_subtype
  let T_M : M → M := fun y ↦ ⟨T y.1, hM.mapsTo y.2⟩
  have hT_M : Continuous T_M := (hT.comp continuous_subtype_val).subtype_mk _
  obtain ⟨μ₀, hμ₀_erg, _, hμ₀_prob⟩ :=
    MeasureTheory.exists_ergodic_regular_isProbabilityMeasure ⟨T_M, hT_M⟩
  have hval_meas : Measurable (Subtype.val : M → X) := continuous_subtype_val.measurable
  let ω : ProbabilityMeasure X :=
    ⟨μ₀.map Subtype.val, (Measure.isProbabilityMeasure_map_iff hval_meas.aemeasurable).mpr hμ₀_prob⟩
  have hmp : MeasurePreserving (Subtype.val : M → X) μ₀ (ω : Measure X) :=
    ⟨hval_meas, rfl⟩
  have hcomm : Function.Semiconj (Subtype.val : M → X) T_M T := fun _ ↦ rfl
  have hω_erg : ω ∈ ergodicProbMeasures T :=
    hmp.ergodic_of_ergodic_semiconj hμ₀_erg hT.measurable hcomm
  have hω_inv : ω ∈ invariantProbMeasures T :=
    ergodicProbMeasures_subset_invariantProbMeasures T hω_erg
  have hω_supp_sub : (ω : Measure X).support ⊆ M := by
    refine Measure.support_subset_of_isClosed hM.isClosed ?_
    rw [mem_ae_iff]
    change (μ₀.map Subtype.val) Mᶜ = 0
    rw [Measure.map_apply hval_meas hM.isClosed.isOpen_compl.measurableSet]
    have hpre : (Subtype.val : M → X) ⁻¹' Mᶜ = ∅ := by ext y; simp
    rw [hpre, measure_empty]
  have hμ₀_supp_ne : μ₀.support.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : μ₀ Set.univ = 0 := by
      simpa [hemp] using Measure.measure_compl_support_of_regular (μ := μ₀)
    exact zero_ne_one (h0.symm.trans hμ₀_prob.measure_univ)
  obtain ⟨y₀, hy₀⟩ := hμ₀_supp_ne
  have hy₀_supp : (y₀ : X) ∈ (ω : Measure X).support := by
    rw [Measure.support_eq_forall_isOpen]
    intro U hy₀U hUo
    change 0 < (μ₀.map Subtype.val) U
    rw [Measure.map_apply hval_meas hUo.measurableSet]
    exact (Measure.mem_support_iff_forall y₀).mp hy₀ _
      ((hUo.preimage continuous_subtype_val).mem_nhds hy₀U)
  exact ⟨ω, hω_erg, hM.eq_of_subset hω_supp_sub ⟨y₀, hy₀_supp⟩ Measure.isClosed_support
    (mapsTo_support_of_mem_invariantProbMeasures hT hω_inv)⟩

/-- On a compact Hausdorff Borel space, the closure of `uniformlyRecurrentSet T` is contained in
`measureCenter T` for every continuous map `T : X → X`. -/
theorem closure_uniformlyRecurrentSet_subset_measureCenter [CompactSpace X] [T2Space X]
    [BorelSpace X] {T : X → X} (hT : Continuous T) :
    closure (uniformlyRecurrentSet T) ⊆ measureCenter T := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_measureCenter T)
  have hx_min : IsMinimalSubset T (closure (Set.range fun n : ℕ ↦ T^[n] x)) :=
    hx.isMinimalSubset_closure_orbit hT
  obtain ⟨ω, hω_erg, hω_supp⟩ :=
    exists_ergodicProbMeasure_support_eq_of_isMinimalSubset hT hx_min
  exact measure_support_subset_measureCenter
    (ergodicProbMeasures_subset_invariantProbMeasures T hω_erg)
    (hω_supp ▸ subset_closure ⟨0, rfl⟩)

end MinimalSupportAndRecurrence

/-! ### 2. Weak-$*$ Density of Minimal-Support Ergodic Measures Under `ApPP` -/

section ApproxProductDensity

private lemma tsum_two_pow_inv_add_one : ∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + 1) = 1 := by
  have h1 : ∀ i : ℕ, (2 : ℝ)⁻¹ ^ (i + 1) = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ i := fun i ↦ pow_succ' _ i
  simp_rw [h1, tsum_mul_left]
  rw [show (∑' i : ℕ, (2 : ℝ)⁻¹ ^ i) = 2 by simpa only [one_div] using tsum_geometric_two]
  norm_num

private lemma summable_two_pow_inv_add_one : Summable (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1)) :=
  ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 : ℝ)⁻¹).congr
    fun i ↦ (pow_succ' (2 : ℝ)⁻¹ i).symm

private lemma abs_integral_cont_le_one {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {f : C(X, ℝ)} (hf : ‖f‖ ≤ 1)
    (μ : ProbabilityMeasure X) :
    |∫ x, f x ∂(μ : Measure X)| ≤ 1 := by
  calc |∫ x, f x ∂(μ : Measure X)|
      ≤ ∫ x, |f x| ∂(μ : Measure X) := abs_integral_le_integral_abs
    _ ≤ ∫ _x, (1 : ℝ) ∂(μ : Measure X) := by
        refine integral_mono (Continuous.integrable_of_hasCompactSupport
          f.continuous.abs (HasCompactSupport.of_compactSpace _))
          (integrable_const 1) fun x ↦ ?_
        exact (Real.norm_eq_abs (f x) ▸ f.norm_coe_le_norm x).trans hf
    _ = 1 := by simp

private lemma weakStarSeqDist_lt_of_forall_lt {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {γ : ℕ → C(X, ℝ)} (hγ : ∀ i, ‖γ i‖ ≤ 1)
    {ω ν : ProbabilityMeasure X} {K : ℕ} {η : ℝ} (hη : 0 < η)
    (hK_tail : (2 : ℝ)⁻¹ ^ K < η / 2)
    (hhead : ∀ s ≤ K,
      |∫ x, γ s x ∂(ω : Measure X) - ∫ x, γ s x ∂(ν : Measure X)| < η / 2) :
    weakStarSeqDist γ ω ν < η := by
  let a : ℕ → ℝ := fun i ↦ (2 : ℝ)⁻¹ ^ (i + 1) *
    |∫ x, γ i x ∂(ω : Measure X) - ∫ x, γ i x ∂(ν : Measure X)|
  have ha_summable : Summable a := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
      (summable_two_pow_inv_add_one.mul_right 2)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (abs_sub _ _).trans (by
      linarith [abs_integral_cont_le_one (hγ i) ω, abs_integral_cont_le_one (hγ i) ν])
  have hsplit := (ha_summable.sum_add_tsum_nat_add (K + 1)).symm
  have hhead_sum : ∑ i ∈ Finset.range (K + 1), a i < η / 2 := by
    have hle1 : ∑ i ∈ Finset.range (K + 1), a i <
        ∑ i ∈ Finset.range (K + 1), (2 : ℝ)⁻¹ ^ (i + 1) * (η / 2) := by
      refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos K), ?_⟩
      · exact mul_le_mul_of_nonneg_left
          (hhead i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).le (by positivity)
      · exact mul_lt_mul_of_pos_left (hhead 0 (Nat.zero_le K)) (by positivity)
    have hsum_part : ∑ i ∈ Finset.range (K + 1), (2 : ℝ)⁻¹ ^ (i + 1) < 1 := by
      have hsum_rem : Summable (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + (K + 1) + 1)) :=
        (summable_two_pow_inv_add_one.comp_injective (add_left_injective (K + 1))).congr
          fun _ ↦ rfl
      have hrem : 0 < ∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + (K + 1) + 1) :=
        hsum_rem.tsum_pos (fun _ ↦ by positivity) 0 (by positivity)
      have hfull := (summable_two_pow_inv_add_one.sum_add_tsum_nat_add (K + 1)).symm
      rw [tsum_two_pow_inv_add_one] at hfull
      linarith
    calc ∑ i ∈ Finset.range (K + 1), a i
        < ∑ i ∈ Finset.range (K + 1), (2 : ℝ)⁻¹ ^ (i + 1) * (η / 2) := hle1
      _ = (∑ i ∈ Finset.range (K + 1), (2 : ℝ)⁻¹ ^ (i + 1)) * (η / 2) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (η / 2) := mul_le_mul_of_nonneg_right hsum_part.le (by positivity)
      _ = η / 2 := one_mul _
  have htail_sum : (∑' i : ℕ, a (i + (K + 1))) ≤ (2 : ℝ)⁻¹ ^ K := by
    have hterm_le : ∀ i : ℕ, a (i + (K + 1)) ≤ (2 : ℝ)⁻¹ ^ K * (2 : ℝ)⁻¹ ^ (i + 1) := fun i ↦ by
      have habs : |∫ x, γ (i + (K + 1)) x ∂(ω : Measure X) -
          ∫ x, γ (i + (K + 1)) x ∂(ν : Measure X)| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [abs_integral_cont_le_one (hγ (i + (K + 1))) ω,
          abs_integral_cont_le_one (hγ (i + (K + 1))) ν])
      calc a (i + (K + 1))
          ≤ (2 : ℝ)⁻¹ ^ (i + (K + 1) + 1) * 2 :=
            mul_le_mul_of_nonneg_left habs (by positivity)
        _ = (2 : ℝ)⁻¹ ^ K * (2 : ℝ)⁻¹ ^ (i + 1) := by
            rw [show i + (K + 1) + 1 = K + (i + 1) + 1 by omega, pow_succ, pow_add]; ring
    have hsum_shift : Summable (fun i : ℕ ↦ a (i + (K + 1))) :=
      ha_summable.comp_injective (fun m n h ↦ by omega)
    have hgeom : Summable (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ K * (2 : ℝ)⁻¹ ^ (i + 1)) :=
      summable_two_pow_inv_add_one.mul_left _
    calc ∑' i : ℕ, a (i + (K + 1))
        ≤ ∑' i : ℕ, (2 : ℝ)⁻¹ ^ K * (2 : ℝ)⁻¹ ^ (i + 1) :=
          hsum_shift.tsum_le_tsum hterm_le hgeom
      _ = (2 : ℝ)⁻¹ ^ K * ∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + 1) := tsum_mul_left
      _ = (2 : ℝ)⁻¹ ^ K * 1 := by rw [tsum_two_pow_inv_add_one]
      _ = (2 : ℝ)⁻¹ ^ K := mul_one _
  rw [weakStarSeqDist_def]
  change ∑' i : ℕ, a i < η
  rw [hsplit]
  linarith

private lemma list_flatMap_replicate_sum_map {α β : Type*} (l : List α) (p : α → ℕ) (g : α → β)
    (f : β → ℝ) :
    ((l.flatMap (fun a ↦ List.replicate (p a) (g a))).map f).sum =
      (l.map (fun a ↦ (p a : ℝ) * f (g a))).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate, nsmul_eq_mul, List.map_cons, List.sum_cons, ih]

private lemma exists_list_ergodic_approx {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [HasOuterApproxClosed X] [MeasurableSpace X] [BorelSpace X] {T : X → X}
    (hT : Continuous T) {ν : ProbabilityMeasure X} (hν : ν ∈ invariantProbMeasures T)
    (γ : ℕ → C(X, ℝ)) (hγ : ∀ i, ‖γ i‖ ≤ 1) (K : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (m : ℕ) (_ : 0 < m) (νs : Fin m → ProbabilityMeasure X),
      (∀ i : Fin m, νs i ∈ ergodicProbMeasures T) ∧
      ∀ s ≤ K,
        |(m : ℝ)⁻¹ * ∑ i : Fin m, ∫ x, γ s x ∂(νs i : Measure X) -
          ∫ x, γ s x ∂(ν : Measure X)| < η / 8 := by
  classical
  let : LocallyConvexSpace ℝ (WeakDual ℝ (X →ᵇ ℝ)) := weakDual_locallyConvexSpace (X →ᵇ ℝ)
  let S : Set (WeakDual ℝ (X →ᵇ ℝ)) :=
    ProbabilityMeasure.toWeakDualBCF '' invariantProbMeasures T
  have hS_cpt : IsCompact S := (isCompact_invariantProbMeasures hT).image continuous_toWeakDualBCF
  have hS_conv : Convex ℝ S := convex_toWeakDualBCF_image_invariantProbMeasures T
  have hkm : closure (convexHull ℝ (S.extremePoints ℝ)) = S :=
    closure_convexHull_extremePoints hS_cpt hS_conv
  have hν_cl : ν.toWeakDualBCF ∈ closure (convexHull ℝ (S.extremePoints ℝ)) := by
    rw [hkm]; exact ⟨ν, hν, rfl⟩
  let γb : ℕ → (X →ᵇ ℝ) := fun s ↦ ContinuousMap.equivBoundedOfCompact X ℝ (γ s)
  let U : Set (WeakDual ℝ (X →ᵇ ℝ)) :=
    ⋂ s ∈ Finset.range (K + 1),
      {w : WeakDual ℝ (X →ᵇ ℝ) | |w (γb s) - ν.toWeakDualBCF (γb s)| < η / 16}
  have hU_open : IsOpen U := by
    refine isOpen_biInter_finset fun s _ ↦ ?_
    exact isOpen_lt ((WeakDual.eval_continuous (γb s)).sub continuous_const).abs continuous_const
  have hν_U : ν.toWeakDualBCF ∈ U := by
    simp only [U, mem_iInter, Finset.mem_range, mem_ofPred_eq, sub_self, abs_zero]
    intro _ _; positivity
  obtain ⟨w, hw_U, hw_hull⟩ := mem_closure_iff.mp hν_cl U hU_open hν_U
  rw [convexHull_eq] at hw_hull
  obtain ⟨ι, t, c, z, hc_nonneg, hc_sum, hz_ext, rfl⟩ := hw_hull
  let t' : Finset ι := t.filter (fun a ↦ 0 < c a)
  have ht'_ne : t'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : ∀ a ∈ t, c a = 0 := fun a ha ↦ by
      have hna : a ∉ t' := by rw [hemp]; exact Finset.notMem_empty a
      rw [Finset.mem_filter, not_and] at hna
      exact le_antisymm (not_lt.mp (hna ha)) (hc_nonneg a ha)
    rw [Finset.sum_eq_zero hzero] at hc_sum; norm_num at hc_sum
  have hc_pos : ∀ a ∈ t', 0 < c a := fun _ ha ↦ (Finset.mem_filter.mp ha).2
  have hc'_sum : ∑ a ∈ t', c a = 1 := by
    rw [← hc_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    split_ifs with hpos
    · rfl
    · exact (le_antisymm (not_lt.mp hpos) (hc_nonneg a ha)).symm
  have hσ_ex : ∀ a : t', ∃ σ ∈ ergodicProbMeasures T, σ.toWeakDualBCF = z a.1 := fun a ↦ by
    have ha_t := (Finset.mem_filter.mp a.2).1
    rcases extremePoints_subset (hz_ext a.1 ha_t) with ⟨σ, _, hσ_eq⟩
    exact ⟨σ, mem_ergodicProbMeasures_iff_mem_extremePoints.mpr
      (hσ_eq ▸ hz_ext a.1 ha_t), hσ_eq⟩
  choose σ hσ_erg hσ_eq using hσ_ex
  let r : ℕ := t'.attach.card
  obtain ⟨a₀, ha₀⟩ := ht'_ne
  have hr_pos : 0 < r := Finset.card_pos.mpr ⟨⟨a₀, ha₀⟩, Finset.mem_attach _ _⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((32 * (r : ℝ)) / η + (r : ℝ))
  have hNr_pos : (0 : ℝ) < (N : ℝ) - (r : ℝ) := by
    have : (0 : ℝ) < (32 * (r : ℝ)) / η := by positivity
    linarith
  have hN_gt_r : r < N := by
    have : (r : ℝ) < (N : ℝ) := by
      have : (0 : ℝ) < (32 * (r : ℝ)) / η := by positivity
      linarith
    exact_mod_cast this
  let p : t' → ℕ := fun a ↦ max 1 (Nat.floor ((N : ℝ) * c a.1))
  let L : List (ProbabilityMeasure X) :=
    t'.attach.toList.flatMap (fun a ↦ List.replicate (p a) (σ a))
  let m : ℕ := L.length
  have hm_eq : m = ∑ a ∈ t'.attach, p a := by
    simp only [m, L, List.length_flatMap, List.length_replicate]
    exact Finset.sum_map_toList t'.attach p
  have hm_ge_r : r ≤ m := by
    rw [hm_eq]
    calc r = ∑ _a ∈ t'.attach, 1 := by simp [r]
      _ ≤ ∑ a ∈ t'.attach, p a := Finset.sum_le_sum fun a _ ↦ le_max_left 1 _
  have hm_pos : 0 < m := hr_pos.trans_le hm_ge_r
  have hp_bound : ∀ a : t', |(p a : ℝ) - (N : ℝ) * c a.1| ≤ 1 := fun a ↦ by
    have hc_nn : 0 ≤ (N : ℝ) * c a.1 := mul_nonneg (Nat.cast_nonneg N) (hc_pos a.1 a.2).le
    have hfl_le : (Nat.floor ((N : ℝ) * c a.1) : ℝ) ≤ (N : ℝ) * c a.1 := Nat.floor_le hc_nn
    have hlt_fl : (N : ℝ) * c a.1 - 1 < (Nat.floor ((N : ℝ) * c a.1) : ℝ) := by
      linarith [Nat.lt_floor_add_one ((N : ℝ) * c a.1)]
    by_cases h1 : 1 ≤ Nat.floor ((N : ℝ) * c a.1)
    · rw [show p a = Nat.floor ((N : ℝ) * c a.1) from max_eq_right h1]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hfl0 : Nat.floor ((N : ℝ) * c a.1) = 0 := by omega
      have hNca_lt : (N : ℝ) * c a.1 < 1 := by
        by_contra hge; rw [not_lt] at hge
        have : 1 ≤ Nat.floor ((N : ℝ) * c a.1) := Nat.le_floor (by push_cast; exact hge)
        omega
      have hp_eq : (p a : ℝ) = 1 := by simp [show p a = 1 from max_eq_left (by omega)]
      rw [hp_eq]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hm_diff : |(m : ℝ) - (N : ℝ)| ≤ (r : ℝ) := by
    have hsum_N : ∑ a ∈ t'.attach, (N : ℝ) * c a.1 = (N : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_attach t' c, hc'_sum, mul_one]
    have hm_r : (m : ℝ) = ∑ a ∈ t'.attach, (p a : ℝ) := by
      exact_mod_cast hm_eq
    rw [hm_r, ← hsum_N, ← Finset.sum_sub_distrib]
    calc |∑ a ∈ t'.attach, ((p a : ℝ) - (N : ℝ) * c a.1)|
        ≤ ∑ a ∈ t'.attach, |(p a : ℝ) - (N : ℝ) * c a.1| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ t'.attach, (1 : ℝ) := Finset.sum_le_sum fun a _ ↦ hp_bound a
      _ = (r : ℝ) := by simp [r]
  have hm_ge_Nr : (N : ℝ) - (r : ℝ) ≤ (m : ℝ) := by linarith [(abs_le.mp hm_diff).1]
  have hweights : ∑ a ∈ t'.attach, |(p a : ℝ) / (m : ℝ) - c a.1| < η / 16 := by
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hterm : ∀ a ∈ t'.attach, |(p a : ℝ) / (m : ℝ) - c a.1| ≤
        (m : ℝ)⁻¹ * (1 + (r : ℝ) * c a.1) := fun a _ ↦ by
      rw [show (p a : ℝ) / (m : ℝ) - c a.1 =
          (m : ℝ)⁻¹ * (((p a : ℝ) - (N : ℝ) * c a.1) + ((N : ℝ) - (m : ℝ)) * c a.1) by
            field_simp [hm_pos_r.ne']; ring]
      rw [abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc |((p a : ℝ) - (N : ℝ) * c a.1) + ((N : ℝ) - (m : ℝ)) * c a.1|
          ≤ |(p a : ℝ) - (N : ℝ) * c a.1| + |((N : ℝ) - (m : ℝ)) * c a.1| := abs_add_le _ _
        _ ≤ 1 + |(N : ℝ) - (m : ℝ)| * c a.1 := by
            rw [abs_mul, abs_of_nonneg (hc_pos a.1 a.2).le]; gcongr; exact hp_bound a
        _ ≤ 1 + (r : ℝ) * c a.1 := by
            have hnm : |(N : ℝ) - (m : ℝ)| ≤ (r : ℝ) := abs_sub_comm (m : ℝ) (N : ℝ) ▸ hm_diff
            linarith [mul_le_mul_of_nonneg_right hnm (hc_pos a.1 a.2).le]
    calc ∑ a ∈ t'.attach, |(p a : ℝ) / (m : ℝ) - c a.1|
        ≤ ∑ a ∈ t'.attach, (m : ℝ)⁻¹ * (1 + (r : ℝ) * c a.1) := Finset.sum_le_sum hterm
      _ = (m : ℝ)⁻¹ * ∑ a ∈ t'.attach, (1 + (r : ℝ) * c a.1) := (Finset.mul_sum _ _ _).symm
      _ = (2 * (r : ℝ)) / (m : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
            ← Finset.mul_sum, Finset.sum_attach t' c, hc'_sum, mul_one]; ring
      _ ≤ (2 * (r : ℝ)) / ((N : ℝ) - (r : ℝ)) := by gcongr
      _ < η / 16 := by
          rw [div_lt_div_iff₀ hNr_pos (by norm_num)]
          linarith [(div_lt_iff₀ hη).mp (show (32 * (r : ℝ)) / η < (N : ℝ) - (r : ℝ) by linarith)]
  refine ⟨m, hm_pos, fun i ↦ L[i.1], fun i ↦ ?_, fun s hsK ↦ ?_⟩
  · have hmem : L[i.1] ∈ L := List.getElem_mem i.2
    simp only [L, List.mem_flatMap, Finset.mem_toList, Finset.mem_attach, true_and,
      List.mem_replicate] at hmem
    rcases hmem with ⟨a, _, ha_eq⟩
    dsimp only [L]; rw [ha_eq]; exact hσ_erg a
  · have hw_eval : (t.centerMass c z) (γb s) =
        ∑ a ∈ t'.attach, c a.1 * ∫ x, γ s x ∂(σ a : Measure X) := by
      have htsum : (t.centerMass c z) (γb s) = ∑ a ∈ t, c a * (z a) (γb s) := by
        rw [Finset.centerMass_eq_of_sum_1 t z hc_sum]
        have hsum_eval : ∀ (u : Finset ι) (g : ι → WeakDual ℝ (X →ᵇ ℝ)),
            (∑ a ∈ u, g a) (γb s) = ∑ a ∈ u, (g a) (γb s) := by
          intro u g
          induction u using Finset.induction with
          | empty => simp; rfl
          | insert a s' ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
        rw [hsum_eval t (fun a ↦ c a • z a)]
        refine Finset.sum_congr rfl fun a _ ↦ rfl
      rw [htsum, show ∑ a ∈ t, c a * (z a) (γb s) = ∑ a ∈ t', c a * (z a) (γb s) by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        split_ifs with hp
        · rfl
        · rw [le_antisymm (not_lt.mp hp) (hc_nonneg a ha), zero_mul]]
      rw [← Finset.sum_attach t' fun a ↦ c a * (z a) (γb s)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← hσ_eq a, ProbabilityMeasure.toWeakDualBCF_apply]
      rfl
    have hL_eval : (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ x, γ s x ∂(L[i.1] : Measure X) =
        ∑ a ∈ t'.attach, ((p a : ℝ) / (m : ℝ)) * ∫ x, γ s x ∂(σ a : Measure X) := by
      have hfin : ∑ i : Fin m, ∫ x, γ s x ∂(L[i.1] : Measure X) =
          (L.map (fun μ : ProbabilityMeasure X ↦ ∫ x, γ s x ∂(μ : Measure X))).sum :=
        Fin.sum_univ_fun_getElem L (fun μ : ProbabilityMeasure X ↦ ∫ x, γ s x ∂(μ : Measure X))
      rw [hfin, list_flatMap_replicate_sum_map, Finset.sum_map_toList, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    have hdiff_c : |(∑ a ∈ t'.attach, ((p a : ℝ) / (m : ℝ)) *
          ∫ x, γ s x ∂(σ a : Measure X)) -
          (∑ a ∈ t'.attach, c a.1 * ∫ x, γ s x ∂(σ a : Measure X))| < η / 16 := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ a ∈ t'.attach, (((p a : ℝ) / (m : ℝ)) * ∫ x, γ s x ∂(σ a : Measure X) -
              c a.1 * ∫ x, γ s x ∂(σ a : Measure X))|
          ≤ ∑ a ∈ t'.attach, |((p a : ℝ) / (m : ℝ) - c a.1) *
              ∫ x, γ s x ∂(σ a : Measure X)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun a _ ↦ ?_)
            ring_nf
        _ ≤ ∑ a ∈ t'.attach, |(p a : ℝ) / (m : ℝ) - c a.1| * 1 := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_integral_cont_le_one (hγ s) (σ a))
              (abs_nonneg _)
        _ < η / 16 := by simpa only [mul_one] using hweights
    have hw_close : |(t.centerMass c z) (γb s) - ∫ x, γ s x ∂(ν : Measure X)| < η / 16 := by
      have hmemU := mem_iInter₂.mp hw_U s (Finset.mem_range.mpr (Nat.lt_succ_of_le hsK))
      change |(t.centerMass c z) (γb s) - ν.toWeakDualBCF (γb s)| < η / 16 at hmemU
      rw [ProbabilityMeasure.toWeakDualBCF_apply] at hmemU
      exact hmemU
    rw [hw_eval] at hw_close
    rw [hL_eval]
    calc |(∑ a ∈ t'.attach, ((p a : ℝ) / (m : ℝ)) * ∫ x, γ s x ∂(σ a : Measure X)) -
            ∫ x, γ s x ∂(ν : Measure X)|
        ≤ |(∑ a ∈ t'.attach, ((p a : ℝ) / (m : ℝ)) * ∫ x, γ s x ∂(σ a : Measure X)) -
            ∑ a ∈ t'.attach, c a.1 * ∫ x, γ s x ∂(σ a : Measure X)| +
          |∑ a ∈ t'.attach, c a.1 * ∫ x, γ s x ∂(σ a : Measure X) -
            ∫ x, γ s x ∂(ν : Measure X)| := abs_sub_le _ _ _
      _ < η / 16 + η / 16 := add_lt_add hdiff_c hw_close
      _ = η / 8 := by ring

private lemma sum_Ico_finset_blocks {α : Type*} [AddCommMonoid α] (g : ℕ → α) (h : ℕ → ℕ)
    (hh_mono : ∀ i : ℕ, h i ≤ h (i + 1)) {i₀ k : ℕ} :
    ∑ i ∈ Finset.Ico i₀ (i₀ + k), ∑ j ∈ Finset.Ico (h i) (h (i + 1)), g j =
      ∑ j ∈ Finset.Ico (h i₀) (h (i₀ + k)), g j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hle1 : h i₀ ≤ h (i₀ + k) := by
      clear ih; induction k with
      | zero => exact le_rfl
      | succ k ih' => exact ih'.trans (hh_mono (i₀ + k))
    have hle2 : h (i₀ + k) ≤ h (i₀ + k + 1) := hh_mono (i₀ + k)
    rw [show i₀ + (k + 1) = (i₀ + k) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
      ih, Finset.sum_Ico_consecutive g hle1 hle2]

private lemma window_average_estimate {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} {γ : ℕ → C(X, ℝ)} (hγ : ∀ i, ‖γ i‖ ≤ 1) {K : ℕ} {η ε δ₁ δ₂ : ℝ}
    (hη : 0 < η) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hδ_sum : 2 * δ₁ + 2 * δ₂ < η / 8)
    (hunif : ∀ s ≤ K, ∀ u v : X, dist u v < ε → |γ s u - γ s v| < η / 16)
    {m n M : ℕ} (hm : 0 < m) (hn : 1 ≤ n) (hM_ge : (2 : ℝ) * (n : ℝ) * (1 + δ₂) ≤ (M : ℝ))
    (hM_bdry : (2 * ((m : ℝ) + 1) * (n : ℝ) * (1 + δ₂)) / (M : ℝ) < η / 16)
    [MeasurableSpace X] [OpensMeasurableSpace X] {νs : Fin m → ProbabilityMeasure X}
    {z : Fin m → X}
    (hz_birk : ∀ i : Fin m, ∀ s ≤ K,
      |birkhoffAverage ℝ T (γ s) n (z i) - ∫ x, γ s x ∂(νs i : Measure X)| < η / 16)
    {h : ℕ → ℕ} {y₀ : X} (hh0 : h 0 = 0)
    (hh_step : ∀ i : ℕ, h i + n ≤ h (i + 1) ∧
      ((h (i + 1) : ℝ) - (h i : ℝ)) ≤ (n : ℝ) * (1 + δ₂))
    (hbad : ∀ i : ℕ, ({j : ℕ | j < n ∧
      ε ≤ dist (T^[h i + j] y₀) (T^[j] (z ⟨i % m, Nat.mod_lt i hm⟩))}.ncard : ℝ) ≤
        δ₁ * (n : ℝ)) :
    ∀ (t : ℕ) (s : ℕ), s ≤ K →
      |birkhoffAverage ℝ T (γ s) M (T^[t] y₀) -
        (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ x, γ s x ∂(νs i : Measure X)| < 5 * η / 16 := by
  intro t s hsK
  let Ibar : ℝ := (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ x, γ s x ∂(νs i : Measure X)
  have hIbar_le : |Ibar| ≤ 1 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (m : ℝ)⁻¹ * |∑ i : Fin m, ∫ x, γ s x ∂(νs i : Measure X)|
        ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, |∫ x, γ s x ∂(νs i : Measure X)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, (1 : ℝ) := by
          gcongr with i _; exact abs_integral_cont_le_one (hγ s) (νs i)
      _ = 1 := by simp [hm_pos.ne']
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_ge
  have hM_pos : 0 < M := by exact_mod_cast hM_pos_r
  have hh_ge_mul : ∀ i : ℕ, i * n ≤ h i := fun i ↦ by
    induction i with
    | zero => simp [hh0]
    | succ k ih => have := (hh_step k).1; have : (k + 1) * n = k * n + n := by ring
                   omega
  have hh_mono : ∀ i : ℕ, h i ≤ h (i + 1) := fun i ↦ by have := (hh_step i).1; omega
  have hex_i₀ : ∃ i : ℕ, t ≤ h i :=
    ⟨t, by simpa only [mul_one] using (Nat.mul_le_mul_left t hn).trans (hh_ge_mul t)⟩
  classical
  let i₀ : ℕ := Nat.find hex_i₀
  have hi₀_ge : t ≤ h i₀ := Nat.find_spec hex_i₀
  have hi₀_gap : ((h i₀ : ℝ) - (t : ℝ)) < (n : ℝ) * (1 + δ₂) := by
    rcases Nat.eq_zero_or_pos i₀ with h0 | hpos
    · have ht0 : t = 0 := by have := hi₀_ge; rw [h0, hh0] at this; omega
      rw [h0, hh0, ht0, Nat.cast_zero, sub_zero]; positivity
    · have hprev : h (i₀ - 1) < t :=
        Nat.lt_of_not_ge (Nat.find_min hex_i₀ (Nat.sub_lt hpos Nat.zero_lt_one))
      have hstep := (hh_step (i₀ - 1)).2; rw [Nat.sub_add_cancel hpos] at hstep
      linarith [ (Nat.cast_lt (α := ℝ)).mpr hprev ]
  have hi₁_base : h (i₀ + 1) ≤ t + M := by
    exact_mod_cast (show (h (i₀ + 1) : ℝ) ≤ (t : ℝ) + (M : ℝ) by linarith [(hh_step i₀).2])
  let S₁ := (Finset.range (t + M + 1)).filter (fun i : ℕ ↦ h (i + 1) ≤ t + M)
  have hi₀_S₁ : i₀ ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
    have := hh_ge_mul (i₀ + 1); have := Nat.le_mul_of_pos_right (i₀ + 1) hn; omega), hi₁_base⟩
  let i₁ : ℕ := S₁.max' ⟨i₀, hi₀_S₁⟩
  have hi₀_le_i₁ : i₀ ≤ i₁ := Finset.le_max' S₁ i₀ hi₀_S₁
  have hi₁_le : h (i₁ + 1) ≤ t + M := (Finset.mem_filter.mp (Finset.max'_mem S₁ ⟨i₀, hi₀_S₁⟩)).2
  have hi₁_next : t + M < h (i₁ + 2) := by
    by_contra hle; rw [not_lt] at hle
    have hmem : i₁ + 1 ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have := hh_ge_mul (i₁ + 2); have := Nat.le_mul_of_pos_right (i₁ + 2) hn; omega), hle⟩
    have := Finset.le_max' S₁ (i₁ + 1) hmem; omega
  have hi₁_gap : ((t + M : ℕ) : ℝ) - (h (i₁ + 1) : ℝ) < (n : ℝ) * (1 + δ₂) := by
    linarith [(hh_step (i₁ + 1)).2, (Nat.cast_lt (α := ℝ)).mpr hi₁_next]
  let totalBlocks : ℕ := i₁ + 1 - i₀
  let q : ℕ := totalBlocks / m
  let r : ℕ := totalBlocks % m
  let i₂ : ℕ := i₀ + q * m
  have hqmr : totalBlocks = q * m + r := by dsimp [q, r]; rw [mul_comm, Nat.div_add_mod]
  have hr_lt : r < m := Nat.mod_lt totalBlocks hm
  have hi₂_le : i₂ ≤ i₁ + 1 := by have := hqmr; dsimp only [i₂, totalBlocks] at *; omega
  have hi₀_le_i₂ : i₀ ≤ i₂ := Nat.le_add_right i₀ (q * m)
  have hh_mono_le : ∀ {a b : ℕ}, a ≤ b → h a ≤ h b := fun {a b} hab ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab; induction k with | zero => exact le_rfl | succ k ih => exact ih.trans (hh_mono _)
  have hi₀_le_hi₂ : h i₀ ≤ h i₂ := hh_mono_le hi₀_le_i₂
  have hi₂_le_hi₁ : h i₂ ≤ h (i₁ + 1) := hh_mono_le hi₂_le
  have hi₂_le_tM : h i₂ ≤ t + M := hi₂_le_hi₁.trans hi₁_le
  have hmid_gap : ((h (i₁ + 1) : ℝ) - (h i₂ : ℝ)) ≤ (r : ℝ) * (n : ℝ) * (1 + δ₂) := by
    have hdiff_sum : (h (i₁ + 1) : ℝ) - (h i₂ : ℝ) =
        ∑ i ∈ Finset.Ico i₂ (i₁ + 1), ((h (i + 1) : ℝ) - (h i : ℝ)) := by
      have hcast : i₁ + 1 = i₂ + r := by have := hqmr; dsimp only [i₂, totalBlocks] at *; omega
      rw [hcast]; clear hcast
      induction r with
      | zero => simp
      | succ k ih =>
        rw [show i₂ + (k + 1) = (i₂ + k) + 1 by omega, Finset.sum_Ico_succ_top (by omega), ← ih]
        ring
    rw [hdiff_sum]
    calc ∑ i ∈ Finset.Ico i₂ (i₁ + 1), ((h (i + 1) : ℝ) - (h i : ℝ))
        ≤ ∑ _i ∈ Finset.Ico i₂ (i₁ + 1), (n : ℝ) * (1 + δ₂) :=
          Finset.sum_le_sum fun i _ ↦ (hh_step i).2
      _ = ((i₁ + 1 - i₂ : ℕ) : ℝ) * ((n : ℝ) * (1 + δ₂)) := by simp [Nat.card_Ico]
      _ = (r : ℝ) * (n : ℝ) * (1 + δ₂) := by
          have : i₁ + 1 - i₂ = r := by have := hqmr; dsimp only [i₂, totalBlocks] at *; omega
          rw [this]; ring
  have hbdry_total : ((h i₀ : ℝ) - (t : ℝ)) + ((t : ℝ) + (M : ℝ) - (h i₂ : ℝ)) <
      ((m : ℝ) + 1) * (n : ℝ) * (1 + δ₂) := by
    have hr_le : (r : ℝ) ≤ (m : ℝ) - 1 := by
      have : (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show r + 1 ≤ m from hr_lt)
      linarith
    have hi₁_gap' : (t : ℝ) + (M : ℝ) - (h (i₁ + 1) : ℝ) < (n : ℝ) * (1 + δ₂) := by
      simpa only [Nat.cast_add] using hi₁_gap
    calc ((h i₀ : ℝ) - (t : ℝ)) + ((t : ℝ) + (M : ℝ) - (h i₂ : ℝ))
        < (n : ℝ) * (1 + δ₂) + ((n : ℝ) * (1 + δ₂) + (r : ℝ) * (n : ℝ) * (1 + δ₂)) := by
          linarith [hi₀_gap, hi₁_gap', hmid_gap]
      _ ≤ (n : ℝ) * (1 + δ₂) + ((n : ℝ) * (1 + δ₂) + ((m : ℝ) - 1) * (n : ℝ) * (1 + δ₂)) := by
          gcongr
      _ = ((m : ℝ) + 1) * (n : ℝ) * (1 + δ₂) := by ring
  let bFun : ℕ → ℝ := fun k ↦ γ s (T^[k] y₀) - Ibar
  have hbFun_le : ∀ k : ℕ, |bFun k| ≤ 2 := fun k ↦ by
    have h1 : |γ s (T^[k] y₀)| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ (γ s).norm_coe_le_norm _).trans (hγ s)
    exact (abs_sub _ _).trans (by linarith)
  have hbirk_eq : birkhoffAverage ℝ T (γ s) M (T^[t] y₀) - Ibar =
      (M : ℝ)⁻¹ * ∑ k ∈ Finset.Ico t (t + M), bFun k := by
    rw [birkhoffAverage, birkhoffSum, smul_eq_mul]
    have hsum_Ico : ∑ k ∈ Finset.Ico t (t + M), γ s (T^[k] y₀) =
        ∑ j ∈ Finset.range M, γ s (T^[j] (T^[t] y₀)) := by
      rw [Finset.sum_Ico_eq_sum_range, show t + M - t = M by omega]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [add_comm t j, Function.iterate_add_apply]
    have hsum_b : ∑ k ∈ Finset.Ico t (t + M), bFun k =
        (∑ k ∈ Finset.Ico t (t + M), γ s (T^[k] y₀)) - (M : ℝ) * Ibar := by
      simp only [bFun, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico,
        show t + M - t = M by omega, nsmul_eq_mul]
    rw [hsum_b, hsum_Ico, mul_sub, ← mul_assoc, inv_mul_cancel₀ hM_pos_r.ne', one_mul]
  have hsplit_tM : ∑ k ∈ Finset.Ico t (t + M), bFun k =
      (∑ k ∈ Finset.Ico t (h i₀), bFun k) +
      (∑ i ∈ Finset.Ico i₀ i₂, ∑ k ∈ Finset.Ico (h i) (h (i + 1)), bFun k) +
      (∑ k ∈ Finset.Ico (h i₂) (t + M), bFun k) := by
    have h1 := (Finset.sum_Ico_consecutive bFun hi₀_ge hi₀_le_hi₂).symm
    have h2 := (Finset.sum_Ico_consecutive bFun (hi₀_ge.trans hi₀_le_hi₂) hi₂_le_tM).symm
    rw [sum_Ico_finset_blocks bFun h hh_mono]
    linarith
  have hqm_le_M : q * m * n ≤ M := by
    have hlen : q * m * n ≤ h i₂ - h i₀ := by
      have hind : ∀ c : ℕ, h i₀ + c * n ≤ h (i₀ + c) := fun c ↦ by
        induction c with
        | zero => simp
        | succ c ih =>
          rw [show i₀ + (c + 1) = (i₀ + c) + 1 by omega, show (c + 1) * n = c * n + n by ring]
          linarith [(hh_step (i₀ + c)).1, ih]
      have := hind (q * m)
      dsimp [i₂]; omega
    omega
  have hblock_bound : ∀ i : ℕ,
      |∑ k ∈ Finset.Ico (h i) (h (i + 1)), bFun k -
        ((n : ℝ) * ∫ x, γ s x ∂(νs ⟨i % m, Nat.mod_lt i hm⟩ : Measure X) -
          (n : ℝ) * Ibar)| < (n : ℝ) * (2 * δ₁ + 2 * δ₂ + η / 8) := fun i ↦ by
    let idx : Fin m := ⟨i % m, Nat.mod_lt i hm⟩
    have hhi_le : h i + n ≤ h (i + 1) := (hh_step i).1
    have hsplit_b : ∑ k ∈ Finset.Ico (h i) (h (i + 1)), bFun k =
        ∑ k ∈ Finset.Ico (h i) (h i + n), bFun k +
        ∑ k ∈ Finset.Ico (h i + n) (h (i + 1)), bFun k :=
      (Finset.sum_Ico_consecutive bFun (Nat.le_add_right _ _) hhi_le).symm
    have hmain_b : ∑ k ∈ Finset.Ico (h i) (h i + n), bFun k =
        (∑ j ∈ Finset.range n, γ s (T^[h i + j] y₀)) - (n : ℝ) * Ibar := by
      rw [Finset.sum_Ico_eq_sum_range, show h i + n - h i = n by omega]
      simp only [bFun, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hbad_fin : (((Finset.range n).filter (fun j : ℕ ↦
        ε ≤ dist (T^[h i + j] y₀) (T^[j] (z idx)))).card : ℝ) ≤ δ₁ * (n : ℝ) := by
      have hset : {j : ℕ | j < n ∧
          ε ≤ dist (T^[h i + j] y₀) (T^[j] (z idx))} =
          (((Finset.range n).filter (fun j : ℕ ↦
            ε ≤ dist (T^[h i + j] y₀) (T^[j] (z idx))) : Finset ℕ) : Set ℕ) := by
        ext j; simp
      have hnc := hbad i
      change ({j : ℕ | j < n ∧
        ε ≤ dist (T^[h i + j] y₀) (T^[j] (z idx))}.ncard : ℝ) ≤ δ₁ * (n : ℝ) at hnc
      rwa [hset, Set.ncard_coe_finset] at hnc
    let B := (Finset.range n).filter (fun j : ℕ ↦ ε ≤ dist (T^[h i + j] y₀) (T^[j] (z idx)))
    let G := (Finset.range n).filter (fun j : ℕ ↦ ¬ ε ≤ dist (T^[h i + j] y₀) (T^[j] (z idx)))
    have hBG_disj : Disjoint B G := Finset.disjoint_left.mpr fun j hj1 hj2 ↦
      (Finset.mem_filter.mp hj2).2 (Finset.mem_filter.mp hj1).2
    have hBG_un : B ∪ G = Finset.range n := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, B, G]; tauto
    have hdiff_y : |∑ j ∈ Finset.range n, (γ s (T^[h i + j] y₀) - γ s (T^[j] (z idx)))| ≤
        2 * δ₁ * (n : ℝ) + (η / 16) * (n : ℝ) := by
      have hsum_BG : ∑ j ∈ Finset.range n, (γ s (T^[h i + j] y₀) - γ s (T^[j] (z idx))) =
          (∑ j ∈ B, (γ s (T^[h i + j] y₀) - γ s (T^[j] (z idx)))) +
          (∑ j ∈ G, (γ s (T^[h i + j] y₀) - γ s (T^[j] (z idx)))) := by
        rw [← hBG_un, Finset.sum_union hBG_disj]
      rw [hsum_BG]
      have hB_est : |∑ j ∈ B, (γ s (T^[h i + j] y₀) - γ s (T^[j] (z idx)))| ≤
          2 * δ₁ * (n : ℝ) := by
        calc |∑ j ∈ B, (γ s (T^[h i + j] y₀) - γ s (T^[j] (z idx)))|
            ≤ ∑ j ∈ B, |γ s (T^[h i + j] y₀) - γ s (T^[j] (z idx))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ B, (2 : ℝ) := Finset.sum_le_sum fun j _ ↦ (abs_sub _ _).trans (by
              linarith [(Real.norm_eq_abs _ ▸ (γ s).norm_coe_le_norm (T^[h i + j] y₀)).trans
                  (hγ s),
                (Real.norm_eq_abs _ ▸ (γ s).norm_coe_le_norm (T^[j] (z idx))).trans (hγ s)])
          _ = 2 * (B.card : ℝ) := by simp [mul_comm]
          _ ≤ 2 * (δ₁ * (n : ℝ)) := mul_le_mul_of_nonneg_left hbad_fin (by norm_num)
          _ = 2 * δ₁ * (n : ℝ) := by ring
      have hG_est : |∑ j ∈ G, (γ s (T^[h i + j] y₀) - γ s (T^[j] (z idx)))| ≤
          (η / 16) * (n : ℝ) := by
        calc |∑ j ∈ G, (γ s (T^[h i + j] y₀) - γ s (T^[j] (z idx)))|
            ≤ ∑ j ∈ G, |γ s (T^[h i + j] y₀) - γ s (T^[j] (z idx))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ G, (η / 16) := Finset.sum_le_sum fun j hj ↦ (hunif s hsK _ _
              (not_le.mp (Finset.mem_filter.mp hj).2)).le
          _ = (G.card : ℝ) * (η / 16) := by simp
          _ ≤ (n : ℝ) * (η / 16) := by
              gcongr
              exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
                (Finset.card_range n)
          _ = (η / 16) * (n : ℝ) := mul_comm _ _
      exact (abs_add_le _ _).trans (add_le_add hB_est hG_est)
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hbirk_z : |∑ j ∈ Finset.range n, γ s (T^[j] (z idx)) -
        (n : ℝ) * ∫ x, γ s x ∂(νs idx : Measure X)| < (n : ℝ) * (η / 16) := by
      have hbd := hz_birk idx s hsK
      rw [birkhoffAverage, birkhoffSum, smul_eq_mul] at hbd
      have hmul := mul_lt_mul_of_pos_left hbd hn_pos_r
      have heq : (n : ℝ) * |((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, γ s (T^[j] (z idx))) -
          ∫ x, γ s x ∂(νs idx : Measure X)| =
          |∑ j ∈ Finset.range n, γ s (T^[j] (z idx)) -
            (n : ℝ) * ∫ x, γ s x ∂(νs idx : Measure X)| := by
        calc (n : ℝ) * |((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, γ s (T^[j] (z idx))) -
              ∫ x, γ s x ∂(νs idx : Measure X)|
            = |(n : ℝ)| * |((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, γ s (T^[j] (z idx))) -
              ∫ x, γ s x ∂(νs idx : Measure X)| := by rw [abs_of_pos hn_pos_r]
          _ = |(n : ℝ) * (((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, γ s (T^[j] (z idx))) -
              ∫ x, γ s x ∂(νs idx : Measure X))| := (abs_mul _ _).symm
          _ = |∑ j ∈ Finset.range n, γ s (T^[j] (z idx)) -
              (n : ℝ) * ∫ x, γ s x ∂(νs idx : Measure X)| := by
                congr 1; field_simp [hn_pos_r.ne']
      rwa [heq] at hmul
    have htail_b : |∑ k ∈ Finset.Ico (h i + n) (h (i + 1)), bFun k| ≤ 2 * δ₂ * (n : ℝ) := by
      have hlen_r : ((h (i + 1) - (h i + n) : ℕ) : ℝ) ≤ δ₂ * (n : ℝ) := by
        rw [Nat.cast_sub hhi_le, Nat.cast_add]; linarith [(hh_step i).2]
      calc |∑ k ∈ Finset.Ico (h i + n) (h (i + 1)), bFun k|
          ≤ ∑ k ∈ Finset.Ico (h i + n) (h (i + 1)), |bFun k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.Ico (h i + n) (h (i + 1)), (2 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ hbFun_le k
        _ = 2 * ((h (i + 1) - (h i + n) : ℕ) : ℝ) := by simp [Nat.card_Ico, mul_comm]
        _ ≤ 2 * (δ₂ * (n : ℝ)) := mul_le_mul_of_nonneg_left hlen_r (by norm_num)
        _ = 2 * δ₂ * (n : ℝ) := by ring
    have halg : ∑ k ∈ Finset.Ico (h i) (h (i + 1)), bFun k -
        ((n : ℝ) * ∫ x, γ s x ∂(νs idx : Measure X) - (n : ℝ) * Ibar) =
        (∑ j ∈ Finset.range n, (γ s (T^[h i + j] y₀) - γ s (T^[j] (z idx)))) +
        (∑ j ∈ Finset.range n, γ s (T^[j] (z idx)) -
          (n : ℝ) * ∫ x, γ s x ∂(νs idx : Measure X)) +
        ∑ k ∈ Finset.Ico (h i + n) (h (i + 1)), bFun k := by
      have hdiff_sum : ∑ j ∈ Finset.range n, (γ s (T^[h i + j] y₀) - γ s (T^[j] (z idx))) =
          (∑ j ∈ Finset.range n, γ s (T^[h i + j] y₀)) -
          ∑ j ∈ Finset.range n, γ s (T^[j] (z idx)) := Finset.sum_sub_distrib _ _
      rw [hsplit_b, hmain_b, hdiff_sum]; ring
    rw [halg]
    calc |(∑ j ∈ Finset.range n, (γ s (T^[h i + j] y₀) - γ s (T^[j] (z idx)))) +
            (∑ j ∈ Finset.range n, γ s (T^[j] (z idx)) -
              (n : ℝ) * ∫ x, γ s x ∂(νs idx : Measure X)) +
            ∑ k ∈ Finset.Ico (h i + n) (h (i + 1)), bFun k|
        ≤ |∑ j ∈ Finset.range n, (γ s (T^[h i + j] y₀) - γ s (T^[j] (z idx)))| +
          |∑ j ∈ Finset.range n, γ s (T^[j] (z idx)) -
            (n : ℝ) * ∫ x, γ s x ∂(νs idx : Measure X)| +
          |∑ k ∈ Finset.Ico (h i + n) (h (i + 1)), bFun k| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ < (2 * δ₁ * (n : ℝ) + (η / 16) * (n : ℝ)) + (n : ℝ) * (η / 16) + 2 * δ₂ * (n : ℝ) := by
          linarith [hdiff_y, hbirk_z, htail_b]
      _ = (n : ℝ) * (2 * δ₁ + 2 * δ₂ + η / 8) := by ring
  have hsum_Ibar : ∑ i ∈ Finset.Ico i₀ i₂,
      ((n : ℝ) * ∫ x, γ s x ∂(νs ⟨i % m, Nat.mod_lt i hm⟩ : Measure X) - (n : ℝ) * Ibar) = 0 := by
    have hdecomp : ∑ i ∈ Finset.Ico i₀ i₂,
        ((n : ℝ) * ∫ x, γ s x ∂(νs ⟨i % m, Nat.mod_lt i hm⟩ : Measure X) - (n : ℝ) * Ibar) =
        ∑ c ∈ Finset.range q, ∑ b ∈ Finset.range m,
          ((n : ℝ) * ∫ x, γ s x ∂(νs ⟨(i₀ + c * m + b) % m, Nat.mod_lt _ hm⟩ : Measure X) -
            (n : ℝ) * Ibar) := by
      have hbi : ∑ c ∈ Finset.range q, ∑ b ∈ Finset.range m,
          ((n : ℝ) * ∫ x, γ s x ∂(νs ⟨(i₀ + c * m + b) % m, Nat.mod_lt _ hm⟩ : Measure X) -
            (n : ℝ) * Ibar) =
          ∑ k ∈ Finset.range (q * m),
            ((n : ℝ) * ∫ x, γ s x ∂(νs ⟨(i₀ + k) % m, Nat.mod_lt _ hm⟩ : Measure X) -
              (n : ℝ) * Ibar) := by
        rw [← Finset.sum_product']
        refine Finset.sum_nbij (fun p : ℕ × ℕ ↦ p.1 * m + p.2) ?_ ?_ ?_ ?_
        · intro ⟨c, b⟩ hp
          simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
          nlinarith
        · intro ⟨c₁, b₁⟩ h₁ ⟨c₂, b₂⟩ h₂ heq
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h₁ h₂
          have hqeq : c₁ = c₂ := by
            have hdiv := congrArg (· / m) heq
            dsimp only at hdiv
            rw [mul_comm c₁ m, Nat.mul_add_div hm, Nat.div_eq_of_lt h₁.2, add_zero,
              mul_comm c₂ m, Nat.mul_add_div hm, Nat.div_eq_of_lt h₂.2, add_zero] at hdiv
            exact hdiv
          subst hqeq
          ext; · rfl
          · dsimp only at heq ⊢; omega
        · intro k hk
          simp only [Finset.mem_coe, Finset.mem_range] at hk
          refine ⟨(k / m, k % m), Finset.mem_product.mpr ⟨Finset.mem_range.mpr
            ((Nat.div_lt_iff_lt_mul hm).mpr hk), Finset.mem_range.mpr (Nat.mod_lt k hm)⟩, ?_⟩
          exact Nat.div_add_mod' k m
        · intro ⟨c, b⟩ _; ring_nf
      rw [hbi, show i₂ = i₀ + q * m from rfl, Finset.sum_Ico_eq_sum_range,
        show i₀ + q * m - i₀ = q * m by omega]
    rw [hdecomp]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hperm : ∑ b ∈ Finset.range m,
        ∫ x, γ s x ∂(νs ⟨(i₀ + c * m + b) % m, Nat.mod_lt _ hm⟩ : Measure X) =
        ∑ k : Fin m, ∫ x, γ s x ∂(νs k : Measure X) := by
      have hmod : ∀ x : ℕ, (i₀ + c * m + x) % m = (i₀ % m + x) % m := fun x ↦ by
        rw [add_right_comm i₀ (c * m) x, Nat.add_mul_mod_self_right, Nat.mod_add_mod]
      refine Finset.sum_nbij'
        (fun b : ℕ ↦ (⟨(i₀ + c * m + b) % m, Nat.mod_lt _ hm⟩ : Fin m))
        (fun k : Fin m ↦ (k.1 + m - i₀ % m) % m) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k _; exact Finset.mem_range.mpr (Nat.mod_lt _ hm)
      · intro b hb
        have hbm : b < m := Finset.mem_range.mp hb
        dsimp only
        rw [hmod b]
        let r₀ : ℕ := i₀ % m
        have hr₀ : r₀ < m := Nat.mod_lt i₀ hm
        change ((r₀ + b) % m + m - r₀) % m = b
        by_cases hlt : r₀ + b < m
        · rw [Nat.mod_eq_of_lt hlt, show r₀ + b + m - r₀ = b + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hbm]
        · have hmod_sub : (r₀ + b) % m = r₀ + b - m := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod_sub, show r₀ + b - m + m - r₀ = b by omega, Nat.mod_eq_of_lt hbm]
      · intro k _
        ext; dsimp only
        rw [hmod ((k.1 + m - i₀ % m) % m), Nat.add_mod_mod]
        let r₀ : ℕ := i₀ % m
        have hr₀ : r₀ < m := Nat.mod_lt i₀ hm
        change (r₀ + (k.1 + m - r₀)) % m = k.1
        rw [show r₀ + (k.1 + m - r₀) = k.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
      · intro _ _; rfl
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, hperm]
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    dsimp [Ibar]; field_simp [hm_ne]; ring
  have hmid_bound : |∑ i ∈ Finset.Ico i₀ i₂, ∑ k ∈ Finset.Ico (h i) (h (i + 1)), bFun k| ≤
      (M : ℝ) * (2 * δ₁ + 2 * δ₂ + η / 8) := by
    rw [← sub_zero (∑ i ∈ Finset.Ico i₀ i₂, ∑ k ∈ Finset.Ico (h i) (h (i + 1)), bFun k),
      ← hsum_Ibar, ← Finset.sum_sub_distrib]
    calc |∑ i ∈ Finset.Ico i₀ i₂, (∑ k ∈ Finset.Ico (h i) (h (i + 1)), bFun k -
            ((n : ℝ) * ∫ x, γ s x ∂(νs ⟨i % m, Nat.mod_lt i hm⟩ : Measure X) -
              (n : ℝ) * Ibar))|
        ≤ ∑ i ∈ Finset.Ico i₀ i₂, |∑ k ∈ Finset.Ico (h i) (h (i + 1)), bFun k -
            ((n : ℝ) * ∫ x, γ s x ∂(νs ⟨i % m, Nat.mod_lt i hm⟩ : Measure X) -
              (n : ℝ) * Ibar)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.Ico i₀ i₂, (n : ℝ) * (2 * δ₁ + 2 * δ₂ + η / 8) :=
          Finset.sum_le_sum fun i _ ↦ (hblock_bound i).le
      _ = ((q * m : ℕ) : ℝ) * ((n : ℝ) * (2 * δ₁ + 2 * δ₂ + η / 8)) := by
          simp [Nat.card_Ico, show i₂ - i₀ = q * m by dsimp [i₂]; omega]
      _ = ((q * m * n : ℕ) : ℝ) * (2 * δ₁ + 2 * δ₂ + η / 8) := by push_cast; ring
      _ ≤ (M : ℝ) * (2 * δ₁ + 2 * δ₂ + η / 8) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hqm_le_M) (by positivity)
  have hbdry_sum : |(∑ k ∈ Finset.Ico t (h i₀), bFun k) +
      ∑ k ∈ Finset.Ico (h i₂) (t + M), bFun k| < (M : ℝ) * (η / 16) := by
    have hbd_1 : |∑ k ∈ Finset.Ico t (h i₀), bFun k| ≤ 2 * (h i₀ - t : ℝ) := by
      calc |∑ k ∈ Finset.Ico t (h i₀), bFun k|
          ≤ ∑ k ∈ Finset.Ico t (h i₀), |bFun k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.Ico t (h i₀), (2 : ℝ) := Finset.sum_le_sum fun k _ ↦ hbFun_le k
        _ = 2 * (h i₀ - t : ℝ) := by simp [Nat.card_Ico, Nat.cast_sub hi₀_ge, mul_comm]
    have hbd_2 : |∑ k ∈ Finset.Ico (h i₂) (t + M), bFun k| ≤ 2 * (t + M - h i₂ : ℝ) := by
      calc |∑ k ∈ Finset.Ico (h i₂) (t + M), bFun k|
          ≤ ∑ k ∈ Finset.Ico (h i₂) (t + M), |bFun k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.Ico (h i₂) (t + M), (2 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ hbFun_le k
        _ = 2 * (t + M - h i₂ : ℝ) := by
            simp [Nat.card_Ico, Nat.cast_sub hi₂_le_tM, Nat.cast_add, mul_comm]
    have hM_mul : 2 * (((m : ℝ) + 1) * (n : ℝ) * (1 + δ₂)) < (M : ℝ) * (η / 16) := by
      have := (div_lt_iff₀ hM_pos_r).mp hM_bdry
      linarith
    calc |(∑ k ∈ Finset.Ico t (h i₀), bFun k) + ∑ k ∈ Finset.Ico (h i₂) (t + M), bFun k|
        ≤ |∑ k ∈ Finset.Ico t (h i₀), bFun k| +
          |∑ k ∈ Finset.Ico (h i₂) (t + M), bFun k| := abs_add_le _ _
      _ ≤ 2 * (h i₀ - t : ℝ) + 2 * (t + M - h i₂ : ℝ) := add_le_add hbd_1 hbd_2
      _ = 2 * ((h i₀ - t : ℝ) + (t + M - h i₂ : ℝ)) := by ring
      _ < 2 * (((m : ℝ) + 1) * (n : ℝ) * (1 + δ₂)) := by linarith [hbdry_total]
      _ < (M : ℝ) * (η / 16) := hM_mul
  rw [hbirk_eq, abs_mul, abs_of_nonneg (by positivity), hsplit_tM]
  have htotal : |∑ k ∈ Finset.Ico t (h i₀), bFun k +
      ∑ i ∈ Finset.Ico i₀ i₂, ∑ k ∈ Finset.Ico (h i) (h (i + 1)), bFun k +
      ∑ k ∈ Finset.Ico (h i₂) (t + M), bFun k| <
      (M : ℝ) * (2 * δ₁ + 2 * δ₂ + η / 8 + η / 16) := by
    have hrw : (∑ k ∈ Finset.Ico t (h i₀), bFun k +
        ∑ i ∈ Finset.Ico i₀ i₂, ∑ k ∈ Finset.Ico (h i) (h (i + 1)), bFun k +
        ∑ k ∈ Finset.Ico (h i₂) (t + M), bFun k) =
        (∑ i ∈ Finset.Ico i₀ i₂, ∑ k ∈ Finset.Ico (h i) (h (i + 1)), bFun k) +
        (∑ k ∈ Finset.Ico t (h i₀), bFun k + ∑ k ∈ Finset.Ico (h i₂) (t + M), bFun k) := by ring
    rw [hrw]
    calc |(∑ i ∈ Finset.Ico i₀ i₂, ∑ k ∈ Finset.Ico (h i) (h (i + 1)), bFun k) +
            (∑ k ∈ Finset.Ico t (h i₀), bFun k + ∑ k ∈ Finset.Ico (h i₂) (t + M), bFun k)|
        ≤ |∑ i ∈ Finset.Ico i₀ i₂, ∑ k ∈ Finset.Ico (h i) (h (i + 1)), bFun k| +
          |∑ k ∈ Finset.Ico t (h i₀), bFun k + ∑ k ∈ Finset.Ico (h i₂) (t + M), bFun k| :=
            abs_add_le _ _
      _ < (M : ℝ) * (2 * δ₁ + 2 * δ₂ + η / 8) + (M : ℝ) * (η / 16) :=
          add_lt_add_of_le_of_lt hmid_bound hbdry_sum
      _ = (M : ℝ) * (2 * δ₁ + 2 * δ₂ + η / 8 + η / 16) := by ring
  calc (M : ℝ)⁻¹ * |∑ k ∈ Finset.Ico t (h i₀), bFun k +
          ∑ i ∈ Finset.Ico i₀ i₂, ∑ k ∈ Finset.Ico (h i) (h (i + 1)), bFun k +
          ∑ k ∈ Finset.Ico (h i₂) (t + M), bFun k|
      < (M : ℝ)⁻¹ * ((M : ℝ) * (2 * δ₁ + 2 * δ₂ + η / 8 + η / 16)) :=
        mul_lt_mul_of_pos_left htotal (by positivity)
    _ = 2 * δ₁ + 2 * δ₂ + η / 8 + η / 16 := by
        rw [← mul_assoc, inv_mul_cancel₀ hM_pos_r.ne', one_mul]
    _ < η / 8 + η / 8 + η / 16 := by linarith
    _ = 5 * η / 16 := by ring

/-- Under the approximate product property on a compact metric Borel space, the minimal-support
ergodic probability measures `PaperLib.Dynamics.minimalSupportErgodicProbMeasures T` have
weak-$*$ closure equal to `Dynamics.invariantProbMeasures T`. -/
theorem closure_minimalSupportErgodicProbMeasures_of_approxProduct {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    (happ : HasApproxProductProperty T) :
    closure (minimalSupportErgodicProbMeasures T) = invariantProbMeasures T := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have h1 : minimalSupportErgodicProbMeasures T = ∅ :=
      Set.eq_empty_of_forall_notMem fun μ ↦ hX.elim μ.nonempty.some
    have h2 : invariantProbMeasures T = ∅ :=
      Set.eq_empty_of_forall_notMem fun μ ↦ hX.elim μ.nonempty.some
    rw [h1, h2, closure_empty]
  refine Subset.antisymm (closure_minimal
      (minimalSupportErgodicProbMeasures_subset_invariantProbMeasures T)
      (isClosed_invariantProbMeasures hT)) fun ν hν ↦ ?_
  obtain ⟨γ, hγ_norm, hd⟩ := isWeakStarMetric_weakStarSeqDist (X := X)
  rw [mem_closure_iff]
  intro V hV hνV
  obtain ⟨η, hη, hV_ball⟩ := (hd.mem_nhds_iff ν V).mp (hV.mem_nhds hνV)
  have htend_pow : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨K, hK_all⟩ := eventually_atTop.mp (htend_pow (Iio_mem_nhds (half_pos hη)))
  have hK_tail : (2 : ℝ)⁻¹ ^ K < η / 2 := hK_all K le_rfl
  obtain ⟨m, hm, νs, hνs_erg, hIbar⟩ :=
    exists_list_ergodic_approx hT hν γ (fun i ↦ (hγ_norm i).le) K hη
  have hε_ex : ∀ s : Fin (K + 1), ∃ δ : ℝ, 0 < δ ∧
      ∀ u v : X, dist u v < δ → |γ s.1 u - γ s.1 v| < η / 16 := fun s ↦
    Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (γ s.1).continuous) (η / 16) (by positivity)
  choose εs hεs_pos hεs_spec using hε_ex
  let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty εs
  have hε : 0 < ε := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun s _ ↦ hεs_pos s
  have hunif : ∀ s ≤ K, ∀ u v : X, dist u v < ε → |γ s u - γ s v| < η / 16 := fun s hsK u v huv ↦
    hεs_spec ⟨s, Nat.lt_succ_of_le hsK⟩ u v (huv.trans_le (Finset.inf'_le εs (Finset.mem_univ _)))
  let δ : ℝ := min (1 : ℝ) (η / 40)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_sum : 2 * δ + 2 * δ < η / 8 := by linarith [min_le_right (1 : ℝ) (η / 40)]
  obtain ⟨N₀, hN₀, happ_spec⟩ := happ ε hε δ hδ δ hδ
  have hz_ex : ∀ i : Fin m, ∃ z : X, ∀ s : Fin (K + 1),
      Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T (γ s.1) n z) atTop
        (𝓝 (∫ x, γ s.1 x ∂(νs i : Measure X))) := fun i ↦
    (ae_all_iff.mpr fun s : Fin (K + 1) ↦
      (mem_ergodicProbMeasures_iff.mp (hνs_erg i)).ae_tendsto_birkhoffAverage_integral
        (Continuous.integrable_of_hasCompactSupport (γ s.1).continuous
          (HasCompactSupport.of_compactSpace _))).exists
  choose z hz_lim using hz_ex
  have hN_ex : ∀ p : Fin m × Fin (K + 1), ∃ N₁ : ℕ, ∀ n ≥ N₁,
      |birkhoffAverage ℝ T (γ p.2.1) n (z p.1) -
        ∫ x, γ p.2.1 x ∂(νs p.1 : Measure X)| < η / 16 := fun ⟨i, s⟩ ↦ by
    simpa only [Real.dist_eq] using Metric.tendsto_atTop.mp (hz_lim i s) (η / 16) (by positivity)
  choose Ns hNs using hN_ex
  let n : ℕ := max N₀ (Finset.univ.sup Ns)
  have hn_ge_N₀ : N₀ ≤ n := le_max_left _ _
  have hn_pos : 1 ≤ n := hN₀.trans hn_ge_N₀
  have hz_birk : ∀ i : Fin m, ∀ s ≤ K,
      |birkhoffAverage ℝ T (γ s) n (z i) - ∫ x, γ s x ∂(νs i : Measure X)| < η / 16 :=
    fun i s hsK ↦ hNs (i, ⟨s, Nat.lt_succ_of_le hsK⟩) n
      ((Finset.le_sup (Finset.mem_univ _)).trans (le_max_right _ _))
  let ySeq : ℕ → X := fun k ↦ z ⟨k % m, Nat.mod_lt k hm⟩
  obtain ⟨h, y₀, hh0, hh_step, hbad⟩ := happ_spec n hn_ge_N₀ ySeq
  obtain ⟨M, hM_gt⟩ := exists_nat_gt
    (max (2 * (n : ℝ) * (1 + δ)) ((32 * ((m : ℝ) + 1) * (n : ℝ) * (1 + δ)) / η))
  have hM_ge : 2 * (n : ℝ) * (1 + δ) ≤ (M : ℝ) := (le_max_left _ _).trans hM_gt.le
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_ge
  have hM_bdry : (2 * ((m : ℝ) + 1) * (n : ℝ) * (1 + δ)) / (M : ℝ) < η / 16 := by
    rw [div_lt_div_iff₀ hM_pos_r (by norm_num)]
    linarith [(div_lt_iff₀ hη).mp ((le_max_right _ _).trans_lt hM_gt)]
  have hwin := window_average_estimate (fun i ↦ (hγ_norm i).le) hη hδ hδ hδ_sum hunif
    hm hn_pos hM_ge hM_bdry hz_birk hh0 hh_step (fun i ↦ hbad i)
  let Λ : Set X := closure (Set.range fun t : ℕ ↦ T^[t] y₀)
  have hΛ_ne : Λ.Nonempty := ⟨y₀, subset_closure ⟨0, rfl⟩⟩
  have hΛ_cl : IsClosed Λ := isClosed_closure
  have hΛ_cpt : IsCompact Λ := hΛ_cl.isCompact
  have hΛ_maps : Set.MapsTo T Λ Λ := MapsTo.closure
    (by rintro _ ⟨t, rfl⟩; exact ⟨t + 1, Function.iterate_succ_apply' T t y₀⟩) hT
  have hc_sum : ∀ (s k : ℕ), Continuous fun u : X ↦ ∑ j ∈ Finset.range k, γ s (T^[j] u) := by
    intro s k; induction k with
    | zero => simpa using continuous_const
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      exact Continuous.add ih ((γ s).continuous.comp (hT.iterate k))
  have hc_birk : ∀ s : ℕ, Continuous fun u : X ↦ birkhoffAverage ℝ T (γ s) M u := fun s ↦ by
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    exact continuous_const.mul (hc_sum s M)
  have hΛ_est : ∀ w ∈ Λ, ∀ s ≤ K,
      |birkhoffAverage ℝ T (γ s) M w - ∫ x, γ s x ∂(ν : Measure X)| < η / 2 := by
    intro w hwΛ s hsK
    let avg : C(X, ℝ) := ⟨fun u ↦ birkhoffAverage ℝ T (γ s) M u, hc_birk s⟩
    have hU_open : IsOpen {u : X | |avg u - avg w| < η / 16} :=
      isOpen_lt (avg.continuous.sub continuous_const).abs continuous_const
    obtain ⟨_, hmemU, t, rfl⟩ := mem_closure_iff.mp hwΛ _ hU_open
      (show |avg w - avg w| < η / 16 by rw [sub_self, abs_zero]; positivity)
    have h1 : |avg (T^[t] y₀) - avg w| < η / 16 := hmemU
    have h2 : |avg (T^[t] y₀) - (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ x, γ s x ∂(νs i : Measure X)| <
        5 * η / 16 := hwin t s hsK
    have h3 := hIbar s hsK
    change |avg w - ∫ x, γ s x ∂(ν : Measure X)| < η / 2
    have htri1 := abs_sub_le (avg w) (avg (T^[t] y₀)) (∫ x, γ s x ∂(ν : Measure X))
    rw [abs_sub_comm (avg w) (avg (T^[t] y₀))] at htri1
    have htri2 := abs_sub_le (avg (T^[t] y₀))
      ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ x, γ s x ∂(νs i : Measure X))
      (∫ x, γ s x ∂(ν : Measure X))
    linarith
  obtain ⟨M_min, hM_sub, hM_min⟩ :=
    exists_isMinimalSubset_of_isCompact_isClosed hΛ_cpt hΛ_cl hΛ_ne hΛ_maps
  obtain ⟨ω, hω_erg, hω_supp⟩ := exists_ergodicProbMeasure_support_eq_of_isMinimalSubset hT hM_min
  have hω_min : ω ∈ minimalSupportErgodicProbMeasures T := ⟨hω_erg, hω_supp.symm ▸ hM_min⟩
  have hω_inv : ω ∈ invariantProbMeasures T :=
    ergodicProbMeasures_subset_invariantProbMeasures T hω_erg
  have hω_ae : ∀ᵐ w ∂(ω : Measure X), w ∈ M_min := by
    rw [← hω_supp, ae_iff]; exact Measure.measure_compl_support
  have hω_head : ∀ s ≤ K,
      |∫ x, γ s x ∂(ω : Measure X) - ∫ x, γ s x ∂(ν : Measure X)| < η / 2 := by
    intro s hsK
    have hc_avg : Continuous fun w : X ↦ birkhoffAverage ℝ T (γ s) M w := hc_birk s
    let gFun : C(X, ℝ) :=
      ⟨fun w ↦ |birkhoffAverage ℝ T (γ s) M w - ∫ x, γ s x ∂(ν : Measure X)|,
        (hc_avg.sub continuous_const).abs⟩
    obtain ⟨w₀, hw₀_mem, hw₀_max⟩ :=
      hM_min.isClosed.isCompact.exists_isMaxOn hM_min.nonempty gFun.continuous.continuousOn
    have hc_lt : gFun w₀ < η / 2 := hΛ_est w₀ (hM_sub hw₀_mem) s hsK
    have hint_sum : ∀ k : ℕ, ∫ w, (∑ j ∈ Finset.range k, γ s (T^[j] w)) ∂(ω : Measure X) =
        (k : ℝ) * ∫ x, γ s x ∂(ω : Measure X) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        simp_rw [Finset.sum_range_succ]
        have hc2 : Continuous fun u : X ↦ γ s (T^[k] u) := (γ s).continuous.comp (hT.iterate k)
        rw [integral_add
          (Continuous.integrable_of_hasCompactSupport (hc_sum s k)
            (HasCompactSupport.of_compactSpace _))
          (Continuous.integrable_of_hasCompactSupport hc2
            (HasCompactSupport.of_compactSpace _)), ih]
        have hj_eq : ∫ x, γ s (T^[k] x) ∂(ω : Measure X) = ∫ x, γ s x ∂(ω : Measure X) := by
          have := integral_map (μ := (ω : Measure X)) (hT.iterate k).measurable.aemeasurable
            (γ s).continuous.aestronglyMeasurable
          rw [(hω_inv.iterate k).map_eq] at this; exact this.symm
        rw [hj_eq]; push_cast; ring
    have hint_birk : ∫ w, birkhoffAverage ℝ T (γ s) M w ∂(ω : Measure X) =
        ∫ x, γ s x ∂(ω : Measure X) := by
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
      rw [integral_const_mul, hint_sum M, ← mul_assoc, inv_mul_cancel₀ hM_pos_r.ne', one_mul]
    have hsub_int : ∫ x, γ s x ∂(ω : Measure X) - ∫ x, γ s x ∂(ν : Measure X) =
        ∫ w, (birkhoffAverage ℝ T (γ s) M w - ∫ x, γ s x ∂(ν : Measure X)) ∂(ω : Measure X) := by
      rw [integral_sub (Continuous.integrable_of_hasCompactSupport hc_avg
        (HasCompactSupport.of_compactSpace _)) (integrable_const _), hint_birk, integral_const]
      simp
    have hle_c : |∫ x, γ s x ∂(ω : Measure X) - ∫ x, γ s x ∂(ν : Measure X)| ≤ gFun w₀ := by
      rw [hsub_int]
      calc |∫ w, (birkhoffAverage ℝ T (γ s) M w - ∫ x, γ s x ∂(ν : Measure X)) ∂(ω : Measure X)|
          ≤ ∫ w, gFun w ∂(ω : Measure X) := abs_integral_le_integral_abs
        _ ≤ ∫ _w, gFun w₀ ∂(ω : Measure X) := integral_mono_ae
            (Continuous.integrable_of_hasCompactSupport gFun.continuous
              (HasCompactSupport.of_compactSpace _))
            (integrable_const _) (hω_ae.mono fun w hw ↦ hw₀_max hw)
        _ = gFun w₀ := by simp
    exact hle_c.trans_lt hc_lt
  exact ⟨ω, hV_ball (mem_weakStarBall_iff.mpr (by
    rw [hd.comm]
    exact weakStarSeqDist_lt_of_forall_lt (fun i ↦ (hγ_norm i).le) hη hK_tail hω_head)), hω_min⟩

/-- Subtype-density formulation of
`closure_minimalSupportErgodicProbMeasures_of_approxProduct`: under the approximate product
property on a compact metric Borel space, `minimalSupportErgodicProbMeasures T` is dense in
`invariantProbMeasures T`. -/
theorem dense_minimalSupportErgodicProbMeasures_of_approxProduct {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    (happ : HasApproxProductProperty T) :
    Dense (((↑) : invariantProbMeasures T → ProbabilityMeasure X) ⁻¹'
      minimalSupportErgodicProbMeasures T) := by
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  rintro ⟨ν, hν⟩
  have hν_cl : ν ∈ closure (minimalSupportErgodicProbMeasures T) := by
    rw [closure_minimalSupportErgodicProbMeasures_of_approxProduct hT happ]; exact hν
  rw [mem_closure_iff]
  intro U hU hνU
  obtain ⟨V, hVo, hVeq⟩ := isOpen_induced_iff.mp hU
  have hνV : ν ∈ V := by rw [← hVeq] at hνU; exact hνU
  obtain ⟨ω, hωV, hω_min⟩ := mem_closure_iff.mp hν_cl V hVo hνV
  have hω_inv := minimalSupportErgodicProbMeasures_subset_invariantProbMeasures T hω_min
  exact ⟨⟨ω, hω_inv⟩, hVeq ▸ Set.mem_preimage.mpr hωV, hω_min⟩

/-- Under the approximate product property on a compact metric Borel space,
`ergodicProbMeasures T` is residual in `invariantProbMeasures T`. -/
theorem residual_ergodicProbMeasures_of_approxProduct {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    (happ : HasApproxProductProperty T) :
    (((↑) : invariantProbMeasures T → ProbabilityMeasure X) ⁻¹' ergodicProbMeasures T) ∈
      residual (invariantProbMeasures T) := by
  refine residual_of_dense_Gδ (isGδ_subtype_ergodicProbMeasures hT) ?_
  exact (dense_minimalSupportErgodicProbMeasures_of_approxProduct hT happ).mono
    (Set.preimage_mono (minimalSupportErgodicProbMeasures_subset_ergodicProbMeasures T))

/-- Under the approximate product property on a compact metric Borel space, the measure center
coincides with the closure of the uniformly recurrent set:
`measureCenter T = closure (uniformlyRecurrentSet T)`. -/
theorem measureCenter_eq_closure_uniformlyRecurrentSet_of_approxProduct {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    (happ : HasApproxProductProperty T) :
    measureCenter T = closure (uniformlyRecurrentSet T) := by
  refine Subset.antisymm ?_ (closure_uniformlyRecurrentSet_subset_measureCenter hT)
  rw [measureCenter_def]
  refine closure_minimal (Set.iUnion₂_subset fun μ hμ y hy_supp ↦ ?_) isClosed_closure
  by_contra hy_not
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl y hy_not
  let g : C(X, ℝ) :=
    { toFun := fun z ↦ max 0 (1 - dist z y / r)
      continuous_toFun := continuous_const.max
        (continuous_const.sub ((continuous_id.dist continuous_const).div_const r)) }
  have hg_zero_on : ∀ z ∈ closure (uniformlyRecurrentSet T), g z = 0 := fun z hz ↦ by
    have hnot_ball : z ∉ Metric.ball y r := fun hb ↦ hr_sub hb hz
    rw [Metric.mem_ball, not_lt] at hnot_ball
    exact max_eq_left (by linarith [(one_le_div hr_pos).mpr hnot_ball])
  have hg_vanish : ∀ ω ∈ minimalSupportErgodicProbMeasures T,
      ∫ z, g z ∂(ω : Measure X) = 0 := fun ω hω ↦ by
    have hsupp_sub : (ω : Measure X).support ⊆ closure (uniformlyRecurrentSet T) := by
      refine Subset.trans (fun z hz ↦ ?_) subset_closure
      rw [uniformlyRecurrentSet_eq_sUnion_isMinimalSubset hT, mem_sUnion]
      exact ⟨(ω : Measure X).support, hω.2, hz⟩
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_iff.mpr (Measure.measure_compl_support (μ := (ω : Measure X)))] with z hz
    exact hg_zero_on z (hsupp_sub (by simpa using hz))
  have hμ_cl : μ ∈ closure (minimalSupportErgodicProbMeasures T) := by
    rw [closure_minimalSupportErgodicProbMeasures_of_approxProduct hT happ]; exact hμ
  have hg_cont : Continuous fun ν : ProbabilityMeasure X ↦ ∫ z, g z ∂(ν : Measure X) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (ContinuousMap.equivBoundedOfCompact X ℝ g)
  have hμ_zero : ∫ z, g z ∂(μ : Measure X) = 0 :=
    (isClosed_eq hg_cont continuous_const).closure_subset_iff.mpr hg_vanish hμ_cl
  have hμ_U_pos : 0 < (μ : Measure X) (Metric.ball y (r / 2)) :=
    (Measure.mem_support_iff_forall y).mp hy_supp _
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hr_pos)))
  have hμ_U_real_pos : 0 < (μ : Measure X).real (Metric.ball y (r / 2)) :=
    ENNReal.toReal_pos hμ_U_pos.ne' (measure_ne_top _ _)
  have hg_half : ∀ z ∈ Metric.ball y (r / 2), (1 / 2 : ℝ) ≤ g z := fun z hz ↦ by
    have hdiv : dist z y / r < 1 / 2 := by
      rw [div_lt_div_iff₀ hr_pos (by norm_num)]; linarith [Metric.mem_ball.mp hz]
    exact le_max_of_le_right (by linarith)
  have hset : (1 / 2 : ℝ) * (μ : Measure X).real (Metric.ball y (r / 2)) ≤
      ∫ z in Metric.ball y (r / 2), g z ∂(μ : Measure X) := by
    calc (1 / 2 : ℝ) * (μ : Measure X).real (Metric.ball y (r / 2))
        = ∫ _z in Metric.ball y (r / 2), (1 / 2 : ℝ) ∂(μ : Measure X) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ z in Metric.ball y (r / 2), g z ∂(μ : Measure X) :=
          setIntegral_mono_on (integrable_const _)
            (Continuous.integrable_of_hasCompactSupport g.continuous
              (HasCompactSupport.of_compactSpace _)).integrableOn measurableSet_ball hg_half
  have hle_full : ∫ z in Metric.ball y (r / 2), g z ∂(μ : Measure X) ≤
      ∫ z, g z ∂(μ : Measure X) :=
    setIntegral_le_integral (Continuous.integrable_of_hasCompactSupport g.continuous
      (HasCompactSupport.of_compactSpace _)) (Eventually.of_forall fun _ ↦ le_max_left _ _)
  linarith [mul_pos (show (0 : ℝ) < 1 / 2 by norm_num) hμ_U_real_pos]

end ApproxProductDensity

/-! ### 3. Full-Support Ergodic Residuality and Universal Empirical Saturation -/

section FullSupportAndSaturation

/-- Under the approximate product property and full measure center `measureCenter T = Set.univ`
on a compact metric Borel space, the intersection of ergodic and full-support invariant probability
measures is residual in `invariantProbMeasures T`. -/
theorem residual_ergodic_inter_fullSupport_of_approxProduct {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    (happ : HasApproxProductProperty T) (hC : measureCenter T = Set.univ) :
    (((↑) : invariantProbMeasures T → ProbabilityMeasure X) ⁻¹'
      (ergodicProbMeasures T ∩ fullSupportInvariantProbMeasures T)) ∈
      residual (invariantProbMeasures T) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact Filter.mem_of_superset Filter.univ_mem fun μ _ ↦ hX.elim μ.1.nonempty.some
  rw [Set.preimage_inter]
  exact Filter.inter_mem (residual_ergodicProbMeasures_of_approxProduct hT happ)
    (residual_fullSupportInvariantProbMeasures_of_measureCenter_eq_univ hT hC)

/-- Under the approximate product property and full measure center `measureCenter T = Set.univ`
on a compact metric Borel space, `(X, T)` is topologically transitive. -/
theorem isTopologicallyTransitive_of_approxProduct {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    (happ : HasApproxProductProperty T) (hC : measureCenter T = Set.univ) :
    IsTopologicallyTransitive T := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact isTopologicallyTransitive_iff.mpr fun _ _ _ ⟨x, _⟩ _ _ ↦ hX.elim x
  let _ : Nonempty X := hX
  have := baireSpace_invariantProbMeasures hT
  have : Nonempty (invariantProbMeasures T) :=
    let ⟨μ, hμ⟩ := nonempty_invariantProbMeasures hT; ⟨⟨μ, hμ⟩⟩
  have hres := residual_ergodic_inter_fullSupport_of_approxProduct hT happ hC
  obtain ⟨⟨μ, _⟩, hμ_erg, hμ_full⟩ := (dense_of_mem_residual hres).nonempty
  exact isTopologicallyTransitive_of_ergodic_support_eq_univ hμ_erg hμ_full.2

/-- Under the approximate product property and full measure center `measureCenter T = Set.univ`
on a compact metric Borel space, every invariant probability measure is densely approachable:
`denseEmpiricalMeasures T = invariantProbMeasures T`. -/
theorem denseEmpiricalMeasures_eq_invariant_of_approxProduct {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    (happ : HasApproxProductProperty T) (hC : measureCenter T = Set.univ) :
    denseEmpiricalMeasures T = invariantProbMeasures T := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have h1 : denseEmpiricalMeasures T = ∅ :=
      Set.eq_empty_of_forall_notMem fun μ _ ↦ hX.elim μ.nonempty.some
    have h2 : invariantProbMeasures T = ∅ :=
      Set.eq_empty_of_forall_notMem fun μ _ ↦ hX.elim μ.nonempty.some
    rw [h1, h2]
  let _ : Nonempty X := hX
  refine Subset.antisymm (denseEmpiricalMeasures_subset_invariantProbMeasures T) ?_
  have hsub_dense : ergodicProbMeasures T ∩ fullSupportInvariantProbMeasures T ⊆
      denseEmpiricalMeasures T := by
    rintro μ ⟨hμ_erg, hμ_full⟩
    refine ⟨ergodicProbMeasures_subset_invariantProbMeasures T hμ_erg, fun V hV hμV ↦ ?_⟩
    obtain ⟨γ, hγ_norm, hd⟩ := isWeakStarMetric_weakStarSeqDist (X := X)
    have hae_birk : ∀ᵐ x ∂(μ : Measure X), ∀ i : ℕ,
        Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T (γ i) n x) atTop
          (𝓝 (∫ y, γ i y ∂(μ : Measure X))) :=
      ae_all_iff.mpr fun i ↦
        (mem_ergodicProbMeasures_iff.mp hμ_erg).ae_tendsto_birkhoffAverage_integral
          (Continuous.integrable_of_hasCompactSupport (γ i).continuous
            (HasCompactSupport.of_compactSpace _))
    have hae_lim : ∀ᵐ x ∂(μ : Measure X), Tendsto (empMeasureSeq T x) atTop (𝓝 μ) := by
      filter_upwards [hae_birk] with x hx
      rw [hd.tendsto_iff, Metric.tendsto_atTop]
      intro η hη
      have htend_pow : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨K, hK_tail⟩ := eventually_atTop.mp (htend_pow (Iio_mem_nhds (half_pos hη)))
      have hN_ex : ∀ s : Fin (K + 1), ∃ N : ℕ, ∀ n ≥ N,
          |∫ y, γ s.1 y ∂(empMeasureSeq T x n : Measure X) -
            ∫ y, γ s.1 y ∂(μ : Measure X)| < η / 2 := fun s ↦ by
        have ht : Tendsto (fun n : ℕ ↦ ∫ y, γ s.1 y ∂(empMeasureSeq T x n : Measure X)) atTop
            (𝓝 (∫ y, γ s.1 y ∂(μ : Measure X))) :=
          ((tendsto_add_atTop_iff_nat 1).mpr (hx s.1)).congr fun n ↦
            (integral_empMeasureSeq_eq_birkhoffAverage T x n (γ s.1)).symm
        simpa only [Real.dist_eq] using Metric.tendsto_atTop.mp ht (η / 2) (half_pos hη)
      choose Ns hNs using hN_ex
      refine ⟨Finset.univ.sup Ns, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)]
      exact weakStarSeqDist_lt_of_forall_lt (fun i ↦ (hγ_norm i).le) hη (hK_tail K le_rfl)
        fun s hsK ↦ hNs ⟨s, Nat.lt_succ_of_le hsK⟩ n ((Finset.le_sup (Finset.mem_univ _)).trans hn)
    have hμ_pos : (μ : Measure X).IsOpenPosMeasure :=
      (support_eq_univ_iff_isOpenPosMeasure (μ : Measure X)).mp hμ_full.2
    rw [dense_iff_inter_open]
    intro U hUo hUne
    have hU_pos : 0 < (μ : Measure X) U := hUo.measure_pos _ hUne
    have hnull : (μ : Measure X) {x : X | ¬ Tendsto (empMeasureSeq T x) atTop (𝓝 μ)} = 0 :=
      ae_iff.mp hae_lim
    have hex_x : ∃ x ∈ U, Tendsto (empMeasureSeq T x) atTop (𝓝 μ) := by
      by_contra hnone; push Not at hnone
      exact hU_pos.ne' (measure_mono_null
        (show U ⊆ {x : X | ¬ Tendsto (empMeasureSeq T x) atTop (𝓝 μ)} from hnone) hnull)
    obtain ⟨x, hxU, hx_lim⟩ := hex_x
    have hcl : empMeasureClusterSet T x = {μ} := empMeasureClusterSet_eq_singleton_of_tendsto hx_lim
    exact ⟨x, hxU, μ, hcl ▸ Set.mem_singleton μ, hμV⟩
  have := baireSpace_invariantProbMeasures hT
  have hdense_sub := dense_of_mem_residual
    (residual_ergodic_inter_fullSupport_of_approxProduct hT happ hC)
  intro ν hν
  have hν_cl : ν ∈ closure (ergodicProbMeasures T ∩ fullSupportInvariantProbMeasures T) := by
    rw [mem_closure_iff]
    intro V hVo hνV
    obtain ⟨⟨ω, _⟩, hωV, hω_mem⟩ := hdense_sub.inter_open_nonempty
      (((↑) : invariantProbMeasures T → ProbabilityMeasure X) ⁻¹' V)
      (hVo.preimage continuous_subtype_val) ⟨⟨ν, hν⟩, hνV⟩
    exact ⟨ω, hωV, hω_mem⟩
  exact (isClosed_denseEmpiricalMeasures hT).closure_subset_iff.mpr hsub_dense hν_cl

/-- Under the approximate product property and full measure center `measureCenter T = Set.univ`
on a compact metric Borel space, the upper saturated set
`supEmpiricalTargetSet T (invariantProbMeasures T)` of points whose empirical cluster set is all of
`invariantProbMeasures T` is residual in `X`. -/
theorem residual_supEmpiricalTargetSet_invariant_of_approxProduct {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    (happ : HasApproxProductProperty T) (hC : measureCenter T = Set.univ) :
    supEmpiricalTargetSet T (invariantProbMeasures T) ∈ residual X := by
  rw [← denseEmpiricalMeasures_eq_invariant_of_approxProduct hT happ hC]
  exact residual_supEmpiricalTargetSet_denseEmpiricalMeasures hT

end FullSupportAndSaturation

/-! ### 4. `[Nontrivial]` Concrete Positive and Sharpness Witnesses on `Bool` -/

section Witnesses

private noncomputable def boolUniformMeasure' : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

private noncomputable def boolUniformProb' : ProbabilityMeasure Bool :=
  ⟨boolUniformMeasure', ⟨by
    simp only [boolUniformMeasure', smul_apply, add_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
    rw [← two_mul, mul_one, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩⟩

private noncomputable def boolDiracProb' (b : Bool) : ProbabilityMeasure Bool :=
  ⟨Measure.dirac b, Measure.dirac.isProbabilityMeasure⟩

private lemma boolUniformProb'_ne_dirac (b : Bool) : boolUniformProb' ≠ boolDiracProb' b :=
    fun h ↦ by
  have h1 := congrArg (fun m : ProbabilityMeasure Bool ↦ (m : Measure Bool) {b}) h
  change boolUniformMeasure' {b} = Measure.dirac b {b} at h1
  cases b <;> simp [boolUniformMeasure', Measure.dirac_apply'] at h1

/-- `[Nontrivial]` positive witness on `Bool` equipped with `Dynamics.boolDiscreteMetricSpace`:
`Bool.not` satisfies `HasApproxProductProperty` and `measureCenter Bool.not = Set.univ`, and
realizes every conclusion of the approximate-product theorem: `minimalSupportErgodicProbMeasures`
is dense in `invariantProbMeasures Bool.not`, `ergodicProbMeasures Bool.not` is residual,
`measureCenter Bool.not = closure (uniformlyRecurrentSet Bool.not)`, `Bool.not` is topologically
transitive, `denseEmpiricalMeasures Bool.not = invariantProbMeasures Bool.not`, and
`supEmpiricalTargetSet Bool.not (invariantProbMeasures Bool.not)` is residual in `Bool`. -/
private theorem approxProduct_bool_not_witness :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    Nontrivial Bool ∧ HasApproxProductProperty Bool.not ∧
      measureCenter Bool.not = Set.univ ∧
      closure (minimalSupportErgodicProbMeasures Bool.not) = invariantProbMeasures Bool.not ∧
      (((↑) : invariantProbMeasures Bool.not → ProbabilityMeasure Bool) ⁻¹'
        ergodicProbMeasures Bool.not) ∈ residual (invariantProbMeasures Bool.not) ∧
      measureCenter Bool.not = closure (uniformlyRecurrentSet Bool.not) ∧
      IsTopologicallyTransitive Bool.not ∧
      denseEmpiricalMeasures Bool.not = invariantProbMeasures Bool.not ∧
      supEmpiricalTargetSet Bool.not (invariantProbMeasures Bool.not) ∈ residual Bool := by
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  have hinv : boolUniformProb' ∈ invariantProbMeasures Bool.not := by
    rw [mem_invariantProbMeasures_iff_map_eq (measurable_of_countable _)]
    apply ProbabilityMeasure.toMeasure_injective; rw [ProbabilityMeasure.toMeasure_map]
    change boolUniformMeasure'.map Bool.not = boolUniformMeasure'
    rw [boolUniformMeasure', Measure.map_smul, Measure.map_add _ _ (measurable_of_countable _),
      Measure.map_dirac' (measurable_of_countable _),
      Measure.map_dirac' (measurable_of_countable _), Bool.not_false, Bool.not_true, add_comm]
    exact (measurable_of_countable _).aemeasurable
  have hC : measureCenter Bool.not = Set.univ :=
    Set.eq_univ_of_forall fun b ↦ measure_support_subset_measureCenter hinv
      ((Measure.mem_support_iff_forall b).mpr fun U hU ↦ by
        have hpos : (0 : ℝ≥0∞) < boolUniformMeasure' {b} := by
          cases b <;> simp [boolUniformMeasure', Measure.dirac_apply']
        exact hpos.trans_le (measure_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU))))
  have happ : HasApproxProductProperty Bool.not := by
    intro ε hε δ₁ hδ₁ δ₂ hδ₂
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ₂
    refine ⟨N₀ + 1, by omega, fun n hn y ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (1 : ℝ) ≤ (n : ℝ) * δ₂ := by
      have hdiv : (1 : ℝ) / (n : ℝ) ≤ δ₂ :=
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn)).trans hN₀.le
      rw [div_le_iff₀ hn_pos] at hdiv; linarith
    let h : ℕ → ℕ := Nat.rec 0 fun i hi ↦
      if Bool.not^[hi + n] (y 0) = y (i + 1) then hi + n else hi + n + 1
    have horb : ∀ i : ℕ, Bool.not^[h i] (y 0) = y i := fun i ↦ by
      induction i with
      | zero => rfl
      | succ k _ =>
        change Bool.not^[if Bool.not^[h k + n] (y 0) = y (k + 1) then h k + n else h k + n + 1]
          (y 0) = y (k + 1)
        split_ifs with heq
        · exact heq
        · rw [Function.iterate_succ_apply']
          cases hx : Bool.not^[h k + n] (y 0) <;> cases hy : y (k + 1) <;> simp_all
    refine ⟨h, y 0, rfl, fun i ↦ ⟨?_, ?_⟩, fun i ↦ ?_⟩
    · change h i + n ≤ if Bool.not^[h i + n] (y 0) = y (i + 1) then h i + n else h i + n + 1
      split_ifs <;> omega
    · have hle : h (i + 1) ≤ h i + n + 1 := by
        change (if Bool.not^[h i + n] (y 0) = y (i + 1) then h i + n else h i + n + 1) ≤
          h i + n + 1
        split_ifs <;> omega
      have hle_r : (h (i + 1) : ℝ) ≤ ((h i + n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle
      push_cast at hle_r; linarith
    · have hemp :
          {j : ℕ | j < n ∧ ε ≤ dist (Bool.not^[h i + j] (y 0)) (Bool.not^[j] (y i))} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun j ⟨_, hj⟩ ↦ by
          rw [add_comm, Function.iterate_add_apply, horb i, dist_self] at hj; linarith
      rw [hemp, Set.ncard_empty, Nat.cast_zero]; positivity
  exact ⟨inferInstance, happ, hC,
    closure_minimalSupportErgodicProbMeasures_of_approxProduct continuous_of_discreteTopology happ,
    residual_ergodicProbMeasures_of_approxProduct continuous_of_discreteTopology happ,
    measureCenter_eq_closure_uniformlyRecurrentSet_of_approxProduct
      continuous_of_discreteTopology happ,
    isTopologicallyTransitive_of_approxProduct continuous_of_discreteTopology happ hC,
    denseEmpiricalMeasures_eq_invariant_of_approxProduct continuous_of_discreteTopology happ hC,
    residual_supEmpiricalTargetSet_invariant_of_approxProduct
      continuous_of_discreteTopology happ hC⟩

/-- `[Nontrivial]` sharpness witness on `Bool` equipped with `Dynamics.boolDiscreteMetricSpace`:
1. `id : Bool → Bool` has full measure center `measureCenter id = Set.univ`, yet violates
   `HasApproxProductProperty id`, fails `closure (minimalSupportErgodicProbMeasures id) =
   invariantProbMeasures id`, fails `IsTopologicallyTransitive id`, and fails
   `denseEmpiricalMeasures id = invariantProbMeasures id`.
2. The constant map `fun _ : Bool ↦ false` has `measureCenter ≠ Set.univ`, showing sharpness of the
   `measureCenter T = Set.univ` hypothesis for topological transitivity. -/
private theorem approxProduct_sharpness_bool_witness :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    Nontrivial Bool ∧ measureCenter (id : Bool → Bool) = Set.univ ∧
      ¬ HasApproxProductProperty (id : Bool → Bool) ∧
      closure (minimalSupportErgodicProbMeasures (id : Bool → Bool)) ≠
        invariantProbMeasures (id : Bool → Bool) ∧
      ¬ IsTopologicallyTransitive (id : Bool → Bool) ∧
      denseEmpiricalMeasures (id : Bool → Bool) ≠ invariantProbMeasures (id : Bool → Bool) ∧
      measureCenter (fun _ : Bool ↦ false) ≠ Set.univ ∧
      ¬ IsTopologicallyTransitive (fun _ : Bool ↦ false) := by
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  have hid_mc : measureCenter (id : Bool → Bool) = Set.univ := Set.eq_univ_of_forall fun b ↦
    measure_support_subset_measureCenter (MeasurePreserving.id (boolDiracProb' b : Measure Bool))
      ((Measure.mem_support_iff_forall b).mpr fun U hU ↦ by
        simp [boolDiracProb', Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)])
  have hid_not_app : ¬ HasApproxProductProperty (id : Bool → Bool) := fun hap ↦ by
    obtain ⟨N, hN1, hspec⟩ := hap (1 / 2) (by norm_num) (1 / 2) (by norm_num) (1 / 2) (by norm_num)
    let y : ℕ → Bool := fun i ↦ if i = 0 then false else true
    obtain ⟨h, x, -, -, hcard⟩ := hspec N le_rfl y
    let i := if x = false then 1 else 0
    have hne : x ≠ y i := by cases x <;> simp [i, y]
    have hset : {j : ℕ | j < N ∧ (1 / 2 : ℝ) ≤ dist ((id : Bool → Bool)^[h i + j] x)
        ((id : Bool → Bool)^[j] (y i))} = Set.Iio N := by
      ext j; simp only [Set.mem_ofPred_eq, Set.mem_Iio, Function.iterate_id, id_eq]
      exact ⟨And.left, fun hj ↦ ⟨hj, by
        change (1 / 2 : ℝ) ≤ if x = y i then (0 : ℝ) else 1
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]; norm_num⟩⟩
    have hc := hcard i; rw [hset, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range] at hc
    have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1; linarith
  have hcl_fin :
      IsClosed ({boolDiracProb' false, boolDiracProb' true} : Set (ProbabilityMeasure Bool)) :=
    isClosed_singleton.union isClosed_singleton
  have hcl_ne : closure (minimalSupportErgodicProbMeasures (id : Bool → Bool)) ≠
      invariantProbMeasures (id : Bool → Bool) := fun heq ↦ by
    have hsub : minimalSupportErgodicProbMeasures (id : Bool → Bool) ⊆
        ({boolDiracProb' false, boolDiracProb' true} : Set (ProbabilityMeasure Bool)) := by
      intro ω hω; rcases hω.2.nonempty with ⟨b, hb⟩
      have hsing : ({b} : Set Bool) = (ω : Measure Bool).support :=
        hω.2.eq_of_subset (Set.singleton_subset_iff.mpr hb) (Set.singleton_nonempty b)
          isClosed_singleton (Set.mapsTo_singleton.mpr rfl)
      have hcompl : (ω : Measure Bool) {b}ᶜ = 0 :=
        hsing ▸ Measure.measure_compl_support (μ := (ω : Measure Bool))
      have hω_dirac : ω = boolDiracProb' b := ProbabilityMeasure.toMeasure_injective <|
        Measure.ext_iff_singleton.mpr fun c ↦ by
          by_cases hcb : c = b
          · subst hcb; have hu : (ω : Measure Bool) Set.univ = 1 := measure_univ
            rw [← Set.union_compl_self {c},
              measure_union disjoint_compl_right (measurableSet_singleton c).compl,
              hcompl, add_zero] at hu; simp [boolDiracProb', hu]
          · simp [boolDiracProb', Measure.dirac_apply' _ (measurableSet_singleton c),
              Set.indicator_of_notMem (fun h ↦ hcb (Set.mem_singleton_iff.mp h).symm),
              le_zero_iff.mp ((measure_mono (Set.singleton_subset_iff.mpr hcb)).trans hcompl.le)]
      cases b <;> simp [hω_dirac]
    have hmem : boolUniformProb' ∈ invariantProbMeasures (id : Bool → Bool) :=
      MeasurePreserving.id _
    rcases (hcl_fin.closure_subset_iff.mpr hsub) (heq ▸ hmem) with h0 | h1
    · exact boolUniformProb'_ne_dirac false h0
    · exact boolUniformProb'_ne_dirac true h1
  have hid_not_trans : ¬ IsTopologicallyTransitive (id : Bool → Bool) := fun htr ↦ by
    obtain ⟨n, _, ⟨x, hx, rfl⟩, hy⟩ := (isTopologicallyTransitive_iff.mp htr)
      {false} {true} (isOpen_discrete _) ⟨false, rfl⟩ (isOpen_discrete _) ⟨true, rfl⟩
    simp_all
  have hdense_ne : denseEmpiricalMeasures (id : Bool → Bool) ≠
      invariantProbMeasures (id : Bool → Bool) := fun heq ↦ by
    have hmem : boolUniformProb' ∈ denseEmpiricalMeasures (id : Bool → Bool) :=
      heq ▸ MeasurePreserving.id _
    have hnot : boolUniformProb' ∉
        ({boolDiracProb' false, boolDiracProb' true} : Set (ProbabilityMeasure Bool)) := by
      simp [boolUniformProb'_ne_dirac false, boolUniformProb'_ne_dirac true]
    obtain ⟨b, _, ν, hν_cl, hν_mem⟩ :=
      ((mem_denseEmpiricalMeasures_iff.mp hmem).2 _ hcl_fin.isOpen_compl hnot).inter_open_nonempty
        Set.univ isOpen_univ Set.univ_nonempty
    have hlim : Tendsto (empMeasureSeq (id : Bool → Bool) b) atTop (𝓝 (boolDiracProb' b)) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ by
        simp only [integral_empMeasureSeq_eq_birkhoffAverage, birkhoffAverage, birkhoffSum,
          Function.iterate_id, id_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          smul_eq_mul, ← mul_assoc, boolDiracProb', ProbabilityMeasure.coe_mk, integral_dirac]
        exact tendsto_const_nhds.congr fun n ↦ by rw [inv_mul_cancel₀ (by positivity), one_mul]
    have hν_eq : ν = boolDiracProb' b := eq_of_nhds_neBot (hν_cl.clusterPt.mono hlim)
    rw [hν_eq] at hν_mem; cases b <;> simp at hν_mem
  have hconst_ne_univ : measureCenter (fun _ : Bool ↦ false) ≠ Set.univ := fun h ↦ by
    obtain ⟨μ, hμ, hpos⟩ := (mem_measureCenter_iff_forall_isOpen.mp (h ▸ Set.mem_univ true))
      {true} (isOpen_discrete _) rfl
    have hpre : (fun _ : Bool ↦ false) ⁻¹' {true} = ∅ := by ext b; simp
    have h0 : (μ : Measure Bool) {true} = 0 := by
      rw [← hμ.measure_preimage (measurableSet_singleton true).nullMeasurableSet, hpre,
        measure_empty]
    exact hpos.ne' h0
  have hconst_not_trans : ¬ IsTopologicallyTransitive (fun _ : Bool ↦ false) := fun htr ↦ by
    obtain ⟨n, _, ⟨x, hx, rfl⟩, hy⟩ := (isTopologicallyTransitive_iff.mp htr)
      {false} {true} (isOpen_discrete _) ⟨false, rfl⟩ (isOpen_discrete _) ⟨true, rfl⟩
    cases n with | zero => simp_all | succ k => rw [Function.iterate_succ_apply'] at hy; simp at hy
  exact ⟨inferInstance, hid_mc, hid_not_app, hcl_ne, hid_not_trans, hdense_ne,
    hconst_ne_univ, hconst_not_trans⟩

end Witnesses

end PaperLib.Dynamics
