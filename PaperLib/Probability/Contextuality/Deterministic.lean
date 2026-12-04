module

public import PaperLib.Probability.Contextuality.Basic

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# CbD Deterministic Systems, Epistemic Mixtures, and Context Refinement

This module develops deterministic content-context families, epistemic (convex) mixtures, and
context refinement by irrelevant concomitants in Contextuality-by-Default (CbD) theory.

## Main declarations

* `ProbabilityTheory.couplingDist_dirac_dirac`: exact coupling distance between point masses.
* `ContentContextFamily.IsDeterministic`, `ContentContextFamily.deterministicFamily`,
  `ContentContextFamily.diracFamilyCoupling`: deterministic content-context families, canonical
  Dirac family couplings, uniqueness under countable contents and contexts, and noncontextuality.
* `ProbabilityTheory.probMixture`, `ContentContextFamily.epistemicMixture`,
  `ContentContextFamily.mixtureCoupling`: finite convex mixtures of probability measures and
  content-context families, subadditivity of isolated and minimum disagreement, closure of
  consistently connected noncontextuality, and the counterexample showing that mixtures of
  inconsistently connected deterministic families can be contextual with contextuality degree `1`.
* `ContentContextFamily.refine`, `ContentContextFamily.IsIrrelevanceCoupling`,
  `ContentContextFamily.replicateCoupling`, `ContentContextFamily.sliceCoupling`,
  `ContentContextFamily.sliceCouplingFun`: context refinement by concomitant labels, replication
  and slice couplings, invariance of noncontextuality, comparison of i.i.d. and identical-copy
  couplings for repeated observations, and quadratic scaling of the contextuality degree under
  finite refinement.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti
open scoped BigOperators ENNReal

namespace ProbabilityTheory

/-! ### Deterministic Families and Unique Couplings -/

section DeterministicCouplingDist

variable {X : Type*} [MeasurableSpace X]

/-- Coupling disagreement distance between Dirac point masses at distinct points equals `1`. -/
theorem couplingDist_dirac_dirac_of_ne {x y : X} (hne : x ≠ y) :
    couplingDist (Measure.dirac x).toProbabilityMeasure
      (Measure.dirac y).toProbabilityMeasure = 1 := by
  rw [couplingDist_def]
  have hconst : ∀ π : Coupling (Measure.dirac x).toProbabilityMeasure
      (Measure.dirac y).toProbabilityMeasure,
      (π.1 : Measure (X × X)).real (diagonal X)ᶜ = 1 := by
    intro π
    have hπ : IsCoupling (π.1 : Measure (X × X)) (Measure.dirac x) (Measure.dirac y) := by
      simpa only [Measure.coe_toProbabilityMeasure] using π.2
    rw [hπ.eq_dirac]
    exact Measure.dirac_real_apply_of_mem hne
  simp_rw [hconst]
  exact ciInf_const

/-- Coupling disagreement distance between Dirac point masses on a space with measurable diagonal
equals `0` when the points coincide and `1` when they differ. -/
theorem couplingDist_dirac_dirac [MeasurableEq X] [DecidableEq X] (x y : X) :
    couplingDist (Measure.dirac x).toProbabilityMeasure
      (Measure.dirac y).toProbabilityMeasure = if x = y then 0 else 1 := by
  by_cases h : x = y
  · subst h
    simp [couplingDist_self]
  · simp [h, couplingDist_dirac_dirac_of_ne h]

end DeterministicCouplingDist

namespace ContentContextFamily

section Deterministic

variable {Q C : Type*} {α : Q → Type*} [∀ q, MeasurableSpace (α q)]

/-- A content-context family `F` is **deterministic** if every context law `F.law c` is a Dirac
point mass at some within-context realization `r`. -/
def IsDeterministic (F : ContentContextFamily Q C α) : Prop :=
  ∀ c : C, ∃ r : (∀ q : {q : Q // F.inc q c}, α q.1), (F.law c : Measure _) = Measure.dirac r

/-- Unfolding formula for `ContentContextFamily.IsDeterministic`. -/
theorem isDeterministic_def (F : ContentContextFamily Q C α) :
    F.IsDeterministic =
      (∀ c : C, ∃ r : (∀ q : {q : Q // F.inc q c}, α q.1),
        (F.law c : Measure _) = Measure.dirac r) := by rfl

/-- Defining characterization of `ContentContextFamily.IsDeterministic`. -/
theorem isDeterministic_iff (F : ContentContextFamily Q C α) :
    F.IsDeterministic ↔
      ∀ c : C, ∃ r : (∀ q : {q : Q // F.inc q c}, α q.1),
        (F.law c : Measure _) = Measure.dirac r := by rfl

/-- A content-context family is deterministic if and only if there is a global realization
`r : ∀ p : F.VarIndex, α p.1.1` whose context projections realize every context law as a Dirac
measure. -/
theorem isDeterministic_iff_exists_global (F : ContentContextFamily Q C α) :
    F.IsDeterministic ↔
      ∃ r : (∀ p : F.VarIndex, α p.1.1),
        ∀ c : C, (F.law c : Measure _) = Measure.dirac (F.contextProj c r) := by
  constructor
  · intro h
    classical
    refine ⟨fun p ↦ (h p.1.2).choose ⟨p.1.1, p.2⟩, fun c ↦ ?_⟩
    have hproj : F.contextProj c (fun p ↦ (h p.1.2).choose ⟨p.1.1, p.2⟩) = (h c).choose := by
      ext q
      rw [contextProj_apply]
    rw [hproj]
    exact (h c).choose_spec
  · rintro ⟨r, hr⟩ c
    exact ⟨F.contextProj c r, hr c⟩

/-- Every single-content marginal of a deterministic family given by global realization `r` is a
Dirac measure at `r ⟨(q, c), h⟩`. -/
theorem IsDeterministic.marginal_eq_dirac {F : ContentContextFamily Q C α}
    (r : ∀ p : F.VarIndex, α p.1.1)
    (hr : ∀ c : C, (F.law c : Measure _) = Measure.dirac (F.contextProj c r))
    (q : Q) (c : C) (h : F.inc q c) :
    (F.marginal q c h : Measure (α q)) = Measure.dirac (r ⟨(q, c), h⟩) := by
  rw [coe_marginal, hr c,
    Measure.map_dirac' (measurable_pi_apply (⟨q, h⟩ : {q' : Q // F.inc q' c})),
    contextProj_apply]

/-- Canonical deterministic content-context family induced by an incidence relation `inc` and an
explicit assignment `r` on all incident content-context pairs. -/
@[expose] def deterministicFamily (inc : Q → C → Prop)
    (r : ∀ p : {p : Q × C // inc p.1 p.2}, α p.1.1) :
    ContentContextFamily Q C α where
  inc := inc
  law c := (Measure.dirac (fun q : {q : Q // inc q c} ↦ r ⟨(q.1, c), q.2⟩)).toProbabilityMeasure

/-- Incidence relation of `deterministicFamily`. -/
@[simp, grind =]
theorem deterministicFamily_inc (inc : Q → C → Prop)
    (r : ∀ p : {p : Q × C // inc p.1 p.2}, α p.1.1) (q : Q) (c : C) :
    (deterministicFamily inc r).inc q c ↔ inc q c := by rfl

/-- Context law of `deterministicFamily` as an underlying Dirac measure. -/
@[simp]
theorem coe_deterministicFamily_law (inc : Q → C → Prop)
    (r : ∀ p : {p : Q × C // inc p.1 p.2}, α p.1.1) (c : C) :
    ((deterministicFamily inc r).law c : Measure _) =
      Measure.dirac (fun q : {q : Q // (deterministicFamily inc r).inc q c} ↦
        (r ⟨(q.1, c), q.2⟩ : α q.1)) := by rfl

/-- Single-content marginal of `deterministicFamily` as an underlying Dirac measure. -/
theorem coe_deterministicFamily_marginal (inc : Q → C → Prop)
    (r : ∀ p : {p : Q × C // inc p.1 p.2}, α p.1.1) (q : Q) (c : C)
    (h : (deterministicFamily inc r).inc q c) :
    ((deterministicFamily inc r).marginal q c h : Measure (α q)) =
      Measure.dirac (r ⟨(q, c), h⟩) := by
  rw [coe_marginal, coe_deterministicFamily_law,
    Measure.map_dirac'
      (measurable_pi_apply (⟨q, h⟩ : {q' : Q // (deterministicFamily inc r).inc q' c}))]

/-- Single-content marginal of `deterministicFamily` as a Dirac probability measure. -/
@[simp]
theorem deterministicFamily_marginal (inc : Q → C → Prop)
    (r : ∀ p : {p : Q × C // inc p.1 p.2}, α p.1.1) (q : Q) (c : C)
    (h : (deterministicFamily inc r).inc q c) :
    (deterministicFamily inc r).marginal q c h =
      (Measure.dirac (r ⟨(q, c), h⟩)).toProbabilityMeasure :=
  ProbabilityMeasure.toMeasure_injective (coe_deterministicFamily_marginal inc r q c h)

/-- Every `deterministicFamily` is deterministic. -/
theorem isDeterministic_deterministicFamily (inc : Q → C → Prop)
    (r : ∀ p : {p : Q × C // inc p.1 p.2}, α p.1.1) :
    (deterministicFamily inc r).IsDeterministic :=
  fun c ↦ ⟨fun q ↦ r ⟨(q.1, c), q.2⟩, coe_deterministicFamily_law inc r c⟩

/-- The canonical Dirac family coupling at a global realization `r` whose context projections match
every context law `F.law c`. -/
def diracFamilyCoupling {F : ContentContextFamily Q C α}
    (r : ∀ p : F.VarIndex, α p.1.1)
    (hr : ∀ c : C, (F.law c : Measure _) = Measure.dirac (F.contextProj c r)) :
    F.FamilyCoupling :=
  ⟨(Measure.dirac r).toProbabilityMeasure, (isFamilyCoupling_iff _ _).mpr fun c ↦ by
    rw [Measure.coe_toProbabilityMeasure, Measure.map_dirac' (F.measurable_contextProj c), hr c]⟩

/-- Underlying measure coercion of `ContentContextFamily.diracFamilyCoupling`. -/
@[simp]
theorem coe_diracFamilyCoupling {F : ContentContextFamily Q C α}
    (r : ∀ p : F.VarIndex, α p.1.1)
    (hr : ∀ c : C, (F.law c : Measure _) = Measure.dirac (F.contextProj c r)) :
    ((F.diracFamilyCoupling r hr).1 : Measure (∀ p : F.VarIndex, α p.1.1)) = Measure.dirac r := by
  rfl

/-- **Uniqueness of the Dirac family coupling**: when `Q` and `C` are countable and singletons in
every outcome space `α q` are measurable, `diracFamilyCoupling r hr` is the unique family coupling
of `F`. -/
theorem eq_diracFamilyCoupling_of_isFamilyCoupling [Countable Q] [Countable C]
    [∀ q, MeasurableSingletonClass (α q)] {F : ContentContextFamily Q C α}
    (r : ∀ p : F.VarIndex, α p.1.1)
    (hr : ∀ c : C, (F.law c : Measure _) = Measure.dirac (F.contextProj c r))
    (π : F.FamilyCoupling) :
    π = F.diracFamilyCoupling r hr := by
  apply FamilyCoupling.ext
  rw [coe_diracFamilyCoupling]
  have hsingle_null : ∀ p : F.VarIndex,
      (π.1 : Measure (∀ p' : F.VarIndex, α p'.1.1)) {x | x p ≠ r p} = 0 := by
    intro p
    have hpre : {x : ∀ p' : F.VarIndex, α p'.1.1 | x p ≠ r p} =
        Function.eval p ⁻¹' ({r p}ᶜ : Set (α p.1.1)) := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply p) (measurableSet_singleton (r p)).compl,
      F.map_eval_eq_marginal π p.1.1 p.1.2 p.2, IsDeterministic.marginal_eq_dirac r hr,
      Measure.dirac_apply' _ (measurableSet_singleton _).compl]
    simp
  have hcompl_eq : ({r}ᶜ : Set (∀ p : F.VarIndex, α p.1.1)) =
      ⋃ p : F.VarIndex, {x | x p ≠ r p} := by
    ext x
    simp [funext_iff]
  have hcompl_null : (π.1 : Measure (∀ p : F.VarIndex, α p.1.1)) {r}ᶜ = 0 := by
    rw [hcompl_eq]
    exact measure_iUnion_null hsingle_null
  refine Measure.ext fun s hs ↦ ?_
  by_cases hrs : r ∈ s
  · have hscompl : (π.1 : Measure (∀ p : F.VarIndex, α p.1.1)) sᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hrs)) hcompl_null
    have hprob := measure_add_measure_compl hs (μ := (π.1 : Measure _))
    rw [hscompl, add_zero, measure_univ] at hprob
    rw [hprob, Measure.dirac_apply_of_mem hrs]
  · have hs_null : (π.1 : Measure (∀ p : F.VarIndex, α p.1.1)) s = 0 :=
      measure_mono_null (Set.subset_compl_singleton_iff.mpr hrs) hcompl_null
    rw [hs_null, Measure.dirac_apply' _ hs, Set.indicator_of_notMem hrs]

/-- Pairwise disagreement of `diracFamilyCoupling r hr` when the two realizations agree. -/
theorem pairDisagreement_diracFamilyCoupling_of_eq {F : ContentContextFamily Q C α}
    (r : ∀ p : F.VarIndex, α p.1.1)
    (hr : ∀ c : C, (F.law c : Measure _) = Measure.dirac (F.contextProj c r))
    (q : Q) [MeasurableEq (α q)] {c₁ c₂ : C} {h₁ : F.inc q c₁} {h₂ : F.inc q c₂}
    (heq : r ⟨(q, c₁), h₁⟩ = r ⟨(q, c₂), h₂⟩) :
    F.pairDisagreement (F.diracFamilyCoupling r hr) q c₁ c₂ h₁ h₂ = 0 := by
  rw [pairDisagreement_def, coe_diracFamilyCoupling]
  have hmeas : MeasurableSet
      {x : ∀ p : F.VarIndex, α p.1.1 | x ⟨(q, c₁), h₁⟩ ≠ x ⟨(q, c₂), h₂⟩} := by
    change MeasurableSet
      ((fun x : ∀ p : F.VarIndex, α p.1.1 ↦ (x ⟨(q, c₁), h₁⟩, x ⟨(q, c₂), h₂⟩)) ⁻¹'
        (diagonal (α q))ᶜ)
    exact ((measurable_pi_apply (⟨(q, c₁), h₁⟩ : F.VarIndex)).prodMk
      (measurable_pi_apply (⟨(q, c₂), h₂⟩ : F.VarIndex))) measurableSet_diagonal.compl
  rw [measureReal_def, Measure.dirac_apply' _ hmeas]
  simp [heq]

/-- Pairwise disagreement of `diracFamilyCoupling r hr` when the two realizations differ. -/
theorem pairDisagreement_diracFamilyCoupling_of_ne {F : ContentContextFamily Q C α}
    (r : ∀ p : F.VarIndex, α p.1.1)
    (hr : ∀ c : C, (F.law c : Measure _) = Measure.dirac (F.contextProj c r))
    (q : Q) {c₁ c₂ : C} {h₁ : F.inc q c₁} {h₂ : F.inc q c₂}
    (hne : r ⟨(q, c₁), h₁⟩ ≠ r ⟨(q, c₂), h₂⟩) :
    F.pairDisagreement (F.diracFamilyCoupling r hr) q c₁ c₂ h₁ h₂ = 1 := by
  rw [pairDisagreement_def, coe_diracFamilyCoupling]
  exact Measure.dirac_real_apply_of_mem hne

/-- Pairwise disagreement of `diracFamilyCoupling r hr` equals the indicator of
`r ⟨(q, c₁), h₁⟩ ≠ r ⟨(q, c₂), h₂⟩`. -/
theorem pairDisagreement_diracFamilyCoupling {F : ContentContextFamily Q C α}
    (r : ∀ p : F.VarIndex, α p.1.1)
    (hr : ∀ c : C, (F.law c : Measure _) = Measure.dirac (F.contextProj c r))
    (q : Q) [MeasurableEq (α q)] [DecidableEq (α q)]
    (c₁ c₂ : C) (h₁ : F.inc q c₁) (h₂ : F.inc q c₂) :
    F.pairDisagreement (F.diracFamilyCoupling r hr) q c₁ c₂ h₁ h₂ =
      if r ⟨(q, c₁), h₁⟩ = r ⟨(q, c₂), h₂⟩ then 0 else 1 := by
  by_cases heq : r ⟨(q, c₁), h₁⟩ = r ⟨(q, c₂), h₂⟩
  · simp [heq, pairDisagreement_diracFamilyCoupling_of_eq r hr q heq]
  · simp [heq, pairDisagreement_diracFamilyCoupling_of_ne r hr q heq]

/-- Under a deterministic realization `r`, the isolated coupling distance between two context
marginals of `q` is `0` when the values agree and `1` when they differ. -/
theorem couplingDist_marginal_eq_of_dirac {F : ContentContextFamily Q C α}
    (r : ∀ p : F.VarIndex, α p.1.1)
    (hr : ∀ c : C, (F.law c : Measure _) = Measure.dirac (F.contextProj c r))
    (q : Q) [MeasurableEq (α q)] [DecidableEq (α q)]
    (c₁ c₂ : C) (h₁ : F.inc q c₁) (h₂ : F.inc q c₂) :
    couplingDist (F.marginal q c₁ h₁) (F.marginal q c₂ h₂) =
      if r ⟨(q, c₁), h₁⟩ = r ⟨(q, c₂), h₂⟩ then 0 else 1 := by
  have hm₁ : F.marginal q c₁ h₁ = (Measure.dirac (r ⟨(q, c₁), h₁⟩)).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective (IsDeterministic.marginal_eq_dirac r hr q c₁ h₁)
  have hm₂ : F.marginal q c₂ h₂ = (Measure.dirac (r ⟨(q, c₂), h₂⟩)).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective (IsDeterministic.marginal_eq_dirac r hr q c₂ h₂)
  rw [hm₁, hm₂, couplingDist_dirac_dirac]

/-- The Dirac family coupling `diracFamilyCoupling r hr` is pairwise maximal whenever every outcome
space has measurable diagonal. -/
theorem isPairwiseMaximalCoupling_diracFamilyCoupling [∀ q, MeasurableEq (α q)]
    {F : ContentContextFamily Q C α} (r : ∀ p : F.VarIndex, α p.1.1)
    (hr : ∀ c : C, (F.law c : Measure _) = Measure.dirac (F.contextProj c r)) :
    F.IsPairwiseMaximalCoupling (F.diracFamilyCoupling r hr) := by
  classical
  rw [isPairwiseMaximalCoupling_iff]
  intro q c₁ c₂ h₁ h₂
  rw [pairDisagreement_diracFamilyCoupling r hr q c₁ c₂ h₁ h₂,
    couplingDist_marginal_eq_of_dirac r hr q c₁ c₂ h₁ h₂]

/-- **Every deterministic content-context family is noncontextual** (even when inconsistently
connected), provided every outcome space has measurable diagonal. -/
theorem IsDeterministic.isNoncontextual [∀ q, MeasurableEq (α q)]
    {F : ContentContextFamily Q C α} (hdet : F.IsDeterministic) :
    F.IsNoncontextual := by
  obtain ⟨r, hr⟩ := (isDeterministic_iff_exists_global F).mp hdet
  exact (isNoncontextual_iff F).mpr
    ⟨F.diracFamilyCoupling r hr, isPairwiseMaximalCoupling_diracFamilyCoupling r hr⟩

/-- **Every deterministic content-context family has vanishing contextuality degree** relative to
any finite indexed collection of connection pairs. -/
theorem IsDeterministic.contextualityDegree_eq_zero [∀ q, MeasurableEq (α q)]
    {F : ContentContextFamily Q C α} (hdet : F.IsDeterministic)
    {ι : Type*} [Fintype ι] (e : ι → ContentPair F) :
    F.contextualityDegree e = 0 :=
  F.contextualityDegree_eq_zero_of_isNoncontextual e hdet.isNoncontextual

end Deterministic

end ContentContextFamily

/-! ### Finite Convex Mixtures of Probability Measures -/

section ProbMixture

variable {K X : Type*} [Fintype K] [MeasurableSpace X]

/-- Finite convex mixture `∑ k, w k • μ k` of probability measures with nonnegative weights
summing to `1`. -/
def probMixture (w : K → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1)
    (μ : K → ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨∑ k : K, ENNReal.ofReal (w k) • (μ k : Measure X), by
    refine ⟨?_⟩
    rw [FunLike.coe_sum, Finset.sum_apply]
    simp only [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hw0 k), hsum, ENNReal.ofReal_one]⟩

/-- Underlying measure of `ProbabilityTheory.probMixture`. -/
@[simp]
theorem coe_probMixture (w : K → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1)
    (μ : K → ProbabilityMeasure X) :
    (probMixture w hw0 hsum μ : Measure X) =
      ∑ k : K, ENNReal.ofReal (w k) • (μ k : Measure X) := by
  rfl

/-- Real-valued probability of any set under `probMixture` is the weighted sum of component
probabilities. -/
theorem probMixture_real_apply (w : K → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1)
    (μ : K → ProbabilityMeasure X) (s : Set X) :
    (probMixture w hw0 hsum μ : Measure X).real s =
      ∑ k : K, w k * (μ k : Measure X).real s := by
  rw [measureReal_def, coe_probMixture, FunLike.coe_sum, Finset.sum_apply,
    ENNReal.toReal_sum (fun k _ ↦ by
      rw [_root_.smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [_root_.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw0 k),
    measureReal_def]

/-- Pushing forward a finite convex mixture along a measurable map commutes with mixing. -/
theorem probMixture_map {Y : Type*} [MeasurableSpace Y]
    (w : K → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1)
    (μ : K → ProbabilityMeasure X) {f : X → Y} (hf : Measurable f) :
    (probMixture w hw0 hsum μ).map f = probMixture w hw0 hsum (fun k ↦ (μ k).map f) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, coe_probMixture, coe_probMixture]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hf hs, FunLike.coe_sum, FunLike.coe_sum, Finset.sum_apply,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [_root_.smul_apply, _root_.smul_apply, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply hf hs]

/-- **Convexity of coupling disagreement distance**: `couplingDist` of two finite convex mixtures
with shared weights `w` is at most the `w`-weighted average of component coupling distances. -/
theorem couplingDist_probMixture_le [MeasurableEq X]
    (w : K → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1)
    (μ ν : K → ProbabilityMeasure X) :
    couplingDist (probMixture w hw0 hsum μ) (probMixture w hw0 hsum ν) ≤
      ∑ k : K, w k * couplingDist (μ k) (ν k) := by
  let π : ∀ k : K, Coupling (μ k) (ν k) := fun k ↦ dobrushinProbabilityCoupling (μ k) (ν k)
  let πmix : ProbabilityMeasure (X × X) := probMixture w hw0 hsum (fun k ↦ (π k).1)
  have hcoupl : IsCoupling (πmix : Measure (X × X))
      (probMixture w hw0 hsum μ : Measure X) (probMixture w hw0 hsum ν : Measure X) := by
    rw [isCoupling_toMeasure_iff]
    refine ⟨?_, ?_⟩
    · rw [probMixture_map w hw0 hsum (fun k ↦ (π k).1) measurable_fst]
      congr 1
      funext k
      exact ProbabilityMeasure.toMeasure_injective
        ((ProbabilityMeasure.toMeasure_map (π k).1).trans (π k).2.fst_eq)
    · rw [probMixture_map w hw0 hsum (fun k ↦ (π k).1) measurable_snd]
      congr 1
      funext k
      exact ProbabilityMeasure.toMeasure_injective
        ((ProbabilityMeasure.toMeasure_map (π k).1).trans (π k).2.snd_eq)
  calc
    couplingDist (probMixture w hw0 hsum μ) (probMixture w hw0 hsum ν)
        ≤ (πmix : Measure (X × X)).real (diagonal X)ᶜ :=
      couplingDist_le_measureReal_compl_diagonal ⟨πmix, hcoupl⟩
    _ = ∑ k : K, w k * ((π k).1 : Measure (X × X)).real (diagonal X)ᶜ :=
      probMixture_real_apply w hw0 hsum (fun k ↦ (π k).1) (diagonal X)ᶜ
    _ = ∑ k : K, w k * couplingDist (μ k) (ν k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      have htv := two_mul_dobrushinCoupling_real_compl_diagonal
        (μ := (μ k : Measure X)) (ν := (ν k : Measure X)) (by simp)
      rw [couplingDist_eq_tvDist_div_two]
      have hcoe : ((π k).1 : Measure (X × X)) =
          dobrushinCoupling (μ k : Measure X) (ν k : Measure X) :=
        coe_dobrushinProbabilityCoupling (μ k) (ν k)
      rw [hcoe]
      linarith

end ProbMixture

/-! ### Epistemic Mixtures of Content-Context Families -/

namespace ContentContextFamily

section EpistemicMixture

variable {Q C : Type*} {α : Q → Type*} [∀ q, MeasurableSpace (α q)]

/-- The `k`-th component content-context family in an indexed collection sharing incidence `inc`
and outcome spaces `α`. -/
abbrev epistemicComponent {K : Type*} (inc : Q → C → Prop)
    (laws : K → ∀ c : C, ProbabilityMeasure (∀ q : {q : Q // inc q c}, α q.1)) (k : K) :
    ContentContextFamily Q C α where
  inc := inc
  law := laws k

/-- **Epistemic (convex) mixture** of content-context families sharing contents `Q`, contexts `C`,
outcome spaces `α`, and incidence `inc`, formed by taking the convex combination
`∑ k, w k • laws k c` in every context `c`. -/
abbrev epistemicMixture {K : Type*} [Fintype K] (inc : Q → C → Prop)
    (laws : K → ∀ c : C, ProbabilityMeasure (∀ q : {q : Q // inc q c}, α q.1))
    (w : K → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1) :
    ContentContextFamily Q C α where
  inc := inc
  law c := probMixture w hw0 hsum (fun k ↦ laws k c)

/-- Single-content marginal of an epistemic mixture is the convex mixture of the component
marginals. -/
theorem epistemicMixture_marginal {K : Type*} [Fintype K] (inc : Q → C → Prop)
    (laws : K → ∀ c : C, ProbabilityMeasure (∀ q : {q : Q // inc q c}, α q.1))
    (w : K → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1)
    (q : Q) (c : C) (h : inc q c) :
    (epistemicMixture inc laws w hw0 hsum).marginal q c h =
      probMixture w hw0 hsum (fun k ↦ (epistemicComponent inc laws k).marginal q c h) := by
  rw [marginal_def]
  simp_rw [marginal_def]
  exact probMixture_map w hw0 hsum (fun k ↦ laws k c)
    (measurable_pi_apply (⟨q, h⟩ : {q' : Q // inc q' c}))

/-- Reinterpret a `ContentPair` of an epistemic mixture as a `ContentPair` of its `k`-th component
family. -/
def epistemicComponentPair {K : Type*} [Fintype K] {inc : Q → C → Prop}
    {laws : K → ∀ c : C, ProbabilityMeasure (∀ q : {q : Q // inc q c}, α q.1)}
    {w : K → ℝ} {hw0 : ∀ k, 0 ≤ w k} {hsum : ∑ k, w k = 1}
    (k : K) (p : ContentPair (epistemicMixture inc laws w hw0 hsum)) :
    ContentPair (epistemicComponent inc laws k) where
  content := p.content
  fstContext := p.fstContext
  sndContext := p.sndContext
  fstInc := p.fstInc
  sndInc := p.sndInc

/-- Convex combination of component family couplings into a family coupling of `epistemicMixture`.
-/
def mixtureCoupling {K : Type*} [Fintype K] (inc : Q → C → Prop)
    (laws : K → ∀ c : C, ProbabilityMeasure (∀ q : {q : Q // inc q c}, α q.1))
    (w : K → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1)
    (π : ∀ k : K, (epistemicComponent inc laws k).FamilyCoupling) :
    (epistemicMixture inc laws w hw0 hsum).FamilyCoupling :=
  ⟨probMixture w hw0 hsum (fun k ↦ (π k).1),
    (isFamilyCoupling_iff (epistemicMixture inc laws w hw0 hsum) _).mpr fun c ↦ by
      let F := epistemicMixture inc laws w hw0 hsum
      have hmap := congrArg ProbabilityMeasure.toMeasure
        (probMixture_map w hw0 hsum (fun k ↦ (π k).1) (F.measurable_contextProj c))
      rw [ProbabilityMeasure.toMeasure_map] at hmap
      rw [hmap, coe_probMixture]
      change ∑ k : K, ENNReal.ofReal (w k) • (((π k).1.map (F.contextProj c)).toMeasure) =
        (probMixture w hw0 hsum (fun k ↦ laws k c)).toMeasure
      rw [coe_probMixture]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      rw [ProbabilityMeasure.toMeasure_map]
      have hproj : F.contextProj c = (epistemicComponent inc laws k).contextProj c := by
        funext x q
        rw [contextProj_apply, contextProj_apply]
      rw [hproj]
      exact (isFamilyCoupling_iff (epistemicComponent inc laws k) (π k).1).mp (π k).2 c⟩

/-- Underlying probability measure of `ContentContextFamily.mixtureCoupling`. -/
@[simp]
theorem val_mixtureCoupling {K : Type*} [Fintype K] (inc : Q → C → Prop)
    (laws : K → ∀ c : C, ProbabilityMeasure (∀ q : {q : Q // inc q c}, α q.1))
    (w : K → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1)
    (π : ∀ k : K, (epistemicComponent inc laws k).FamilyCoupling) :
    (mixtureCoupling inc laws w hw0 hsum π).1 = probMixture w hw0 hsum (fun k ↦ (π k).1) := by
  rfl

/-- Pairwise disagreement of `mixtureCoupling` is the weighted average of component pairwise
disagreements. -/
theorem pairDisagreement_mixtureCoupling {K : Type*} [Fintype K] (inc : Q → C → Prop)
    (laws : K → ∀ c : C, ProbabilityMeasure (∀ q : {q : Q // inc q c}, α q.1))
    (w : K → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1)
    (π : ∀ k : K, (epistemicComponent inc laws k).FamilyCoupling)
    (q : Q) (c₁ c₂ : C) (h₁ : inc q c₁) (h₂ : inc q c₂) :
    (epistemicMixture inc laws w hw0 hsum).pairDisagreement
        (mixtureCoupling inc laws w hw0 hsum π) q c₁ c₂ h₁ h₂ =
      ∑ k : K, w k * (epistemicComponent inc laws k).pairDisagreement (π k) q c₁ c₂ h₁ h₂ := by
  rw [pairDisagreement_def, val_mixtureCoupling, probMixture_real_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pairDisagreement_def]

/-- Total pairwise disagreement of `mixtureCoupling` is the weighted average of component total
pairwise disagreements. -/
theorem totalPairDisagreement_mixtureCoupling {K : Type*} [Fintype K] (inc : Q → C → Prop)
    (laws : K → ∀ c : C, ProbabilityMeasure (∀ q : {q : Q // inc q c}, α q.1))
    (w : K → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1)
    (π : ∀ k : K, (epistemicComponent inc laws k).FamilyCoupling)
    {ι : Type*} [Fintype ι] (e : ι → ContentPair (epistemicMixture inc laws w hw0 hsum)) :
    (epistemicMixture inc laws w hw0 hsum).totalPairDisagreement e
        (mixtureCoupling inc laws w hw0 hsum π) =
      ∑ k : K, w k * (epistemicComponent inc laws k).totalPairDisagreement
        (fun i ↦ epistemicComponentPair k (e i)) (π k) := by
  rw [totalPairDisagreement_def]
  simp_rw [pairDisagreement_mixtureCoupling, totalPairDisagreement_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  rfl

/-- **Subadditivity of isolated total disagreement under epistemic mixtures**: the sum of isolated
pairwise coupling distances of an epistemic mixture is at most the weighted average of the
component sums. -/
theorem sumIsolatedDist_epistemicMixture_le [∀ q, MeasurableEq (α q)]
    {K : Type*} [Fintype K] (inc : Q → C → Prop)
    (laws : K → ∀ c : C, ProbabilityMeasure (∀ q : {q : Q // inc q c}, α q.1))
    (w : K → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1)
    {ι : Type*} [Fintype ι] (e : ι → ContentPair (epistemicMixture inc laws w hw0 hsum)) :
    (epistemicMixture inc laws w hw0 hsum).sumIsolatedDist e ≤
      ∑ k : K, w k * (epistemicComponent inc laws k).sumIsolatedDist
        (fun i ↦ epistemicComponentPair k (e i)) := by
  rw [sumIsolatedDist_def]
  simp_rw [sumIsolatedDist_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [epistemicMixture_marginal inc laws w hw0 hsum (e i).content (e i).fstContext (e i).fstInc,
    epistemicMixture_marginal inc laws w hw0 hsum (e i).content (e i).sndContext (e i).sndInc]
  exact couplingDist_probMixture_le w hw0 hsum _ _

/-- **Concavity / subadditivity of minimum total disagreement under epistemic mixtures**: when `C`
is finite, the infimum total pairwise disagreement of an epistemic mixture is at most the weighted
average of the component infima. -/
theorem minTotalDisagreement_epistemicMixture_le [Finite C]
    {K : Type*} [Fintype K] (inc : Q → C → Prop)
    (laws : K → ∀ c : C, ProbabilityMeasure (∀ q : {q : Q // inc q c}, α q.1))
    (w : K → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1)
    {ι : Type*} [Fintype ι] (e : ι → ContentPair (epistemicMixture inc laws w hw0 hsum)) :
    (epistemicMixture inc laws w hw0 hsum).minTotalDisagreement e ≤
      ∑ k : K, w k * (epistemicComponent inc laws k).minTotalDisagreement
        (fun i ↦ epistemicComponentPair k (e i)) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hex : ∀ k : K, ∃ π : (epistemicComponent inc laws k).FamilyCoupling,
      (epistemicComponent inc laws k).totalPairDisagreement
        (fun i ↦ epistemicComponentPair k (e i)) π <
      (epistemicComponent inc laws k).minTotalDisagreement
        (fun i ↦ epistemicComponentPair k (e i)) + ε := by
    intro k
    have hlt : (⨅ π : (epistemicComponent inc laws k).FamilyCoupling,
          (epistemicComponent inc laws k).totalPairDisagreement
            (fun i ↦ epistemicComponentPair k (e i)) π) <
        (epistemicComponent inc laws k).minTotalDisagreement
          (fun i ↦ epistemicComponentPair k (e i)) + ε := by
      rw [← minTotalDisagreement_def]
      exact lt_add_of_pos_right _ hε
    exact exists_lt_of_ciInf_lt hlt
  classical
  let π : ∀ k : K, (epistemicComponent inc laws k).FamilyCoupling := fun k ↦ (hex k).choose
  have hπ : ∀ k : K,
      (epistemicComponent inc laws k).totalPairDisagreement
        (fun i ↦ epistemicComponentPair k (e i)) (π k) ≤
      (epistemicComponent inc laws k).minTotalDisagreement
        (fun i ↦ epistemicComponentPair k (e i)) + ε := fun k ↦ (hex k).choose_spec.le
  calc
    (epistemicMixture inc laws w hw0 hsum).minTotalDisagreement e
        ≤ (epistemicMixture inc laws w hw0 hsum).totalPairDisagreement e
            (mixtureCoupling inc laws w hw0 hsum π) :=
      (epistemicMixture inc laws w hw0 hsum).minTotalDisagreement_le e _
    _ = ∑ k : K, w k * (epistemicComponent inc laws k).totalPairDisagreement
          (fun i ↦ epistemicComponentPair k (e i)) (π k) :=
      totalPairDisagreement_mixtureCoupling inc laws w hw0 hsum π e
    _ ≤ ∑ k : K, w k * ((epistemicComponent inc laws k).minTotalDisagreement
          (fun i ↦ epistemicComponentPair k (e i)) + ε) :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hπ k) (hw0 k)
    _ = (∑ k : K, w k * (epistemicComponent inc laws k).minTotalDisagreement
          (fun i ↦ epistemicComponentPair k (e i))) + (∑ k : K, w k) * ε := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = (∑ k : K, w k * (epistemicComponent inc laws k).minTotalDisagreement
          (fun i ↦ epistemicComponentPair k (e i))) + ε := by
      rw [hsum, one_mul]

/-- Every epistemic mixture of consistently connected families is consistently connected. -/
theorem isConsistentlyConnected_epistemicMixture {K : Type*} [Fintype K] (inc : Q → C → Prop)
    (laws : K → ∀ c : C, ProbabilityMeasure (∀ q : {q : Q // inc q c}, α q.1))
    (w : K → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1)
    (hcc : ∀ k, (epistemicComponent inc laws k).IsConsistentlyConnected) :
    (epistemicMixture inc laws w hw0 hsum).IsConsistentlyConnected := by
  rw [isConsistentlyConnected_iff]
  intro q c₁ c₂ h₁ h₂
  rw [epistemicMixture_marginal inc laws w hw0 hsum q c₁ h₁,
    epistemicMixture_marginal inc laws w hw0 hsum q c₂ h₂]
  congr 1
  funext k
  exact (isConsistentlyConnected_iff (epistemicComponent inc laws k)).mp (hcc k) q c₁ c₂ h₁ h₂

/-- **Closure of consistently connected noncontextuality under epistemic mixtures**: every
epistemic mixture of consistently connected noncontextual families is noncontextual (and
consistently connected). -/
theorem isNoncontextual_epistemicMixture_of_isConsistentlyConnected [∀ q, MeasurableEq (α q)]
    {K : Type*} [Fintype K] (inc : Q → C → Prop)
    (laws : K → ∀ c : C, ProbabilityMeasure (∀ q : {q : Q // inc q c}, α q.1))
    (w : K → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1)
    (hcc : ∀ k, (epistemicComponent inc laws k).IsConsistentlyConnected)
    (hnc : ∀ k, (epistemicComponent inc laws k).IsNoncontextual) :
    (epistemicMixture inc laws w hw0 hsum).IsNoncontextual := by
  classical
  have hmix_cc := isConsistentlyConnected_epistemicMixture inc laws w hw0 hsum hcc
  let π : ∀ k : K, (epistemicComponent inc laws k).FamilyCoupling :=
    fun k ↦ ((isNoncontextual_iff _).mp (hnc k)).choose
  have hπ : ∀ k : K, (epistemicComponent inc laws k).IsPairwiseMaximalCoupling (π k) :=
    fun k ↦ ((isNoncontextual_iff _).mp (hnc k)).choose_spec
  refine (isNoncontextual_iff _).mpr ⟨mixtureCoupling inc laws w hw0 hsum π, ?_⟩
  rw [isPairwiseMaximalCoupling_iff_of_isConsistentlyConnected hmix_cc]
  intro q c₁ c₂ h₁ h₂
  rw [pairDisagreement_mixtureCoupling inc laws w hw0 hsum π q c₁ c₂ h₁ h₂]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hzero := (isPairwiseMaximalCoupling_iff_of_isConsistentlyConnected (hcc k) (π k)).mp (hπ k)
    q c₁ c₂ h₁ h₂
  rw [hzero, mul_zero]

end EpistemicMixture

end ContentContextFamily

section NonConvexityCounterexample

private abbrev fullBoolInc : Bool → Bool → Prop := fun _ _ ↦ True

private def counterexampleVal (k : Bool) (p : {p : Bool × Bool // fullBoolInc p.1 p.2}) : Bool :=
  match k, p.1.2, p.1.1 with
  | false, false, _ => true
  | false, true, q => !q
  | true, false, _ => false
  | true, true, q => q

private def counterexampleLaws (k : Bool) (c : Bool) :
    ProbabilityMeasure (∀ _ : {q : Bool // fullBoolInc q c}, Bool) :=
  (Measure.dirac (fun q : {q : Bool // fullBoolInc q c} ↦
    counterexampleVal k ⟨(q.1, c), q.2⟩)).toProbabilityMeasure

private lemma counterexample_weights_nonneg (_ : Bool) : (0 : ℝ) ≤ 1 / 2 := by norm_num

private lemma counterexample_weights_sum : ∑ _ : Bool, (1 / 2 : ℝ) = 1 := by
  rw [Fintype.sum_bool]; norm_num

private lemma counterexample_marginal_eq_half (q c : Bool) :
    (ContentContextFamily.epistemicMixture (α := fun _ : Bool ↦ Bool) fullBoolInc
      counterexampleLaws (fun _ ↦ 1 / 2) counterexample_weights_nonneg
      counterexample_weights_sum).marginal q c trivial =
      boolProbMeasure (1 / 2) (by norm_num) (by norm_num) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ContentContextFamily.epistemicMixture_marginal, coe_probMixture, coe_boolProbMeasure,
    Fintype.sum_bool]
  have hcomp : ∀ k : Bool,
      ((ContentContextFamily.epistemicComponent (α := fun _ : Bool ↦ Bool) fullBoolInc
        counterexampleLaws k).marginal q c trivial : Measure Bool) =
      Measure.dirac (counterexampleVal k ⟨(q, c), trivial⟩) := fun k ↦ by
    rw [ContentContextFamily.coe_marginal]
    change ((Measure.dirac (fun q' : {q' : Bool // fullBoolInc q' c} ↦
        counterexampleVal k ⟨(q'.1, c), q'.2⟩)).map (fun x ↦ x ⟨q, trivial⟩)) = _
    rw [Measure.map_dirac' (measurable_pi_apply (⟨q, trivial⟩ : {q' : Bool // fullBoolInc q' c}))]
  rw [hcomp true, hcomp false]
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf]
  cases q <;> cases c <;> simp [counterexampleVal, add_comm]

private lemma counterexample_contextualityDegree_eq_one :
    let F := ContentContextFamily.epistemicMixture (α := fun _ : Bool ↦ Bool) fullBoolInc
      counterexampleLaws (fun _ ↦ 1 / 2) counterexample_weights_nonneg counterexample_weights_sum
    let e : Bool → ContentContextFamily.ContentPair F :=
      fun q ↦ ⟨q, false, true, trivial, trivial⟩
    F.contextualityDegree e = 1 := by
  intro F e
  have hcc : F.IsConsistentlyConnected := by
    rw [ContentContextFamily.isConsistentlyConnected_iff]
    intro q c₁ c₂ _ _
    rw [counterexample_marginal_eq_half q c₁, counterexample_marginal_eq_half q c₂]
  have hiso : F.sumIsolatedDist e = 0 := by
    rw [ContentContextFamily.sumIsolatedDist_def]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [(ContentContextFamily.isConsistentlyConnected_iff F).mp hcc q false true trivial
      trivial, couplingDist_self]
  have hlow : ∀ π : F.FamilyCoupling, 1 ≤ F.totalPairDisagreement e π := by
    intro π
    let μ : Measure (∀ p : F.VarIndex, Bool) := (π.1 : Measure _)
    let p00 : F.VarIndex := ⟨(false, false), trivial⟩
    let p10 : F.VarIndex := ⟨(true, false), trivial⟩
    let p01 : F.VarIndex := ⟨(false, true), trivial⟩
    let p11 : F.VarIndex := ⟨(true, true), trivial⟩
    let A0 : Set (∀ p : F.VarIndex, Bool) := {x | x p00 ≠ x p10}
    let A1 : Set (∀ p : F.VarIndex, Bool) := {x | x p01 = x p11}
    let B0 : Set (∀ p : F.VarIndex, Bool) := {x | x p00 ≠ x p01}
    let B1 : Set (∀ p : F.VarIndex, Bool) := {x | x p10 ≠ x p11}
    have hnull (c : Bool) (P : Bool → Bool → Prop)
        (hP : ∀ k : Bool, ¬ P (counterexampleVal k ⟨(false, c), trivial⟩)
          (counterexampleVal k ⟨(true, c), trivial⟩)) :
        μ {x | P (x ⟨(false, c), trivial⟩) (x ⟨(true, c), trivial⟩)} = 0 := by
      have hpre : {x : ∀ p : F.VarIndex, Bool |
          P (x ⟨(false, c), trivial⟩) (x ⟨(true, c), trivial⟩)} =
          F.contextProj c ⁻¹' {y : ∀ _ : {q : Bool // fullBoolInc q c}, Bool |
            P (y ⟨false, trivial⟩) (y ⟨true, trivial⟩)} := by
        ext x
        change P (x ⟨(false, c), trivial⟩) (x ⟨(true, c), trivial⟩) ↔
          P (F.contextProj c x ⟨false, trivial⟩) (F.contextProj c x ⟨true, trivial⟩)
        rw [ContentContextFamily.contextProj_apply, ContentContextFamily.contextProj_apply]
      rw [hpre, ← Measure.map_apply (F.measurable_contextProj c)
          (DiscreteMeasurableSpace.forall_measurableSet _),
        (ContentContextFamily.isFamilyCoupling_iff F π.1).mp π.2 c]
      change (probMixture (fun _ : Bool ↦ (1 / 2 : ℝ)) counterexample_weights_nonneg
        counterexample_weights_sum (fun k ↦ counterexampleLaws k c)).toMeasure _ = 0
      rw [coe_probMixture, FunLike.coe_sum, Finset.sum_apply, Fintype.sum_bool]
      simp [counterexampleLaws, hP true, hP false,
        Measure.dirac_apply' _ (DiscreteMeasurableSpace.forall_measurableSet _)]
    have hnull0 : μ A0 = 0 := hnull false (· ≠ ·) (by intro k; cases k <;> simp [counterexampleVal])
    have hnull1 : μ A1 = 0 := hnull true (· = ·) (by intro k; cases k <;> simp [counterexampleVal])
    have hcover : (Set.univ : Set (∀ p : F.VarIndex, Bool)) ⊆ (A0 ∪ A1) ∪ (B0 ∪ B1) := by
      intro x _
      by_cases h0 : x p00 = x p10
      · by_cases h1 : x p01 = x p11
        · exact Or.inl (Or.inr h1)
        · by_cases h2 : x p00 = x p01
          · exact Or.inr (Or.inr fun h3 ↦ h1 (h2.symm.trans (h0.trans h3)))
          · exact Or.inr (Or.inl h2)
      · exact Or.inl (Or.inl h0)
    have hbad : μ (A0 ∪ A1) = 0 :=
      nonpos_iff_eq_zero.mp ((measure_union_le A0 A1).trans (by rw [hnull0, hnull1, add_zero]))
    have hone_le : (1 : ℝ≥0∞) ≤ μ B0 + μ B1 :=
      calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
        _ ≤ μ ((A0 ∪ A1) ∪ (B0 ∪ B1)) := measure_mono hcover
        _ ≤ μ (A0 ∪ A1) + μ (B0 ∪ B1) := measure_union_le _ _
        _ = μ (B0 ∪ B1) := by rw [hbad, zero_add]
        _ ≤ μ B0 + μ B1 := measure_union_le _ _
    have hreal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ B0, measure_ne_top μ B1⟩) hone_le
    rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top μ B0) (measure_ne_top μ B1),
      ← measureReal_def, ← measureReal_def] at hreal
    rw [ContentContextFamily.totalPairDisagreement_def, Fintype.sum_bool,
      ContentContextFamily.pairDisagreement_def, ContentContextFamily.pairDisagreement_def]
    linarith
  have hcomp_dirac : ∀ (k c : Bool),
      ((ContentContextFamily.epistemicComponent (α := fun _ : Bool ↦ Bool) fullBoolInc
        counterexampleLaws k).law c : Measure _) =
      Measure.dirac ((ContentContextFamily.epistemicComponent (α := fun _ : Bool ↦ Bool)
        fullBoolInc counterexampleLaws k).contextProj c (counterexampleVal k)) := by
    intro k c
    change Measure.dirac (fun q : {q : Bool // fullBoolInc q c} ↦
        counterexampleVal k ⟨(q.1, c), q.2⟩) = _
    congr 1
    funext q
    rw [ContentContextFamily.contextProj_apply]
  let πcomp : ∀ k : Bool,
      (ContentContextFamily.epistemicComponent (α := fun _ : Bool ↦ Bool) fullBoolInc
        counterexampleLaws k).FamilyCoupling :=
    fun k ↦ ContentContextFamily.diracFamilyCoupling
      (F := ContentContextFamily.epistemicComponent (α := fun _ : Bool ↦ Bool) fullBoolInc
        counterexampleLaws k)
      (counterexampleVal k) (hcomp_dirac k)
  let πstar : F.FamilyCoupling :=
    ContentContextFamily.mixtureCoupling (α := fun _ : Bool ↦ Bool) fullBoolInc counterexampleLaws
      (fun _ ↦ 1 / 2) counterexample_weights_nonneg counterexample_weights_sum πcomp
  have hstar : F.totalPairDisagreement e πstar = 1 := by
    rw [ContentContextFamily.totalPairDisagreement_mixtureCoupling, Fintype.sum_bool]
    have hcomp_val : ∀ k : Bool,
        (ContentContextFamily.epistemicComponent (α := fun _ : Bool ↦ Bool) fullBoolInc
          counterexampleLaws k).totalPairDisagreement
            (fun i ↦ ContentContextFamily.epistemicComponentPair k (e i)) (πcomp k) = 1 := by
      intro k
      rw [ContentContextFamily.totalPairDisagreement_def, Fintype.sum_bool]
      have hT := ContentContextFamily.pairDisagreement_diracFamilyCoupling
        (F := ContentContextFamily.epistemicComponent (α := fun _ : Bool ↦ Bool) fullBoolInc
          counterexampleLaws k)
        (counterexampleVal k) (hcomp_dirac k) true false true trivial trivial
      have hF := ContentContextFamily.pairDisagreement_diracFamilyCoupling
        (F := ContentContextFamily.epistemicComponent (α := fun _ : Bool ↦ Bool) fullBoolInc
          counterexampleLaws k)
        (counterexampleVal k) (hcomp_dirac k) false false true trivial trivial
      cases k <;> simp [πcomp, e, ContentContextFamily.epistemicComponentPair, hT, hF,
        counterexampleVal]
    rw [hcomp_val true, hcomp_val false]
    norm_num
  have hmin : F.minTotalDisagreement e = 1 := by
    refine le_antisymm ((F.minTotalDisagreement_le e πstar).trans_eq hstar) ?_
    rw [ContentContextFamily.minTotalDisagreement_def]
    exact le_ciInf hlow
  rw [ContentContextFamily.contextualityDegree_def, hmin, hiso, sub_zero]

/-- **Non-convexity of noncontextuality under epistemic mixtures**: there exist two deterministic
(hence noncontextual) inconsistently connected 2-content, 2-context binary families whose equal
epistemic mixture is consistently connected yet contextual, with contextuality degree `1` on the
two cross-context connections. -/
theorem exists_epistemicMixture_deterministic_isContextual :
    ∃ (laws : Bool → ∀ c : Bool,
        ProbabilityMeasure (∀ _ : {q : Bool // (fun _ _ : Bool ↦ True) q c}, Bool)),
      (∀ k, (ContentContextFamily.epistemicComponent (α := fun _ : Bool ↦ Bool)
        (fun _ _ ↦ True) laws k).IsDeterministic) ∧
      (∀ k, (ContentContextFamily.epistemicComponent (α := fun _ : Bool ↦ Bool)
        (fun _ _ ↦ True) laws k).IsNoncontextual) ∧
      let F := ContentContextFamily.epistemicMixture (α := fun _ : Bool ↦ Bool)
        (fun _ _ ↦ True) laws (fun _ : Bool ↦ (1 / 2 : ℝ))
        (fun _ ↦ by norm_num) (by rw [Fintype.sum_bool]; norm_num)
      let e : Bool → ContentContextFamily.ContentPair F :=
        fun q ↦ ⟨q, false, true, trivial, trivial⟩
      F.IsConsistentlyConnected ∧ F.IsContextual ∧ F.contextualityDegree e = 1 := by
  have hdet : ∀ k : Bool,
      (ContentContextFamily.epistemicComponent (α := fun _ : Bool ↦ Bool) fullBoolInc
        counterexampleLaws k).IsDeterministic := fun k c ↦
    ⟨fun q ↦ counterexampleVal k ⟨(q.1, c), q.2⟩, rfl⟩
  have hdeg : (ContentContextFamily.epistemicMixture (α := fun _ : Bool ↦ Bool) fullBoolInc
      counterexampleLaws (fun _ ↦ 1 / 2) counterexample_weights_nonneg
      counterexample_weights_sum).contextualityDegree
      (fun q ↦ ⟨q, false, true, trivial, trivial⟩) = 1 :=
    counterexample_contextualityDegree_eq_one
  refine ⟨counterexampleLaws, hdet, fun k ↦ (hdet k).isNoncontextual, ?_, ?_, hdeg⟩
  · rw [ContentContextFamily.isConsistentlyConnected_iff]
    intro q c₁ c₂ _ _
    rw [counterexample_marginal_eq_half q c₁, counterexample_marginal_eq_half q c₂]
  · rw [ContentContextFamily.isContextual_iff]
    intro hnc
    have hzero := ContentContextFamily.contextualityDegree_eq_zero_of_isNoncontextual _
      (fun q ↦ ⟨q, false, true, trivial, trivial⟩) hnc
    linarith

end NonConvexityCounterexample

/-! ### Context Refinement by Irrelevant Concomitants and Repeated Observations -/

namespace ContentContextFamily

section ContextRefinement

variable {Q C : Type*} {α : Q → Type*} [∀ q, MeasurableSpace (α q)]

/-- **$L$-refinement** of a content-context family `F` by a set `L` of irrelevant concomitant
labels: contexts become pairs `(c, l) : C × L` with incidence `F.inc q c` and law `F.law c`. -/
abbrev refine (F : ContentContextFamily Q C α) (L : Type*) :
    ContentContextFamily Q (C × L) α where
  inc q cl := F.inc q cl.1
  law cl := F.law cl.1

/-- Marginals of the `L`-refined family `F.refine L` do not depend on the concomitant label `l`. -/
theorem refine_marginal (F : ContentContextFamily Q C α) (L : Type*)
    (q : Q) (c : C) (l : L) (h : F.inc q c) :
    (F.refine L).marginal q (c, l) h = F.marginal q c h := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_marginal, coe_marginal]

/-- A family coupling `π` of the refined family `F.refine L` is **irrelevance-constrained** if
copies of the same content `q` in the same base context `c` with different concomitant labels
`l₁, l₂ : L` have zero pairwise disagreement probability. -/
def IsIrrelevanceCoupling (F : ContentContextFamily Q C α) (L : Type*)
    (π : (F.refine L).FamilyCoupling) : Prop :=
  ∀ (c : C) (q : Q) (hq : F.inc q c) (l₁ l₂ : L),
    (F.refine L).pairDisagreement π q (c, l₁) (c, l₂) hq hq = 0

/-- Unfolding formula for `ContentContextFamily.IsIrrelevanceCoupling`. -/
theorem isIrrelevanceCoupling_def (F : ContentContextFamily Q C α) (L : Type*)
    (π : (F.refine L).FamilyCoupling) :
    F.IsIrrelevanceCoupling L π =
      (∀ (c : C) (q : Q) (hq : F.inc q c) (l₁ l₂ : L),
        (F.refine L).pairDisagreement π q (c, l₁) (c, l₂) hq hq = 0) := by rfl

/-- Defining characterization of `ContentContextFamily.IsIrrelevanceCoupling`. -/
theorem isIrrelevanceCoupling_iff (F : ContentContextFamily Q C α) (L : Type*)
    (π : (F.refine L).FamilyCoupling) :
    F.IsIrrelevanceCoupling L π ↔
      ∀ (c : C) (q : Q) (hq : F.inc q c) (l₁ l₂ : L),
        (F.refine L).pairDisagreement π q (c, l₁) (c, l₂) hq hq = 0 := by rfl

/-- When every outcome space has measurable diagonal, `IsIrrelevanceCoupling` is equivalent to
almost-sure agreement (`real`-measure `1`) across concomitant labels within every base context. -/
theorem isIrrelevanceCoupling_iff_measureReal_eq_one [∀ q, MeasurableEq (α q)]
    (F : ContentContextFamily Q C α) (L : Type*) (π : (F.refine L).FamilyCoupling) :
    F.IsIrrelevanceCoupling L π ↔
      ∀ (c : C) (q : Q) (hq : F.inc q c) (l₁ l₂ : L),
        (π.1 : Measure (∀ p : (F.refine L).VarIndex, α p.1.1)).real
          {x | x ⟨(q, (c, l₁)), hq⟩ = x ⟨(q, (c, l₂)), hq⟩} = 1 := by
  rw [isIrrelevanceCoupling_iff]
  refine forall₅_congr fun c q hq l₁ l₂ ↦ ?_
  let S : Set (∀ p : (F.refine L).VarIndex, α p.1.1) :=
    {x | x ⟨(q, (c, l₁)), hq⟩ = x ⟨(q, (c, l₂)), hq⟩}
  have hS : MeasurableSet S := by
    change MeasurableSet ((fun x : ∀ p : (F.refine L).VarIndex, α p.1.1 ↦
      (x ⟨(q, (c, l₁)), hq⟩, x ⟨(q, (c, l₂)), hq⟩)) ⁻¹' diagonal (α q))
    exact ((measurable_pi_apply (⟨(q, (c, l₁)), hq⟩ : (F.refine L).VarIndex)).prodMk
      (measurable_pi_apply (⟨(q, (c, l₂)), hq⟩ : (F.refine L).VarIndex))) measurableSet_diagonal
  have hcompl : Sᶜ = {x | x ⟨(q, (c, l₁)), hq⟩ ≠ x ⟨(q, (c, l₂)), hq⟩} := rfl
  rw [pairDisagreement_def, ← hcompl, probReal_compl_eq_one_sub hS, sub_eq_zero, eq_comm]

/-- Replication map duplicating each context realization across all concomitant labels `L`. -/
def replicateMap (F : ContentContextFamily Q C α) (L : Type*)
    (x : ∀ p : F.VarIndex, α p.1.1) : ∀ p : (F.refine L).VarIndex, α p.1.1 :=
  fun p ↦ x ⟨(p.1.1, p.1.2.1), p.2⟩

/-- Evaluation formula for `ContentContextFamily.replicateMap`. -/
@[simp, grind =]
theorem replicateMap_apply (F : ContentContextFamily Q C α) (L : Type*)
    (x : ∀ p : F.VarIndex, α p.1.1) (p : (F.refine L).VarIndex) :
    F.replicateMap L x p = x ⟨(p.1.1, p.1.2.1), p.2⟩ := by rfl

/-- Measurability of `ContentContextFamily.replicateMap`. -/
theorem measurable_replicateMap (F : ContentContextFamily Q C α) (L : Type*) :
    Measurable (F.replicateMap L) :=
  Measurable.of_eval fun p ↦ measurable_pi_apply (⟨(p.1.1, p.1.2.1), p.2⟩ : F.VarIndex)

/-- **Replicated family coupling**: pushforward of `π : F.FamilyCoupling` along `replicateMap L`,
assigning identical copies across all concomitant labels `L`. -/
def replicateCoupling (F : ContentContextFamily Q C α) (L : Type*)
    (π : F.FamilyCoupling) : (F.refine L).FamilyCoupling :=
  ⟨π.1.map (F.replicateMap L), (isFamilyCoupling_iff (F.refine L) _).mpr fun cl ↦ by
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_map ((F.refine L).measurable_contextProj cl) (F.measurable_replicateMap L)]
    have hcomp : (F.refine L).contextProj cl ∘ F.replicateMap L = F.contextProj cl.1 := by
      funext x q; rw [Function.comp_apply, contextProj_apply, replicateMap_apply, contextProj_apply]
    rw [hcomp]; exact (isFamilyCoupling_iff F π.1).mp π.2 cl.1⟩

/-- Underlying probability measure of `ContentContextFamily.replicateCoupling`. -/
@[simp]
theorem val_replicateCoupling (F : ContentContextFamily Q C α) (L : Type*)
    (π : F.FamilyCoupling) :
    (F.replicateCoupling L π).1 = π.1.map (F.replicateMap L) := by rfl

/-- Pairwise disagreement of `replicateCoupling L π` equals the base pairwise disagreement of `π`,
independent of the concomitant labels `l₁` and `l₂`. -/
theorem pairDisagreement_replicateCoupling (F : ContentContextFamily Q C α) (L : Type*)
    (π : F.FamilyCoupling) (q : Q) [MeasurableEq (α q)]
    (c₁ c₂ : C) (l₁ l₂ : L) (h₁ : F.inc q c₁) (h₂ : F.inc q c₂) :
    (F.refine L).pairDisagreement (F.replicateCoupling L π) q (c₁, l₁) (c₂, l₂) h₁ h₂ =
      F.pairDisagreement π q c₁ c₂ h₁ h₂ := by
  rw [pairDisagreement_def, pairDisagreement_def, val_replicateCoupling,
    measureReal_def, measureReal_def, ProbabilityMeasure.toMeasure_map]
  have hmeas : MeasurableSet
      {y : ∀ p : (F.refine L).VarIndex, α p.1.1 |
        y ⟨(q, (c₁, l₁)), h₁⟩ ≠ y ⟨(q, (c₂, l₂)), h₂⟩} := by
    change MeasurableSet
      ((fun y : ∀ p : (F.refine L).VarIndex, α p.1.1 ↦
          (y ⟨(q, (c₁, l₁)), h₁⟩, y ⟨(q, (c₂, l₂)), h₂⟩)) ⁻¹' (diagonal (α q))ᶜ)
    exact ((measurable_pi_apply (⟨(q, (c₁, l₁)), h₁⟩ : (F.refine L).VarIndex)).prodMk
      (measurable_pi_apply (⟨(q, (c₂, l₂)), h₂⟩ : (F.refine L).VarIndex)))
      measurableSet_diagonal.compl
  rw [Measure.map_apply (F.measurable_replicateMap L) hmeas]; rfl

/-- Every replicated coupling `replicateCoupling L π` is irrelevance-constrained. -/
theorem isIrrelevanceCoupling_replicateCoupling [∀ q, MeasurableEq (α q)]
    (F : ContentContextFamily Q C α) (L : Type*) (π : F.FamilyCoupling) :
    F.IsIrrelevanceCoupling L (F.replicateCoupling L π) := by
  rw [isIrrelevanceCoupling_iff]
  intro c q hq l₁ l₂
  rw [F.pairDisagreement_replicateCoupling L π q c c l₁ l₂ hq hq, F.pairDisagreement_self]

/-- Slice projection selecting label `φ c : L` for each base context `c : C`. -/
def sliceMapFun (F : ContentContextFamily Q C α) {L : Type*} (φ : C → L)
    (y : ∀ p : (F.refine L).VarIndex, α p.1.1) : ∀ p : F.VarIndex, α p.1.1 :=
  fun p ↦ y ⟨(p.1.1, (p.1.2, φ p.1.2)), p.2⟩

/-- Evaluation formula for `ContentContextFamily.sliceMapFun`. -/
@[simp, grind =]
theorem sliceMapFun_apply (F : ContentContextFamily Q C α) {L : Type*} (φ : C → L)
    (y : ∀ p : (F.refine L).VarIndex, α p.1.1) (p : F.VarIndex) :
    F.sliceMapFun φ y p = y ⟨(p.1.1, (p.1.2, φ p.1.2)), p.2⟩ := by rfl

/-- Measurability of `ContentContextFamily.sliceMapFun`. -/
theorem measurable_sliceMapFun (F : ContentContextFamily Q C α) {L : Type*} (φ : C → L) :
    Measurable (F.sliceMapFun φ) :=
  Measurable.of_eval fun p ↦
    measurable_pi_apply (⟨(p.1.1, (p.1.2, φ p.1.2)), p.2⟩ : (F.refine L).VarIndex)

/-- **Functional slice coupling**: pushforward of a refined family coupling `π'` along
`sliceMapFun φ`, selecting concomitant label `φ c` in each base context `c`. -/
def sliceCouplingFun (F : ContentContextFamily Q C α) {L : Type*} (φ : C → L)
    (π' : (F.refine L).FamilyCoupling) : F.FamilyCoupling :=
  ⟨π'.1.map (F.sliceMapFun φ), (isFamilyCoupling_iff F _).mpr fun c ↦ by
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_map (F.measurable_contextProj c) (F.measurable_sliceMapFun φ)]
    have hcomp : F.contextProj c ∘ F.sliceMapFun φ = (F.refine L).contextProj (c, φ c) := by
      funext y q; rw [Function.comp_apply, contextProj_apply, sliceMapFun_apply, contextProj_apply]
    rw [hcomp]; exact (isFamilyCoupling_iff (F.refine L) π'.1).mp π'.2 (c, φ c)⟩

/-- Underlying probability measure of `ContentContextFamily.sliceCouplingFun`. -/
@[simp]
theorem val_sliceCouplingFun (F : ContentContextFamily Q C α) {L : Type*} (φ : C → L)
    (π' : (F.refine L).FamilyCoupling) :
    (F.sliceCouplingFun φ π').1 = π'.1.map (F.sliceMapFun φ) := by rfl

/-- Pairwise disagreement of `sliceCouplingFun φ π'` equals the refined pairwise disagreement of
`π'` at labels `(φ c₁, φ c₂)`. -/
theorem pairDisagreement_sliceCouplingFun (F : ContentContextFamily Q C α) {L : Type*} (φ : C → L)
    (π' : (F.refine L).FamilyCoupling) (q : Q) [MeasurableEq (α q)]
    (c₁ c₂ : C) (h₁ : F.inc q c₁) (h₂ : F.inc q c₂) :
    F.pairDisagreement (F.sliceCouplingFun φ π') q c₁ c₂ h₁ h₂ =
      (F.refine L).pairDisagreement π' q (c₁, φ c₁) (c₂, φ c₂) h₁ h₂ := by
  rw [pairDisagreement_def, pairDisagreement_def, val_sliceCouplingFun,
    measureReal_def, measureReal_def, ProbabilityMeasure.toMeasure_map]
  have hmeas : MeasurableSet
      {x : ∀ p : F.VarIndex, α p.1.1 | x ⟨(q, c₁), h₁⟩ ≠ x ⟨(q, c₂), h₂⟩} := by
    change MeasurableSet
      ((fun x : ∀ p : F.VarIndex, α p.1.1 ↦
          (x ⟨(q, c₁), h₁⟩, x ⟨(q, c₂), h₂⟩)) ⁻¹' (diagonal (α q))ᶜ)
    exact ((measurable_pi_apply (⟨(q, c₁), h₁⟩ : F.VarIndex)).prodMk
      (measurable_pi_apply (⟨(q, c₂), h₂⟩ : F.VarIndex))) measurableSet_diagonal.compl
  rw [Measure.map_apply (F.measurable_sliceMapFun φ) hmeas]
  rfl

/-- **Constant slice coupling**: restriction of a refined coupling `π'` to a fixed concomitant
label `l₀ : L`. -/
def sliceCoupling (F : ContentContextFamily Q C α) {L : Type*} (l₀ : L)
    (π' : (F.refine L).FamilyCoupling) : F.FamilyCoupling :=
  F.sliceCouplingFun (fun _ ↦ l₀) π'

/-- Pairwise disagreement of `sliceCoupling l₀ π'` equals the refined pairwise disagreement of `π'`
along the constant label `l₀`. -/
theorem pairDisagreement_sliceCoupling (F : ContentContextFamily Q C α) {L : Type*} (l₀ : L)
    (π' : (F.refine L).FamilyCoupling) (q : Q) [MeasurableEq (α q)]
    (c₁ c₂ : C) (h₁ : F.inc q c₁) (h₂ : F.inc q c₂) :
    F.pairDisagreement (F.sliceCoupling l₀ π') q c₁ c₂ h₁ h₂ =
      (F.refine L).pairDisagreement π' q (c₁, l₀) (c₂, l₀) h₁ h₂ :=
  F.pairDisagreement_sliceCouplingFun (fun _ ↦ l₀) π' q c₁ c₂ h₁ h₂

/-- **Invariance of noncontextuality under context refinement**: for any nonempty concomitant label
set `L`, `F.refine L` is noncontextual if and only if `F` is noncontextual. -/
theorem isNoncontextual_refine_iff [∀ q, MeasurableEq (α q)]
    (F : ContentContextFamily Q C α) (L : Type*) [Nonempty L] :
    (F.refine L).IsNoncontextual ↔ F.IsNoncontextual := by
  constructor
  · intro hnc
    obtain ⟨π', hπ'⟩ := (isNoncontextual_iff (F.refine L)).mp hnc
    obtain ⟨l₀⟩ := ‹Nonempty L›
    refine (isNoncontextual_iff F).mpr ⟨F.sliceCoupling l₀ π', ?_⟩
    rw [isPairwiseMaximalCoupling_iff]
    intro q c₁ c₂ h₁ h₂
    rw [F.pairDisagreement_sliceCoupling l₀ π' q c₁ c₂ h₁ h₂]
    have hmax := (isPairwiseMaximalCoupling_iff (F.refine L) π').mp hπ' q (c₁, l₀) (c₂, l₀) h₁ h₂
    simpa only [refine_marginal] using hmax
  · intro hnc
    obtain ⟨π, hπ⟩ := (isNoncontextual_iff F).mp hnc
    refine (isNoncontextual_iff (F.refine L)).mpr ⟨F.replicateCoupling L π, ?_⟩
    rw [isPairwiseMaximalCoupling_iff]
    intro q ⟨c₁, l₁⟩ ⟨c₂, l₂⟩ h₁ h₂
    rw [F.pairDisagreement_replicateCoupling L π q c₁ c₂ l₁ l₂ h₁ h₂, refine_marginal,
      refine_marginal]
    exact (isPairwiseMaximalCoupling_iff F π).mp hπ q c₁ c₂ h₁ h₂

/-- **Equivalence with irrelevance-constrained pairwise-maximal couplings**: for nonempty `L`,
`F.refine L` admits an irrelevance-constrained pairwise-maximal coupling if and only if `F` is
noncontextual (and hence if and only if `F.refine L` is noncontextual). -/
theorem exists_isPairwiseMaximal_isIrrelevanceCoupling_iff [∀ q, MeasurableEq (α q)]
    (F : ContentContextFamily Q C α) (L : Type*) [Nonempty L] :
    (∃ π' : (F.refine L).FamilyCoupling,
      F.IsIrrelevanceCoupling L π' ∧ (F.refine L).IsPairwiseMaximalCoupling π') ↔
    F.IsNoncontextual := by
  constructor
  · rintro ⟨π', _, hmax⟩
    exact (F.isNoncontextual_refine_iff L).mp ((isNoncontextual_iff (F.refine L)).mpr ⟨π', hmax⟩)
  · intro hnc
    obtain ⟨π, hπ⟩ := (isNoncontextual_iff F).mp hnc
    refine ⟨F.replicateCoupling L π, F.isIrrelevanceCoupling_replicateCoupling L π, ?_⟩
    rw [isPairwiseMaximalCoupling_iff]
    intro q ⟨c₁, l₁⟩ ⟨c₂, l₂⟩ h₁ h₂
    rw [F.pairDisagreement_replicateCoupling L π q c₁ c₂ l₁ l₂ h₁ h₂, refine_marginal,
      refine_marginal]
    exact (isPairwiseMaximalCoupling_iff F π).mp hπ q c₁ c₂ h₁ h₂

end ContextRefinement

section RepeatedObservations

variable {X : Type*} [MeasurableSpace X]

/-- Single-content, single-context family carrying probability law `μ` on `X`. -/
abbrev singleVarFamily (μ : ProbabilityMeasure X) :
    ContentContextFamily Unit Unit (fun _ ↦ X) where
  inc _ _ := True
  law _ := μ.map (fun x (_ : { _q : Unit // True }) ↦ x)

/-- Marginal of `singleVarFamily μ` equals `μ`. -/
theorem singleVarFamily_marginal (μ : ProbabilityMeasure X) :
    (singleVarFamily μ).marginal () () trivial = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_marginal]
  change ((μ : Measure X).map (fun x (_ : { _q : Unit // True }) ↦ x)).map
      (fun y ↦ y ⟨(), trivial⟩) = (μ : Measure X)
  have h1 : Measurable (fun (x : X) (_ : { _q : Unit // True }) ↦ x) :=
    Measurable.of_eval fun _ ↦ measurable_id
  rw [Measure.map_map (measurable_pi_apply (⟨(), trivial⟩ : { _q : Unit // True })) h1]
  exact Measure.map_id

/-- **I.I.D. coupling** of `singleVarFamily μ` refined by a finite set `L` of repeated trials,
induced by the independent product measure `ProbabilityMeasure.pi (fun _ : L ↦ μ)`. -/
def iidSingleVarCoupling (μ : ProbabilityMeasure X) (L : Type*) [Fintype L] :
    ((singleVarFamily μ).refine L).FamilyCoupling := by
  let f : (L → X) → (∀ p : ((singleVarFamily μ).refine L).VarIndex, X) :=
    fun x p ↦ x p.1.2.2
  have hf : Measurable f := Measurable.of_eval fun p ↦ measurable_pi_apply p.1.2.2
  refine ⟨(ProbabilityMeasure.pi (fun _ : L ↦ μ)).map f,
    (isFamilyCoupling_iff ((singleVarFamily μ).refine L) _).mpr fun cl ↦ ?_⟩
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_pi,
    Measure.map_map (((singleVarFamily μ).refine L).measurable_contextProj cl) hf]
  have hcomp : ((singleVarFamily μ).refine L).contextProj cl ∘ f =
      (fun (x : X) (_ : { _q : Unit // True }) ↦ x) ∘ Function.eval cl.2 := by
    funext x _; rw [Function.comp_apply, Function.comp_apply, contextProj_apply]
  have hmeas_const : Measurable (fun (x : X) (_ : { _q : Unit // True }) ↦ x) :=
    Measurable.of_eval fun _ ↦ measurable_id
  rw [hcomp, ← Measure.map_map hmeas_const (measurable_pi_apply cl.2),
    (measurePreserving_eval (fun _ : L ↦ (μ : Measure X)) cl.2).map_eq]
  rfl

/-- **Identical-copy (diagonal) coupling** of `singleVarFamily μ` refined by `L`, pushing `μ`
forward along the diagonal `x ↦ fun _ ↦ x`. -/
def identicalCopyCoupling (μ : ProbabilityMeasure X) (L : Type*) :
    ((singleVarFamily μ).refine L).FamilyCoupling := by
  let diag : X → (∀ _ : ((singleVarFamily μ).refine L).VarIndex, X) := fun x _ ↦ x
  have hdiag : Measurable diag := Measurable.of_eval fun _ ↦ measurable_id
  refine ⟨μ.map diag, (isFamilyCoupling_iff ((singleVarFamily μ).refine L) _).mpr fun cl ↦ ?_⟩
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_map (((singleVarFamily μ).refine L).measurable_contextProj cl) hdiag]
  have hcomp : ((singleVarFamily μ).refine L).contextProj cl ∘ diag =
      fun x (_ : { _q : Unit // True }) ↦ x := by
    funext x _; rw [Function.comp_apply, contextProj_apply]
  rw [hcomp]
  change (μ : Measure X).map (fun x (_ : { _q : Unit // True }) ↦ x) =
    (μ.map (fun x (_ : { _q : Unit // True }) ↦ x) : Measure _)
  rw [ProbabilityMeasure.toMeasure_map]

/-- Underlying probability measure of `ContentContextFamily.identicalCopyCoupling`. -/
@[simp]
theorem val_identicalCopyCoupling (μ : ProbabilityMeasure X) (L : Type*) :
    (identicalCopyCoupling μ L).1 =
      μ.map (fun (x : X) (_ : ((singleVarFamily μ).refine L).VarIndex) ↦ x) := by
  rfl

/-- The identical-copy coupling of `singleVarFamily μ` refined by `L` is irrelevance-constrained. -/
theorem isIrrelevanceCoupling_identicalCopyCoupling [MeasurableEq X]
    (μ : ProbabilityMeasure X) (L : Type*) :
    (singleVarFamily μ).IsIrrelevanceCoupling L (identicalCopyCoupling μ L) := by
  rw [isIrrelevanceCoupling_iff]
  intro c q hq l₁ l₂
  rw [pairDisagreement_def, val_identicalCopyCoupling, measureReal_def,
    ProbabilityMeasure.toMeasure_map]
  have hmeas : MeasurableSet
      {y : ∀ _ : ((singleVarFamily μ).refine L).VarIndex, X |
        y ⟨(q, (c, l₁)), hq⟩ ≠ y ⟨(q, (c, l₂)), hq⟩} := by
    change MeasurableSet
      ((fun y : ∀ _ : ((singleVarFamily μ).refine L).VarIndex, X ↦
          (y ⟨(q, (c, l₁)), hq⟩, y ⟨(q, (c, l₂)), hq⟩)) ⁻¹' (diagonal X)ᶜ)
    exact ((measurable_pi_apply
        (⟨(q, (c, l₁)), hq⟩ : ((singleVarFamily μ).refine L).VarIndex)).prodMk
      (measurable_pi_apply (⟨(q, (c, l₂)), hq⟩ : ((singleVarFamily μ).refine L).VarIndex)))
      measurableSet_diagonal.compl
  have hdiag : Measurable (fun (x : X) (_ : ((singleVarFamily μ).refine L).VarIndex) ↦ x) :=
    Measurable.of_eval fun _ ↦ measurable_id
  rw [Measure.map_apply hdiag hmeas]
  have hempty : (fun (x : X) (_ : ((singleVarFamily μ).refine L).VarIndex) ↦ x) ⁻¹'
      {y | y ⟨(q, (c, l₁)), hq⟩ ≠ y ⟨(q, (c, l₂)), hq⟩} = ∅ := by
    ext x; simp
  rw [hempty, measure_empty, ENNReal.toReal_zero]

/-- The identical-copy coupling of `singleVarFamily μ` refined by `L` is pairwise maximal, so
indexing repeated observations of a single variable creates no contextuality. -/
theorem isPairwiseMaximalCoupling_identicalCopyCoupling [MeasurableEq X]
    (μ : ProbabilityMeasure X) (L : Type*) :
    ((singleVarFamily μ).refine L).IsPairwiseMaximalCoupling (identicalCopyCoupling μ L) := by
  rw [isPairwiseMaximalCoupling_iff]
  intro q cl₁ cl₂ _ _
  rcases q with ⟨⟩; rcases cl₁ with ⟨⟨⟩, l₁⟩; rcases cl₂ with ⟨⟨⟩, l₂⟩
  have hzero := (isIrrelevanceCoupling_iff (singleVarFamily μ) L
    (identicalCopyCoupling μ L)).mp (isIrrelevanceCoupling_identicalCopyCoupling μ L)
    () () trivial l₁ l₂
  rw [hzero, refine_marginal, refine_marginal, couplingDist_self]

end RepeatedObservations

section RefinementDegreeScaling

variable {Q C : Type*} {α : Q → Type*} [∀ q, MeasurableSpace (α q)]

/-- Lift a collection `e : ι → ContentPair F` of cross-context connections together with an
arbitrary finite family `w : κ → ContentPair (F.refine L)` of within-context refinement pairs
(where both endpoints share the same base context) into a combined connection family on
`F.refine L`. -/
def refinePairs (F : ContentContextFamily Q C α) (L : Type*)
    {ι κ : Type*} (e : ι → ContentPair F) (w : κ → ContentPair (F.refine L)) :
    (ι × L × L) ⊕ κ → ContentPair (F.refine L)
  | Sum.inl ⟨i, l₁, l₂⟩ =>
    { content := (e i).content
      fstContext := ((e i).fstContext, l₁)
      sndContext := ((e i).sndContext, l₂)
      fstInc := (e i).fstInc
      sndInc := (e i).sndInc }
  | Sum.inr k => w k

/-- Isolated total disagreement scales by `(|L| : ℝ) ^ 2` under finite context refinement when
every extra pair in `w` compares two concomitant labels of the same base context. -/
theorem sumIsolatedDist_refinePairs [∀ q, MeasurableEq (α q)]
    (F : ContentContextFamily Q C α) (L : Type*) [Fintype L]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι → ContentPair F) (w : κ → ContentPair (F.refine L))
    (hw : ∀ k : κ, (w k).fstContext.1 = (w k).sndContext.1) :
    (F.refine L).sumIsolatedDist (F.refinePairs L e w) =
      (Fintype.card L : ℝ) ^ 2 * F.sumIsolatedDist e := by
  rw [sumIsolatedDist_def, Fintype.sum_sum_type]
  have hw0 : ∑ k : κ, couplingDist
      ((F.refine L).marginal (w k).content (w k).fstContext (w k).fstInc)
      ((F.refine L).marginal (w k).content (w k).sndContext (w k).sndInc) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hc : (w k).fstContext.1 = (w k).sndContext.1 := hw k
    rcases hwk : w k with ⟨q, ⟨c₁, l₁⟩, ⟨c₂, l₂⟩, h₁, h₂⟩
    rw [hwk] at hc; dsimp only at hc; subst hc
    rw [refine_marginal, refine_marginal, couplingDist_self]
  change (∑ p : ι × L × L, couplingDist
      ((F.refine L).marginal (e p.1).content ((e p.1).fstContext, p.2.1) (e p.1).fstInc)
      ((F.refine L).marginal (e p.1).content ((e p.1).sndContext, p.2.2) (e p.1).sndInc)) +
    (∑ k : κ, couplingDist
      ((F.refine L).marginal (w k).content (w k).fstContext (w k).fstInc)
      ((F.refine L).marginal (w k).content (w k).sndContext (w k).sndInc)) = _
  rw [hw0, add_zero, Fintype.sum_prod_type, sumIsolatedDist_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconst : (∑ x : L × L, couplingDist
      ((F.refine L).marginal (e i).content ((e i).fstContext, x.1) (e i).fstInc)
      ((F.refine L).marginal (e i).content ((e i).sndContext, x.2) (e i).sndInc)) =
      ∑ _ : L × L, couplingDist
        (F.marginal (e i).content (e i).fstContext (e i).fstInc)
        (F.marginal (e i).content (e i).sndContext (e i).sndInc) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [refine_marginal, refine_marginal]
  rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, sq]

/-- Total pairwise disagreement of `replicateCoupling L π` on `refinePairs L e w` equals
`(|L| : ℝ) ^ 2 * F.totalPairDisagreement e π` whenever every extra pair in `w` is within-context.
-/
theorem totalPairDisagreement_refinePairs_replicateCoupling [∀ q, MeasurableEq (α q)]
    (F : ContentContextFamily Q C α) (L : Type*) [Fintype L]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι → ContentPair F) (w : κ → ContentPair (F.refine L))
    (hw : ∀ k : κ, (w k).fstContext.1 = (w k).sndContext.1)
    (π : F.FamilyCoupling) :
    (F.refine L).totalPairDisagreement (F.refinePairs L e w) (F.replicateCoupling L π) =
      (Fintype.card L : ℝ) ^ 2 * F.totalPairDisagreement e π := by
  rw [totalPairDisagreement_def, Fintype.sum_sum_type]
  have hw0 : ∑ k : κ, (F.refine L).pairDisagreement (F.replicateCoupling L π)
      (w k).content (w k).fstContext (w k).sndContext (w k).fstInc (w k).sndInc = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hc : (w k).fstContext.1 = (w k).sndContext.1 := hw k
    rcases hwk : w k with ⟨q, ⟨c₁, l₁⟩, ⟨c₂, l₂⟩, h₁, h₂⟩
    rw [hwk] at hc; dsimp only at hc; subst hc
    exact (isIrrelevanceCoupling_iff F L (F.replicateCoupling L π)).mp
      (F.isIrrelevanceCoupling_replicateCoupling L π) c₁ q h₁ l₁ l₂
  change (∑ p : ι × L × L, (F.refine L).pairDisagreement (F.replicateCoupling L π)
      (e p.1).content ((e p.1).fstContext, p.2.1) ((e p.1).sndContext, p.2.2)
      (e p.1).fstInc (e p.1).sndInc) +
    (∑ k : κ, (F.refine L).pairDisagreement (F.replicateCoupling L π)
      (w k).content (w k).fstContext (w k).sndContext (w k).fstInc (w k).sndInc) = _
  rw [hw0, add_zero, Fintype.sum_prod_type, totalPairDisagreement_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconst : (∑ x : L × L, (F.refine L).pairDisagreement (F.replicateCoupling L π)
      (e i).content ((e i).fstContext, x.1) ((e i).sndContext, x.2)
      (e i).fstInc (e i).sndInc) =
      ∑ _ : L × L, F.pairDisagreement π
        (e i).content (e i).fstContext (e i).sndContext (e i).fstInc (e i).sndInc :=
    Finset.sum_congr rfl fun _ _ ↦ F.pairDisagreement_replicateCoupling L π _ _ _ _ _ _ _
  rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, sq]

private lemma card_filter_eval_pair_eq [Fintype C] [DecidableEq C] (L : Type*) [Fintype L]
    [DecidableEq L] {c₁ c₂ : C} (hne : c₁ ≠ c₂) (l₁ l₂ : L) :
    ((Finset.univ.filter fun φ : C → L ↦ φ c₁ = l₁ ∧ φ c₂ = l₂).card : ℝ) *
      (Fintype.card L : ℝ) ^ 2 = (Fintype.card L : ℝ) ^ Fintype.card C := by
  classical
  let S : Finset C := {c₁, c₂}
  have hcomp_card : (Sᶜ : Finset C).card + 2 = Fintype.card C := by
    rw [← Finset.card_pair hne, Finset.card_compl_add_card]
  let eEquiv : {φ : C → L // φ c₁ = l₁ ∧ φ c₂ = l₂} ≃ ({c : C // c ∉ S} → L) :=
    { toFun := fun φ c ↦ φ.1 c.1
      invFun := fun ψ ↦
        ⟨fun c ↦ if h1 : c = c₁ then l₁ else if h2 : c = c₂ then l₂ else ψ ⟨c, by
            simp [S, h1, h2]⟩,
          by simp, by simp [hne.symm]⟩
      left_inv := fun ⟨φ, h1, h2⟩ ↦ by
        apply Subtype.ext; funext c
        by_cases hc1 : c = c₁
        · subst hc1; simp [h1]
        · by_cases hc2 : c = c₂
          · subst hc2; simp [hc1, h2]
          · simp [hc1, hc2]
      right_inv := fun ψ ↦ by
        funext ⟨c, hc⟩
        have h1 : c ≠ c₁ := fun h ↦ hc (by simp [S, h])
        have h2 : c ≠ c₂ := fun h ↦ hc (by simp [S, h])
        simp [h1, h2] }
  have hcard_eq : (Finset.univ.filter fun φ : C → L ↦ φ c₁ = l₁ ∧ φ c₂ = l₂).card =
      Fintype.card L ^ (Sᶜ : Finset C).card := by
    rw [← Fintype.card_subtype, Fintype.card_congr eEquiv, Fintype.card_fun]
    congr 1; rw [Fintype.card_subtype]; congr 1; ext c; simp
  rw [hcard_eq]; norm_cast; rw [← pow_add, hcomp_card]

private lemma sum_eval_pair_weighted [Fintype C] [DecidableEq C] (L : Type*) [Fintype L]
    {c₁ c₂ : C} (hne : c₁ ≠ c₂) (g : L → L → ℝ) :
    (∑ φ : C → L, g (φ c₁) (φ c₂)) * (Fintype.card L : ℝ) ^ 2 =
      (Fintype.card L : ℝ) ^ Fintype.card C * ∑ l₁ : L, ∑ l₂ : L, g l₁ l₂ := by
  classical
  have hfiber :
      ∑ φ : C → L, g (φ c₁) (φ c₂) =
      ∑ pair : L × L, ∑ φ ∈ Finset.univ.filter (fun φ : C → L ↦ (φ c₁, φ c₂) = pair),
        g (φ c₁) (φ c₂) :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
  rw [hfiber, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
  have hfilt : (Finset.univ.filter fun φ : C → L ↦ (φ c₁, φ c₂) = (l₁, l₂)) =
      Finset.univ.filter fun φ : C → L ↦ φ c₁ = l₁ ∧ φ c₂ = l₂ := by
    ext φ; simp [Prod.mk.injEq]
  have hconst : ∀ φ ∈ Finset.univ.filter (fun φ : C → L ↦ φ c₁ = l₁ ∧ φ c₂ = l₂),
      g (φ c₁) (φ c₂) = g l₁ l₂ := fun φ hφ ↦ by
    rw [Finset.mem_filter] at hφ; rw [hφ.2.1, hφ.2.2]
  rw [hfilt, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  calc
    (((Finset.univ.filter fun φ : C → L ↦ φ c₁ = l₁ ∧ φ c₂ = l₂).card : ℝ) * g l₁ l₂) *
        (Fintype.card L : ℝ) ^ 2
        = (((Finset.univ.filter fun φ : C → L ↦ φ c₁ = l₁ ∧ φ c₂ = l₂).card : ℝ) *
            (Fintype.card L : ℝ) ^ 2) * g l₁ l₂ := by ring
    _ = (Fintype.card L : ℝ) ^ Fintype.card C * g l₁ l₂ := by
          rw [card_filter_eval_pair_eq L hne l₁ l₂]

/-- **Quadratic scaling of minimum total disagreement and contextuality degree under finite
context refinement**: for finite `C` and finite nonempty `L`, if `e` consists of distinct-context
connections (`(e i).fstContext ≠ (e i).sndContext`) and `w` consists of within-context refinement
pairs (`(w k).fstContext.1 = (w k).sndContext.1`), then both the unrestricted and
irrelevance-constrained contextuality degrees of `F.refine L` equal
`(|L| : ℝ) ^ 2 * F.contextualityDegree e`. -/
theorem contextualityDegree_refinePairs_eq [Finite C] (L : Type*) [Fintype L] [Nonempty L]
    [∀ q, MeasurableEq (α q)]
    (F : ContentContextFamily Q C α)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι → ContentPair F) (hne : ∀ i : ι, (e i).fstContext ≠ (e i).sndContext)
    (w : κ → ContentPair (F.refine L))
    (hw : ∀ k : κ, (w k).fstContext.1 = (w k).sndContext.1) :
    (F.refine L).contextualityDegree (F.refinePairs L e w) =
      (Fintype.card L : ℝ) ^ 2 * F.contextualityDegree e ∧
    (⨅ π' : {π' : (F.refine L).FamilyCoupling // F.IsIrrelevanceCoupling L π'},
        (F.refine L).totalPairDisagreement (F.refinePairs L e w) π'.1) -
      (F.refine L).sumIsolatedDist (F.refinePairs L e w) =
      (Fintype.card L : ℝ) ^ 2 * F.contextualityDegree e := by
  classical
  have := Fintype.ofFinite C
  set m : ℝ := (Fintype.card L : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  let irr₀ : {π' : (F.refine L).FamilyCoupling // F.IsIrrelevanceCoupling L π'} :=
    ⟨F.replicateCoupling L F.indepCoupling,
      F.isIrrelevanceCoupling_replicateCoupling L F.indepCoupling⟩
  have hmin_le_irr :
      (F.refine L).minTotalDisagreement (F.refinePairs L e w) ≤
      (⨅ π' : {π' : (F.refine L).FamilyCoupling // F.IsIrrelevanceCoupling L π'},
        (F.refine L).totalPairDisagreement (F.refinePairs L e w) π'.1) := by
    have : Nonempty {π' : (F.refine L).FamilyCoupling // F.IsIrrelevanceCoupling L π'} := ⟨irr₀⟩
    exact le_ciInf fun π' ↦ (F.refine L).minTotalDisagreement_le (F.refinePairs L e w) π'.1
  have hirr_le :
      (⨅ π' : {π' : (F.refine L).FamilyCoupling // F.IsIrrelevanceCoupling L π'},
        (F.refine L).totalPairDisagreement (F.refinePairs L e w) π'.1) ≤
      m ^ 2 * F.minTotalDisagreement e := by
    have hmul : m ^ 2 * F.minTotalDisagreement e =
        ⨅ π : F.FamilyCoupling, m ^ 2 * F.totalPairDisagreement e π := by
      rw [minTotalDisagreement_def]
      exact Real.mul_iInf_of_nonneg (sq_nonneg m) (F.totalPairDisagreement e)
    rw [hmul]
    refine le_ciInf fun π ↦ ?_
    have hle := ciInf_le
      (f := fun π' : {π' : (F.refine L).FamilyCoupling // F.IsIrrelevanceCoupling L π'} ↦
        (F.refine L).totalPairDisagreement (F.refinePairs L e w) π'.1)
      ⟨0, by rintro _ ⟨σ, rfl⟩; exact (F.refine L).totalPairDisagreement_nonneg _ σ.1⟩
      ⟨F.replicateCoupling L π, F.isIrrelevanceCoupling_replicateCoupling L π⟩
    exact hle.trans_eq (F.totalPairDisagreement_refinePairs_replicateCoupling L e w hw π)
  have hlow : m ^ 2 * F.minTotalDisagreement e ≤
      (F.refine L).minTotalDisagreement (F.refinePairs L e w) := by
    have hne_fam : Nonempty (F.refine L).FamilyCoupling := ⟨irr₀.1⟩
    have hfor : ∀ π' : (F.refine L).FamilyCoupling,
        m ^ 2 * F.minTotalDisagreement e ≤
          (F.refine L).totalPairDisagreement (F.refinePairs L e w) π' := by
      intro π'
      have hsum_phi : m ^ Fintype.card C * F.minTotalDisagreement e ≤
          ∑ φ : C → L, F.totalPairDisagreement e (F.sliceCouplingFun φ π') := by
        calc
          m ^ Fintype.card C * F.minTotalDisagreement e
              = ∑ _ : C → L, F.minTotalDisagreement e := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul,
                  Nat.cast_pow]
          _ ≤ ∑ φ : C → L, F.totalPairDisagreement e (F.sliceCouplingFun φ π') :=
                Finset.sum_le_sum fun φ _ ↦ F.minTotalDisagreement_le e (F.sliceCouplingFun φ π')
      have hsum_rewrite :
          (∑ φ : C → L, F.totalPairDisagreement e (F.sliceCouplingFun φ π')) * m ^ 2 =
          m ^ Fintype.card C *
            ∑ p : ι × L × L, (F.refine L).pairDisagreement π'
              (e p.1).content ((e p.1).fstContext, p.2.1) ((e p.1).sndContext, p.2.2)
              (e p.1).fstInc (e p.1).sndInc := by
        simp_rw [totalPairDisagreement_def, pairDisagreement_sliceCouplingFun]
        rw [Finset.sum_comm, Finset.sum_mul, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fintype.sum_prod_type]
        exact sum_eval_pair_weighted L (hne i) fun l₁ l₂ ↦
          (F.refine L).pairDisagreement π' (e i).content ((e i).fstContext, l₁)
            ((e i).sndContext, l₂) (e i).fstInc (e i).sndInc
      have hdrop :
          ∑ p : ι × L × L, (F.refine L).pairDisagreement π'
            (e p.1).content ((e p.1).fstContext, p.2.1) ((e p.1).sndContext, p.2.2)
            (e p.1).fstInc (e p.1).sndInc ≤
          (F.refine L).totalPairDisagreement (F.refinePairs L e w) π' := by
        rw [totalPairDisagreement_def, Fintype.sum_sum_type]
        exact le_add_of_nonneg_right
          (Finset.sum_nonneg fun _ _ ↦ (F.refine L).pairDisagreement_nonneg π' _ _ _ _ _)
      have hpow_pos : 0 < m ^ Fintype.card C := pow_pos hm_pos _
      have hmul_le : m ^ Fintype.card C * (m ^ 2 * F.minTotalDisagreement e) ≤
          m ^ Fintype.card C * (F.refine L).totalPairDisagreement (F.refinePairs L e w) π' := by
        calc m ^ Fintype.card C * (m ^ 2 * F.minTotalDisagreement e)
            = (m ^ Fintype.card C * F.minTotalDisagreement e) * m ^ 2 := by ring
          _ ≤ (∑ φ : C → L, F.totalPairDisagreement e (F.sliceCouplingFun φ π')) * m ^ 2 :=
              mul_le_mul_of_nonneg_right hsum_phi (sq_nonneg m)
          _ = m ^ Fintype.card C * ∑ p : ι × L × L, (F.refine L).pairDisagreement π'
                (e p.1).content ((e p.1).fstContext, p.2.1) ((e p.1).sndContext, p.2.2)
                (e p.1).fstInc (e p.1).sndInc := hsum_rewrite
          _ ≤ m ^ Fintype.card C * (F.refine L).totalPairDisagreement (F.refinePairs L e w) π' :=
              mul_le_mul_of_nonneg_left hdrop hpow_pos.le
      exact le_of_mul_le_mul_left hmul_le hpow_pos
    rw [(F.refine L).minTotalDisagreement_def]
    exact le_ciInf hfor
  have hmin_eq : (F.refine L).minTotalDisagreement (F.refinePairs L e w) =
      m ^ 2 * F.minTotalDisagreement e := le_antisymm (hmin_le_irr.trans hirr_le) hlow
  have hirr_eq : (⨅ π' : {π' : (F.refine L).FamilyCoupling // F.IsIrrelevanceCoupling L π'},
      (F.refine L).totalPairDisagreement (F.refinePairs L e w) π'.1) =
      m ^ 2 * F.minTotalDisagreement e := le_antisymm hirr_le (hlow.trans hmin_le_irr)
  have hiso := F.sumIsolatedDist_refinePairs L e w hw
  exact ⟨by rw [contextualityDegree_def, contextualityDegree_def, hmin_eq, hiso]; ring,
    by rw [hirr_eq, hiso, contextualityDegree_def]; ring⟩

end RefinementDegreeScaling
end ContentContextFamily
end ProbabilityTheory
