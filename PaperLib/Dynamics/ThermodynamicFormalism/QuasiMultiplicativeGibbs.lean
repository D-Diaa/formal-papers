module

public import PaperLib.Dynamics.ThermodynamicFormalism.QuasiMultiplicativePressure
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.Ergodic.SubadditiveOptimization.Basic
import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Feng's Gibbs Measure Theorem for Weak Quasi-Multiplicative Potentials

This module establishes the Gibbs measure theory for weak quasi-multiplicative potentials on
one-sided topological Markov shifts `Dynamics.OneSidedMarkovSpace T` under standard Lean axioms,
completing Feng's theorem (*Adv. Math.* 226 (2011), Theorem 5.5).

## Main Definitions

- `Dynamics.IsGibbsMeasureOnMarkov`: shift-invariant probability measures on
  `Dynamics.OneSidedMarkovSpace T` whose cylinder weights are uniformly comparable to
  `φ(w) exp(-|w| P)`.

## Main Results

- `Dynamics.gibbs_equiv_div_partitionSum`: partition-sum form `μ([w]) ≍ φ(w) / Z_{|w|}(φ)`
  of the Gibbs bounds.
- `Dynamics.ergodic_of_isGibbsMeasureOnMarkov`: every Gibbs measure for a weak
  quasi-multiplicative potential is ergodic.
- `Dynamics.eq_of_isGibbsMeasureOnMarkov`: uniqueness of the Gibbs measure for a weak
  quasi-multiplicative potential.
- `Dynamics.existsUnique_ergodic_gibbs_of_isWeakQuasiMultiplicative`: existence and uniqueness
  of the ergodic Gibbs measure (Feng, *Adv. Math.* 226 (2011), Theorem 5.5).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Dynamics

universe u

variable {A : Type u}

/-! ### Section 1: Gibbs Measures and Partition-Sum Comparability -/

/-- A shift-invariant probability measure `μ` on `Dynamics.OneSidedMarkovSpace T` is a Gibbs
measure for `(φ, P)` if `μ([w])` is uniformly comparable to `φ(w) exp(-|w| P)` on all
`T`-admissible words `w`. -/
def IsGibbsMeasureOnMarkov [MeasurableSpace A] (T : A → A → Prop) (φ : List A → ℝ) (P : ℝ)
    (μ : Measure (OneSidedMarkovSpace T)) : Prop :=
  IsProbabilityMeasure μ ∧
  MeasurePreserving (oneSidedMarkovShift T) μ μ ∧
  ∃ C > 0, ∀ w : List A, IsAdmissibleMarkovWord T w →
    C⁻¹ * (φ w * Real.exp (-(w.length : ℝ) * P)) ≤ (μ (oneSidedMarkovCylinder T w)).toReal ∧
    (μ (oneSidedMarkovCylinder T w)).toReal ≤ C * (φ w * Real.exp (-(w.length : ℝ) * P))

/-- Definitional expansion of `Dynamics.IsGibbsMeasureOnMarkov`. -/
lemma isGibbsMeasureOnMarkov_def [MeasurableSpace A] (T : A → A → Prop) (φ : List A → ℝ) (P : ℝ)
    (μ : Measure (OneSidedMarkovSpace T)) :
    IsGibbsMeasureOnMarkov T φ P μ =
      (IsProbabilityMeasure μ ∧
      MeasurePreserving (oneSidedMarkovShift T) μ μ ∧
      ∃ C > 0, ∀ w : List A, IsAdmissibleMarkovWord T w →
        C⁻¹ * (φ w * Real.exp (-(w.length : ℝ) * P)) ≤ (μ (oneSidedMarkovCylinder T w)).toReal ∧
        (μ (oneSidedMarkovCylinder T w)).toReal ≤ C * (φ w * Real.exp (-(w.length : ℝ) * P))) := by
  rfl

/-- Characterization of `Dynamics.IsGibbsMeasureOnMarkov`. -/
lemma isGibbsMeasureOnMarkov_iff [MeasurableSpace A] {T : A → A → Prop}
    {φ : List A → ℝ} {P : ℝ} {μ : Measure (OneSidedMarkovSpace T)} :
    IsGibbsMeasureOnMarkov T φ P μ ↔
      IsProbabilityMeasure μ ∧
      MeasurePreserving (oneSidedMarkovShift T) μ μ ∧
      ∃ C > 0, ∀ w : List A, IsAdmissibleMarkovWord T w →
        C⁻¹ * (φ w * Real.exp (-(w.length : ℝ) * P)) ≤ (μ (oneSidedMarkovCylinder T w)).toReal ∧
        (μ (oneSidedMarkovCylinder T w)).toReal ≤ C * (φ w * Real.exp (-(w.length : ℝ) * P)) := by
  rfl

/-- Partition-sum form of the Gibbs comparability bounds: for a weak quasi-multiplicative
potential `φ`, any Gibbs measure at the pressure `P(φ)` satisfies `μ([w]) ≍ φ(w) / Z_{|w|}(φ)`. -/
theorem gibbs_equiv_div_partitionSum [Fintype A] [MeasurableSpace A] {T : A → A → Prop}
    {φ : List A → ℝ} {μ : Measure (OneSidedMarkovSpace T)}
    (hφ : IsWeakQuasiMultiplicative T φ)
    (hμ : IsGibbsMeasureOnMarkov T φ (markovPotentialPressure T φ) μ) :
    ∃ D > 0, ∀ w : List A, IsAdmissibleMarkovWord T w →
      D⁻¹ * (φ w / markovPartitionSum T φ w.length) ≤
        (μ (oneSidedMarkovCylinder T w)).toReal ∧
      (μ (oneSidedMarkovCylinder T w)).toReal ≤
        D * (φ w / markovPartitionSum T φ w.length) := by
  rcases (tendsto_markovPotentialPressure_of_isWeakQuasiMultiplicative hφ).2 with
    ⟨C_lo, C_hi, hClo, hChi, hZbd⟩
  rcases hμ.2.2 with ⟨C, hC, hgibbs⟩
  let P := markovPotentialPressure T φ
  let D : ℝ := C * max C_hi C_lo⁻¹
  refine ⟨D, mul_pos hC (lt_of_lt_of_le hChi (le_max_left _ _)), fun w hw ↦ ?_⟩
  rcases hZbd w.length with ⟨hZlo, hZhi⟩
  rcases hgibbs w hw with ⟨hglo, hghi⟩
  have hZpos : 0 < markovPartitionSum T φ w.length := markovPartitionSum_pos hφ w.length
  have hφnn : 0 ≤ φ w := hφ.nonneg hw
  have hexp_inv : Real.exp (-(w.length : ℝ) * P) = (Real.exp ((w.length : ℝ) * P))⁻¹ := by
    rw [neg_mul, Real.exp_neg]
  have hinv_le : (markovPartitionSum T φ w.length)⁻¹ ≤
      C_lo⁻¹ * Real.exp (-(w.length : ℝ) * P) := by
    rw [hexp_inv, ← mul_inv]; exact inv_anti₀ (mul_pos hClo (Real.exp_pos _)) hZlo
  have hle_inv : C_hi⁻¹ * Real.exp (-(w.length : ℝ) * P) ≤
      (markovPartitionSum T φ w.length)⁻¹ := by
    rw [hexp_inv, ← mul_inv]; exact inv_anti₀ hZpos hZhi
  constructor
  · have hDinv : D⁻¹ ≤ (C * C_lo⁻¹)⁻¹ :=
      inv_anti₀ (mul_pos hC (inv_pos.mpr hClo))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hC.le)
    calc D⁻¹ * (φ w / markovPartitionSum T φ w.length)
        ≤ (C * C_lo⁻¹)⁻¹ * (φ w * (markovPartitionSum T φ w.length)⁻¹) := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hDinv (mul_nonneg hφnn (inv_nonneg.mpr hZpos.le))
      _ ≤ (C * C_lo⁻¹)⁻¹ * (φ w * (C_lo⁻¹ * Real.exp (-(w.length : ℝ) * P))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_le hφnn)
            (inv_nonneg.mpr (mul_pos hC (inv_pos.mpr hClo)).le)
      _ = C⁻¹ * (φ w * Real.exp (-(w.length : ℝ) * P)) := by field_simp [hC.ne', hClo.ne']
      _ ≤ (μ (oneSidedMarkovCylinder T w)).toReal := hglo
  · have hD2 : C * C_hi ≤ D := mul_le_mul_of_nonneg_left (le_max_left _ _) hC.le
    calc (μ (oneSidedMarkovCylinder T w)).toReal
        ≤ C * (φ w * Real.exp (-(w.length : ℝ) * P)) := hghi
      _ = (C * C_hi) * (φ w * (C_hi⁻¹ * Real.exp (-(w.length : ℝ) * P))) := by
          field_simp [hChi.ne']
      _ ≤ (C * C_hi) * (φ w / markovPartitionSum T φ w.length) := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_inv hφnn)
            (mul_nonneg hC.le hChi.le)
      _ ≤ D * (φ w / markovPartitionSum T φ w.length) :=
          mul_le_mul_of_nonneg_right hD2 (div_nonneg hφnn hZpos.le)

/-! ### Section 2: Cylinder σ-Algebra and Approximation -/

private def cylinderPiSystem (T : A → A → Prop) : Set (Set (OneSidedMarkovSpace T)) :=
  {S | S = ∅ ∨ ∃ w : List A, S = oneSidedMarkovCylinder T w}

private lemma isPiSystem_cylinderPiSystem (T : A → A → Prop) :
    IsPiSystem (cylinderPiSystem T) := by
  rintro S₁ (rfl | ⟨u, rfl⟩) S₂ (rfl | ⟨v, rfl⟩) hne <;> try (simp at hne)
  rcases hne with ⟨x, hxu, hxv⟩
  rw [oneSidedMarkovCylinder_def, Set.mem_ofPred_eq] at hxu hxv
  rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hxu hxv with huv | hvu
  · exact Or.inr ⟨v, Set.inter_eq_right.mpr fun y hyv ↦ by
      rw [oneSidedMarkovCylinder_def, Set.mem_ofPred_eq] at hyv ⊢
      exact huv.wordCylinder_subset hyv⟩
  · exact Or.inr ⟨u, Set.inter_eq_left.mpr fun y hyu ↦ by
      rw [oneSidedMarkovCylinder_def, Set.mem_ofPred_eq] at hyu ⊢
      exact hvu.wordCylinder_subset hyu⟩

private lemma measurableSpace_oneSidedMarkovSpace_eq_generateFrom_cylinders [Finite A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (T : A → A → Prop) :
    (inferInstance : MeasurableSpace (OneSidedMarkovSpace T)) =
      MeasurableSpace.generateFrom (cylinderPiSystem T) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  refine le_antisymm ?_ ?_
  · have hpi : (inferInstance : MeasurableSpace (OneSidedMarkovSpace T)) =
        ⨆ n : ℕ, MeasurableSpace.comap (fun x : OneSidedMarkovSpace T ↦ x.1 n) inferInstance := by
      change MeasurableSpace.comap Subtype.val MeasurableSpace.pi = _
      rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      exact iSup_congr fun n ↦ by rw [MeasurableSpace.comap_comp]; rfl
    rw [hpi, iSup_le_iff]
    intro n s ⟨E, _, hEs⟩
    subst hEs
    have hE : (fun x : OneSidedMarkovSpace T ↦ x.1 n) ⁻¹' E =
        ⋃ a ∈ (Finset.univ.filter fun a : A ↦ a ∈ E),
          {x : OneSidedMarkovSpace T | x.1 n = a} := by ext x; simp
    rw [hE]
    refine Finset.measurableSet_biUnion _ fun a _ ↦ ?_
    let Γ := (wordsOfLengthFinset A (n + 1)).filter fun w ↦ w[n]? = some a
    have hcoord : {x : OneSidedMarkovSpace T | x.1 n = a} =
        ⋃ w ∈ Γ, oneSidedMarkovCylinder T w := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_oneSidedMarkovCylinder_iff, Γ,
        Finset.mem_filter, mem_wordsOfLengthFinset_iff]
      constructor
      · intro hxa
        let w : List A := List.ofFn fun i : Fin (n + 1) ↦ x.1 i.1
        refine ⟨w, ⟨List.length_ofFn, ?_⟩, fun i hi ↦ ?_⟩
        · rw [List.getElem?_ofFn]; simp [hxa]
        · simp only [w, List.getElem_ofFn]
      · rintro ⟨w, ⟨hwlen, hwn⟩, hxw⟩
        have h2 : w[n]'(by omega) = a := by
          rw [List.getElem?_eq_getElem (by omega)] at hwn; exact Option.some.inj hwn
        exact (hxw n (by omega)).trans h2
    rw [hcoord]
    exact Finset.measurableSet_biUnion _ fun w _ ↦
      MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨w, rfl⟩)
  · rw [MeasurableSpace.generateFrom_le_iff]
    rintro S (rfl | ⟨w, rfl⟩)
    · exact show MeasurableSet (∅ : Set (OneSidedMarkovSpace T)) from MeasurableSet.empty
    · exact show MeasurableSet (oneSidedMarkovCylinder T w) from
        measurableSet_oneSidedMarkovCylinder T w

private lemma measure_eq_of_cylinder_eq [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {T : A → A → Prop}
    {μ ν : Measure (OneSidedMarkovSpace T)} [IsFiniteMeasure μ]
    (h : ∀ w : List A, μ (oneSidedMarkovCylinder T w) = ν (oneSidedMarkovCylinder T w)) :
    μ = ν := by
  refine Measure.ext_of_generateFrom_of_iUnion (cylinderPiSystem T) (fun _ ↦ Set.univ)
    (measurableSpace_oneSidedMarkovSpace_eq_generateFrom_cylinders T)
    (isPiSystem_cylinderPiSystem T) (Set.iUnion_const Set.univ)
    (fun _ ↦ Or.inr ⟨[], (oneSidedMarkovCylinder_nil T).symm⟩)
    (fun _ ↦ measure_ne_top μ Set.univ) ?_
  rintro S (rfl | ⟨w, rfl⟩)
  · simp
  · exact h w

private def IsLevelCylinderUnion [Fintype A] (T : A → A → Prop)
    (U : Set (OneSidedMarkovSpace T)) : Prop :=
  ∃ n : ℕ, ∃ Γ : Finset (List A), Γ ⊆ oneSidedMarkovWordsFinset T n ∧
    U = ⋃ w ∈ Γ, oneSidedMarkovCylinder T w

private lemma pairwiseDisjoint_oneSidedMarkovCylinder_of_subset [Fintype A] {T : A → A → Prop}
    {n : ℕ} {Γ : Finset (List A)} (hΓ : Γ ⊆ oneSidedMarkovWordsFinset T n) :
    Set.PairwiseDisjoint (Γ : Set (List A)) (oneSidedMarkovCylinder T) := by
  intro u hu v hv huv
  refine disjoint_oneSidedMarkovCylinder_of_not_prefix ?_
  have hul : u.length = n := (mem_oneSidedMarkovWordsFinset_iff.mp (hΓ hu)).1
  have hvl : v.length = n := (mem_oneSidedMarkovWordsFinset_iff.mp (hΓ hv)).1
  rintro (h | h)
  · exact huv (h.eq_of_length (hul.trans hvl.symm))
  · exact huv (h.eq_of_length (hvl.trans hul.symm)).symm

private lemma isLevelCylinderUnion_refine [Fintype A] {T : A → A → Prop} {n m : ℕ}
    (hnm : n ≤ m) {Γ : Finset (List A)} (hΓ : Γ ⊆ oneSidedMarkovWordsFinset T n) :
    ∃ Γ' : Finset (List A), Γ' ⊆ oneSidedMarkovWordsFinset T m ∧
      (⋃ w ∈ Γ', oneSidedMarkovCylinder T w) = ⋃ u ∈ Γ, oneSidedMarkovCylinder T u := by
  classical
  let Γ' := (oneSidedMarkovWordsFinset T m).filter fun w ↦ w.take n ∈ Γ
  refine ⟨Γ', Finset.filter_subset _ _, ?_⟩
  ext x
  simp only [Set.mem_iUnion, Γ', Finset.mem_filter]
  constructor
  · rintro ⟨w, ⟨_, hwt⟩, hxw⟩
    refine ⟨w.take n, hwt, mem_oneSidedMarkovCylinder_iff.mpr fun i hi ↦ ?_⟩
    have hiw : i < w.length := by simp only [List.length_take] at hi; omega
    rw [List.getElem_take]
    exact mem_oneSidedMarkovCylinder_iff.mp hxw i hiw
  · rintro ⟨u, huΓ, hxu⟩
    have hul : u.length = n := (mem_oneSidedMarkovWordsFinset_iff.mp (hΓ huΓ)).1
    let w : List A := List.ofFn fun i : Fin m ↦ x.1 i.1
    have hxw : x ∈ oneSidedMarkovCylinder T w :=
      mem_oneSidedMarkovCylinder_iff.mpr fun i hi ↦ by simp [w]
    have hwm : w ∈ oneSidedMarkovWordsFinset T m :=
      mem_oneSidedMarkovWordsFinset_iff.mpr
        ⟨by simp [w], isAdmissibleMarkovWord_of_prefix_oneSided
          (mem_oneSidedMarkovCylinder_iff.mp hxw)⟩
    have hwt : w.take n = u := by
      refine List.ext_getElem (by simp [w, hul, hnm]) fun i hi1 hi2 ↦ ?_
      rw [List.getElem_take]
      have hiw : i < w.length := by simp only [List.length_take] at hi1; omega
      exact (mem_oneSidedMarkovCylinder_iff.mp hxw i hiw).symm.trans
        (mem_oneSidedMarkovCylinder_iff.mp hxu i hi2)
    exact ⟨w, ⟨hwm, hwt.symm ▸ huΓ⟩, hxw⟩

private lemma isLevelCylinderUnion_compl [Fintype A] {T : A → A → Prop}
    {U : Set (OneSidedMarkovSpace T)} (hU : IsLevelCylinderUnion T U) :
    IsLevelCylinderUnion T Uᶜ := by
  classical
  rcases hU with ⟨n, Γ, hΓ, rfl⟩
  refine ⟨n, oneSidedMarkovWordsFinset T n \ Γ, Finset.sdiff_subset, ?_⟩
  ext x
  rcases (isFiniteMaximalAntichain_iff.mp
      (isFiniteMaximalAntichain_oneSidedMarkovWordsFinset T n)).2 x with
    ⟨w, ⟨hwW, hxw⟩, huniq⟩
  simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_sdiff]
  constructor
  · intro hnot; exact ⟨w, ⟨hwW, fun hwΓ ↦ hnot ⟨w, hwΓ, hxw⟩⟩, hxw⟩
  · rintro ⟨v, ⟨hvW, hvnot⟩, hxv⟩ ⟨u, huΓ, hxu⟩
    exact hvnot ((huniq v ⟨hvW, hxv⟩).symm ▸ (huniq u ⟨hΓ huΓ, hxu⟩) ▸ huΓ)

private lemma isLevelCylinderUnion_biUnion_finset [Fintype A] {T : A → A → Prop} {ι : Type*}
    (s : Finset ι) {U : ι → Set (OneSidedMarkovSpace T)}
    (hU : ∀ i ∈ s, IsLevelCylinderUnion T (U i)) :
    IsLevelCylinderUnion T (⋃ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, ∅, Finset.empty_subset _, by simp⟩
  | @insert a s _ ih =>
    rcases hU a (Finset.mem_insert_self a s) with ⟨n₁, Γ₁, hΓ₁, hEq₁⟩
    rcases ih (fun i hi ↦ hU i (Finset.mem_insert_of_mem hi)) with ⟨n₂, Γ₂, hΓ₂, hEq₂⟩
    rcases isLevelCylinderUnion_refine (le_max_left n₁ n₂) hΓ₁ with ⟨Γ₁', hΓ₁', hR₁⟩
    rcases isLevelCylinderUnion_refine (le_max_right n₁ n₂) hΓ₂ with ⟨Γ₂', hΓ₂', hR₂⟩
    refine ⟨max n₁ n₂, Γ₁' ∪ Γ₂', Finset.union_subset hΓ₁' hΓ₂', ?_⟩
    have hSplit : (⋃ i ∈ insert a s, U i) = U a ∪ ⋃ i ∈ s, U i := by ext x; simp
    rw [hSplit, hEq₁, hEq₂, ← hR₁, ← hR₂]
    ext x; simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_union]; aesop

private lemma exists_levelCylinderUnion_approx [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {T : A → A → Prop}
    (μ : Measure (OneSidedMarkovSpace T)) [IsFiniteMeasure μ]
    {E : Set (OneSidedMarkovSpace T)} (hE : MeasurableSet E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set (OneSidedMarkovSpace T), IsLevelCylinderUnion T U ∧
      μ (symmDiff E U) < ENNReal.ofReal ε := by
  classical
  let m₀ : MeasurableSpace (OneSidedMarkovSpace T) := inferInstance
  have hgen : m₀ = MeasurableSpace.generateFrom (cylinderPiSystem T) :=
    measurableSpace_oneSidedMarkovSpace_eq_generateFrom_cylinders T
  let 𝒜 : MeasurableSpace (OneSidedMarkovSpace T) :=
    { MeasurableSet' := fun S ↦
        MeasurableSet[m₀] S ∧ ∀ δ : ℝ, 0 < δ → ∃ U, IsLevelCylinderUnion T U ∧
          μ (symmDiff S U) < ENNReal.ofReal δ
      measurableSet_empty := ⟨MeasurableSet.empty, fun δ hδ ↦
        ⟨∅, ⟨0, ∅, Finset.empty_subset _, by simp⟩, by simp [ENNReal.ofReal_pos.mpr hδ]⟩⟩
      measurableSet_compl := fun S ⟨hSm, hSa⟩ ↦ ⟨hSm.compl, fun δ hδ ↦ by
        rcases hSa δ hδ with ⟨U, hU, hlt⟩
        have hsd : symmDiff Sᶜ Uᶜ = symmDiff S U := by ext x; simp [symmDiff]; tauto
        exact ⟨Uᶜ, isLevelCylinderUnion_compl hU, by rwa [hsd]⟩⟩
      measurableSet_iUnion := fun f hf ↦ ⟨MeasurableSet.iUnion fun n ↦ (hf n).1, fun δ hδ ↦ by
        let tail : ℕ → Set (OneSidedMarkovSpace T) :=
          fun N ↦ (⋃ k, f k) \ (⋃ k ∈ Finset.range N, f k)
        have htail_meas : ∀ N, MeasurableSet[m₀] (tail N) := fun N ↦
          (MeasurableSet.iUnion fun k ↦ (hf k).1).diff
            (Finset.measurableSet_biUnion _ fun k _ ↦ (hf k).1)
        have htail_anti : Antitone tail := fun m n hmn x hx ↦
          ⟨hx.1, fun hx2 ↦ hx.2 (by
            rcases Set.mem_iUnion₂.mp hx2 with ⟨k, hk, hxk⟩
            exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr
              (lt_of_lt_of_le (Finset.mem_range.mp hk) hmn), hxk⟩)⟩
        have htail_inter : (⋂ N, tail N) = ∅ := by
          ext x
          simp only [Set.mem_iInter, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range,
            Set.mem_empty_iff_false, iff_false, tail]
          intro h; rcases (h 0).1 with ⟨k, hxk⟩
          exact (h (k + 1)).2 ⟨k, Nat.lt_succ_self k, hxk⟩
        have htend : Filter.Tendsto (fun N ↦ μ (tail N)) Filter.atTop (𝓝 0) := by
          have := MeasureTheory.tendsto_measure_iInter_atTop
            (fun N ↦ (htail_meas N).nullMeasurableSet) htail_anti ⟨0, measure_ne_top μ _⟩
          rwa [htail_inter, measure_empty] at this
        have hhalf : (0 : ℝ≥0∞) < ENNReal.ofReal (δ / 2) :=
          ENNReal.ofReal_pos.mpr (half_pos hδ)
        rcases (htend.eventually (Iio_mem_nhds hhalf)).exists with ⟨N, htail_lt⟩
        have hstep_pos : 0 < δ / (2 * ((N : ℝ) + 1)) := by positivity
        choose U hU_lvl hU_lt using fun k : ℕ ↦ (hf k).2 (δ / (2 * ((N : ℝ) + 1))) hstep_pos
        let U_tot := ⋃ k ∈ Finset.range N, U k
        refine ⟨U_tot, isLevelCylinderUnion_biUnion_finset (Finset.range N) (fun k _ ↦ hU_lvl k),
          ?_⟩
        have hsub : symmDiff (⋃ k, f k) U_tot ⊆
            tail N ∪ ⋃ k ∈ Finset.range N, symmDiff (f k) (U k) := by
          intro x hx
          rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
          · by_cases hmem : x ∈ ⋃ k ∈ Finset.range N, f k
            · right; rcases Set.mem_iUnion₂.mp hmem with ⟨k, hk, hxk⟩
              exact Set.mem_iUnion₂.mpr ⟨k, hk, Or.inl ⟨hxk, fun hxu ↦
                hx2 (Set.mem_iUnion₂.mpr ⟨k, hk, hxu⟩)⟩⟩
            · exact Or.inl ⟨hx1, hmem⟩
          · right; rcases Set.mem_iUnion₂.mp hx1 with ⟨k, hk, hxu⟩
            exact Set.mem_iUnion₂.mpr ⟨k, hk, Or.inr ⟨hxu, fun hxk ↦
              hx2 (Set.mem_iUnion.mpr ⟨k, hxk⟩)⟩⟩
        have hsum_le : ∑ k ∈ Finset.range N, μ (symmDiff (f k) (U k)) ≤
            ENNReal.ofReal (δ / 2) := by
          calc ∑ k ∈ Finset.range N, μ (symmDiff (f k) (U k))
              ≤ ∑ _k ∈ Finset.range N, ENNReal.ofReal (δ / (2 * ((N : ℝ) + 1))) :=
                Finset.sum_le_sum fun k _ ↦ (hU_lt k).le
            _ = ENNReal.ofReal ((N : ℝ) * (δ / (2 * ((N : ℝ) + 1)))) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                  ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
            _ ≤ ENNReal.ofReal (δ / 2) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
                have hfrac : (N : ℝ) / ((N : ℝ) + 1) ≤ 1 := (div_le_one hpos).mpr (by linarith)
                have heq : (N : ℝ) * (δ / (2 * ((N : ℝ) + 1))) =
                    (δ / 2) * ((N : ℝ) / ((N : ℝ) + 1)) := by field_simp [hpos.ne']
                nlinarith
        calc μ (symmDiff (⋃ k, f k) U_tot)
            ≤ μ (tail N) + ∑ k ∈ Finset.range N, μ (symmDiff (f k) (U k)) :=
              (measure_mono hsub).trans ((measure_union_le _ _).trans
                (add_le_add le_rfl (measure_biUnion_finset_le _ _)))
          _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
              ENNReal.add_lt_add_of_lt_of_le (by simp) htail_lt hsum_le
          _ = ENNReal.ofReal δ := by
              rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]⟩ }
  have hle : m₀ ≤ 𝒜 := by
    rw [hgen, MeasurableSpace.generateFrom_le_iff]
    rintro S (rfl | ⟨w, rfl⟩)
    · exact 𝒜.measurableSet_empty
    · refine ⟨measurableSet_oneSidedMarkovCylinder T w, fun δ hδ ↦
        ⟨oneSidedMarkovCylinder T w, ?_, by simp [ENNReal.ofReal_pos.mpr hδ]⟩⟩
      by_cases hw : IsAdmissibleMarkovWord T w
      · exact ⟨w.length, {w}, fun v hv ↦ by
          rw [Finset.mem_singleton.mp hv]; exact mem_oneSidedMarkovWordsFinset_iff.mpr ⟨rfl, hw⟩,
          by simp⟩
      · exact ⟨0, ∅, Finset.empty_subset _, by
          simp [oneSidedMarkovCylinder_eq_empty_of_not_isAdmissible hw]⟩
  exact (hle E hE).2 ε hε

/-! ### Section 3: Ergodicity and Uniqueness of Gibbs Measures -/

private lemma toReal_le_toReal_add_of_symmDiff_lt {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {E U : Set X} {ε : ℝ} (hε : 0 < ε)
    (hlt : μ (symmDiff E U) < ENNReal.ofReal ε) :
    (μ E).toReal ≤ (μ U).toReal + ε := by
  have hsub : E ⊆ U ∪ symmDiff E U := fun x hx ↦
    by_cases (fun hxU : x ∈ U ↦ Or.inl hxU) (fun hxU ↦ Or.inr (Or.inl ⟨hx, hxU⟩))
  have h1 : μ E ≤ μ U + ENNReal.ofReal ε :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hlt.le))
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ U, by simp⟩) h1
  rwa [ENNReal.toReal_add (measure_ne_top μ U) (by simp), ENNReal.toReal_ofReal hε.le] at h2

/-- Every Gibbs measure for a weak quasi-multiplicative potential at its pressure `P(φ)` is
ergodic with respect to the one-sided Markov shift. -/
theorem ergodic_of_isGibbsMeasureOnMarkov [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {T : A → A → Prop} {φ : List A → ℝ}
    {μ : Measure (OneSidedMarkovSpace T)}
    (hφ : IsWeakQuasiMultiplicative T φ)
    (hμ : IsGibbsMeasureOnMarkov T φ (markovPotentialPressure T φ) μ) :
    Ergodic (oneSidedMarkovShift T) μ := by
  have : IsProbabilityMeasure μ := hμ.1
  let P : ℝ := markovPotentialPressure T φ
  let σ := oneSidedMarkovShift T
  rcases (isWeakQuasiMultiplicative_iff.mp hφ).2.2.2 with ⟨C₂, hC₂, z, hqm⟩
  rcases hμ.2.2 with ⟨C, hC, hgibbs⟩
  let Ez : ℝ := Real.exp (-(z : ℝ) * max P 0)
  let c₀ : ℝ := C⁻¹ * C₂⁻¹ * C⁻¹ * C⁻¹ * Ez
  have hc₀ : 0 < c₀ := by positivity
  have hcyl_mix : ∀ u v : List A, IsAdmissibleMarkovWord T u → IsAdmissibleMarkovWord T v →
      c₀ * (μ (oneSidedMarkovCylinder T u)).toReal * (μ (oneSidedMarkovCylinder T v)).toReal ≤
        ∑ j ∈ Finset.range (z + 1),
          (μ (oneSidedMarkovCylinder T u ∩ σ^[u.length + j] ⁻¹'
            oneSidedMarkovCylinder T v)).toReal := by
    intro u v hu hv
    rcases hqm u v hu hv with ⟨k, hk, hadm, hφle⟩
    have hsub : oneSidedMarkovCylinder T (u ++ k ++ v) ⊆
        oneSidedMarkovCylinder T u ∩ σ^[u.length + k.length] ⁻¹' oneSidedMarkovCylinder T v := by
      intro x hx
      rw [mem_oneSidedMarkovCylinder_iff] at hx
      refine ⟨mem_oneSidedMarkovCylinder_iff.mpr fun i hi ↦ ?_,
        mem_oneSidedMarkovCylinder_iff.mpr fun i hi ↦ ?_⟩
      · have h1 := hx i (by simp only [List.length_append]; omega)
        rwa [List.getElem_append_left (by simp only [List.length_append]; omega),
          List.getElem_append_left hi] at h1
      · rw [oneSidedMarkovShift_iterate_val_apply]
        have h1 := hx (i + (u.length + k.length)) (by simp only [List.length_append]; omega)
        rw [List.getElem_append_right (by simp only [List.length_append]; omega)] at h1
        have hidx : i + (u.length + k.length) - (u ++ k).length = i := by
          simp only [List.length_append]; omega
        simpa [hidx] using h1
    have hμ_le : (μ (oneSidedMarkovCylinder T (u ++ k ++ v))).toReal ≤
        ∑ j ∈ Finset.range (z + 1),
          (μ (oneSidedMarkovCylinder T u ∩ σ^[u.length + j] ⁻¹'
            oneSidedMarkovCylinder T v)).toReal :=
      (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans
        (Finset.single_le_sum
          (f := fun j ↦ (μ (oneSidedMarkovCylinder T u ∩
            σ^[u.length + j] ⁻¹' oneSidedMarkovCylinder T v)).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
    have hexp_k : Ez ≤ Real.exp (-(k.length : ℝ) * P) := Real.exp_le_exp.mpr <| by
      have hkR : (k.length : ℝ) ≤ (z : ℝ) := by exact_mod_cast hk
      nlinarith [le_max_left P 0, le_max_right P 0]
    have hexp_eq : Real.exp (-(k.length : ℝ) * P) *
        (Real.exp (-(u.length : ℝ) * P) * Real.exp (-(v.length : ℝ) * P)) =
        Real.exp (-((u ++ k ++ v).length : ℝ) * P) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      simp only [List.length_append, Nat.cast_add]; ring
    have hmul_uv := mul_le_mul (hgibbs u hu).2 (hgibbs v hv).2 ENNReal.toReal_nonneg
      (mul_nonneg hC.le (mul_nonneg (hφ.nonneg hu) (Real.exp_pos _).le))
    refine (?_ : c₀ * (μ (oneSidedMarkovCylinder T u)).toReal *
        (μ (oneSidedMarkovCylinder T v)).toReal ≤
        (μ (oneSidedMarkovCylinder T (u ++ k ++ v))).toReal).trans hμ_le
    calc c₀ * (μ (oneSidedMarkovCylinder T u)).toReal *
          (μ (oneSidedMarkovCylinder T v)).toReal
        = c₀ * ((μ (oneSidedMarkovCylinder T u)).toReal *
            (μ (oneSidedMarkovCylinder T v)).toReal) := by ring
      _ ≤ c₀ * ((C * (φ u * Real.exp (-(u.length : ℝ) * P))) *
            (C * (φ v * Real.exp (-(v.length : ℝ) * P)))) :=
          mul_le_mul_of_nonneg_left hmul_uv hc₀.le
      _ = C⁻¹ * C₂⁻¹ * (Ez * (φ u * φ v) *
            (Real.exp (-(u.length : ℝ) * P) * Real.exp (-(v.length : ℝ) * P))) := by
          dsimp only [c₀]; field_simp [hC.ne', hC₂.ne']
      _ ≤ C⁻¹ * C₂⁻¹ * (Real.exp (-(k.length : ℝ) * P) * (C₂ * φ (u ++ k ++ v)) *
            (Real.exp (-(u.length : ℝ) * P) * Real.exp (-(v.length : ℝ) * P))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul hexp_k hφle (mul_nonneg (hφ.nonneg hu) (hφ.nonneg hv))
              (Real.exp_pos _).le) (by positivity)) (by positivity)
      _ = C⁻¹ * (φ (u ++ k ++ v) * Real.exp (-((u ++ k ++ v).length : ℝ) * P)) := by
          rw [← hexp_eq]; field_simp [hC.ne', hC₂.ne']
      _ ≤ (μ (oneSidedMarkovCylinder T (u ++ k ++ v))).toReal := (hgibbs (u ++ k ++ v) hadm).1
  have hunion_mix : ∀ (N M : ℕ) (ΓU ΓV : Finset (List A)),
      ΓU ⊆ oneSidedMarkovWordsFinset T N → ΓV ⊆ oneSidedMarkovWordsFinset T M →
      c₀ * (μ (⋃ u ∈ ΓU, oneSidedMarkovCylinder T u)).toReal *
          (μ (⋃ v ∈ ΓV, oneSidedMarkovCylinder T v)).toReal ≤
        ∑ j ∈ Finset.range (z + 1),
          (μ ((⋃ u ∈ ΓU, oneSidedMarkovCylinder T u) ∩
            σ^[N + j] ⁻¹' (⋃ v ∈ ΓV, oneSidedMarkovCylinder T v))).toReal := by
    intro N M ΓU ΓV hΓU hΓV
    have hμU : (μ (⋃ u ∈ ΓU, oneSidedMarkovCylinder T u)).toReal =
        ∑ u ∈ ΓU, (μ (oneSidedMarkovCylinder T u)).toReal := by
      rw [measure_biUnion_finset (pairwiseDisjoint_oneSidedMarkovCylinder_of_subset hΓU)
        (fun u _ ↦ measurableSet_oneSidedMarkovCylinder T u),
        ENNReal.toReal_sum fun u _ ↦ measure_ne_top μ _]
    have hμV : (μ (⋃ v ∈ ΓV, oneSidedMarkovCylinder T v)).toReal =
        ∑ v ∈ ΓV, (μ (oneSidedMarkovCylinder T v)).toReal := by
      rw [measure_biUnion_finset (pairwiseDisjoint_oneSidedMarkovCylinder_of_subset hΓV)
        (fun v _ ↦ measurableSet_oneSidedMarkovCylinder T v),
        ENNReal.toReal_sum fun v _ ↦ measure_ne_top μ _]
    have hμUV : ∀ j : ℕ,
        (μ ((⋃ u ∈ ΓU, oneSidedMarkovCylinder T u) ∩
          σ^[N + j] ⁻¹' (⋃ v ∈ ΓV, oneSidedMarkovCylinder T v))).toReal =
        ∑ u ∈ ΓU, ∑ v ∈ ΓV,
          (μ (oneSidedMarkovCylinder T u ∩
            σ^[N + j] ⁻¹' oneSidedMarkovCylinder T v)).toReal := by
      intro j
      have hset : (⋃ u ∈ ΓU, oneSidedMarkovCylinder T u) ∩
            σ^[N + j] ⁻¹' (⋃ v ∈ ΓV, oneSidedMarkovCylinder T v) =
          ⋃ u ∈ ΓU, ⋃ v ∈ ΓV,
            (oneSidedMarkovCylinder T u ∩ σ^[N + j] ⁻¹' oneSidedMarkovCylinder T v) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion]; tauto
      have hmeas_uv : ∀ u v, MeasurableSet
          (oneSidedMarkovCylinder T u ∩ σ^[N + j] ⁻¹' oneSidedMarkovCylinder T v) := fun u v ↦
        (measurableSet_oneSidedMarkovCylinder T u).inter
          (((measurable_oneSidedMarkovShift T).iterate (N + j))
            (measurableSet_oneSidedMarkovCylinder T v))
      have hdisjU : Set.PairwiseDisjoint (ΓU : Set (List A)) (fun u ↦ ⋃ v ∈ ΓV,
          oneSidedMarkovCylinder T u ∩ σ^[N + j] ⁻¹' oneSidedMarkovCylinder T v) := by
        intro u₁ hu₁ u₂ hu₂ hne
        rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
        rcases Set.mem_iUnion₂.mp hx₁ with ⟨_, _, hx₁u, _⟩
        rcases Set.mem_iUnion₂.mp hx₂ with ⟨_, _, hx₂u, _⟩
        exact Set.disjoint_left.mp
          (pairwiseDisjoint_oneSidedMarkovCylinder_of_subset hΓU hu₁ hu₂ hne) hx₁u hx₂u
      have hdisjV : ∀ u, Set.PairwiseDisjoint (ΓV : Set (List A))
          (fun v ↦ oneSidedMarkovCylinder T u ∩ σ^[N + j] ⁻¹' oneSidedMarkovCylinder T v) := by
        intro u v₁ hv₁ v₂ hv₂ hne
        rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
        exact Set.disjoint_left.mp
          (pairwiseDisjoint_oneSidedMarkovCylinder_of_subset hΓV hv₁ hv₂ hne) hx₁.2 hx₂.2
      rw [hset, measure_biUnion_finset hdisjU (fun u _ ↦
        Finset.measurableSet_biUnion ΓV fun v _ ↦ hmeas_uv u v),
        ENNReal.toReal_sum fun u _ ↦ measure_ne_top μ _]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [measure_biUnion_finset (hdisjV u) (fun v _ ↦ hmeas_uv u v),
        ENNReal.toReal_sum fun v _ ↦ measure_ne_top μ _]
    calc c₀ * (μ (⋃ u ∈ ΓU, oneSidedMarkovCylinder T u)).toReal *
          (μ (⋃ v ∈ ΓV, oneSidedMarkovCylinder T v)).toReal
        = ∑ u ∈ ΓU, ∑ v ∈ ΓV, c₀ * (μ (oneSidedMarkovCylinder T u)).toReal *
            (μ (oneSidedMarkovCylinder T v)).toReal := by
          rw [hμU, hμV]; simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ ∑ u ∈ ΓU, ∑ v ∈ ΓV, ∑ j ∈ Finset.range (z + 1),
            (μ (oneSidedMarkovCylinder T u ∩
              σ^[N + j] ⁻¹' oneSidedMarkovCylinder T v)).toReal := by
          refine Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ ?_
          rcases mem_oneSidedMarkovWordsFinset_iff.mp (hΓU hu) with ⟨hul, huadm⟩
          rcases mem_oneSidedMarkovWordsFinset_iff.mp (hΓV hv) with ⟨_, hvadm⟩
          simpa [hul] using hcyl_mix u v huadm hvadm
      _ = ∑ u ∈ ΓU, ∑ j ∈ Finset.range (z + 1), ∑ v ∈ ΓV,
            (μ (oneSidedMarkovCylinder T u ∩
              σ^[N + j] ⁻¹' oneSidedMarkovCylinder T v)).toReal :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ j ∈ Finset.range (z + 1), ∑ u ∈ ΓU, ∑ v ∈ ΓV,
            (μ (oneSidedMarkovCylinder T u ∩
              σ^[N + j] ⁻¹' oneSidedMarkovCylinder T v)).toReal := Finset.sum_comm
      _ = ∑ j ∈ Finset.range (z + 1),
            (μ ((⋃ u ∈ ΓU, oneSidedMarkovCylinder T u) ∩
              σ^[N + j] ⁻¹' (⋃ v ∈ ΓV, oneSidedMarkovCylinder T v))).toReal :=
          Finset.sum_congr rfl fun j _ ↦ (hμUV j).symm
  refine ⟨hμ.2.1, ⟨fun E hE hEinv ↦ ?_⟩⟩
  rcases hE with ⟨E₀, hE₀, hEE₀⟩
  have hE₀_inv : σ ⁻¹' E₀ =ᵐ[μ] E₀ :=
    (hμ.2.1.quasiMeasurePreserving.preimage_ae_eq hEE₀.symm).trans (hEinv.trans hEE₀)
  have hE₀_inv_iter : ∀ k : ℕ, σ^[k] ⁻¹' E₀ =ᵐ[μ] E₀ := fun k ↦ by
    induction k with
    | zero => exact Filter.EventuallyEqSet.rfl
    | succ k ih =>
      rw [Function.iterate_succ, Set.preimage_comp]
      exact (hμ.2.1.quasiMeasurePreserving.preimage_ae_eq ih).trans hE₀_inv
  have hprod_zero : (μ E₀).toReal * (μ E₀ᶜ).toReal = 0 := by
    by_contra hne
    have hpos : 0 < (μ E₀).toReal * (μ E₀ᶜ).toReal :=
      lt_of_le_of_ne (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Ne.symm hne)
    let B : ℝ := 2 * ((z : ℝ) + 1) + 3 * c₀
    have hB : 0 < B := by positivity
    let ε : ℝ := min 1 ((c₀ * ((μ E₀).toReal * (μ E₀ᶜ).toReal)) / (2 * B))
    have hε : 0 < ε := lt_min zero_lt_one (by positivity)
    rcases exists_levelCylinderUnion_approx μ hE₀ hε with ⟨_, ⟨N, ΓU, hΓU, rfl⟩, hU_lt⟩
    rcases exists_levelCylinderUnion_approx μ hE₀.compl hε with ⟨_, ⟨M, ΓV, hΓV, rfl⟩, hV_lt⟩
    let U := ⋃ u ∈ ΓU, oneSidedMarkovCylinder T u
    let V := ⋃ v ∈ ΓV, oneSidedMarkovCylinder T v
    have hEU := toReal_le_toReal_add_of_symmDiff_lt hε hU_lt
    have hEV := toReal_le_toReal_add_of_symmDiff_lt hε hV_lt
    have hle1 : ∀ S : Set (OneSidedMarkovSpace T), (μ S).toReal ≤ 1 := fun S ↦ by
      simpa [measure_univ] using
        ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (subset_univ S))
    have hU1 := hle1 U; have hV1 := hle1 V
    have hterm_le : ∀ j : ℕ, (μ (U ∩ σ^[N + j] ⁻¹' V)).toReal ≤ 2 * ε := by
      intro j
      have hsub : U ∩ σ^[N + j] ⁻¹' V ⊆
          (symmDiff E₀ U ∪ σ^[N + j] ⁻¹' symmDiff E₀ᶜ V) ∪ (E₀ ∩ σ^[N + j] ⁻¹' E₀ᶜ) := by
        rintro x ⟨hxU, hxV⟩
        by_cases hxE : x ∈ E₀
        · by_cases hσE : σ^[N + j] x ∈ E₀
          · exact Or.inl (Or.inr (Or.inr ⟨hxV, fun h ↦ h hσE⟩))
          · exact Or.inr ⟨hxE, hσE⟩
        · exact Or.inl (Or.inl (Or.inr ⟨hxU, hxE⟩))
      have hnull : μ (E₀ ∩ σ^[N + j] ⁻¹' E₀ᶜ) = 0 := by
        refine measure_mono_null ?_ (ae_iff.mp <| (hE₀_inv_iter (N + j)).mono
          fun x hmem (hx : x ∈ E₀ ∩ σ^[N + j] ⁻¹' E₀ᶜ) ↦ hx.2 (hmem.mpr hx.1))
        exact fun x hx hnot ↦ hnot hx
      have hmeas_sd : MeasurableSet (symmDiff E₀ᶜ V) :=
        hE₀.compl.symmDiff (Finset.measurableSet_biUnion ΓV fun v _ ↦
          measurableSet_oneSidedMarkovCylinder T v)
      have h1 : μ (U ∩ σ^[N + j] ⁻¹' V) ≤ ENNReal.ofReal (2 * ε) :=
        calc μ (U ∩ σ^[N + j] ⁻¹' V)
            ≤ μ (symmDiff E₀ U ∪ σ^[N + j] ⁻¹' symmDiff E₀ᶜ V) +
                μ (E₀ ∩ σ^[N + j] ⁻¹' E₀ᶜ) := (measure_mono hsub).trans (measure_union_le _ _)
          _ ≤ μ (symmDiff E₀ U) + μ (σ^[N + j] ⁻¹' symmDiff E₀ᶜ V) := by
              rw [hnull, add_zero]; exact measure_union_le _ _
          _ = μ (symmDiff E₀ U) + μ (symmDiff E₀ᶜ V) := by
              rw [(hμ.2.1.iterate (N + j)).measure_preimage hmeas_sd.nullMeasurableSet]
          _ ≤ ENNReal.ofReal ε + ENNReal.ofReal ε := add_le_add hU_lt.le hV_lt.le
          _ = ENNReal.ofReal (2 * ε) := by rw [← ENNReal.ofReal_add hε.le hε.le, two_mul]
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * ε)] at h2
    have hsum_le : ∑ j ∈ Finset.range (z + 1), (μ (U ∩ σ^[N + j] ⁻¹' V)).toReal ≤
        ((z : ℝ) + 1) * (2 * ε) :=
      (Finset.sum_le_sum fun j _ ↦ hterm_le j).trans <| by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; linarith
    have hmix := (hunion_mix N M ΓU ΓV hΓU hΓV).trans hsum_le
    have hprod_le : (μ E₀).toReal * (μ E₀ᶜ).toReal ≤ (μ U).toReal * (μ V).toReal + 3 * ε := by
      have hmul := mul_le_mul hEU hEV ENNReal.toReal_nonneg (by positivity)
      have hε1 : ε ≤ 1 := min_le_left _ _
      nlinarith [sq_nonneg ε, ENNReal.toReal_nonneg (a := μ U), ENNReal.toReal_nonneg (a := μ V)]
    have hBε : B * ε ≤ (c₀ * ((μ E₀).toReal * (μ E₀ᶜ).toReal)) / 2 := by
      have := mul_le_mul_of_nonneg_left (min_le_right 1
        ((c₀ * ((μ E₀).toReal * (μ E₀ᶜ).toReal)) / (2 * B))) hB.le
      have hsimp : B * (c₀ * ((μ E₀).toReal * (μ E₀ᶜ).toReal) / (2 * B)) =
          (c₀ * ((μ E₀).toReal * (μ E₀ᶜ).toReal)) / 2 := by field_simp [hB.ne']
      linarith
    have hfinal : c₀ * ((μ E₀).toReal * (μ E₀ᶜ).toReal) ≤ B * ε := by
      have := mul_le_mul_of_nonneg_left hprod_le hc₀.le; dsimp only [B]; nlinarith
    linarith [mul_pos hc₀ hpos]
  rw [Filter.eventuallyEmptyOrUniv_iff']
  rcases mul_eq_zero.mp hprod_zero with h0 | h0
  · exact Or.inl <| hEE₀.trans <| ae_eq_empty.mpr <|
      ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (measure_ne_top μ E₀)
  · exact Or.inr <| hEE₀.trans <| ae_eq_univ.mpr <|
      ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (measure_ne_top μ E₀ᶜ)

/-- Uniqueness of the Gibbs measure for a weak quasi-multiplicative potential at its pressure. -/
theorem eq_of_isGibbsMeasureOnMarkov [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {T : A → A → Prop} {φ : List A → ℝ}
    {μ₁ μ₂ : Measure (OneSidedMarkovSpace T)}
    (hφ : IsWeakQuasiMultiplicative T φ)
    (hμ₁ : IsGibbsMeasureOnMarkov T φ (markovPotentialPressure T φ) μ₁)
    (hμ₂ : IsGibbsMeasureOnMarkov T φ (markovPotentialPressure T φ) μ₂) :
    μ₁ = μ₂ := by
  have : IsProbabilityMeasure μ₁ := hμ₁.1
  have : IsProbabilityMeasure μ₂ := hμ₂.1
  have herg₁ : Ergodic (oneSidedMarkovShift T) μ₁ := ergodic_of_isGibbsMeasureOnMarkov hφ hμ₁
  have herg₂ : Ergodic (oneSidedMarkovShift T) μ₂ := ergodic_of_isGibbsMeasureOnMarkov hφ hμ₂
  rcases hμ₁.2.2 with ⟨C₁, hC₁, hg₁⟩
  rcases hμ₂.2.2 with ⟨C₂, hC₂, hg₂⟩
  let K : ℝ := C₁ * C₂
  have hK : 0 < K := mul_pos hC₁ hC₂
  have hcyl_le : ∀ w : List A,
      μ₁ (oneSidedMarkovCylinder T w) ≤ ENNReal.ofReal K * μ₂ (oneSidedMarkovCylinder T w) := by
    intro w
    by_cases hw : IsAdmissibleMarkovWord T w
    · have hreal : (μ₁ (oneSidedMarkovCylinder T w)).toReal ≤
          K * (μ₂ (oneSidedMarkovCylinder T w)).toReal :=
        calc (μ₁ (oneSidedMarkovCylinder T w)).toReal
            ≤ C₁ * (φ w * Real.exp (-(w.length : ℝ) * markovPotentialPressure T φ)) := (hg₁ w hw).2
          _ = K * (C₂⁻¹ * (φ w * Real.exp (-(w.length : ℝ) * markovPotentialPressure T φ))) := by
              dsimp only [K]; field_simp [hC₂.ne']
          _ ≤ K * (μ₂ (oneSidedMarkovCylinder T w)).toReal :=
              mul_le_mul_of_nonneg_left (hg₂ w hw).1 hK.le
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ₁ _),
        ← ENNReal.ofReal_toReal (measure_ne_top μ₂ _), ← ENNReal.ofReal_mul hK.le]
      exact ENNReal.ofReal_le_ofReal hreal
    · simp [oneSidedMarkovCylinder_eq_empty_of_not_isAdmissible hw]
  have hunion_le : ∀ {U : Set (OneSidedMarkovSpace T)}, IsLevelCylinderUnion T U →
      μ₁ U ≤ ENNReal.ofReal K * μ₂ U := by
    rintro U ⟨_, Γ, hΓ, rfl⟩
    have hdisj := pairwiseDisjoint_oneSidedMarkovCylinder_of_subset hΓ
    have hmeas : ∀ w ∈ Γ, MeasurableSet (oneSidedMarkovCylinder T w) :=
      fun w _ ↦ measurableSet_oneSidedMarkovCylinder T w
    rw [measure_biUnion_finset hdisj hmeas, measure_biUnion_finset hdisj hmeas, Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ ↦ hcyl_le w
  have hac : μ₁ ≪ μ₂ := by
    refine Measure.AbsolutelyContinuous.mk fun E hEm hE₂ ↦ ?_
    have hE₁_real : (μ₁ E).toReal = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) ENNReal.toReal_nonneg
      rcases exists_levelCylinderUnion_approx (μ₁ + μ₂) hEm (by positivity : 0 < δ / (K + 1)) with
        ⟨U, hU_lvl, hU_lt⟩
      have hsd₁ : μ₁ (symmDiff E U) ≤ ENNReal.ofReal (δ / (K + 1)) :=
        (le_add_right le_rfl : μ₁ (symmDiff E U) ≤ (μ₁ + μ₂) (symmDiff E U)).trans hU_lt.le
      have hsd₂ : μ₂ (symmDiff E U) ≤ ENNReal.ofReal (δ / (K + 1)) :=
        (le_add_left le_rfl : μ₂ (symmDiff E U) ≤ (μ₁ + μ₂) (symmDiff E U)).trans hU_lt.le
      have hU₂ : μ₂ U ≤ ENNReal.ofReal (δ / (K + 1)) := by
        have hsub : U ⊆ E ∪ symmDiff E U := fun x hx ↦
          by_cases (fun hxE : x ∈ E ↦ Or.inl hxE) (fun hxE ↦ Or.inr (Or.inr ⟨hx, hxE⟩))
        calc μ₂ U ≤ μ₂ E + μ₂ (symmDiff E U) := (measure_mono hsub).trans (measure_union_le _ _)
          _ ≤ ENNReal.ofReal (δ / (K + 1)) := by simpa [hE₂] using hsd₂
      have hE₁_le : μ₁ E ≤ ENNReal.ofReal δ := by
        have hsub : E ⊆ U ∪ symmDiff E U := fun x hx ↦
          by_cases (fun hxU : x ∈ U ↦ Or.inl hxU) (fun hxU ↦ Or.inr (Or.inl ⟨hx, hxU⟩))
        calc μ₁ E ≤ μ₁ U + μ₁ (symmDiff E U) := (measure_mono hsub).trans (measure_union_le _ _)
          _ ≤ ENNReal.ofReal K * μ₂ U + ENNReal.ofReal (δ / (K + 1)) :=
              add_le_add (hunion_le hU_lvl) hsd₁
          _ ≤ ENNReal.ofReal K * ENNReal.ofReal (δ / (K + 1)) + ENNReal.ofReal (δ / (K + 1)) :=
              add_le_add (mul_le_mul_of_nonneg_left hU₂ bot_le) le_rfl
          _ = ENNReal.ofReal (K * (δ / (K + 1)) + δ / (K + 1)) := by
              rw [← ENNReal.ofReal_mul hK.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          _ = ENNReal.ofReal δ := by congr 1; field_simp [(by linarith : K + 1 ≠ 0)]
      have hreal := ENNReal.toReal_mono (by simp) hE₁_le
      rw [ENNReal.toReal_ofReal hδ.le] at hreal; linarith
    exact ((ENNReal.toReal_eq_zero_iff _).mp hE₁_real).resolve_right (measure_ne_top μ₁ E)
  refine measure_eq_of_cylinder_eq fun w ↦ ?_
  have hw := measurableSet_oneSidedMarkovCylinder T w
  have h1 := herg₁.ae_tendsto_birkhoffAverage_indicator_prob hw
  have h2 := (herg₂.ae_tendsto_birkhoffAverage_indicator_prob hw).filter_mono hac.ae_le
  rcases (h1.and h2).exists with ⟨_, hx1, hx2⟩
  have hreal : μ₁.real (oneSidedMarkovCylinder T w) = μ₂.real (oneSidedMarkovCylinder T w) :=
    tendsto_nhds_unique hx1 hx2
  rw [Measure.real_def, Measure.real_def] at hreal
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ _) (measure_ne_top μ₂ _)).mp hreal

/-! ### Section 4: Existence and Uniqueness (Feng's Gibbs Measure Theorem) -/

private lemma borelSpace_oneSidedMarkovSpace [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] (T : A → A → Prop) :
    BorelSpace (OneSidedMarkovSpace T) := by
  have : MeasurableSingletonClass A := inferInstance
  refine ⟨le_antisymm ?_ ?_⟩
  · change (inferInstance : MeasurableSpace (OneSidedMarkovSpace T)) ≤ borel _
    rw [measurableSpace_oneSidedMarkovSpace_eq_generateFrom_cylinders T,
      MeasurableSpace.generateFrom_le_iff]
    rintro S (rfl | ⟨w, rfl⟩)
    · exact @MeasurableSet.empty _ (borel _)
    · exact MeasurableSpace.measurableSet_generateFrom (isClopen_oneSidedMarkovCylinder T w).isOpen
  · rw [borel, MeasurableSpace.generateFrom_le_iff]
    intro U hU
    have hEq : U = ⋃ (w : {w : List A // oneSidedMarkovCylinder T w ⊆ U}),
        oneSidedMarkovCylinder T w.1 := by
      ext x
      simp only [Set.mem_iUnion, Subtype.exists]
      refine ⟨fun hxU ↦ ?_, fun ⟨_, hwU, hxw⟩ ↦ hwU hxw⟩
      rcases isOpen_induced_iff.mp hU with ⟨V, hV, rfl⟩
      rcases isOpen_pi_iff.mp hV x.1 hxU with ⟨I, u, hxu, hIV⟩
      let n : ℕ := I.sup id + 1
      let w : List A := List.ofFn fun i : Fin n ↦ x.1 i.1
      have hwlen : w.length = n := List.length_ofFn
      refine ⟨w, fun y hy ↦ hIV fun i hi ↦ ?_, mem_oneSidedMarkovCylinder_iff.mpr fun i hi ↦ ?_⟩
      · have hiw : i < w.length := hwlen.symm ▸ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
        rw [mem_oneSidedMarkovCylinder_iff.mp hy i hiw]
        simpa only [w, List.getElem_ofFn] using (hxu i hi).2
      · simp only [w, List.getElem_ofFn]
    rw [hEq]
    exact MeasurableSet.iUnion fun w : {w : List A // oneSidedMarkovCylinder T w ⊆ U} ↦
      measurableSet_oneSidedMarkovCylinder T w.1

private noncomputable def clopenIndicatorBCF {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsClopen S) : BoundedContinuousFunction X ℝ := by
  classical
  refine BoundedContinuousFunction.mkOfBound ⟨S.indicator (fun _ ↦ (1 : ℝ)), ?_⟩ 1 fun x y ↦ ?_
  · rw [continuous_def]
    intro U _
    have hcases : (S.indicator (fun _ : X ↦ (1 : ℝ))) ⁻¹' U =
        (if (1 : ℝ) ∈ U then S else ∅) ∪ (if (0 : ℝ) ∈ U then Sᶜ else ∅) := by
      ext x; by_cases hx : x ∈ S <;> simp [Set.indicator, hx]
    rw [hcases]
    exact IsOpen.union (by split_ifs; exacts [hS.isOpen, isOpen_empty])
      (by split_ifs; exacts [hS.isClosed.isOpen_compl, isOpen_empty])
  · by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [Set.indicator, hx, hy]

private lemma continuous_toReal_measure_of_isClopen {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {S : Set X} (hS : IsClopen S) :
    Continuous fun η : ProbabilityMeasure X ↦ ((η : Measure X) S).toReal := by
  have hint : ∀ η : ProbabilityMeasure X,
      ∫ x, clopenIndicatorBCF hS x ∂(η : Measure X) = ((η : Measure X) S).toReal := fun η ↦ by
    have hfn : (fun x ↦ clopenIndicatorBCF hS x) = S.indicator (fun _ ↦ (1 : ℝ)) := rfl
    rw [hfn, integral_indicator_const (1 : ℝ) hS.isOpen.measurableSet, smul_eq_mul, mul_one,
      Measure.real_def]
  simpa [hint] using
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction (clopenIndicatorBCF hS)

private lemma mem_closed_of_mapClusterPt {ι X : Type*} [TopologicalSpace X] {f : Filter ι}
    {u : ι → X} {a : X} (ha : MapClusterPt a f u) {s : Set X} (hs : IsClosed s)
    (hu : ∀ᶠ i in f, u i ∈ s) : a ∈ s := by
  have : (𝓝 a ⊓ Filter.map u f).NeBot := ha
  by_contra hnot
  exact Filter.empty_notMem (𝓝 a ⊓ Filter.map u f) <| by
    rw [← Set.compl_inter_self s]; exact Filter.inter_mem_inf (hs.isOpen_compl.mem_nhds hnot) hu

private lemma le_of_mapClusterPt_eventually_le {ι : Type*} {f : Filter ι} {u : ι → ℝ} {a b : ℝ}
    (ha : MapClusterPt a f u) (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in f, u i ≤ b + δ) : a ≤ b :=
  le_of_forall_pos_le_add fun δ hδ ↦ mem_closed_of_mapClusterPt ha isClosed_Iic (h δ hδ)

private lemma ge_of_mapClusterPt_eventually_ge {ι : Type*} {f : Filter ι} {u : ι → ℝ} {a b : ℝ}
    (ha : MapClusterPt a f u) (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in f, b - δ ≤ u i) : b ≤ a :=
  le_of_forall_pos_le_add fun δ hδ ↦ by
    linarith [Set.mem_Ici.mp (mem_closed_of_mapClusterPt ha isClosed_Ici (h δ hδ))]

private lemma measure_finset_sum_apply {ι X : Type*} [MeasurableSpace X]
    (s : Finset ι) (f : ι → Measure X) (S : Set X) :
    (∑ i ∈ s, f i) S = ∑ i ∈ s, f i S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma sum_filter_subword_le [Fintype A] [DecidableEq A] {T : A → A → Prop} {φ : List A → ℝ}
    (hφ : IsWeakQuasiMultiplicative T φ) {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hsub : ∀ u v, IsAdmissibleMarkovWord T (u ++ v) → φ (u ++ v) ≤ C₁ * φ u * φ v)
    {n k : ℕ} {w : List A} (hw : IsAdmissibleMarkovWord T w) (hkn : k + w.length ≤ n) :
    ∑ v ∈ (oneSidedMarkovWordsFinset T n).filter (fun v ↦ (v.drop k).take w.length = w), φ v ≤
      C₁ * C₁ * φ w * markovPartitionSum T φ k * markovPartitionSum T φ (n - (k + w.length)) := by
  classical
  let m := w.length
  let F := (oneSidedMarkovWordsFinset T n).filter (fun v ↦ (v.drop k).take m = w)
  let split : List A → List A × List A := fun v ↦ (v.take k, v.drop (k + m))
  have hv_eq : ∀ v ∈ F, v.take k ++ w ++ v.drop (k + m) = v := fun v hv ↦ by
    have hmid : (v.drop k).take m = w := (Finset.mem_filter.mp hv).2
    calc v.take k ++ w ++ v.drop (k + m)
        = v.take k ++ ((v.drop k).take m ++ (v.drop k).drop m) := by
          rw [hmid, List.append_assoc, List.drop_drop, Nat.add_comm]
      _ = v := by rw [List.take_append_drop, List.take_append_drop]
  have hsplit_inj : Set.InjOn split F := fun v₁ hv₁ v₂ hv₂ hEq ↦ by
    have h1 : v₁.take k = v₂.take k := congrArg Prod.fst hEq
    have h2 : v₁.drop (k + m) = v₂.drop (k + m) := congrArg Prod.snd hEq
    rw [← hv_eq v₁ hv₁, ← hv_eq v₂ hv₂, h1, h2]
  have hsplit_sub : F.image split ⊆
      oneSidedMarkovWordsFinset T k ×ˢ oneSidedMarkovWordsFinset T (n - (k + m)) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
    rcases mem_oneSidedMarkovWordsFinset_iff.mp (Finset.mem_filter.mp hv).1 with ⟨hvlen, hvadm⟩
    exact Finset.mem_product.mpr
      ⟨mem_oneSidedMarkovWordsFinset_iff.mpr
          ⟨by rw [List.length_take, hvlen]; omega, isAdmissibleMarkovWord_take hvadm k⟩,
       mem_oneSidedMarkovWordsFinset_iff.mpr
          ⟨by rw [List.length_drop, hvlen], isAdmissibleMarkovWord_drop hvadm (k + m)⟩⟩
  calc ∑ v ∈ F, φ v
      ≤ ∑ v ∈ F, C₁ * C₁ * φ w * (φ (split v).1 * φ (split v).2) := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have hvadm := (mem_oneSidedMarkovWordsFinset_iff.mp (Finset.mem_filter.mp hv).1).2
        have hrec := hv_eq v hv
        have hadm : IsAdmissibleMarkovWord T (v.take k ++ w ++ v.drop (k + m)) := hrec.symm ▸ hvadm
        have h1 : φ v ≤ C₁ * φ (v.take k ++ w) * φ (v.drop (k + m)) := by
          simpa only [hrec] using hsub (v.take k ++ w) (v.drop (k + m)) hadm
        have h2 := hsub (v.take k) w hadm.append_left
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC₁.le)
          (hφ.nonneg hadm.append_right)
        dsimp only [split]; linarith
    _ = ∑ p ∈ F.image split, C₁ * C₁ * φ w * (φ p.1 * φ p.2) :=
        (Finset.sum_image (f := fun p : List A × List A ↦
          C₁ * C₁ * φ w * (φ p.1 * φ p.2)) hsplit_inj).symm
    _ ≤ ∑ p ∈ oneSidedMarkovWordsFinset T k ×ˢ oneSidedMarkovWordsFinset T (n - (k + m)),
          C₁ * C₁ * φ w * (φ p.1 * φ p.2) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsplit_sub fun p hp _ ↦ ?_
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        exact mul_nonneg (mul_nonneg (mul_nonneg hC₁.le hC₁.le) (hφ.nonneg hw))
          (mul_nonneg (hφ.nonneg (mem_oneSidedMarkovWordsFinset_iff.mp hp1).2)
            (hφ.nonneg (mem_oneSidedMarkovWordsFinset_iff.mp hp2).2))
    _ = C₁ * C₁ * φ w * markovPartitionSum T φ k * markovPartitionSum T φ (n - (k + m)) := by
        rw [Finset.sum_product, markovPartitionSum_def, markovPartitionSum_def]
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]

private lemma sum_filter_subword_ge [Fintype A] [DecidableEq A] {T : A → A → Prop} {φ : List A → ℝ}
    (hφ : IsWeakQuasiMultiplicative T φ) {C₂ : ℝ} (hC₂ : 0 < C₂) {z : ℕ}
    (hqm : ∀ u v, IsAdmissibleMarkovWord T u → IsAdmissibleMarkovWord T v →
      ∃ k, k.length ≤ z ∧ IsAdmissibleMarkovWord T (u ++ k ++ v) ∧
        φ u * φ v ≤ C₂ * φ (u ++ k ++ v))
    {N i : ℕ} {w : List A} (hw : IsAdmissibleMarkovWord T w) (hiN : i + w.length ≤ N) :
    φ w * markovPartitionSum T φ i * markovPartitionSum T φ (N - w.length - i) ≤
      C₂ * C₂ * ∑ r₁ ∈ Finset.range (z + 1), ∑ r₂ ∈ Finset.range (z + 1),
        ∑ v ∈ (oneSidedMarkovWordsFinset T (N + r₁ + r₂)).filter
          (fun v ↦ (v.drop (i + r₁)).take w.length = w), φ v := by
  classical
  let m := w.length
  let j := N - m - i
  let Li := oneSidedMarkovWordsFinset T i
  let Lj := oneSidedMarkovWordsFinset T j
  let k1Of : List A → List A := fun a ↦
    if ha : IsAdmissibleMarkovWord T a then (hqm a w ha hw).choose else []
  have hk1 : ∀ a ∈ Li, (k1Of a).length ≤ z ∧ IsAdmissibleMarkovWord T (a ++ k1Of a ++ w) ∧
      φ a * φ w ≤ C₂ * φ (a ++ k1Of a ++ w) := fun a ha ↦ by
    have hadm := (mem_oneSidedMarkovWordsFinset_iff.mp ha).2
    have hEq : k1Of a = (hqm a w hadm hw).choose := by simp only [k1Of, hadm, ↓reduceDIte]
    rw [hEq]; exact (hqm a w hadm hw).choose_spec
  let k2Of : List A × List A → List A := fun p ↦
    if h : IsAdmissibleMarkovWord T (p.1 ++ k1Of p.1 ++ w) ∧ IsAdmissibleMarkovWord T p.2 then
      (hqm (p.1 ++ k1Of p.1 ++ w) p.2 h.1 h.2).choose
    else []
  have hk2 : ∀ p ∈ Li ×ˢ Lj, (k2Of p).length ≤ z ∧
      IsAdmissibleMarkovWord T (p.1 ++ k1Of p.1 ++ w ++ k2Of p ++ p.2) ∧
      φ (p.1 ++ k1Of p.1 ++ w) * φ p.2 ≤ C₂ * φ (p.1 ++ k1Of p.1 ++ w ++ k2Of p ++ p.2) := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have h1 := (hk1 p.1 hp1).2.1
    have h2 := (mem_oneSidedMarkovWordsFinset_iff.mp hp2).2
    have hEq : k2Of p = (hqm (p.1 ++ k1Of p.1 ++ w) p.2 h1 h2).choose := by
      simp only [k2Of, h1, h2, and_self, ↓reduceDIte]
    rw [hEq]; exact (hqm (p.1 ++ k1Of p.1 ++ w) p.2 h1 h2).choose_spec
  let g : List A × List A → Σ _ : ℕ × ℕ, List A := fun p ↦
    ⟨((k1Of p.1).length, (k2Of p).length), p.1 ++ k1Of p.1 ++ w ++ k2Of p ++ p.2⟩
  have hginj : Set.InjOn g (Li ×ˢ Lj : Finset (List A × List A)) := by
    intro p hp q hq hEq
    have hp1l : p.1.length = i :=
      (mem_oneSidedMarkovWordsFinset_iff.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp)).1).1
    have hq1l : q.1.length = i :=
      (mem_oneSidedMarkovWordsFinset_iff.mp (Finset.mem_product.mp (Finset.mem_coe.mp hq)).1).1
    have hr : ((k1Of p.1).length, (k2Of p).length) = ((k1Of q.1).length, (k2Of q).length) :=
      congrArg Sigma.fst hEq
    have hr1 : (k1Of p.1).length = (k1Of q.1).length := congrArg Prod.fst hr
    have hr2 : (k2Of p).length = (k2Of q).length := congrArg Prod.snd hr
    have hword : p.1 ++ k1Of p.1 ++ w ++ k2Of p ++ p.2 =
        q.1 ++ k1Of q.1 ++ w ++ k2Of q ++ q.2 := by simpa [g] using congrArg Sigma.snd hEq
    have hfst : p.1 = q.1 := by
      have ht := congrArg (List.take i) hword
      simp only [List.append_assoc] at ht
      rwa [List.take_left' hp1l, List.take_left' hq1l] at ht
    have hsnd : p.2 = q.2 := by
      have hd := congrArg (List.drop (i + (k1Of p.1).length + m + (k2Of p).length)) hword
      have hlp : (p.1 ++ k1Of p.1 ++ w ++ k2Of p).length =
          i + (k1Of p.1).length + m + (k2Of p).length := by simp only [List.length_append, hp1l, m]
      have hlq : (q.1 ++ k1Of q.1 ++ w ++ k2Of q).length =
          i + (k1Of p.1).length + m + (k2Of p).length := by
        simp only [List.length_append, hq1l, hr1, hr2, m]
      rwa [List.drop_left' hlp, List.drop_left' hlq] at hd
    exact Prod.ext hfst hsnd
  let S : Finset (Σ _ : ℕ × ℕ, List A) :=
    (Finset.range (z + 1) ×ˢ Finset.range (z + 1)).sigma fun r ↦
      (oneSidedMarkovWordsFinset T (N + r.1 + r.2)).filter
        (fun v ↦ (v.drop (i + r.1)).take m = w)
  have hgsub : (Li ×ˢ Lj).image g ⊆ S := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have hp1l : p.1.length = i := (mem_oneSidedMarkovWordsFinset_iff.mp hp1).1
    have hp2l : p.2.length = j := (mem_oneSidedMarkovWordsFinset_iff.mp hp2).1
    rcases hk1 p.1 hp1 with ⟨hk1l, _, _⟩
    rcases hk2 p hp with ⟨hk2l, hadm, _⟩
    refine Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by dsimp [g]; omega),
         Finset.mem_range.mpr (by dsimp [g]; omega)⟩,
      Finset.mem_filter.mpr ⟨mem_oneSidedMarkovWordsFinset_iff.mpr
        ⟨by simp only [g, List.length_append, hp1l, hp2l, m, j]; omega, hadm⟩, ?_⟩⟩
    dsimp only [g]
    have hpre : (p.1 ++ k1Of p.1).length = i + (k1Of p.1).length := by simp [hp1l]
    have hrew : p.1 ++ k1Of p.1 ++ w ++ k2Of p ++ p.2 =
        (p.1 ++ k1Of p.1) ++ (w ++ (k2Of p ++ p.2)) := by simp only [List.append_assoc]
    rw [hrew, List.drop_left' hpre, List.take_left' rfl]
  calc φ w * markovPartitionSum T φ i * markovPartitionSum T φ j
      = ∑ p ∈ Li ×ˢ Lj, φ p.1 * φ w * φ p.2 := by
        rw [markovPartitionSum_def, markovPartitionSum_def, Finset.sum_product]
        simp_rw [mul_comm (φ w), mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ ≤ ∑ p ∈ Li ×ˢ Lj, C₂ * C₂ * φ (g p).2 := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        have h1 := (hk1 p.1 hp1).2.2
        have h2 := (hk2 p hp).2.2
        have hp2_nn := hφ.nonneg (mem_oneSidedMarkovWordsFinset_iff.mp hp2).2
        have hstep1 := mul_le_mul_of_nonneg_right h1 hp2_nn
        have hstep2 := mul_le_mul_of_nonneg_left h2 hC₂.le
        dsimp only [g]; linarith
    _ = ∑ q ∈ (Li ×ˢ Lj).image g, C₂ * C₂ * φ q.2 :=
        (Finset.sum_image (f := fun q : Σ _ : ℕ × ℕ, List A ↦ C₂ * C₂ * φ q.2) hginj).symm
    _ ≤ ∑ q ∈ S, C₂ * C₂ * φ q.2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hgsub fun q hq _ ↦ ?_
        have hadm := (mem_oneSidedMarkovWordsFinset_iff.mp
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).1).2
        exact mul_nonneg (mul_nonneg hC₂.le hC₂.le) (hφ.nonneg hadm)
    _ = C₂ * C₂ * ∑ r₁ ∈ Finset.range (z + 1), ∑ r₂ ∈ Finset.range (z + 1),
          ∑ v ∈ (oneSidedMarkovWordsFinset T (N + r₁ + r₂)).filter
            (fun v ↦ (v.drop (i + r₁)).take m = w), φ v := by
        rw [Finset.sum_sigma, Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r₂ _ ↦ (Finset.mul_sum _ _ _).symm

/-- Feng's Gibbs measure theorem (*Adv. Math.* 226 (2011), Theorem 5.5): every weak
quasi-multiplicative potential `φ` on a finite-alphabet one-sided topological Markov shift
admits a unique ergodic Gibbs measure at its pressure `P(φ)`. -/
theorem existsUnique_ergodic_gibbs_of_isWeakQuasiMultiplicative [Fintype A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {T : A → A → Prop} {φ : List A → ℝ}
    (hφ : IsWeakQuasiMultiplicative T φ) :
    ∃! μ : Measure (OneSidedMarkovSpace T),
      Ergodic (oneSidedMarkovShift T) μ ∧
      IsGibbsMeasureOnMarkov T φ (markovPotentialPressure T φ) μ := by
  classical
  have : MeasurableSingletonClass A := inferInstance
  have : BorelSpace (OneSidedMarkovSpace T) := borelSpace_oneSidedMarkovSpace T
  let P : ℝ := markovPotentialPressure T φ
  let Z : ℕ → ℝ := markovPartitionSum T φ
  let σ := oneSidedMarkovShift T
  have hZpos : ∀ n, 0 < Z n := markovPartitionSum_pos hφ
  rcases (tendsto_markovPotentialPressure_of_isWeakQuasiMultiplicative hφ).2 with
    ⟨C_lo, C_hi, hClo, hChi, hZbd⟩
  rcases (isWeakQuasiMultiplicative_iff.mp hφ).2.2 with ⟨⟨C₁, hC₁, hsub⟩, ⟨C₂, hC₂, z, hqm⟩⟩
  let xDefault : OneSidedMarkovSpace T :=
    (nonempty_oneSidedMarkovCylinder_of_isWeakQuasiMultiplicative hφ
      (isAdmissibleMarkovWord_nil T)).some
  let xOf : List A → OneSidedMarkovSpace T := fun w ↦
    if hw : IsAdmissibleMarkovWord T w then
      (nonempty_oneSidedMarkovCylinder_of_isWeakQuasiMultiplicative hφ hw).some
    else xDefault
  have hxOf_mem : ∀ {w : List A}, IsAdmissibleMarkovWord T w →
      xOf w ∈ oneSidedMarkovCylinder T w := fun {w} hw ↦ by
    have heq : xOf w =
        (nonempty_oneSidedMarkovCylinder_of_isWeakQuasiMultiplicative hφ hw).some := by
      simp only [xOf, hw, ↓reduceDIte]
    rw [heq]; exact (nonempty_oneSidedMarkovCylinder_of_isWeakQuasiMultiplicative hφ hw).some_mem
  -- Discrete level-`n` probability measures `ν n`.
  let ν : ℕ → Measure (OneSidedMarkovSpace T) := fun n ↦
    ∑ w ∈ oneSidedMarkovWordsFinset T n, ENNReal.ofReal (φ w / Z n) • Measure.dirac (xOf w)
  have hν_prob : ∀ n, IsProbabilityMeasure (ν n) := fun n ↦ ⟨by
    simp only [ν, measure_finset_sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun w hw ↦
        div_nonneg (hφ.nonneg (mem_oneSidedMarkovWordsFinset_iff.mp hw).2) (hZpos n).le,
      ← Finset.sum_div, ← markovPartitionSum_def, div_self (hZpos n).ne', ENNReal.ofReal_one]⟩
  have hν_le_one : ∀ (n : ℕ) (S : Set (OneSidedMarkovSpace T)), (ν n S).toReal ≤ 1 := fun n S ↦ by
    have := hν_prob n
    simpa [measure_univ] using ENNReal.toReal_mono (measure_ne_top (ν n) Set.univ)
      (measure_mono (Set.subset_univ S))
  have hν_cyl : ∀ (n k : ℕ) (w : List A), k + w.length ≤ n →
      (ν n (σ^[k] ⁻¹' oneSidedMarkovCylinder T w)).toReal =
        (Z n)⁻¹ * ∑ v ∈ (oneSidedMarkovWordsFinset T n).filter
          (fun v ↦ (v.drop k).take w.length = w), φ v := by
    intro n k w hkn
    have hS : MeasurableSet (σ^[k] ⁻¹' oneSidedMarkovCylinder T w) :=
      ((measurable_oneSidedMarkovShift T).iterate k) (measurableSet_oneSidedMarkovCylinder T w)
    simp only [ν, measure_finset_sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS]
    rw [ENNReal.toReal_sum fun v _ ↦ ENNReal.mul_ne_top (by simp)
      (by by_cases h : xOf v ∈ σ^[k] ⁻¹' oneSidedMarkovCylinder T w <;> simp [h]),
      Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rcases mem_oneSidedMarkovWordsFinset_iff.mp hv with ⟨hvlen, hvadm⟩
    have hxmem := mem_oneSidedMarkovCylinder_iff.mp (hxOf_mem hvadm)
    have hiff : xOf v ∈ σ^[k] ⁻¹' oneSidedMarkovCylinder T w ↔
        (v.drop k).take w.length = w := by
      simp only [Set.mem_preimage, mem_oneSidedMarkovCylinder_iff, σ,
        oneSidedMarkovShift_iterate_val_apply]
      constructor
      · intro h
        refine List.ext_getElem (by rw [List.length_take, List.length_drop, hvlen]; omega)
          fun i _ hi2 ↦ ?_
        rw [List.getElem_take, List.getElem_drop, ← hxmem (k + i) (by omega), Nat.add_comm k i]
        exact h i hi2
      · intro h i hi
        have hlen1 : i < ((v.drop k).take w.length).length := by
          rw [List.length_take, List.length_drop, hvlen]; omega
        have heq := congrArg (fun l : List A ↦ l[i]?) h
        rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hi] at heq
        have hget : ((v.drop k).take w.length)[i] = w[i] := Option.some.inj heq
        rw [List.getElem_take, List.getElem_drop] at hget
        rw [Nat.add_comm i k]
        exact (hxmem (k + i) (by omega)).trans hget
    have hnn : 0 ≤ φ v / Z n := div_nonneg (hφ.nonneg hvadm) (hZpos n).le
    by_cases h : (v.drop k).take w.length = w
    · simp only [h, ↓reduceIte, Set.indicator_of_mem (hiff.mpr h), Pi.one_apply, mul_one,
        ENNReal.toReal_ofReal hnn]
      rw [div_eq_inv_mul]
    · simp [h, mt hiff.mp h]
  -- Uniform upper bound on `ν n (σ^[k] ⁻¹' [w])`.
  let K_hi : ℝ := C₁ * C₁ * C_hi * C_hi / C_lo
  have hKhi_pos : 0 < K_hi := by positivity
  have hν_upper : ∀ (n k : ℕ) (w : List A), IsAdmissibleMarkovWord T w → k + w.length ≤ n →
      (ν n (σ^[k] ⁻¹' oneSidedMarkovCylinder T w)).toReal ≤
        K_hi * (φ w * Real.exp (-(w.length : ℝ) * P)) := by
    intro n k w hw hkn
    rw [hν_cyl n k w hkn]
    have hinv : (Z n)⁻¹ ≤ C_lo⁻¹ * Real.exp (-(n : ℝ) * P) := by
      rw [neg_mul, Real.exp_neg, ← mul_inv]
      exact inv_anti₀ (mul_pos hClo (Real.exp_pos _)) (hZbd n).1
    have hexp : Real.exp (-(n : ℝ) * P) *
        (Real.exp ((k : ℝ) * P) * Real.exp (((n - (k + w.length) : ℕ) : ℝ) * P)) =
        Real.exp (-(w.length : ℝ) * P) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [Nat.cast_sub hkn, Nat.cast_add]; ring
    have hZfrac : (Z n)⁻¹ * (Z k * Z (n - (k + w.length))) ≤
        (C_hi * C_hi / C_lo) * Real.exp (-(w.length : ℝ) * P) :=
      calc (Z n)⁻¹ * (Z k * Z (n - (k + w.length)))
          ≤ (C_lo⁻¹ * Real.exp (-(n : ℝ) * P)) * ((C_hi * Real.exp ((k : ℝ) * P)) *
              (C_hi * Real.exp (((n - (k + w.length) : ℕ) : ℝ) * P))) :=
            mul_le_mul hinv (mul_le_mul (hZbd k).2 (hZbd _).2 (hZpos _).le (by positivity))
              (mul_nonneg (hZpos _).le (hZpos _).le) (by positivity)
        _ = (C_hi * C_hi / C_lo) * (Real.exp (-(n : ℝ) * P) *
              (Real.exp ((k : ℝ) * P) * Real.exp (((n - (k + w.length) : ℕ) : ℝ) * P))) := by
            field_simp [hClo.ne']
        _ = (C_hi * C_hi / C_lo) * Real.exp (-(w.length : ℝ) * P) := by rw [hexp]
    calc (Z n)⁻¹ * _
        ≤ (Z n)⁻¹ * (C₁ * C₁ * φ w * Z k * Z (n - (k + w.length))) :=
          mul_le_mul_of_nonneg_left (sum_filter_subword_le hφ hC₁ hsub hw hkn)
            (inv_nonneg.mpr (hZpos n).le)
      _ = C₁ * C₁ * φ w * ((Z n)⁻¹ * (Z k * Z (n - (k + w.length)))) := by ring
      _ ≤ C₁ * C₁ * φ w * ((C_hi * C_hi / C_lo) * Real.exp (-(w.length : ℝ) * P)) :=
          mul_le_mul_of_nonneg_left hZfrac (mul_nonneg (mul_nonneg hC₁.le hC₁.le) (hφ.nonneg hw))
      _ = K_hi * (φ w * Real.exp (-(w.length : ℝ) * P)) := by dsimp only [K_hi]; ring
  -- Local double-bridging lower bound on `ν (N + r₁ + r₂) (σ^[i + r₁] ⁻¹' [w])`.
  let MP : ℝ := Real.exp ((2 * z : ℝ) * max P 0)
  have hMP_pos : 0 < MP := Real.exp_pos _
  let c₁ : ℝ := (C_lo * C_lo) / (C₂ * C₂ * C_hi * MP)
  have hc₁_pos : 0 < c₁ := by positivity
  have hν_lower : ∀ (N i : ℕ) (w : List A), IsAdmissibleMarkovWord T w → i + w.length ≤ N →
      c₁ * (φ w * Real.exp (-(w.length : ℝ) * P)) ≤
        ∑ r₁ ∈ Finset.range (z + 1), ∑ r₂ ∈ Finset.range (z + 1),
          (ν (N + r₁ + r₂) (σ^[i + r₁] ⁻¹' oneSidedMarkovCylinder T w)).toReal := by
    intro N i w hw hiN
    let j := N - w.length - i
    have hZ_upper_r : ∀ r₁ ∈ Finset.range (z + 1), ∀ r₂ ∈ Finset.range (z + 1),
        Z (N + r₁ + r₂) ≤ C_hi * MP * Real.exp ((N : ℝ) * P) := fun r₁ hr₁ r₂ hr₂ ↦ by
      have hr12 : (r₁ : ℝ) + (r₂ : ℝ) ≤ (2 * z : ℝ) := by
        have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁)
        have h2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₂)
        exact_mod_cast (by omega : r₁ + r₂ ≤ 2 * z)
      have hexp_r : Real.exp (((r₁ : ℝ) + (r₂ : ℝ)) * P) ≤ MP := Real.exp_le_exp.mpr <| by
        nlinarith [le_max_left P 0, le_max_right P 0, Nat.cast_nonneg (α := ℝ) r₁,
          Nat.cast_nonneg (α := ℝ) r₂]
      calc Z (N + r₁ + r₂)
          ≤ C_hi * Real.exp (((N + r₁ + r₂ : ℕ) : ℝ) * P) := (hZbd _).2
        _ = C_hi * Real.exp (((r₁ : ℝ) + (r₂ : ℝ)) * P) * Real.exp ((N : ℝ) * P) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
        _ ≤ C_hi * MP * Real.exp ((N : ℝ) * P) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_r hChi.le)
              (Real.exp_pos _).le
    have hlo_ij : C_lo * C_lo * (φ w * Real.exp (-(w.length : ℝ) * P)) * Real.exp ((N : ℝ) * P) ≤
        φ w * Z i * Z j := by
      have hexp : Real.exp (-(w.length : ℝ) * P) * Real.exp ((N : ℝ) * P) =
          Real.exp ((i : ℝ) * P) * Real.exp ((j : ℝ) * P) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1
        have hN : (i : ℝ) + (w.length : ℝ) + (j : ℝ) = (N : ℝ) := by
          exact_mod_cast (by omega : i + w.length + j = N)
        rw [← hN]; ring
      calc C_lo * C_lo * (φ w * Real.exp (-(w.length : ℝ) * P)) * Real.exp ((N : ℝ) * P)
          = φ w * ((C_lo * Real.exp ((i : ℝ) * P)) * (C_lo * Real.exp ((j : ℝ) * P))) := by
            rw [show C_lo * C_lo * (φ w * Real.exp (-(w.length : ℝ) * P)) * Real.exp ((N : ℝ) * P) =
              φ w * (C_lo * C_lo * (Real.exp (-(w.length : ℝ) * P) * Real.exp ((N : ℝ) * P)))
              by ring, hexp]; ring
        _ ≤ φ w * (Z i * Z j) := mul_le_mul_of_nonneg_left
            (mul_le_mul (hZbd i).1 (hZbd j).1 (by positivity) (hZpos i).le) (hφ.nonneg hw)
        _ = φ w * Z i * Z j := by ring
    have hmid : φ w * Z i * Z j ≤
        (C₂ * C₂ * C_hi * MP * Real.exp ((N : ℝ) * P)) *
          ∑ r₁ ∈ Finset.range (z + 1), ∑ r₂ ∈ Finset.range (z + 1),
            (ν (N + r₁ + r₂) (σ^[i + r₁] ⁻¹' oneSidedMarkovCylinder T w)).toReal := by
      have h1 := sum_filter_subword_ge hφ hC₂ hqm hw hiN
      have h2 : ∑ r₁ ∈ Finset.range (z + 1), ∑ r₂ ∈ Finset.range (z + 1),
          ∑ v ∈ (oneSidedMarkovWordsFinset T (N + r₁ + r₂)).filter
            (fun v ↦ (v.drop (i + r₁)).take w.length = w), φ v ≤
          ∑ r₁ ∈ Finset.range (z + 1), ∑ r₂ ∈ Finset.range (z + 1),
            (C_hi * MP * Real.exp ((N : ℝ) * P)) *
              (ν (N + r₁ + r₂) (σ^[i + r₁] ⁻¹' oneSidedMarkovCylinder T w)).toReal := by
        refine Finset.sum_le_sum fun r₁ hr₁ ↦ Finset.sum_le_sum fun r₂ hr₂ ↦ ?_
        have hcyl := hν_cyl (N + r₁ + r₂) (i + r₁) w (by omega)
        have hEq : ∑ v ∈ (oneSidedMarkovWordsFinset T (N + r₁ + r₂)).filter
            (fun v ↦ (v.drop (i + r₁)).take w.length = w), φ v =
            Z (N + r₁ + r₂) *
              (ν (N + r₁ + r₂) (σ^[i + r₁] ⁻¹' oneSidedMarkovCylinder T w)).toReal := by
          rw [hcyl, ← mul_assoc, mul_inv_cancel₀ (hZpos _).ne', one_mul]
        rw [hEq]
        exact mul_le_mul_of_nonneg_right (hZ_upper_r r₁ hr₁ r₂ hr₂) ENNReal.toReal_nonneg
      calc φ w * Z i * Z j
          ≤ C₂ * C₂ * ∑ r₁ ∈ Finset.range (z + 1), ∑ r₂ ∈ Finset.range (z + 1),
              (C_hi * MP * Real.exp ((N : ℝ) * P)) *
                (ν (N + r₁ + r₂) (σ^[i + r₁] ⁻¹' oneSidedMarkovCylinder T w)).toReal :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = (C₂ * C₂ * C_hi * MP * Real.exp ((N : ℝ) * P)) * _ := by
            simp_rw [← Finset.mul_sum]; ring
    have hden_pos : 0 < C₂ * C₂ * C_hi * MP * Real.exp ((N : ℝ) * P) := by positivity
    have hdiv := (div_le_iff₀ hden_pos).mpr (by linarith [hlo_ij.trans hmid] :
      C_lo * C_lo * (φ w * Real.exp (-(w.length : ℝ) * P)) * Real.exp ((N : ℝ) * P) ≤ _)
    have hEq_lhs : (C_lo * C_lo * (φ w * Real.exp (-(w.length : ℝ) * P)) * Real.exp ((N : ℝ) * P)) /
        (C₂ * C₂ * C_hi * MP * Real.exp ((N : ℝ) * P)) =
        c₁ * (φ w * Real.exp (-(w.length : ℝ) * P)) := by
      dsimp only [c₁]; field_simp [(Real.exp_pos _).ne', hC₂.ne', hChi.ne', hMP_pos.ne']
    linarith
  -- Cesàro-averaged probability measures `μSeq n`.
  let μMeas : ℕ → Measure (OneSidedMarkovSpace T) := fun n ↦
    ENNReal.ofReal (((n + 1 : ℝ) * ((2 * z + 1 : ℕ) : ℝ))⁻¹) •
      ∑ k ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (2 * z + 1),
        (ν (n + 1 + s)).map (σ^[k])
  have hμMeas_prob : ∀ n, IsProbabilityMeasure (μMeas n) := fun n ↦ ⟨by
    have hden : (0 : ℝ) < (n + 1 : ℝ) * ((2 * z + 1 : ℕ) : ℝ) := by positivity
    simp only [μMeas, smul_apply, smul_eq_mul, measure_finset_sum_apply]
    have hsum1 : ∑ k ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (2 * z + 1),
        ((ν (n + 1 + s)).map (σ^[k])) Set.univ =
        ENNReal.ofReal ((n + 1 : ℝ) * ((2 * z + 1 : ℕ) : ℝ)) := by
      have hterm : ∀ k ∈ Finset.range (n + 1), ∀ s ∈ Finset.range (2 * z + 1),
          ((ν (n + 1 + s)).map (σ^[k])) Set.univ = 1 := fun k _ s _ ↦ by
        have := hν_prob (n + 1 + s)
        rw [Measure.map_apply ((measurable_oneSidedMarkovShift T).iterate k) MeasurableSet.univ,
          Set.preimage_univ, measure_univ]
      rw [Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun s hs ↦ hterm k hk s hs]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
        show (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; rfl, ENNReal.ofReal_natCast]
    rw [hsum1, ← ENNReal.ofReal_mul (inv_nonneg.mpr hden.le), inv_mul_cancel₀ hden.ne',
      ENNReal.ofReal_one]⟩
  let μSeq : ℕ → ProbabilityMeasure (OneSidedMarkovSpace T) := fun n ↦ ⟨μMeas n, hμMeas_prob n⟩
  have hμSeq_eval : ∀ (n : ℕ) {S : Set (OneSidedMarkovSpace T)}, MeasurableSet S →
      ((μSeq n : Measure (OneSidedMarkovSpace T)) S).toReal =
        ((n + 1 : ℝ) * ((2 * z + 1 : ℕ) : ℝ))⁻¹ *
          ∑ k ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (2 * z + 1),
            (ν (n + 1 + s) (σ^[k] ⁻¹' S)).toReal := by
    intro n S hS
    change (μMeas n S).toReal = _
    simp only [μMeas, smul_apply, smul_eq_mul, measure_finset_sum_apply]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    congr 1
    have hntop2 : ∀ k s, ((ν (n + 1 + s)).map (σ^[k])) S ≠ ⊤ := fun k s ↦ by
      have := hν_prob (n + 1 + s)
      rw [Measure.map_apply ((measurable_oneSidedMarkovShift T).iterate k) hS]
      exact measure_ne_top _ _
    rw [ENNReal.toReal_sum fun k _ ↦
      ne_of_lt (ENNReal.sum_lt_top.mpr fun s _ ↦ (hntop2 k s).lt_top)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ENNReal.toReal_sum fun s _ ↦ hntop2 k s]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [Measure.map_apply ((measurable_oneSidedMarkovShift T).iterate k) hS]
  -- Asymptotic upper bound, lower bound, and shift-invariance defect.
  have hμSeq_upper : ∀ (w : List A), IsAdmissibleMarkovWord T w → ∀ n : ℕ, w.length < n + 1 →
      ((μSeq n : Measure (OneSidedMarkovSpace T)) (oneSidedMarkovCylinder T w)).toReal ≤
        K_hi * (φ w * Real.exp (-(w.length : ℝ) * P)) + (w.length : ℝ) / (n + 1 : ℝ) := by
    intro w hw n hn
    rw [hμSeq_eval n (measurableSet_oneSidedMarkovCylinder T w)]
    let m := w.length
    have h1 : ∑ k ∈ Finset.range (n + 1 - m), ∑ s ∈ Finset.range (2 * z + 1),
        (ν (n + 1 + s) (σ^[k] ⁻¹' oneSidedMarkovCylinder T w)).toReal ≤
        ((n + 1 - m : ℕ) : ℝ) * (((2 * z + 1 : ℕ) : ℝ) *
          (K_hi * (φ w * Real.exp (-(m : ℝ) * P)))) := by
      calc _ ≤ ∑ _k ∈ Finset.range (n + 1 - m), ∑ _s ∈ Finset.range (2 * z + 1),
            (K_hi * (φ w * Real.exp (-(m : ℝ) * P))) :=
          Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun s _ ↦
            hν_upper (n + 1 + s) k w hw (by have := Finset.mem_range.mp hk; omega)
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ k ∈ Finset.range m, ∑ s ∈ Finset.range (2 * z + 1),
        (ν (n + 1 + s) (σ^[n + 1 - m + k] ⁻¹' oneSidedMarkovCylinder T w)).toReal ≤
        (m : ℝ) * ((2 * z + 1 : ℕ) : ℝ) :=
      (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ hν_le_one _ _).trans <| by
        simp [Finset.sum_const, nsmul_eq_mul]; linarith
    have hsum_bd : ∑ k ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (2 * z + 1),
        (ν (n + 1 + s) (σ^[k] ⁻¹' oneSidedMarkovCylinder T w)).toReal ≤
        ((2 * z + 1 : ℕ) : ℝ) *
          (((n + 1 - m : ℕ) : ℝ) * (K_hi * (φ w * Real.exp (-(m : ℝ) * P))) + (m : ℝ)) := by
      have hsplit := Finset.sum_range_add
        (fun k ↦ ∑ s ∈ Finset.range (2 * z + 1),
          (ν (n + 1 + s) (σ^[k] ⁻¹' oneSidedMarkovCylinder T w)).toReal)
        (n + 1 - m) m
      rw [Nat.sub_add_cancel hn.le] at hsplit; rw [hsplit]; linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_bd (by positivity :
      (0 : ℝ) ≤ ((n + 1 : ℝ) * ((2 * z + 1 : ℕ) : ℝ))⁻¹)
    have hfrac1 : ((n + 1 - m : ℕ) : ℝ) / (n + 1 : ℝ) ≤ 1 :=
      (div_le_one (by positivity : (0 : ℝ) < n + 1)).mpr <| by
        rw [Nat.cast_sub hn.le]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hK_nn : 0 ≤ K_hi * (φ w * Real.exp (-(m : ℝ) * P)) :=
      mul_nonneg hKhi_pos.le (mul_nonneg (hφ.nonneg hw) (Real.exp_pos _).le)
    have hEq_rhs : ((n + 1 : ℝ) * ((2 * z + 1 : ℕ) : ℝ))⁻¹ *
        (((2 * z + 1 : ℕ) : ℝ) *
          (((n + 1 - m : ℕ) : ℝ) * (K_hi * (φ w * Real.exp (-(m : ℝ) * P))) + (m : ℝ))) =
        (((n + 1 - m : ℕ) : ℝ) / (n + 1 : ℝ)) *
          (K_hi * (φ w * Real.exp (-(m : ℝ) * P))) + (m : ℝ) / (n + 1 : ℝ) := by
      field_simp [(by positivity : (n + 1 : ℝ) ≠ 0),
        (by positivity : ((2 * z + 1 : ℕ) : ℝ) ≠ 0)]
    nlinarith
  let K_lo : ℝ := c₁ / (((z + 1 : ℕ) : ℝ) * ((2 * z + 1 : ℕ) : ℝ))
  have hKlo_pos : 0 < K_lo := by positivity
  have hμSeq_lower : ∀ (w : List A), IsAdmissibleMarkovWord T w → ∀ n : ℕ,
      w.length + z < n + 1 →
      (1 - ((w.length + z : ℕ) : ℝ) / (n + 1 : ℝ)) *
          (K_lo * (φ w * Real.exp (-(w.length : ℝ) * P))) ≤
        ((μSeq n : Measure (OneSidedMarkovSpace T)) (oneSidedMarkovCylinder T w)).toReal := by
    intro w hw n hn
    rw [hμSeq_eval n (measurableSet_oneSidedMarkovCylinder T w)]
    let m := w.length; let N := n + 1
    let f : ℕ × ℕ → ℝ := fun p ↦ (ν (N + p.2) (σ^[p.1] ⁻¹' oneSidedMarkovCylinder T w)).toReal
    have hsum_i : ((N - m - z : ℕ) : ℝ) * (c₁ * (φ w * Real.exp (-(m : ℝ) * P))) ≤
        ∑ i ∈ Finset.range (N - m - z),
          ∑ r₁ ∈ Finset.range (z + 1), ∑ r₂ ∈ Finset.range (z + 1), f (i + r₁, r₁ + r₂) := by
      calc _ = ∑ _i ∈ Finset.range (N - m - z), (c₁ * (φ w * Real.exp (-(m : ℝ) * P))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i hi ↦ by
            simpa [f, Nat.add_assoc] using
              hν_lower N i w hw (by have := Finset.mem_range.mp hi; omega)
    have hreindex :
        ∑ i ∈ Finset.range (N - m - z),
          ∑ r₁ ∈ Finset.range (z + 1), ∑ r₂ ∈ Finset.range (z + 1), f (i + r₁, r₁ + r₂) ≤
        ((z + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range N, ∑ s ∈ Finset.range (2 * z + 1), f (k, s) := by
      rw [Finset.sum_comm]
      calc ∑ r₁ ∈ Finset.range (z + 1), ∑ i ∈ Finset.range (N - m - z),
            ∑ r₂ ∈ Finset.range (z + 1), f (i + r₁, r₁ + r₂)
          ≤ ∑ _r₁ ∈ Finset.range (z + 1),
              ∑ k ∈ Finset.range N, ∑ s ∈ Finset.range (2 * z + 1), f (k, s) := by
            refine Finset.sum_le_sum fun r₁ hr₁ ↦ ?_
            have hr1 : r₁ ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁)
            let ι : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1 + r₁, r₁ + p.2)
            have hι_inj :
                Set.InjOn ι ((Finset.range (N - m - z) ×ˢ Finset.range (z + 1) : Finset (ℕ × ℕ))) :=
              fun p _ q _ hEq ↦ Prod.ext
                (by have := congrArg Prod.fst hEq; dsimp only [ι] at this; omega)
                (by have := congrArg Prod.snd hEq; dsimp only [ι] at this; omega)
            have hι_sub : (Finset.range (N - m - z) ×ˢ Finset.range (z + 1)).image ι ⊆
                Finset.range N ×ˢ Finset.range (2 * z + 1) := by
              intro q hq
              rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
              rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
              have := Finset.mem_range.mp hp1; have := Finset.mem_range.mp hp2
              exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp [ι]; omega),
                Finset.mem_range.mpr (by dsimp [ι]; omega)⟩
            calc ∑ i ∈ Finset.range (N - m - z), ∑ r₂ ∈ Finset.range (z + 1), f (i + r₁, r₁ + r₂)
                = ∑ q ∈ (Finset.range (N - m - z) ×ˢ Finset.range (z + 1)).image ι, f q := by
                  rw [Finset.sum_image hι_inj, Finset.sum_product]
              _ ≤ ∑ q ∈ Finset.range N ×ˢ Finset.range (2 * z + 1), f q :=
                  Finset.sum_le_sum_of_subset_of_nonneg hι_sub fun _ _ _ ↦ ENNReal.toReal_nonneg
              _ = ∑ k ∈ Finset.range N, ∑ s ∈ Finset.range (2 * z + 1), f (k, s) :=
                  Finset.sum_product _ _ _
        _ = ((z + 1 : ℕ) : ℝ) *
              ∑ k ∈ Finset.range N, ∑ s ∈ Finset.range (2 * z + 1), f (k, s) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hcast : ((N - m - z : ℕ) : ℝ) / (n + 1 : ℝ) = 1 - ((m + z : ℕ) : ℝ) / (n + 1 : ℝ) := by
      rw [Nat.sub_sub N m z, Nat.cast_sub hn.le]
      field_simp [(by positivity : (n + 1 : ℝ) ≠ 0)]; push_cast; ring
    have hdiv := mul_le_mul_of_nonneg_left (hsum_i.trans hreindex) (by positivity :
      (0 : ℝ) ≤ (((z + 1 : ℕ) : ℝ) * ((n + 1 : ℝ) * ((2 * z + 1 : ℕ) : ℝ)))⁻¹)
    have hL : (((z + 1 : ℕ) : ℝ) * ((n + 1 : ℝ) * ((2 * z + 1 : ℕ) : ℝ)))⁻¹ *
        (((N - m - z : ℕ) : ℝ) * (c₁ * (φ w * Real.exp (-(m : ℝ) * P)))) =
        (1 - ((m + z : ℕ) : ℝ) / (n + 1 : ℝ)) * (K_lo * (φ w * Real.exp (-(m : ℝ) * P))) := by
      rw [← hcast]; dsimp only [K_lo]
      field_simp [(by positivity : (n + 1 : ℝ) ≠ 0), (by positivity : ((z + 1 : ℕ) : ℝ) ≠ 0),
        (by positivity : ((2 * z + 1 : ℕ) : ℝ) ≠ 0)]
    have hR : (((z + 1 : ℕ) : ℝ) * ((n + 1 : ℝ) * ((2 * z + 1 : ℕ) : ℝ)))⁻¹ *
        (((z + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range N, ∑ s ∈ Finset.range (2 * z + 1), f (k, s)) =
        ((n + 1 : ℝ) * ((2 * z + 1 : ℕ) : ℝ))⁻¹ *
          ∑ k ∈ Finset.range N, ∑ s ∈ Finset.range (2 * z + 1), f (k, s) := by
      field_simp [(by positivity : (n + 1 : ℝ) ≠ 0), (by positivity : ((z + 1 : ℕ) : ℝ) ≠ 0),
        (by positivity : ((2 * z + 1 : ℕ) : ℝ) ≠ 0)]
    simpa only [hL, hR, f, N] using hdiv
  have hμSeq_shift : ∀ (w : List A) (n : ℕ),
      |((μSeq n : Measure (OneSidedMarkovSpace T)) (σ ⁻¹' oneSidedMarkovCylinder T w)).toReal -
        ((μSeq n : Measure (OneSidedMarkovSpace T)) (oneSidedMarkovCylinder T w)).toReal| ≤
        1 / (n + 1 : ℝ) := by
    intro w n
    have hmw := measurableSet_oneSidedMarkovCylinder T w
    rw [hμSeq_eval n ((measurable_oneSidedMarkovShift T) hmw), hμSeq_eval n hmw,
      ← mul_sub, ← Finset.sum_sub_distrib]
    have hswap :
        ∑ k ∈ Finset.range (n + 1),
          ((∑ s ∈ Finset.range (2 * z + 1),
              (ν (n + 1 + s) (σ^[k] ⁻¹' (σ ⁻¹' oneSidedMarkovCylinder T w))).toReal) -
           (∑ s ∈ Finset.range (2 * z + 1),
              (ν (n + 1 + s) (σ^[k] ⁻¹' oneSidedMarkovCylinder T w)).toReal)) =
        ∑ s ∈ Finset.range (2 * z + 1),
          ((ν (n + 1 + s) (σ^[n + 1] ⁻¹' oneSidedMarkovCylinder T w)).toReal -
           (ν (n + 1 + s) (σ^[0] ⁻¹' oneSidedMarkovCylinder T w)).toReal) := by
      simp_rw [← Finset.sum_sub_distrib]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have htele : ∀ k : ℕ, σ^[k] ⁻¹' (σ ⁻¹' oneSidedMarkovCylinder T w) =
          σ^[k + 1] ⁻¹' oneSidedMarkovCylinder T w := fun k ↦ by
        rw [← Set.preimage_comp, ← Function.iterate_succ']
      simp_rw [htele]
      exact Finset.sum_range_sub
        (fun k ↦ (ν (n + 1 + s) (σ^[k] ⁻¹' oneSidedMarkovCylinder T w)).toReal) (n + 1)
    rw [hswap, abs_mul, abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ ((n + 1 : ℝ) * ((2 * z + 1 : ℕ) : ℝ))⁻¹)]
    have habs_sum :
        |∑ s ∈ Finset.range (2 * z + 1),
          ((ν (n + 1 + s) (σ^[n + 1] ⁻¹' oneSidedMarkovCylinder T w)).toReal -
           (ν (n + 1 + s) (σ^[0] ⁻¹' oneSidedMarkovCylinder T w)).toReal)| ≤
        ((2 * z + 1 : ℕ) : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun s _ ↦ abs_le.mpr ⟨by
        linarith [hν_le_one (n + 1 + s) (σ^[0] ⁻¹' oneSidedMarkovCylinder T w),
          ENNReal.toReal_nonneg
            (a := ν (n + 1 + s) (σ^[n + 1] ⁻¹' oneSidedMarkovCylinder T w))],
        by
          linarith [hν_le_one (n + 1 + s) (σ^[n + 1] ⁻¹' oneSidedMarkovCylinder T w),
            ENNReal.toReal_nonneg
              (a := ν (n + 1 + s) (σ^[0] ⁻¹' oneSidedMarkovCylinder T w))]⟩).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    calc ((n + 1 : ℝ) * ((2 * z + 1 : ℕ) : ℝ))⁻¹ * _
        ≤ ((n + 1 : ℝ) * ((2 * z + 1 : ℕ) : ℝ))⁻¹ * ((2 * z + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left habs_sum (by positivity)
      _ = 1 / (n + 1 : ℝ) := by
          field_simp [(by positivity : (n + 1 : ℝ) ≠ 0),
            (by positivity : ((2 * z + 1 : ℕ) : ℝ) ≠ 0)]
  -- Extract a weak* cluster point `μ` and verify shift-invariance and Gibbs bounds.
  rcases (isCompact_probabilityMeasure_univ (X := OneSidedMarkovSpace T)).exists_mapClusterPt
      (u := μSeq) (f := atTop) (by simp) with ⟨μ, _, hμ_clust⟩
  have hμ_inv : MeasurePreserving σ (μ : Measure (OneSidedMarkovSpace T))
      (μ : Measure (OneSidedMarkovSpace T)) := by
    refine ⟨measurable_oneSidedMarkovShift T, measure_eq_of_cylinder_eq fun w ↦ ?_⟩
    have hw_clop := isClopen_oneSidedMarkovCylinder T w
    have hcont : Continuous (fun η : ProbabilityMeasure (OneSidedMarkovSpace T) ↦
        ((η : Measure (OneSidedMarkovSpace T)) (σ ⁻¹' oneSidedMarkovCylinder T w)).toReal -
        ((η : Measure (OneSidedMarkovSpace T)) (oneSidedMarkovCylinder T w)).toReal) :=
      (continuous_toReal_measure_of_isClopen
        (hw_clop.preimage (continuous_oneSidedMarkovShift T))).sub
        (continuous_toReal_measure_of_isClopen hw_clop)
    have hcl : MapClusterPt
        (((μ : Measure (OneSidedMarkovSpace T)) (σ ⁻¹' oneSidedMarkovCylinder T w)).toReal -
          ((μ : Measure (OneSidedMarkovSpace T)) (oneSidedMarkovCylinder T w)).toReal) atTop
        (fun n ↦
          ((μSeq n : Measure (OneSidedMarkovSpace T)) (σ ⁻¹' oneSidedMarkovCylinder T w)).toReal -
          ((μSeq n : Measure (OneSidedMarkovSpace T)) (oneSidedMarkovCylinder T w)).toReal) := by
      have h := hμ_clust.map hcont.continuousAt tendsto_map; rwa [Filter.map_map] at h
    have htend : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hle0 := le_of_mapClusterPt_eventually_le (b := 0) hcl fun δ hδ ↦ by
      filter_upwards [htend.eventually (Iio_mem_nhds hδ)] with n hn
      linarith [(abs_le.mp (hμSeq_shift w n)).2]
    have hge0 := ge_of_mapClusterPt_eventually_ge (b := 0) hcl fun δ hδ ↦ by
      filter_upwards [htend.eventually (Iio_mem_nhds hδ)] with n hn
      linarith [(abs_le.mp (hμSeq_shift w n)).1]
    rw [Measure.map_apply (measurable_oneSidedMarkovShift T)
      (measurableSet_oneSidedMarkovCylinder T w)]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (by linarith)
  let C_gibbs : ℝ := max K_hi K_lo⁻¹
  have hμ_gibbs : IsGibbsMeasureOnMarkov T φ P (μ : Measure (OneSidedMarkovSpace T)) := by
    refine ⟨μ.prop, hμ_inv, C_gibbs, lt_of_lt_of_le hKhi_pos (le_max_left _ _), fun w hw ↦ ?_⟩
    have hcl : MapClusterPt
        ((μ : Measure (OneSidedMarkovSpace T)) (oneSidedMarkovCylinder T w)).toReal atTop
        (fun n ↦
          ((μSeq n : Measure (OneSidedMarkovSpace T)) (oneSidedMarkovCylinder T w)).toReal) := by
      have h := hμ_clust.map
        (continuous_toReal_measure_of_isClopen (isClopen_oneSidedMarkovCylinder T w)).continuousAt
        tendsto_map
      rwa [Filter.map_map] at h
    have hΦ_nn : 0 ≤ φ w * Real.exp (-(w.length : ℝ) * P) :=
      mul_nonneg (hφ.nonneg hw) (Real.exp_pos _).le
    have h1div : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    constructor
    · have hlo : K_lo * (φ w * Real.exp (-(w.length : ℝ) * P)) ≤
          ((μ : Measure (OneSidedMarkovSpace T)) (oneSidedMarkovCylinder T w)).toReal :=
        ge_of_mapClusterPt_eventually_ge hcl fun δ hδ ↦ by
          have ht : Filter.Tendsto (fun n : ℕ ↦ (((w.length + z : ℕ) : ℝ) / ((n : ℝ) + 1)) *
              (K_lo * (φ w * Real.exp (-(w.length : ℝ) * P)))) atTop (𝓝 0) := by
            simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
              h1div.const_mul (((w.length + z : ℕ) : ℝ) *
                (K_lo * (φ w * Real.exp (-(w.length : ℝ) * P))))
          filter_upwards [ht.eventually (Iio_mem_nhds hδ),
            Filter.eventually_gt_atTop (w.length + z)] with n hn_lt hn_gt
          have h1 := hμSeq_lower w hw n (by omega)
          have h2 : (1 - ((w.length + z : ℕ) : ℝ) / (n + 1 : ℝ)) *
              (K_lo * (φ w * Real.exp (-(w.length : ℝ) * P))) =
              K_lo * (φ w * Real.exp (-(w.length : ℝ) * P)) -
                (((w.length + z : ℕ) : ℝ) / ((n : ℝ) + 1)) *
                  (K_lo * (φ w * Real.exp (-(w.length : ℝ) * P))) := by ring
          linarith
      have hCinv : C_gibbs⁻¹ ≤ K_lo := by
        simpa [inv_inv] using inv_anti₀ (inv_pos.mpr hKlo_pos) (le_max_right K_hi K_lo⁻¹)
      exact (mul_le_mul_of_nonneg_right hCinv hΦ_nn).trans hlo
    · have hhi : ((μ : Measure (OneSidedMarkovSpace T)) (oneSidedMarkovCylinder T w)).toReal ≤
          K_hi * (φ w * Real.exp (-(w.length : ℝ) * P)) :=
        le_of_mapClusterPt_eventually_le hcl fun δ hδ ↦ by
          have ht : Filter.Tendsto (fun n : ℕ ↦ (w.length : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
            simpa [div_eq_mul_inv] using h1div.const_mul (w.length : ℝ)
          filter_upwards [ht.eventually (Iio_mem_nhds hδ),
            Filter.eventually_gt_atTop w.length] with n hn_lt hn_gt
          linarith [hμSeq_upper w hw n (by omega)]
      exact hhi.trans (mul_le_mul_of_nonneg_right (le_max_left K_hi K_lo⁻¹) hΦ_nn)
  exact ⟨(μ : Measure (OneSidedMarkovSpace T)),
    ⟨ergodic_of_isGibbsMeasureOnMarkov hφ hμ_gibbs, hμ_gibbs⟩,
    fun ν' ⟨_, hν'⟩ ↦ eq_of_isGibbsMeasureOnMarkov hφ hν' hμ_gibbs⟩

end Dynamics
