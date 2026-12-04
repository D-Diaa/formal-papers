module

public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Dynamics.BirkhoffSum.Integrable
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.Tactic
public import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic

@[expose] public section

/-!
# Rokhlin Towers and Uniform Word Frequencies in Ergodic Systems

This module formalizes Rokhlin's lemma for aperiodic ergodic invertible measure-preserving
transformations on standard probability spaces, finite-alphabet symbolic coding itineraries,
and uniform Birkhoff frequency approximation of finite cylinder sets across long Rokhlin towers.
-/

namespace PaperLib.Dynamics.Ergodic.JewettKriegerFdn.RokhlinTowerUniformPartitions

open Filter MeasureTheory Set
open scoped Topology ENNReal

section RokhlinTower

variable {X : Type*} [MeasurableSpace X]

/-- A transformation `f : X → X` is aperiodic with respect to a measure `μ` if for every
positive iterate `n ≥ 1`, the set of `n`-periodic points has measure zero. -/
def IsAperiodic (f : X → X) (μ : Measure X) : Prop :=
  ∀ n : ℕ, 1 ≤ n → μ {x : X | f^[n] x = x} = 0

/-- A Rokhlin tower of height `height` for a measurable equivalence `e : X ≃ᵐ X` consists of
a measurable base set `base` whose `height` iterates `e^[k] '' base` (`k < height`) are
pairwise disjoint. -/
structure RokhlinTower (e : X ≃ᵐ X) (height : ℕ) where
  /-- The base set of the Rokhlin tower. -/
  base : Set X
  /-- Positivity of the tower height. -/
  height_pos : 0 < height
  /-- Measurability of the base set. -/
  measurableSet_base : MeasurableSet base
  /-- Pairwise disjointness of the tower levels `e^[k] '' base` for `k < height`. -/
  pairwiseDisjoint :
    Pairwise fun i j : Fin height => Disjoint (e^[i.1] '' base) (e^[j.1] '' base)

/-- The union of all levels of a Rokhlin tower. -/
def RokhlinTower.towerSet {e : X ≃ᵐ X} {n : ℕ} (T : RokhlinTower e n) : Set X :=
  ⋃ k : Fin n, e^[k.1] '' T.base

lemma RokhlinTower.measurableSet_level {e : X ≃ᵐ X} {n : ℕ} (T : RokhlinTower e n) (k : ℕ) :
    MeasurableSet (e^[k] '' T.base) := by
  have hli : Function.LeftInverse e.symm e := e.symm_apply_apply
  have hri : Function.RightInverse e.symm e := e.apply_symm_apply
  have he : (e^[k] '' T.base) = (e.symm^[k]) ⁻¹' T.base := by
    ext x
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hli.iterate k y]
      exact hy
    · intro hx
      exact ⟨e.symm^[k] x, hx, hri.iterate k x⟩
  rw [he]
  exact T.measurableSet_base.preimage (e.symm.measurable.iterate k)

lemma RokhlinTower.measurableSet_towerSet {e : X ≃ᵐ X} {n : ℕ} (T : RokhlinTower e n) :
    MeasurableSet T.towerSet :=
  MeasurableSet.iUnion fun k => T.measurableSet_level k.1

/-- Shifting the base of a Rokhlin tower by `e^[r]` yields another Rokhlin tower of the
same height. -/
def RokhlinTower.shift {e : X ≃ᵐ X} {n : ℕ} (T : RokhlinTower e n) (r : ℕ) :
    RokhlinTower e n where
  base := e^[r] '' T.base
  height_pos := T.height_pos
  measurableSet_base := T.measurableSet_level r
  pairwiseDisjoint := by
    intro i j hij
    have hdisj := T.pairwiseDisjoint hij
    have h1 : e^[i.1] '' (e^[r] '' T.base) = e^[r] '' (e^[i.1] '' T.base) := by
      rw [← image_comp, ← Function.iterate_add, Nat.add_comm, Function.iterate_add, image_comp]
    have h2 : e^[j.1] '' (e^[r] '' T.base) = e^[r] '' (e^[j.1] '' T.base) := by
      rw [← image_comp, ← Function.iterate_add, Nat.add_comm, Function.iterate_add, image_comp]
    rw [h1, h2]
    exact hdisj.image ((e.bijective.injective.iterate r).injOn) (subset_univ _) (subset_univ _)

/-- Restricting the base of a Rokhlin tower to a measurable subset yields a Rokhlin tower of
the same height. -/
def RokhlinTower.restrictBase {e : X ≃ᵐ X} {n : ℕ} (T : RokhlinTower e n)
    (G : Set X) (hG : MeasurableSet G) : RokhlinTower e n where
  base := T.base ∩ G
  height_pos := T.height_pos
  measurableSet_base := T.measurableSet_base.inter hG
  pairwiseDisjoint := fun _ _ hij =>
    (T.pairwiseDisjoint hij).mono (image_mono inter_subset_left) (image_mono inter_subset_left)

lemma RokhlinTower.measure_towerSet {e : X ≃ᵐ X} {n : ℕ} (T : RokhlinTower e n)
    (μ : Measure X) (hmp : MeasurePreserving e μ μ) :
    μ T.towerSet = (n : ℝ≥0∞) * μ T.base := by
  have hlevel : ∀ k : ℕ, μ (e^[k] '' T.base) = μ T.base := by
    intro k
    rw [← (hmp.iterate k).measure_preimage (T.measurableSet_level k).nullMeasurableSet,
      preimage_image_eq _ (e.bijective.injective.iterate k)]
  rw [RokhlinTower.towerSet, measure_iUnion T.pairwiseDisjoint (fun k => T.measurableSet_level k.1)]
  simp only [hlevel, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

lemma RokhlinTower.measureReal_towerSet {e : X ≃ᵐ X} {n : ℕ} (T : RokhlinTower e n)
    (μ : Measure X) (hmp : MeasurePreserving e μ μ) :
    μ.real T.towerSet = (n : ℝ) * μ.real T.base := by
  simp only [measureReal_def, T.measure_towerSet μ hmp, ENNReal.toReal_mul, ENNReal.toReal_natCast]

/-- For an aperiodic measure-preserving equivalence on a finite measure space with measurable
singletons, every singleton has measure zero. -/
lemma measure_singleton_eq_zero_of_isAperiodic (e : X ≃ᵐ X) (μ : Measure X)
    [IsFiniteMeasure μ] [MeasurableSingletonClass X]
    (hmp : MeasurePreserving e μ μ) (hap : IsAperiodic e μ) (x : X) :
    μ {x} = 0 := by
  by_contra hx
  have hmeas : ∀ k : ℕ, μ {e^[k] x} = μ {x} := by
    intro k
    have hpre : (e^[k]) ⁻¹' {e^[k] x} = {x} := by
      ext y
      simp [(e.bijective.injective.iterate k).eq_iff]
    rw [← ((hmp.iterate k).measure_preimage (measurableSet_singleton _).nullMeasurableSet), hpre]
  by_cases hinj : Function.Injective (fun k : ℕ => e^[k] x)
  · have hpos : 0 < (μ {x}).toReal := ENNReal.toReal_pos hx (measure_ne_top μ {x})
    obtain ⟨N, hN⟩ := exists_nat_gt ((μ univ).toReal / (μ {x}).toReal)
    have hle : (N : ℝ≥0∞) * μ {x} ≤ μ univ := by
      calc (N : ℝ≥0∞) * μ {x}
          = ∑ _k ∈ Finset.range N, μ {x} := by simp
        _ = ∑ k ∈ Finset.range N, μ {e^[k] x} := by simp [hmeas]
        _ = μ (⋃ k ∈ Finset.range N, {e^[k] x}) :=
            (measure_biUnion_finset (fun i _ j _ hij => by simp [hinj.ne hij])
              (fun k _ => measurableSet_singleton _)).symm
        _ ≤ μ univ := measure_mono (subset_univ _)
    have hle_real : (N : ℝ) * (μ {x}).toReal ≤ (μ univ).toReal := by
      have h1 := ENNReal.toReal_mono (measure_ne_top μ univ) hle
      simpa [ENNReal.toReal_mul] using h1
    have hlt_real : (μ univ).toReal < (N : ℝ) * (μ {x}).toReal :=
      (div_lt_iff₀ hpos).mp hN
    linarith
  · rw [Function.Injective] at hinj
    push Not at hinj
    rcases hinj with ⟨i, j, hij_eq, hij_ne⟩
    wlog hlt : i < j generalizing i j
    · exact this j i hij_eq.symm hij_ne.symm (by omega)
    have hper : e^[j - i] x = x := by
      apply e.bijective.injective.iterate i
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]
      exact hij_eq.symm
    have hsub : {x} ⊆ {y : X | e^[j - i] y = y} := by
      intro y hy
      rw [mem_singleton_iff] at hy
      rw [hy]
      exact hper
    have hzero : μ {x} = 0 :=
      le_antisymm ((measure_mono hsub).trans_eq (hap (j - i) (by omega))) zero_le
    exact hx hzero

/-- On a standard Borel finite measure space, if every singleton has measure zero, then the
measure is atomless (`NoAtoms μ`). -/
lemma noAtoms_of_measure_singleton_eq_zero (μ : Measure X)
    [StandardBorelSpace X] [IsFiniteMeasure μ] (h0 : ∀ x : X, μ {x} = 0) :
    NoAtoms μ := by
  rcases StandardBorelSpace.polish (α := X) with ⟨tX, hBorel, hPolish⟩
  let : TopologicalSpace X := tX
  have : BorelSpace X := hBorel
  have : PolishSpace X := hPolish
  apply NoAtoms.mk'
  intro s hs hμs
  obtain ⟨B, hB_count, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis X
  let B0 : Set (Set X) := {U ∈ B | μ (s ∩ U) = 0}
  have hB0_count : B0.Countable := hB_count.mono fun _ h => h.1
  let N : Set X := ⋃ U ∈ B0, s ∩ U
  have hμN : μ N = 0 := (measure_biUnion_null_iff hB0_count).2 fun _ hU => hU.2
  let s' : Set X := s \ N
  have hμs' : 0 < μ s' := by
    have hle : μ s ≤ μ s' + μ N := by
      calc μ s ≤ μ (s' ∪ N) := measure_mono fun x hx => by
            by_cases hN : x ∈ N
            · exact Or.inr hN
            · exact Or.inl ⟨hx, hN⟩
        _ ≤ μ s' + μ N := measure_union_le _ _
    rw [hμN, add_zero] at hle
    exact lt_of_lt_of_le hμs hle
  have hnot_sub : ¬ s'.Subsingleton := by
    intro hsub
    rcases hsub.eq_empty_or_singleton with h' | ⟨x, h'⟩
    · simp [h'] at hμs'
    · rw [h', h0 x] at hμs'
      exact lt_irrefl 0 hμs'
  have hne : ∃ x ∈ s', ∃ y ∈ s', x ≠ y := by
    by_contra h
    push Not at h
    exact hnot_sub h
  obtain ⟨x, hx, y, hy, hxy⟩ := hne
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
  obtain ⟨U', hU'B, hxU', hU'U⟩ := hB_basis.exists_subset_of_mem_open hxU hU
  obtain ⟨V', hV'B, hyV', hV'V⟩ := hB_basis.exists_subset_of_mem_open hyV hV
  have hμU' : 0 < μ (s ∩ U') := by
    refine pos_iff_ne_zero.2 fun h0U => hx.2 ?_
    exact mem_biUnion ⟨hU'B, h0U⟩ ⟨hx.1, hxU'⟩
  have hμV' : 0 < μ (s ∩ V') := by
    refine pos_iff_ne_zero.2 fun h0V => hy.2 ?_
    exact mem_biUnion ⟨hV'B, h0V⟩ ⟨hy.1, hyV'⟩
  refine ⟨s ∩ U', inter_subset_left, hμU', ?_⟩
  have hdisj : Disjoint (s ∩ U') (s ∩ V') :=
    (hUV.mono hU'U hV'V).mono inter_subset_right inter_subset_right
  have hmeasV' : MeasurableSet (s ∩ V') := hs.inter (hB_basis.isOpen hV'B).measurableSet
  have hsum : μ (s ∩ U') + μ (s ∩ V') ≤ μ s := by
    rw [← measure_union hdisj hmeasV']
    exact measure_mono (union_subset inter_subset_left inter_subset_left)
  have hlt : μ (s ∩ U') < μ (s ∩ U') + μ (s ∩ V') :=
    ENNReal.lt_add_right (measure_ne_top μ (s ∩ U')) hμV'.ne'
  exact lt_of_lt_of_le hlt hsum

/-- In an atomless probability space, there exist measurable sets of arbitrarily small
positive measure. -/
lemma exists_measurableSet_pos_lt (μ : Measure X) [IsProbabilityMeasure μ] [NoAtoms μ]
    (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∃ A : Set X, MeasurableSet A ∧ 0 < μ A ∧ μ A < δ := by
  have hhalf : ∀ n : ℕ, ∃ A : Set X, MeasurableSet A ∧ 0 < μ A ∧ (2 : ℝ≥0∞) ^ n * μ A ≤ 1 := by
    intro n
    induction n with
    | zero =>
      exact ⟨Set.univ, MeasurableSet.univ, by simp, by simp⟩
    | succ n ih =>
      rcases ih with ⟨A, hA, hA_pos, hA_le⟩
      obtain ⟨t, htA, ht, ht_pos, ht_lt⟩ :=
        NoAtoms.exists_measurable_subset_lt (μ := μ) hA hA_pos
      have hu : MeasurableSet (A \ t) := hA.diff ht
      have hsum : μ t + μ (A \ t) = μ A := by
        rw [← measure_union disjoint_sdiff_self_right hu, Set.union_sdiff_cancel htA]
      have hu_pos : 0 < μ (A \ t) := by
        by_contra h
        have h0 : μ (A \ t) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h)
        rw [h0, add_zero] at hsum
        exact ht_lt.ne hsum
      rcases le_total (μ t) (μ (A \ t)) with hle | hle
      · refine ⟨t, ht, ht_pos, ?_⟩
        calc (2 : ℝ≥0∞) ^ (n + 1) * μ t
            = (2 : ℝ≥0∞) ^ n * (μ t + μ t) := by rw [pow_succ, mul_assoc, two_mul]
          _ ≤ (2 : ℝ≥0∞) ^ n * (μ t + μ (A \ t)) := by gcongr
          _ = (2 : ℝ≥0∞) ^ n * μ A := by rw [hsum]
          _ ≤ 1 := hA_le
      · refine ⟨A \ t, hu, hu_pos, ?_⟩
        calc (2 : ℝ≥0∞) ^ (n + 1) * μ (A \ t)
            = (2 : ℝ≥0∞) ^ n * (μ (A \ t) + μ (A \ t)) := by rw [pow_succ, mul_assoc, two_mul]
          _ ≤ (2 : ℝ≥0∞) ^ n * (μ t + μ (A \ t)) := by gcongr
          _ = (2 : ℝ≥0∞) ^ n * μ A := by rw [hsum]
          _ ≤ 1 := hA_le
  have hpow : ∃ n : ℕ, (1 : ℝ≥0∞) < (2 : ℝ≥0∞) ^ n * δ := by
    by_cases htop : δ = ⊤
    · refine ⟨0, ?_⟩
      simp [htop]
    · have hδr : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' htop
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ.toReal)
      refine ⟨n, ?_⟩
      have h1 : (1 : ℝ) < (2 : ℝ) ^ n * δ.toReal := by
        have hlt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
        have hgt : 1 / δ.toReal < (2 : ℝ) ^ n := hn.trans hlt
        exact (div_lt_iff₀ hδr).mp hgt
      have hfin : (2 : ℝ≥0∞) ^ n * δ ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) htop
      rw [← ENNReal.toReal_lt_toReal ENNReal.one_ne_top hfin]
      simpa [ENNReal.toReal_mul, ENNReal.toReal_pow] using h1
  obtain ⟨n, hn⟩ := hpow
  obtain ⟨A, hA, hA_pos, hA_le⟩ := hhalf n
  refine ⟨A, hA, hA_pos, ?_⟩
  by_contra hnot
  have hle : δ ≤ μ A := not_lt.mp hnot
  have h1 : (2 : ℝ≥0∞) ^ n * δ ≤ 1 := (mul_le_mul_right hle _).trans hA_le
  exact not_lt_of_ge h1 hn

/-- The set of points in `A` whose first positive return time to `A` under `e` equals `k`. -/
def firstReturnSet (e : X ≃ᵐ X) (A : Set X) : ℕ → Set X
  | 0 => ∅
  | k + 1 => A ∩ (⋂ j ∈ Finset.Ico 1 (k + 1), (e^[j]) ⁻¹' Aᶜ) ∩ (e^[k + 1]) ⁻¹' A

lemma measurableSet_firstReturnSet (e : X ≃ᵐ X) {A : Set X} (hA : MeasurableSet A) (k : ℕ) :
    MeasurableSet (firstReturnSet e A k) := by
  cases k with
  | zero => exact MeasurableSet.empty
  | succ k =>
    refine (hA.inter ?_).inter (hA.preimage (e.measurable.iterate (k + 1)))
    exact Finset.measurableSet_biInter _ fun j _ => hA.compl.preimage (e.measurable.iterate j)

lemma firstReturnSet_subset (e : X ≃ᵐ X) (A : Set X) (k : ℕ) :
    firstReturnSet e A k ⊆ A := by
  cases k with
  | zero => exact empty_subset A
  | succ k => exact inter_subset_left.trans inter_subset_left

lemma pairwise_disjoint_firstReturnSet (e : X ≃ᵐ X) (A : Set X) :
    Pairwise fun k₁ k₂ => Disjoint (firstReturnSet e A k₁) (firstReturnSet e A k₂) := by
  intro k₁ k₂ hne
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact (this hne.symm (by omega)).symm
  cases k₁ with
  | zero => simp [firstReturnSet]
  | succ k₁ =>
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      simp only [firstReturnSet, mem_inter_iff, mem_iInter, Finset.mem_Ico, mem_preimage,
        mem_compl_iff] at hx₁ hx₂
      exact hx₂.1.2 (k₁ + 1) ⟨by omega, hlt⟩ hx₁.2

/-- The Kakutani skyscraper levels `e^[j] '' firstReturnSet e A k` (`0 ≤ j < k`) are pairwise
disjoint across all `(k, j)`. -/
lemma disjoint_kakutaniLevel (e : X ≃ᵐ X) (A : Set X)
    {k₁ k₂ j₁ j₂ : ℕ} (hj₁ : j₁ < k₁) (hj₂ : j₂ < k₂) (hne : (k₁, j₁) ≠ (k₂, j₂)) :
    Disjoint (e^[j₁] '' firstReturnSet e A k₁) (e^[j₂] '' firstReturnSet e A k₂) := by
  wlog hle : j₁ ≤ j₂ generalizing k₁ k₂ j₁ j₂
  · exact (this hj₂ hj₁ hne.symm (by omega)).symm
  rw [Set.disjoint_left]
  rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
  have hx : e^[j₂ - j₁] x₂ = x₁ := by
    apply e.bijective.injective.iterate j₁
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hle, heq]
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp only [Nat.sub_self, Function.iterate_zero, id_eq] at hx
    subst hx
    have hk : k₁ ≠ k₂ := fun h => hne (by rw [h])
    exact Set.disjoint_left.mp (pairwise_disjoint_firstReturnSet e A hk) hx₁ hx₂
  · cases k₂ with
    | zero => omega
    | succ m =>
      have hmem : e^[j₂ - j₁] x₂ ∈ A := hx ▸ firstReturnSet_subset e A k₁ hx₁
      have hnot : e^[j₂ - j₁] x₂ ∉ A := by
        have h := hx₂.1.2
        simp only [mem_iInter, Finset.mem_Ico, mem_preimage, mem_compl_iff] at h
        exact h (j₂ - j₁) ⟨by omega, by omega⟩
      exact hnot hmem

/-- For an ergodic measure-preserving equivalence `e` and any measurable set `A` of positive
measure, the backward orbit union `⋃ j : ℕ, (e.symm^[j]) ⁻¹' A` has full measure. -/
lemma measure_iUnion_past_eq_one (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (herg : Ergodic e μ) (A : Set X) (hA : MeasurableSet A) (hpos : 0 < μ A) :
    μ (⋃ j : ℕ, (e.symm^[j]) ⁻¹' A) = 1 := by
  let U : Set X := ⋃ j : ℕ, (e.symm^[j]) ⁻¹' A
  have hU : MeasurableSet U :=
    MeasurableSet.iUnion fun j => hA.preimage (e.symm.measurable.iterate j)
  have hU_sub : U ⊆ e ⁻¹' U := by
    intro x hx
    simp only [U, mem_preimage, mem_iUnion] at hx ⊢
    rcases hx with ⟨j, hj⟩
    refine ⟨j + 1, ?_⟩
    rw [Function.iterate_succ_apply, e.symm_apply_apply]
    exact hj
  let V : Set X := ⋃ n : ℕ, (e^[n]) ⁻¹' U
  have hV : MeasurableSet V :=
    MeasurableSet.iUnion fun n => hU.preimage (e.measurable.iterate n)
  have hV_inv : e ⁻¹' V = V := by
    ext x
    simp only [V, mem_preimage, mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n + 1, by rwa [Function.iterate_succ_apply]⟩
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
      exact hU_sub hn
  have hmono : Monotone fun n : ℕ => (e^[n]) ⁻¹' U := monotone_nat_of_le_succ fun n x hx => by
    simp only [mem_preimage] at hx ⊢
    rw [Function.iterate_succ_apply']
    exact hU_sub hx
  have hμV : μ V = μ U := by
    rw [measure_iUnion_eq_iSup_accumulate]
    have hacc : ∀ n : ℕ, Set.accumulate (fun k : ℕ => (e^[k]) ⁻¹' U) n = (e^[n]) ⁻¹' U := by
      intro n
      ext x
      simp only [Set.accumulate, mem_iUnion, exists_prop]
      exact ⟨fun ⟨k, hk, hx⟩ => hmono hk hx, fun hx => ⟨n, le_rfl, hx⟩⟩
    simp_rw [hacc]
    have hiter : ∀ n : ℕ, μ ((e^[n]) ⁻¹' U) = μ U := fun n =>
      (herg.toMeasurePreserving.iterate n).measure_preimage hU.nullMeasurableSet
    simp_rw [hiter]
    exact iSup_const
  rcases herg.ae_empty_or_univ hV.nullMeasurableSet (by rw [hV_inv]) with h0 | h1
  · exfalso
    have hμV0 : μ V = 0 := by rw [measure_congr h0, measure_empty]
    have hA_sub : A ⊆ V := fun x hx => mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨0, hx⟩⟩
    exact (not_le.mpr hpos) ((measure_mono hA_sub).trans hμV0.le)
  · change μ U = 1
    rw [← hμV, measure_congr h1, measure_univ]

/-- For an ergodic measure-preserving equivalence `e` and any measurable set `A` of positive
measure, the positive forward orbit union `⋃ m : ℕ, (e^[m + 1]) ⁻¹' A` has full measure. -/
lemma measure_iUnion_future_eq_one (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (herg : Ergodic e μ) (A : Set X) (hA : MeasurableSet A) (hpos : 0 < μ A) :
    μ (⋃ m : ℕ, (e^[m + 1]) ⁻¹' A) = 1 := by
  let U : Set X := ⋃ m : ℕ, (e^[m + 1]) ⁻¹' A
  have hU : MeasurableSet U :=
    MeasurableSet.iUnion fun m => hA.preimage (e.measurable.iterate (m + 1))
  have hsub : e ⁻¹' U ⊆ U := by
    intro x hx
    simp only [U, mem_preimage, mem_iUnion] at hx ⊢
    rcases hx with ⟨m, hm⟩
    exact ⟨m + 1, by simpa only [Function.iterate_succ_apply] using hm⟩
  let V : Set X := ⋂ k : ℕ, (e^[k]) ⁻¹' U
  have hV : MeasurableSet V :=
    MeasurableSet.iInter fun k => hU.preimage (e.measurable.iterate k)
  have hV_inv : e ⁻¹' V = V := by
    ext x
    simp only [V, mem_preimage, mem_iInter]
    constructor
    · intro hx k
      cases k with
      | zero => simpa only [Function.iterate_zero, id_eq] using hsub (hx 0)
      | succ k => simpa only [Function.iterate_succ_apply] using hx k
    · intro hx k
      simpa only [Function.iterate_succ_apply] using hx (k + 1)
  have hanti : Antitone fun k : ℕ => (e^[k]) ⁻¹' U := by
    refine antitone_nat_of_succ_le fun k x hx => ?_
    simp only [mem_preimage] at hx ⊢
    rw [Function.iterate_succ_apply'] at hx
    exact hsub hx
  have hμV : μ V = μ U := by
    dsimp only [V]
    have hmeas : ∀ k, NullMeasurableSet ((e^[k]) ⁻¹' U) μ := fun k =>
      (hU.preimage (e.measurable.iterate k)).nullMeasurableSet
    rw [measure_iInter_eq_iInf_measure_iInter_le hmeas ⟨0, measure_ne_top μ _⟩]
    have hle : ∀ i : ℕ, (⋂ j ≤ i, (e^[j]) ⁻¹' U) = (e^[i]) ⁻¹' U := fun i => by
      ext x
      simp only [mem_iInter]
      exact ⟨fun h => h i le_rfl, fun hx j hj => hanti hj hx⟩
    have hconst : ∀ k, μ ((e^[k]) ⁻¹' U) = μ U := fun k =>
      (herg.toMeasurePreserving.iterate k).measure_preimage hU.nullMeasurableSet
    simp only [hle, hconst, ciInf_const]
  have hsubA : e ⁻¹' A ⊆ U := fun x hx =>
    mem_iUnion.mpr ⟨0, by simpa only [Nat.zero_add, Function.iterate_one] using hx⟩
  have hU_pos : 0 < μ U := by
    calc
      0 < μ A := hpos
      _ = μ (e ⁻¹' A) := (herg.toMeasurePreserving.measure_preimage hA.nullMeasurableSet).symm
      _ ≤ μ U := measure_mono hsubA
  rcases herg.ae_empty_or_univ hV.nullMeasurableSet (by rw [hV_inv]) with h0 | h1
  · have hμV0 : μ V = 0 := by rw [measure_congr h0, measure_empty]
    rw [hμV] at hμV0
    exact absurd hμV0 hU_pos.ne'
  · rw [← hμV, measure_congr h1, measure_univ]

/-- The Kakutani skyscraper built over a positive-measure set `A` in an ergodic probability
space exhausts the space up to measure zero. -/
lemma measure_kakutaniSkyscraper_eq_one (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (herg : Ergodic e μ) (A : Set X) (hA : MeasurableSet A) (hpos : 0 < μ A) :
    μ (⋃ k : ℕ, ⋃ j ∈ Finset.range k, e^[j] '' firstReturnSet e A k) = 1 := by
  classical
  have hP := measure_iUnion_past_eq_one e μ herg A hA hpos
  have hF := measure_iUnion_future_eq_one e μ herg A hA hpos
  have hPm : MeasurableSet (⋃ j : ℕ, (e.symm^[j]) ⁻¹' A) :=
    MeasurableSet.iUnion fun j => hA.preimage (e.symm.measurable.iterate j)
  have hFm : MeasurableSet (⋃ m : ℕ, (e^[m + 1]) ⁻¹' A) :=
    MeasurableSet.iUnion fun m => hA.preimage (e.measurable.iterate (m + 1))
  have hPc : μ (⋃ j : ℕ, (e.symm^[j]) ⁻¹' A)ᶜ = 0 := by
    rw [measure_compl hPm (measure_ne_top μ _), measure_univ, hP, tsub_self]
  have hFc : μ (⋃ m : ℕ, (e^[m + 1]) ⁻¹' A)ᶜ = 0 := by
    rw [measure_compl hFm (measure_ne_top μ _), measure_univ, hF, tsub_self]
  have hPFc : μ ((⋃ j : ℕ, (e.symm^[j]) ⁻¹' A) ∩ (⋃ m : ℕ, (e^[m + 1]) ⁻¹' A))ᶜ = 0 := by
    rw [compl_inter]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [hPc, hFc, add_zero])) zero_le
  have hPF : μ ((⋃ j : ℕ, (e.symm^[j]) ⁻¹' A) ∩ (⋃ m : ℕ, (e^[m + 1]) ⁻¹' A)) = 1 := by
    have h := measure_add_measure_compl (hPm.inter hFm) (μ := μ)
    rw [hPFc, add_zero, measure_univ] at h
    exact h
  have hsub : (⋃ j : ℕ, (e.symm^[j]) ⁻¹' A) ∩ (⋃ m : ℕ, (e^[m + 1]) ⁻¹' A) ⊆
      ⋃ k : ℕ, ⋃ j ∈ Finset.range k, e^[j] '' firstReturnSet e A k := by
    intro x ⟨hxP, hxF⟩
    have hli : Function.LeftInverse e.symm e := e.symm_apply_apply
    have hri : Function.RightInverse e.symm e := e.apply_symm_apply
    have hex_j : ∃ j : ℕ, e.symm^[j] x ∈ A := by simpa [mem_iUnion, mem_preimage] using hxP
    set j := Nat.find hex_j
    have hj_mem : e.symm^[j] x ∈ A := Nat.find_spec hex_j
    have hj_min : ∀ i < j, e.symm^[i] x ∉ A := fun i hi => Nat.find_min hex_j hi
    set y := e.symm^[j] x
    have hyx : e^[j] y = x := hri.iterate j x
    have hex_r : ∃ r : ℕ, e^[r + 1] y ∈ A := by
      rcases mem_iUnion.mp hxF with ⟨m, hm⟩
      refine ⟨m + j, ?_⟩
      have h1 : m + j + 1 = m + 1 + j := by omega
      rw [h1, Function.iterate_add_apply, hyx]
      exact hm
    set r := Nat.find hex_r
    have hr_mem : e^[r + 1] y ∈ A := Nat.find_spec hex_r
    have hr_min : ∀ i < r, e^[i + 1] y ∉ A := fun i hi => Nat.find_min hex_r hi
    have hjlt : j < r + 1 := by
      by_contra hge
      push Not at hge
      set t := j - (r + 1)
      have htlt : t < j := by omega
      have htj : t + (r + 1) = j := by omega
      have htx : e.symm^[t] x = e^[r + 1] y := by
        rw [← hyx, ← htj, Function.iterate_add_apply, hli.iterate t]
      exact hj_min t htlt (htx ▸ hr_mem)
    have hy_ret : y ∈ firstReturnSet e A (r + 1) := by
      refine ⟨⟨hj_mem, ?_⟩, hr_mem⟩
      simp only [mem_iInter, Finset.mem_Ico, mem_preimage, mem_compl_iff]
      intro i ⟨hi1, hir⟩
      have hi' : i - 1 + 1 = i := by omega
      rw [← hi']
      exact hr_min (i - 1) (by omega)
    refine mem_iUnion.mpr ⟨r + 1, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_range.mpr hjlt,
        ?_⟩⟩⟩
    exact ⟨y, hy_ret, hyx⟩
  refine le_antisymm prob_le_one ?_
  rw [← hPF]
  exact measure_mono hsub

/-- The Rokhlin tower base of height `n` carved out from the Kakutani skyscraper over `A`. -/
def kakutaniRokhlinBase (e : X ≃ᵐ X) (A : Set X) (n : ℕ) : Set X :=
  ⋃ k : ℕ, ⋃ m ∈ Finset.range (k / n), e^[m * n] '' firstReturnSet e A k

/-- The Rokhlin tower of height `n` obtained from the Kakutani skyscraper over `A`. -/
lemma exists_rokhlinTower_from_base (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (herg : Ergodic e μ) (A : Set X) (hA : MeasurableSet A) (hpos : 0 < μ A)
    (n : ℕ) (hn : 0 < n) :
    ∃ T : RokhlinTower e n, μ (T.towerSetᶜ) ≤ (n : ℝ≥0∞) * μ A := by
  have hli : Function.LeftInverse e.symm e := e.symm_apply_apply
  have hri : Function.RightInverse e.symm e := e.apply_symm_apply
  have himg_eq : ∀ (k : ℕ) (S : Set X), e^[k] '' S = (e.symm^[k]) ⁻¹' S := by
    intro k S
    ext x
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hli.iterate k y]
      exact hy
    · intro hx
      exact ⟨e.symm^[k] x, hx, hri.iterate k x⟩
  have hmeas_img : ∀ (k : ℕ) {S : Set X}, MeasurableSet S → MeasurableSet (e^[k] '' S) := by
    intro k S hS
    rw [himg_eq]
    exact hS.preimage (e.symm.measurable.iterate k)
  have hmp_symm : MeasurePreserving e.symm μ μ := herg.toMeasurePreserving.symm e
  have hμ_img : ∀ (k : ℕ) {S : Set X}, MeasurableSet S → μ (e^[k] '' S) = μ S := by
    intro k S hS
    rw [himg_eq]
    exact (hmp_symm.iterate k).measure_preimage hS.nullMeasurableSet
  let T : RokhlinTower e n :=
    { base := kakutaniRokhlinBase e A n
      height_pos := hn
      measurableSet_base :=
        MeasurableSet.iUnion fun k =>
          Finset.measurableSet_biUnion _ fun m _ =>
            hmeas_img (m * n) (measurableSet_firstReturnSet e hA k)
      pairwiseDisjoint := by
        intro i j hij
        rw [Set.disjoint_left]
        rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hxy⟩
        simp only [kakutaniRokhlinBase, mem_iUnion, Finset.mem_range, mem_image] at hy₁ hy₂
        rcases hy₁ with ⟨k₁, m₁, hm₁, z₁, hz₁, rfl⟩
        rcases hy₂ with ⟨k₂, m₂, hm₂, z₂, hz₂, rfl⟩
        have hj₁ : i.1 + m₁ * n < k₁ := by
          have h1 : (m₁ + 1) * n ≤ k₁ :=
            le_trans (Nat.mul_le_mul_right n (Nat.succ_le_of_lt hm₁)) (Nat.div_mul_le_self k₁ n)
          linarith [i.2]
        have hj₂ : j.1 + m₂ * n < k₂ := by
          have h2 : (m₂ + 1) * n ≤ k₂ :=
            le_trans (Nat.mul_le_mul_right n (Nat.succ_le_of_lt hm₂)) (Nat.div_mul_le_self k₂ n)
          linarith [j.2]
        have hne : (k₁, i.1 + m₁ * n) ≠ (k₂, j.1 + m₂ * n) := by
          intro heq
          have hmod : (i.1 + m₁ * n) % n = (j.1 + m₂ * n) % n := by
            rw [(Prod.mk.inj heq).2]
          rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at hmod
          exact hij (Fin.ext hmod)
        have hdisj := disjoint_kakutaniLevel e A hj₁ hj₂ hne
        exact Set.disjoint_left.mp hdisj
          ⟨z₁, hz₁, by rw [Function.iterate_add_apply]⟩
          ⟨z₂, hz₂, by rw [Function.iterate_add_apply, hxy]⟩ }
  refine ⟨T, ?_⟩
  let S : Set X := ⋃ k : ℕ, ⋃ j ∈ Finset.range k, e^[j] '' firstReturnSet e A k
  have hS_meas : MeasurableSet S :=
    MeasurableSet.iUnion fun k =>
      Finset.measurableSet_biUnion _ fun j _ =>
        hmeas_img j (measurableSet_firstReturnSet e hA k)
  have hSc_zero : μ Sᶜ = 0 := by
    rw [measure_compl hS_meas (measure_ne_top μ S), measure_univ,
      measure_kakutaniSkyscraper_eq_one e μ herg A hA hpos, tsub_self]
  let R : Set X := ⋃ r : Fin n, ⋃ k : ℕ, e^[r.1 + (k / n) * n] '' firstReturnSet e A k
  have hsub : T.towerSetᶜ ⊆ Sᶜ ∪ R := by
    intro x hx
    by_cases hxS : x ∈ S
    · right
      simp only [S, mem_iUnion, Finset.mem_range, mem_image] at hxS
      rcases hxS with ⟨k, j, hj, z, hz, rfl⟩
      have hm_le : j / n ≤ k / n := Nat.div_le_div_right (le_of_lt hj)
      have hj_eq : j % n + (j / n) * n = j := by
        rw [Nat.mul_comm]
        exact Nat.mod_add_div j n
      have hm_eq : j / n = k / n := by
        by_contra hne
        have hm_lt : j / n < k / n := lt_of_le_of_ne hm_le hne
        apply hx
        refine mem_iUnion.mpr ⟨⟨j % n, Nat.mod_lt j hn⟩, ?_⟩
        refine ⟨e^[(j / n) * n] z, ?_, ?_⟩
        · simp only [T, kakutaniRokhlinBase, mem_iUnion, Finset.mem_range, mem_image]
          exact ⟨k, j / n, hm_lt, z, hz, rfl⟩
        · rw [← Function.iterate_add_apply, hj_eq]
      refine mem_iUnion.mpr ⟨⟨j % n, Nat.mod_lt j hn⟩, mem_iUnion.mpr ⟨k, z, hz, ?_⟩⟩
      rw [← hm_eq, hj_eq]
    · exact Or.inl hxS
  have hR_le : μ R ≤ (n : ℝ≥0∞) * μ A := by
    calc μ R
        ≤ ∑ r : Fin n, μ (⋃ k : ℕ, e^[r.1 + (k / n) * n] '' firstReturnSet e A k) :=
          measure_iUnion_fintype_le μ _
      _ ≤ ∑ r : Fin n, ∑' k : ℕ, μ (e^[r.1 + (k / n) * n] '' firstReturnSet e A k) :=
          Finset.sum_le_sum fun r _ => measure_iUnion_le _
      _ = ∑ _r : Fin n, ∑' k : ℕ, μ (firstReturnSet e A k) := by
          refine Finset.sum_congr rfl fun r _ => tsum_congr fun k => ?_
          exact hμ_img _ (measurableSet_firstReturnSet e hA k)
      _ = ∑ _r : Fin n, μ (⋃ k : ℕ, firstReturnSet e A k) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          exact (measure_iUnion (pairwise_disjoint_firstReturnSet e A)
            (measurableSet_firstReturnSet e hA)).symm
      _ ≤ ∑ _r : Fin n, μ A :=
          Finset.sum_le_sum fun _ _ => measure_mono (iUnion_subset (firstReturnSet_subset e A))
      _ = (n : ℝ≥0∞) * μ A := by
          simp [Finset.sum_const]
  calc μ T.towerSetᶜ
      ≤ μ (Sᶜ ∪ R) := measure_mono hsub
    _ ≤ μ Sᶜ + μ R := measure_union_le Sᶜ R
    _ = μ R := by rw [hSc_zero, zero_add]
    _ ≤ (n : ℝ≥0∞) * μ A := hR_le

/-- **Rokhlin's Lemma** (atomless ergodic version): for an ergodic invertible measure-preserving
transformation on an atomless probability space, for every height `n ≥ 1` and tolerance `ε > 0`,
there exists a Rokhlin tower of height `n` whose complement has measure less than `ε`. -/
theorem exists_rokhlinTower (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ] [NoAtoms μ]
    (herg : Ergodic e μ) (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    ∃ T : RokhlinTower e n, μ.real (T.towerSetᶜ) < ε := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hδ : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / n) :=
    ENNReal.ofReal_pos.mpr (div_pos hε hnR)
  obtain ⟨A, hA, hpos, hlt⟩ := exists_measurableSet_pos_lt μ (ENNReal.ofReal (ε / n)) hδ
  obtain ⟨T, hT⟩ := exists_rokhlinTower_from_base e μ herg A hA hpos n hn
  refine ⟨T, ?_⟩
  have h1 : μ.real T.towerSetᶜ ≤ (n : ℝ) * μ.real A := by
    rw [measureReal_def, measureReal_def]
    calc (μ T.towerSetᶜ).toReal
        ≤ ((n : ℝ≥0∞) * μ A).toReal :=
          ENNReal.toReal_mono
            (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (measure_ne_top μ A)) hT
      _ = (n : ℝ) * (μ A).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have h2 : μ.real A < ε / n := by
    rw [measureReal_def]
    calc (μ A).toReal
        < (ENNReal.ofReal (ε / n)).toReal := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
      _ = ε / n := ENNReal.toReal_ofReal (div_pos hε hnR).le
  calc μ.real T.towerSetᶜ
      ≤ (n : ℝ) * μ.real A := h1
    _ < (n : ℝ) * (ε / n) := mul_lt_mul_of_pos_left h2 hnR
    _ = ε := mul_div_cancel₀ ε hnR.ne'

/-- **Rokhlin's Lemma** (standard Borel aperiodic ergodic version): for an aperiodic ergodic
invertible measure-preserving transformation on a standard Borel probability space, for every
height `n ≥ 1` and tolerance `ε > 0`, there exists a Rokhlin tower of height `n` whose
complement has measure less than `ε`. -/
theorem exists_rokhlinTower_of_aperiodic (e : X ≃ᵐ X) (μ : Measure X)
    [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (herg : Ergodic e μ) (hap : IsAperiodic e μ) (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    ∃ T : RokhlinTower e n, μ.real (T.towerSetᶜ) < ε := by
  have : NoAtoms μ :=
    noAtoms_of_measure_singleton_eq_zero μ
      (measure_singleton_eq_zero_of_isAperiodic e μ herg.toMeasurePreserving hap)
  exact exists_rokhlinTower e μ herg n hn ε hε

end RokhlinTower

section SymbolicCoding

variable {X α : Type*} [MeasurableSpace X] [MeasurableSpace α]

/-- The length-`L` symbolic itinerary word of `x` under `e` with respect to a partition `π`. -/
def itineraryWord (e : X ≃ᵐ X) (π : X → α) (L : ℕ) (x : X) : Fin L → α :=
  fun i => π (e^[i.1] x)

/-- The cylinder set of points whose length-`L` itinerary word equals `w`. -/
def wordCylinder (e : X ≃ᵐ X) (π : X → α) (L : ℕ) (w : Fin L → α) : Set X :=
  {x : X | itineraryWord e π L x = w}

omit [MeasurableSpace α] in
lemma wordCylinder_eq_iInter (e : X ≃ᵐ X) (π : X → α) (L : ℕ) (w : Fin L → α) :
    wordCylinder e π L w = ⋂ i : Fin L, (e^[i.1]) ⁻¹' (π ⁻¹' {w i}) := by
  ext x
  simp [wordCylinder, itineraryWord, funext_iff]

lemma measurableSet_wordCylinder [MeasurableSingletonClass α]
    (e : X ≃ᵐ X) {π : X → α} (hπ : Measurable π) (L : ℕ) (w : Fin L → α) :
    MeasurableSet (wordCylinder e π L w) := by
  rw [wordCylinder_eq_iInter]
  exact MeasurableSet.iInter fun i =>
    ((measurableSet_singleton (w i)).preimage hπ).preimage (e.measurable.iterate i.1)

/-- The empirical Birkhoff frequency of occurrences of the length-`L` word `w` along the
first `N` steps of the forward orbit of `x`. -/
noncomputable def wordFreq (e : X ≃ᵐ X) (π : X → α) (L : ℕ) (w : Fin L → α)
    (N : ℕ) (x : X) : ℝ :=
  birkhoffAverage ℝ e ((wordCylinder e π L w).indicator 1) N x

/-- The combinatorial frequency of occurrences of a length-`L` subword `w` inside a length-`N`
word `u`, normalized by `N`. -/
noncomputable def subwordFreq [DecidableEq α] {N L : ℕ}
    (u : Fin N → α) (w : Fin L → α) : ℝ :=
  (((Finset.univ : Finset (Fin N)).filter fun k =>
      ∃ h : k.1 + L ≤ N, ∀ i : Fin L, u ⟨k.1 + i.1, by omega⟩ = w i).card : ℝ) / (N : ℝ)

lemma measurable_wordFreq [MeasurableSingletonClass α]
    (e : X ≃ᵐ X) {π : X → α} (hπ : Measurable π) (L : ℕ) (w : Fin L → α) (N : ℕ) :
    Measurable (wordFreq e π L w N) := by
  unfold wordFreq
  exact measurable_birkhoffAverage e.measurable
    (measurable_const.indicator (measurableSet_wordCylinder e hπ L w))

omit [MeasurableSpace α] in
lemma wordFreq_eq_card_div [DecidableEq α]
    (e : X ≃ᵐ X) (π : X → α) (L : ℕ) (w : Fin L → α) (N : ℕ) (x : X) :
    wordFreq e π L w N x =
      (((Finset.univ : Finset (Fin N)).filter fun k =>
          itineraryWord e π L (e^[k.1] x) = w).card : ℝ) / (N : ℝ) := by
  unfold wordFreq birkhoffAverage birkhoffSum
  rw [smul_eq_mul, inv_mul_eq_div, ← Fin.sum_univ_eq_sum_range]
  congr 1
  simp only [Set.indicator_apply, Pi.one_apply, wordCylinder, Set.mem_ofPred_eq, Finset.sum_boole]

omit [MeasurableSpace α] in
/-- The empirical orbit word frequency along length `N` differs from the purely combinatorial
subword frequency inside the length-`N` itinerary word by at most `L / N`. -/
lemma abs_wordFreq_sub_subwordFreq_le [DecidableEq α]
    (e : X ≃ᵐ X) (π : X → α) (L : ℕ) (w : Fin L → α) (N : ℕ) (hN : 0 < N) (x : X) :
    |wordFreq e π L w N x - subwordFreq (itineraryWord e π N x) w| ≤ (L : ℝ) / (N : ℝ) := by
  rw [wordFreq_eq_card_div, subwordFreq]
  set S₁ : Finset (Fin N) :=
    Finset.univ.filter fun k => itineraryWord e π L (e^[k.1] x) = w
  set S₂ : Finset (Fin N) :=
    Finset.univ.filter fun k =>
      ∃ h : k.1 + L ≤ N, ∀ i : Fin L, itineraryWord e π N x ⟨k.1 + i.1, by omega⟩ = w i
  have hsub : S₂ ⊆ S₁ := by
    intro k hk
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rcases hk with ⟨h, hk⟩
    ext i
    have hi := hk i
    simp only [itineraryWord] at hi ⊢
    rw [← Function.iterate_add_apply, Nat.add_comm]
    exact hi
  have hdiff_sub : S₁ \ S₂ ⊆ Finset.univ.filter (fun k : Fin N => N < k.1 + L) := by
    intro k hk
    simp only [Finset.mem_sdiff, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    by_contra hle
    push Not at hle
    apply hk.2
    refine ⟨hle, fun i => ?_⟩
    have hi := congr_fun hk.1 i
    simp only [itineraryWord] at hi ⊢
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact hi
  have hcard_tail : (Finset.univ.filter (fun k : Fin N => N < k.1 + L)).card ≤ L := by
    calc (Finset.univ.filter (fun k : Fin N => N < k.1 + L)).card
        ≤ (Finset.range L).card := by
          refine Finset.card_le_card_of_injOn (fun k : Fin N => N - 1 - k.1) ?_ ?_
          · intro k hk
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range] at hk ⊢
            have := k.isLt
            omega
          · intro k₁ _ k₂ _ heq
            dsimp only at heq
            have := k₁.isLt
            have := k₂.isLt
            ext
            omega
      _ = L := Finset.card_range L
  have hcard_eq : (S₁ \ S₂).card + S₂.card = S₁.card := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hsub]
  have hcard_diff : (S₁ \ S₂).card ≤ L := (Finset.card_le_card hdiff_sub).trans hcard_tail
  have hcard_le : S₁.card - S₂.card ≤ L := by omega
  have hS₂_le : S₂.card ≤ S₁.card := Finset.card_le_card hsub
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hS₂_le)) hNpos.le)]
  gcongr
  rw [← Nat.cast_sub hS₂_le]
  exact Nat.cast_le.mpr hcard_le

/-- For an ergodic transformation, the empirical word frequency of every finite cylinder word
converges almost surely to its measure. -/
lemma ae_tendsto_wordFreq [MeasurableSingletonClass α]
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (herg : Ergodic e μ) (π : X → α) (hπ : Measurable π) (L : ℕ) (w : Fin L → α) :
    ∀ᵐ x ∂μ, Tendsto (fun N => wordFreq e π L w N x) atTop
      (𝓝 (μ.real (wordCylinder e π L w))) :=
  herg.ae_tendsto_birkhoffAverage_indicator_prob (measurableSet_wordCylinder e hπ L w)

/-- The set of points whose empirical word frequencies for all length-`L` words are within
`ε` of the corresponding cylinder measures for all averaging lengths `N ≥ N₀`. -/
def goodWordSet (e : X ≃ᵐ X) (μ : Measure X) (π : X → α)
    (L : ℕ) (ε : ℝ) (N₀ : ℕ) : Set X :=
  {x : X | ∀ w : Fin L → α, ∀ N ≥ N₀,
    |wordFreq e π L w N x - μ.real (wordCylinder e π L w)| < ε}

lemma measurableSet_goodWordSet [Finite α] [MeasurableSingletonClass α]
    (e : X ≃ᵐ X) (μ : Measure X) (π : X → α) (hπ : Measurable π)
    (L : ℕ) (ε : ℝ) (N₀ : ℕ) :
    MeasurableSet (goodWordSet e μ π L ε N₀) := by
  have h : goodWordSet e μ π L ε N₀ =
      ⋂ w : Fin L → α, ⋂ N : ℕ, ⋂ (_ : N ≥ N₀),
        (fun x => |wordFreq e π L w N x - μ.real (wordCylinder e π L w)|) ⁻¹' Iio ε := by
    ext x
    simp [goodWordSet]
  rw [h]
  refine MeasurableSet.iInter fun w =>
    MeasurableSet.iInter fun N => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_Iio.preimage
    (continuous_abs.measurable.comp ((measurable_wordFreq e hπ L w N).sub measurable_const))

/-- Uniform Birkhoff approximation for a single word: for any `ε > 0` and `δ > 0`, there
exists `N₀` such that the set of points with `ε`-accurate frequencies for all `N ≥ N₀` has
complement of measure less than `δ`. -/
lemma exists_single_word_good_threshold [MeasurableSingletonClass α]
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (herg : Ergodic e μ) (π : X → α) (hπ : Measurable π) (L : ℕ) (w : Fin L → α)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, μ.real {x : X | ∀ N ≥ N₀,
      |wordFreq e π L w N x - μ.real (wordCylinder e π L w)| < ε}ᶜ < δ := by
  let S : ℕ → Set X := fun M =>
    {x : X | ∀ N ≥ M, |wordFreq e π L w N x - μ.real (wordCylinder e π L w)| < ε}
  have hmono : Monotone S := fun m n hmn x hx N hN => hx N (hmn.trans hN)
  have hmeas : ∀ M, MeasurableSet (S M) := fun M => by
    have heq : S M = ⋂ N : ℕ, ⋂ _ : M ≤ N,
        (fun x => |wordFreq e π L w N x - μ.real (wordCylinder e π L w)|) ⁻¹' Iio ε := by
      ext x
      simp [S]
    rw [heq]
    exact MeasurableSet.iInter fun N => MeasurableSet.iInter fun _ =>
      measurableSet_Iio.preimage
        (continuous_abs.measurable.comp ((measurable_wordFreq e hπ L w N).sub measurable_const))
  have hmem : ∀ᵐ x ∂μ, x ∈ ⋃ M, S M := by
    filter_upwards [ae_tendsto_wordFreq e μ herg π hπ L w] with x hx
    rw [Metric.tendsto_atTop] at hx
    obtain ⟨M, hM⟩ := hx ε hε
    refine mem_iUnion.mpr ⟨M, fun N hN => ?_⟩
    simpa [Real.dist_eq] using hM N hN
  have hcompl : μ (⋃ M, S M)ᶜ = 0 := ae_iff.mp hmem
  have hunion : μ (⋃ M, S M) = 1 := by
    have h := measure_add_measure_compl (MeasurableSet.iUnion hmeas) (μ := μ)
    rw [hcompl, add_zero, measure_univ] at h
    exact h
  have htend : Tendsto (fun M => μ (S M)) atTop (𝓝 1) := by
    rw [← hunion]
    exact tendsto_measure_iUnion_atTop hmono
  have htend_real : Tendsto (fun M => (μ (S M)).toReal) atTop (𝓝 1) := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp htend
  have hev : ∀ᶠ M in atTop, 1 - δ < (μ (S M)).toReal :=
    htend_real.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨N₀, hN₀⟩ := hev.exists
  refine ⟨N₀, ?_⟩
  rw [measureReal_def]
  have hadd : μ (S N₀) + μ (S N₀)ᶜ = 1 := by
    rw [measure_add_measure_compl (hmeas N₀), measure_univ]
  have hsum : (μ (S N₀)).toReal + (μ (S N₀)ᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), hadd, ENNReal.toReal_one]
  linarith

/-- **Uniform Birkhoff Frequency Theorem for Finite Cylinders**: for any finite alphabet `α`,
word length `L`, frequency tolerance `ε > 0`, and exceptional-set tolerance `δ > 0`, there
exists a threshold `N₀ ≥ 1` such that `goodWordSet e μ π L ε N₀` has measure strictly
greater than `1 - δ`. -/
theorem exists_goodWordSet_measureReal_gt [Finite α] [MeasurableSingletonClass α]
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (herg : Ergodic e μ) (π : X → α) (hπ : Measurable π)
    (L : ℕ) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ 1 - δ < μ.real (goodWordSet e μ π L ε N₀) := by
  let : Fintype α := Fintype.ofFinite α
  have hc : (0 : ℝ) < (Fintype.card (Fin L → α) : ℝ) + 1 := by positivity
  have hδ' : 0 < δ / ((Fintype.card (Fin L → α) : ℝ) + 1) := div_pos hδ hc
  choose M hM using fun w : Fin L → α =>
    exists_single_word_good_threshold e μ herg π hπ L w ε
      (δ / ((Fintype.card (Fin L → α) : ℝ) + 1)) hε hδ'
  refine ⟨max 1 (Finset.univ.sup M), le_max_left _ _, ?_⟩
  set N₀ := max 1 (Finset.univ.sup M)
  set B : (Fin L → α) → Set X := fun w =>
    {x : X | ∀ N ≥ M w, |wordFreq e π L w N x - μ.real (wordCylinder e π L w)| < ε}ᶜ
  have hsub : (goodWordSet e μ π L ε N₀)ᶜ ⊆ ⋃ w ∈ (Finset.univ : Finset (Fin L → α)), B w := by
    intro x hx
    simp only [mem_compl_iff, goodWordSet, mem_ofPred_eq, not_forall] at hx
    rcases hx with ⟨w, N, hN, hbad⟩
    refine mem_iUnion₂.mpr ⟨w, Finset.mem_univ w, ?_⟩
    simp only [B, mem_compl_iff, mem_ofPred_eq, not_forall]
    exact ⟨N, ((Finset.le_sup (f := M) (Finset.mem_univ w)).trans (le_max_right _ _)).trans hN,
        hbad⟩
  have hle : μ.real (goodWordSet e μ π L ε N₀)ᶜ ≤ ∑ w : Fin L → α, μ.real (B w) := by
    calc μ.real (goodWordSet e μ π L ε N₀)ᶜ
        ≤ (∑ w : Fin L → α, μ (B w)).toReal := by
          apply ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun w _ => measure_ne_top μ _)
          exact (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
      _ = ∑ w : Fin L → α, μ.real (B w) :=
          ENNReal.toReal_sum fun w _ => measure_ne_top μ _
  have hsum : ∑ w : Fin L → α, μ.real (B w) ≤
      (Fintype.card (Fin L → α) : ℝ) * (δ / ((Fintype.card (Fin L → α) : ℝ) + 1)) := by
    calc ∑ w : Fin L → α, μ.real (B w)
        ≤ ∑ _ : Fin L → α, (δ / ((Fintype.card (Fin L → α) : ℝ) + 1)) :=
          Finset.sum_le_sum fun w _ => le_of_lt (hM w)
      _ = (Fintype.card (Fin L → α) : ℝ) * (δ / ((Fintype.card (Fin L → α) : ℝ) + 1)) := by
          simp
  have hlt : (Fintype.card (Fin L → α) : ℝ) * (δ / ((Fintype.card (Fin L → α) : ℝ) + 1)) < δ := by
    rw [← mul_div_assoc, div_lt_iff₀ hc]
    nlinarith
  have hcompl : μ.real (goodWordSet e μ π L ε N₀)ᶜ = 1 - μ.real (goodWordSet e μ π L ε N₀) := by
    rw [measureReal_compl (measurableSet_goodWordSet e μ π hπ L ε N₀)]
    simp [measureReal_def]
  linarith

end SymbolicCoding

section UniformRokhlinTowers

variable {X α : Type*} [MeasurableSpace X] [MeasurableSpace α]

/-- Given a Rokhlin tower `T` of height `n` and a measurable set `G`, there exists a level
shift `r < n` such that restricting the shifted base to `G` loses at most `μ.real Gᶜ` in
total tower measure. -/
lemma exists_shift_restrictBase_towerSet_compl_le
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ) {n : ℕ} (T : RokhlinTower e n)
    (G : Set X) (hG : MeasurableSet G) :
    ∃ r : Fin n,
      μ.real (((T.shift r.1).restrictBase G hG).towerSetᶜ) ≤
        μ.real (T.towerSetᶜ) + μ.real (Gᶜ) := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)))
      (fun k : Fin n => (e^[k.1] '' T.base) ∩ Gᶜ) := by
    intro i _ j _ hij
    exact (T.pairwiseDisjoint hij).mono inter_subset_left inter_subset_left
  have hmeas : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      MeasurableSet ((e^[k.1] '' T.base) ∩ Gᶜ) :=
    fun k _ => (T.measurableSet_level k.1).inter hG.compl
  have hunion : (⋃ k ∈ (Finset.univ : Finset (Fin n)), (e^[k.1] '' T.base) ∩ Gᶜ) =
      T.towerSet ∩ Gᶜ := by
    ext x
    simp [RokhlinTower.towerSet]
  have hsum_le : ∑ k : Fin n, μ.real ((e^[k.1] '' T.base) ∩ Gᶜ) ≤ μ.real Gᶜ := by
    rw [← measureReal_biUnion_finset hdisj hmeas, hunion]
    exact measureReal_mono inter_subset_right
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, T.height_pos⟩, Finset.mem_univ _⟩
  obtain ⟨r, -, hr⟩ := Finset.exists_min_image Finset.univ
    (fun k : Fin n => μ.real ((e^[k.1] '' T.base) ∩ Gᶜ)) hne
  have hnr_le : (n : ℝ) * μ.real ((e^[r.1] '' T.base) ∩ Gᶜ) ≤ μ.real Gᶜ := by
    calc
      (n : ℝ) * μ.real ((e^[r.1] '' T.base) ∩ Gᶜ)
        = ∑ _k : Fin n, μ.real ((e^[r.1] '' T.base) ∩ Gᶜ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k : Fin n, μ.real ((e^[k.1] '' T.base) ∩ Gᶜ) :=
            Finset.sum_le_sum fun k _ => hr k (Finset.mem_univ k)
      _ ≤ μ.real Gᶜ := hsum_le
  have hbase_eq : μ.real (e^[r.1] '' T.base) = μ.real T.base := by
    have hpre : (e^[r.1]) ⁻¹' (e^[r.1] '' T.base) = T.base :=
      (e.bijective.injective.iterate r.1).preimage_image T.base
    have hμ : μ (e^[r.1] '' T.base) = μ T.base := by
      calc μ (e^[r.1] '' T.base)
          = μ ((e^[r.1]) ⁻¹' (e^[r.1] '' T.base)) :=
            ((hmp.iterate r.1).measure_preimage
              (T.measurableSet_level r.1).nullMeasurableSet).symm
        _ = μ T.base := by rw [hpre]
    simp [Measure.real, hμ]
  have hsplit : μ.real (e^[r.1] '' T.base) =
      μ.real ((e^[r.1] '' T.base) ∩ G) + μ.real ((e^[r.1] '' T.base) ∩ Gᶜ) := by
    have hdisjG : Disjoint ((e^[r.1] '' T.base) ∩ G) ((e^[r.1] '' T.base) ∩ Gᶜ) :=
      disjoint_compl_right.mono inter_subset_right inter_subset_right
    rw [← measureReal_union hdisjG ((T.measurableSet_level r.1).inter hG.compl),
      inter_union_compl]
  have hmul : (n : ℝ) * μ.real T.base =
      (n : ℝ) * μ.real ((e^[r.1] '' T.base) ∩ G) +
      (n : ℝ) * μ.real ((e^[r.1] '' T.base) ∩ Gᶜ) := by
    rw [← hbase_eq, hsplit, mul_add]
  refine ⟨r, ?_⟩
  have hc1 : μ.real (((T.shift r.1).restrictBase G hG).towerSetᶜ) =
      μ.real (univ : Set X) - (n : ℝ) * μ.real ((e^[r.1] '' T.base) ∩ G) := by
    rw [measureReal_compl (((T.shift r.1).restrictBase G hG).measurableSet_towerSet),
      RokhlinTower.measureReal_towerSet _ μ hmp]
    rfl
  have hc2 : μ.real (T.towerSetᶜ) = μ.real (univ : Set X) - (n : ℝ) * μ.real T.base := by
    rw [measureReal_compl T.measurableSet_towerSet, T.measureReal_towerSet μ hmp]
  linarith

/-- **Uniform Birkhoff Frequency Rokhlin Tower Theorem**: for an aperiodic ergodic invertible
measure-preserving transformation on a standard Borel probability space and any measurable
finite-alphabet coding `π : X → α`, there exist a threshold `N₀ ≥ 1` and a Rokhlin tower `T`
of height `N ≥ max H₀ N₀` with remainder measure `< η` such that every base point `x ∈ T.base`
has `ε`-accurate empirical word frequencies for all length-`L` words and all averaging
lengths `M ≥ N₀`. -/
theorem exists_uniform_rokhlinTower [Finite α] [MeasurableSingletonClass α]
    (e : X ≃ᵐ X) (μ : Measure X) [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (herg : Ergodic e μ) (hap : IsAperiodic e μ)
    (π : X → α) (hπ : Measurable π)
    (L H₀ : ℕ) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ N₀ N : ℕ, 1 ≤ N₀ ∧ max H₀ N₀ ≤ N ∧
      ∃ T : RokhlinTower e N,
        μ.real (T.towerSetᶜ) < η ∧
        T.base ⊆ goodWordSet e μ π L ε N₀ := by
  have hη2 : 0 < η / 2 := half_pos hη
  obtain ⟨N₀, hN₀, hG_gt⟩ :=
    exists_goodWordSet_measureReal_gt e μ herg π hπ L ε (η / 2) hε hη2
  set G := goodWordSet e μ π L ε N₀
  have hG : MeasurableSet G := measurableSet_goodWordSet e μ π hπ L ε N₀
  have hGc : μ.real Gᶜ < η / 2 := by
    have hsum : μ.real G + μ.real Gᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hG.compl, union_compl_self]
      simp [Measure.real]
    linarith
  set N := max H₀ N₀
  have hN : 0 < N := by omega
  obtain ⟨T, hT⟩ := exists_rokhlinTower_of_aperiodic e μ herg hap N hN (η / 2) hη2
  obtain ⟨r, hr⟩ :=
    exists_shift_restrictBase_towerSet_compl_le e μ herg.toMeasurePreserving T G hG
  refine ⟨N₀, N, hN₀, le_rfl, (T.shift r.1).restrictBase G hG, ?_, inter_subset_right⟩
  linarith

/-- **Uniform Subword Frequency Rokhlin Tower Theorem**: for an aperiodic ergodic invertible
measure-preserving transformation on a standard Borel probability space and any measurable
finite-alphabet coding `π : X → α`, for every word length `L`, minimum height `H₀`, frequency
tolerance `ε > 0`, and remainder tolerance `η > 0`, there exists a Rokhlin tower `T` of
height `N ≥ max H₀ 1` with remainder measure `< η` such that every length-`N` column word
occurring on the base `T.base` has combinatorial subword frequency within `ε` of the cylinder
measure for every length-`L` word `w : Fin L → α`. -/
theorem exists_rokhlinTower_uniform_subwordFreq [Finite α] [DecidableEq α]
    [MeasurableSingletonClass α]
    (e : X ≃ᵐ X) (μ : Measure X) [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (herg : Ergodic e μ) (hap : IsAperiodic e μ)
    (π : X → α) (hπ : Measurable π)
    (L H₀ : ℕ) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ N : ℕ, max H₀ 1 ≤ N ∧
      ∃ T : RokhlinTower e N,
        μ.real (T.towerSetᶜ) < η ∧
        ∀ x ∈ T.base, ∀ w : Fin L → α,
          |subwordFreq (itineraryWord e π N x) w - μ.real (wordCylinder e π L w)| < ε := by
  have hε2 : 0 < ε / 2 := half_pos hε
  let H₁ : ℕ := max H₀ (Nat.ceil (2 * (L : ℝ) / ε) + 1)
  obtain ⟨N₀, N, hN₀, hN_ge, T, hT_meas, hT_base⟩ :=
    exists_uniform_rokhlinTower e μ herg hap π hπ L H₁ (ε / 2) η hε2 hη
  refine ⟨N, by omega, T, hT_meas, ?_⟩
  intro x hx w
  have hN_pos : 0 < N := by omega
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have h1 : |wordFreq e π L w N x - μ.real (wordCylinder e π L w)| < ε / 2 :=
    hT_base hx w N (by omega)
  have h2 : |wordFreq e π L w N x - subwordFreq (itineraryWord e π N x) w| ≤ (L : ℝ) / (N : ℝ) :=
    abs_wordFreq_sub_subwordFreq_le e π L w N hN_pos x
  have h3 : (L : ℝ) / (N : ℝ) ≤ ε / 2 := by
    have hceil : 2 * (L : ℝ) / ε ≤ (N : ℝ) := by
      have hle : Nat.ceil (2 * (L : ℝ) / ε) ≤ N := by omega
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hle)
    rw [div_le_iff₀ hε] at hceil
    rw [div_le_div_iff₀ hN_real_pos zero_lt_two]
    linarith
  calc
    |subwordFreq (itineraryWord e π N x) w - μ.real (wordCylinder e π L w)|
        = |(subwordFreq (itineraryWord e π N x) w - wordFreq e π L w N x) +
            (wordFreq e π L w N x - μ.real (wordCylinder e π L w))| := by ring_nf
    _ ≤ |subwordFreq (itineraryWord e π N x) w - wordFreq e π L w N x| +
          |wordFreq e π L w N x - μ.real (wordCylinder e π L w)| := abs_add_le _ _
    _ = |wordFreq e π L w N x - subwordFreq (itineraryWord e π N x) w| +
          |wordFreq e π L w N x - μ.real (wordCylinder e π L w)| := by rw [abs_sub_comm]
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

end UniformRokhlinTowers

end PaperLib.Dynamics.Ergodic.JewettKriegerFdn.RokhlinTowerUniformPartitions
