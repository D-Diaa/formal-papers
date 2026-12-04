module

public import PaperLib.Probability.Concentration.SlicePoincare
public import PaperLib.Probability.Coupling.PathCoupling
public import PaperLib.Probability.MarkovChain.LazyKernel
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Data.Finset.SymmDiff
import TauCeti.Probability.MarkovChain.Equilibrium

/-!
# Down-Up Markov Walk on Fixed-Size Subset Slices

This module develops fixed-size subset slices `ProbabilityTheory.SliceSubset`, the slice Hamming
distance `ProbabilityTheory.sliceHammingDist`, geodesic Hamming chains, equivalences with the
Bernoulli slice `ProbabilityTheory.bernoulliSlice` (alongside bounded-weight and negated slices),
and the general down-up Markov kernel `ProbabilityTheory.downUpKernel` weighted by an arbitrary
finite measure `π`.

Given a finite universe `U`, cardinality `k ≥ 1`, and a finite measure `π` on `SliceSubset U k`,
the down-up walk moves from `S` (when `π {S} > 0`) by choosing a uniformly random `(k - 1)`-subset
`T ⊂ S` (`downNeighbors S`) and then sampling a `k`-subset `S' ⊇ T` (`upNeighbors T.1`) with
probability proportional to `π {S'}` (staying at `S` with probability `1` if `π {S} = 0`). The
resulting kernel `downUpKernel` is always aperiodic and satisfies detailed balance
(`IsReversible`) and stationarity (`Invariant`) with respect to `π`. When `π` has full support,
`downUpKernel` is irreducible and converges in total variation to `π`.

## Main declarations

* `ProbabilityTheory.SliceSubset`, `ProbabilityTheory.sliceSubsetEquivPowersetCard`,
  `ProbabilityTheory.card_sliceSubset`, `ProbabilityTheory.nonempty_sliceSubset_iff`,
  `ProbabilityTheory.nonempty_sliceSubset_of_le`: fixed-size subset slice carrier and cardinality.
* `ProbabilityTheory.sliceHammingDist`, `ProbabilityTheory.sliceHammingDist_self`,
  `ProbabilityTheory.sliceHammingDist_comm`, `ProbabilityTheory.sliceHammingDist_eq_zero_iff`,
  `ProbabilityTheory.sliceHammingDist_triangle`,
  `ProbabilityTheory.sliceHammingDist_eq_half_symmDiff`,
  `ProbabilityTheory.sliceHammingDist_le_k`,
  `ProbabilityTheory.exists_sliceHammingDist_geodesic_chain`: slice Hamming metric and geodesic
  step-1 chains.
* `ProbabilityTheory.sliceSubsetEquivBernoulliSlice`, `ProbabilityTheory.boundedBernoulliSlice`,
  `ProbabilityTheory.negBernoulliSlice`, `ProbabilityTheory.boundedBernoulliSliceEquivNeg`,
  `ProbabilityTheory.card_boundedBernoulliSlice_eq_neg`: Bernoulli-slice bijection and bounded /
  negated slice duality.
* `ProbabilityTheory.downNeighbors`, `ProbabilityTheory.upNeighbors`,
  `ProbabilityTheory.downUpWeight`, `ProbabilityTheory.downUpPMF`,
  `ProbabilityTheory.downUpKernel`, `ProbabilityTheory.isMarkovKernel_downUpKernel`,
  `ProbabilityTheory.downUpKernel_apply_singleton`,
  `ProbabilityTheory.downUpKernel_apply_singleton_of_hamming_one`,
  `ProbabilityTheory.downUpKernel_apply_singleton_pos_of_pos`,
  `ProbabilityTheory.downUpKernel_apply_singleton_eq_zero_of_two_le_sliceHammingDist`,
  `ProbabilityTheory.downUpKernel_isReversible`, `ProbabilityTheory.downUpKernel_invariant`,
  `ProbabilityTheory.isAperiodic_downUpKernel`,
  `ProbabilityTheory.isIrreducible_count_downUpKernel_of_pos`,
  `ProbabilityTheory.tendsto_tvDist_pow_comp_downUpKernel_of_pos`: down-up Markov kernel,
  transition formulas, detailed balance, invariance, aperiodicity, and convergence.
* `ProbabilityTheory.bernoulliSliceDownUpKernel`,
  `ProbabilityTheory.bernoulliSliceDownUpKernel_isReversible`,
  `ProbabilityTheory.bernoulliSliceDownUpKernel_invariant`,
  `ProbabilityTheory.bernoulliSliceDownUpKernel_isAperiodic`: induced down-up walk on
  `{x // x ∈ bernoulliSlice d k}`.
* `ProbabilityTheory.fin4Slice2Weight`, `ProbabilityTheory.fin4Slice2PMF`,
  `ProbabilityTheory.fin4Slice2Measure`, `ProbabilityTheory.fin4Slice2_downUpKernel_witness`:
  non-uniform `Fin 4`, `k = 2` witness verifying reversibility, invariance, positive Hamming-1
  edges, and zero Hamming-2 transitions.
-/

public section

noncomputable section

open Filter Finset MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory Topology symmDiff

namespace ProbabilityTheory

/-! ### 1. Fixed-Size and Bounded-Size Subset Carriers and Hypercube Slices -/

section SliceSubsetCarriers

/-- The slice of `k`-element subsets of a universe `U`. -/
abbrev SliceSubset (U : Type*) (k : ℕ) :=
  {S : Finset U // S.card = k}

/-- Extensionality for `ProbabilityTheory.SliceSubset`. -/
theorem sliceSubset_ext {U : Type*} {k : ℕ} {S T : SliceSubset U k} (h : S.1 = T.1) : S = T :=
  Subtype.ext h

/-- Explicit bijection between `SliceSubset U k` and `Finset.univ.powersetCard k`. -/
def sliceSubsetEquivPowersetCard (U : Type*) [Fintype U] (k : ℕ) :
    SliceSubset U k ≃
      {A : Finset U // A ∈ (Finset.univ : Finset U).powersetCard k} where
  toFun S := ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
  invFun A := ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `ProbabilityTheory.sliceSubsetEquivPowersetCard`. -/
theorem sliceSubsetEquivPowersetCard_def (U : Type*) [Fintype U] (k : ℕ) :
    sliceSubsetEquivPowersetCard U k =
      ⟨fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩,
       fun A ↦ ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩ := (rfl)

/-- Forward evaluation of `ProbabilityTheory.sliceSubsetEquivPowersetCard`. -/
@[simp, grind =]
theorem sliceSubsetEquivPowersetCard_apply {U : Type*} [Fintype U] {k : ℕ}
    (S : SliceSubset U k) : (sliceSubsetEquivPowersetCard U k S).1 = S.1 := (rfl)

/-- Inverse evaluation of `ProbabilityTheory.sliceSubsetEquivPowersetCard`. -/
@[simp, grind =]
theorem sliceSubsetEquivPowersetCard_symm_apply {U : Type*} [Fintype U] {k : ℕ}
    (A : {A : Finset U // A ∈ (Finset.univ : Finset U).powersetCard k}) :
    ((sliceSubsetEquivPowersetCard U k).symm A).1 = A.1 := (rfl)

/-- The cardinality of `SliceSubset U k` is `Nat.choose (Fintype.card U) k`. -/
theorem card_sliceSubset (U : Type*) [Fintype U] (k : ℕ) :
    Fintype.card (SliceSubset U k) = Nat.choose (Fintype.card U) k :=
  Fintype.card_finset_len k

/-- `SliceSubset U k` is nonempty if and only if `k ≤ Fintype.card U`. -/
theorem nonempty_sliceSubset_iff {U : Type*} [Fintype U] {k : ℕ} :
    Nonempty (SliceSubset U k) ↔ k ≤ Fintype.card U := by
  rw [← Fintype.card_pos_iff, card_sliceSubset]
  exact ⟨fun h ↦ not_lt.mp fun hlt ↦ by rw [Nat.choose_eq_zero_of_lt hlt] at h; omega,
    Nat.choose_pos⟩

/-- Whenever `k ≤ Fintype.card U`, the slice `SliceSubset U k` is nonempty. -/
theorem nonempty_sliceSubset_of_le {U : Type*} [Fintype U] {k : ℕ} (hk : k ≤ Fintype.card U) :
    Nonempty (SliceSubset U k) :=
  nonempty_sliceSubset_iff.mpr hk

end SliceSubsetCarriers

section SliceHamming

/-- Slice Hamming distance `|(S \ T)|` between two `k`-element subsets `S, T : SliceSubset U k`,
equal to half the cardinality of their symmetric difference. -/
def sliceHammingDist {U : Type*} [DecidableEq U] {k : ℕ} (S T : SliceSubset U k) : ℕ :=
  (S.1 \ T.1).card

/-- Definitional unfolding of `ProbabilityTheory.sliceHammingDist`. -/
theorem sliceHammingDist_def {U : Type*} [DecidableEq U] {k : ℕ} :
    (sliceHammingDist (U := U) (k := k)) = fun S T ↦ (S.1 \ T.1).card := (rfl)

/-- Pointwise formula for `ProbabilityTheory.sliceHammingDist`. -/
theorem sliceHammingDist_apply {U : Type*} [DecidableEq U] {k : ℕ} (S T : SliceSubset U k) :
    sliceHammingDist S T = (S.1 \ T.1).card := (rfl)

/-- The slice Hamming distance from a subset to itself is zero. -/
@[simp, grind =]
theorem sliceHammingDist_self {U : Type*} [DecidableEq U] {k : ℕ} (S : SliceSubset U k) :
    sliceHammingDist S S = 0 := by
  simp [sliceHammingDist_apply]

/-- Decomposition of the slice size `k` into slice Hamming distance and intersection size. -/
theorem sliceHammingDist_add_card_inter {U : Type*} [DecidableEq U] {k : ℕ}
    (S T : SliceSubset U k) :
    sliceHammingDist S T + (S.1 ∩ T.1).card = k := by
  rw [sliceHammingDist_apply, Finset.card_sdiff_add_card_inter, S.2]

/-- Symmetry of `ProbabilityTheory.sliceHammingDist` on fixed-size subsets. -/
theorem sliceHammingDist_comm {U : Type*} [DecidableEq U] {k : ℕ} (S T : SliceSubset U k) :
    sliceHammingDist S T = sliceHammingDist T S := by
  have h1 := sliceHammingDist_add_card_inter S T
  have h2 := sliceHammingDist_add_card_inter T S
  rw [Finset.inter_comm] at h2
  omega

/-- Two elements of `SliceSubset U k` have slice Hamming distance zero iff they are equal. -/
@[simp, grind =]
theorem sliceHammingDist_eq_zero_iff {U : Type*} [DecidableEq U] {k : ℕ}
    {S T : SliceSubset U k} : sliceHammingDist S T = 0 ↔ S = T := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ sliceHammingDist_self S⟩
  rw [sliceHammingDist_apply, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h
  exact Subtype.ext (Finset.eq_of_subset_of_card_le h (by rw [S.2, T.2]))

/-- Triangle inequality for `ProbabilityTheory.sliceHammingDist`. -/
theorem sliceHammingDist_triangle {U : Type*} [DecidableEq U] {k : ℕ}
    (S R T : SliceSubset U k) :
    sliceHammingDist S T ≤ sliceHammingDist S R + sliceHammingDist R T := by
  simp only [sliceHammingDist_apply]
  have hsub : S.1 \ T.1 ⊆ (S.1 \ R.1) ∪ (R.1 \ T.1) := fun x hx ↦ by
    simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
    by_cases hxR : x ∈ R.1
    · exact Or.inr ⟨hxR, hx.2⟩
    · exact Or.inl ⟨hx.1, hxR⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Twice the slice Hamming distance equals the cardinality of the symmetric difference. -/
theorem sliceHammingDist_eq_half_symmDiff {U : Type*} [DecidableEq U] {k : ℕ}
    (S T : SliceSubset U k) :
    2 * sliceHammingDist S T = (S.1 ∆ T.1).card := by
  have hdisj : Disjoint (S.1 \ T.1) (T.1 \ S.1) := Finset.disjoint_left.mpr fun x h1 h2 ↦
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj, ← sliceHammingDist_apply,
    ← sliceHammingDist_apply, sliceHammingDist_comm T S, two_mul]

/-- The slice Hamming distance on `SliceSubset U k` is bounded above by `k`. -/
theorem sliceHammingDist_le_k {U : Type*} [DecidableEq U] {k : ℕ} (S T : SliceSubset U k) :
    sliceHammingDist S T ≤ k := by
  have := sliceHammingDist_add_card_inter S T
  omega

/-- If `sliceHammingDist S T = 1`, then `S.1 ∩ T.1` has cardinality `k - 1`. -/
theorem card_inter_eq_sub_one_of_sliceHammingDist_eq_one {U : Type*} [DecidableEq U] {k : ℕ}
    {S T : SliceSubset U k} (h : sliceHammingDist S T = 1) : (S.1 ∩ T.1).card = k - 1 := by
  have hadd := sliceHammingDist_add_card_inter S T
  omega

private lemma exists_sliceHammingDist_geodesic_chain_aux {U : Type*} [DecidableEq U] {k : ℕ} :
    ∀ (m : ℕ) (S T : SliceSubset U k), sliceHammingDist S T = m →
      ∃ z : Fin (m + 1) → SliceSubset U k,
        z 0 = S ∧ z (Fin.last m) = T ∧
          ∀ i : Fin m, sliceHammingDist (z i.castSucc) (z i.succ) = 1
  | 0, S, T, h => by
    have hST : S = T := sliceHammingDist_eq_zero_iff.mp h
    exact ⟨fun _ ↦ S, rfl, hST, fun i ↦ Fin.elim0 i⟩
  | m + 1, S, T, h => by
    have hne1 : (S.1 \ T.1).Nonempty := Finset.card_pos.mp (by
      rw [← sliceHammingDist_apply, h]; omega)
    have hne2 : (T.1 \ S.1).Nonempty := Finset.card_pos.mp (by
      rw [← sliceHammingDist_apply, sliceHammingDist_comm, h]; omega)
    obtain ⟨u, hu⟩ := hne1
    obtain ⟨v, hv⟩ := hne2
    obtain ⟨huS, huT⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨hvT, hvS⟩ := Finset.mem_sdiff.mp hv
    have hv_not_erase : v ∉ S.1.erase u := fun hmem ↦ hvS (Finset.mem_of_mem_erase hmem)
    have hk_pos : 1 ≤ k := S.2 ▸ Finset.card_pos.mpr ⟨u, huS⟩
    let S₁ : SliceSubset U k := ⟨insert v (S.1.erase u), by
      rw [Finset.card_insert_of_notMem hv_not_erase, Finset.card_erase_of_mem huS, S.2]
      omega⟩
    have hSS₁ : sliceHammingDist S S₁ = 1 := by
      have hsdiff : S.1 \ S₁.1 = {u} := by
        ext x
        simp only [S₁, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hxS, hnot⟩
          by_contra hxu
          exact hnot (Or.inr ⟨hxu, hxS⟩)
        · rintro rfl
          refine ⟨huS, ?_⟩
          rintro (rfl | ⟨hneq, _⟩)
          · exact hvS huS
          · exact hneq rfl
      rw [sliceHammingDist_apply, hsdiff, Finset.card_singleton]
    have hS₁T : sliceHammingDist S₁ T = m := by
      have hsdiff : S₁.1 \ T.1 = (S.1 \ T.1).erase u := by
        ext x
        simp only [S₁, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hxu, hxS⟩, hxT⟩
          · exact absurd hvT hxT
          · exact ⟨hxu, hxS, hxT⟩
        · rintro ⟨hxu, hxS, hxT⟩
          exact ⟨Or.inr ⟨hxu, hxS⟩, hxT⟩
      rw [sliceHammingDist_apply, hsdiff, Finset.card_erase_of_mem hu,
        ← sliceHammingDist_apply, h]
      omega
    obtain ⟨z', hz0, hzlast, hstep⟩ := exists_sliceHammingDist_geodesic_chain_aux m S₁ T hS₁T
    refine ⟨Fin.cons S z', rfl, ?_, fun i ↦ ?_⟩
    · simpa [Fin.cons_last] using hzlast
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa [Fin.castSucc_zero, Fin.succ_zero_eq_one, hz0] using hSS₁
      · simpa [Fin.castSucc_succ] using hstep j

/-- Every pair `S, T : SliceSubset U k` is joined by a sequence of length `sliceHammingDist S T`
in which consecutive elements have slice Hamming distance `1`. -/
theorem exists_sliceHammingDist_geodesic_chain {U : Type*} [DecidableEq U] {k : ℕ}
    (S T : SliceSubset U k) :
    ∃ z : Fin (sliceHammingDist S T + 1) → SliceSubset U k,
      z 0 = S ∧ z (Fin.last (sliceHammingDist S T)) = T ∧
        ∀ i : Fin (sliceHammingDist S T), sliceHammingDist (z i.castSucc) (z i.succ) = 1 :=
  exists_sliceHammingDist_geodesic_chain_aux (sliceHammingDist S T) S T rfl

end SliceHamming

section BernoulliSlices

/-- Explicit bijection between `SliceSubset (Fin d) k` and the Bernoulli slice
`{x : Fin d → Bool // x ∈ bernoulliSlice d k}`. -/
def sliceSubsetEquivBernoulliSlice (d k : ℕ) :
    SliceSubset (Fin d) k ≃ {x : Fin d → Bool // x ∈ bernoulliSlice d k} :=
  (sliceSubsetEquivPowersetCard (Fin d) k).trans (bernoulliSliceEquivPowersetCard d k).symm

/-- Definitional unfolding of `ProbabilityTheory.sliceSubsetEquivBernoulliSlice`. -/
theorem sliceSubsetEquivBernoulliSlice_def (d k : ℕ) :
    sliceSubsetEquivBernoulliSlice d k =
      (sliceSubsetEquivPowersetCard (Fin d) k).trans (bernoulliSliceEquivPowersetCard d k).symm :=
  (rfl)

/-- Forward evaluation of `ProbabilityTheory.sliceSubsetEquivBernoulliSlice`. -/
@[simp, grind =]
theorem sliceSubsetEquivBernoulliSlice_apply {d k : ℕ} (S : SliceSubset (Fin d) k) :
    (sliceSubsetEquivBernoulliSlice d k S).1 = finsetToBool S.1 := by
  simp [sliceSubsetEquivBernoulliSlice_def]

/-- Inverse evaluation of `ProbabilityTheory.sliceSubsetEquivBernoulliSlice`. -/
@[simp, grind =]
theorem sliceSubsetEquivBernoulliSlice_symm_apply {d k : ℕ}
    (x : {x : Fin d → Bool // x ∈ bernoulliSlice d k}) :
    ((sliceSubsetEquivBernoulliSlice d k).symm x).1 = boolSupport x.1 := by
  simp [sliceSubsetEquivBernoulliSlice_def]

/-- Under `sliceSubsetEquivBernoulliSlice`, the number of differing Boolean coordinates equals
twice the slice Hamming distance. -/
theorem card_filter_ne_sliceSubsetEquivBernoulliSlice {d k : ℕ} (S T : SliceSubset (Fin d) k) :
    (Finset.univ.filter fun i : Fin d ↦
        (sliceSubsetEquivBernoulliSlice d k S).1 i ≠
          (sliceSubsetEquivBernoulliSlice d k T).1 i).card =
      2 * sliceHammingDist S T := by
  rw [sliceHammingDist_eq_half_symmDiff]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, sliceSubsetEquivBernoulliSlice_apply,
    finsetToBool_apply, Finset.mem_symmDiff, ne_eq]
  by_cases hiS : i ∈ S.1 <;> by_cases hiT : i ∈ T.1 <;> simp [hiS, hiT]

/-- The bounded Bernoulli slice of Boolean vectors of length `d` having at most `k` coordinates
equal to `true`. -/
def boundedBernoulliSlice (d k : ℕ) : Finset (Fin d → Bool) :=
  Finset.univ.filter fun x : Fin d → Bool ↦ (Finset.univ.filter fun i ↦ x i = true).card ≤ k

/-- Definitional unfolding of `ProbabilityTheory.boundedBernoulliSlice`. -/
theorem boundedBernoulliSlice_def (d k : ℕ) :
    boundedBernoulliSlice d k =
      Finset.univ.filter fun x : Fin d → Bool ↦
        (Finset.univ.filter fun i ↦ x i = true).card ≤ k :=
  (rfl)

/-- Membership characterization for `ProbabilityTheory.boundedBernoulliSlice`. -/
@[simp, grind =]
theorem mem_boundedBernoulliSlice {d k : ℕ} {x : Fin d → Bool} :
    x ∈ boundedBernoulliSlice d k ↔ (Finset.univ.filter fun i ↦ x i = true).card ≤ k := by
  simp [boundedBernoulliSlice]

/-- Every vector in `bernoulliSlice d k` lies in `boundedBernoulliSlice d k`. -/
theorem bernoulliSlice_subset_boundedBernoulliSlice (d k : ℕ) :
    bernoulliSlice d k ⊆ boundedBernoulliSlice d k := fun _ hx ↦
  mem_boundedBernoulliSlice.mpr (mem_bernoulliSlice.mp hx).le

/-- The negated bounded Bernoulli slice of Boolean vectors of length `d` having at most `k`
coordinates equal to `false`. -/
def negBernoulliSlice (d k : ℕ) : Finset (Fin d → Bool) :=
  Finset.univ.filter fun x : Fin d → Bool ↦ (Finset.univ.filter fun i ↦ x i = false).card ≤ k

/-- Definitional unfolding of `ProbabilityTheory.negBernoulliSlice`. -/
theorem negBernoulliSlice_def (d k : ℕ) :
    negBernoulliSlice d k =
      Finset.univ.filter fun x : Fin d → Bool ↦
        (Finset.univ.filter fun i ↦ x i = false).card ≤ k :=
  (rfl)

/-- Membership characterization for `ProbabilityTheory.negBernoulliSlice`. -/
@[simp, grind =]
theorem mem_negBernoulliSlice {d k : ℕ} {x : Fin d → Bool} :
    x ∈ negBernoulliSlice d k ↔ (Finset.univ.filter fun i ↦ x i = false).card ≤ k := by
  simp [negBernoulliSlice]

/-- Bitwise negation (`Bool.not`) bijection between `boundedBernoulliSlice d k` and
`negBernoulliSlice d k`. -/
def boundedBernoulliSliceEquivNeg (d k : ℕ) :
    {x : Fin d → Bool // x ∈ boundedBernoulliSlice d k} ≃
      {x : Fin d → Bool // x ∈ negBernoulliSlice d k} where
  toFun x := ⟨fun i ↦ !(x.1 i), by
    simpa [mem_negBernoulliSlice] using mem_boundedBernoulliSlice.mp x.2⟩
  invFun y := ⟨fun i ↦ !(y.1 i), by
    simpa [mem_boundedBernoulliSlice] using mem_negBernoulliSlice.mp y.2⟩
  left_inv x := Subtype.ext (funext fun i ↦ Bool.not_not (x.1 i))
  right_inv y := Subtype.ext (funext fun i ↦ Bool.not_not (y.1 i))

/-- Definitional unfolding of `ProbabilityTheory.boundedBernoulliSliceEquivNeg`. -/
theorem boundedBernoulliSliceEquivNeg_def (d k : ℕ) :
    boundedBernoulliSliceEquivNeg d k =
      ⟨fun x ↦ ⟨fun i ↦ !(x.1 i), by
          simpa [mem_negBernoulliSlice] using mem_boundedBernoulliSlice.mp x.2⟩,
       fun y ↦ ⟨fun i ↦ !(y.1 i), by
          simpa [mem_boundedBernoulliSlice] using mem_negBernoulliSlice.mp y.2⟩,
       fun x ↦ Subtype.ext (funext fun i ↦ Bool.not_not (x.1 i)),
       fun y ↦ Subtype.ext (funext fun i ↦ Bool.not_not (y.1 i))⟩ := (rfl)

/-- Forward evaluation of `ProbabilityTheory.boundedBernoulliSliceEquivNeg`. -/
@[simp, grind =]
theorem boundedBernoulliSliceEquivNeg_apply {d k : ℕ}
    (x : {x : Fin d → Bool // x ∈ boundedBernoulliSlice d k}) :
    (boundedBernoulliSliceEquivNeg d k x).1 = fun i ↦ !(x.1 i) := (rfl)

/-- Inverse evaluation of `ProbabilityTheory.boundedBernoulliSliceEquivNeg`. -/
@[simp, grind =]
theorem boundedBernoulliSliceEquivNeg_symm_apply {d k : ℕ}
    (y : {x : Fin d → Bool // x ∈ negBernoulliSlice d k}) :
    ((boundedBernoulliSliceEquivNeg d k).symm y).1 = fun i ↦ !(y.1 i) := (rfl)

/-- `boundedBernoulliSlice d k` and `negBernoulliSlice d k` have equal cardinality via bitwise
negation. -/
theorem card_boundedBernoulliSlice_eq_neg (d k : ℕ) :
    (boundedBernoulliSlice d k).card = (negBernoulliSlice d k).card := by
  have h := Fintype.card_congr (boundedBernoulliSliceEquivNeg d k)
  simpa only [Fintype.card_coe] using h

/-- Sums over `boundedBernoulliSlice d k` transform to sums over `negBernoulliSlice d k` under
bitwise negation. -/
theorem sum_boundedBernoulliSlice_eq_neg {M : Type*} [AddCommMonoid M] (d k : ℕ)
    (f : (Fin d → Bool) → M) :
    ∑ x ∈ boundedBernoulliSlice d k, f (fun i ↦ !(x i)) = ∑ y ∈ negBernoulliSlice d k, f y := by
  refine Finset.sum_nbij (fun x i ↦ !(x i))
    (fun x hx ↦ by simpa [mem_negBernoulliSlice] using mem_boundedBernoulliSlice.mp hx)
    (fun x₁ _ x₂ _ h ↦ funext fun i ↦ by simpa using congrArg (fun g ↦ !(g i)) h)
    (fun y hy ↦ ⟨fun i ↦ !(y i),
      by simpa [mem_boundedBernoulliSlice] using mem_negBernoulliSlice.mp hy,
      funext fun i ↦ Bool.not_not (y i)⟩)
    (fun _ _ ↦ rfl)

end BernoulliSlices

/-! ### 2. Down-Up Markov Kernel on Fixed-Size Subset Slices -/

section DownUpKernelDefs

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The `(k - 1)`-element proper subsets of `S : SliceSubset U k`. -/
def downNeighbors {k : ℕ} (S : SliceSubset U k) : Finset (SliceSubset U (k - 1)) :=
  Finset.univ.filter fun T : SliceSubset U (k - 1) ↦ T.1 ⊂ S.1

/-- Definitional unfolding of `ProbabilityTheory.downNeighbors`. -/
theorem downNeighbors_def {k : ℕ} (S : SliceSubset U k) :
    downNeighbors S = Finset.univ.filter fun T : SliceSubset U (k - 1) ↦ T.1 ⊂ S.1 := (rfl)

/-- Membership characterization for `ProbabilityTheory.downNeighbors`. -/
@[simp, grind =]
theorem mem_downNeighbors {k : ℕ} {S : SliceSubset U k} {T : SliceSubset U (k - 1)} :
    T ∈ downNeighbors S ↔ T.1 ⊂ S.1 := by
  simp [downNeighbors]

/-- When `1 ≤ k`, membership in `downNeighbors S` reduces to subset inclusion `T.1 ⊆ S.1`. -/
theorem mem_downNeighbors_iff_subset {k : ℕ} (hk : 1 ≤ k) {S : SliceSubset U k}
    {T : SliceSubset U (k - 1)} :
    T ∈ downNeighbors S ↔ T.1 ⊆ S.1 := by
  rw [mem_downNeighbors, Finset.ssubset_iff_subset_ne]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun heq ↦ ?_⟩⟩
  have hcard : T.1.card = S.1.card := congrArg Finset.card heq
  rw [T.2, S.2] at hcard
  omega

/-- Every `S : SliceSubset U k` has exactly `k` down-neighbors. -/
@[simp]
theorem card_downNeighbors {k : ℕ} (S : SliceSubset U k) : (downNeighbors S).card = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hS : S.1 = ∅ := Finset.card_eq_zero.mp S.2
    have hempty : downNeighbors S = ∅ := Finset.eq_empty_of_forall_notMem fun T hT ↦ by
      rw [mem_downNeighbors, hS] at hT
      exact Finset.not_ssubset_empty T.1 hT
    simp [hempty]
  · suffices hcard : (downNeighbors S).card = S.1.card from hcard.trans S.2
    refine (Finset.card_bij
      (fun x hx ↦ (⟨S.1.erase x, by
        rw [Finset.card_erase_of_mem hx, S.2]⟩ : SliceSubset U (k - 1)))
      (fun x hx ↦ mem_downNeighbors.mpr (Finset.erase_ssubset hx))
      (fun x₁ hx₁ x₂ hx₂ heq ↦ by
        have hset : S.1.erase x₁ = S.1.erase x₂ := congrArg Subtype.val heq
        have hx₁_not : x₁ ∉ S.1.erase x₂ := hset ▸ Finset.notMem_erase x₁ S.1
        by_contra hne
        exact hx₁_not (Finset.mem_erase.mpr ⟨hne, hx₁⟩))
      (fun T hT ↦ by
        obtain ⟨hTsub, hTne⟩ := Finset.ssubset_iff_subset_ne.mp (mem_downNeighbors.mp hT)
        have hdiff : (S.1 \ T.1).Nonempty := Finset.sdiff_nonempty.mpr fun hsub ↦
          hTne (Finset.Subset.antisymm hTsub hsub)
        obtain ⟨x, hx⟩ := hdiff
        obtain ⟨hxS, hxT⟩ := Finset.mem_sdiff.mp hx
        refine ⟨x, hxS, Subtype.ext ?_⟩
        exact (Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨hTsub, hxT⟩)
          (by rw [Finset.card_erase_of_mem hxS, S.2, T.2])).symm)).symm

/-- When `1 ≤ k`, `downNeighbors S` is nonempty. -/
theorem nonempty_downNeighbors {k : ℕ} (hk : 1 ≤ k) (S : SliceSubset U k) :
    (downNeighbors S).Nonempty :=
  Finset.card_pos.mp (by rw [card_downNeighbors]; exact hk)

/-- The `k`-element supersets of `T : Finset U` inside `SliceSubset U k`. -/
def upNeighbors {k : ℕ} (T : Finset U) : Finset (SliceSubset U k) :=
  Finset.univ.filter fun S : SliceSubset U k ↦ T ⊆ S.1

/-- Definitional unfolding of `ProbabilityTheory.upNeighbors`. -/
theorem upNeighbors_def {k : ℕ} (T : Finset U) :
    (upNeighbors (k := k) T) = Finset.univ.filter fun S : SliceSubset U k ↦ T ⊆ S.1 := (rfl)

/-- Membership characterization for `ProbabilityTheory.upNeighbors`. -/
@[simp, grind =]
theorem mem_upNeighbors {k : ℕ} {T : Finset U} {S : SliceSubset U k} :
    S ∈ upNeighbors T ↔ T ⊆ S.1 := by
  simp [upNeighbors]

/-- One-step down-up transition weight from `S` to `S'` on `SliceSubset U k` weighted by `π`. -/
def downUpWeight (k : ℕ) (π : Measure (SliceSubset U k)) (S S' : SliceSubset U k) : ℝ≥0∞ :=
  if π {S} = 0 then
    if S = S' then 1 else 0
  else
    (k : ℝ≥0∞)⁻¹ *
      ∑ T ∈ downNeighbors S,
        if T.1 ⊆ S'.1 then π {S'} / ∑ S'' ∈ upNeighbors T.1, π {S''} else 0

/-- Definitional unfolding of `ProbabilityTheory.downUpWeight`. -/
theorem downUpWeight_def (k : ℕ) (π : Measure (SliceSubset U k)) :
    downUpWeight k π = fun S S' ↦
      if π {S} = 0 then
        if S = S' then 1 else 0
      else
        (k : ℝ≥0∞)⁻¹ *
          ∑ T ∈ downNeighbors S,
            if T.1 ⊆ S'.1 then π {S'} / ∑ S'' ∈ upNeighbors T.1, π {S''} else 0 := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.downUpWeight`. -/
theorem downUpWeight_apply (k : ℕ) (π : Measure (SliceSubset U k)) (S S' : SliceSubset U k) :
    downUpWeight k π S S' =
      if π {S} = 0 then
        if S = S' then 1 else 0
      else
        (k : ℝ≥0∞)⁻¹ *
          ∑ T ∈ downNeighbors S,
            if T.1 ⊆ S'.1 then π {S'} / ∑ S'' ∈ upNeighbors T.1, π {S''} else 0 := (rfl)

/-- When `π {S} = 0`, `downUpWeight k π S` places unit mass on `S`. -/
theorem downUpWeight_of_measure_singleton_eq_zero {k : ℕ} {π : Measure (SliceSubset U k)}
    {S : SliceSubset U k} (hS : π {S} = 0) (S' : SliceSubset U k) :
    downUpWeight k π S S' = if S = S' then 1 else 0 := by
  rw [downUpWeight_apply, ite_eq_left_iff.mpr fun h ↦ absurd hS h]

/-- When `0 < π {S}`, `downUpWeight k π S S'` averages the conditional up-step probabilities. -/
theorem downUpWeight_of_measure_singleton_pos {k : ℕ} {π : Measure (SliceSubset U k)}
    {S : SliceSubset U k} (hS : 0 < π {S}) (S' : SliceSubset U k) :
    downUpWeight k π S S' =
      (k : ℝ≥0∞)⁻¹ *
        ∑ T ∈ downNeighbors S,
          if T.1 ⊆ S'.1 then π {S'} / ∑ S'' ∈ upNeighbors T.1, π {S''} else 0 := by
  rw [downUpWeight_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hS.ne']

/-- When `sliceHammingDist S S' = 1` and `0 < π {S}`, there is a unique shared down-neighbor
`S ∩ S'`, giving a single-term formula for `downUpWeight k π S S'`. -/
theorem downUpWeight_of_hamming_one {k : ℕ} (hk : 1 ≤ k) {π : Measure (SliceSubset U k)}
    {S S' : SliceSubset U k} (hdist : sliceHammingDist S S' = 1) (hS : 0 < π {S}) :
    downUpWeight k π S S' =
      (k : ℝ≥0∞)⁻¹ * (π {S'} / ∑ S'' ∈ upNeighbors (S.1 ∩ S'.1), π {S''}) := by
  rw [downUpWeight_of_measure_singleton_pos hS]
  have hinter : (S.1 ∩ S'.1).card = k - 1 :=
    card_inter_eq_sub_one_of_sliceHammingDist_eq_one hdist
  let T₀ : SliceSubset U (k - 1) := ⟨S.1 ∩ S'.1, hinter⟩
  have hT₀_mem : T₀ ∈ downNeighbors S :=
    (mem_downNeighbors_iff_subset hk).mpr Finset.inter_subset_left
  have hsum : (∑ T ∈ downNeighbors S,
      if T.1 ⊆ S'.1 then π {S'} / ∑ S'' ∈ upNeighbors T.1, π {S''} else 0) =
      π {S'} / ∑ S'' ∈ upNeighbors (S.1 ∩ S'.1), π {S''} := by
    rw [Finset.sum_eq_single T₀]
    · simp [T₀]
    · intro T hT hne
      rw [ite_eq_right_iff]
      intro hsub
      exfalso
      apply hne
      apply Subtype.ext
      have hT_sub_S : T.1 ⊆ S.1 := (mem_downNeighbors_iff_subset hk).mp hT
      exact Finset.eq_of_subset_of_card_le (Finset.subset_inter hT_sub_S hsub)
        (by rw [T.2, hinter])
    · intro hnot
      exact absurd hT₀_mem hnot
  rw [hsum]

/-- Whenever `2 ≤ sliceHammingDist S S'`, the one-step down-up weight vanishes. -/
theorem downUpWeight_eq_zero_of_two_le_sliceHammingDist {k : ℕ} (π : Measure (SliceSubset U k))
    {S S' : SliceSubset U k} (hdist : 2 ≤ sliceHammingDist S S') :
    downUpWeight k π S S' = 0 := by
  by_cases hS : π {S} = 0
  · rw [downUpWeight_of_measure_singleton_eq_zero hS]
    have hne : S ≠ S' := by
      rintro rfl
      simp at hdist
    simp [hne]
  · rw [downUpWeight_of_measure_singleton_pos (pos_iff_ne_zero.mpr hS)]
    have hk : 1 ≤ k := (by omega : 2 ≤ sliceHammingDist S S').trans (sliceHammingDist_le_k S S')
      |> le_trans (by omega)
    have hsum : ∑ T ∈ downNeighbors S,
        (if T.1 ⊆ S'.1 then π {S'} / ∑ S'' ∈ upNeighbors T.1, π {S''} else 0) = 0 := by
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      rw [ite_eq_right_iff]
      intro hsub
      have hTsub : T.1 ⊆ S.1 ∩ S'.1 :=
        Finset.subset_inter ((mem_downNeighbors_iff_subset hk).mp hT) hsub
      have hcard : k - 1 ≤ (S.1 ∩ S'.1).card := T.2 ▸ Finset.card_le_card hTsub
      have hadd := sliceHammingDist_add_card_inter S S'
      omega
    rw [hsum, mul_zero]

/-- For `1 ≤ k` and a finite measure `π`, each row `downUpWeight k π S` sums to `1`. -/
theorem sum_downUpWeight_eq_one {k : ℕ} (hk : 1 ≤ k) (π : Measure (SliceSubset U k))
    [IsFiniteMeasure π] (S : SliceSubset U k) :
    ∑ S' : SliceSubset U k, downUpWeight k π S S' = 1 := by
  by_cases hS : π {S} = 0
  · simp_rw [downUpWeight_of_measure_singleton_eq_zero hS]
    simp
  · simp_rw [downUpWeight_of_measure_singleton_pos (pos_iff_ne_zero.mpr hS)]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ T ∈ downNeighbors S,
        ∑ S' : SliceSubset U k,
          (if T.1 ⊆ S'.1 then π {S'} / ∑ S'' ∈ upNeighbors T.1, π {S''} else 0) = 1 := by
      intro T hT
      let Z : ℝ≥0∞ := ∑ S'' ∈ upNeighbors T.1, π {S''}
      have hS_up : S ∈ upNeighbors T.1 :=
        mem_upNeighbors.mpr ((mem_downNeighbors_iff_subset hk).mp hT)
      have hZ_pos : 0 < Z :=
        (pos_iff_ne_zero.mpr hS).trans_le
          (Finset.single_le_sum (f := fun S'' ↦ π {S''}) (fun _ _ ↦ zero_le) hS_up)
      have hZ_top : Z ≠ ⊤ :=
        (ENNReal.sum_lt_top.mpr fun S'' _ ↦ measure_lt_top π {S''}).ne
      have hfilt : (∑ S' : SliceSubset U k,
          if T.1 ⊆ S'.1 then π {S'} / Z else 0) =
          ∑ S' ∈ upNeighbors T.1, π {S'} / Z := by
        rw [upNeighbors_def, Finset.sum_filter]
      rw [hfilt]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← div_eq_mul_inv]
      exact ENNReal.div_self hZ_pos.ne' hZ_top
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_downNeighbors, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top k)

private lemma mul_downUpWeight_symm_aux {k : ℕ} (hk : 1 ≤ k) (π : Measure (SliceSubset U k))
    (S S' : SliceSubset U k) :
    π {S} * ((k : ℝ≥0∞)⁻¹ * ∑ T ∈ downNeighbors S,
      if T.1 ⊆ S'.1 then π {S'} / ∑ S'' ∈ upNeighbors T.1, π {S''} else 0) =
      (k : ℝ≥0∞)⁻¹ * (π {S} * π {S'}) * ∑ T : SliceSubset U (k - 1),
        if T.1 ⊆ S.1 ∧ T.1 ⊆ S'.1 then (∑ S'' ∈ upNeighbors T.1, π {S''})⁻¹ else 0 := by
  rw [downNeighbors_def, Finset.sum_filter]
  have hstep : ∀ T : SliceSubset U (k - 1),
      (if T.1 ⊂ S.1 then
        (if T.1 ⊆ S'.1 then π {S'} / ∑ S'' ∈ upNeighbors T.1, π {S''} else 0) else 0) =
        π {S'} * if T.1 ⊆ S.1 ∧ T.1 ⊆ S'.1 then
          (∑ S'' ∈ upNeighbors T.1, π {S''})⁻¹ else 0 := fun T ↦ by
    have hmem : T.1 ⊂ S.1 ↔ T.1 ⊆ S.1 := by
      simpa [mem_downNeighbors] using mem_downNeighbors_iff_subset hk (S := S) (T := T)
    simp only [hmem]
    by_cases h1 : T.1 ⊆ S.1 <;> by_cases h2 : T.1 ⊆ S'.1 <;> simp [h1, h2, div_eq_mul_inv]
  simp_rw [hstep, ← Finset.mul_sum]
  ring

/-- Detailed balance identity for `downUpWeight` with respect to any finite measure `π` when
`1 ≤ k`. -/
theorem mul_downUpWeight_comm {k : ℕ} (hk : 1 ≤ k) (π : Measure (SliceSubset U k))
    (S S' : SliceSubset U k) :
    π {S} * downUpWeight k π S S' = π {S'} * downUpWeight k π S' S := by
  by_cases hS : π {S} = 0
  · by_cases hS' : π {S'} = 0
    · simp [hS, hS']
    · have hS'_pos : 0 < π {S'} := pos_iff_ne_zero.mpr hS'
      rw [hS, zero_mul, downUpWeight_of_measure_singleton_pos hS'_pos,
        Finset.sum_eq_zero (fun T _ ↦ by split_ifs <;> simp [hS]), mul_zero, mul_zero]
  · by_cases hS' : π {S'} = 0
    · have hS_pos : 0 < π {S} := pos_iff_ne_zero.mpr hS
      rw [hS', zero_mul, downUpWeight_of_measure_singleton_pos hS_pos,
        Finset.sum_eq_zero (fun T _ ↦ by split_ifs <;> simp [hS']), mul_zero, mul_zero]
    · rw [downUpWeight_of_measure_singleton_pos (pos_iff_ne_zero.mpr hS),
        downUpWeight_of_measure_singleton_pos (pos_iff_ne_zero.mpr hS'),
        mul_downUpWeight_symm_aux hk π S S', mul_downUpWeight_symm_aux hk π S' S]
      simp_rw [and_comm]
      ring

/-- Row probability mass function of the down-up walk on `SliceSubset U k` for `1 ≤ k` and a
finite measure `π`. -/
def downUpPMF {k : ℕ} (hk : 1 ≤ k) (π : Measure (SliceSubset U k)) [IsFiniteMeasure π]
    (S : SliceSubset U k) : PMF (SliceSubset U k) :=
  ⟨downUpWeight k π S, by rw [← sum_downUpWeight_eq_one hk π S]; exact hasSum_fintype _⟩

/-- Definitional unfolding of `ProbabilityTheory.downUpPMF`. -/
theorem downUpPMF_def {k : ℕ} (hk : 1 ≤ k) (π : Measure (SliceSubset U k)) [IsFiniteMeasure π]
    (S : SliceSubset U k) :
    downUpPMF hk π S =
      ⟨downUpWeight k π S, by rw [← sum_downUpWeight_eq_one hk π S]; exact hasSum_fintype _⟩ :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.downUpPMF`. -/
@[simp, grind =]
theorem downUpPMF_apply {k : ℕ} (hk : 1 ≤ k) (π : Measure (SliceSubset U k)) [IsFiniteMeasure π]
    (S S' : SliceSubset U k) :
    downUpPMF hk π S S' = downUpWeight k π S S' := (rfl)

/-- The down-up Markov transition kernel on `SliceSubset U k` weighted by a finite measure `π`. -/
def downUpKernel {k : ℕ} (hk : 1 ≤ k) (π : Measure (SliceSubset U k)) [IsFiniteMeasure π] :
    Kernel (SliceSubset U k) (SliceSubset U k) :=
  Kernel.ofPMF (downUpPMF hk π)

/-- `downUpKernel` is a Markov kernel. -/
instance isMarkovKernel_downUpKernel {k : ℕ} (hk : 1 ≤ k) (π : Measure (SliceSubset U k))
    [IsFiniteMeasure π] : IsMarkovKernel (downUpKernel hk π) := by
  dsimp only [downUpKernel]
  infer_instance

/-- Singleton transition mass of `ProbabilityTheory.downUpKernel`. -/
@[simp, grind =]
theorem downUpKernel_apply_singleton {k : ℕ} (hk : 1 ≤ k) (π : Measure (SliceSubset U k))
    [IsFiniteMeasure π] (S S' : SliceSubset U k) :
    (downUpKernel hk π S) {S'} = downUpWeight k π S S' := by
  dsimp only [downUpKernel]
  rw [Kernel.ofPMF_apply_singleton, downUpPMF_apply]

/-- Row measure evaluation of `ProbabilityTheory.downUpKernel` as a finite sum of Dirac
measures. -/
theorem downUpKernel_apply {k : ℕ} (hk : 1 ≤ k) (π : Measure (SliceSubset U k))
    [IsFiniteMeasure π] (S : SliceSubset U k) :
    downUpKernel hk π S = ∑ S' : SliceSubset U k, downUpWeight k π S S' • Measure.dirac S' := by
  refine Measure.ext_iff_singleton.mpr fun S' ↦ ?_
  rw [downUpKernel_apply_singleton]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single S']
  · simp
  · intro T _ hT
    simp [hT.symm]
  · intro hnot
    exact absurd (Finset.mem_univ S') hnot

/-- Definitional expansion of `ProbabilityTheory.downUpKernel` via `Kernel.ofFunOfCountable`. -/
theorem downUpKernel_def {k : ℕ} (hk : 1 ≤ k) (π : Measure (SliceSubset U k))
    [IsFiniteMeasure π] :
    downUpKernel hk π =
      Kernel.ofFunOfCountable fun S ↦ ∑ S', downUpWeight k π S S' • Measure.dirac S' := by
  ext S : 1
  exact downUpKernel_apply hk π S

/-- Real-valued transition probability at slice Hamming distance `1` when `0 < π {S}`. -/
theorem downUpKernel_apply_singleton_of_hamming_one {k : ℕ} (hk : 1 ≤ k)
    (π : Measure (SliceSubset U k)) [IsFiniteMeasure π] {S S' : SliceSubset U k}
    (hdist : sliceHammingDist S S' = 1) (hS : 0 < π {S}) :
    (downUpKernel hk π S).real {S'} =
      (k : ℝ)⁻¹ * (π.real {S'} / ∑ S'' ∈ upNeighbors (S.1 ∩ S'.1), π.real {S''}) := by
  rw [measureReal_def, downUpKernel_apply_singleton, downUpWeight_of_hamming_one hk hdist hS,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_div,
    ENNReal.toReal_sum (fun S'' _ ↦ measure_ne_top π {S''})]
  simp_rw [measureReal_def]

/-- Positivity of the transition probability along a slice Hamming edge when both endpoints have
positive `π`-mass. -/
theorem downUpKernel_apply_singleton_pos_of_pos {k : ℕ} (hk : 1 ≤ k)
    (π : Measure (SliceSubset U k)) [IsFiniteMeasure π] {S S' : SliceSubset U k}
    (hdist : sliceHammingDist S S' = 1) (hS : 0 < π {S}) (hS' : 0 < π {S'}) :
    0 < (downUpKernel hk π S).real {S'} := by
  rw [downUpKernel_apply_singleton_of_hamming_one hk π hdist hS]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hπS_pos : 0 < π.real {S} := ENNReal.toReal_pos hS.ne' (measure_ne_top π {S})
  have hπS'_pos : 0 < π.real {S'} := ENNReal.toReal_pos hS'.ne' (measure_ne_top π {S'})
  have hS_up : S ∈ upNeighbors (S.1 ∩ S'.1) := mem_upNeighbors.mpr Finset.inter_subset_left
  have hZ_pos : 0 < ∑ S'' ∈ upNeighbors (S.1 ∩ S'.1), π.real {S''} :=
    lt_of_lt_of_le hπS_pos
      (Finset.single_le_sum (fun _ _ ↦ measureReal_nonneg) hS_up)
  positivity

/-- Zero one-step transition probability whenever `2 ≤ sliceHammingDist S S'`. -/
theorem downUpKernel_apply_singleton_eq_zero_of_two_le_sliceHammingDist {k : ℕ} (hk : 1 ≤ k)
    (π : Measure (SliceSubset U k)) [IsFiniteMeasure π] {S S' : SliceSubset U k}
    (hdist : 2 ≤ sliceHammingDist S S') :
    (downUpKernel hk π S) {S'} = 0 := by
  rw [downUpKernel_apply_singleton, downUpWeight_eq_zero_of_two_le_sliceHammingDist π hdist]

/-- `downUpKernel hk π` is reversible (satisfies detailed balance) with respect to `π`. -/
theorem downUpKernel_isReversible {k : ℕ} (hk : 1 ≤ k) (π : Measure (SliceSubset U k))
    [IsFiniteMeasure π] : (downUpKernel hk π).IsReversible π := by
  rw [Kernel.isReversible_iff_singleton]
  intro S S'
  simp only [downUpKernel_apply_singleton]
  exact mul_downUpWeight_comm hk π S S'

/-- `downUpKernel hk π` leaves `π` invariant. -/
theorem downUpKernel_invariant {k : ℕ} (hk : 1 ≤ k) (π : Measure (SliceSubset U k))
    [IsFiniteMeasure π] : (downUpKernel hk π).Invariant π :=
  (downUpKernel_isReversible hk π).invariant

/-- Every state has positive one-step holding probability under `downUpKernel hk π`. -/
theorem downUpKernel_apply_singleton_self_pos {k : ℕ} (hk : 1 ≤ k) (π : Measure (SliceSubset U k))
    [IsFiniteMeasure π] (S : SliceSubset U k) :
    0 < (downUpKernel hk π S) {S} := by
  rw [downUpKernel_apply_singleton]
  by_cases hS : π {S} = 0
  · rw [downUpWeight_of_measure_singleton_eq_zero hS]
    simp
  · have hS_pos : 0 < π {S} := pos_iff_ne_zero.mpr hS
    rw [downUpWeight_of_measure_singleton_pos hS_pos]
    refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top k)) ?_
    obtain ⟨T, hT⟩ := nonempty_downNeighbors hk S
    have hT_sub : T.1 ⊆ S.1 := (mem_downNeighbors_iff_subset hk).mp hT
    have hS_up : S ∈ upNeighbors T.1 := mem_upNeighbors.mpr hT_sub
    have hZ_pos : 0 < ∑ S'' ∈ upNeighbors T.1, π {S''} :=
      hS_pos.trans_le
        (Finset.single_le_sum (f := fun S'' ↦ π {S''}) (fun _ _ ↦ zero_le) hS_up)
    have hZ_top : (∑ S'' ∈ upNeighbors T.1, π {S''}) ≠ ⊤ :=
      (ENNReal.sum_lt_top.mpr fun S'' _ ↦ measure_lt_top π {S''}).ne
    have hterm_pos : 0 < π {S} / ∑ S'' ∈ upNeighbors T.1, π {S''} :=
      ENNReal.div_pos hS_pos.ne' hZ_top
    have hle : π {S} / ∑ S'' ∈ upNeighbors T.1, π {S''} ≤
        ∑ T' ∈ downNeighbors S,
          if T'.1 ⊆ S.1 then π {S} / ∑ S'' ∈ upNeighbors T'.1, π {S''} else 0 := by
      have hT_term : π {S} / ∑ S'' ∈ upNeighbors T.1, π {S''} =
          if T.1 ⊆ S.1 then π {S} / ∑ S'' ∈ upNeighbors T.1, π {S''} else 0 := by
        simp [hT_sub]
      rw [hT_term]
      exact Finset.single_le_sum
        (f := fun T' : SliceSubset U (k - 1) ↦
          if T'.1 ⊆ S.1 then π {S} / ∑ S'' ∈ upNeighbors T'.1, π {S''} else 0)
        (fun _ _ ↦ zero_le) hT
    exact (hterm_pos.trans_le hle).ne'

/-- `downUpKernel hk π` is always aperiodic. -/
theorem isAperiodic_downUpKernel {k : ℕ} (hk : 1 ≤ k) (π : Measure (SliceSubset U k))
    [IsFiniteMeasure π] : (downUpKernel hk π).IsAperiodic :=
  Kernel.isAperiodic_iff.mpr fun S ↦
    Kernel.period_eq_one_of_pos_apply (downUpKernel_apply_singleton_self_pos hk π S)

/-- When `π` assigns positive mass to every `S : SliceSubset U k`, `downUpKernel hk π` is
irreducible with respect to counting measure. -/
theorem isIrreducible_count_downUpKernel_of_pos {k : ℕ} (hk : 1 ≤ k)
    (π : Measure (SliceSubset U k)) [IsFiniteMeasure π]
    (hpos : ∀ S : SliceSubset U k, 0 < π {S}) :
    Kernel.IsIrreducible Measure.count (downUpKernel hk π) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro S T
  obtain ⟨z, hz0, hzlast, hstep⟩ := exists_sliceHammingDist_geodesic_chain S T
  have hreach : ∀ (m : ℕ) (w : Fin (m + 1) → SliceSubset U k),
      (∀ i : Fin m, sliceHammingDist (w i.castSucc) (w i.succ) = 1) →
        (downUpKernel hk π).Reaches (w 0) (w (Fin.last m)) := by
    intro m
    induction m with
    | zero =>
      intro w _
      exact Kernel.Reaches.refl _
    | succ m ih =>
      intro w hw
      have hprev := ih (fun j ↦ w j.castSucc) fun j ↦ by
        rw [← Fin.succ_castSucc]
        exact hw j.castSucc
      have hlast_pos : 0 < (downUpKernel hk π (w (Fin.last m).castSucc))
          {w (Fin.last m).succ} := by
        have hr := downUpKernel_apply_singleton_pos_of_pos hk π (hw (Fin.last m))
          (hpos (w (Fin.last m).castSucc)) (hpos (w (Fin.last m).succ))
        rw [measureReal_def] at hr
        exact ENNReal.toReal_pos_iff.mp hr |>.1
      have h1 : (downUpKernel hk π).Reaches (w (Fin.last m).castSucc) (w (Fin.last m).succ) :=
        (Kernel.reaches_def _ _).mpr ⟨1, by simpa [pow_one] using hlast_pos⟩
      rw [← Fin.succ_last]
      exact hprev.trans h1
  simpa [hz0, hzlast] using hreach (sliceHammingDist S T) z hstep

/-- When `π` is a full-support probability measure on `SliceSubset U k` (`1 ≤ k`), the `n`-step
laws of `downUpKernel hk π` converge in total variation to `π` from any initial distribution. -/
theorem tendsto_tvDist_pow_comp_downUpKernel_of_pos {k : ℕ} (hk : 1 ≤ k)
    (π : Measure (SliceSubset U k)) [IsProbabilityMeasure π]
    (hpos : ∀ S : SliceSubset U k, 0 < π {S})
    (ν : Measure (SliceSubset U k)) [IsProbabilityMeasure ν] :
    Tendsto (fun n : ℕ ↦ tvDist (((downUpKernel hk π) ^ n : Kernel _ _) ∘ₘ ν) π)
      atTop (𝓝 0) := by
  have _ : Kernel.IsIrreducible Measure.count (downUpKernel hk π) :=
    isIrreducible_count_downUpKernel_of_pos hk π hpos
  exact Kernel.Invariant.tendsto_tvDist_pow_comp (downUpKernel_invariant hk π)
    (isAperiodic_downUpKernel hk π) ν

end DownUpKernelDefs

section BernoulliSliceDownUp

/-- The down-up Markov kernel transported to the Bernoulli slice
`{x : Fin d → Bool // x ∈ bernoulliSlice d k}` via `sliceSubsetEquivBernoulliSlice d k`. -/
def bernoulliSliceDownUpKernel {d k : ℕ} (hk : 1 ≤ k)
    (μ : Measure {x : Fin d → Bool // x ∈ bernoulliSlice d k}) [IsFiniteMeasure μ] :
    Kernel {x : Fin d → Bool // x ∈ bernoulliSlice d k}
      {x : Fin d → Bool // x ∈ bernoulliSlice d k} :=
  ((downUpKernel hk (μ.map (sliceSubsetEquivBernoulliSlice d k).symm)).map
    (sliceSubsetEquivBernoulliSlice d k)).comap
    (sliceSubsetEquivBernoulliSlice d k).symm (measurable_of_countable _)

/-- Definitional unfolding of `ProbabilityTheory.bernoulliSliceDownUpKernel`. -/
theorem bernoulliSliceDownUpKernel_def {d k : ℕ} (hk : 1 ≤ k)
    (μ : Measure {x : Fin d → Bool // x ∈ bernoulliSlice d k}) [IsFiniteMeasure μ] :
    bernoulliSliceDownUpKernel hk μ =
      ((downUpKernel hk (μ.map (sliceSubsetEquivBernoulliSlice d k).symm)).map
        (sliceSubsetEquivBernoulliSlice d k)).comap
        (sliceSubsetEquivBernoulliSlice d k).symm (measurable_of_countable _) := (rfl)

/-- Pointwise row evaluation of `ProbabilityTheory.bernoulliSliceDownUpKernel`. -/
theorem bernoulliSliceDownUpKernel_apply {d k : ℕ} (hk : 1 ≤ k)
    (μ : Measure {x : Fin d → Bool // x ∈ bernoulliSlice d k}) [IsFiniteMeasure μ]
    (x : {x : Fin d → Bool // x ∈ bernoulliSlice d k}) :
    bernoulliSliceDownUpKernel hk μ x =
      (downUpKernel hk (μ.map (sliceSubsetEquivBernoulliSlice d k).symm)
        ((sliceSubsetEquivBernoulliSlice d k).symm x)).map
        (sliceSubsetEquivBernoulliSlice d k) := by
  rw [bernoulliSliceDownUpKernel_def, Kernel.comap_apply,
    Kernel.map_apply _ (measurable_of_countable _)]

/-- Singleton transition mass of `ProbabilityTheory.bernoulliSliceDownUpKernel`. -/
@[simp, grind =]
theorem bernoulliSliceDownUpKernel_apply_singleton {d k : ℕ} (hk : 1 ≤ k)
    (μ : Measure {x : Fin d → Bool // x ∈ bernoulliSlice d k}) [IsFiniteMeasure μ]
    (x y : {x : Fin d → Bool // x ∈ bernoulliSlice d k}) :
    (bernoulliSliceDownUpKernel hk μ x) {y} =
      downUpWeight k (μ.map (sliceSubsetEquivBernoulliSlice d k).symm)
        ((sliceSubsetEquivBernoulliSlice d k).symm x)
        ((sliceSubsetEquivBernoulliSlice d k).symm y) := by
  let e := sliceSubsetEquivBernoulliSlice d k
  have hpre : e ⁻¹' {y} = {e.symm y} := by
    ext S
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h ▸ (e.symm_apply_apply S).symm, fun h ↦ h ▸ e.apply_symm_apply y⟩
  rw [bernoulliSliceDownUpKernel_apply,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton y), hpre,
    downUpKernel_apply_singleton]

/-- `bernoulliSliceDownUpKernel hk μ` is a Markov kernel. -/
instance isMarkovKernel_bernoulliSliceDownUpKernel {d k : ℕ} (hk : 1 ≤ k)
    (μ : Measure {x : Fin d → Bool // x ∈ bernoulliSlice d k}) [IsFiniteMeasure μ] :
    IsMarkovKernel (bernoulliSliceDownUpKernel hk μ) := by
  rw [bernoulliSliceDownUpKernel_def]
  have := Kernel.IsMarkovKernel.map
    (downUpKernel hk (μ.map (sliceSubsetEquivBernoulliSlice d k).symm))
    (measurable_of_countable (sliceSubsetEquivBernoulliSlice d k))
  exact Kernel.IsMarkovKernel.comap _ (measurable_of_countable _)

/-- `bernoulliSliceDownUpKernel hk μ` is reversible with respect to `μ`. -/
theorem bernoulliSliceDownUpKernel_isReversible {d k : ℕ} (hk : 1 ≤ k)
    (μ : Measure {x : Fin d → Bool // x ∈ bernoulliSlice d k}) [IsFiniteMeasure μ] :
    (bernoulliSliceDownUpKernel hk μ).IsReversible μ := by
  rw [Kernel.isReversible_iff_singleton]
  intro x y
  let e := sliceSubsetEquivBernoulliSlice d k
  have hpre : ∀ z, e.symm ⁻¹' {e.symm z} = {z} := fun z ↦ by
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact e.symm.injective.eq_iff
  have hμx : (μ.map e.symm) {e.symm x} = μ {x} := by
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), hpre x]
  have hμy : (μ.map e.symm) {e.symm y} = μ {y} := by
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), hpre y]
  simp only [bernoulliSliceDownUpKernel_apply_singleton]
  rw [← hμx, ← hμy]
  exact mul_downUpWeight_comm hk (μ.map e.symm) (e.symm x) (e.symm y)

/-- `bernoulliSliceDownUpKernel hk μ` leaves `μ` invariant. -/
theorem bernoulliSliceDownUpKernel_invariant {d k : ℕ} (hk : 1 ≤ k)
    (μ : Measure {x : Fin d → Bool // x ∈ bernoulliSlice d k}) [IsFiniteMeasure μ] :
    (bernoulliSliceDownUpKernel hk μ).Invariant μ :=
  (bernoulliSliceDownUpKernel_isReversible hk μ).invariant

/-- `bernoulliSliceDownUpKernel hk μ` is aperiodic. -/
theorem bernoulliSliceDownUpKernel_isAperiodic {d k : ℕ} (hk : 1 ≤ k)
    (μ : Measure {x : Fin d → Bool // x ∈ bernoulliSlice d k}) [IsFiniteMeasure μ] :
    (bernoulliSliceDownUpKernel hk μ).IsAperiodic := by
  refine Kernel.isAperiodic_iff.mpr fun x ↦ Kernel.period_eq_one_of_pos_apply ?_
  rw [bernoulliSliceDownUpKernel_apply_singleton,
    ← downUpKernel_apply_singleton hk (μ.map (sliceSubsetEquivBernoulliSlice d k).symm)]
  exact downUpKernel_apply_singleton_self_pos hk _ _

end BernoulliSliceDownUp

/-! ### 3. Non-Vacuity and Non-Uniform Witness on `SliceSubset (Fin 4) 2` -/

section NonUniformWitness

/-- Non-uniform probability weights on `SliceSubset (Fin 4) 2`: `2 / 9` on subsets containing `0`,
and `1 / 9` on subsets avoiding `0`. -/
def fin4Slice2Weight (S : SliceSubset (Fin 4) 2) : ℝ≥0∞ :=
  if (0 : Fin 4) ∈ S.1 then 2 / 9 else 1 / 9

/-- Definitional unfolding of `ProbabilityTheory.fin4Slice2Weight`. -/
theorem fin4Slice2Weight_def :
    fin4Slice2Weight = fun S : SliceSubset (Fin 4) 2 ↦
      if (0 : Fin 4) ∈ S.1 then (2 / 9 : ℝ≥0∞) else 1 / 9 := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.fin4Slice2Weight`. -/
@[simp, grind =]
theorem fin4Slice2Weight_apply (S : SliceSubset (Fin 4) 2) :
    fin4Slice2Weight S = if (0 : Fin 4) ∈ S.1 then (2 / 9 : ℝ≥0∞) else 1 / 9 := (rfl)

private lemma sum_fin4Slice2Weight : ∑ S : SliceSubset (Fin 4) 2, fin4Slice2Weight S = 1 := by
  simp_rw [fin4Slice2Weight_apply]
  have h1 : (∑ S : SliceSubset (Fin 4) 2,
      if (0 : Fin 4) ∈ S.1 then (2 / 9 : ℝ≥0∞) else 1 / 9) =
      ∑ A ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
        if (0 : Fin 4) ∈ A then (2 / 9 : ℝ≥0∞) else 1 / 9 := by
    rw [Fintype.sum_equiv (sliceSubsetEquivPowersetCard (Fin 4) 2) _
      (fun A ↦ if (0 : Fin 4) ∈ (A : Finset (Fin 4)) then (2 / 9 : ℝ≥0∞) else 1 / 9)
      (fun S ↦ by simp)]
    exact Finset.sum_coe_sort _ (fun A ↦ if (0 : Fin 4) ∈ A then (2 / 9 : ℝ≥0∞) else 1 / 9)
  rw [h1, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hc1 : ((Finset.univ : Finset (Fin 4)).powersetCard 2 |>.filter (0 ∈ ·)).card = 3 := by
    decide
  have hc2 : ((Finset.univ : Finset (Fin 4)).powersetCard 2 |>.filter (0 ∉ ·)).card = 3 := by
    decide
  have ha : ((3 : ℕ) : ℝ≥0∞) * (2 / 9) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top 3) (ENNReal.div_ne_top (by simp) (by simp))
  have hb : ((3 : ℕ) : ℝ≥0∞) * (1 / 9) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top 3) (ENNReal.div_ne_top (by simp) (by simp))
  rw [hc1, hc2, ← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨ha, hb⟩) (by simp),
    ENNReal.toReal_add ha hb, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_one]
  simp only [Nat.cast_ofNat, ENNReal.toReal_ofNat]
  norm_num

/-- Non-uniform probability mass function on `SliceSubset (Fin 4) 2`. -/
def fin4Slice2PMF : PMF (SliceSubset (Fin 4) 2) :=
  ⟨fin4Slice2Weight, by rw [← sum_fin4Slice2Weight]; exact hasSum_fintype _⟩

/-- Definitional unfolding of `ProbabilityTheory.fin4Slice2PMF`. -/
theorem fin4Slice2PMF_def :
    fin4Slice2PMF =
      ⟨fin4Slice2Weight, by rw [← sum_fin4Slice2Weight]; exact hasSum_fintype _⟩ := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.fin4Slice2PMF`. -/
@[simp, grind =]
theorem fin4Slice2PMF_apply (S : SliceSubset (Fin 4) 2) :
    fin4Slice2PMF S = fin4Slice2Weight S := (rfl)

/-- Non-uniform probability measure on `SliceSubset (Fin 4) 2`. -/
def fin4Slice2Measure : Measure (SliceSubset (Fin 4) 2) :=
  fin4Slice2PMF.toMeasure

/-- Definitional unfolding of `ProbabilityTheory.fin4Slice2Measure`. -/
theorem fin4Slice2Measure_def : fin4Slice2Measure = fin4Slice2PMF.toMeasure := (rfl)

/-- Singleton mass under `ProbabilityTheory.fin4Slice2Measure`. -/
@[simp, grind =]
theorem fin4Slice2Measure_apply_singleton (S : SliceSubset (Fin 4) 2) :
    fin4Slice2Measure {S} = fin4Slice2Weight S := by
  rw [fin4Slice2Measure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton S),
    fin4Slice2PMF_apply]

/-- `fin4Slice2Measure` is a probability measure. -/
instance isProbabilityMeasure_fin4Slice2Measure : IsProbabilityMeasure fin4Slice2Measure := by
  rw [fin4Slice2Measure_def]
  infer_instance

/-- Nontrivial non-uniform witness on `SliceSubset (Fin 4) 2`: `fin4Slice2Measure` is non-uniform,
`downUpKernel (by decide : 1 ≤ 2) fin4Slice2Measure` is Markov, reversible, invariant, aperiodic,
strictly positive along the Hamming-`1` edge `{0, 1} → {1, 2}`, and vanishes at Hamming distance
`2` between `{0, 1}` and `{2, 3}`. -/
theorem fin4Slice2_downUpKernel_witness :
    let S₀₁ : SliceSubset (Fin 4) 2 := ⟨{0, 1}, by decide⟩
    let S₁₂ : SliceSubset (Fin 4) 2 := ⟨{1, 2}, by decide⟩
    let S₂₃ : SliceSubset (Fin 4) 2 := ⟨{2, 3}, by decide⟩
    let κ := downUpKernel (by decide : 1 ≤ 2) fin4Slice2Measure
    fin4Slice2Measure {S₀₁} ≠ fin4Slice2Measure {S₂₃} ∧
      IsMarkovKernel κ ∧ κ.IsReversible fin4Slice2Measure ∧ κ.Invariant fin4Slice2Measure ∧
        κ.IsAperiodic ∧ sliceHammingDist S₀₁ S₁₂ = 1 ∧ 0 < (κ S₀₁).real {S₁₂} ∧
          sliceHammingDist S₀₁ S₂₃ = 2 ∧ (κ S₀₁) {S₂₃} = 0 := by
  intro S₀₁ S₁₂ S₂₃ κ
  have h01 : (0 : Fin 4) ∈ S₀₁.1 := by decide
  have h12 : (0 : Fin 4) ∉ S₁₂.1 := by decide
  have h23 : (0 : Fin 4) ∉ S₂₃.1 := by decide
  have hne : fin4Slice2Measure {S₀₁} ≠ fin4Slice2Measure {S₂₃} := by
    simp only [fin4Slice2Measure_apply_singleton, fin4Slice2Weight_apply, h01, h23, ↓reduceIte]
    intro h
    have hreal := congrArg ENNReal.toReal h
    norm_num at hreal
  have hdist1 : sliceHammingDist S₀₁ S₁₂ = 1 := by rw [sliceHammingDist_apply]; decide
  have hdist2 : sliceHammingDist S₀₁ S₂₃ = 2 := by rw [sliceHammingDist_apply]; decide
  have hpos01 : 0 < fin4Slice2Measure {S₀₁} := by simp [h01]
  have hpos12 : 0 < fin4Slice2Measure {S₁₂} := by simp [h12]
  exact ⟨hne, isMarkovKernel_downUpKernel _ _, downUpKernel_isReversible _ _,
    downUpKernel_invariant _ _, isAperiodic_downUpKernel _ _, hdist1,
    downUpKernel_apply_singleton_pos_of_pos _ _ hdist1 hpos01 hpos12, hdist2,
    downUpKernel_apply_singleton_eq_zero_of_two_le_sliceHammingDist _ _ (by omega)⟩

end NonUniformWitness

end ProbabilityTheory
