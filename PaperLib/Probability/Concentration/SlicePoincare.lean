module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn

import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Random-Transposition Poincaré Inequality on the Bernoulli Slice

Sharp random-transposition Poincaré inequality on the Bernoulli slice (uniform distribution on
fixed-Hamming-weight Boolean vectors / Johnson scheme $J(N, m)$), following Salez (2021):

1. **Canonical Bernoulli slice & subset bijection**: `bernoulliSlice N m`, `swapAt`, `boolSupport`,
   `finsetToBool`, and `bernoulliSliceEquivPowersetCard` with `Finset.univ.powersetCard m`.
2. **Finite-sum & measure-theoretic expectations**: `sliceMean`, `sliceVar`,
   `bernoulliSliceMeasure`, `offDiagPair`, `offDiagPairMeasure`, and exact bridges
   `sliceMean_eq_integral`, `sliceVar_eq_variance`, `integral_prod_bernoulliSlice_offDiagPair`.
3. **Johnson-scheme up–down spectral gap & Poincaré inequalities**: elementary induction on $m$
   proving $\lambda_1(L_m) = N$ and yielding `powersetCard`, finite-sum, measure-theoretic,
   product-measure random-transposition, and swap-Lipschitz variance inequalities.
4. **Sharpness & non-extremal witnesses**: exact equality on `bernoulliSlice N 1` and for
   `coordIndicator i₀` across all $m \le N$ (positive variance for $1 \le m < N$), plus a
   strict-inequality witness on `bernoulliSlice 4 2`.

## Main declarations

* `ProbabilityTheory.bernoulliSlice`, `ProbabilityTheory.swapAt`,
  `ProbabilityTheory.boolSupport`, `ProbabilityTheory.finsetToBool`,
  `ProbabilityTheory.bernoulliSliceEquivPowersetCard`
* `ProbabilityTheory.sliceMean`, `ProbabilityTheory.sliceVar`,
  `ProbabilityTheory.bernoulliSliceMeasure`, `ProbabilityTheory.offDiagPair`,
  `ProbabilityTheory.offDiagPairMeasure`, `ProbabilityTheory.sliceMean_eq_integral`,
  `ProbabilityTheory.sliceVar_eq_variance`
* `ProbabilityTheory.powersetCard_variance_le_sum_swap`,
  `ProbabilityTheory.powersetCard_variance_le_of_swap_lipschitz`,
  `ProbabilityTheory.sliceVar_le_sum_swap`, `ProbabilityTheory.sliceVar_le_sum_lt_swap`,
  `ProbabilityTheory.sliceVar_le_random_swap`, `ProbabilityTheory.variance_bernoulliSlice_le_swap`,
  `ProbabilityTheory.variance_bernoulliSlice_le_sum_lt_swap`,
  `ProbabilityTheory.variance_bernoulliSlice_le_random_swap`
* `ProbabilityTheory.sliceVar_le_of_swap_lipschitz`,
  `ProbabilityTheory.sliceVar_le_mul_sub_of_swap_lipschitz`,
  `ProbabilityTheory.variance_bernoulliSlice_le_of_swap_lipschitz`
* `ProbabilityTheory.sliceVar_one_eq_sum_swap`, `ProbabilityTheory.coordIndicator`,
  `ProbabilityTheory.sliceVar_coordIndicator`,
  `ProbabilityTheory.sliceVar_coordIndicator_eq_sum_swap`,
  `ProbabilityTheory.variance_bernoulliSlice_coordIndicator_eq_random_swap`,
  `ProbabilityTheory.exists_sliceVar_strict_lt_sum_swap`
-/

public section

open Finset MeasureTheory
open scoped BigOperators ENNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Canonical Bernoulli Slice, Coordinate Swaps, and Subset Bijection -/

section BernoulliSlice

/-- The **Bernoulli slice** $\mathcal{S}_{N, m} \subseteq \{\mathrm{false}, \mathrm{true}\}^N$ of
Boolean vectors of length `N` having exactly `m` coordinates equal to `true`. -/
def bernoulliSlice (N m : ℕ) : Finset (Fin N → Bool) :=
  Finset.univ.filter fun l : Fin N → Bool ↦ (Finset.univ.filter fun i ↦ l i = true).card = m

/-- Definitional unfolding of `ProbabilityTheory.bernoulliSlice`. -/
lemma bernoulliSlice_def (N m : ℕ) : bernoulliSlice N m =
    Finset.univ.filter fun l : Fin N → Bool ↦ (Finset.univ.filter fun i ↦ l i = true).card = m :=
  by rfl

/-- Membership characterization for `ProbabilityTheory.bernoulliSlice`. -/
@[simp, grind =] lemma mem_bernoulliSlice {N m : ℕ} {l : Fin N → Bool} :
    l ∈ bernoulliSlice N m ↔ (Finset.univ.filter fun i ↦ l i = true).card = m := by
  simp [bernoulliSlice]

/-- Transposing coordinates `i` and `j` of a Boolean vector `l : Fin N → Bool`. -/
def swapAt {N : ℕ} (i j : Fin N) (l : Fin N → Bool) : Fin N → Bool := l ∘ Equiv.swap i j

/-- Definitional unfolding of `ProbabilityTheory.swapAt`. -/
lemma swapAt_def {N : ℕ} (i j : Fin N) (l : Fin N → Bool) :
    swapAt i j l = l ∘ Equiv.swap i j := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.swapAt`. -/
@[simp, grind =] lemma swapAt_apply {N : ℕ} (i j k : Fin N) (l : Fin N → Bool) :
    swapAt i j l k = l (Equiv.swap i j k) := by rfl

/-- Swapping a coordinate with itself leaves a Boolean vector unchanged. -/
@[simp] lemma swapAt_self {N : ℕ} (i : Fin N) (l : Fin N → Bool) : swapAt i i l = l := by
  ext k; simp

/-- Coordinate transposition `swapAt i j` is symmetric in `i` and `j`. -/
lemma swapAt_comm {N : ℕ} (i j : Fin N) (l : Fin N → Bool) : swapAt i j l = swapAt j i l := by
  ext k; simp [Equiv.swap_comm]

/-- Applying `swapAt i j` twice restores the original Boolean vector. -/
@[simp] lemma swapAt_involutive {N : ℕ} (i j : Fin N) (l : Fin N → Bool) :
    swapAt i j (swapAt i j l) = l := by ext k; simp

/-- Swapping two coordinates with equal entries fixes the Boolean vector. -/
lemma swapAt_eq_self_of_eq {N : ℕ} {i j : Fin N} {l : Fin N → Bool} (h : l i = l j) :
    swapAt i j l = l := by
  ext k; rcases eq_or_ne k i with rfl | hki; · simp [h]
  rcases eq_or_ne k j with rfl | hkj; · simp [h]
  simp [Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- The support of a Boolean vector `l : Fin N → Bool` as a `Finset (Fin N)`. -/
def boolSupport {N : ℕ} (l : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ l i = true

/-- Definitional unfolding of `ProbabilityTheory.boolSupport`. -/
lemma boolSupport_def {N : ℕ} (l : Fin N → Bool) :
    boolSupport l = Finset.univ.filter fun i ↦ l i = true := by rfl

/-- Membership characterization for `ProbabilityTheory.boolSupport`. -/
@[simp, grind =] lemma mem_boolSupport {N : ℕ} {l : Fin N → Bool} {i : Fin N} :
    i ∈ boolSupport l ↔ l i = true := by simp [boolSupport]

/-- The Boolean indicator vector of a finite subset `A : Finset (Fin N)`. -/
def finsetToBool {N : ℕ} (A : Finset (Fin N)) : Fin N → Bool := fun i ↦ decide (i ∈ A)

/-- Definitional unfolding of `ProbabilityTheory.finsetToBool`. -/
lemma finsetToBool_def {N : ℕ} (A : Finset (Fin N)) :
    finsetToBool A = fun i ↦ decide (i ∈ A) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.finsetToBool`. -/
@[simp, grind =] lemma finsetToBool_apply {N : ℕ} (A : Finset (Fin N)) (i : Fin N) :
    finsetToBool A i = decide (i ∈ A) := by rfl

/-- Taking the support of `finsetToBool A` recovers `A`. -/
@[simp] lemma boolSupport_finsetToBool {N : ℕ} (A : Finset (Fin N)) :
    boolSupport (finsetToBool A) = A := by ext i; simp

/-- Converting `boolSupport l` back to a Boolean vector recovers `l`. -/
@[simp] lemma finsetToBool_boolSupport {N : ℕ} (l : Fin N → Bool) :
    finsetToBool (boolSupport l) = l := by ext i; cases h : l i <;> simp [h]

/-- Membership in `bernoulliSlice N m` is equivalent to `boolSupport l` having cardinality `m`. -/
lemma mem_bernoulliSlice_iff_boolSupport {N m : ℕ} {l : Fin N → Bool} :
    l ∈ bernoulliSlice N m ↔ boolSupport l ∈ (Finset.univ : Finset (Fin N)).powersetCard m := by
  simp [bernoulliSlice, boolSupport, mem_powersetCard]

/-- The Boolean indicator of any `m`-element subset belongs to `bernoulliSlice N m`. -/
lemma finsetToBool_mem_bernoulliSlice {N m : ℕ} {A : Finset (Fin N)}
    (hA : A ∈ (Finset.univ : Finset (Fin N)).powersetCard m) :
    finsetToBool A ∈ bernoulliSlice N m := by
  rw [mem_bernoulliSlice_iff_boolSupport, boolSupport_finsetToBool]; exact hA

/-- Explicit bijection between `bernoulliSlice N m` and `Finset.univ.powersetCard m`. -/
def bernoulliSliceEquivPowersetCard (N m : ℕ) :
    { l : Fin N → Bool // l ∈ bernoulliSlice N m } ≃
      { A : Finset (Fin N) // A ∈ (Finset.univ : Finset (Fin N)).powersetCard m } where
  toFun l := ⟨boolSupport l.1, mem_bernoulliSlice_iff_boolSupport.mp l.2⟩
  invFun A := ⟨finsetToBool A.1, finsetToBool_mem_bernoulliSlice A.2⟩
  left_inv l := Subtype.ext (finsetToBool_boolSupport l.1)
  right_inv A := Subtype.ext (boolSupport_finsetToBool A.1)

/-- Forward evaluation of `bernoulliSliceEquivPowersetCard`. -/
@[simp] lemma bernoulliSliceEquivPowersetCard_apply {N m : ℕ}
    (l : { l : Fin N → Bool // l ∈ bernoulliSlice N m }) :
    (bernoulliSliceEquivPowersetCard N m l).1 = boolSupport l.1 := by rfl

/-- Inverse evaluation of `bernoulliSliceEquivPowersetCard`. -/
@[simp] lemma bernoulliSliceEquivPowersetCard_symm_apply {N m : ℕ}
    (A : { A : Finset (Fin N) // A ∈ (Finset.univ : Finset (Fin N)).powersetCard m }) :
    ((bernoulliSliceEquivPowersetCard N m).symm A).1 = finsetToBool A.1 := by rfl

/-- The cardinality of `bernoulliSlice N m` is `Nat.choose N m`. -/
@[simp] lemma card_bernoulliSlice (N m : ℕ) : (bernoulliSlice N m).card = Nat.choose N m := by
  have h1 := Fintype.card_congr (bernoulliSliceEquivPowersetCard N m)
  rwa [Fintype.card_coe, Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin] at h1

/-- `bernoulliSlice N m` is nonempty if and only if `m ≤ N`. -/
@[simp] lemma bernoulliSlice_nonempty_iff {N m : ℕ} : (bernoulliSlice N m).Nonempty ↔ m ≤ N := by
  rw [← Finset.card_pos, card_bernoulliSlice]
  exact ⟨fun h ↦ not_lt.mp fun hlt ↦ by rw [Nat.choose_eq_zero_of_lt hlt] at h; omega,
    Nat.choose_pos⟩

/-- Coordinate transpositions preserve membership in `bernoulliSlice N m`. -/
lemma swapAt_mem_bernoulliSlice {N m : ℕ} {i j : Fin N} {l : Fin N → Bool}
    (hl : l ∈ bernoulliSlice N m) : swapAt i j l ∈ bernoulliSlice N m := by
  rw [mem_bernoulliSlice_iff_boolSupport] at hl ⊢
  rw [show boolSupport (swapAt i j l) = (boolSupport l).map (Equiv.swap i j).toEmbedding by
    ext k; simp [boolSupport], mem_powersetCard]
  exact ⟨subset_univ _, by rw [Finset.card_map]; exact (mem_powersetCard.mp hl).2⟩

/-- Swapping `i ∈ A` with `j ∉ A` transforms `finsetToBool A` into
`finsetToBool (insert j (A.erase i))`. -/
lemma swapAt_finsetToBool_of_mem_of_notMem {N : ℕ} {A : Finset (Fin N)} {i j : Fin N}
    (hi : i ∈ A) (hj : j ∉ A) :
    swapAt i j (finsetToBool A) = finsetToBool (insert j (A.erase i)) := by
  ext k; rcases eq_or_ne k i with rfl | hki; · simp [hj, show k ≠ j from fun h ↦ hj (h ▸ hi)]
  rcases eq_or_ne k j with rfl | hkj; · simp [hi]
  simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]

/-- Summing over `bernoulliSlice N m` equals summing over `Finset.univ.powersetCard m` via
`finsetToBool`. -/
lemma sum_bernoulliSlice_eq_sum_powersetCard {M : Type*} [AddCommMonoid M]
    (N m : ℕ) (H : (Fin N → Bool) → M) :
    ∑ l ∈ bernoulliSlice N m, H l =
      ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard m, H (finsetToBool A) :=
  Finset.sum_nbij boolSupport (fun _ hl ↦ mem_bernoulliSlice_iff_boolSupport.mp hl)
    (fun _ _ _ _ h ↦ by simpa using congrArg finsetToBool h)
    (fun A hA ↦ ⟨finsetToBool A, finsetToBool_mem_bernoulliSlice hA, boolSupport_finsetToBool A⟩)
    (fun _ _ ↦ by simp)

/-- Sums over `bernoulliSlice N m` are invariant under coordinate transposition `swapAt i j`. -/
lemma sum_bernoulliSlice_swapAt {M : Type*} [AddCommMonoid M]
    (N m : ℕ) (i j : Fin N) (H : (Fin N → Bool) → M) :
    ∑ l ∈ bernoulliSlice N m, H (swapAt i j l) = ∑ l ∈ bernoulliSlice N m, H l :=
  Finset.sum_nbij (swapAt i j) (fun _ hl ↦ swapAt_mem_bernoulliSlice hl)
    (fun _ _ _ _ h ↦ by simpa using congrArg (swapAt i j) h)
    (fun l hl ↦ ⟨swapAt i j l, swapAt_mem_bernoulliSlice hl, swapAt_involutive i j l⟩)
    (fun _ _ ↦ rfl)

end BernoulliSlice

/-! ### 2. Finite-Sum Mean, Variance, and Measure-Theoretic Bridge -/

section SliceMeanVar

/-- The uniform expectation of `H : (Fin N → Bool) → ℝ` on `bernoulliSlice N m`. -/
noncomputable def sliceMean (N m : ℕ) (H : (Fin N → Bool) → ℝ) : ℝ :=
  (∑ l ∈ bernoulliSlice N m, H l) / (Nat.choose N m : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.sliceMean`. -/
lemma sliceMean_def (N m : ℕ) (H : (Fin N → Bool) → ℝ) :
    sliceMean N m H = (∑ l ∈ bernoulliSlice N m, H l) / (Nat.choose N m : ℝ) := by rfl

/-- The uniform variance of `H : (Fin N → Bool) → ℝ` on `bernoulliSlice N m`. -/
noncomputable def sliceVar (N m : ℕ) (H : (Fin N → Bool) → ℝ) : ℝ :=
  (∑ l ∈ bernoulliSlice N m, (H l - sliceMean N m H) ^ 2) / (Nat.choose N m : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.sliceVar`. -/
lemma sliceVar_def (N m : ℕ) (H : (Fin N → Bool) → ℝ) :
    sliceVar N m H =
      (∑ l ∈ bernoulliSlice N m, (H l - sliceMean N m H) ^ 2) / (Nat.choose N m : ℝ) := by rfl

/-- The uniform expectation of a constant on a nonempty Bernoulli slice equals that constant. -/
@[simp] lemma sliceMean_const {N m : ℕ} (hm : m ≤ N) (c : ℝ) : sliceMean N m (fun _ ↦ c) = c := by
  simp [sliceMean, Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne']

/-- The uniform variance `sliceVar N m H` is always nonnegative. -/
lemma sliceVar_nonneg (N m : ℕ) (H : (Fin N → Bool) → ℝ) : 0 ≤ sliceVar N m H :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Every constant observable has zero variance on `bernoulliSlice N m`. -/
@[simp] lemma sliceVar_const (N m : ℕ) (c : ℝ) : sliceVar N m (fun _ ↦ c) = 0 := by
  by_cases hm : m ≤ N
  · simp [sliceVar, sliceMean_const hm]
  · simp [sliceVar, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hm)]

/-- Uniform expectations on `bernoulliSlice N m` are invariant under coordinate transpositions. -/
lemma sliceMean_swapAt (N m : ℕ) (i j : Fin N) (H : (Fin N → Bool) → ℝ) :
    sliceMean N m (fun l ↦ H (swapAt i j l)) = sliceMean N m H := by
  simp [sliceMean, sum_bernoulliSlice_swapAt]

private lemma integral_uniformOn_finset {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (s : Finset Ω) (f : Ω → ℝ) :
    ∫ x, f x ∂uniformOn (s : Set Ω) = (∑ x ∈ s, f x) / (s.card : ℝ) := by
  classical
  let : Fintype Ω := Fintype.ofFinite Ω
  rcases s.eq_empty_or_nonempty with rfl | hs; · simp
  have := isProbabilityMeasure_uniformOn s.finite_toSet (Finset.coe_nonempty.mpr hs)
  rw [integral_fintype (Integrable.of_finite (μ := uniformOn (s : Set Ω)))]
  have hval : ∀ x : Ω, (uniformOn (s : Set Ω)).real {x} =
      if x ∈ s then (s.card : ℝ)⁻¹ else 0 := fun x ↦ by
    rw [measureReal_def, show uniformOn (s : Set Ω) ({x} : Set Ω) =
        (#(s ∩ ({x} : Finset Ω)) : ℝ≥0∞) / (#s : ℝ≥0∞) by
      simpa using uniformOn_apply_finset (s := s) (t := ({x} : Finset Ω)), ENNReal.toReal_div]
    by_cases hxs : x ∈ s; · simp [hxs]
    rw [show s ∩ ({x} : Finset Ω) = ∅ by ext y; simp; grind]; simp [hxs]
  simp_rw [hval, smul_eq_mul, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter,
    ← Finset.mul_sum, mul_comm, div_eq_mul_inv]

/-- The uniform probability measure on the Bernoulli slice `bernoulliSlice N m`. -/
noncomputable def bernoulliSliceMeasure (N m : ℕ) : Measure (Fin N → Bool) :=
  uniformOn (bernoulliSlice N m : Set (Fin N → Bool))

/-- Definitional unfolding of `ProbabilityTheory.bernoulliSliceMeasure`. -/
lemma bernoulliSliceMeasure_def (N m : ℕ) :
    bernoulliSliceMeasure N m = uniformOn (bernoulliSlice N m : Set (Fin N → Bool)) := by rfl

/-- Whenever `m ≤ N`, `bernoulliSliceMeasure N m` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliSliceMeasure {N m : ℕ} (hm : m ≤ N) :
    IsProbabilityMeasure (bernoulliSliceMeasure N m) :=
  isProbabilityMeasure_uniformOn (bernoulliSlice N m).finite_toSet
    (Finset.coe_nonempty.mpr (bernoulliSlice_nonempty_iff.mpr hm))

/-- `bernoulliSliceMeasure N m` is always a finite measure. -/
instance instIsFiniteMeasureBernoulliSliceMeasure (N m : ℕ) :
    IsFiniteMeasure (bernoulliSliceMeasure N m) := by unfold bernoulliSliceMeasure; infer_instance

/-- Exact bridge between `sliceMean N m H` and the Bochner integral on `bernoulliSliceMeasure`. -/
theorem sliceMean_eq_integral (N m : ℕ) (H : (Fin N → Bool) → ℝ) :
    sliceMean N m H = ∫ l, H l ∂bernoulliSliceMeasure N m := by
  rw [bernoulliSliceMeasure, integral_uniformOn_finset, card_bernoulliSlice, sliceMean]

/-- Exact bridge between `sliceVar N m H` and `ProbabilityTheory.variance H`. -/
theorem sliceVar_eq_variance (N m : ℕ) (H : (Fin N → Bool) → ℝ) :
    sliceVar N m H = Var[H; bernoulliSliceMeasure N m] := by
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable, ← sliceMean_eq_integral,
    ← sliceMean_eq_integral]; rfl

/-- The finite set of ordered distinct index pairs `{(i, j) : Fin N × Fin N | i ≠ j}`. -/
def offDiagPair (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2

/-- Definitional unfolding of `ProbabilityTheory.offDiagPair`. -/
lemma offDiagPair_def (N : ℕ) :
    offDiagPair N = Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2 := by rfl

/-- Membership characterization for `ProbabilityTheory.offDiagPair`. -/
@[simp, grind =] lemma mem_offDiagPair {N : ℕ} {p : Fin N × Fin N} :
    p ∈ offDiagPair N ↔ p.1 ≠ p.2 := by simp [offDiagPair]

/-- The cardinality of `offDiagPair N` is `N * (N - 1)`. -/
@[simp] lemma card_offDiagPair (N : ℕ) : (offDiagPair N).card = N * (N - 1) := by
  rw [show offDiagPair N = (Finset.univ : Finset (Fin N)).offDiag by
    ext ⟨i, j⟩; simp [offDiagPair, Finset.mem_offDiag], Finset.offDiag_card, Finset.card_fin]
  cases N with | zero => simp | succ n => rw [Nat.mul_sub_left_distrib, Nat.mul_one]

/-- The uniform probability measure on ordered distinct index pairs `offDiagPair N`. -/
noncomputable def offDiagPairMeasure (N : ℕ) : Measure (Fin N × Fin N) :=
  uniformOn (offDiagPair N : Set (Fin N × Fin N))

/-- Definitional unfolding of `ProbabilityTheory.offDiagPairMeasure`. -/
lemma offDiagPairMeasure_def (N : ℕ) :
    offDiagPairMeasure N = uniformOn (offDiagPair N : Set (Fin N × Fin N)) := by rfl

/-- For `N ≥ 2`, `offDiagPairMeasure N` is a probability measure. -/
theorem isProbabilityMeasure_offDiagPairMeasure {N : ℕ} (hN : 2 ≤ N) :
    IsProbabilityMeasure (offDiagPairMeasure N) :=
  isProbabilityMeasure_uniformOn (offDiagPair N).finite_toSet
    (Finset.coe_nonempty.mpr <| Finset.card_pos.mp <| by
      rw [card_offDiagPair]; exact Nat.mul_pos (by omega) (by omega))

/-- `offDiagPairMeasure N` is always a finite measure. -/
instance instIsFiniteMeasureOffDiagPairMeasure (N : ℕ) :
    IsFiniteMeasure (offDiagPairMeasure N) := by unfold offDiagPairMeasure; infer_instance

/-- Bochner integral evaluation under `offDiagPairMeasure N` as a normalized finite sum. -/
lemma integral_offDiagPairMeasure (N : ℕ) (g : Fin N × Fin N → ℝ) :
    ∫ p, g p ∂offDiagPairMeasure N =
      (∑ p ∈ offDiagPair N, g p) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) := by
  rw [offDiagPairMeasure, integral_uniformOn_finset, card_offDiagPair, Nat.cast_mul]

/-- Exact Fubini evaluation of the joint expectation of a swap observable under
`(bernoulliSliceMeasure N m).prod (offDiagPairMeasure N)`. -/
lemma integral_prod_bernoulliSlice_offDiagPair (N m : ℕ)
    (G : (Fin N → Bool) → Fin N → Fin N → ℝ) :
    (∫ q, G q.1 q.2.1 q.2.2 ∂(bernoulliSliceMeasure N m).prod (offDiagPairMeasure N)) =
      (∑ p ∈ offDiagPair N, sliceMean N m (fun l ↦ G l p.1 p.2)) /
        ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) := by
  rw [MeasureTheory.integral_prod_symm _ Integrable.of_finite, integral_offDiagPairMeasure]
  simp_rw [← sliceMean_eq_integral]

end SliceMeanVar

/-! ### 3. Johnson-Scheme Up–Down Algebra and Sharp Spectral Gap $\lambda_1 = N$ -/

section JohnsonSpectralGap

private def johnsonLap {N : ℕ} (f : Finset (Fin N) → ℝ) (A : Finset (Fin N)) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ Aᶜ, (f A - f (insert j (A.erase i)))

private def johnsonDown {N : ℕ} (f : Finset (Fin N) → ℝ) (B : Finset (Fin N)) : ℝ :=
  ∑ j ∈ Bᶜ, f (insert j B)

private def johnsonUp {N : ℕ} (g : Finset (Fin N) → ℝ) (A : Finset (Fin N)) : ℝ :=
  ∑ i ∈ A, g (A.erase i)

private def johnsonInner (N m : ℕ) (f g : Finset (Fin N) → ℝ) : ℝ :=
  ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard m, f A * g A

private lemma johnsonLap_add_up_down {N m : ℕ} {A : Finset (Fin N)}
    (hA : A ∈ (Finset.univ : Finset (Fin N)).powersetCard m) (f : Finset (Fin N) → ℝ) :
    johnsonLap f A + johnsonUp (johnsonDown f) A = (m : ℝ) * ((N - m + 1 : ℕ) : ℝ) * f A := by
  have hcardA : A.card = m := (mem_powersetCard.mp hA).2
  have hcardAc : Aᶜ.card = N - m := by rw [Finset.card_compl, Fintype.card_fin, hcardA]
  unfold johnsonLap johnsonUp
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ i ∈ A,
      (∑ j ∈ Aᶜ, (f A - f (insert j (A.erase i))) +
        johnsonDown f (A.erase i)) = ((N - m + 1 : ℕ) : ℝ) * f A := fun i hi ↦ by
    have hcompl : (A.erase i)ᶜ = insert i Aᶜ := by
      ext x; rcases eq_or_ne x i with rfl | hxi; · simp
      simp [hxi]
    rw [show johnsonDown f (A.erase i) = f A + ∑ j ∈ Aᶜ, f (insert j (A.erase i)) by
      unfold johnsonDown; rw [hcompl, Finset.sum_insert (by simp [hi]), Finset.insert_erase hi],
      Finset.sum_sub_distrib, Finset.sum_const, hcardAc, nsmul_eq_mul]
    rw [show ((N - m : ℕ) : ℝ) * f A - ∑ x ∈ Aᶜ, f (insert x (A.erase i)) +
        (f A + ∑ j ∈ Aᶜ, f (insert j (A.erase i))) = (((N - m : ℕ) : ℝ) + 1) * f A by ring]
    push_cast; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcardA, nsmul_eq_mul]; ring

private lemma johnsonLap_add_down_up {N m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) {B : Finset (Fin N)}
    (hB : B ∈ (Finset.univ : Finset (Fin N)).powersetCard (m - 1)) (g : Finset (Fin N) → ℝ) :
    johnsonLap g B + johnsonDown (johnsonUp g) B = (m : ℝ) * ((N - m + 1 : ℕ) : ℝ) * g B := by
  have hcardB : B.card = m - 1 := (mem_powersetCard.mp hB).2
  have hcardBc : Bᶜ.card = N - m + 1 := by rw [Finset.card_compl, Fintype.card_fin, hcardB]; omega
  unfold johnsonLap johnsonDown
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  have hterm : ∀ j ∈ Bᶜ,
      (∑ i ∈ B, (g B - g (insert j (B.erase i))) + johnsonUp g (insert j B)) =
        (m : ℝ) * g B := fun j hj ↦ by
    have hjB : j ∉ B := Finset.mem_compl.mp hj
    rw [show johnsonUp g (insert j B) = g B + ∑ i ∈ B, g (insert j (B.erase i)) by
      unfold johnsonUp; rw [Finset.sum_insert hjB, Finset.erase_insert hjB]; congr 1
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.erase_insert_of_ne (show j ≠ i from fun h ↦ hjB (h ▸ hi))],
      Finset.sum_sub_distrib, Finset.sum_const, hcardB, nsmul_eq_mul]
    have hsub : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
    rw [← hsub]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcardBc, nsmul_eq_mul]; ring

private lemma johnsonInner_up_eq_down {N m : ℕ} (hm : 1 ≤ m) (g f : Finset (Fin N) → ℝ) :
    johnsonInner N m (johnsonUp g) f = johnsonInner N (m - 1) g (johnsonDown f) := by
  have hL : johnsonInner N m (johnsonUp g) f =
      ∑ i : Fin N, ∑ A ∈ ((Finset.univ : Finset (Fin N)).powersetCard m).filter (i ∈ ·),
        g (A.erase i) * f A := by
    unfold johnsonInner johnsonUp; simp_rw [Finset.sum_mul, Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [← Finset.sum_filter, show (Finset.univ.filter fun i : Fin N ↦ i ∈ A) = A by ext; simp]
  have hR : johnsonInner N (m - 1) g (johnsonDown f) =
      ∑ i : Fin N, ∑ B ∈ ((Finset.univ : Finset (Fin N)).powersetCard (m - 1)).filter (i ∉ ·),
        g B * f (insert i B) := by
    unfold johnsonInner johnsonDown; simp_rw [Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [← Finset.sum_filter, show (Finset.univ.filter fun i : Fin N ↦ i ∉ B) = Bᶜ by ext; simp]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_nbij (fun A ↦ A.erase i)
    (fun A hA ↦ by
      simp only [Finset.mem_filter, mem_powersetCard, subset_univ, true_and] at hA ⊢
      exact ⟨by rw [Finset.card_erase_of_mem hA.2, hA.1], Finset.notMem_erase _ _⟩)
    (fun A₁ hA₁ A₂ hA₂ h ↦ by
      dsimp only at h
      rw [← Finset.insert_erase (Finset.mem_filter.mp hA₁).2, h,
        Finset.insert_erase (Finset.mem_filter.mp hA₂).2])
    (fun B hB ↦ by
      rcases Finset.mem_filter.mp hB with ⟨hBm, hBi⟩
      exact ⟨insert i B, Finset.mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
        rw [Finset.card_insert_of_notMem hBi, (mem_powersetCard.mp hBm).2, Nat.sub_add_cancel hm]⟩,
        Finset.mem_insert_self _ _⟩, Finset.erase_insert hBi⟩)
    (fun A hA ↦ by rw [Finset.insert_erase (Finset.mem_filter.mp hA).2])

private lemma sum_swap_eq_two_mul_johnson {N m : ℕ}
    (Φ : Finset (Fin N) → Finset (Fin N) → ℝ) (hdiag : ∀ A, Φ A A = 0) :
    (∑ i : Fin N, ∑ j : Fin N, ∑ l ∈ bernoulliSlice N m,
        Φ (boolSupport l) (boolSupport (swapAt i j l))) =
      2 * ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard m, ∑ i ∈ A, ∑ j ∈ Aᶜ,
          Φ A (insert j (A.erase i)) := by
  have hreord : (∑ i : Fin N, ∑ j : Fin N, ∑ l ∈ bernoulliSlice N m,
        Φ (boolSupport l) (boolSupport (swapAt i j l))) =
      ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard m, ∑ i : Fin N, ∑ j : Fin N,
        Φ A (boolSupport (swapAt i j (finsetToBool A))) := by
    have h1 : (∑ i : Fin N, ∑ j : Fin N, ∑ l ∈ bernoulliSlice N m,
          Φ (boolSupport l) (boolSupport (swapAt i j l))) =
        ∑ l ∈ bernoulliSlice N m, ∑ i : Fin N, ∑ j : Fin N,
          Φ (boolSupport l) (boolSupport (swapAt i j l)) := by
      calc (∑ i : Fin N, ∑ j : Fin N, ∑ l ∈ bernoulliSlice N m,
              Φ (boolSupport l) (boolSupport (swapAt i j l)))
          = ∑ i : Fin N, ∑ l ∈ bernoulliSlice N m, ∑ j : Fin N,
              Φ (boolSupport l) (boolSupport (swapAt i j l)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ l ∈ bernoulliSlice N m, ∑ i : Fin N, ∑ j : Fin N,
              Φ (boolSupport l) (boolSupport (swapAt i j l)) :=
            Finset.sum_comm
    rw [h1]
    have h2 : (∑ l ∈ bernoulliSlice N m, ∑ i : Fin N, ∑ j : Fin N,
          Φ (boolSupport l) (boolSupport (swapAt i j l))) =
        ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard m, ∑ i : Fin N, ∑ j : Fin N,
          Φ (boolSupport (finsetToBool A)) (boolSupport (swapAt i j (finsetToBool A))) :=
      sum_bernoulliSlice_eq_sum_powersetCard N m
        (fun l ↦ ∑ i : Fin N, ∑ j : Fin N, Φ (boolSupport l) (boolSupport (swapAt i j l)))
    rw [h2]
    exact Finset.sum_congr rfl fun A _ ↦ by simp_rw [boolSupport_finsetToBool]
  rw [hreord, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  have hpart : ∀ g : Fin N → ℝ, ∑ x : Fin N, g x = ∑ x ∈ A, g x + ∑ x ∈ Aᶜ, g x := fun g ↦
    (Finset.sum_add_sum_compl A g).symm
  simp_rw [hpart, Finset.sum_add_distrib]
  have hzero : ∀ S : Finset (Fin N),
      (∀ i ∈ S, ∀ j ∈ S, finsetToBool A i = finsetToBool A j) →
        ∑ i ∈ S, ∑ j ∈ S, Φ A (boolSupport (swapAt i j (finsetToBool A))) = 0 :=
    fun S hS ↦ Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by
      rw [swapAt_eq_self_of_eq (hS i hi j hj), boolSupport_finsetToBool, hdiag]
  have hAAc : ∑ i ∈ A, ∑ j ∈ Aᶜ, Φ A (boolSupport (swapAt i j (finsetToBool A))) =
      ∑ i ∈ A, ∑ j ∈ Aᶜ, Φ A (insert j (A.erase i)) :=
    Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by
      rw [swapAt_finsetToBool_of_mem_of_notMem hi (Finset.mem_compl.mp hj),
        boolSupport_finsetToBool]
  rw [hzero A (fun i hi j hj ↦ by simp [hi, hj]),
    hzero Aᶜ (fun i hi j hj ↦ by simp [Finset.mem_compl.mp hi, Finset.mem_compl.mp hj]),
    Finset.sum_comm (s := Aᶜ) (t := A),
    show ∑ i ∈ A, ∑ j ∈ Aᶜ, Φ A (boolSupport (swapAt j i (finsetToBool A))) =
      ∑ i ∈ A, ∑ j ∈ Aᶜ, Φ A (boolSupport (swapAt i j (finsetToBool A))) by simp_rw [swapAt_comm],
    hAAc]; ring

private lemma sum_swap_sq_eq_two_mul_johnson_dirichlet (N m : ℕ) (H : (Fin N → Bool) → ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, ∑ l ∈ bernoulliSlice N m, (H (swapAt i j l) - H l) ^ 2) =
      2 * ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard m, ∑ i ∈ A, ∑ j ∈ Aᶜ,
          (H (finsetToBool A) - H (finsetToBool (insert j (A.erase i)))) ^ 2 := by
  have h := sum_swap_eq_two_mul_johnson (N := N) (m := m)
    (fun A B ↦ (H (finsetToBool A) - H (finsetToBool B)) ^ 2) (fun _ ↦ by ring)
  simp_rw [finsetToBool_boolSupport] at h
  rw [← h]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma johnsonInner_lap_eq_half_dirichlet (N m : ℕ) (f : Finset (Fin N) → ℝ) :
    2 * johnsonInner N m f (johnsonLap f) =
      ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
        ∑ i ∈ A, ∑ j ∈ Aᶜ, (f A - f (insert j (A.erase i))) ^ 2 := by
  have hL : (∑ i : Fin N, ∑ j : Fin N, ∑ l ∈ bernoulliSlice N m,
        f (boolSupport l) * (f (boolSupport l) - f (boolSupport (swapAt i j l)))) =
      2 * johnsonInner N m f (johnsonLap f) := by
    rw [sum_swap_eq_two_mul_johnson (fun A B ↦ f A * (f A - f B)) (fun _ ↦ by ring)]
    unfold johnsonInner johnsonLap; simp_rw [Finset.mul_sum]
  have hR := sum_swap_eq_two_mul_johnson (N := N) (m := m) (fun A B ↦ (f A - f B) ^ 2)
    (fun _ ↦ by ring)
  have hsym : ∀ i j : Fin N, ∑ l ∈ bernoulliSlice N m,
      f (boolSupport (swapAt i j l)) * (f (boolSupport (swapAt i j l)) - f (boolSupport l)) =
      ∑ l ∈ bernoulliSlice N m,
        f (boolSupport l) * (f (boolSupport l) - f (boolSupport (swapAt i j l))) := fun i j ↦ by
    simpa [swapAt_involutive] using sum_bernoulliSlice_swapAt N m i j
      (fun l ↦ f (boolSupport l) * (f (boolSupport l) - f (boolSupport (swapAt i j l))))
  have h2 : 2 * (∑ i : Fin N, ∑ j : Fin N, ∑ l ∈ bernoulliSlice N m,
        f (boolSupport l) * (f (boolSupport l) - f (boolSupport (swapAt i j l)))) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ l ∈ bernoulliSlice N m,
        (f (boolSupport l) - f (boolSupport (swapAt i j l))) ^ 2 := by
    rw [two_mul]
    conv_rhs => enter [2, i, 2, j]; rw [show ∑ l ∈ bernoulliSlice N m,
      (f (boolSupport l) - f (boolSupport (swapAt i j l))) ^ 2 =
      (∑ l ∈ bernoulliSlice N m,
          f (boolSupport l) * (f (boolSupport l) - f (boolSupport (swapAt i j l)))) +
      (∑ l ∈ bernoulliSlice N m,
          f (boolSupport (swapAt i j l)) *
            (f (boolSupport (swapAt i j l)) - f (boolSupport l))) by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsym]
    simp_rw [Finset.sum_add_distrib]
  linarith

private lemma johnsonLap_one_eq_mul {N : ℕ} {f : Finset (Fin N) → ℝ}
    (hf : ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard 1, f A = 0)
    {A : Finset (Fin N)} (hA : A ∈ (Finset.univ : Finset (Fin N)).powersetCard 1) :
    johnsonLap f A = (N : ℝ) * f A := by
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (mem_powersetCard.mp hA).2
  have hsum_single : ∑ j : Fin N, f {j} = 0 := by
    rw [← hf]
    exact Finset.sum_nbij (fun j ↦ ({j} : Finset (Fin N))) (fun _ _ ↦ by simp [mem_powersetCard])
      (fun _ _ _ _ h ↦ Finset.singleton_injective h)
      (fun B hB ↦ by
        obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (mem_powersetCard.mp hB).2
        exact ⟨j, mem_univ j, rfl⟩) (fun _ _ ↦ rfl)
  have hcompl_sum : ∑ j ∈ ({i} : Finset (Fin N))ᶜ, f {j} = -f {i} := by
    have := Finset.sum_add_sum_compl ({i} : Finset (Fin N)) (fun j ↦ f {j})
    rw [Finset.sum_singleton, hsum_single] at this; linarith
  unfold johnsonLap; rw [Finset.sum_singleton, Finset.erase_singleton]
  rw [show ∑ j ∈ ({i} : Finset (Fin N))ᶜ, (f {i} - f (insert j ∅)) =
      ∑ j ∈ ({i} : Finset (Fin N))ᶜ, (f {i} - f {j}) from rfl,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_compl, Fintype.card_fin,
    Finset.card_singleton, nsmul_eq_mul, hcompl_sum,
    ← show ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) by exact_mod_cast Nat.sub_add_cancel (Fin.pos i)]; ring

private lemma mul_sum_sq_le_johnsonInner_lap (N : ℕ) :
    ∀ m : ℕ, ∀ f : Finset (Fin N) → ℝ,
      ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard m, f A = 0 →
        0 ≤ johnsonInner N m f (fun A ↦ johnsonLap f A - (N : ℝ) * f A) := by
  intro m; induction m with
  | zero =>
    intro f hf; rw [powersetCard_zero, Finset.sum_singleton] at hf
    unfold johnsonInner; rw [powersetCard_zero, Finset.sum_singleton, hf, zero_mul]
  | succ k ih =>
    intro f hf; by_cases hk0 : k = 0
    · subst hk0; exact Finset.sum_nonneg fun A hA ↦ by
        dsimp only; rw [johnsonLap_one_eq_mul hf hA, sub_self, mul_zero]
    by_cases hmN : N ≤ k + 1
    · rcases hmN.lt_or_eq with hlt | rfl
      · have hempty : (Finset.univ : Finset (Fin N)).powersetCard (k + 1) = ∅ :=
          Finset.card_eq_zero.mp (by
            rw [Finset.card_powersetCard, Finset.card_fin, Nat.choose_eq_zero_of_lt hlt])
        unfold johnsonInner; rw [hempty, Finset.sum_empty]
      · have huniv : (Finset.univ : Finset (Fin (k + 1))).powersetCard (k + 1) = {Finset.univ} :=
          by simpa using powersetCard_self (Finset.univ : Finset (Fin (k + 1)))
        rw [huniv, Finset.sum_singleton] at hf
        unfold johnsonInner; rw [huniv, Finset.sum_singleton, hf, zero_mul]
    push Not at hmN; set c : ℝ := ((k + 1 : ℕ) : ℝ) * ((N - (k + 1) + 1 : ℕ) : ℝ)
    have hstep : (c - (N : ℝ)) *
          johnsonInner N (k + 1) f (fun A ↦ johnsonLap f A - (N : ℝ) * f A) =
        johnsonInner N (k + 1) (fun A ↦ johnsonLap f A - (N : ℝ) * f A)
            (fun A ↦ johnsonLap f A - (N : ℝ) * f A) +
          johnsonInner N k (johnsonDown f)
            (fun B ↦ johnsonLap (johnsonDown f) B - (N : ℝ) * johnsonDown f B) := by
      have h1 : johnsonInner N k (johnsonDown f)
            (fun B ↦ johnsonLap (johnsonDown f) B - (N : ℝ) * johnsonDown f B) =
          johnsonInner N (k + 1) (fun A ↦ c * f A - johnsonLap f A)
            (fun A ↦ johnsonLap f A - (N : ℝ) * f A) := by
        have hadj := johnsonInner_up_eq_down (N := N) (m := k + 1) (by omega)
          (johnsonDown f) (fun A ↦ (c - (N : ℝ)) * f A - johnsonUp (johnsonDown f) A)
        rw [Nat.add_sub_cancel] at hadj
        trans johnsonInner N k (johnsonDown f)
            (johnsonDown (fun A ↦ (c - (N : ℝ)) * f A - johnsonUp (johnsonDown f) A))
        · unfold johnsonInner; refine Finset.sum_congr rfl fun B hB ↦ ?_
          have hid := johnsonLap_add_down_up (N := N) (m := k + 1) (by omega) hmN.le hB
            (johnsonDown f)
          have hdown : johnsonDown (fun A ↦ (c - (N : ℝ)) * f A -
                johnsonUp (johnsonDown f) A) B =
              (c - (N : ℝ)) * johnsonDown f B - johnsonDown (johnsonUp (johnsonDown f)) B := by
            unfold johnsonDown; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          dsimp only; rw [hdown]; congr 1; linarith
        · rw [← hadj]; unfold johnsonInner; refine Finset.sum_congr rfl fun A hA ↦ ?_
          have hid := johnsonLap_add_up_down hA f
          dsimp only
          rw [show johnsonUp (johnsonDown f) A = c * f A - johnsonLap f A by linarith]; ring
      rw [h1]; unfold johnsonInner; rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only; ring
    have hdown0 : ∑ B ∈ (Finset.univ : Finset (Fin N)).powersetCard k, johnsonDown f B = 0 := by
      have h := johnsonInner_up_eq_down (N := N) (m := k + 1) (by omega) (fun _ ↦ 1) f
      rw [Nat.add_sub_cancel] at h
      unfold johnsonInner johnsonUp at h; simp only [one_mul] at h; rw [← h]
      rw [show ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard (k + 1),
          (∑ _i ∈ A, (1 : ℝ)) * f A = ((k + 1 : ℕ) : ℝ) *
            ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard (k + 1), f A by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun A hA ↦ by
          rw [Finset.sum_const, (mem_powersetCard.mp hA).2, nsmul_eq_mul, mul_one], hf, mul_zero]
    have hcoef_pos : 0 < c - (N : ℝ) := by
      have hcast : c = (N : ℝ) + ((k * (N - (k + 1)) : ℕ) : ℝ) := by
        dsimp only [c]; exact_mod_cast (by have := Nat.sub_add_cancel hmN.le; nlinarith :
          (k + 1) * (N - (k + 1) + 1) = N + k * (N - (k + 1)))
      linarith [Nat.cast_pos (α := ℝ).mpr (Nat.mul_pos (by omega : 0 < k)
        (by omega : 0 < N - (k + 1)))]
    exact nonneg_of_mul_nonneg_right
      (hstep ▸ add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
        (ih (johnsonDown f) hdown0)) hcoef_pos

private lemma sum_ordered_eq_offDiag {N : ℕ} {g : Fin N → Fin N → ℝ} (hdiag : ∀ i, g i i = 0) :
    (∑ i : Fin N, ∑ j : Fin N, g i j) = ∑ p ∈ offDiagPair N, g p.1 p.2 := by
  rw [← Fintype.sum_prod_type']; symm
  refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
  rw [show p.1 = p.2 by simpa [offDiagPair] using hp, hdiag]

private lemma sum_ordered_eq_two_mul_sum_lt {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hdiag : ∀ i, g i i = 0) (hsymm : ∀ i j, g i j = g j i) :
    (∑ i : Fin N, ∑ j : Fin N, g i j) =
      2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), g i j := by
  have hrow : ∀ i : Fin N, ∑ j : Fin N, g i j =
      (∑ j ∈ Finset.univ.filter (i < ·), g i j) +
        (∑ j ∈ Finset.univ.filter (· < i), g i j) := fun i ↦ by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)]; symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hj
    rw [le_antisymm hj.1 hj.2, hdiag]
  have hflip : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), g i j) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), g i j := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      split_ifs <;> [exact hsymm i j; rfl]
  simp_rw [hrow, Finset.sum_add_distrib, hflip, two_mul]

end JohnsonSpectralGap

/-! ### 4. Main Theorems: Sharp Random-Transposition Poincaré Inequalities -/

section MainTheorems

/-- **Sharp Johnson-scheme Poincaré inequality on `Finset.univ.powersetCard m`**: for $N \ge 1$ and
$m \le N$,
$\frac{1}{\binom{N}{m}} \sum_{|A|=m} (f(A) - \bar f)^2
  \le \frac{1}{2 N \binom{N}{m}} \sum_{|A|=m} \sum_{i \in A} \sum_{j \notin A}
      (f(A) - f((A \setminus \{i\}) \cup \{j\}))^2$. -/
theorem powersetCard_variance_le_sum_swap {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N)
    (f : Finset (Fin N) → ℝ) :
    let S := (Finset.univ : Finset (Fin N)).powersetCard m
    let μ := (∑ A ∈ S, f A) / (Nat.choose N m : ℝ)
    (∑ A ∈ S, (f A - μ) ^ 2) / (Nat.choose N m : ℝ) ≤
      (1 / (2 * (N : ℝ))) *
        ((∑ A ∈ S, ∑ i ∈ A, ∑ j ∈ Aᶜ, (f A - f (insert j (A.erase i))) ^ 2) /
          (Nat.choose N m : ℝ)) := by
  intro S μ
  have hch_pos : (0 : ℝ) < (Nat.choose N m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcentered : ∑ A ∈ S, (f A - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, show S.card = Nat.choose N m by
      simp [S, Finset.card_powersetCard], nsmul_eq_mul, mul_div_cancel₀ _ hch_pos.ne', sub_self]
  have hgap := mul_sum_sq_le_johnsonInner_lap N m (fun A ↦ f A - μ) hcentered
  have hsplit : johnsonInner N m (fun A ↦ f A - μ)
        (fun A ↦ johnsonLap (fun B ↦ f B - μ) A - (N : ℝ) * (f A - μ)) =
      johnsonInner N m (fun A ↦ f A - μ) (johnsonLap (fun B ↦ f B - μ)) -
        (N : ℝ) * ∑ A ∈ S, (f A - μ) ^ 2 := by
    unfold johnsonInner; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdir := johnsonInner_lap_eq_half_dirichlet N m (fun A ↦ f A - μ)
  have hdiff : ∑ A ∈ S, ∑ i ∈ A, ∑ j ∈ Aᶜ, ((f A - μ) - (f (insert j (A.erase i)) - μ)) ^ 2 =
      ∑ A ∈ S, ∑ i ∈ A, ∑ j ∈ Aᶜ, (f A - f (insert j (A.erase i))) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [one_div, inv_mul_eq_div, div_div, div_le_div_iff₀ hch_pos (by positivity)]; nlinarith

/-- **Swap-Lipschitz variance bound on `Finset.univ.powersetCard m`**: if
$|f((A \setminus \{i\}) \cup \{j\}) - f(A)| \le K$, then
$\mathrm{Var}_{\binom{[N]}{m}}(f) \le \frac{m(N - m)}{2 N} K^2$. -/
theorem powersetCard_variance_le_of_swap_lipschitz {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N)
    {f : Finset (Fin N) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ A ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
      ∀ i ∈ A, ∀ j ∈ Aᶜ, |f (insert j (A.erase i)) - f A| ≤ K) :
    let S := (Finset.univ : Finset (Fin N)).powersetCard m
    let μ := (∑ A ∈ S, f A) / (Nat.choose N m : ℝ)
    (∑ A ∈ S, (f A - μ) ^ 2) / (Nat.choose N m : ℝ) ≤
      (m : ℝ) * ((N - m : ℕ) : ℝ) / (2 * (N : ℝ)) * K ^ 2 := by
  intro S μ
  have hch_pos : (0 : ℝ) < (Nat.choose N m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine (powersetCard_variance_le_sum_swap hN hm f).trans ?_
  have hsum_le : (∑ A ∈ S, ∑ i ∈ A, ∑ j ∈ Aᶜ, (f A - f (insert j (A.erase i))) ^ 2) /
      (Nat.choose N m : ℝ) ≤ (m : ℝ) * ((N - m : ℕ) : ℝ) * K ^ 2 := by
    rw [div_le_iff₀ hch_pos]
    calc ∑ A ∈ S, ∑ i ∈ A, ∑ j ∈ Aᶜ, (f A - f (insert j (A.erase i))) ^ 2
        ≤ ∑ _A ∈ S, (m : ℝ) * ((N - m : ℕ) : ℝ) * K ^ 2 := Finset.sum_le_sum fun A hA ↦ by
          have hcA : A.card = m := (mem_powersetCard.mp hA).2
          have hcAc : Aᶜ.card = N - m := by rw [Finset.card_compl, Fintype.card_fin, hcA]
          calc ∑ i ∈ A, ∑ j ∈ Aᶜ, (f A - f (insert j (A.erase i))) ^ 2
              ≤ ∑ _i ∈ A, ∑ _j ∈ Aᶜ, K ^ 2 :=
                Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ by
                  rw [← sq_abs, abs_sub_comm]
                  exact sq_le_sq' (by linarith [abs_nonneg (f (insert j (A.erase i)) - f A)])
                    (hf A hA i hi j hj)
            _ = (m : ℝ) * ((N - m : ℕ) : ℝ) * K ^ 2 := by simp [hcA, hcAc, mul_assoc]
      _ = (m : ℝ) * ((N - m : ℕ) : ℝ) * K ^ 2 * (Nat.choose N m : ℝ) := by
          simp [S, Finset.card_powersetCard, mul_comm]
  calc (1 / (2 * (N : ℝ))) * _ ≤ (1 / (2 * (N : ℝ))) * ((m : ℝ) * ((N - m : ℕ) : ℝ) * K ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (m : ℝ) * ((N - m : ℕ) : ℝ) / (2 * (N : ℝ)) * K ^ 2 := by ring

/-- **Sharp random-transposition Poincaré inequality on the Bernoulli slice** (ordered-pair
finite-sum form, Salez 2021):
$\mathrm{sliceVar}_{N,m}(H) \le \frac{1}{4 N} \sum_{i, j}
  \mathrm{sliceMean}_{N,m}((H \circ \tau_{ij} - H)^2)$. -/
theorem sliceVar_le_sum_swap {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) (H : (Fin N → Bool) → ℝ) :
    sliceVar N m H ≤
      (1 / (4 * (N : ℝ))) *
        ∑ i : Fin N, ∑ j : Fin N, sliceMean N m (fun l ↦ (H (swapAt i j l) - H l) ^ 2) := by
  have hch_pos : (0 : ℝ) < (Nat.choose N m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [show (1 / (4 * (N : ℝ))) *
        ∑ i : Fin N, ∑ j : Fin N, sliceMean N m (fun l ↦ (H (swapAt i j l) - H l) ^ 2) =
      (1 / (2 * (N : ℝ))) *
        ((∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard m, ∑ i ∈ A, ∑ j ∈ Aᶜ,
            (H (finsetToBool A) - H (finsetToBool (insert j (A.erase i)))) ^ 2) /
          (Nat.choose N m : ℝ)) by
    simp_rw [sliceMean_def, ← Finset.sum_div]; rw [sum_swap_sq_eq_two_mul_johnson_dirichlet]
    field_simp [hN_pos.ne', hch_pos.ne']; ring]
  simpa [sliceVar_def, sliceMean_def, sum_bernoulliSlice_eq_sum_powersetCard (M := ℝ)] using
    powersetCard_variance_le_sum_swap hN hm (fun A ↦ H (finsetToBool A))

/-- **Sharp Poincaré inequality on the Bernoulli slice** (upper-triangular sum over `i < j`). -/
theorem sliceVar_le_sum_lt_swap {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) (H : (Fin N → Bool) → ℝ) :
    sliceVar N m H ≤
      (1 / (2 * (N : ℝ))) *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
          sliceMean N m (fun l ↦ (H (swapAt i j l) - H l) ^ 2) := by
  refine (sliceVar_le_sum_swap hN hm H).trans_eq ?_
  rw [sum_ordered_eq_two_mul_sum_lt (fun i ↦ by simp [sliceMean])
    (fun i j ↦ by simp_rw [swapAt_comm i j])]; ring

/-- **Random-transposition Poincaré inequality on the Bernoulli slice** (off-diagonal average form)
for $N \ge 2$ and $m \le N$. -/
theorem sliceVar_le_random_swap {N m : ℕ} (hN : 2 ≤ N) (hm : m ≤ N) (H : (Fin N → Bool) → ℝ) :
    sliceVar N m H ≤
      (((N : ℝ) - 1) / 4) *
        ((∑ p ∈ offDiagPair N, sliceMean N m (fun l ↦ (H (swapAt p.1 p.2 l) - H l) ^ 2)) /
          ((N : ℝ) * ((N : ℝ) - 1))) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  refine (sliceVar_le_sum_swap (by omega) hm H).trans_eq ?_
  rw [sum_ordered_eq_offDiag (fun i ↦ by simp [sliceMean])]
  field_simp [show (N : ℝ) ≠ 0 by linarith, show (N : ℝ) - 1 ≠ 0 by linarith]

/-- **Measure-theoretic Poincaré inequality on the Bernoulli slice** (ordered-pair sum form). -/
theorem variance_bernoulliSlice_le_swap {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N)
    (H : (Fin N → Bool) → ℝ) :
    Var[H; bernoulliSliceMeasure N m] ≤
      (1 / (4 * (N : ℝ))) *
        ∑ i : Fin N, ∑ j : Fin N,
          ∫ l, (H (swapAt i j l) - H l) ^ 2 ∂bernoulliSliceMeasure N m := by
  rw [← sliceVar_eq_variance]; simp_rw [← sliceMean_eq_integral]; exact sliceVar_le_sum_swap hN hm H

/-- **Measure-theoretic Poincaré inequality on the Bernoulli slice** (`i < j` sum form). -/
theorem variance_bernoulliSlice_le_sum_lt_swap {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N)
    (H : (Fin N → Bool) → ℝ) :
    Var[H; bernoulliSliceMeasure N m] ≤
      (1 / (2 * (N : ℝ))) *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
          ∫ l, (H (swapAt i j l) - H l) ^ 2 ∂bernoulliSliceMeasure N m := by
  rw [← sliceVar_eq_variance]; simp_rw [← sliceMean_eq_integral]
  exact sliceVar_le_sum_lt_swap hN hm H

/-- **Random-transposition Poincaré inequality on the Bernoulli slice** (product-measure form):
for $N \ge 2$, $m \le N$, $L \sim \mathrm{Unif}(\mathcal{S}_{N, m})$ and independent
$(I, J) \sim \mathrm{Unif}\{(i, j) : i \ne j\}$,
$\mathrm{Var}(H(L)) \le \frac{N - 1}{4} \mathbb{E}[(H(L \circ \tau_{I, J}) - H(L))^2]$. -/
theorem variance_bernoulliSlice_le_random_swap {N m : ℕ} (hN : 2 ≤ N) (hm : m ≤ N)
    (H : (Fin N → Bool) → ℝ) :
    Var[H; bernoulliSliceMeasure N m] ≤
      (((N : ℝ) - 1) / 4) *
        ∫ q, (H (swapAt q.2.1 q.2.2 q.1) - H q.1) ^ 2
          ∂(bernoulliSliceMeasure N m).prod (offDiagPairMeasure N) := by
  rw [← sliceVar_eq_variance,
    integral_prod_bernoulliSlice_offDiagPair N m (fun l i j ↦ (H (swapAt i j l) - H l) ^ 2),
    Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  exact sliceVar_le_random_swap hN hm H

/-- **Hamming-weight-refined swap-Lipschitz variance bound on the Bernoulli slice**: if
$|H(l \circ \tau_{ij}) - H(l)| \le K$ on $\mathcal{S}_{N, m}$ for $i \ne j$, then
$\mathrm{sliceVar}_{N,m}(H) \le \frac{m(N - m)}{2 N} K^2$. -/
theorem sliceVar_le_mul_sub_of_swap_lipschitz {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N)
    {H : (Fin N → Bool) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hH : ∀ l ∈ bernoulliSlice N m, ∀ i j : Fin N, i ≠ j → |H (swapAt i j l) - H l| ≤ K) :
    sliceVar N m H ≤ (m : ℝ) * ((N - m : ℕ) : ℝ) / (2 * (N : ℝ)) * K ^ 2 := by
  have hpow := powersetCard_variance_le_of_swap_lipschitz hN hm hK
    (f := fun A ↦ H (finsetToBool A)) fun A hA i hi j hj ↦ by
      have hjA : j ∉ A := Finset.mem_compl.mp hj
      rw [← swapAt_finsetToBool_of_mem_of_notMem hi hjA]
      exact hH (finsetToBool A) (finsetToBool_mem_bernoulliSlice hA) i j (fun h ↦ hjA (h ▸ hi))
  simpa [sliceVar, sliceMean, sum_bernoulliSlice_eq_sum_powersetCard] using hpow

/-- **Swap-Lipschitz variance bound on the Bernoulli slice** (finite-sum form): if
$|H(l \circ \tau_{ij}) - H(l)| \le K$ on $\mathcal{S}_{N, m}$ for $i \ne j$, then
$\mathrm{sliceVar}_{N,m}(H) \le \frac{N - 1}{4} K^2$. -/
theorem sliceVar_le_of_swap_lipschitz {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N)
    {H : (Fin N → Bool) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hH : ∀ l ∈ bernoulliSlice N m, ∀ i j : Fin N, i ≠ j → |H (swapAt i j l) - H l| ≤ K) :
    sliceVar N m H ≤ (((N : ℝ) - 1) / 4) * K ^ 2 := by
  refine (sliceVar_le_mul_sub_of_swap_lipschitz hN hm hK hH).trans
    (mul_le_mul_of_nonneg_right ?_ (sq_nonneg K))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [div_le_div_iff₀ (by positivity) (by norm_num), Nat.cast_sub hm]
  rcases hN.eq_or_lt with rfl | hN2; · interval_cases m <;> norm_num
  have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  nlinarith [sq_nonneg ((N : ℝ) - 2 * (m : ℝ))]

/-- **Measure-theoretic swap-Lipschitz variance bound on the Bernoulli slice**: under the same
swap-Lipschitz bound $K$, $\mathrm{Var}(H(L)) \le \frac{N - 1}{4} K^2$. -/
theorem variance_bernoulliSlice_le_of_swap_lipschitz {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N)
    {H : (Fin N → Bool) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hH : ∀ l ∈ bernoulliSlice N m, ∀ i j : Fin N, i ≠ j → |H (swapAt i j l) - H l| ≤ K) :
    Var[H; bernoulliSliceMeasure N m] ≤ (((N : ℝ) - 1) / 4) * K ^ 2 := by
  rw [← sliceVar_eq_variance]; exact sliceVar_le_of_swap_lipschitz hN hm hK hH

end MainTheorems

/-! ### 5. Exact Sharpness and Nontrivial Separating Witnesses -/

section Sharpness

/-- **Exact equality on `bernoulliSlice N 1`**: the random-transposition Poincaré inequality holds
with equality for every observable on the weight-$1$ slice $\mathcal{S}_{N, 1}$. -/
theorem sliceVar_one_eq_sum_swap {N : ℕ} (hN : 1 ≤ N) (H : (Fin N → Bool) → ℝ) :
    sliceVar N 1 H =
      (1 / (4 * (N : ℝ))) *
        ∑ i : Fin N, ∑ j : Fin N, sliceMean N 1 (fun l ↦ (H (swapAt i j l) - H l) ^ 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hch_pos : (0 : ℝ) < (Nat.choose N 1 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hN)
  set f : Finset (Fin N) → ℝ := fun A ↦ H (finsetToBool A) - sliceMean N 1 H
  have hf_sum : ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard 1, f A = 0 := by
    rw [← sum_bernoulliSlice_eq_sum_powersetCard (M := ℝ) N 1 (fun l ↦ H l - sliceMean N 1 H),
      Finset.sum_sub_distrib, Finset.sum_const, card_bernoulliSlice, nsmul_eq_mul, sliceMean_def,
      mul_div_cancel₀ _ hch_pos.ne', sub_self]
  have hlap_eq : johnsonInner N 1 f (johnsonLap f) =
      (N : ℝ) * ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard 1, f A ^ 2 := by
    unfold johnsonInner; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun A hA ↦ by rw [johnsonLap_one_eq_mul hf_sum hA]; ring
  have hdiff : ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard 1, ∑ i ∈ A, ∑ j ∈ Aᶜ,
      (f A - f (insert j (A.erase i))) ^ 2 =
        ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard 1, ∑ i ∈ A, ∑ j ∈ Aᶜ,
          (H (finsetToBool A) - H (finsetToBool (insert j (A.erase i)))) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by simp only [f]; ring
  have h4N : (∑ i : Fin N, ∑ j : Fin N, ∑ l ∈ bernoulliSlice N 1, (H (swapAt i j l) - H l) ^ 2) =
      4 * (N : ℝ) * ∑ l ∈ bernoulliSlice N 1, (H l - sliceMean N 1 H) ^ 2 := by
    rw [sum_swap_sq_eq_two_mul_johnson_dirichlet, ← hdiff, ← johnsonInner_lap_eq_half_dirichlet,
      hlap_eq, sum_bernoulliSlice_eq_sum_powersetCard (M := ℝ) N 1]; ring
  simp_rw [sliceMean_def, ← Finset.sum_div]; rw [h4N, sliceVar_def]
  field_simp [hN_pos.ne', hch_pos.ne']

/-- Single-coordinate indicator $H_{i_0}(l) = \mathbf{1}_{l(i_0) = \mathrm{true}}$. -/
def coordIndicator {N : ℕ} (i₀ : Fin N) (l : Fin N → Bool) : ℝ := if l i₀ then 1 else 0

/-- Definitional unfolding of `ProbabilityTheory.coordIndicator`. -/
lemma coordIndicator_def {N : ℕ} (i₀ : Fin N) (l : Fin N → Bool) :
    coordIndicator i₀ l = if l i₀ then 1 else 0 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.coordIndicator`. -/
@[simp, grind =] lemma coordIndicator_apply {N : ℕ} (i₀ : Fin N) (l : Fin N → Bool) :
    coordIndicator i₀ l = if l i₀ then 1 else 0 := by rfl

/-- Exact mean of a single-coordinate indicator on `bernoulliSlice N m`: $m / N$. -/
theorem sliceMean_coordIndicator {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) (i₀ : Fin N) :
    sliceMean N m (coordIndicator i₀) = (m : ℝ) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hch_pos : (0 : ℝ) < (Nat.choose N m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hsym : ∀ j : Fin N,
      sliceMean N m (coordIndicator j) = sliceMean N m (coordIndicator i₀) := fun j ↦ by
    rw [← sliceMean_swapAt N m i₀ j (coordIndicator j)]; congr 1; ext l; simp [coordIndicator]
  have hsum : ∑ j : Fin N, sliceMean N m (coordIndicator j) = (m : ℝ) := by
    simp_rw [sliceMean, ← Finset.sum_div, div_eq_iff hch_pos.ne']; rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun l hl ↦ show ∑ j : Fin N, coordIndicator j l = (m : ℝ) by
        simp [coordIndicator, mem_bernoulliSlice.mp hl],
      Finset.sum_const, card_bernoulliSlice, nsmul_eq_mul, mul_comm]
  have hconst : ∑ j : Fin N, sliceMean N m (coordIndicator j) =
      (N : ℝ) * sliceMean N m (coordIndicator i₀) := by simp [hsym]
  rw [eq_div_iff hN_pos.ne']; linarith

/-- Exact variance of a single-coordinate indicator on `bernoulliSlice N m`:
$m (N - m) / N^2$. -/
theorem sliceVar_coordIndicator {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) (i₀ : Fin N) :
    sliceVar N m (coordIndicator i₀) = (m : ℝ) * ((N - m : ℕ) : ℝ) / (N : ℝ) ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmean := sliceMean_coordIndicator hN hm i₀
  have hexpand : ∀ l : Fin N → Bool, (coordIndicator i₀ l - (m : ℝ) / (N : ℝ)) ^ 2 =
      coordIndicator i₀ l * (1 - 2 * ((m : ℝ) / (N : ℝ))) + ((m : ℝ) / (N : ℝ)) ^ 2 := fun l ↦ by
    have : (coordIndicator i₀ l) ^ 2 = coordIndicator i₀ l := by
      cases h : l i₀ <;> simp [coordIndicator, h]
    linarith [sub_sq (coordIndicator i₀ l) ((m : ℝ) / (N : ℝ))]
  rw [sliceVar_def, hmean]
  simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.sum_mul, add_div, mul_div_right_comm,
    ← sliceMean_def, hmean, sliceMean_const hm, Nat.cast_sub hm]
  field_simp [hN_pos.ne']; ring

/-- Exact ordered-pair swap Dirichlet form on `coordIndicator i₀`: $4 m (N - m) / N$. -/
theorem sum_swap_coordIndicator {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) (i₀ : Fin N) :
    (∑ i : Fin N, ∑ j : Fin N,
        sliceMean N m (fun l ↦ (coordIndicator i₀ (swapAt i j l) - coordIndicator i₀ l) ^ 2)) =
      4 * (m : ℝ) * ((N - m : ℕ) : ℝ) / (N : ℝ) := by
  have hch_pos : (0 : ℝ) < (Nat.choose N m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hterm : ∀ l : Fin N → Bool,
      (∑ i : Fin N, ∑ j : Fin N, (coordIndicator i₀ (swapAt i j l) - coordIndicator i₀ l) ^ 2) =
        2 * ∑ j : Fin N, (coordIndicator j l - coordIndicator i₀ l) ^ 2 := fun l ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin N,
        (coordIndicator i₀ (swapAt i j l) - coordIndicator i₀ l) ^ 2 =
        ∑ i : Fin N, (coordIndicator i l - coordIndicator i₀ l) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), sub_self, zero_pow two_ne_zero, zero_add]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        Finset.sum_eq_zero fun j hj ↦ by
          simp [coordIndicator, Equiv.swap_apply_of_ne_of_ne (Finset.ne_of_mem_erase hi).symm
            (Finset.ne_of_mem_erase hj).symm], add_zero]; simp [coordIndicator]
    rw [hrest, show ∑ j : Fin N, (coordIndicator i₀ (swapAt i₀ j l) - coordIndicator i₀ l) ^ 2 =
      ∑ j : Fin N, (coordIndicator j l - coordIndicator i₀ l) ^ 2 by simp [coordIndicator], two_mul]
  have hrow : ∀ l ∈ bernoulliSlice N m,
      ∑ j : Fin N, (coordIndicator j l - coordIndicator i₀ l) ^ 2 =
        (m : ℝ) + ((N : ℝ) - 2 * (m : ℝ)) * coordIndicator i₀ l := fun l hl ↦ by
    have hsq : ∀ j : Fin N, (coordIndicator j l - coordIndicator i₀ l) ^ 2 =
        coordIndicator j l + coordIndicator i₀ l - 2 * coordIndicator j l * coordIndicator i₀ l :=
      fun j ↦ by cases h1 : l j <;> cases h2 : l i₀ <;> simp [coordIndicator, h1, h2]; norm_num
    simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, show ∑ j : Fin N, coordIndicator j l = (m : ℝ) by
        simp [coordIndicator, mem_bernoulliSlice.mp hl],
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  simp_rw [sliceMean_def, ← Finset.sum_div]
  rw [show (∑ i : Fin N, ∑ j : Fin N, ∑ l ∈ bernoulliSlice N m,
      (coordIndicator i₀ (swapAt i j l) - coordIndicator i₀ l) ^ 2) =
      ∑ l ∈ bernoulliSlice N m, ∑ i : Fin N, ∑ j : Fin N,
        (coordIndicator i₀ (swapAt i j l) - coordIndicator i₀ l) ^ 2 by
      trans ∑ i : Fin N, ∑ l ∈ bernoulliSlice N m, ∑ j : Fin N,
        (coordIndicator i₀ (swapAt i j l) - coordIndicator i₀ l) ^ 2
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      · exact Finset.sum_comm]
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_const,
    card_bernoulliSlice, nsmul_eq_mul, ← Finset.mul_sum, mul_add, add_div,
    show 2 * (((N : ℝ) - 2 * (m : ℝ)) * ∑ l ∈ bernoulliSlice N m, coordIndicator i₀ l) /
        (Nat.choose N m : ℝ) =
      2 * ((N : ℝ) - 2 * (m : ℝ)) * sliceMean N m (coordIndicator i₀) by rw [sliceMean_def]; ring,
    sliceMean_coordIndicator hN hm i₀, Nat.cast_sub hm]
  field_simp [hch_pos.ne', hN_pos.ne']; ring

/-- **Sharpness of `sliceVar_le_sum_swap`**: `coordIndicator i₀` attains exact equality for all
$N \ge 1$ and $m \le N$. -/
theorem sliceVar_coordIndicator_eq_sum_swap {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) (i₀ : Fin N) :
    sliceVar N m (coordIndicator i₀) =
      (1 / (4 * (N : ℝ))) *
        ∑ i : Fin N, ∑ j : Fin N,
          sliceMean N m (fun l ↦ (coordIndicator i₀ (swapAt i j l) - coordIndicator i₀ l) ^ 2) := by
  rw [sliceVar_coordIndicator hN hm i₀, sum_swap_coordIndicator hN hm i₀]
  field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0)]

/-- Strictly positive variance of `coordIndicator i₀` in the nondegenerate regime $1 \le m < N$. -/
theorem sliceVar_coordIndicator_pos {N m : ℕ} (hm : 1 ≤ m) (hmN : m < N) (i₀ : Fin N) :
    0 < sliceVar N m (coordIndicator i₀) := by
  rw [sliceVar_coordIndicator (by omega) hmN.le i₀]
  have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have : (0 : ℝ) < ((N - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

/-- **Sharpness of `variance_bernoulliSlice_le_random_swap`**: `coordIndicator i₀` attains exact
equality for all $N \ge 2$ and $m \le N$. -/
theorem variance_bernoulliSlice_coordIndicator_eq_random_swap {N m : ℕ} (hN : 2 ≤ N) (hm : m ≤ N)
    (i₀ : Fin N) :
    Var[coordIndicator i₀; bernoulliSliceMeasure N m] =
      (((N : ℝ) - 1) / 4) *
        ∫ q, (coordIndicator i₀ (swapAt q.2.1 q.2.2 q.1) - coordIndicator i₀ q.1) ^ 2
          ∂(bernoulliSliceMeasure N m).prod (offDiagPairMeasure N) := by
  have hN_cast : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [← sliceVar_eq_variance, sliceVar_coordIndicator_eq_sum_swap (by omega) hm i₀,
    sum_ordered_eq_offDiag (fun i ↦ by simp [sliceMean]),
    integral_prod_bernoulliSlice_offDiagPair N m
      (fun l i j ↦ (coordIndicator i₀ (swapAt i j l) - coordIndicator i₀ l) ^ 2),
    Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  field_simp [show (N : ℝ) ≠ 0 by linarith, show (N : ℝ) - 1 ≠ 0 by linarith]

/-- **Strict-inequality witness on `bernoulliSlice 4 2`**: for
$H(l) = \mathbf{1}_{l(0) \land l(1)}$,
$0 < \mathrm{sliceVar}_{4,2}(H) < \frac{1}{16}\sum_{i,j} E_{ij}$. -/
theorem exists_sliceVar_strict_lt_sum_swap :
    ∃ H : (Fin 4 → Bool) → ℝ,
      0 < sliceVar 4 2 H ∧
      sliceVar 4 2 H <
        (1 / (4 * (4 : ℝ))) *
          ∑ i : Fin 4, ∑ j : Fin 4, sliceMean 4 2 (fun l ↦ (H (swapAt i j l) - H l) ^ 2) := by
  let H : (Fin 4 → Bool) → ℝ := fun l ↦ if (l 0 && l 1) = true then 1 else 0
  have hch : (Nat.choose 4 2 : ℝ) = 6 := by exact_mod_cast (by decide : Nat.choose 4 2 = 6)
  have hsumH : ∑ l ∈ bernoulliSlice 4 2, H l = 1 := by
    have hcard : ((bernoulliSlice 4 2).filter fun l ↦ (l 0 && l 1) = true).card = 1 := by decide
    simp only [H, Finset.sum_boole, hcard, Nat.cast_one]
  have hvar : sliceVar 4 2 H = 5 / 36 := by
    rw [sliceVar_def, sliceMean_def, hsumH, hch]
    have hsq : ∀ l : Fin 4 → Bool, (H l - 1 / 6) ^ 2 = H l * (2 / 3) + 1 / 36 := fun l ↦ by
      dsimp only [H]; split_ifs <;> norm_num
    have hcard : (bernoulliSlice 4 2).card = 6 := by rw [card_bernoulliSlice]; decide
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, hcard, hsumH]
    norm_num
  have hrhs : (∑ i : Fin 4, ∑ j : Fin 4,
      sliceMean 4 2 (fun l ↦ (H (swapAt i j l) - H l) ^ 2)) = 8 / 3 := by
    simp_rw [sliceMean_def, hch, ← Finset.sum_div]
    have hdiff : ∀ i j : Fin 4, ∀ l : Fin 4 → Bool, (H (swapAt i j l) - H l) ^ 2 =
        if ((swapAt i j l 0 && swapAt i j l 1) != (l 0 && l 1)) = true then (1 : ℝ) else 0 :=
      fun i j l ↦ by
        dsimp only [H]; cases swapAt i j l 0 && swapAt i j l 1 <;> cases l 0 && l 1 <;> simp
    have hcnt : (∑ i : Fin 4, ∑ j : Fin 4, ((bernoulliSlice 4 2).filter fun l ↦
          ((swapAt i j l 0 && swapAt i j l 1) != (l 0 && l 1)) = true).card) = 16 := by decide
    have hcast : (∑ i : Fin 4, ∑ j : Fin 4, ∑ l ∈ bernoulliSlice 4 2,
        (H (swapAt i j l) - H l) ^ 2) = 16 := by
      simp_rw [hdiff, Finset.sum_boole]; exact_mod_cast hcnt
    rw [hcast]; norm_num
  exact ⟨H, by rw [hvar]; norm_num, by rw [hvar, hrhs]; norm_num⟩

end Sharpness

end ProbabilityTheory
