module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn

import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.Moments.Variance

/-!
# Two-Sample Permutation Statistics, Weight Combinatorics, and Finite-Sample Variance

Finite-sample definitions and variance identities for the two-sample difference-in-means
permutation statistic on `Fin (m + n)`:

1. **Two-sample difference-in-means and permutation weights**:
   `ProbabilityTheory.twoSampleDiffWeight`, `ProbabilityTheory.twoSampleDiffInMeans`, and
   `ProbabilityTheory.twoSamplePermCdf`, plus permutation-group symmetry identities for first
   moments, second moments, pairwise covariances, and block-overlap variances.
2. **Exact finite-sample permutation variance versus observed sampling variance**:
   For `1 ≤ m`, `1 ≤ n`, `0 < N`, and independent `L²` observations with common mean and group
   variances `σ₁²` and `σ₀²`, the permutation variance on `(uniformOn Set.univ).prod P` equals
   `(N / n) * σ₁² + (N / m) * σ₀²` (`ProbabilityTheory.variance_scaledTwoSampleDiffInMeans_perm`),
   whereas the observed (`π = 1`) sampling variance equals `(N / m) * σ₁² + (N / n) * σ₀²`
   (`ProbabilityTheory.variance_scaledTwoSampleDiffInMeans_observed`), separated at
   `N = 3, m = 1, n = 2, σ₁ = 1, σ₀ = 2` (`9 ≠ 13.5`) by
   `ProbabilityTheory.exists_observedVariance_ne_permVariance`.

## Main declarations

* `ProbabilityTheory.twoSampleDiffWeight`, `ProbabilityTheory.twoSampleDiffInMeans`,
  `ProbabilityTheory.twoSamplePermCdf`.
* `ProbabilityTheory.sum_twoSampleDiffWeight`, `ProbabilityTheory.sum_twoSampleDiffWeight_sq`,
  `ProbabilityTheory.twoSampleDiffWeight_sq_eq`,
  `ProbabilityTheory.sum_perm_twoSampleDiffWeight`,
  `ProbabilityTheory.sum_perm_twoSampleDiffWeight_sq`,
  `ProbabilityTheory.sum_perm_twoSampleDiffWeight_mul`,
  `ProbabilityTheory.sum_perm_blockOverlap_sq_le`.
* `ProbabilityTheory.variance_scaledTwoSampleDiffInMeans_observed`,
  `ProbabilityTheory.variance_scaledTwoSampleDiffInMeans_perm`,
  `ProbabilityTheory.exists_observedVariance_ne_permVariance`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Two-Sample Difference-in-Means, Weights, and Permutation Combinatorics -/

section DefinitionsAndAlgebra

/-- Signed group weight assigned to index `i : Fin (m + n)` under permutation `π`:
`m⁻¹` if `(π i).val < m` and `-n⁻¹` otherwise. -/
noncomputable def twoSampleDiffWeight (m n : ℕ) (π : Equiv.Perm (Fin (m + n)))
    (i : Fin (m + n)) : ℝ :=
  if (π i).val < m then (m : ℝ)⁻¹ else -((n : ℝ)⁻¹)

/-- Definitional unfolding of `ProbabilityTheory.twoSampleDiffWeight`. -/
theorem twoSampleDiffWeight_def (m n : ℕ) (π : Equiv.Perm (Fin (m + n))) (i : Fin (m + n)) :
    twoSampleDiffWeight m n π i = if (π i).val < m then (m : ℝ)⁻¹ else -((n : ℝ)⁻¹) := rfl

/-- Evaluation of `twoSampleDiffWeight` at the identity permutation on the first group. -/
@[simp, grind =]
theorem twoSampleDiffWeight_one_castAdd (m n : ℕ) (i : Fin m) :
    twoSampleDiffWeight m n 1 (Fin.castAdd n i) = (m : ℝ)⁻¹ := by simp [twoSampleDiffWeight, i.isLt]

/-- Evaluation of `twoSampleDiffWeight` at the identity permutation on the second group. -/
@[simp, grind =]
theorem twoSampleDiffWeight_one_natAdd (m n : ℕ) (j : Fin n) :
    twoSampleDiffWeight m n 1 (Fin.natAdd m j) = -((n : ℝ)⁻¹) := by simp [twoSampleDiffWeight]

/-- Two-sample difference in means under permutation `π : Equiv.Perm (Fin (m + n))`, comparing the
average over `{i | (π i).val < m}` against the average over `{i | m ≤ (π i).val}`. -/
noncomputable def twoSampleDiffInMeans (m n : ℕ) (π : Equiv.Perm (Fin (m + n)))
    (y : Fin (m + n) → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * (∑ i : Fin (m + n), if (π i).val < m then y i else 0) -
    (n : ℝ)⁻¹ * (∑ i : Fin (m + n), if m ≤ (π i).val then y i else 0)

/-- Definitional unfolding of `ProbabilityTheory.twoSampleDiffInMeans`. -/
theorem twoSampleDiffInMeans_def (m n : ℕ) (π : Equiv.Perm (Fin (m + n)))
    (y : Fin (m + n) → ℝ) :
    twoSampleDiffInMeans m n π y =
      (m : ℝ)⁻¹ * (∑ i : Fin (m + n), if (π i).val < m then y i else 0) -
        (n : ℝ)⁻¹ * (∑ i : Fin (m + n), if m ≤ (π i).val then y i else 0) := rfl

/-- Linear combination representation of `twoSampleDiffInMeans` via `twoSampleDiffWeight`. -/
theorem twoSampleDiffInMeans_eq_sum_mul (m n : ℕ) (π : Equiv.Perm (Fin (m + n)))
    (y : Fin (m + n) → ℝ) :
    twoSampleDiffInMeans m n π y = ∑ i : Fin (m + n), twoSampleDiffWeight m n π i * y i := by
  rw [twoSampleDiffInMeans_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [twoSampleDiffWeight_def]; split_ifs <;> [omega; ring; ring; omega]

/-- Single-factor representation of `twoSampleDiffInMeans` when `1 ≤ m`. -/
theorem twoSampleDiffInMeans_eq_inv_mul_sum {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    (π : Equiv.Perm (Fin (m + n))) (y : Fin (m + n) → ℝ) :
    twoSampleDiffInMeans m n π y =
      (m : ℝ)⁻¹ * ∑ i : Fin (m + n),
        (if (π i).val < m then (1 : ℝ) else -((m : ℝ) / (n : ℝ))) * y i := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [twoSampleDiffInMeans_eq_sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [twoSampleDiffWeight_def]
  split_ifs
  · ring
  · by_cases hn0 : n = 0
    · simp [hn0]
    · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      field_simp [hm_ne, hn_ne]

/-- Filtered-sum representation of `twoSampleDiffInMeans`. -/
theorem twoSampleDiffInMeans_eq_filter (m n : ℕ) (π : Equiv.Perm (Fin (m + n)))
    (y : Fin (m + n) → ℝ) :
    twoSampleDiffInMeans m n π y =
      (m : ℝ)⁻¹ * (∑ i ∈ Finset.univ.filter (fun i ↦ (π i).val < m), y i) -
        (n : ℝ)⁻¹ * (∑ i ∈ Finset.univ.filter (fun i ↦ m ≤ (π i).val), y i) := by
  rw [twoSampleDiffInMeans_def, Finset.sum_filter, Finset.sum_filter]

/-- At `π = 1`, `twoSampleDiffInMeans` is the observed difference of the two group sample means. -/
@[simp, grind =]
theorem twoSampleDiffInMeans_one (m n : ℕ) (y : Fin (m + n) → ℝ) :
    twoSampleDiffInMeans m n 1 y =
      (m : ℝ)⁻¹ * (∑ i : Fin m, y (Fin.castAdd n i)) -
        (n : ℝ)⁻¹ * (∑ j : Fin n, y (Fin.natAdd m j)) := by
  rw [twoSampleDiffInMeans_def, Fin.sum_univ_add, Fin.sum_univ_add]
  have h1 : ∀ i : Fin m, (if ((1 : Equiv.Perm (Fin (m + n))) (Fin.castAdd n i)).val < m then
      y (Fin.castAdd n i) else 0) = y (Fin.castAdd n i) := fun i ↦ by
    simp [Equiv.Perm.one_apply, i.isLt]
  have h2 : ∀ j : Fin n, (if ((1 : Equiv.Perm (Fin (m + n))) (Fin.natAdd m j)).val < m then
      y (Fin.natAdd m j) else 0) = 0 := fun j ↦ by simp [Equiv.Perm.one_apply]
  have h3 : ∀ i : Fin m, (if m ≤ ((1 : Equiv.Perm (Fin (m + n))) (Fin.castAdd n i)).val then
      y (Fin.castAdd n i) else 0) = 0 := fun i ↦ by
    simp [Equiv.Perm.one_apply, not_le.mpr i.isLt]
  have h4 : ∀ j : Fin n, (if m ≤ ((1 : Equiv.Perm (Fin (m + n))) (Fin.natAdd m j)).val then
      y (Fin.natAdd m j) else 0) = y (Fin.natAdd m j) := fun j ↦ by simp [Equiv.Perm.one_apply]
  simp_rw [h1, h2, h3, h4, Finset.sum_const_zero, add_zero, zero_add]

/-- Additivity of `twoSampleDiffInMeans` in the observation vector. -/
@[simp, grind =]
theorem twoSampleDiffInMeans_add (m n : ℕ) (π : Equiv.Perm (Fin (m + n)))
    (y z : Fin (m + n) → ℝ) :
    twoSampleDiffInMeans m n π (y + z) =
      twoSampleDiffInMeans m n π y + twoSampleDiffInMeans m n π z := by
  simp only [twoSampleDiffInMeans_eq_sum_mul, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Subtraction linearity of `twoSampleDiffInMeans` in the observation vector. -/
@[simp, grind =]
theorem twoSampleDiffInMeans_sub (m n : ℕ) (π : Equiv.Perm (Fin (m + n)))
    (y z : Fin (m + n) → ℝ) :
    twoSampleDiffInMeans m n π (y - z) =
      twoSampleDiffInMeans m n π y - twoSampleDiffInMeans m n π z := by
  simp only [twoSampleDiffInMeans_eq_sum_mul, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `twoSampleDiffInMeans` in the observation vector. -/
@[simp]
theorem twoSampleDiffInMeans_const_mul (m n : ℕ) (π : Equiv.Perm (Fin (m + n)))
    (c : ℝ) (y : Fin (m + n) → ℝ) :
    twoSampleDiffInMeans m n π (fun i ↦ c * y i) = c * twoSampleDiffInMeans m n π y := by
  simp only [twoSampleDiffInMeans_eq_sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma card_filter_perm_lt (m n : ℕ) (π : Equiv.Perm (Fin (m + n))) :
    (Finset.univ.filter fun i : Fin (m + n) ↦ (π i).val < m).card = m := by
  calc (Finset.univ.filter fun i : Fin (m + n) ↦ (π i).val < m).card
      = (Finset.univ : Finset (Fin m)).card :=
        Finset.card_bij (fun i hi ↦ ⟨(π i).val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ π.injective (Fin.ext (by simpa using congrArg Fin.val h)))
          fun j _ ↦ ⟨π.symm (Fin.castAdd n j), by simp, by simp⟩
    _ = m := Finset.card_fin m

private lemma card_filter_perm_ge (m n : ℕ) (π : Equiv.Perm (Fin (m + n))) :
    (Finset.univ.filter fun i : Fin (m + n) ↦ m ≤ (π i).val).card = n := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (m + n))))
    (p := fun i ↦ (π i).val < m)
  simp only [Finset.card_univ, Fintype.card_fin, not_lt, card_filter_perm_lt] at h; omega

/-- Constant shifts vanish under `twoSampleDiffInMeans` when `1 ≤ m` and `1 ≤ n`. -/
@[simp]
theorem twoSampleDiffInMeans_const {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (π : Equiv.Perm (Fin (m + n))) (c : ℝ) :
    twoSampleDiffInMeans m n π (fun _ ↦ c) = 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [twoSampleDiffInMeans_eq_filter, Finset.sum_const, Finset.sum_const,
    card_filter_perm_lt, card_filter_perm_ge, nsmul_eq_mul, nsmul_eq_mul,
    inv_mul_cancel_left₀ hm_ne, inv_mul_cancel_left₀ hn_ne, sub_self]

/-- Subtracting a common constant from all coordinates leaves `twoSampleDiffInMeans` unchanged when
`1 ≤ m` and `1 ≤ n`. -/
theorem twoSampleDiffInMeans_sub_const {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (π : Equiv.Perm (Fin (m + n))) (y : Fin (m + n) → ℝ) (c : ℝ) :
    twoSampleDiffInMeans m n π (fun i ↦ y i - c) = twoSampleDiffInMeans m n π y := by
  change twoSampleDiffInMeans m n π (y - fun _ ↦ c) = _
  rw [twoSampleDiffInMeans_sub, twoSampleDiffInMeans_const hm hn, sub_zero]

/-- Empirical permutation cumulative distribution function of the `√N`-scaled two-sample
difference in means at threshold `b` for data vector `y : Fin (m + n) → ℝ`. -/
noncomputable def twoSamplePermCdf (m n : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin (m + n)))] (N : ℝ) (y : Fin (m + n) → ℝ) (b : ℝ) : ℝ :=
  (uniformOn (Set.univ : Set (Equiv.Perm (Fin (m + n))))).real
    {π | √N * twoSampleDiffInMeans m n π y ≤ b}

/-- Definitional unfolding of `ProbabilityTheory.twoSamplePermCdf`. -/
theorem twoSamplePermCdf_def (m n : ℕ) [MeasurableSpace (Equiv.Perm (Fin (m + n)))]
    (N : ℝ) (y : Fin (m + n) → ℝ) (b : ℝ) :
    twoSamplePermCdf m n N y b =
      (uniformOn (Set.univ : Set (Equiv.Perm (Fin (m + n))))).real
        {π | √N * twoSampleDiffInMeans m n π y ≤ b} := rfl

/-- `twoSamplePermCdf` takes values in `[0, 1]`. -/
theorem twoSamplePermCdf_mem_Icc (m n : ℕ) [MeasurableSpace (Equiv.Perm (Fin (m + n)))]
    [MeasurableSingletonClass (Equiv.Perm (Fin (m + n)))] (N : ℝ) (y : Fin (m + n) → ℝ)
    (b : ℝ) : twoSamplePermCdf m n N y b ∈ Set.Icc (0 : ℝ) 1 := by
  let _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Equiv.Perm (Fin (m + n))))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Monotonicity of `twoSamplePermCdf` in the threshold `b`. -/
theorem monotone_twoSamplePermCdf (m n : ℕ) [MeasurableSpace (Equiv.Perm (Fin (m + n)))]
    (N : ℝ) (y : Fin (m + n) → ℝ) : Monotone (twoSamplePermCdf m n N y) :=
  fun _ _ hb ↦ measureReal_mono fun _ hπ ↦ le_trans hπ hb

/-- Finite-group cardinality ratio expression for `twoSamplePermCdf`. -/
theorem twoSamplePermCdf_eq_card_div (m n : ℕ) [MeasurableSpace (Equiv.Perm (Fin (m + n)))]
    [MeasurableSingletonClass (Equiv.Perm (Fin (m + n)))] (N : ℝ) (y : Fin (m + n) → ℝ)
    (b : ℝ) :
    twoSamplePermCdf m n N y b =
      ((Finset.univ.filter fun π : Equiv.Perm (Fin (m + n)) ↦
          √N * twoSampleDiffInMeans m n π y ≤ b).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin (m + n))) : ℝ) := by
  classical
  rw [twoSamplePermCdf_def, show {π : Equiv.Perm (Fin (m + n)) |
      √N * twoSampleDiffInMeans m n π y ≤ b} =
    ((Finset.univ.filter fun π : Equiv.Perm (Fin (m + n)) ↦
      √N * twoSampleDiffInMeans m n π y ≤ b : Finset (Equiv.Perm (Fin (m + n)))) :
      Set (Equiv.Perm (Fin (m + n)))) from by ext π; simp,
    Finset.uniformOn_univ_real_finset]

/-- Sum of `twoSampleDiffWeight m n π i` over all `i` vanishes whenever `1 ≤ m` and `1 ≤ n`. -/
theorem sum_twoSampleDiffWeight {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (π : Equiv.Perm (Fin (m + n))) :
    ∑ i : Fin (m + n), twoSampleDiffWeight m n π i = 0 := by
  simpa only [twoSampleDiffInMeans_eq_sum_mul, mul_one] using twoSampleDiffInMeans_const hm hn π 1

/-- Sum of squares `∑ i, twoSampleDiffWeight m n π i ^ 2` equals `m⁻¹ + n⁻¹` for every `π`. -/
theorem sum_twoSampleDiffWeight_sq (m n : ℕ) (π : Equiv.Perm (Fin (m + n))) :
    ∑ i : Fin (m + n), twoSampleDiffWeight m n π i ^ 2 = (m : ℝ)⁻¹ + (n : ℝ)⁻¹ := by
  have hsplit : ∑ i : Fin (m + n), twoSampleDiffWeight m n π i ^ 2 =
      (∑ _ ∈ Finset.univ.filter (fun i : Fin (m + n) ↦ (π i).val < m), ((m : ℝ)⁻¹) ^ 2) +
        (∑ _ ∈ Finset.univ.filter (fun i : Fin (m + n) ↦ m ≤ (π i).val), ((n : ℝ)⁻¹) ^ 2) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [twoSampleDiffWeight_def]; split_ifs <;> [omega; simp; simp; omega]
  rw [hsplit, Finset.sum_const, Finset.sum_const, card_filter_perm_lt, card_filter_perm_ge,
    nsmul_eq_mul, nsmul_eq_mul]
  rcases eq_or_ne m 0 with rfl | hm0 <;> rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0; simp; field_simp [hn_ne]
  · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0; simp; field_simp [hm_ne]
  · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    field_simp [hm_ne, hn_ne]

/-- Expresses `twoSampleDiffWeight m n π i ^ 2` linearly in the group-1 indicator
`if (π i).val < m then (1 : ℝ) else 0`. -/
theorem twoSampleDiffWeight_sq_eq (m n : ℕ) (π : Equiv.Perm (Fin (m + n))) (i : Fin (m + n)) :
    twoSampleDiffWeight m n π i ^ 2 =
      (n : ℝ)⁻¹ ^ 2 + ((m : ℝ)⁻¹ ^ 2 - (n : ℝ)⁻¹ ^ 2) *
        (if (π i).val < m then (1 : ℝ) else 0) := by
  rw [twoSampleDiffWeight_def]; split_ifs <;> ring

private lemma sum_perm_coord_avg {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (f : Fin (m + n) → ℝ)
    (c : ℝ) (hsum : ∀ π : Equiv.Perm (Fin (m + n)), ∑ i : Fin (m + n), f (π i) = c)
    (i : Fin (m + n)) :
    (Fintype.card (Equiv.Perm (Fin (m + n))) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Fin (m + n)), f (π i) = c / ((m + n : ℕ) : ℝ) := by
  have hmn_ne : ((m + n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard_ne : (Fintype.card (Equiv.Perm (Fin (m + n))) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hinv (i' : Fin (m + n)) :
      ∑ π : Equiv.Perm (Fin (m + n)), f (π i) = ∑ π : Equiv.Perm (Fin (m + n)), f (π i') :=
    Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i i'))
      (fun π ↦ f (π i)) (fun π ↦ f (π i')) fun π ↦ by simp [Equiv.Perm.mul_apply]
  have htot : ((m + n : ℕ) : ℝ) * ∑ π : Equiv.Perm (Fin (m + n)), f (π i) =
      (Fintype.card (Equiv.Perm (Fin (m + n))) : ℝ) * c := by
    calc ((m + n : ℕ) : ℝ) * ∑ π : Equiv.Perm (Fin (m + n)), f (π i)
        = ∑ _i' : Fin (m + n), ∑ π : Equiv.Perm (Fin (m + n)), f (π i) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ i' : Fin (m + n), ∑ π : Equiv.Perm (Fin (m + n)), f (π i') :=
          Finset.sum_congr rfl fun i' _ ↦ hinv i'
      _ = ∑ π : Equiv.Perm (Fin (m + n)), ∑ i' : Fin (m + n), f (π i') := Finset.sum_comm
      _ = _ := by simp_rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [eq_div_iff hmn_ne, mul_right_comm, mul_assoc, htot, ← mul_assoc, inv_mul_cancel₀ hcard_ne,
    one_mul]

private lemma sum_perm_pair_avg {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (f : Fin (m + n) → ℝ)
    (c s₂ : ℝ) (hsum : ∀ π : Equiv.Perm (Fin (m + n)), ∑ i : Fin (m + n), f (π i) = c)
    (hsum2 : ∀ π : Equiv.Perm (Fin (m + n)), ∑ i : Fin (m + n), f (π i) ^ 2 = s₂)
    {i j : Fin (m + n)} (hij : i ≠ j) :
    (Fintype.card (Equiv.Perm (Fin (m + n))) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Fin (m + n)), f (π i) * f (π j) =
      (c * (c / ((m + n : ℕ) : ℝ)) - s₂ / ((m + n : ℕ) : ℝ)) / ((m + n - 1 : ℕ) : ℝ) := by
  have hsub_pos : (0 : ℝ) < (m + n - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hconst (j' : Fin (m + n)) (hj' : j' ≠ i) :
      ∑ π : Equiv.Perm (Fin (m + n)), f (π i) * f (π j) =
        ∑ π : Equiv.Perm (Fin (m + n)), f (π i) * f (π j') :=
    Fintype.sum_equiv (Equiv.mulRight (Equiv.swap j j'))
      (fun π ↦ f (π i) * f (π j)) (fun π ↦ f (π i) * f (π j')) fun π ↦ by
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hij hj'.symm]
  have havg1 := sum_perm_coord_avg hm hn f c hsum i
  have havg2 := sum_perm_coord_avg hm hn (fun u ↦ f u ^ 2) s₂ hsum2 i
  have htot : (∑ π : Equiv.Perm (Fin (m + n)), f (π i) ^ 2) +
      ((m + n - 1 : ℕ) : ℝ) * ∑ π : Equiv.Perm (Fin (m + n)), f (π i) * f (π j) =
      c * ∑ π : Equiv.Perm (Fin (m + n)), f (π i) := by
    have h0 : ∑ π : Equiv.Perm (Fin (m + n)), f (π i) * ∑ j', f (π j') =
        c * ∑ π : Equiv.Perm (Fin (m + n)), f (π i) := by
      simp_rw [hsum, ← Finset.sum_mul, mul_comm _ c]
    rw [Finset.sum_congr rfl fun π _ ↦ Finset.mul_sum (Finset.univ : Finset (Fin (m + n)))
      (fun j' ↦ f (π j')) (f (π i))] at h0
    rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at h0
    have herase : ∑ j' ∈ Finset.univ.erase i,
        ∑ π : Equiv.Perm (Fin (m + n)), f (π i) * f (π j') =
        ((m + n - 1 : ℕ) : ℝ) * ∑ π : Equiv.Perm (Fin (m + n)), f (π i) * f (π j) :=
      calc ∑ j' ∈ Finset.univ.erase i, ∑ π : Equiv.Perm (Fin (m + n)), f (π i) * f (π j')
          = ∑ _j' ∈ Finset.univ.erase i, ∑ π : Equiv.Perm (Fin (m + n)), f (π i) * f (π j) :=
            Finset.sum_congr rfl fun j' hj' ↦ (hconst j' (Finset.mem_erase.mp hj').1).symm
        _ = ((m + n - 1 : ℕ) : ℝ) * ∑ π : Equiv.Perm (Fin (m + n)), f (π i) * f (π j) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
    simpa only [sq, herase] using h0
  have hmul : ((m + n - 1 : ℕ) : ℝ) *
      ((Fintype.card (Equiv.Perm (Fin (m + n))) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin (m + n)), f (π i) * f (π j)) =
      c * (c / ((m + n : ℕ) : ℝ)) - s₂ / ((m + n : ℕ) : ℝ) := by
    have h1 : ((m + n - 1 : ℕ) : ℝ) * ∑ π : Equiv.Perm (Fin (m + n)), f (π i) * f (π j) =
        c * ∑ π : Equiv.Perm (Fin (m + n)), f (π i) -
          ∑ π : Equiv.Perm (Fin (m + n)), f (π i) ^ 2 := by linarith
    rw [mul_left_comm, h1, mul_sub, mul_left_comm _ c, havg1, havg2]
  exact eq_div_of_mul_eq hsub_pos.ne' (mul_comm _ _ |>.trans hmul)

/-- Mean of `twoSampleDiffWeight m n π i` over all permutations `π` vanishes when `1 ≤ m` and
`1 ≤ n`. -/
theorem sum_perm_twoSampleDiffWeight {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (i : Fin (m + n)) :
    ∑ π : Equiv.Perm (Fin (m + n)), twoSampleDiffWeight m n π i = 0 := by
  have h := sum_perm_coord_avg hm hn
    (fun j : Fin (m + n) ↦ if j.val < m then (m : ℝ)⁻¹ else -((n : ℝ)⁻¹)) 0
    (sum_twoSampleDiffWeight hm hn) i
  rw [zero_div, mul_eq_zero] at h
  exact h.resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

/-- Average of `twoSampleDiffWeight m n π i ^ 2` over all permutations equals `(m * n)⁻¹`. -/
theorem sum_perm_twoSampleDiffWeight_sq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (i : Fin (m + n)) :
    (Fintype.card (Equiv.Perm (Fin (m + n))) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Fin (m + n)), twoSampleDiffWeight m n π i ^ 2 = ((m : ℝ) * (n : ℝ))⁻¹ := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmn_ne : ((m + n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine (sum_perm_coord_avg hm hn
    (fun j : Fin (m + n) ↦ (if j.val < m then (m : ℝ)⁻¹ else -((n : ℝ)⁻¹)) ^ 2)
    ((m : ℝ)⁻¹ + (n : ℝ)⁻¹) (sum_twoSampleDiffWeight_sq m n) i).trans ?_
  push_cast; field_simp [hm_ne, hn_ne, hmn_ne]; ring

/-- Average of `twoSampleDiffWeight m n π i * twoSampleDiffWeight m n π j` (`i ≠ j`) over all
permutations equals `-(m * n * (m + n - 1))⁻¹`. -/
theorem sum_perm_twoSampleDiffWeight_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {i j : Fin (m + n)} (hij : i ≠ j) :
    (Fintype.card (Equiv.Perm (Fin (m + n))) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Fin (m + n)), twoSampleDiffWeight m n π i * twoSampleDiffWeight m n π j =
      -((m : ℝ) * (n : ℝ) * ((m : ℝ) + (n : ℝ) - 1))⁻¹ := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmn_ne : ((m + n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub_ne : (m : ℝ) + (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) + (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + n)
    linarith
  have hsub_cast : ((m + n - 1 : ℕ) : ℝ) = (m : ℝ) + (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  refine (sum_perm_pair_avg hm hn
    (fun u : Fin (m + n) ↦ if u.val < m then (m : ℝ)⁻¹ else -((n : ℝ)⁻¹))
    0 ((m : ℝ)⁻¹ +
      (n : ℝ)⁻¹) (sum_twoSampleDiffWeight hm hn) (sum_twoSampleDiffWeight_sq m n) hij).trans ?_
  rw [hsub_cast]; push_cast
  field_simp [hm_ne, hn_ne, hmn_ne, hsub_ne]; ring

/-- Under uniform permutations, the block-overlap count
`∑ i : Fin m, if (π (Fin.castAdd n i)).val < m then (1 : ℝ) else 0` has second moment around its
mean `m² / (m + n)` bounded above by `m`. -/
theorem sum_perm_blockOverlap_sq_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (Fintype.card (Equiv.Perm (Fin (m + n))) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Fin (m + n)),
        (∑ i : Fin m, (if (π (Fin.castAdd n i)).val < m then (1 : ℝ) else 0) -
          (m : ℝ) ^ 2 / ((m : ℝ) + (n : ℝ))) ^ 2 ≤ (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmn_pos : (0 : ℝ) < (m : ℝ) + n := by positivity
  let q : ℝ := (m : ℝ) / ((m : ℝ) + n)
  have hq_mem : q ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hmn_pos).mpr (by linarith)⟩
  let ind : Fin (m + n) → ℝ := fun u ↦ if u.val < m then 1 else 0
  have hsum_ind (π : Equiv.Perm (Fin (m + n))) : ∑ i : Fin (m + n), ind (π i) = m := by
    simp only [ind, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_filter_perm_lt]
  have hsum2 (π : Equiv.Perm (Fin (m + n))) : ∑ i : Fin (m + n), ind (π i) ^ 2 = m := by
    simpa only [show ∀ u, ind u ^ 2 = ind u from fun u ↦ by dsimp only [ind]; split_ifs <;> ring]
      using hsum_ind π
  have havg1 (i : Fin (m + n)) :
      (Fintype.card (Equiv.Perm (Fin (m + n))) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin (m + n)), ind (π i) = q := by
    simpa [q] using sum_perm_coord_avg hm hn ind m hsum_ind i
  have havg2 {i j : Fin (m + n)} (hij : i ≠ j) :
      (Fintype.card (Equiv.Perm (Fin (m + n))) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin (m + n)), ind (π i) * ind (π j) ≤ q ^ 2 := by
    rw [sum_perm_pair_avg hm hn ind m m hsum_ind hsum2 hij]
    have hsub_cast : ((m + n - 1 : ℕ) : ℝ) = (m : ℝ) + (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have hsub_pos : (0 : ℝ) < (m : ℝ) + n - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) + (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + n)
      linarith
    rw [hsub_cast]; push_cast
    dsimp only [q]
    rw [div_pow, div_le_div_iff₀ hsub_pos (sq_pos_of_pos hmn_pos)]
    have hle : ((m : ℝ) * ((m : ℝ) / ((m : ℝ) + n)) - (m : ℝ) / ((m : ℝ) + n)) *
        ((m : ℝ) + n) ^ 2 ≤ (m : ℝ) ^ 2 * ((m : ℝ) + n - 1) := by
      rw [show ((m : ℝ) * ((m : ℝ) / ((m : ℝ) + n)) - (m : ℝ) / ((m : ℝ) + n)) *
          ((m : ℝ) + n) ^ 2 = ((m : ℝ) - 1) * (m : ℝ) * ((m : ℝ) + n) by
            field_simp [hmn_pos.ne']]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact hle
  have hexp (π : Equiv.Perm (Fin (m + n))) :
      (∑ i : Fin m, ind (π (Fin.castAdd n i)) - (m : ℝ) ^ 2 / ((m : ℝ) + n)) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, (ind (π (Fin.castAdd n i)) * ind (π (Fin.castAdd n j)) -
          q * ind (π (Fin.castAdd n i)) - q * ind (π (Fin.castAdd n j)) + q ^ 2) := by
    rw [show (m : ℝ) ^ 2 / ((m : ℝ) + n) = ∑ _i : Fin m, q by
        simp [q, Finset.card_univ]; ring,
      ← Finset.sum_sub_distrib, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  change (Fintype.card (Equiv.Perm (Fin (m + n))) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Fin (m + n)),
        (∑ i : Fin m, ind (π (Fin.castAdd n i)) - (m : ℝ) ^ 2 / ((m : ℝ) + n)) ^ 2 ≤ m
  simp_rw [hexp]
  rw [Finset.sum_comm, Finset.mul_sum]
  calc ∑ i : Fin m, (Fintype.card (Equiv.Perm (Fin (m + n))) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin (m + n)), ∑ j : Fin m,
          (ind (π (Fin.castAdd n i)) * ind (π (Fin.castAdd n j)) -
            q * ind (π (Fin.castAdd n i)) - q * ind (π (Fin.castAdd n j)) + q ^ 2)
      = ∑ i : Fin m, ∑ j : Fin m,
          ((Fintype.card (Equiv.Perm (Fin (m + n))) : ℝ)⁻¹ *
            ∑ π : Equiv.Perm (Fin (m + n)),
              ind (π (Fin.castAdd n i)) * ind (π (Fin.castAdd n j)) - q ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hcard_ne : (Fintype.card (Equiv.Perm (Fin (m + n))) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          have hq1 : ∑ π : Equiv.Perm (Fin (m + n)), q * ind (π (Fin.castAdd n i)) =
              q * ∑ π : Equiv.Perm (Fin (m + n)), ind (π (Fin.castAdd n i)) :=
            (Finset.mul_sum _ _ _).symm
          have hq2 : ∑ π : Equiv.Perm (Fin (m + n)), q * ind (π (Fin.castAdd n j)) =
              q * ∑ π : Equiv.Perm (Fin (m + n)), ind (π (Fin.castAdd n j)) :=
            (Finset.mul_sum _ _ _).symm
          have ha := havg1 (Fin.castAdd n i)
          have hb := havg1 (Fin.castAdd n j)
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
          rw [hq1, hq2, mul_add, mul_sub, mul_sub,
            show (Fintype.card (Equiv.Perm (Fin (m + n))) : ℝ)⁻¹ *
              (q * ∑ π : Equiv.Perm (Fin (m + n)), ind (π (Fin.castAdd n i))) =
              q * ((Fintype.card (Equiv.Perm (Fin (m + n))) : ℝ)⁻¹ *
                ∑ π : Equiv.Perm (Fin (m + n)), ind (π (Fin.castAdd n i))) by ring,
            show (Fintype.card (Equiv.Perm (Fin (m + n))) : ℝ)⁻¹ *
              (q * ∑ π : Equiv.Perm (Fin (m + n)), ind (π (Fin.castAdd n j))) =
              q * ((Fintype.card (Equiv.Perm (Fin (m + n))) : ℝ)⁻¹ *
                ∑ π : Equiv.Perm (Fin (m + n)), ind (π (Fin.castAdd n j))) by ring,
            ha, hb, inv_mul_cancel_left₀ hcard_ne]
          ring
    _ ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          have hd : (Fintype.card (Equiv.Perm (Fin (m + n))) : ℝ)⁻¹ *
              ∑ π : Equiv.Perm (Fin (m + n)),
                ind (π (Fin.castAdd n i)) * ind (π (Fin.castAdd n i)) - q ^ 2 ≤ 1 := by
            have hsq (π : Equiv.Perm (Fin (m + n))) :
                ind (π (Fin.castAdd n i)) * ind (π (Fin.castAdd n i)) =
                  ind (π (Fin.castAdd n i)) := by dsimp only [ind]; split_ifs <;> ring
            simp_rw [hsq, havg1]; nlinarith [hq_mem.1, hq_mem.2]
          have hoff : ∑ j ∈ Finset.univ.erase i,
              ((Fintype.card (Equiv.Perm (Fin (m + n))) : ℝ)⁻¹ *
                ∑ π : Equiv.Perm (Fin (m + n)),
                  ind (π (Fin.castAdd n i)) * ind (π (Fin.castAdd n j)) - q ^ 2) ≤ 0 :=
            Finset.sum_nonpos fun j hj ↦ sub_nonpos.mpr <| havg2 fun heq ↦
              (Finset.mem_erase.mp hj).1 (Fin.ext (congrArg Fin.val heq).symm)
          linarith
    _ = m := by simp

end DefinitionsAndAlgebra

/-! ### 2. Exact Finite-Sample Permutation Variance vs Observed Variance -/

section FiniteSampleVariance

private lemma memLp_two_finset_sum {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma memLp_two_prod_sum {α Ω ι : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    (μ : Measure α) [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype ι] (w : α → ι → ℝ) (hw : ∀ i, Measurable (fun a ↦ w a i))
    {C : ℝ} (hC : ∀ a i, |w a i| ≤ C) (c : ℝ)
    {Y : ι → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P) :
    MemLp (fun p : α × Ω ↦ c * ∑ i : ι, w p.1 i * Y i p.2) 2 (μ.prod P) := by
  have hterm (i : ι) : MemLp (fun p : α × Ω ↦ w p.1 i * Y i p.2) 2 (μ.prod P) := by
    have h1 : Measurable (fun p : α × Ω ↦ w p.1 i) := (hw i).comp measurable_fst
    have h2 : AEMeasurable (fun p : α × Ω ↦ Y i p.2) (μ.prod P) :=
      (hY i).aemeasurable.comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving
    have hprod : MemLp (fun p : α × Ω ↦ C * (Y i ∘ Prod.snd) p) 2 (μ.prod P) :=
      ((hY i).comp_measurePreserving measurePreserving_snd).const_mul C
    refine hprod.mono (h1.aemeasurable.mul h2).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    simp only [Real.norm_eq_abs, Function.comp_apply, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hC p.1 i).trans (le_abs_self C)) (abs_nonneg _)
  exact (memLp_two_finset_sum Finset.univ (fun i (p : α × Ω) ↦ w p.1 i * Y i p.2)
    fun i _ ↦ hterm i).const_mul c

private lemma memLp_two_perm_scaledDiff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin (m + n)))]
    [MeasurableSingletonClass (Equiv.Perm (Fin (m + n)))]
    (N : ℝ) {Y : Fin (m + n) → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P) :
    MemLp (fun p : Equiv.Perm (Fin (m + n)) × Ω ↦
        √N * twoSampleDiffInMeans m n p.1 (fun i ↦ Y i p.2)) 2
      ((uniformOn (Set.univ : Set (Equiv.Perm (Fin (m + n))))).prod P) := by
  have _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Equiv.Perm (Fin (m + n))))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [show (fun p : Equiv.Perm (Fin (m + n)) × Ω ↦
        √N * twoSampleDiffInMeans m n p.1 (fun i ↦ Y i p.2)) =
      fun p ↦ √N * ∑ i : Fin (m + n), twoSampleDiffWeight m n p.1 i * Y i p.2 from
    funext fun p ↦ by rw [twoSampleDiffInMeans_eq_sum_mul]]
  exact memLp_two_prod_sum (uniformOn (Set.univ : Set (Equiv.Perm (Fin (m + n)))))
    (twoSampleDiffWeight m n) (fun i ↦ measurable_of_finite _) (C := max ((m : ℝ)⁻¹) ((n : ℝ)⁻¹))
    (fun π i ↦ by
      rw [twoSampleDiffWeight_def]; split_ifs
      · rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]; exact le_max_left _ _
      · rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]; exact le_max_right _ _)
    (√N) hY

/-- Exact finite-sample variance of the observed (`π = 1`) `√N`-scaled two-sample difference in
means for independent `L²` observations with group variances `σ₁²` and `σ₀²`. -/
theorem variance_scaledTwoSampleDiffInMeans_observed
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {N : ℝ} (hN : 0 < N)
    {Y : Fin (m + n) → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P) (hindep : iIndepFun Y P)
    {σ₁ σ₀ : ℝ}
    (hvar₁ : ∀ i : Fin (m + n), i.val < m → Var[Y i; P] = σ₁ ^ 2)
    (hvar₀ : ∀ i : Fin (m + n), m ≤ i.val → Var[Y i; P] = σ₀ ^ 2) :
    Var[fun ω ↦ √N * twoSampleDiffInMeans m n 1 (fun i ↦ Y i ω); P] =
      (N / (m : ℝ)) * σ₁ ^ 2 + (N / (n : ℝ)) * σ₀ ^ 2 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (fun ω ↦ √N * twoSampleDiffInMeans m n 1 (fun i ↦ Y i ω)) =
      fun ω ↦ √N * ∑ i : Fin (m + n), twoSampleDiffWeight m n 1 i * Y i ω from
      funext fun ω ↦ by rw [twoSampleDiffInMeans_eq_sum_mul],
    variance_const_mul, Real.sq_sqrt hN.le,
    TauCeti.Probability.variance_weighted_coordinate_sum _ hY (fun _ _ hij ↦ hindep.indepFun hij),
    Fin.sum_univ_add]
  have h1 : ∑ i : Fin m, twoSampleDiffWeight m n 1 (Fin.castAdd n i) ^ 2 *
      Var[Y (Fin.castAdd n i); P] = (m : ℝ)⁻¹ * σ₁ ^ 2 := by
    simp_rw [twoSampleDiffWeight_one_castAdd]
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [hvar₁ (Fin.castAdd n i) i.isLt],
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow]
    field_simp [hm_ne]
  have h0 : ∑ j : Fin n, twoSampleDiffWeight m n 1 (Fin.natAdd m j) ^ 2 *
      Var[Y (Fin.natAdd m j); P] = (n : ℝ)⁻¹ * σ₀ ^ 2 := by
    simp_rw [twoSampleDiffWeight_one_natAdd, neg_sq]
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [hvar₀ (Fin.natAdd m j) (by simp)],
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow]
    field_simp [hn_ne]
  rw [h1, h0, mul_add]
  simp only [div_eq_mul_inv]; ring

/-- **Exact finite-sample permutation variance**:
for `1 ≤ m`, `1 ≤ n`, `0 < N`, independent `L²` observations `Y : Fin (m + n) → Ω → ℝ` with equal
mean `μ`, variance `σ₁²` on `i < m` and `σ₀²` on `m ≤ i`, the variance of
`√N * twoSampleDiffInMeans m n p.1 (fun i ↦ Y i p.2)` on `(uniformOn Set.univ).prod P` equals
`(N / n) * σ₁² + (N / m) * σ₀²`. -/
theorem variance_scaledTwoSampleDiffInMeans_perm
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [MeasurableSpace (Equiv.Perm (Fin (m + n)))]
    [MeasurableSingletonClass (Equiv.Perm (Fin (m + n)))]
    {N : ℝ} (hN : 0 < N)
    {Y : Fin (m + n) → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P) (hindep : iIndepFun Y P)
    {μ : ℝ} (hmean : ∀ i, ∫ ω, Y i ω ∂P = μ)
    {σ₁ σ₀ : ℝ}
    (hvar₁ : ∀ i : Fin (m + n), i.val < m → Var[Y i; P] = σ₁ ^ 2)
    (hvar₀ : ∀ i : Fin (m + n), m ≤ i.val → Var[Y i; P] = σ₀ ^ 2) :
    Var[fun p : Equiv.Perm (Fin (m + n)) × Ω ↦
      √N * twoSampleDiffInMeans m n p.1 (fun i ↦ Y i p.2);
      (uniformOn (Set.univ : Set (Equiv.Perm (Fin (m + n))))).prod P] =
      (N / (n : ℝ)) * σ₁ ^ 2 + (N / (m : ℝ)) * σ₀ ^ 2 := by
  let μπ : Measure (Equiv.Perm (Fin (m + n))) := uniformOn Set.univ
  have _ : IsProbabilityMeasure μπ :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let F : Equiv.Perm (Fin (m + n)) × Ω → ℝ := fun p ↦
    √N * twoSampleDiffInMeans m n p.1 (fun i ↦ Y i p.2)
  have hF_mem : MemLp F 2 (μπ.prod P) := memLp_two_perm_scaledDiff N hY
  have hslice_mean (π : Equiv.Perm (Fin (m + n))) : ∫ ω, F (π, ω) ∂P = 0 := by
    rw [show (fun ω ↦ F (π, ω)) =
        fun ω ↦ √N * ∑ i : Fin (m + n), twoSampleDiffWeight m n π i * Y i ω from
        funext fun ω ↦ by dsimp only [F]; rw [twoSampleDiffInMeans_eq_sum_mul],
      integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
        ((hY i).integrable one_le_two).const_mul _]
    simp_rw [integral_const_mul, hmean, ← Finset.sum_mul, sum_twoSampleDiffWeight hm hn π, zero_mul,
      mul_zero]
  have hF_mean : ∫ p, F p ∂(μπ.prod P) = 0 := by
    rw [integral_prod F (hF_mem.integrable one_le_two)]; simp_rw [hslice_mean, integral_zero]
  have hslice_sq (π : Equiv.Perm (Fin (m + n))) :
      ∫ ω, F (π, ω) ^ 2 ∂P =
        N * ∑ i : Fin (m + n), twoSampleDiffWeight m n π i ^ 2 * Var[Y i; P] := by
    have hrew : (fun ω ↦ F (π, ω)) =
        fun ω ↦ √N * ∑ i : Fin (m + n), twoSampleDiffWeight m n π i * Y i ω :=
      funext fun ω ↦ by dsimp only [F]; rw [twoSampleDiffInMeans_eq_sum_mul]
    have hmem_slice : MemLp (fun ω ↦ F (π, ω)) 2 P := by
      rw [hrew]
      exact MemLp.const_mul (memLp_two_finset_sum Finset.univ
        (fun i ω ↦ twoSampleDiffWeight m n π i * Y i ω) fun i _ ↦ (hY i).const_mul _) _
    have hvar_eq : ∫ ω, F (π, ω) ^ 2 ∂P = Var[fun ω ↦ F (π, ω); P] := by
      rw [variance_eq_sub hmem_slice, hslice_mean π, zero_pow two_ne_zero, sub_zero]; rfl
    rw [hvar_eq, hrew, variance_const_mul, Real.sq_sqrt hN.le,
      TauCeti.Probability.variance_weighted_coordinate_sum _ hY (fun _ _ hij ↦ hindep.indepFun hij)]
  rw [variance_eq_sub hF_mem, hF_mean, zero_pow two_ne_zero, sub_zero]
  change ∫ p, F p ^ 2 ∂(μπ.prod P) = _
  rw [integral_prod _ hF_mem.integrable_sq]; simp_rw [hslice_sq]
  rw [TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul, ← Finset.mul_sum, Finset.sum_comm]
  have hterm_eq (i : Fin (m + n)) :
      (∑ π : Equiv.Perm (Fin (m + n)), twoSampleDiffWeight m n π i ^ 2 * Var[Y i; P]) =
        (∑ π : Equiv.Perm (Fin (m + n)), twoSampleDiffWeight m n π i ^ 2) * Var[Y i; P] :=
    (Finset.sum_mul _ _ _).symm
  have hrew : (Fintype.card (Equiv.Perm (Fin (m + n))) : ℝ)⁻¹ *
      (N * ∑ i : Fin (m + n), ∑ π : Equiv.Perm (Fin (m + n)),
        twoSampleDiffWeight m n π i ^ 2 * Var[Y i; P]) =
      N * ∑ i : Fin (m + n),
        ((Fintype.card (Equiv.Perm (Fin (m + n))) : ℝ)⁻¹ *
          ∑ π : Equiv.Perm (Fin (m + n)), twoSampleDiffWeight m n π i ^ 2) * Var[Y i; P] := by
    rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hterm_eq i]
    ring
  rw [hrew]
  simp_rw [sum_perm_twoSampleDiffWeight_sq hm hn, ← Finset.mul_sum, Fin.sum_univ_add]
  have h1 : ∑ i : Fin m, Var[Y (Fin.castAdd n i); P] = (m : ℝ) * σ₁ ^ 2 := by
    rw [Finset.sum_congr rfl fun i _ ↦ hvar₁ (Fin.castAdd n i) i.isLt, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h0 : ∑ j : Fin n, Var[Y (Fin.natAdd m j); P] = (n : ℝ) * σ₀ ^ 2 := by
    rw [Finset.sum_congr rfl fun j _ ↦ hvar₀ (Fin.natAdd m j) (by simp), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1, h0]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hm_ne, hn_ne]

/-- Separating witness (`N = 3, m = 1, n = 2, σ₁ = 1, σ₀ = 2`): observed variance `9` differs
strictly from permutation variance `13.5`. -/
theorem exists_observedVariance_ne_permVariance :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (_ : MeasurableSpace (Equiv.Perm (Fin (1 + 2))))
      (_ : MeasurableSingletonClass (Equiv.Perm (Fin (1 + 2))))
      (Y : Fin (1 + 2) → Ω → ℝ),
      (∀ i, MemLp (Y i) 2 P) ∧ iIndepFun Y P ∧ (∀ i, ∫ ω, Y i ω ∂P = 0) ∧
      (∀ i : Fin (1 + 2), i.val < 1 → Var[Y i; P] = (1 : ℝ) ^ 2) ∧
      (∀ i : Fin (1 + 2), 1 ≤ i.val → Var[Y i; P] = (2 : ℝ) ^ 2) ∧
      Var[fun ω ↦ √(3 : ℝ) * twoSampleDiffInMeans 1 2 1 (fun i ↦ Y i ω); P] = 9 ∧
      Var[fun p : Equiv.Perm (Fin (1 + 2)) × Ω ↦
        √(3 : ℝ) * twoSampleDiffInMeans 1 2 p.1 (fun i ↦ Y i p.2);
        (uniformOn (Set.univ : Set (Equiv.Perm (Fin (1 + 2))))).prod P] = 13.5 ∧
      Var[fun ω ↦ √(3 : ℝ) * twoSampleDiffInMeans 1 2 1 (fun i ↦ Y i ω); P] ≠
        Var[fun p : Equiv.Perm (Fin (1 + 2)) × Ω ↦
          √(3 : ℝ) * twoSampleDiffInMeans 1 2 p.1 (fun i ↦ Y i p.2);
          (uniformOn (Set.univ : Set (Equiv.Perm (Fin (1 + 2))))).prod P] := by
  let P : Measure (Fin (1 + 2) → ℝ) := Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure
  let _ : MeasurableSpace (Equiv.Perm (Fin (1 + 2))) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin (1 + 2))) := ⟨fun _ ↦ trivial⟩
  let scale : Fin (1 + 2) → ℝ := fun i ↦ if i.val < 1 then 1 else 2
  let Y : Fin (1 + 2) → (Fin (1 + 2) → ℝ) → ℝ := fun i ω ↦ scale i * ω i
  have hY_mem : ∀ i, MemLp (Y i) 2 P := fun i ↦
    (((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
      (TauCeti.Probability.integrable_rademacherMeasure _)).comp_measurePreserving
      (measurePreserving_eval (fun _ ↦ TauCeti.Probability.rademacherMeasure) i)).const_mul _
  have hind : iIndepFun Y P := iIndepFun_pi (X := fun i (x : ℝ) ↦ scale i * x) fun _ ↦ by fun_prop
  have hmean : ∀ i, ∫ ω, Y i ω ∂P = 0 := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin (1 + 2) ↦
      TauCeti.Probability.rademacherMeasure) i
    dsimp only [Y]
    rw [integral_const_mul, show (∫ ω, ω i ∂P) = ∫ x : ℝ, x ∂(P.map (Function.eval i)) from
        (integral_map hmp.measurable.aemeasurable aestronglyMeasurable_id).symm,
      hmp.map_eq, TauCeti.Probability.integral_id_rademacherMeasure, mul_zero]
  have hvar (i : Fin (1 + 2)) : Var[Y i; P] = scale i ^ 2 := by
    have hmp := measurePreserving_eval (fun _ : Fin (1 + 2) ↦
      TauCeti.Probability.rademacherMeasure) i
    dsimp only [Y]
    rw [variance_const_mul, show (fun ω ↦ ω i) = id ∘ Function.eval i from rfl,
      ← variance_map aemeasurable_id hmp.measurable.aemeasurable, hmp.map_eq,
      TauCeti.Probability.variance_id_rademacherMeasure, mul_one]
  have hvar₁ : ∀ i : Fin (1 + 2), i.val < 1 → Var[Y i; P] = (1 : ℝ) ^ 2 := fun i hi ↦ by
    rw [hvar i]; dsimp only [scale]; rw [ite_eq_left hi, one_pow]
  have hvar₀ : ∀ i : Fin (1 + 2), 1 ≤ i.val → Var[Y i; P] = (2 : ℝ) ^ 2 := fun i hi ↦ by
    rw [hvar i]; dsimp only [scale]; rw [ite_eq_right (not_lt.mpr hi)]
  have hobs : Var[fun ω ↦ √(3 : ℝ) * twoSampleDiffInMeans 1 2 1 (fun i ↦ Y i ω); P] = 9 := by
    rw [variance_scaledTwoSampleDiffInMeans_observed (m := 1) (n := 2) le_rfl (by omega)
      (N := 3) (by norm_num) hY_mem hind hvar₁ hvar₀]; norm_num
  have hperm : Var[fun p : Equiv.Perm (Fin (1 + 2)) × (Fin (1 + 2) → ℝ) ↦
      √(3 : ℝ) * twoSampleDiffInMeans 1 2 p.1 (fun i ↦ Y i p.2);
      (uniformOn (Set.univ : Set (Equiv.Perm (Fin (1 + 2))))).prod P] = 13.5 := by
    rw [variance_scaledTwoSampleDiffInMeans_perm (m := 1) (n := 2) le_rfl (by omega)
      (N := 3) (by norm_num) hY_mem hind hmean hvar₁ hvar₀]; norm_num
  refine ⟨Fin (1 + 2) → ℝ, inferInstance, P, inferInstance, ⊤, ⟨fun _ ↦ trivial⟩, Y, hY_mem,
    hind, hmean, hvar₁, hvar₀, hobs, hperm, ?_⟩
  rw [hobs, hperm]; norm_num

end FiniteSampleVariance

end ProbabilityTheory
