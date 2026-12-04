module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Behrend Euclidean Sphere Foliation and Pigeonhole Radius Selection

This module develops the discrete Euclidean sphere foliation of the `d`-dimensional integer digit
box `{0, ..., m - 1} ^ d` and the deterministic pigeonhole radius-selection principle underlying
Behrend's (1946) and Elkin's (2010) constructions of dense progression-free and convex-shell sets.

Given a dimension `d : ℕ` and digit base `m : ℕ`, the discrete digit box `shellBox d m` consists of
all tuples `v : Fin d → ℕ` with `v j < m` for every coordinate `j : Fin d`. Stratifying
`shellBox d m` by the squared Euclidean norm `shellNormSq v = ∑ j, (v j) ^ 2` partitions the `m ^ d`
lattice points into `maxShellRadius d m + 1 = d * (m - 1) ^ 2 + 1` pairwise disjoint spherical
shells `shellSlice d m R`. Selecting the canonical least maximizer `optimalShellRadius d m` produces
an explicit spherical shell `optimalShellSlice d m` of cardinality at least
`m ^ d / (d * (m - 1) ^ 2 + 1)`, and strictly greater than `m ^ (d - 2) / d` whenever `2 ≤ d` and
`2 ≤ m`, while every shell remains strictly convex (extremal under arbitrary positive-integer
weighted averages and free of nontrivial three-term arithmetic progressions in `ℕ ^ d`).

## Main declarations

* `Additive.ConvexShell.EuclideanShellSlice.shellBox`,
  `Additive.ConvexShell.EuclideanShellSlice.shellNormSq`,
  `Additive.ConvexShell.EuclideanShellSlice.maxShellRadius`,
  `Additive.ConvexShell.EuclideanShellSlice.shellSlice`:
  discrete digit box `{0, ..., m - 1} ^ d`, squared Euclidean norm, sharp radius bound
  `d * (m - 1) ^ 2`, and spherical fiber `shellSlice d m R`.
* `Additive.ConvexShell.EuclideanShellSlice.shellNormSq_le_maxShellRadius`,
  `Additive.ConvexShell.EuclideanShellSlice.shellNormSq_eq_maxShellRadius_iff`,
  `Additive.ConvexShell.EuclideanShellSlice.shellNormSq_eq_zero_iff`,
  `Additive.ConvexShell.EuclideanShellSlice.card_shellSlice_one`:
  sharp norm bounds, origin and opposite-corner equality characterizations, and unit-sphere
  standard-basis census `#(shellSlice d m 1) = d` for `2 ≤ m`.
* `Additive.ConvexShell.EuclideanShellSlice.disjoint_shellSlice`,
  `Additive.ConvexShell.EuclideanShellSlice.shellSlice_eq_empty_of_gt`,
  `Additive.ConvexShell.EuclideanShellSlice.biUnion_shellSlice_eq_shellBox`,
  `Additive.ConvexShell.EuclideanShellSlice.sum_card_shellSlice`,
  `Additive.ConvexShell.EuclideanShellSlice.six_mul_sum_shellBox_shellNormSq`,
  `Additive.ConvexShell.EuclideanShellSlice.six_mul_sum_mul_card_shellSlice`,
  `Additive.ConvexShell.EuclideanShellSlice.avg_shellNormSq_real`:
  exact spherical foliation of `shellBox d m`, fiberwise cardinality sum `m ^ d`, and exact
  total/average squared-norm moment identities across `shellBox d m`.
* `Additive.ConvexShell.EuclideanShellSlice.optimalShellRadius`,
  `Additive.ConvexShell.EuclideanShellSlice.optimalShellSlice`,
  `Additive.ConvexShell.EuclideanShellSlice.card_shellSlice_le_optimal`,
  `Additive.ConvexShell.EuclideanShellSlice.optimalShellRadius_le_of_optimal_le`,
  `Additive.ConvexShell.EuclideanShellSlice.pow_le_succ_maxShellRadius_mul_card_optimalShellSlice`,
  `Additive.ConvexShell.EuclideanShellSlice.div_succ_maxShellRadius_le_card_optimalShellSlice`,
  `Additive.ConvexShell.EuclideanShellSlice.div_mul_sq_le_card_optimalShellSlice`,
  `Additive.ConvexShell.EuclideanShellSlice.pow_sub_two_div_le_card_optimalShellSlice`,
  `Additive.ConvexShell.EuclideanShellSlice.two_le_card_optimalShellSlice`:
  explicit canonical argmax radius, natural and real pigeonhole lower bounds, and non-triviality.
* `Additive.ConvexShell.EuclideanShellSlice.shellNormSq_comp_perm`,
  `Additive.ConvexShell.EuclideanShellSlice.shellSlicePermEquiv`,
  `Additive.ConvexShell.EuclideanShellSlice.card_shellSlice_mul_le_add`,
  `Additive.ConvexShell.EuclideanShellSlice.card_optimalShellSlice_mul_le_add`,
  `Additive.ConvexShell.EuclideanShellSlice.eq_of_mem_shellSlice_of_weighted_sum`:
  coordinate permutation bijections, supermultiplicativity across dimensions, and strict convexity.
* Concrete evaluations at `(d, m) = (2, 2)` and `(3, 3)` together with `d = 1`, `m ≤ 1`, and
  boundary-radius (`R = 0`, `R = maxShellRadius d m`) singleton sharpness witnesses.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Additive.ConvexShell.EuclideanShellSlice

/-! ### 1. Digit Box, Squared Euclidean Norm, and Spherical Shell Slices -/

section DefinitionsAndBasicAPI

/-- The `d`-dimensional discrete digit box `{0, ..., m - 1} ^ d`, realized as the `Finset` of
coordinate tuples `v : Fin d → ℕ` with `v j ∈ Finset.range m` for every `j : Fin d`. -/
def shellBox (d m : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.range m

/-- The squared Euclidean norm `∑ j : Fin d, (v j) ^ 2` of a natural-number vector
`v : Fin d → ℕ`. -/
def shellNormSq {d : ℕ} (v : Fin d → ℕ) : ℕ :=
  ∑ j : Fin d, (v j) ^ 2

/-- The maximum squared Euclidean norm `d * (m - 1) ^ 2` attained on `shellBox d m` (when `1 ≤ m`,
by the all-`(m - 1)` corner vector). -/
def maxShellRadius (d m : ℕ) : ℕ :=
  d * (m - 1) ^ 2

/-- The discrete Euclidean spherical shell slice of radius parameter `R` inside `shellBox d m`,
consisting of all `v ∈ shellBox d m` satisfying `shellNormSq v = R`. -/
def shellSlice (d m R : ℕ) : Finset (Fin d → ℕ) :=
  (shellBox d m).filter fun v ↦ shellNormSq v = R

/-- Definitional unfolding of `shellBox`. -/
lemma shellBox_def (d m : ℕ) :
    shellBox d m = Fintype.piFinset fun _ : Fin d ↦ Finset.range m := rfl

/-- Definitional unfolding of `shellNormSq`. -/
lemma shellNormSq_def {d : ℕ} (v : Fin d → ℕ) :
    shellNormSq v = ∑ j : Fin d, (v j) ^ 2 := rfl

/-- Definitional unfolding of `maxShellRadius`. -/
lemma maxShellRadius_def (d m : ℕ) :
    maxShellRadius d m = d * (m - 1) ^ 2 := rfl

/-- Definitional unfolding of `shellSlice`. -/
lemma shellSlice_def (d m R : ℕ) :
    shellSlice d m R = (shellBox d m).filter fun v ↦ shellNormSq v = R := rfl

/-- Coordinatewise membership characterization of `shellBox d m`. -/
@[scoped simp]
lemma mem_shellBox {d m : ℕ} {v : Fin d → ℕ} :
    v ∈ shellBox d m ↔ ∀ j : Fin d, v j < m := by simp [shellBox]

/-- Membership characterization of the spherical shell `shellSlice d m R`. -/
@[scoped simp]
lemma mem_shellSlice {d m R : ℕ} {v : Fin d → ℕ} :
    v ∈ shellSlice d m R ↔ v ∈ shellBox d m ∧ shellNormSq v = R := Finset.mem_filter

/-- Every spherical shell `shellSlice d m R` is a subset of the ambient digit box `shellBox d m`. -/
lemma shellSlice_subset_shellBox (d m R : ℕ) :
    shellSlice d m R ⊆ shellBox d m := Finset.filter_subset _ _

/-- The zero vector in `Fin d → ℕ` has squared Euclidean norm `0`. -/
@[scoped simp]
lemma shellNormSq_zero (d : ℕ) : shellNormSq (0 : Fin d → ℕ) = 0 := by simp [shellNormSq]

/-- In dimension `0`, every vector has squared Euclidean norm `0`. -/
@[scoped simp]
lemma shellNormSq_zero_dim (v : Fin 0 → ℕ) : shellNormSq v = 0 := by simp [shellNormSq]

/-- Exact cardinality `#(shellBox d m) = m ^ d` of the discrete digit box. -/
@[scoped simp]
lemma card_shellBox (d m : ℕ) : #(shellBox d m) = m ^ d := by
  simp [shellBox, Fintype.card_piFinset]

/-- At dimension `d = 0`, the maximum squared radius is `0`. -/
@[scoped simp]
lemma maxShellRadius_zero_left (m : ℕ) : maxShellRadius 0 m = 0 := by simp [maxShellRadius]

/-- At base `m = 0`, the maximum squared radius is `0`. -/
@[scoped simp]
lemma maxShellRadius_zero_right (d : ℕ) : maxShellRadius d 0 = 0 := by simp [maxShellRadius]

/-- At base `m = 1`, the maximum squared radius is `0`. -/
@[scoped simp]
lemma maxShellRadius_one_right (d : ℕ) : maxShellRadius d 1 = 0 := by simp [maxShellRadius]

/-- The digit box `shellBox d m` is monotone with respect to the digit bound `m`. -/
lemma shellBox_mono {d m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    shellBox d m₁ ⊆ shellBox d m₂ := by
  intro v hv
  rw [mem_shellBox] at hv ⊢
  exact fun j ↦ lt_of_lt_of_le (hv j) hm

/-- The spherical shell `shellSlice d m R` is monotone with respect to the digit bound `m`. -/
lemma shellSlice_mono {d m₁ m₂ R : ℕ} (hm : m₁ ≤ m₂) :
    shellSlice d m₁ R ⊆ shellSlice d m₂ R := by
  intro v hv
  rw [mem_shellSlice] at hv ⊢
  exact ⟨shellBox_mono hm hv.1, hv.2⟩

/-- The maximum shell radius `maxShellRadius d m` is monotone in both `d` and `m`. -/
lemma maxShellRadius_mono {d₁ d₂ m₁ m₂ : ℕ} (hd : d₁ ≤ d₂) (hm : m₁ ≤ m₂) :
    maxShellRadius d₁ m₁ ≤ maxShellRadius d₂ m₂ := by
  rw [maxShellRadius_def, maxShellRadius_def]
  exact Nat.mul_le_mul hd (Nat.pow_le_pow_left (Nat.sub_le_sub_right hm 1) 2)

/-- The origin `0 : Fin d → ℕ` lies in `shellBox d m` whenever `1 ≤ m`. -/
lemma zero_mem_shellBox {d m : ℕ} (hm : 1 ≤ m) :
    (0 : Fin d → ℕ) ∈ shellBox d m := by
  rw [mem_shellBox]
  exact fun _ ↦ hm

/-- The digit box `shellBox d m` is nonempty whenever `1 ≤ m`. -/
lemma shellBox_nonempty {d m : ℕ} (hm : 1 ≤ m) : (shellBox d m).Nonempty :=
  ⟨0, zero_mem_shellBox hm⟩

/-- For positive dimension `1 ≤ d` and base `m = 0`, the digit box `shellBox d 0` is empty. -/
lemma shellBox_eq_empty_of_zero_base {d : ℕ} (hd : 1 ≤ d) : shellBox d 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  have hlt := (mem_shellBox.mp hv) ⟨0, hd⟩
  omega

/-- The constant corner vector `fun _ : Fin d ↦ m - 1` lies in `shellBox d m` whenever `1 ≤ m`. -/
lemma corner_mem_shellBox {d m : ℕ} (hm : 1 ≤ m) :
    (fun _ : Fin d ↦ m - 1) ∈ shellBox d m := by
  rw [mem_shellBox]
  intro _
  omega

/-- The constant corner vector `fun _ : Fin d ↦ m - 1` has squared Euclidean norm
`maxShellRadius d m`. -/
lemma shellNormSq_corner (d m : ℕ) :
    shellNormSq (fun _ : Fin d ↦ m - 1) = maxShellRadius d m := by
  simp [shellNormSq, maxShellRadius]

/-- **Zero-norm characterization**: the squared Euclidean norm `shellNormSq v` vanishes if and only
if every coordinate of `v` vanishes. -/
theorem shellNormSq_eq_zero_iff {d : ℕ} {v : Fin d → ℕ} :
    shellNormSq v = 0 ↔ ∀ j : Fin d, v j = 0 := by
  rw [shellNormSq_def, Finset.sum_eq_zero_iff]
  constructor
  · intro h j
    have hj : (v j) ^ 2 = 0 := h j (Finset.mem_univ j)
    nlinarith
  · intro h j _
    rw [h j]
    rfl

/-- Variant of `shellNormSq_eq_zero_iff` characterizing `shellNormSq v = 0` by `v = 0`. -/
lemma shellNormSq_eq_zero_iff_eq_zero {d : ℕ} {v : Fin d → ℕ} :
    shellNormSq v = 0 ↔ v = 0 := by
  rw [shellNormSq_eq_zero_iff, funext_iff]
  rfl

/-- **Sharp upper bound on `shellNormSq` across `shellBox d m`**: every vector `v ∈ shellBox d m`
satisfies `shellNormSq v ≤ maxShellRadius d m`. -/
theorem shellNormSq_le_maxShellRadius {d m : ℕ} {v : Fin d → ℕ} (hv : v ∈ shellBox d m) :
    shellNormSq v ≤ maxShellRadius d m := by
  rw [mem_shellBox] at hv
  calc
    shellNormSq v = ∑ j : Fin d, (v j) ^ 2 := rfl
    _ ≤ ∑ _j : Fin d, (m - 1) ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj : v j ≤ m - 1 := by
        have hlt := hv j
        omega
      exact Nat.pow_le_pow_left hj 2
    _ = maxShellRadius d m := by simp [maxShellRadius]

/-- **Extremal-radius equality characterization**: for `1 ≤ m`, a vector `v : Fin d → ℕ` lies in
`shellBox d m` with `shellNormSq v = maxShellRadius d m` if and only if every coordinate equals
`m - 1`. -/
theorem shellNormSq_eq_maxShellRadius_iff {d m : ℕ} (hm : 1 ≤ m) {v : Fin d → ℕ} :
    v ∈ shellBox d m ∧ shellNormSq v = maxShellRadius d m ↔ ∀ j : Fin d, v j = m - 1 := by
  constructor
  · rintro ⟨hv, hnorm⟩ j
    rw [mem_shellBox] at hv
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin d)), (v i) ^ 2 ≤ (m - 1) ^ 2 := by
      intro i _
      have hi : v i ≤ m - 1 := by
        have hlt := hv i
        omega
      exact Nat.pow_le_pow_left hi 2
    have hsum : ∑ i : Fin d, (v i) ^ 2 = ∑ _i : Fin d, (m - 1) ^ 2 := by
      simpa [shellNormSq, maxShellRadius] using hnorm
    have hsq_eq : (v j) ^ 2 = (m - 1) ^ 2 :=
      (Finset.sum_eq_sum_iff_of_le hle).mp hsum j (Finset.mem_univ j)
    exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hsq_eq
  · intro hv_eq
    rw [funext hv_eq]
    exact ⟨corner_mem_shellBox hm, shellNormSq_corner d m⟩

/-- Every standard-basis indicator vector `Pi.single i 1` has squared Euclidean norm `1`. -/
lemma shellNormSq_piSingle_one {d : ℕ} (i : Fin d) :
    shellNormSq (Pi.single i 1) = 1 := by
  rw [shellNormSq_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji]
    rfl
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Characterization of vectors of squared Euclidean norm `1` in `Fin d → ℕ`: `shellNormSq v = 1`
if and only if `v = Pi.single i 1` for some coordinate `i : Fin d`. -/
theorem shellNormSq_eq_one_iff {d : ℕ} {v : Fin d → ℕ} :
    shellNormSq v = 1 ↔ ∃ i : Fin d, v = Pi.single i 1 := by
  constructor
  · intro h
    have hv_ne : v ≠ 0 := by
      intro hv0
      rw [hv0, shellNormSq_zero] at h
      omega
    have hex : ∃ i : Fin d, v i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv_ne (funext hall)
    obtain ⟨i, hi_ne⟩ := hex
    refine ⟨i, funext fun j ↦ ?_⟩
    have hi_sq : 1 ≤ (v i) ^ 2 := by
      have hi_pos : 1 ≤ v i := Nat.pos_of_ne_zero hi_ne
      nlinarith
    by_cases hji : j = i
    · subst hji
      rw [Pi.single_eq_same]
      have hle : (v j) ^ 2 ≤ shellNormSq v :=
        Finset.single_le_sum (fun k _ ↦ Nat.zero_le ((v k) ^ 2)) (Finset.mem_univ j)
      rw [h] at hle
      nlinarith
    · rw [Pi.single_eq_of_ne hji]
      have hpair : (v i) ^ 2 + (v j) ^ 2 ≤ shellNormSq v := by
        have hsum_pair : ∑ k ∈ ({i, j} : Finset (Fin d)), (v k) ^ 2 = (v i) ^ 2 + (v j) ^ 2 :=
          Finset.sum_pair (Ne.symm hji)
        rw [← hsum_pair]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [h] at hpair
      nlinarith
  · rintro ⟨i, rfl⟩
    exact shellNormSq_piSingle_one i

/-- Explicit description of the unit-radius shell `shellSlice d m 1` for `2 ≤ m` as the image of
the standard coordinate basis `i ↦ Pi.single i 1`. -/
theorem shellSlice_one_eq_image_piSingle {d m : ℕ} (hm : 2 ≤ m) :
    shellSlice d m 1 = (Finset.univ : Finset (Fin d)).image (fun i : Fin d ↦ Pi.single i 1) := by
  ext v
  rw [mem_shellSlice, Finset.mem_image]
  constructor
  · rintro ⟨_, hv_norm⟩
    obtain ⟨i, rfl⟩ := shellNormSq_eq_one_iff.mp hv_norm
    exact ⟨i, Finset.mem_univ i, rfl⟩
  · rintro ⟨i, _, rfl⟩
    refine ⟨?_, shellNormSq_piSingle_one i⟩
    rw [mem_shellBox]
    intro j
    by_cases hji : j = i
    · subst hji
      rw [Pi.single_eq_same]
      omega
    · rw [Pi.single_eq_of_ne hji]
      omega

/-- **Unit-sphere census**: whenever `2 ≤ m`, the unit-radius shell `shellSlice d m 1` has exact
cardinality `d`. -/
theorem card_shellSlice_one {d m : ℕ} (hm : 2 ≤ m) :
    #(shellSlice d m 1) = d := by
  rw [shellSlice_one_eq_image_piSingle hm]
  have hinj : Function.Injective (fun i : Fin d ↦ Pi.single i (1 : ℕ)) := by
    intro i j hij
    by_contra hne
    have hval := congr_fun hij i
    dsimp only at hval
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval
    omega
  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]

end DefinitionsAndBasicAPI

/-! ### 2. Exact Spherical Foliation, Disjointness, and Moment Identities -/

section FoliationAndMoments

/-- Distinct squared radii `R₁ ≠ R₂` cut out disjoint spherical shells in `shellBox d m`. -/
theorem disjoint_shellSlice {d m R₁ R₂ : ℕ} (hR : R₁ ≠ R₂) :
    Disjoint (shellSlice d m R₁) (shellSlice d m R₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  exact hR ((mem_shellSlice.mp hv₁).2.symm.trans (mem_shellSlice.mp hv₂).2)

/-- The family `R ↦ shellSlice d m R` is pairwise disjoint on any index set `S : Set ℕ`. -/
lemma pairwiseDisjoint_shellSlice (d m : ℕ) (S : Set ℕ) :
    S.PairwiseDisjoint (shellSlice d m) :=
  fun _ _ _ _ hne ↦ disjoint_shellSlice hne

/-- Every spherical shell with radius parameter strictly exceeding `maxShellRadius d m` is empty. -/
theorem shellSlice_eq_empty_of_gt {d m R : ℕ} (hR : maxShellRadius d m < R) :
    shellSlice d m R = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  have hle := shellNormSq_le_maxShellRadius (mem_shellSlice.mp hv).1
  have heq := (mem_shellSlice.mp hv).2
  omega

/-- For positive dimension `1 ≤ d` and base `m = 0`, every spherical shell `shellSlice d 0 R` is
empty. -/
lemma shellSlice_eq_empty_of_zero_base {d R : ℕ} (hd : 1 ≤ d) :
    shellSlice d 0 R = ∅ := by
  rw [shellSlice_def, shellBox_eq_empty_of_zero_base hd, Finset.filter_empty]

/-- For every `v ∈ shellBox d m`, its squared norm `shellNormSq v` lies in
`Finset.range (maxShellRadius d m + 1)`. -/
lemma shellNormSq_mem_range_succ_maxShellRadius {d m : ℕ} {v : Fin d → ℕ}
    (hv : v ∈ shellBox d m) :
    shellNormSq v ∈ Finset.range (maxShellRadius d m + 1) :=
  Finset.mem_range.mpr (Nat.lt_succ_of_le (shellNormSq_le_maxShellRadius hv))

/-- **Exact spherical foliation of `shellBox d m`**: the disjoint union of `shellSlice d m R` over
`R ∈ Finset.range (maxShellRadius d m + 1)` equals `shellBox d m`. -/
theorem biUnion_shellSlice_eq_shellBox (d m : ℕ) :
    (Finset.range (maxShellRadius d m + 1)).biUnion (shellSlice d m) = shellBox d m := by
  ext v
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨R, _, hv⟩
    exact (mem_shellSlice.mp hv).1
  · intro hv
    exact ⟨shellNormSq v, shellNormSq_mem_range_succ_maxShellRadius hv,
      mem_shellSlice.mpr ⟨hv, rfl⟩⟩

/-- Fiberwise sum identity decomposing any function `F : (Fin d → ℕ) → M` over `shellBox d m`
across the spherical shells `shellSlice d m R` for `0 ≤ R ≤ maxShellRadius d m`. -/
theorem sum_shellSlice_eq_sum_shellBox {M : Type*} [AddCommMonoid M] (d m : ℕ)
    (F : (Fin d → ℕ) → M) :
    ∑ R ∈ Finset.range (maxShellRadius d m + 1), ∑ v ∈ shellSlice d m R, F v =
      ∑ v ∈ shellBox d m, F v := by
  rw [← Finset.sum_biUnion (pairwiseDisjoint_shellSlice d m _), biUnion_shellSlice_eq_shellBox]

/-- **Exact fiberwise cardinality identity**: the cardinalities `#(shellSlice d m R)` across
`0 ≤ R ≤ maxShellRadius d m` sum to `m ^ d`. -/
theorem sum_card_shellSlice (d m : ℕ) :
    ∑ R ∈ Finset.range (maxShellRadius d m + 1), #(shellSlice d m R) = m ^ d := by
  rw [← Finset.card_biUnion (pairwiseDisjoint_shellSlice d m _), biUnion_shellSlice_eq_shellBox,
    card_shellBox]

/-- Recursive Cartesian product decomposition of `shellBox (n + 1) m` by peeling off coordinate `0`
via `Fin.cons`. -/
theorem image_finCons_shellBox (n m : ℕ) :
    ((Finset.range m) ×ˢ (shellBox n m)).image
        (fun p : ℕ × (Fin n → ℕ) ↦ Fin.cons (α := fun _ ↦ ℕ) p.1 p.2) =
      shellBox (n + 1) m := by
  ext v
  rw [Finset.mem_image, mem_shellBox]
  constructor
  · rintro ⟨⟨x, u⟩, hp, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, mem_shellBox] at hp
    intro j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simpa using hp.1
    · simpa using hp.2 i
  · intro hv
    refine ⟨(v 0, Fin.tail v), ?_, Fin.cons_self_tail v⟩
    rw [Finset.mem_product, Finset.mem_range, mem_shellBox]
    exact ⟨hv 0, fun j ↦ hv j.succ⟩

/-- Injectivity of the tuple-prepending map `p ↦ Fin.cons p.1 p.2` on `ℕ × (Fin n → ℕ)`. -/
private lemma finCons_prod_injective (n : ℕ) :
    Function.Injective (fun p : ℕ × (Fin n → ℕ) ↦ Fin.cons (α := fun _ ↦ ℕ) p.1 p.2) := by
  rintro ⟨x₁, u₁⟩ ⟨x₂, u₂⟩ h
  have hx : x₁ = x₂ := by simpa using congr_fun h 0
  have hu : u₁ = u₂ := funext fun j ↦ by simpa using congr_fun h j.succ
  exact Prod.ext hx hu

/-- Coordinate-`0` marginal sum across `shellBox (n + 1) m`: for any function `g : ℕ → ℕ`,
`∑ v ∈ shellBox (n + 1) m, g (v 0) = m ^ n * ∑ x ∈ Finset.range m, g x`. -/
private lemma sum_shellBox_zero_coord (n m : ℕ) (g : ℕ → ℕ) :
    ∑ v ∈ shellBox (n + 1) m, g (v 0) = m ^ n * ∑ x ∈ Finset.range m, g x := by
  rw [← image_finCons_shellBox n m]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ finCons_prod_injective n h), Finset.sum_product]
  simp only [Fin.cons_zero, Finset.sum_const, card_shellBox, smul_eq_mul]
  rw [← Finset.mul_sum]

/-- The digit box `shellBox d m` is invariant under precomposition by any coordinate permutation
`σ : Equiv.Perm (Fin d)`. -/
lemma mem_shellBox_comp_perm {d m : ℕ} {v : Fin d → ℕ} (σ : Equiv.Perm (Fin d)) :
    v ∘ σ ∈ shellBox d m ↔ v ∈ shellBox d m := by
  rw [mem_shellBox, mem_shellBox]
  constructor
  · intro h j
    simpa using h (σ.symm j)
  · exact fun h j ↦ h (σ j)

/-- Precomposition by `σ : Equiv.Perm (Fin d)` maps `shellBox d m` onto `shellBox d m`. -/
lemma image_comp_perm_shellBox (d m : ℕ) (σ : Equiv.Perm (Fin d)) :
    (shellBox d m).image (fun v : Fin d → ℕ ↦ v ∘ σ) = shellBox d m := by
  ext v
  rw [Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (mem_shellBox_comp_perm σ).mpr hu
  · intro hv
    refine ⟨v ∘ σ.symm, (mem_shellBox_comp_perm σ.symm).mpr hv, ?_⟩
    ext j
    simp

/-- Injectivity of precomposition `v ↦ v ∘ σ` on `Fin d → ℕ` for any `σ : Equiv.Perm (Fin d)`. -/
private lemma comp_perm_injective {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    Function.Injective (fun v : Fin d → ℕ ↦ v ∘ σ) := by
  intro u v h
  ext j
  simpa using congr_fun h (σ.symm j)

/-- **Coordinate marginal sum across `shellBox d m`**: for `1 ≤ d`, every coordinate `j : Fin d`,
and every function `g : ℕ → ℕ`, summing `g (v j)` over `v ∈ shellBox d m` yields
`m ^ (d - 1) * ∑ x ∈ Finset.range m, g x`. -/
theorem sum_shellBox_coord {d m : ℕ} (hd : 1 ≤ d) (g : ℕ → ℕ) (j : Fin d) :
    ∑ v ∈ shellBox d m, g (v j) = m ^ (d - 1) * ∑ x ∈ Finset.range m, g x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j
  have hrew : ∑ v ∈ shellBox (n + 1) m, g (v j) =
      ∑ v ∈ (shellBox (n + 1) m).image (fun u : Fin (n + 1) → ℕ ↦ u ∘ σ), g (v 0) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ comp_perm_injective σ h)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [σ]
  rw [hrew, image_comp_perm_shellBox, sum_shellBox_zero_coord]
  rfl

/-- **Exact sum of `shellNormSq` across `shellBox d m` via one-dimensional squares**: for all
`d, m : ℕ`, `∑ v ∈ shellBox d m, shellNormSq v = d * m ^ (d - 1) * ∑ x ∈ Finset.range m, x ^ 2`. -/
theorem sum_shellBox_shellNormSq_eq_mul_sum_sq (d m : ℕ) :
    ∑ v ∈ shellBox d m, shellNormSq v =
      d * m ^ (d - 1) * ∑ x ∈ Finset.range m, x ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [shellNormSq]
  · calc
      ∑ v ∈ shellBox d m, shellNormSq v
          = ∑ v ∈ shellBox d m, ∑ j : Fin d, (v j) ^ 2 := rfl
      _ = ∑ j : Fin d, ∑ v ∈ shellBox d m, (v j) ^ 2 := Finset.sum_comm
      _ = ∑ _j : Fin d, m ^ (d - 1) * ∑ x ∈ Finset.range m, x ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ sum_shellBox_coord hd (fun x ↦ x ^ 2) j
      _ = d * m ^ (d - 1) * ∑ x ∈ Finset.range m, x ^ 2 := by simp [Nat.mul_assoc]

/-- Faulhaber's identity `6 * ∑ x ∈ Finset.range m, x ^ 2 = m * (m - 1) * (2 * m - 1)` for all
`m : ℕ` (including `m = 0` and `m = 1` under natural subtraction). -/
private lemma six_mul_sum_range_sq (m : ℕ) :
    6 * ∑ x ∈ Finset.range m, x ^ 2 = m * (m - 1) * (2 * m - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rcases k with _ | n
    · simp
    · rw [Finset.sum_range_succ, Nat.mul_add, ih]
      simp only [Nat.add_sub_cancel]
      have hsub1 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
      have hsub2 : 2 * (n + 1 + 1) - 1 = 2 * n + 3 := by omega
      rw [hsub1, hsub2]
      ring

/-- **Closed-form total squared Euclidean norm across `shellBox d m`**: for every `d, m : ℕ`,
`6 * ∑ v ∈ shellBox d m, shellNormSq v = d * m ^ d * (m - 1) * (2 * m - 1)`. -/
theorem six_mul_sum_shellBox_shellNormSq (d m : ℕ) :
    6 * ∑ v ∈ shellBox d m, shellNormSq v = d * m ^ d * (m - 1) * (2 * m - 1) := by
  rw [sum_shellBox_shellNormSq_eq_mul_sum_sq]
  have h1 : 6 * (d * m ^ (d - 1) * ∑ x ∈ Finset.range m, x ^ 2) =
      d * m ^ (d - 1) * (6 * ∑ x ∈ Finset.range m, x ^ 2) := by ring
  rw [h1, six_mul_sum_range_sq]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

/-- **Fiberwise first-moment identity for shell cardinalities**: the radius-weighted cardinality sum
`∑ R ∈ Finset.range (maxShellRadius d m + 1), R * #(shellSlice d m R)` equals the total squared
Euclidean norm `∑ v ∈ shellBox d m, shellNormSq v`. -/
theorem sum_mul_card_shellSlice_eq_sum_shellNormSq (d m : ℕ) :
    ∑ R ∈ Finset.range (maxShellRadius d m + 1), R * #(shellSlice d m R) =
      ∑ v ∈ shellBox d m, shellNormSq v := by
  rw [← sum_shellSlice_eq_sum_shellBox d m shellNormSq]
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  have hconst : ∑ v ∈ shellSlice d m R, shellNormSq v = ∑ _v ∈ shellSlice d m R, R :=
    Finset.sum_congr rfl fun v hv ↦ (mem_shellSlice.mp hv).2
  rw [hconst, Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- **Closed-form first radius moment of `#(shellSlice d m R)`**: for every `d, m : ℕ`,
`6 * ∑ R ∈ Finset.range (maxShellRadius d m + 1), R * #(shellSlice d m R) =
d * m ^ d * (m - 1) * (2 * m - 1)`. -/
theorem six_mul_sum_mul_card_shellSlice (d m : ℕ) :
    6 * ∑ R ∈ Finset.range (maxShellRadius d m + 1), R * #(shellSlice d m R) =
      d * m ^ d * (m - 1) * (2 * m - 1) := by
  rw [sum_mul_card_shellSlice_eq_sum_shellNormSq, six_mul_sum_shellBox_shellNormSq]

/-- **Exact real average squared Euclidean norm across `shellBox d m`**: whenever `1 ≤ m`, the
uniform expectation of `shellNormSq v` over `v ∈ shellBox d m` equals
`d * (m - 1) * (2 * m - 1) / 6`. -/
theorem avg_shellNormSq_real {d m : ℕ} (hm : 1 ≤ m) :
    (∑ v ∈ shellBox d m, (shellNormSq v : ℝ)) / ((m : ℝ) ^ d) =
      (d : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpow_ne : ((m : ℝ) ^ d) ≠ 0 := pow_ne_zero d (ne_of_gt hm_pos)
  have hnat := six_mul_sum_shellBox_shellNormSq d m
  have hreal : (6 : ℝ) * (∑ v ∈ shellBox d m, (shellNormSq v : ℝ)) =
      (d : ℝ) * ((m : ℝ) ^ d) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) := by
    have hcast : ((6 * ∑ v ∈ shellBox d m, shellNormSq v : ℕ) : ℝ) =
        ((d * m ^ d * (m - 1) * (2 * m - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm, Nat.cast_one]
    have hm2 : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      have h2m : 1 ≤ 2 * m := by omega
      rw [Nat.cast_sub h2m]
      push_cast
      ring
    simpa [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, hm1, hm2, mul_assoc] using hcast
  rw [div_eq_div_iff hpow_ne (by norm_num : (6 : ℝ) ≠ 0)]
  linarith

end FoliationAndMoments

/-! ### 3. Deterministic Argmax Radius Selection and Pigeonhole Lower Bounds -/

section OptimalShellAndPigeonhole

/-- Deterministic recursion returning the least index `r ≤ K` maximizing `f r`. -/
private abbrev argmaxRangeAux (f : ℕ → ℕ) (K : ℕ) : ℕ :=
  @Nat.rec (fun _ ↦ ℕ) 0 (fun k best ↦ if f best < f (k + 1) then k + 1 else best) K

/-- `argmaxRangeAux f K` never exceeds the upper search bound `K`. -/
private lemma argmaxRangeAux_le (f : ℕ → ℕ) : ∀ K : ℕ, argmaxRangeAux f K ≤ K
  | 0 => le_rfl
  | K + 1 => by
    change (if f (argmaxRangeAux f K) < f (K + 1) then K + 1 else argmaxRangeAux f K) ≤ K + 1
    split_ifs with h
    · exact le_rfl
    · exact Nat.le_succ_of_le (argmaxRangeAux_le f K)

/-- Monotonicity of the achieved maximum `K ↦ f (argmaxRangeAux f K)`. -/
private lemma le_apply_argmaxRangeAux_succ (f : ℕ → ℕ) (K : ℕ) :
    f (argmaxRangeAux f K) ≤ f (argmaxRangeAux f (K + 1)) := by
  change f (argmaxRangeAux f K) ≤
    f (if f (argmaxRangeAux f K) < f (K + 1) then K + 1 else argmaxRangeAux f K)
  split_ifs with h
  · exact Nat.le_of_lt h
  · exact le_rfl

/-- `argmaxRangeAux f K` maximizes `f` over all `R ≤ K`. -/
private lemma apply_le_argmaxRangeAux (f : ℕ → ℕ) :
    ∀ K R : ℕ, R ≤ K → f R ≤ f (argmaxRangeAux f K)
  | 0, R, hR => by
    obtain rfl : R = 0 := Nat.eq_zero_of_le_zero hR
    exact le_rfl
  | K + 1, R, hR => by
    rcases Nat.of_le_succ hR with hRK | rfl
    · exact (apply_le_argmaxRangeAux f K R hRK).trans (le_apply_argmaxRangeAux_succ f K)
    · change f (K + 1) ≤
        f (if f (argmaxRangeAux f K) < f (K + 1) then K + 1 else argmaxRangeAux f K)
      split_ifs with h
      · exact le_rfl
      · exact Nat.not_lt.mp h

/-- Strict canonical minimality of `argmaxRangeAux f K`: every strictly smaller index `R` has
strictly smaller objective value `f R < f (argmaxRangeAux f K)`. -/
private lemma lt_apply_argmaxRangeAux_of_lt (f : ℕ → ℕ) :
    ∀ K R : ℕ, R < argmaxRangeAux f K → f R < f (argmaxRangeAux f K)
  | 0, R, hR => by
    change R < 0 at hR
    omega
  | K + 1, R, hR => by
    change R < (if f (argmaxRangeAux f K) < f (K + 1) then K + 1 else argmaxRangeAux f K) at hR
    change f R <
      f (if f (argmaxRangeAux f K) < f (K + 1) then K + 1 else argmaxRangeAux f K)
    split_ifs at hR ⊢ with h
    · exact lt_of_le_of_lt (apply_le_argmaxRangeAux f K R (Nat.lt_succ_iff.mp hR)) h
    · exact lt_apply_argmaxRangeAux_of_lt f K R hR

/-- The canonical deterministic squared radius `optimalShellRadius d m ≤ maxShellRadius d m`,
defined as the least `R ∈ {0, ..., maxShellRadius d m}` maximizing `#(shellSlice d m R)`. -/
def optimalShellRadius (d m : ℕ) : ℕ :=
  @Nat.rec (fun _ ↦ ℕ) 0
    (fun k best ↦ if #(shellSlice d m best) < #(shellSlice d m (k + 1)) then k + 1 else best)
    (maxShellRadius d m)

/-- The canonical dense Euclidean spherical shell `optimalShellSlice d m` inside `shellBox d m`,
selected at the optimal squared radius `optimalShellRadius d m`. -/
def optimalShellSlice (d m : ℕ) : Finset (Fin d → ℕ) :=
  shellSlice d m (optimalShellRadius d m)

/-- Definitional unfolding of `optimalShellSlice`. -/
lemma optimalShellSlice_def (d m : ℕ) :
    optimalShellSlice d m = shellSlice d m (optimalShellRadius d m) := rfl

/-- Membership characterization of `optimalShellSlice d m`. -/
@[scoped simp]
lemma mem_optimalShellSlice {d m : ℕ} {v : Fin d → ℕ} :
    v ∈ optimalShellSlice d m ↔
      v ∈ shellBox d m ∧ shellNormSq v = optimalShellRadius d m :=
  mem_shellSlice

/-- `optimalShellSlice d m` is contained in the ambient digit box `shellBox d m`. -/
lemma optimalShellSlice_subset_shellBox (d m : ℕ) :
    optimalShellSlice d m ⊆ shellBox d m :=
  shellSlice_subset_shellBox d m (optimalShellRadius d m)

/-- The selected radius `optimalShellRadius d m` never exceeds `maxShellRadius d m`. -/
theorem optimalShellRadius_le_maxShellRadius (d m : ℕ) :
    optimalShellRadius d m ≤ maxShellRadius d m :=
  argmaxRangeAux_le (fun R ↦ #(shellSlice d m R)) (maxShellRadius d m)

/-- `optimalShellRadius d m` belongs to `Finset.range (maxShellRadius d m + 1)`. -/
lemma optimalShellRadius_mem_range (d m : ℕ) :
    optimalShellRadius d m ∈ Finset.range (maxShellRadius d m + 1) :=
  Finset.mem_range.mpr (Nat.lt_succ_of_le (optimalShellRadius_le_maxShellRadius d m))

/-- At dimension `d = 0`, `optimalShellRadius 0 m = 0`. -/
@[scoped simp]
lemma optimalShellRadius_zero_left (m : ℕ) : optimalShellRadius 0 m = 0 := by
  simpa using optimalShellRadius_le_maxShellRadius 0 m

/-- At base `m = 0`, `optimalShellRadius d 0 = 0`. -/
@[scoped simp]
lemma optimalShellRadius_zero_right (d : ℕ) : optimalShellRadius d 0 = 0 := by
  simpa using optimalShellRadius_le_maxShellRadius d 0

/-- At base `m = 1`, `optimalShellRadius d 1 = 0`. -/
@[scoped simp]
lemma optimalShellRadius_one_right (d : ℕ) : optimalShellRadius d 1 = 0 := by
  simpa using optimalShellRadius_le_maxShellRadius d 1

/-- **Global shell-cardinality optimality**: for every natural number `R : ℕ`,
`#(shellSlice d m R) ≤ #(optimalShellSlice d m)`. -/
theorem card_shellSlice_le_optimal (d m R : ℕ) :
    #(shellSlice d m R) ≤ #(optimalShellSlice d m) := by
  by_cases hR : R ≤ maxShellRadius d m
  · exact apply_le_argmaxRangeAux (fun r ↦ #(shellSlice d m r)) (maxShellRadius d m) R hR
  · rw [shellSlice_eq_empty_of_gt (Nat.lt_of_not_ge hR), Finset.card_empty]
    exact Nat.zero_le _

/-- **Canonical least-maximizer property of `optimalShellRadius`**: every radius `R` whose shell
size is at least `#(optimalShellSlice d m)` satisfies `optimalShellRadius d m ≤ R`. -/
theorem optimalShellRadius_le_of_optimal_le {d m R : ℕ}
    (h : #(optimalShellSlice d m) ≤ #(shellSlice d m R)) :
    optimalShellRadius d m ≤ R := by
  by_contra hlt
  have hlt' : R < optimalShellRadius d m := Nat.lt_of_not_ge hlt
  have hstrict :=
    lt_apply_argmaxRangeAux_of_lt (fun r ↦ #(shellSlice d m r)) (maxShellRadius d m) R hlt'
  change #(shellSlice d m R) < #(optimalShellSlice d m) at hstrict
  omega

/-- **Natural-number pigeonhole lower bound**: for all `d, m : ℕ`,
`m ^ d ≤ (maxShellRadius d m + 1) * #(optimalShellSlice d m)`. -/
theorem pow_le_succ_maxShellRadius_mul_card_optimalShellSlice (d m : ℕ) :
    m ^ d ≤ (maxShellRadius d m + 1) * #(optimalShellSlice d m) := by
  calc
    m ^ d = ∑ R ∈ Finset.range (maxShellRadius d m + 1), #(shellSlice d m R) :=
      (sum_card_shellSlice d m).symm
    _ ≤ ∑ _R ∈ Finset.range (maxShellRadius d m + 1), #(optimalShellSlice d m) :=
      Finset.sum_le_sum fun R _ ↦ card_shellSlice_le_optimal d m R
    _ = (maxShellRadius d m + 1) * #(optimalShellSlice d m) := by simp

/-- **Exact real pigeonhole lower bound**: for all `d, m : ℕ`,
`(m : ℝ) ^ d / ((maxShellRadius d m : ℝ) + 1) ≤ (#(optimalShellSlice d m) : ℝ)`. -/
theorem div_succ_maxShellRadius_le_card_optimalShellSlice (d m : ℕ) :
    ((m : ℝ) ^ d) / ((maxShellRadius d m : ℝ) + 1) ≤ (#(optimalShellSlice d m) : ℝ) := by
  have hdenom_pos : (0 : ℝ) < (maxShellRadius d m : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hdenom_pos]
  have hnat := pow_le_succ_maxShellRadius_mul_card_optimalShellSlice d m
  have hreal : ((m ^ d : ℕ) : ℝ) ≤
      (((maxShellRadius d m + 1) * #(optimalShellSlice d m) : ℕ) : ℝ) := by exact_mod_cast hnat
  simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, mul_comm] using hreal

/-- **Strict radius-count bound**: whenever `1 ≤ d` and `2 ≤ m`, the number of candidate radii
`maxShellRadius d m + 1` is strictly less than `d * m ^ 2`. -/
theorem succ_maxShellRadius_lt_mul_sq {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) :
    maxShellRadius d m + 1 < d * m ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [maxShellRadius_def]
  have hsub : k + 2 - 1 = k + 1 := by omega
  rw [hsub]
  nlinarith

/-- **Radius-count upper bound**: whenever `1 ≤ d` and `2 ≤ m`,
`maxShellRadius d m + 1 ≤ d * m ^ 2`. -/
theorem succ_maxShellRadius_le_mul_sq {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) :
    maxShellRadius d m + 1 ≤ d * m ^ 2 :=
  Nat.le_of_lt (succ_maxShellRadius_lt_mul_sq hd hm)

/-- Strengthened natural-number pigeonhole inequality for `1 ≤ d` and `2 ≤ m`:
`m ^ d ≤ d * m ^ 2 * #(optimalShellSlice d m)`. -/
theorem pow_le_mul_sq_mul_card_optimalShellSlice {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) :
    m ^ d ≤ d * m ^ 2 * #(optimalShellSlice d m) := by
  calc
    m ^ d ≤ (maxShellRadius d m + 1) * #(optimalShellSlice d m) :=
      pow_le_succ_maxShellRadius_mul_card_optimalShellSlice d m
    _ ≤ (d * m ^ 2) * #(optimalShellSlice d m) :=
      Nat.mul_le_mul_right _ (succ_maxShellRadius_le_mul_sq hd hm)

/-- **Behrend real pigeonhole bound (unreduced form)**: for `1 ≤ d` and `2 ≤ m`,
`(m : ℝ) ^ d / ((d : ℝ) * (m : ℝ) ^ 2) ≤ (#(optimalShellSlice d m) : ℝ)`. -/
theorem div_mul_sq_le_card_optimalShellSlice {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) :
    ((m : ℝ) ^ d) / ((d : ℝ) * (m : ℝ) ^ 2) ≤ (#(optimalShellSlice d m) : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have hm1 : 1 ≤ m := by omega
    exact_mod_cast hm1
  have hdenom_pos : (0 : ℝ) < (d : ℝ) * (m : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ hdenom_pos]
  have hnat := pow_le_mul_sq_mul_card_optimalShellSlice hd hm
  have hreal : ((m ^ d : ℕ) : ℝ) ≤ ((d * m ^ 2 * #(optimalShellSlice d m) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  simpa [Nat.cast_mul, Nat.cast_pow, mul_comm, mul_left_comm, mul_assoc] using hreal

/-- **Behrend real pigeonhole bound (cancelled form)**: for `2 ≤ d` and `2 ≤ m`,
`(m : ℝ) ^ (d - 2) / (d : ℝ) ≤ (#(optimalShellSlice d m) : ℝ)`. -/
theorem pow_sub_two_div_le_card_optimalShellSlice {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) :
    ((m : ℝ) ^ (d - 2)) / (d : ℝ) ≤ (#(optimalShellSlice d m) : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  have hm_ne : (m : ℝ) ≠ 0 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have hm1 : 1 ≤ m := by omega
      exact_mod_cast hm1
    exact ne_of_gt hm_pos
  have hpow_split : (m : ℝ) ^ d = (m : ℝ) ^ (d - 2) * (m : ℝ) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  have hdiv_eq : ((m : ℝ) ^ (d - 2)) / (d : ℝ) = ((m : ℝ) ^ d) / ((d : ℝ) * (m : ℝ) ^ 2) := by
    rw [hpow_split]
    exact (mul_div_mul_right ((m : ℝ) ^ (d - 2)) (d : ℝ) (pow_ne_zero 2 hm_ne)).symm
  rw [hdiv_eq]
  exact div_mul_sq_le_card_optimalShellSlice hd1 hm

/-- Whenever `1 ≤ m`, the optimal shell `optimalShellSlice d m` has positive cardinality. -/
theorem card_optimalShellSlice_pos {d m : ℕ} (hm : 1 ≤ m) :
    0 < #(optimalShellSlice d m) := by
  have hzero_mem : (0 : Fin d → ℕ) ∈ shellSlice d m 0 :=
    mem_shellSlice.mpr ⟨zero_mem_shellBox hm, shellNormSq_zero d⟩
  exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨0, hzero_mem⟩) (card_shellSlice_le_optimal d m 0)

/-- Whenever `1 ≤ m`, the optimal shell `optimalShellSlice d m` is nonempty. -/
theorem optimalShellSlice_nonempty {d m : ℕ} (hm : 1 ≤ m) :
    (optimalShellSlice d m).Nonempty :=
  Finset.card_pos.mp (card_optimalShellSlice_pos hm)

/-- Dimension lower bound via the unit sphere: whenever `2 ≤ m`, `#(optimalShellSlice d m)` is at
least the ambient dimension `d`. -/
theorem le_card_optimalShellSlice_of_two_le_base {d m : ℕ} (hm : 2 ≤ m) :
    d ≤ #(optimalShellSlice d m) := by
  calc
    d = #(shellSlice d m 1) := (card_shellSlice_one hm).symm
    _ ≤ #(optimalShellSlice d m) := card_shellSlice_le_optimal d m 1

/-- **Non-singleton optimal shell in dimension `d ≥ 2`**: whenever `2 ≤ d` and `2 ≤ m`, the
selected spherical shell `optimalShellSlice d m` contains at least `2` distinct lattice vectors. -/
theorem two_le_card_optimalShellSlice {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) :
    2 ≤ #(optimalShellSlice d m) :=
  hd.trans (le_card_optimalShellSlice_of_two_le_base hm)

/-- Exponential-over-quadratic pigeonhole excess in dimension `d ≥ 3`: for `3 ≤ d` and `2 ≤ m`,
the number of candidate radii `maxShellRadius d m + 1` is strictly smaller than `m ^ d`. -/
theorem succ_maxShellRadius_lt_pow {d m : ℕ} (hd : 3 ≤ d) (hm : 2 ≤ m) :
    maxShellRadius d m + 1 < m ^ d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction k with
  | zero =>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hm
    simp only [Nat.zero_add, maxShellRadius_def]
    have hsub : t + 2 - 1 = t + 1 := by omega
    rw [hsub]
    have hcube : (t + 2) ^ 3 = t ^ 3 + 6 * t ^ 2 + 12 * t + 8 := by ring
    rw [hcube]
    nlinarith
  | succ k ih =>
    have hsq : (m - 1) ^ 2 ≤ m ^ (k + 3) := by
      have h1 : (m - 1) ^ 2 < maxShellRadius (k + 3) m + 1 := by
        rw [maxShellRadius_def]
        nlinarith
      exact Nat.le_of_lt (h1.trans ih)
    calc
      maxShellRadius (k + 1 + 3) m + 1
          = maxShellRadius (k + 3) m + 1 + (m - 1) ^ 2 := by
            simp only [maxShellRadius_def]
            ring
      _ < m ^ (k + 3) + m ^ (k + 3) := Nat.add_lt_add_of_lt_of_le ih hsq
      _ = 2 * m ^ (k + 3) := by ring
      _ ≤ m * m ^ (k + 3) := Nat.mul_le_mul_right _ hm
      _ = m ^ (k + 1 + 3) := by ring

/-- Strict real pigeonhole bound for `2 ≤ d` and `2 ≤ m`:
`((m : ℝ) ^ (d - 2)) / (d : ℝ) < (#(optimalShellSlice d m) : ℝ)`. -/
theorem pow_sub_two_div_lt_card_optimalShellSlice {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) :
    ((m : ℝ) ^ (d - 2)) / (d : ℝ) < (#(optimalShellSlice d m) : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  have hm1 : 1 ≤ m := by omega
  have hcard_pos : 0 < #(optimalShellSlice d m) := card_optimalShellSlice_pos hm1
  have hlt_nat : m ^ d < d * m ^ 2 * #(optimalShellSlice d m) := by
    calc
      m ^ d ≤ (maxShellRadius d m + 1) * #(optimalShellSlice d m) :=
        pow_le_succ_maxShellRadius_mul_card_optimalShellSlice d m
      _ < (d * m ^ 2) * #(optimalShellSlice d m) :=
        Nat.mul_lt_mul_of_pos_right (succ_maxShellRadius_lt_mul_sq hd1 hm) hcard_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  rw [div_lt_iff₀ hd_pos]
  have hreal : ((m ^ d : ℕ) : ℝ) < ((d * m ^ 2 * #(optimalShellSlice d m) : ℕ) : ℝ) := by
    exact_mod_cast hlt_nat
  have hpow_split : (m : ℝ) ^ d = (m : ℝ) ^ (d - 2) * (m : ℝ) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  have hsq_pos : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_pos hm_pos
  have hmul_lt : (m : ℝ) ^ (d - 2) * (m : ℝ) ^ 2 <
      ((#(optimalShellSlice d m) : ℝ) * (d : ℝ)) * (m : ℝ) ^ 2 := by
    rw [← hpow_split]
    simpa [Nat.cast_mul, Nat.cast_pow, mul_comm, mul_left_comm, mul_assoc] using hreal
  exact lt_of_mul_lt_mul_right hmul_lt (le_of_lt hsq_pos)

end OptimalShellAndPigeonhole

/-! ### 4. Permutation Symmetries, Supermultiplicativity, and Strict Convexity -/

section SymmetriesAndConvexity

/-- **Coordinate permutation invariance of `shellNormSq`**: precomposing `v : Fin d → ℕ` with any
coordinate permutation `σ : Equiv.Perm (Fin d)` preserves `shellNormSq`. -/
@[scoped simp]
theorem shellNormSq_comp_perm {d : ℕ} (v : Fin d → ℕ) (σ : Equiv.Perm (Fin d)) :
    shellNormSq (v ∘ σ) = shellNormSq v := by
  rw [shellNormSq_def, shellNormSq_def]
  exact Equiv.sum_comp σ (fun j ↦ (v j) ^ 2)

/-- Membership in `shellSlice d m R` is invariant under coordinate permutations
`σ : Equiv.Perm (Fin d)`. -/
theorem mem_shellSlice_comp_perm {d m R : ℕ} {v : Fin d → ℕ} (σ : Equiv.Perm (Fin d)) :
    v ∘ σ ∈ shellSlice d m R ↔ v ∈ shellSlice d m R := by
  rw [mem_shellSlice, mem_shellSlice, mem_shellBox_comp_perm, shellNormSq_comp_perm]

/-- **Induced coordinate-permutation bijection** on a discrete spherical shell
`shellSlice d m R`. -/
def shellSlicePermEquiv (d m R : ℕ) (σ : Equiv.Perm (Fin d)) :
    shellSlice d m R ≃ shellSlice d m R where
  toFun x := ⟨x.1 ∘ σ, (mem_shellSlice_comp_perm σ).mpr x.2⟩
  invFun x := ⟨x.1 ∘ σ.symm, (mem_shellSlice_comp_perm σ.symm).mpr x.2⟩
  left_inv x := by
    ext j
    simp
  right_inv x := by
    ext j
    simp

/-- Underlying vector of `shellSlicePermEquiv d m R σ x`. -/
@[scoped simp]
lemma coe_shellSlicePermEquiv_apply {d m R : ℕ} (σ : Equiv.Perm (Fin d))
    (x : shellSlice d m R) :
    ((shellSlicePermEquiv d m R σ x : shellSlice d m R) : Fin d → ℕ) = x.1 ∘ σ := rfl

/-- Inverse of `shellSlicePermEquiv d m R σ` equals `shellSlicePermEquiv d m R σ.symm`. -/
@[scoped simp]
lemma shellSlicePermEquiv_symm (d m R : ℕ) (σ : Equiv.Perm (Fin d)) :
    (shellSlicePermEquiv d m R σ).symm = shellSlicePermEquiv d m R σ.symm := rfl

/-- Identity law for `shellSlicePermEquiv`. -/
@[scoped simp]
lemma shellSlicePermEquiv_refl (d m R : ℕ) :
    shellSlicePermEquiv d m R (Equiv.refl (Fin d)) = Equiv.refl (shellSlice d m R) := by
  ext x j
  rfl

/-- Contravariant composition law for `shellSlicePermEquiv` under `Equiv.trans`. -/
lemma shellSlicePermEquiv_trans (d m R : ℕ) (σ τ : Equiv.Perm (Fin d)) :
    (shellSlicePermEquiv d m R σ).trans (shellSlicePermEquiv d m R τ) =
      shellSlicePermEquiv d m R (τ.trans σ) := by
  ext x j
  rfl

/-- Precomposition by `σ : Equiv.Perm (Fin d)` maps `shellSlice d m R` onto itself. -/
theorem image_comp_perm_shellSlice (d m R : ℕ) (σ : Equiv.Perm (Fin d)) :
    (shellSlice d m R).image (fun v : Fin d → ℕ ↦ v ∘ σ) = shellSlice d m R := by
  ext v
  rw [Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (mem_shellSlice_comp_perm σ).mpr hu
  · intro hv
    refine ⟨v ∘ σ.symm, (mem_shellSlice_comp_perm σ.symm).mpr hv, ?_⟩
    ext j
    simp

/-- Squared Euclidean norm is additive under tuple concatenation `Fin.append`. -/
theorem shellNormSq_finAppend {d₁ d₂ : ℕ} (u : Fin d₁ → ℕ) (w : Fin d₂ → ℕ) :
    shellNormSq (Fin.append u w) = shellNormSq u + shellNormSq w := by
  rw [shellNormSq_def, Fin.sum_univ_add]
  simp [shellNormSq, Fin.append_left, Fin.append_right]

/-- Concatenating `u ∈ shellSlice d₁ m R₁` and `w ∈ shellSlice d₂ m R₂` produces a vector in
`shellSlice (d₁ + d₂) m (R₁ + R₂)`. -/
theorem mem_shellSlice_finAppend {d₁ d₂ m R₁ R₂ : ℕ} {u : Fin d₁ → ℕ} {w : Fin d₂ → ℕ}
    (hu : u ∈ shellSlice d₁ m R₁) (hw : w ∈ shellSlice d₂ m R₂) :
    Fin.append u w ∈ shellSlice (d₁ + d₂) m (R₁ + R₂) := by
  rw [mem_shellSlice] at hu hw ⊢
  refine ⟨?_, ?_⟩
  · rw [mem_shellBox]
    intro j
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simpa [Fin.append_left] using (mem_shellBox.mp hu.1) i
    · simpa [Fin.append_right] using (mem_shellBox.mp hw.1) i
  · rw [shellNormSq_finAppend, hu.2, hw.2]

/-- Injectivity of the Cartesian concatenation map `(u, w) ↦ Fin.append u w`. -/
private lemma finAppend_prod_injective (d₁ d₂ : ℕ) :
    Function.Injective (fun p : (Fin d₁ → ℕ) × (Fin d₂ → ℕ) ↦ Fin.append p.1 p.2) := by
  rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ h
  have hu : u₁ = u₂ := funext fun i ↦ by
    simpa [Fin.append_left] using congr_fun h (Fin.castAdd d₂ i)
  have hw : w₁ = w₂ := funext fun i ↦ by
    simpa [Fin.append_right] using congr_fun h (Fin.natAdd d₁ i)
  exact Prod.ext hu hw

/-- **Supermultiplicativity of spherical shell cardinalities**: for all dimensions `d₁, d₂`,
base `m`, and radii `R₁, R₂`,
`#(shellSlice d₁ m R₁) * #(shellSlice d₂ m R₂) ≤ #(shellSlice (d₁ + d₂) m (R₁ + R₂))`. -/
theorem card_shellSlice_mul_le_add (d₁ d₂ m R₁ R₂ : ℕ) :
    #(shellSlice d₁ m R₁) * #(shellSlice d₂ m R₂) ≤ #(shellSlice (d₁ + d₂) m (R₁ + R₂)) := by
  rw [← Finset.card_product]
  have hsub : ((shellSlice d₁ m R₁) ×ˢ (shellSlice d₂ m R₂)).image
      (fun p : (Fin d₁ → ℕ) × (Fin d₂ → ℕ) ↦ Fin.append p.1 p.2) ⊆
      shellSlice (d₁ + d₂) m (R₁ + R₂) := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨⟨u, w⟩, hmem, rfl⟩ := hv
    rw [Finset.mem_product] at hmem
    exact mem_shellSlice_finAppend hmem.1 hmem.2
  calc
    #(shellSlice d₁ m R₁ ×ˢ shellSlice d₂ m R₂)
        = #(((shellSlice d₁ m R₁) ×ˢ (shellSlice d₂ m R₂)).image
            (fun p : (Fin d₁ → ℕ) × (Fin d₂ → ℕ) ↦ Fin.append p.1 p.2)) :=
          (Finset.card_image_of_injective _ (finAppend_prod_injective d₁ d₂)).symm
    _ ≤ #(shellSlice (d₁ + d₂) m (R₁ + R₂)) := Finset.card_le_card hsub

/-- **Supermultiplicativity of optimal shell cardinalities across dimension addition**: for all
`d₁, d₂, m : ℕ`, `#(optimalShellSlice d₁ m) * #(optimalShellSlice d₂ m) ≤
#(optimalShellSlice (d₁ + d₂) m)`. -/
theorem card_optimalShellSlice_mul_le_add (d₁ d₂ m : ℕ) :
    #(optimalShellSlice d₁ m) * #(optimalShellSlice d₂ m) ≤
      #(optimalShellSlice (d₁ + d₂) m) := by
  calc
    #(optimalShellSlice d₁ m) * #(optimalShellSlice d₂ m)
        ≤ #(shellSlice (d₁ + d₂) m (optimalShellRadius d₁ m + optimalShellRadius d₂ m)) :=
          card_shellSlice_mul_le_add d₁ d₂ m (optimalShellRadius d₁ m) (optimalShellRadius d₂ m)
    _ ≤ #(optimalShellSlice (d₁ + d₂) m) :=
          card_shellSlice_le_optimal (d₁ + d₂) m
            (optimalShellRadius d₁ m + optimalShellRadius d₂ m)

/-- **Strict-convexity extremality of `shellSlice d m R` under positive-weight convex relations**:
if `u : Fin k → (Fin d → ℕ)` and `v : Fin d → ℕ` all lie in `shellSlice d m R`, `c : Fin k → ℕ`
are positive integer weights (`1 ≤ c i`), and `∑ i, c i * u i j = (∑ i, c i) * v j` holds at every
coordinate `j : Fin d`, then `u i = v` for every `i : Fin k`. -/
theorem eq_of_mem_shellSlice_of_weighted_sum {d m R k : ℕ}
    {c : Fin k → ℕ} (hc : ∀ i : Fin k, 1 ≤ c i)
    {u : Fin k → Fin d → ℕ} (hu : ∀ i : Fin k, u i ∈ shellSlice d m R)
    {v : Fin d → ℕ} (hv : v ∈ shellSlice d m R)
    (havg : ∀ j : Fin d, ∑ i : Fin k, c i * u i j = (∑ i : Fin k, c i) * v j) :
    ∀ i : Fin k, u i = v := by
  have hu_sq : ∀ i : Fin k, ∑ j : Fin d, (u i j : ℤ) ^ 2 = (R : ℤ) :=
    fun i ↦ by exact_mod_cast (mem_shellSlice.mp (hu i)).2
  have hv_sq : ∑ j : Fin d, (v j : ℤ) ^ 2 = (R : ℤ) := by
    exact_mod_cast (mem_shellSlice.mp hv).2
  have havgZ : ∀ j : Fin d,
      ∑ i : Fin k, (c i : ℤ) * (u i j : ℤ) = (∑ i : Fin k, (c i : ℤ)) * (v j : ℤ) :=
    fun j ↦ by exact_mod_cast havg j
  have hquad_zero :
      ∑ i : Fin k, (c i : ℤ) * ∑ j : Fin d, ((u i j : ℤ) - (v j : ℤ)) ^ 2 = 0 := by
    have hexpand : ∀ i : Fin k,
        ∑ j : Fin d, ((u i j : ℤ) - (v j : ℤ)) ^ 2 =
          2 * (R : ℤ) - 2 * ∑ j : Fin d, (u i j : ℤ) * (v j : ℤ) := by
      intro i
      have hterm : ∑ j : Fin d, ((u i j : ℤ) - (v j : ℤ)) ^ 2 =
          (∑ j : Fin d, (u i j : ℤ) ^ 2) -
            2 * (∑ j : Fin d, (u i j : ℤ) * (v j : ℤ)) +
            (∑ j : Fin d, (v j : ℤ) ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hterm, hu_sq i, hv_sq]
      ring
    have hcross :
        ∑ i : Fin k, (c i : ℤ) * ∑ j : Fin d, (u i j : ℤ) * (v j : ℤ) =
          (∑ i : Fin k, (c i : ℤ)) * (R : ℤ) := by
      calc
        ∑ i : Fin k, (c i : ℤ) * ∑ j : Fin d, (u i j : ℤ) * (v j : ℤ)
            = ∑ j : Fin d, (∑ i : Fin k, (c i : ℤ) * (u i j : ℤ)) * (v j : ℤ) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
        _ = ∑ j : Fin d, ((∑ i : Fin k, (c i : ℤ)) * (v j : ℤ)) * (v j : ℤ) :=
              Finset.sum_congr rfl fun j _ ↦ by rw [havgZ j]
        _ = (∑ i : Fin k, (c i : ℤ)) * ∑ j : Fin d, (v j : ℤ) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
        _ = (∑ i : Fin k, (c i : ℤ)) * (R : ℤ) := by rw [hv_sq]
    calc
      ∑ i : Fin k, (c i : ℤ) * ∑ j : Fin d, ((u i j : ℤ) - (v j : ℤ)) ^ 2
          = ∑ i : Fin k,
              (c i : ℤ) * (2 * (R : ℤ) - 2 * ∑ j : Fin d, (u i j : ℤ) * (v j : ℤ)) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hexpand i]
      _ = 2 * (R : ℤ) * (∑ i : Fin k, (c i : ℤ)) -
            2 * ∑ i : Fin k, (c i : ℤ) * ∑ j : Fin d, (u i j : ℤ) * (v j : ℤ) := by
            simp_rw [mul_sub]
            rw [Finset.sum_sub_distrib]
            have hleft : ∑ i : Fin k, (c i : ℤ) * (2 * (R : ℤ)) =
                2 * (R : ℤ) * ∑ i : Fin k, (c i : ℤ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
            have hright : ∑ i : Fin k,
                  (c i : ℤ) * (2 * ∑ j : Fin d, (u i j : ℤ) * (v j : ℤ)) =
                2 * ∑ i : Fin k, (c i : ℤ) * ∑ j : Fin d, (u i j : ℤ) * (v j : ℤ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
            rw [hleft, hright]
      _ = 0 := by
            rw [hcross]
            ring
  intro i
  have hnonneg_outer : ∀ i' ∈ (Finset.univ : Finset (Fin k)),
      (0 : ℤ) ≤ (c i' : ℤ) * ∑ j : Fin d, ((u i' j : ℤ) - (v j : ℤ)) ^ 2 :=
    fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hi_zero : (c i : ℤ) * ∑ j : Fin d, ((u i j : ℤ) - (v j : ℤ)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg_outer).mp hquad_zero i (Finset.mem_univ i)
  have hci_ne : (c i : ℤ) ≠ 0 := by
    have hci := hc i
    omega
  have hsum_j_zero : ∑ j : Fin d, ((u i j : ℤ) - (v j : ℤ)) ^ 2 = 0 :=
    (mul_eq_zero.mp hi_zero).resolve_left hci_ne
  ext j
  have hj_zero : ((u i j : ℤ) - (v j : ℤ)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum_j_zero j
      (Finset.mem_univ j)
  have hdiff_zero : (u i j : ℤ) - (v j : ℤ) = 0 := by nlinarith
  omega

/-- **Three-term progression freeness on `shellSlice d m R`**: if `u, v, w ∈ shellSlice d m R`
satisfy `u j + w j = 2 * v j` for all `j : Fin d`, then `u = v` and `w = v`. -/
theorem eq_of_mem_shellSlice_of_add_eq_two_smul {d m R : ℕ}
    {u v w : Fin d → ℕ} (hu : u ∈ shellSlice d m R) (hv : v ∈ shellSlice d m R)
    (hw : w ∈ shellSlice d m R) (hmid : ∀ j : Fin d, u j + w j = 2 * v j) :
    u = v ∧ w = v := by
  let pts : Fin 2 → Fin d → ℕ := ![u, w]
  let wts : Fin 2 → ℕ := ![1, 1]
  have hwts : ∀ i : Fin 2, 1 ≤ wts i := by
    intro i
    fin_cases i
    · decide
    · decide
  have hpts : ∀ i : Fin 2, pts i ∈ shellSlice d m R := by
    intro i
    fin_cases i
    · exact hu
    · exact hw
  have havg : ∀ j : Fin d, ∑ i : Fin 2, wts i * pts i j = (∑ i : Fin 2, wts i) * v j :=
    fun j ↦ by simpa [Fin.sum_univ_two, wts, pts, Nat.one_mul, Nat.two_mul] using hmid j
  have hall := eq_of_mem_shellSlice_of_weighted_sum hwts hpts hv havg
  exact ⟨hall 0, hall 1⟩

end SymmetriesAndConvexity

/-! ### 5. Small-Parameter Census and Hypothesis-Sharpness Witnesses -/

section CensusAndSharpness

/-- Concrete evaluation `#(shellBox 2 2) = 4`. -/
theorem card_shellBox_two_two : #(shellBox 2 2) = 4 := by simp

/-- Concrete evaluation `#(shellBox 3 3) = 27`. -/
theorem card_shellBox_three_three : #(shellBox 3 3) = 27 := by simp

/-- Concrete evaluation `shellNormSq ![1, 0] = 1`. -/
theorem shellNormSq_pair_one_zero : shellNormSq ![1, 0] = 1 := by
  simp [shellNormSq, Fin.sum_univ_two]

/-- Concrete evaluation `shellNormSq ![2, 1, 0] = 5`. -/
theorem shellNormSq_triple_two_one_zero : shellNormSq ![2, 1, 0] = 5 := by
  simp [shellNormSq, Fin.sum_univ_three]

/-- Concrete evaluation `maxShellRadius 2 2 = 2`. -/
theorem maxShellRadius_two_two : maxShellRadius 2 2 = 2 := rfl

/-- Concrete evaluation `maxShellRadius 3 3 = 12`. -/
theorem maxShellRadius_three_three : maxShellRadius 3 3 = 12 := rfl

/-- Concrete evaluation `#(shellSlice 2 2 0) = 1`. -/
theorem card_shellSlice_two_two_zero : #(shellSlice 2 2 0) = 1 := by decide

/-- Concrete evaluation `#(shellSlice 2 2 1) = 2`. -/
theorem card_shellSlice_two_two_one : #(shellSlice 2 2 1) = 2 :=
  card_shellSlice_one (by decide)

/-- Concrete evaluation `#(shellSlice 2 2 2) = 1`. -/
theorem card_shellSlice_two_two_two : #(shellSlice 2 2 2) = 1 := by decide

/-- Concrete evaluation `optimalShellRadius 2 2 = 1`. -/
theorem optimalShellRadius_two_two : optimalShellRadius 2 2 = 1 := by decide

/-- Concrete evaluation `#(optimalShellSlice 2 2) = 2`. -/
theorem card_optimalShellSlice_two_two : #(optimalShellSlice 2 2) = 2 := by
  rw [optimalShellSlice_def, optimalShellRadius_two_two, card_shellSlice_two_two_one]

/-- Explicit enumeration of `shellSlice 3 3 2` as the three permutations of `(1, 1, 0)`. -/
theorem shellSlice_three_three_two_eq :
    shellSlice 3 3 2 = {![1, 1, 0], ![1, 0, 1], ![0, 1, 1]} := by decide

/-- Concrete evaluation `#(shellSlice 3 3 2) = 3`. -/
theorem card_shellSlice_three_three_two : #(shellSlice 3 3 2) = 3 := by decide

/-- Explicit enumeration of `shellSlice 3 3 5` as the six permutations of `(2, 1, 0)`. -/
theorem shellSlice_three_three_five_eq :
    shellSlice 3 3 5 =
      {![2, 1, 0], ![2, 0, 1], ![1, 2, 0], ![1, 0, 2], ![0, 2, 1], ![0, 1, 2]} := by decide

/-- Concrete evaluation `#(shellSlice 3 3 5) = 6` (the six permutations of `(2, 1, 0)`). -/
theorem card_shellSlice_three_three_five : #(shellSlice 3 3 5) = 6 := by decide

/-- Concrete evaluation `optimalShellRadius 3 3 = 5`. -/
theorem optimalShellRadius_three_three : optimalShellRadius 3 3 = 5 := by decide

/-- Concrete evaluation `#(optimalShellSlice 3 3) = 6`. -/
theorem card_optimalShellSlice_three_three : #(optimalShellSlice 3 3) = 6 := by
  rw [optimalShellSlice_def, optimalShellRadius_three_three, card_shellSlice_three_three_five]

/-- Membership of `![1, 0]` in `shellSlice 2 2 1`. -/
lemma pair_one_zero_mem_shellSlice : ![1, 0] ∈ shellSlice 2 2 1 := by decide

/-- Membership of `![2, 1, 0]` in `shellSlice 3 3 5`. -/
lemma triple_two_one_zero_mem_shellSlice : ![2, 1, 0] ∈ shellSlice 3 3 5 := by decide

/-- Concrete evaluation of `shellSlicePermEquiv 2 2 1 (Equiv.swap 0 1)` swapping `![1, 0]` to
`![0, 1]`. -/
theorem shellSlicePermEquiv_two_two_swap :
    ((shellSlicePermEquiv 2 2 1 (Equiv.swap 0 1)
      ⟨![1, 0], pair_one_zero_mem_shellSlice⟩ : shellSlice 2 2 1) : Fin 2 → ℕ) = ![0, 1] := by
  ext j
  fin_cases j
  · rfl
  · rfl

/-- Concrete evaluation of `shellSlicePermEquiv 3 3 5 (Equiv.swap 0 1)` swapping `![2, 1, 0]` to
`![1, 2, 0]`. -/
theorem shellSlicePermEquiv_three_three_swap :
    ((shellSlicePermEquiv 3 3 5 (Equiv.swap 0 1)
      ⟨![2, 1, 0], triple_two_one_zero_mem_shellSlice⟩ : shellSlice 3 3 5) : Fin 3 → ℕ) =
      ![1, 2, 0] := by
  ext j
  fin_cases j
  · rfl
  · rfl
  · rfl

/-- **Sharpness 1 (`d = 1` collapse)**: in dimension `d = 1`, for every digit bound `m` and every
squared radius `R`, `#(shellSlice 1 m R) ≤ 1` because `(v 0) ^ 2 = R` uniquely determines the
single natural-number coordinate `v 0`. -/
theorem card_shellSlice_one_dim_le_one (m R : ℕ) :
    #(shellSlice 1 m R) ≤ 1 := by
  rw [Finset.card_le_one]
  intro u hu v hv
  rw [mem_shellSlice] at hu hv
  have hsq : (u 0) ^ 2 = (v 0) ^ 2 := by simpa [shellNormSq] using hu.2.trans hv.2.symm
  have hval : u 0 = v 0 := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hsq
  ext j
  fin_cases j
  exact hval

/-- In dimension `d = 1`, even the optimal shell `optimalShellSlice 1 m` has cardinality at most
`1` for every `m : ℕ`, showing `2 ≤ d` is strictly necessary in `two_le_card_optimalShellSlice`. -/
theorem card_optimalShellSlice_one_dim_le_one (m : ℕ) :
    #(optimalShellSlice 1 m) ≤ 1 :=
  card_shellSlice_one_dim_le_one m (optimalShellRadius 1 m)

/-- In dimension `d = 1` with `1 ≤ m`, `#(optimalShellSlice 1 m) = 1`. -/
theorem card_optimalShellSlice_one_dim_eq_one {m : ℕ} (hm : 1 ≤ m) :
    #(optimalShellSlice 1 m) = 1 :=
  Nat.le_antisymm (card_optimalShellSlice_one_dim_le_one m) (card_optimalShellSlice_pos hm)

/-- **Sharpness 2 (`m ≤ 1` collapse)**: when `m ≤ 1`, `#(shellSlice d m R) ≤ 1` in every dimension
`d`, showing `2 ≤ m` is also strictly necessary in `two_le_card_optimalShellSlice`. -/
theorem card_shellSlice_le_one_of_base_le_one {d m R : ℕ} (hm : m ≤ 1) :
    #(shellSlice d m R) ≤ 1 := by
  calc
    #(shellSlice d m R) ≤ #(shellBox d m) := Finset.card_le_card (shellSlice_subset_shellBox d m R)
    _ = m ^ d := card_shellBox d m
    _ ≤ 1 ^ d := Nat.pow_le_pow_left hm d
    _ = 1 := one_pow d

/-- When `m ≤ 1`, `#(optimalShellSlice d m) ≤ 1` in every dimension `d`. -/
theorem card_optimalShellSlice_le_one_of_base_le_one {d m : ℕ} (hm : m ≤ 1) :
    #(optimalShellSlice d m) ≤ 1 :=
  card_shellSlice_le_one_of_base_le_one hm

/-- **Sharpness 3a (origin singleton shell)**: for `1 ≤ m` and arbitrary `d`, the `R = 0` shell
`shellSlice d m 0` equals the singleton `{0}`. -/
theorem shellSlice_zero_radius {d m : ℕ} (hm : 1 ≤ m) :
    shellSlice d m 0 = {0} := by
  ext v
  rw [mem_shellSlice, Finset.mem_singleton, shellNormSq_eq_zero_iff_eq_zero]
  constructor
  · exact fun h ↦ h.2
  · rintro rfl
    exact ⟨zero_mem_shellBox hm, rfl⟩

/-- For `1 ≤ m` and arbitrary `d`, `#(shellSlice d m 0) = 1`. -/
theorem card_shellSlice_zero_radius {d m : ℕ} (hm : 1 ≤ m) :
    #(shellSlice d m 0) = 1 := by
  rw [shellSlice_zero_radius hm, Finset.card_singleton]

/-- **Sharpness 3b (extremal corner singleton shell)**: for `1 ≤ m` and arbitrary `d`, the extremal
shell `shellSlice d m (maxShellRadius d m)` equals the singleton `{fun _ ↦ m - 1}`. -/
theorem shellSlice_maxShellRadius {d m : ℕ} (hm : 1 ≤ m) :
    shellSlice d m (maxShellRadius d m) = {fun _ : Fin d ↦ m - 1} := by
  ext v
  rw [mem_shellSlice, Finset.mem_singleton, shellNormSq_eq_maxShellRadius_iff hm, funext_iff]

/-- For `1 ≤ m` and arbitrary `d`, `#(shellSlice d m (maxShellRadius d m)) = 1`, proving that
radius optimization (rather than taking an arbitrary nonempty shell `R ≤ maxShellRadius d m`) is
strictly necessary to obtain dense spherical shells. -/
theorem card_shellSlice_maxShellRadius {d m : ℕ} (hm : 1 ≤ m) :
    #(shellSlice d m (maxShellRadius d m)) = 1 := by
  rw [shellSlice_maxShellRadius hm, Finset.card_singleton]

end CensusAndSharpness

end Additive.ConvexShell.EuclideanShellSlice
