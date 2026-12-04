module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Dyadic Cubes, Periodic Tiling, and Lipschitz Cutoffs

This module provides the dyadic cube geometry on `Fin n → ℝ`, exact `11^n` periodic tiling for
`11`-dilates, compactly supported `1`-Lipschitz tent cutoffs on `[1/4, 3/4]^n`, and the constant
ratio between `n`-dimensional Hausdorff measure on `EuclideanSpace ℝ (Fin n)` and product Lebesgue
measure on `Fin n → ℝ`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory Set Filter

namespace MeasureTheory

section DyadicCubes

/-- Dyadic side length `2 ^ (-j)` at generation `j : ℕ`. -/
def dyadicScale (j : ℕ) : ℝ := ((2 : ℝ) ^ j)⁻¹

@[simp]
lemma dyadicScale_zero_eq_one : dyadicScale 0 = 1 := by
  simp [dyadicScale]

lemma dyadicScale_succ (j : ℕ) : dyadicScale (j + 1) = dyadicScale j / 2 := by
  simp [dyadicScale, pow_succ, div_eq_mul_inv, mul_comm]

lemma dyadicScale_pos (j : ℕ) : 0 < dyadicScale j := by
  unfold dyadicScale
  positivity

lemma dyadicScale_nonneg (j : ℕ) : 0 ≤ dyadicScale j :=
  (dyadicScale_pos j).le

lemma dyadicScale_le_one (j : ℕ) : dyadicScale j ≤ 1 := by
  unfold dyadicScale
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  exact inv_le_one_of_one_le₀ h1

lemma dyadicScale_mul_two_pow (j : ℕ) : dyadicScale j * (2 : ℝ) ^ j = 1 := by
  unfold dyadicScale
  exact inv_mul_cancel₀ (by positivity)

lemma dyadicScale_anti : Antitone dyadicScale := by
  intro i j hij
  unfold dyadicScale
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hij)

/-- The half-open dyadic cube of generation `j` and integer index `k : Fin n → ℤ`. -/
def dyadicCube (n j : ℕ) (k : Fin n → ℤ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun m ↦ Set.Ico ((k m : ℝ) * dyadicScale j) (((k m : ℝ) + 1) * dyadicScale j)

/-- The center of the dyadic cube `(j, k)`. -/
def dyadicCenter (n j : ℕ) (k : Fin n → ℤ) : Fin n → ℝ :=
  fun m ↦ ((k m : ℝ) + (1 / 2 : ℝ)) * dyadicScale j

@[simp]
lemma dyadicCenter_apply (n j : ℕ) (k : Fin n → ℤ) (m : Fin n) :
    dyadicCenter n j k m = ((k m : ℝ) + (1 / 2 : ℝ)) * dyadicScale j := rfl

/-- The `11`-dilate of the dyadic cube `(j, k)`, extending `5` cubes in each coordinate
direction. -/
def dyadicDilate11 (n j : ℕ) (k : Fin n → ℤ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun m ↦ Set.Ico (((k m : ℝ) - 5) * dyadicScale j) (((k m : ℝ) + 6) * dyadicScale j)

/-- The unit half-open cube `[0, 1)^n` in `Fin n → ℝ`. -/
def unitIcoCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1

/-- The unit half-open cube `(0, 1]^n` in `Fin n → ℝ`. -/
def unitIocCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Ioc (0 : ℝ) 1

/-- The grid of `2^(j * n)` integer indices parametrizing generation-`j` dyadic cubes in
`[0, 1)^n`. -/
def dyadicGrid (n j : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Ico (0 : ℤ) ((2 : ℤ) ^ j)

/-- The `11^n` integer offset vectors in `[-5, 5]^n`. -/
def offsetGrid11 (n : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-5 : ℤ) 5

/-- The parent index of a dyadic cube index `k : Fin n → ℤ`. -/
def dyadicParent {n : ℕ} (k : Fin n → ℤ) : Fin n → ℤ :=
  fun m ↦ k m / 2

/-- The `2^n` child indices of a dyadic cube index `k : Fin n → ℤ`. -/
def dyadicChildren {n : ℕ} (k : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun m ↦ {2 * k m, 2 * k m + 1}

/-- The countable union of all dyadic coordinate hyperplanes in `Fin n → ℝ`. -/
def dyadicBoundary (n : ℕ) : Set (Fin n → ℝ) :=
  ⋃ (m : Fin n) (j : ℕ) (z : ℤ), {x : Fin n → ℝ | x m = (z : ℝ) * dyadicScale j}

lemma mem_dyadicCube_iff {n j : ℕ} {k : Fin n → ℤ} {x : Fin n → ℝ} :
    x ∈ dyadicCube n j k ↔
      ∀ m : Fin n, x m ∈ Set.Ico ((k m : ℝ) * dyadicScale j) (((k m : ℝ) + 1) * dyadicScale j) :=
  Set.mem_univ_pi

lemma mem_dyadicDilate11_iff {n j : ℕ} {k : Fin n → ℤ} {x : Fin n → ℝ} :
    x ∈ dyadicDilate11 n j k ↔
      ∀ m : Fin n,
        x m ∈ Set.Ico (((k m : ℝ) - 5) * dyadicScale j) (((k m : ℝ) + 6) * dyadicScale j) :=
  Set.mem_univ_pi

lemma mem_unitIcoCube_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ unitIcoCube n ↔ ∀ m : Fin n, x m ∈ Set.Ico (0 : ℝ) 1 :=
  Set.mem_univ_pi

lemma mem_unitIocCube_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ unitIocCube n ↔ ∀ m : Fin n, x m ∈ Set.Ioc (0 : ℝ) 1 :=
  Set.mem_univ_pi

lemma mem_dyadicGrid_iff {n j : ℕ} {k : Fin n → ℤ} :
    k ∈ dyadicGrid n j ↔ ∀ m : Fin n, 0 ≤ k m ∧ k m < (2 : ℤ) ^ j := by
  simp [dyadicGrid, Fintype.mem_piFinset, Finset.mem_Ico]

lemma mem_dyadicChildren_iff {n : ℕ} {k k' : Fin n → ℤ} :
    k' ∈ dyadicChildren k ↔ ∀ m : Fin n, k' m = 2 * k m ∨ k' m = 2 * k m + 1 := by
  simp [dyadicChildren, Fintype.mem_piFinset]

lemma dyadicCenter_mem_dyadicCube (n j : ℕ) (k : Fin n → ℤ) :
    dyadicCenter n j k ∈ dyadicCube n j k := by
  intro m _
  have hs := dyadicScale_pos j
  simp only [dyadicCenter_apply, Set.mem_Ico]
  constructor <;> nlinarith

lemma dyadicCube_subset_dyadicDilate11 (n j : ℕ) (k : Fin n → ℤ) :
    dyadicCube n j k ⊆ dyadicDilate11 n j k := by
  intro x hx m _
  have hxm := hx m (Set.mem_univ m)
  have hs := dyadicScale_pos j
  simp only [Set.mem_Ico] at hxm ⊢
  constructor <;> nlinarith

lemma measurableSet_dyadicCube (n j : ℕ) (k : Fin n → ℤ) :
    MeasurableSet (dyadicCube n j k) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

lemma measurableSet_dyadicDilate11 (n j : ℕ) (k : Fin n → ℤ) :
    MeasurableSet (dyadicDilate11 n j k) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

lemma measurableSet_unitIcoCube (n : ℕ) : MeasurableSet (unitIcoCube n) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

lemma measurableSet_unitIocCube (n : ℕ) : MeasurableSet (unitIocCube n) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc

lemma volume_dyadicCube (n j : ℕ) (k : Fin n → ℤ) :
    volume (dyadicCube n j k) = ENNReal.ofReal ((dyadicScale j) ^ n) := by
  rw [dyadicCube, volume_pi_pi]
  have hprod : (∏ m : Fin n, volume (Set.Ico ((k m : ℝ) * dyadicScale j)
      (((k m : ℝ) + 1) * dyadicScale j))) = ∏ _m : Fin n, ENNReal.ofReal (dyadicScale j) := by
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [Real.volume_Ico]
    congr 1
    ring
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (dyadicScale_nonneg j)]

lemma volume_real_dyadicCube (n j : ℕ) (k : Fin n → ℤ) :
    volume.real (dyadicCube n j k) = (dyadicScale j) ^ n := by
  rw [Measure.real, volume_dyadicCube, ENNReal.toReal_ofReal (pow_nonneg (dyadicScale_nonneg j) n)]

lemma volume_dyadicDilate11 (n j : ℕ) (k : Fin n → ℤ) :
    volume (dyadicDilate11 n j k) = ENNReal.ofReal ((11 * dyadicScale j) ^ n) := by
  rw [dyadicDilate11, volume_pi_pi]
  have hprod : (∏ m : Fin n, volume (Set.Ico (((k m : ℝ) - 5) * dyadicScale j)
      (((k m : ℝ) + 6) * dyadicScale j))) =
      ∏ _m : Fin n, ENNReal.ofReal (11 * dyadicScale j) := by
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [Real.volume_Ico]
    congr 1
    ring
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (mul_nonneg (by norm_num) (dyadicScale_nonneg j))]

lemma volume_real_dyadicDilate11 (n j : ℕ) (k : Fin n → ℤ) :
    volume.real (dyadicDilate11 n j k) = (11 * dyadicScale j) ^ n := by
  rw [Measure.real, volume_dyadicDilate11,
    ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg (by norm_num) (dyadicScale_nonneg j)) n)]

lemma volume_unitIcoCube (n : ℕ) : volume (unitIcoCube n) = 1 := by
  rw [unitIcoCube, volume_pi_pi]
  simp [Real.volume_Ico]

lemma volume_unitIocCube (n : ℕ) : volume (unitIocCube n) = 1 := by
  rw [unitIocCube, volume_pi_pi]
  simp [Real.volume_Ioc]

lemma unitIcoCube_ae_eq_unitIocCube (n : ℕ) :
    (unitIcoCube n : Set (Fin n → ℝ)) =ᵐ[volume] unitIocCube n := by
  have h : ∀ m : Fin n, (Set.Ico (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Set.Ioc (0 : ℝ) 1 :=
    fun _ ↦ Ico_ae_eq_Ioc
  rw [unitIcoCube, unitIocCube]
  exact Measure.ae_eq_set_pi fun m _ ↦ h m

lemma dyadicCube_pairwiseDisjoint (n j : ℕ) :
    Pairwise fun k₁ k₂ : Fin n → ℤ ↦ Disjoint (dyadicCube n j k₁) (dyadicCube n j k₂) := by
  intro k₁ k₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  funext m
  have h1 := hx₁ m (Set.mem_univ m)
  have h2 := hx₂ m (Set.mem_univ m)
  have hs := dyadicScale_pos j
  simp only [Set.mem_Ico] at h1 h2
  have hlt1 : (k₁ m : ℝ) < (k₂ m : ℝ) + 1 := by nlinarith
  have hlt2 : (k₂ m : ℝ) < (k₁ m : ℝ) + 1 := by nlinarith
  have hi1 : k₁ m < k₂ m + 1 := by exact_mod_cast hlt1
  have hi2 : k₂ m < k₁ m + 1 := by exact_mod_cast hlt2
  omega

/-- Unique generation-`j` dyadic index containing a point `x : Fin n → ℝ`. -/
def dyadicIndex (n j : ℕ) (x : Fin n → ℝ) : Fin n → ℤ :=
  fun m ↦ ⌊x m * (2 : ℝ) ^ j⌋

lemma mem_dyadicCube_dyadicIndex (n j : ℕ) (x : Fin n → ℝ) :
    x ∈ dyadicCube n j (dyadicIndex n j x) := by
  intro m _
  have hpow : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hfl : ((⌊x m * (2 : ℝ) ^ j⌋ : ℤ) : ℝ) ≤ x m * (2 : ℝ) ^ j := Int.floor_le _
  have hlt : x m * (2 : ℝ) ^ j < ((⌊x m * (2 : ℝ) ^ j⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  simp only [dyadicIndex, dyadicScale, Set.mem_Ico]
  constructor
  · exact (mul_inv_le_iff₀ hpow).mpr hfl
  · exact (lt_mul_inv_iff₀ hpow).mpr hlt

lemma dyadicIndex_eq_of_mem {n j : ℕ} {k : Fin n → ℤ} {x : Fin n → ℝ}
    (hx : x ∈ dyadicCube n j k) : dyadicIndex n j x = k := by
  by_contra hne
  exact Set.disjoint_left.mp (dyadicCube_pairwiseDisjoint n j hne)
    (mem_dyadicCube_dyadicIndex n j x) hx

lemma dyadicCube_subset_parent (n j : ℕ) (k : Fin n → ℤ) :
    dyadicCube n (j + 1) k ⊆ dyadicCube n j (dyadicParent k) := by
  intro x hx m _
  have hxm := hx m (Set.mem_univ m)
  have hs := dyadicScale_pos j
  simp only [Set.mem_Ico, dyadicScale_succ, dyadicParent] at hxm ⊢
  have hdiv : 2 * (k m / 2) ≤ k m ∧ k m ≤ 2 * (k m / 2) + 1 := by omega
  have h1 : (2 * ((k m / 2 : ℤ) : ℝ)) ≤ (k m : ℝ) := by exact_mod_cast hdiv.1
  have h2 : (k m : ℝ) ≤ 2 * ((k m / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast hdiv.2
  constructor <;> nlinarith

lemma dyadicCube_subset_ancestor (n j d : ℕ) (k : Fin n → ℤ) :
    dyadicCube n (j + d) k ⊆ dyadicCube n j (dyadicParent^[d] k) := by
  induction d generalizing k with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply]
    exact (dyadicCube_subset_parent n (j + d) k).trans (ih (dyadicParent k))

lemma dyadicCube_eq_biUnion_children (n j : ℕ) (k : Fin n → ℤ) :
    dyadicCube n j k = ⋃ k' ∈ dyadicChildren k, dyadicCube n (j + 1) k' := by
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · intro hx
    refine ⟨dyadicIndex n (j + 1) x, ?_, mem_dyadicCube_dyadicIndex n (j + 1) x⟩
    simp only [dyadicChildren, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton]
    intro m
    have hxm := hx m (Set.mem_univ m)
    have hxm' := mem_dyadicCube_dyadicIndex n (j + 1) x m (Set.mem_univ m)
    have hs := dyadicScale_pos j
    simp only [Set.mem_Ico, dyadicScale_succ] at hxm hxm'
    have hlo : (2 * k m : ℝ) < (dyadicIndex n (j + 1) x m : ℝ) + 1 := by nlinarith
    have hhi : (dyadicIndex n (j + 1) x m : ℝ) < (2 * k m + 2 : ℝ) := by nlinarith
    have hi1 : 2 * k m < dyadicIndex n (j + 1) x m + 1 := by exact_mod_cast hlo
    have hi2 : dyadicIndex n (j + 1) x m < 2 * k m + 2 := by exact_mod_cast hhi
    omega
  · rintro ⟨k', hk', hx⟩
    have hpar : dyadicParent k' = k := by
      funext m
      have hm := Fintype.mem_piFinset.mp hk' m
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      simp only [dyadicParent]
      rcases hm with h | h <;> omega
    exact hpar ▸ dyadicCube_subset_parent n j k' hx

lemma dyadicCube_subset_or_disjoint {n j₁ j₂ : ℕ} {k₁ k₂ : Fin n → ℤ} (hle : j₁ ≤ j₂) :
    dyadicCube n j₂ k₂ ⊆ dyadicCube n j₁ k₁ ∨
      Disjoint (dyadicCube n j₂ k₂) (dyadicCube n j₁ k₁) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  by_cases h : dyadicParent^[d] k₂ = k₁
  · left
    exact h ▸ dyadicCube_subset_ancestor n j₁ d k₂
  · right
    exact (dyadicCube_pairwiseDisjoint n j₁ h).mono_left
      (dyadicCube_subset_ancestor n j₁ d k₂)

lemma unitIcoCube_eq_biUnion_dyadicGrid (n j : ℕ) :
    unitIcoCube n = ⋃ k ∈ dyadicGrid n j, dyadicCube n j k := by
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · intro hx
    refine ⟨dyadicIndex n j x, ?_, mem_dyadicCube_dyadicIndex n j x⟩
    simp only [dyadicGrid, Fintype.mem_piFinset, Finset.mem_Ico]
    intro m
    have hxm := hx m (Set.mem_univ m)
    have hpow : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    simp only [Set.mem_Ico] at hxm
    simp only [dyadicIndex]
    constructor
    · exact Int.floor_nonneg.mpr (mul_nonneg hxm.1 hpow.le)
    · have hlt : x m * (2 : ℝ) ^ j < ((2 : ℤ) ^ j : ℝ) := by
        calc x m * (2 : ℝ) ^ j < 1 * (2 : ℝ) ^ j := mul_lt_mul_of_pos_right hxm.2 hpow
          _ = ((2 : ℤ) ^ j : ℝ) := by norm_cast; rw [one_mul]
      exact Int.floor_lt.mpr (by exact_mod_cast hlt)
  · rintro ⟨k, hk, hx⟩ m _
    have hkm := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hk m)
    have hxm := hx m (Set.mem_univ m)
    have hs := dyadicScale_pos j
    have hmul := dyadicScale_mul_two_pow j
    simp only [Set.mem_Ico] at hxm ⊢
    have h0 : (0 : ℝ) ≤ (k m : ℝ) := by exact_mod_cast hkm.1
    have h1 : (k m : ℝ) + 1 ≤ (2 : ℝ) ^ j := by
      have : k m + 1 ≤ (2 : ℤ) ^ j := by omega
      exact_mod_cast this
    constructor
    · exact le_trans (mul_nonneg h0 hs.le) hxm.1
    · calc x m < ((k m : ℝ) + 1) * dyadicScale j := hxm.2
        _ ≤ (2 : ℝ) ^ j * dyadicScale j := mul_le_mul_of_nonneg_right h1 hs.le
        _ = 1 := by rw [mul_comm]; exact hmul

lemma dyadicDilate11_eq_biUnion (n j : ℕ) (k : Fin n → ℤ) :
    dyadicDilate11 n j k = ⋃ r ∈ offsetGrid11 n, dyadicCube n j (k + r) := by
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · intro hx
    refine ⟨dyadicIndex n j x - k, ?_, by
      simpa only [add_sub_cancel] using mem_dyadicCube_dyadicIndex n j x⟩
    simp only [offsetGrid11, Fintype.mem_piFinset, Finset.mem_Icc, Pi.sub_apply]
    intro m
    have hxm := hx m (Set.mem_univ m)
    have hxm' := mem_dyadicCube_dyadicIndex n j x m (Set.mem_univ m)
    have hs := dyadicScale_pos j
    simp only [Set.mem_Ico] at hxm hxm'
    have hlo : (k m : ℝ) - 5 < (dyadicIndex n j x m : ℝ) + 1 := by nlinarith
    have hhi : (dyadicIndex n j x m : ℝ) < (k m : ℝ) + 6 := by nlinarith
    have hi1 : k m - 5 < dyadicIndex n j x m + 1 := by exact_mod_cast hlo
    have hi2 : dyadicIndex n j x m < k m + 6 := by exact_mod_cast hhi
    omega
  · rintro ⟨r, hr, hx⟩ m _
    have hrm := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hr m)
    have hxm := hx m (Set.mem_univ m)
    have hs := dyadicScale_pos j
    simp only [Set.mem_Ico, Pi.add_apply, Int.cast_add] at hxm ⊢
    have hlo : (-5 : ℝ) ≤ (r m : ℝ) := by exact_mod_cast hrm.1
    have hhi : (r m : ℝ) ≤ 5 := by exact_mod_cast hrm.2
    constructor <;> nlinarith

lemma card_offsetGrid11 (n : ℕ) : (offsetGrid11 n).card = 11 ^ n := by
  simp only [offsetGrid11, Fintype.card_piFinset, Int.card_Icc]
  norm_num

lemma volume_dyadicBoundary (n : ℕ) : volume (dyadicBoundary n) = 0 := by
  rw [dyadicBoundary]
  refine measure_iUnion_null fun m ↦ measure_iUnion_null fun j ↦ measure_iUnion_null fun z ↦ ?_
  have hsub : {x : Fin n → ℝ | x m = (z : ℝ) * dyadicScale j} =
      Set.univ.pi (Function.update (fun _ : Fin n ↦ (Set.univ : Set ℝ)) m
        {(z : ℝ) * dyadicScale j}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · intro h i
      by_cases hi : i = m
      · subst hi; simp [h]
      · simp [hi]
    · intro h
      simpa using h m
  rw [hsub, volume_pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
  simp

lemma dyadicCube_dist_le {n j : ℕ} {k : Fin n → ℤ} {x y : Fin n → ℝ}
    (hx : x ∈ dyadicCube n j k) (hy : y ∈ dyadicCube n j k) :
    ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ ≤ Real.sqrt n * dyadicScale j := by
  rw [EuclideanSpace.norm_eq]
  have hs := dyadicScale_nonneg j
  have hsum : ∑ m : Fin n, ‖x m - y m‖ ^ 2 ≤ (n : ℝ) * (dyadicScale j) ^ 2 := by
    calc ∑ m : Fin n, ‖x m - y m‖ ^ 2
        ≤ ∑ _m : Fin n, (dyadicScale j) ^ 2 := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have hxm := hx m (Set.mem_univ m)
          have hym := hy m (Set.mem_univ m)
          simp only [Set.mem_Ico] at hxm hym
          rw [Real.norm_eq_abs, sq_abs]
          have hle : |x m - y m| ≤ dyadicScale j := abs_le.mpr ⟨by linarith, by linarith⟩
          nlinarith [sq_abs (x m - y m)]
      _ = (n : ℝ) * (dyadicScale j) ^ 2 := by simp
  calc √(∑ m : Fin n, ‖(WithLp.toLp 2 x - WithLp.toLp 2 y) m‖ ^ 2)
      ≤ √((n : ℝ) * (dyadicScale j) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √n * dyadicScale j := by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hs]

lemma dyadicCube_dist_center_le {n j : ℕ} {k : Fin n → ℤ} {x : Fin n → ℝ}
    (hx : x ∈ dyadicCube n j k) :
    ‖WithLp.toLp 2 x - WithLp.toLp 2 (dyadicCenter n j k)‖ ≤
      (1 / 2 : ℝ) * Real.sqrt n * dyadicScale j := by
  rw [EuclideanSpace.norm_eq]
  have hs := dyadicScale_nonneg j
  have hsum : ∑ m : Fin n, ‖x m - dyadicCenter n j k m‖ ^ 2 ≤
      (n : ℝ) * ((1 / 2 : ℝ) * dyadicScale j) ^ 2 := by
    calc ∑ m : Fin n, ‖x m - dyadicCenter n j k m‖ ^ 2
        ≤ ∑ _m : Fin n, ((1 / 2 : ℝ) * dyadicScale j) ^ 2 := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have hxm := hx m (Set.mem_univ m)
          simp only [Set.mem_Ico, dyadicCenter_apply] at hxm ⊢
          rw [Real.norm_eq_abs, sq_abs]
          have hle : |x m - ((k m : ℝ) + 1 / 2) * dyadicScale j| ≤ (1 / 2 : ℝ) * dyadicScale j :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          nlinarith [sq_abs (x m - ((k m : ℝ) + 1 / 2) * dyadicScale j)]
      _ = (n : ℝ) * ((1 / 2 : ℝ) * dyadicScale j) ^ 2 := by simp
  calc √(∑ m : Fin n, ‖(WithLp.toLp 2 x - WithLp.toLp 2 (dyadicCenter n j k)) m‖ ^ 2)
      ≤ √((n : ℝ) * ((1 / 2 : ℝ) * dyadicScale j) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = (1 / 2 : ℝ) * √n * dyadicScale j := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (by positivity)]
        ring

lemma dyadicDilate11_coord_dist_le {n j : ℕ} {k : Fin n → ℤ} {x y : Fin n → ℝ}
    (hx : x ∈ dyadicDilate11 n j k) (hy : y ∈ dyadicDilate11 n j k) (m : Fin n) :
    |x m - y m| ≤ 11 * dyadicScale j := by
  have hxm := hx m (Set.mem_univ m)
  have hym := hy m (Set.mem_univ m)
  simp only [Set.mem_Ico] at hxm hym
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Translating a dyadic cube by an integer vector shifts its index by `2^j * q`. -/
lemma dyadicCube_add_int (n j : ℕ) (k q : Fin n → ℤ) :
    (fun x : Fin n → ℝ ↦ fun m ↦ x m + (q m : ℝ)) ⁻¹'
        dyadicCube n j (fun m ↦ k m + (2 : ℤ) ^ j * q m) =
      dyadicCube n j k := by
  ext x
  simp only [Set.mem_preimage, dyadicCube, Set.mem_univ_pi, Set.mem_Ico,
    Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  have hmul := dyadicScale_mul_two_pow j
  refine forall_congr' fun m ↦ ?_
  have hshift : (2 : ℝ) ^ j * (q m : ℝ) * dyadicScale j = (q m : ℝ) := by
    calc (2 : ℝ) ^ j * (q m : ℝ) * dyadicScale j
        = (dyadicScale j * (2 : ℝ) ^ j) * (q m : ℝ) := by ring
      _ = (q m : ℝ) := by rw [hmul, one_mul]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- Exact `11^n` tiling identity: summing the integral of a `ℤ^n`-periodic integrable function
over `11 Q` for all generation-`j` dyadic cubes `Q ⊆ [0, 1)^n` gives `11^n` times its integral
over `(0, 1]^n`. -/
theorem sum_dyadicDilate11_integral_periodic {n j : ℕ} {G : (Fin n → ℝ) → ℝ}
    (hper : ∀ (x : Fin n → ℝ) (q : Fin n → ℤ), G (fun m ↦ x m + (q m : ℝ)) = G x)
    (hint : IntegrableOn G (unitIocCube n) volume) :
    ∑ k ∈ dyadicGrid n j, ∫ x in dyadicDilate11 n j k, G x =
      (11 : ℝ) ^ n * ∫ x in unitIocCube n, G x := by
  have hint_ico : IntegrableOn G (unitIcoCube n) volume :=
    hint.congr_set_ae (unitIcoCube_ae_eq_unitIocCube n)
  have hshift_eq : ∀ (k q : Fin n → ℤ),
      ∫ x in dyadicCube n j (fun m ↦ k m + (2 : ℤ) ^ j * q m), G x =
        ∫ x in dyadicCube n j k, G x := by
    intro k q
    let a : Fin n → ℝ := fun m ↦ (q m : ℝ)
    have hpre : (fun x : Fin n → ℝ ↦ x + a) ⁻¹'
        dyadicCube n j (fun m ↦ k m + (2 : ℤ) ^ j * q m) =
        dyadicCube n j k := dyadicCube_add_int n j k q
    have hmp : MeasurePreserving (fun x : Fin n → ℝ ↦ x + a) volume volume :=
      measurePreserving_add_right volume a
    have h1 := hmp.setIntegral_preimage_emb (measurableEmbedding_addRight a) G
      (dyadicCube n j (fun m ↦ k m + (2 : ℤ) ^ j * q m))
    rw [hpre] at h1
    rw [← h1]
    refine setIntegral_congr_fun (measurableSet_dyadicCube n j k) fun x _ ↦ ?_
    exact hper x q
  have hcube_int : ∀ (k : Fin n → ℤ), IntegrableOn G (dyadicCube n j k) volume := by
    intro k
    let p : ℤ := (2 : ℤ) ^ j
    have hp : 0 < p := by positivity
    let k' : Fin n → ℤ := fun m ↦ k m % p
    let q : Fin n → ℤ := fun m ↦ k m / p
    have hk_eq : k = fun m ↦ k' m + (2 : ℤ) ^ j * q m := by
      funext m
      dsimp only [k', q]
      linarith [Int.emod_add_mul_ediv (k m) p]
    have hk'_mem : k' ∈ dyadicGrid n j := by
      simp only [dyadicGrid, Fintype.mem_piFinset, Finset.mem_Ico, k']
      intro m
      exact ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
    have hsub : dyadicCube n j k' ⊆ unitIcoCube n := by
      rw [unitIcoCube_eq_biUnion_dyadicGrid n j]
      exact Set.subset_biUnion_of_mem hk'_mem
    have hint_k' : IntegrableOn G (dyadicCube n j k') volume := hint_ico.mono_set hsub
    let a : Fin n → ℝ := fun m ↦ (q m : ℝ)
    have hpre : (fun x : Fin n → ℝ ↦ x + a) ⁻¹' dyadicCube n j k = dyadicCube n j k' := by
      rw [hk_eq]
      exact dyadicCube_add_int n j k' q
    have hmp : MeasurePreserving (fun x : Fin n → ℝ ↦ x + a) volume volume :=
      measurePreserving_add_right volume a
    have hcomp : IntegrableOn (fun x ↦ G (x + a)) (dyadicCube n j k') volume := by
      refine hint_k'.congr_fun (fun x _ ↦ (hper x q).symm) (measurableSet_dyadicCube n j k')
    rw [← hpre] at hcomp
    exact (hmp.integrableOn_comp_preimage (measurableEmbedding_addRight a)).mp hcomp
  have hstep1 : ∀ k ∈ dyadicGrid n j,
      ∫ x in dyadicDilate11 n j k, G x =
        ∑ r ∈ offsetGrid11 n, ∫ x in dyadicCube n j (k + r), G x := by
    intro k _
    rw [dyadicDilate11_eq_biUnion]
    refine integral_biUnion_finset (offsetGrid11 n)
      (fun r _ ↦ measurableSet_dyadicCube n j (k + r)) ?_ (fun r _ ↦ hcube_int (k + r))
    intro r₁ _ r₂ _ hne
    exact dyadicCube_pairwiseDisjoint n j (fun h ↦ hne (add_left_cancel h))
  have hstep2 : ∀ r ∈ offsetGrid11 n,
      ∑ k ∈ dyadicGrid n j, ∫ x in dyadicCube n j (k + r), G x =
        ∑ k' ∈ dyadicGrid n j, ∫ x in dyadicCube n j k', G x := by
    intro r _
    let p : ℤ := (2 : ℤ) ^ j
    have hp : 0 < p := by positivity
    let f : (Fin n → ℤ) → (Fin n → ℤ) := fun k m ↦ (k m + r m) % p
    refine Finset.sum_bij (fun k _ ↦ f k) ?_ ?_ ?_ ?_
    · intro k _
      simp only [dyadicGrid, Fintype.mem_piFinset, Finset.mem_Ico, f]
      intro m
      exact ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      funext m
      have h1 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hk₁ m)
      have h2 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hk₂ m)
      have hm : (k₁ m + r m) % p = (k₂ m + r m) % p := congrFun heq m
      let c : ℤ := (k₁ m + r m) / p - (k₂ m + r m) / p
      have hc : k₁ m - k₂ m = p * c := by
        have h1m := Int.emod_add_mul_ediv (k₁ m + r m) p
        have h2m := Int.emod_add_mul_ediv (k₂ m + r m) p
        dsimp only [c]
        linarith
      have hlt : |k₁ m - k₂ m| < p := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hc0 : c = 0 := by
        by_contra hne
        have h1c : 1 ≤ |c| := Int.one_le_abs hne
        have hmul : p ≤ p * |c| := le_mul_of_one_le_right hp.le h1c
        have habs : |k₁ m - k₂ m| = p * |c| := by rw [hc, abs_mul, abs_of_pos hp]
        linarith
      rw [hc0, mul_zero] at hc
      omega
    · intro k' hk'
      let k : Fin n → ℤ := fun m ↦ (k' m - r m) % p
      refine ⟨k, ?_, ?_⟩
      · simp only [dyadicGrid, Fintype.mem_piFinset, Finset.mem_Ico, k]
        intro m
        exact ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
      · funext m
        have hm := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hk' m)
        simp only [f, k]
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, sub_add_cancel,
          Int.emod_eq_of_lt hm.1 hm.2]
    · intro k _
      let q : Fin n → ℤ := fun m ↦ (k m + r m) / p
      have heq : k + r = fun m ↦ f k m + (2 : ℤ) ^ j * q m := by
        funext m
        simp only [Pi.add_apply, f, q]
        linarith [Int.emod_add_mul_ediv (k m + r m) p]
      rw [heq]
      exact hshift_eq (f k) q
  have hunit : ∑ k' ∈ dyadicGrid n j, ∫ x in dyadicCube n j k', G x =
      ∫ x in unitIocCube n, G x := by
    rw [← setIntegral_congr_set (unitIcoCube_ae_eq_unitIocCube n),
      unitIcoCube_eq_biUnion_dyadicGrid n j]
    symm
    refine integral_biUnion_finset (dyadicGrid n j)
      (fun k _ ↦ measurableSet_dyadicCube n j k) ?_ (fun k _ ↦ hcube_int k)
    intro k₁ _ k₂ _ hne
    exact dyadicCube_pairwiseDisjoint n j hne
  calc ∑ k ∈ dyadicGrid n j, ∫ x in dyadicDilate11 n j k, G x
      = ∑ k ∈ dyadicGrid n j, ∑ r ∈ offsetGrid11 n, ∫ x in dyadicCube n j (k + r), G x :=
        Finset.sum_congr rfl hstep1
    _ = ∑ r ∈ offsetGrid11 n, ∑ k ∈ dyadicGrid n j, ∫ x in dyadicCube n j (k + r), G x :=
        Finset.sum_comm
    _ = ∑ _r ∈ offsetGrid11 n, ∫ x in unitIocCube n, G x := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [hstep2 r hr, hunit]
    _ = (11 : ℝ) ^ n * ∫ x in unitIocCube n, G x := by
        rw [Finset.sum_const, card_offsetGrid11, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

end DyadicCubes

section PeriodicCutoff

/-- One-dimensional piecewise linear tent equal to `1` on `[1/4, 3/4]` and `0` outside
`(1/8, 7/8)`. -/
def tent1D (t : ℝ) : ℝ :=
  max 0 (min 1 (min (8 * (t - 1 / 8)) (8 * (7 / 8 - t))))

lemma tent1D_nonneg (t : ℝ) : 0 ≤ tent1D t :=
  le_max_left _ _

lemma tent1D_le_one (t : ℝ) : tent1D t ≤ 1 := by
  unfold tent1D
  exact max_le zero_le_one (min_le_left _ _)

lemma tent1D_eq_one {t : ℝ} (h1 : (1 / 4 : ℝ) ≤ t) (h2 : t ≤ 3 / 4) : tent1D t = 1 := by
  unfold tent1D
  have ha : 1 ≤ 8 * (t - 1 / 8) := by linarith
  have hb : 1 ≤ 8 * (7 / 8 - t) := by linarith
  have hmin : min 1 (min (8 * (t - 1 / 8)) (8 * (7 / 8 - t))) = 1 :=
    min_eq_left (le_min ha hb)
  rw [hmin]
  norm_num

lemma tent1D_eq_zero_of_le {t : ℝ} (h : t ≤ 1 / 8) : tent1D t = 0 := by
  unfold tent1D
  have h1 : 8 * (t - 1 / 8) ≤ 0 := by linarith
  exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans h1))

lemma tent1D_eq_zero_of_ge {t : ℝ} (h : (7 / 8 : ℝ) ≤ t) : tent1D t = 0 := by
  unfold tent1D
  have h1 : 8 * (7 / 8 - t) ≤ 0 := by linarith
  exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans h1))

lemma abs_tent1D_sub_le (s t : ℝ) : |tent1D s - tent1D t| ≤ 8 * |s - t| := by
  unfold tent1D
  have h1 : |max 0 (min 1 (min (8 * (s - 1 / 8)) (8 * (7 / 8 - s)))) -
      max 0 (min 1 (min (8 * (t - 1 / 8)) (8 * (7 / 8 - t))))| ≤
      |min 1 (min (8 * (s - 1 / 8)) (8 * (7 / 8 - s))) -
        min 1 (min (8 * (t - 1 / 8)) (8 * (7 / 8 - t)))| := by
    rw [max_comm 0, max_comm 0]
    exact abs_max_sub_max_le_abs _ _ _
  have h2 : |min 1 (min (8 * (s - 1 / 8)) (8 * (7 / 8 - s))) -
      min 1 (min (8 * (t - 1 / 8)) (8 * (7 / 8 - t)))| ≤
      |min (8 * (s - 1 / 8)) (8 * (7 / 8 - s)) - min (8 * (t - 1 / 8)) (8 * (7 / 8 - t))| := by
    exact (abs_min_sub_min_le_max (1 : ℝ) _ (1 : ℝ) _).trans_eq (by simp)
  have h3 : |min (8 * (s - 1 / 8)) (8 * (7 / 8 - s)) -
      min (8 * (t - 1 / 8)) (8 * (7 / 8 - t))| ≤
      max |8 * (s - 1 / 8) - 8 * (t - 1 / 8)| |8 * (7 / 8 - s) - 8 * (7 / 8 - t)| :=
    abs_min_sub_min_le_max _ _ _ _
  have ha : |8 * (s - 1 / 8) - 8 * (t - 1 / 8)| = 8 * |s - t| := by
    have : 8 * (s - 1 / 8) - 8 * (t - 1 / 8) = 8 * (s - t) := by ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  have hb : |8 * (7 / 8 - s) - 8 * (7 / 8 - t)| = 8 * |s - t| := by
    have : 8 * (7 / 8 - s) - 8 * (7 / 8 - t) = -(8 * (s - t)) := by ring
    rw [this, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  rw [ha, hb, max_self] at h3
  exact (h1.trans h2).trans h3

lemma finUniv_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ : Finset (Fin n)).Nonempty :=
  ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

/-- Multivariate tent cutoff on `EuclideanSpace ℝ (Fin n)`: equals `1` on `[1/4, 3/4]^n` and `0`
outside `(1/8, 7/8)^n`. -/
def tentCutoff {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.inf' (finUniv_nonempty hn) fun m ↦ tent1D (x m)

lemma tentCutoff_nonneg {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ tentCutoff hn x := by
  unfold tentCutoff
  rw [Finset.le_inf'_iff]
  intro m _
  exact tent1D_nonneg (x m)

lemma tentCutoff_le_one {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    tentCutoff hn x ≤ 1 := by
  unfold tentCutoff
  have hm : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
  exact (Finset.inf'_le _ hm).trans (tent1D_le_one _)

lemma tentCutoff_eq_one {n : ℕ} (hn : 1 ≤ n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ m, x m ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) : tentCutoff hn x = 1 := by
  apply le_antisymm (tentCutoff_le_one hn x)
  unfold tentCutoff
  rw [Finset.le_inf'_iff]
  intro m _
  rw [tent1D_eq_one (hx m).1 (hx m).2]

lemma tentCutoff_eq_zero {n : ℕ} (hn : 1 ≤ n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∃ m, x m ∉ Set.Ioo (1 / 8 : ℝ) (7 / 8)) : tentCutoff hn x = 0 := by
  obtain ⟨m, hm⟩ := hx
  apply le_antisymm _ (tentCutoff_nonneg hn x)
  unfold tentCutoff
  have h0 : tent1D (x m) = 0 := by
    simp only [Set.mem_Ioo, not_and_or, not_lt] at hm
    rcases hm with h | h
    · exact tent1D_eq_zero_of_le h
    · exact tent1D_eq_zero_of_ge h
  exact (Finset.inf'_le (fun i ↦ tent1D (x i)) (Finset.mem_univ m)).trans h0.le

lemma abs_tentCutoff_sub_le {n : ℕ} (hn : 1 ≤ n) (x y : EuclideanSpace ℝ (Fin n)) :
    |tentCutoff hn x - tentCutoff hn y| ≤ 8 * ‖x - y‖ := by
  have hle : ∀ u v : EuclideanSpace ℝ (Fin n),
      tentCutoff hn u - tentCutoff hn v ≤ 8 * ‖u - v‖ := by
    intro u v
    unfold tentCutoff
    obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_inf' (finUniv_nonempty hn) (fun i ↦ tent1D (v i))
    have hinf_u : Finset.univ.inf' (finUniv_nonempty hn) (fun i ↦ tent1D (u i)) ≤ tent1D (u m) :=
      Finset.inf'_le _ (Finset.mem_univ m)
    have hcoord : |u m - v m| ≤ ‖u - v‖ := by
      simpa [PiLp.sub_apply] using PiLp.norm_apply_le (u - v) m
    have hdiff : tent1D (u m) - tent1D (v m) ≤ 8 * ‖u - v‖ := by
      calc tent1D (u m) - tent1D (v m)
          ≤ |tent1D (u m) - tent1D (v m)| := le_abs_self _
        _ ≤ 8 * |u m - v m| := abs_tent1D_sub_le (u m) (v m)
        _ ≤ 8 * ‖u - v‖ := by gcongr
    linarith
  rw [abs_le]
  refine ⟨?_, hle x y⟩
  have hsym := hle y x
  rw [norm_sub_rev] at hsym
  linarith

/-- Normalization factor turning a compactly cut-off `L`-Lipschitz map into a `1`-Lipschitz
map. -/
def cutoffLipFactor (n : ℕ) (L : ℝ) : ℝ :=
  L * (8 * Real.sqrt n + 1)

lemma cutoffLipFactor_pos (n : ℕ) {L : ℝ} (hL : 0 < L) : 0 < cutoffLipFactor n L := by
  unfold cutoffLipFactor
  positivity

/-- Given an `L`-Lipschitz map `f` vanishing at `(1/2, ..., 1/2)`, returns a globally
`1`-Lipschitz map equal to `(cutoffLipFactor n L)⁻¹ • f` on `[1/4, 3/4]^n` and vanishing
outside `(1/8, 7/8)^n`. -/
def periodicCutoff {n : ℕ} (hn : 1 ≤ n) (L : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  ((cutoffLipFactor n L)⁻¹ * tentCutoff hn x) • f x

lemma periodicCutoff_eq_on_inner {n : ℕ} (hn : 1 ≤ n) (L : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ m, x m ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    periodicCutoff hn L f x = (cutoffLipFactor n L)⁻¹ • f x := by
  simp [periodicCutoff, tentCutoff_eq_one hn hx]

lemma periodicCutoff_eq_zero_outside {n : ℕ} (hn : 1 ≤ n) (L : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∃ m, x m ∉ Set.Ioo (1 / 8 : ℝ) (7 / 8)) :
    periodicCutoff hn L f x = 0 := by
  simp [periodicCutoff, tentCutoff_eq_zero hn hx]

lemma periodicCutoff_lipschitzWith {n : ℕ} (hn : 1 ≤ n) {L : ℝ≥0} (hL : 0 < (L : ℝ))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : LipschitzWith L f)
    (hf0 : f (WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)) = 0) :
    LipschitzWith 1 (periodicCutoff hn (L : ℝ) f) := by
  have hfac : 0 < cutoffLipFactor n (L : ℝ) := cutoffLipFactor_pos n hL
  have hnorm_on : ∀ x : EuclideanSpace ℝ (Fin n),
      (∀ m, x m ∈ Set.Ioo (1 / 8 : ℝ) (7 / 8)) → ‖f x‖ ≤ (L : ℝ) * Real.sqrt n := by
    intro x hx
    let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
    have hxc : ‖x - c‖ ≤ Real.sqrt n := by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ m : Fin n, ‖x m - c m‖ ^ 2 ≤ (n : ℝ) := by
        calc ∑ m : Fin n, ‖x m - c m‖ ^ 2
            ≤ ∑ _m : Fin n, (1 : ℝ) := by
              refine Finset.sum_le_sum fun m _ ↦ ?_
              have hm := hx m
              have hcm : c m = 1 / 2 := rfl
              rw [hcm, Real.norm_eq_abs, sq_abs]
              have habs : |x m - 1 / 2| ≤ 1 := abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
              calc (x m - 1 / 2) ^ 2 = |x m - 1 / 2| ^ 2 := (sq_abs _).symm
                _ ≤ 1 ^ 2 := by gcongr
                _ = 1 := one_pow 2
          _ = (n : ℝ) := by simp
      exact Real.sqrt_le_sqrt hsum
    have hlip := hf.norm_sub_le x c
    rw [hf0, sub_zero] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left hxc (NNReal.coe_nonneg L))
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  by_cases hx : ∀ m, x m ∈ Set.Ioo (1 / 8 : ℝ) (7 / 8)
  · have hfx := hnorm_on x hx
    have hdecomp : periodicCutoff hn (L : ℝ) f x - periodicCutoff hn (L : ℝ) f y =
        (cutoffLipFactor n (L : ℝ))⁻¹ •
          ((tentCutoff hn x - tentCutoff hn y) • f x + tentCutoff hn y • (f x - f y)) := by
      simp only [periodicCutoff, mul_smul]
      rw [← smul_sub]
      congr 1
      simp only [sub_smul, smul_sub]
      abel
    rw [hdecomp, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfac.le)]
    have htri := norm_add_le ((tentCutoff hn x - tentCutoff hn y) • f x)
      (tentCutoff hn y • (f x - f y))
    have ht1 : ‖(tentCutoff hn x - tentCutoff hn y) • f x‖ ≤
        8 * ‖x - y‖ * ((L : ℝ) * Real.sqrt n) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (abs_tentCutoff_sub_le hn x y) hfx (norm_nonneg _) (by positivity)
    have ht2 : ‖tentCutoff hn y • (f x - f y)‖ ≤ (L : ℝ) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (tentCutoff_nonneg hn y)]
      calc tentCutoff hn y * ‖f x - f y‖
          ≤ 1 * ‖f x - f y‖ := mul_le_mul_of_nonneg_right (tentCutoff_le_one hn y) (norm_nonneg _)
        _ = ‖f x - f y‖ := one_mul _
        _ ≤ (L : ℝ) * ‖x - y‖ := hf.norm_sub_le x y
    calc (cutoffLipFactor n (L : ℝ))⁻¹ *
            ‖(tentCutoff hn x - tentCutoff hn y) • f x + tentCutoff hn y • (f x - f y)‖
        ≤ (cutoffLipFactor n (L : ℝ))⁻¹ *
            (8 * ‖x - y‖ * ((L : ℝ) * Real.sqrt n) + (L : ℝ) * ‖x - y‖) := by
          gcongr
          exact htri.trans (add_le_add ht1 ht2)
      _ = (cutoffLipFactor n (L : ℝ))⁻¹ * (cutoffLipFactor n (L : ℝ) * ‖x - y‖) := by
          unfold cutoffLipFactor; ring
      _ = ‖x - y‖ := inv_mul_cancel_left₀ hfac.ne' _
  · by_cases hy : ∀ m, y m ∈ Set.Ioo (1 / 8 : ℝ) (7 / 8)
    · have hfy := hnorm_on y hy
      have hdecomp : periodicCutoff hn (L : ℝ) f x - periodicCutoff hn (L : ℝ) f y =
          (cutoffLipFactor n (L : ℝ))⁻¹ •
            ((tentCutoff hn x - tentCutoff hn y) • f y + tentCutoff hn x • (f x - f y)) := by
        simp only [periodicCutoff, mul_smul]
        rw [← smul_sub]
        congr 1
        simp only [sub_smul, smul_sub]
        abel
      rw [hdecomp, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfac.le)]
      have htri := norm_add_le ((tentCutoff hn x - tentCutoff hn y) • f y)
        (tentCutoff hn x • (f x - f y))
      have ht1 : ‖(tentCutoff hn x - tentCutoff hn y) • f y‖ ≤
          8 * ‖x - y‖ * ((L : ℝ) * Real.sqrt n) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (abs_tentCutoff_sub_le hn x y) hfy (norm_nonneg _) (by positivity)
      have ht2 : ‖tentCutoff hn x • (f x - f y)‖ ≤ (L : ℝ) * ‖x - y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (tentCutoff_nonneg hn x)]
        calc tentCutoff hn x * ‖f x - f y‖
            ≤ 1 * ‖f x - f y‖ :=
              mul_le_mul_of_nonneg_right (tentCutoff_le_one hn x) (norm_nonneg _)
          _ = ‖f x - f y‖ := one_mul _
          _ ≤ (L : ℝ) * ‖x - y‖ := hf.norm_sub_le x y
      calc (cutoffLipFactor n (L : ℝ))⁻¹ *
              ‖(tentCutoff hn x - tentCutoff hn y) • f y + tentCutoff hn x • (f x - f y)‖
          ≤ (cutoffLipFactor n (L : ℝ))⁻¹ *
              (8 * ‖x - y‖ * ((L : ℝ) * Real.sqrt n) + (L : ℝ) * ‖x - y‖) := by
            gcongr
            exact htri.trans (add_le_add ht1 ht2)
        _ = (cutoffLipFactor n (L : ℝ))⁻¹ * (cutoffLipFactor n (L : ℝ) * ‖x - y‖) := by
            unfold cutoffLipFactor; ring
        _ = ‖x - y‖ := inv_mul_cancel_left₀ hfac.ne' _
    · push Not at hx hy
      rw [periodicCutoff_eq_zero_outside hn (L : ℝ) f hx,
        periodicCutoff_eq_zero_outside hn (L : ℝ) f hy, sub_self, norm_zero]
      exact norm_nonneg _

end PeriodicCutoff

section HausdorffVolumeBridge

/-- The constant ratio `μH[n] / volume` on `EuclideanSpace ℝ (Fin n)`. -/
def euclideanHausdorffRatio (n : ℕ) : ℝ :=
  ((Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[n] : ℝ≥0) : ℝ)⁻¹

lemma euclideanHausdorffRatio_pos (n : ℕ) : 0 < euclideanHausdorffRatio n := by
  unfold euclideanHausdorffRatio
  have hne := Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero n
  have hpos : (0 : ℝ) <
      (Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[n] : ℝ≥0) := by
    exact_mod_cast pos_iff_ne_zero.mpr hne
  exact inv_pos.mpr hpos

/-- On `EuclideanSpace ℝ (Fin n)`, the `n`-dimensional Hausdorff measure of `WithLp.toLp 2 '' S`
equals `ENNReal.ofReal (euclideanHausdorffRatio n) * volume S`. -/
theorem hausdorffMeasure_toLp_image (n : ℕ) (S : Set (Fin n → ℝ)) :
    μH[n] (WithLp.toLp 2 '' S) = ENNReal.ofReal (euclideanHausdorffRatio n) * volume S := by
  let c : ℝ≥0 := Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[n]
  have hc_ne : c ≠ 0 := Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero n
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hc_ne
  have heq : (volume : Measure (EuclideanSpace ℝ (Fin n))) = (c : ℝ≥0∞) • μH[n] := by
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume n,
      Measure.euclideanHausdorffMeasure_def]
    rfl
  have hvol : volume (WithLp.toLp 2 '' S) = volume S := by
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
    have hpre : (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹' S = WithLp.toLp 2 '' S := by
      ext y
      simp only [Set.mem_preimage, Set.mem_image, MeasurableEquiv.toLp_symm_apply]
      constructor
      · intro hy; exact ⟨WithLp.ofLp y, hy, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact hx
    have hmeas := hmp.measure_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding S
    simpa only [← hpre] using hmeas
  have hmul : (c : ℝ≥0∞) * μH[n] (WithLp.toLp 2 '' S) = volume S := by
    calc (c : ℝ≥0∞) * μH[n] (WithLp.toLp 2 '' S)
        = ((c : ℝ≥0∞) • μH[n]) (WithLp.toLp 2 '' S) := rfl
      _ = volume (WithLp.toLp 2 '' S) := by rw [← heq]
      _ = volume S := hvol
  have hratio : ENNReal.ofReal (euclideanHausdorffRatio n) = (c : ℝ≥0∞)⁻¹ := by
    rw [euclideanHausdorffRatio, ENNReal.ofReal_inv_of_pos hc_pos, ENNReal.ofReal_coe_nnreal]
  rw [hratio, ← hmul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hc_ne) ENNReal.coe_ne_top, one_mul]

/-- A `1`-Lipschitz map `g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))` expands
`volume` into `μH[n]` by at most `euclideanHausdorffRatio n`. -/
theorem hausdorffMeasure_image_le_of_lipschitzOne {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : LipschitzWith 1 g) (S : Set (Fin n → ℝ)) :
    μH[n] (g '' (WithLp.toLp 2 '' S)) ≤
      ENNReal.ofReal (euclideanHausdorffRatio n) * volume S := by
  calc μH[n] (g '' (WithLp.toLp 2 '' S))
      ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ (n : ℝ) * μH[n] (WithLp.toLp 2 '' S) :=
        hg.hausdorffMeasure_image_le (Nat.cast_nonneg n) _
    _ = μH[n] (WithLp.toLp 2 '' S) := by simp
    _ = ENNReal.ofReal (euclideanHausdorffRatio n) * volume S :=
        hausdorffMeasure_toLp_image n S

end HausdorffVolumeBridge

end MeasureTheory

end
