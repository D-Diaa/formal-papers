/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Nested $3^N$ Shifted Dyadic Grids on Euclidean Space

This module constructs the nested $3^N$-grid shifted dyadic cube families on
`EuclideanSpace ℝ (Fin N)` and proves the bilateral ball-cube covering and containment theorems.

## Main declarations

* `TauCeti.PDE.shiftFrac`, `TauCeti.PDE.two_mul_shiftFrac_add_one_sub`,
  `TauCeti.PDE.exists_shiftFrac_eq`: alternating base-$3$ dyadic grid offsets and carry relation.
* `TauCeti.PDE.shiftedDyadicIndex`, `TauCeti.PDE.shiftedDyadicCube`,
  `TauCeti.PDE.shiftedDyadicParent`: nested $3^N$ shifted dyadic cubes on
  `EuclideanSpace ℝ (Fin N)`, together with `TauCeti.PDE.shiftedDyadicCube_subset_or_disjoint`,
  `TauCeti.PDE.volume_shiftedDyadicCube`, and
  `TauCeti.PDE.exists_subset_pairwiseDisjoint_forall_shiftedDyadicCube_subset`.
* `TauCeti.PDE.exists_shiftedDyadicCube_ball_subset`,
  `TauCeti.PDE.exists_shiftedDyadicCube_ball_zpow_subset`,
  `TauCeti.PDE.shiftedDyadicCube_subset_closedBall`,
  `TauCeti.PDE.shiftedDyadicCube_subset_ball`: bilateral ball-cube covering and containment.
-/

public section
noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace TauCeti.PDE

/-! ### 1. Nested $3^N$ Shifted Dyadic Cubes on `EuclideanSpace ℝ (Fin N)` -/

section ShiftedDyadic

/-- Alternating shifted-grid offset in $\{0, 1/3, 2/3\}$ at scale $k \in \mathbb{Z}$. -/
def shiftFrac (a : Fin 3) (k : ℤ) : ℝ :=
  if Even k then (a.val : ℝ) / 3 else (((2 * a.val) % 3 : ℕ) : ℝ) / 3

/-- Definitional unfolding of `shiftFrac`. -/
theorem shiftFrac_def (a : Fin 3) (k : ℤ) :
    shiftFrac a k = if Even k then (a.val : ℝ) / 3 else (((2 * a.val) % 3 : ℕ) : ℝ) / 3 :=
  (rfl)

/-- Nonnegativity of `shiftFrac`. -/
theorem shiftFrac_nonneg (a : Fin 3) (k : ℤ) : 0 ≤ shiftFrac a k := by
  rw [shiftFrac_def]
  split_ifs <;> positivity

/-- Strict upper bound `shiftFrac a k < 1`. -/
theorem shiftFrac_lt_one (a : Fin 3) (k : ℤ) : shiftFrac a k < 1 := by
  rw [shiftFrac_def]
  split_ifs
  · have ha : (a.val : ℝ) < 3 := by exact_mod_cast a.isLt
    linarith
  · have hm : ((2 * a.val) % 3 : ℕ) < 3 := Nat.mod_lt _ (by norm_num)
    have hmr : (((2 * a.val) % 3 : ℕ) : ℝ) < 3 := by exact_mod_cast hm
    linarith

private def shiftCarry (a : Fin 3) (k : ℤ) : ℤ :=
  if Even k then (if a = 1 then 1 else 0) else (if a = 2 then 1 else 0)

private lemma shiftCarry_eq_zero_or_one (a : Fin 3) (k : ℤ) :
    shiftCarry a k = 0 ∨ shiftCarry a k = 1 := by
  rw [shiftCarry]
  split_ifs <;> simp

private lemma two_mul_shiftFrac_add_one_sub_eq_shiftCarry (a : Fin 3) (k : ℤ) :
    2 * shiftFrac a (k + 1) - shiftFrac a k = (shiftCarry a k : ℝ) := by
  rw [shiftFrac_def, shiftFrac_def, shiftCarry]
  by_cases hk : Even k
  · have hk1 : ¬ Even (k + 1) := by
      rw [Int.not_even_iff_odd]
      exact hk.add_one
    simp only [hk, hk1, ↓reduceIte]
    fin_cases a <;> norm_num
  · have hk1 : Even (k + 1) := (Int.not_even_iff_odd.mp hk).add_one
    simp only [hk, hk1, ↓reduceIte]
    fin_cases a <;> norm_num

/-- The nesting carry `2 * shiftFrac a (k + 1) - shiftFrac a k` lies in `{0, 1}`. -/
theorem two_mul_shiftFrac_add_one_sub (a : Fin 3) (k : ℤ) :
    2 * shiftFrac a (k + 1) - shiftFrac a k ∈ ({0, 1} : Set ℝ) := by
  rw [two_mul_shiftFrac_add_one_sub_eq_shiftCarry]
  rcases shiftCarry_eq_zero_or_one a k with h | h <;> simp [h]

/-- At any scale `k : ℤ`, every residue `r : Fin 3` is attained by `shiftFrac a k` for some
`a : Fin 3`. -/
theorem exists_shiftFrac_eq (k : ℤ) (r : Fin 3) :
    ∃ a : Fin 3, shiftFrac a k = (r.val : ℝ) / 3 := by
  simp_rw [shiftFrac_def]
  by_cases hk : Even k
  · refine ⟨r, ?_⟩
    simp [hk]
  · simp only [hk, ↓reduceIte]
    fin_cases r
    · exact ⟨0, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨1, by norm_num⟩

/-- Coordinatewise integer index of the shifted dyadic cube of grid `e` and scale `k` containing
`x`. -/
def shiftedDyadicIndex {N : ℕ} (e : Fin N → Fin 3) (k : ℤ)
    (x : EuclideanSpace ℝ (Fin N)) : Fin N → ℤ :=
  fun i ↦ ⌊x i / 2 ^ k - shiftFrac (e i) k⌋

/-- Definitional unfolding of `shiftedDyadicIndex`. -/
theorem shiftedDyadicIndex_def {N : ℕ} (e : Fin N → Fin 3) (k : ℤ)
    (x : EuclideanSpace ℝ (Fin N)) :
    shiftedDyadicIndex e k x = fun i ↦ ⌊x i / 2 ^ k - shiftFrac (e i) k⌋ :=
  (rfl)

@[simp]
theorem shiftedDyadicIndex_apply {N : ℕ} (e : Fin N → Fin 3) (k : ℤ)
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    shiftedDyadicIndex e k x i = ⌊x i / 2 ^ k - shiftFrac (e i) k⌋ :=
  (rfl)

/-- The shifted dyadic cube `Q^e(k, m)` of grid `e`, scale `k`, and index `m` in
`EuclideanSpace ℝ (Fin N)`. -/
def shiftedDyadicCube {N : ℕ} (e : Fin N → Fin 3) (k : ℤ) (m : Fin N → ℤ) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  {x | shiftedDyadicIndex e k x = m}

/-- Definitional unfolding of `shiftedDyadicCube`. -/
theorem shiftedDyadicCube_def {N : ℕ} (e : Fin N → Fin 3) (k : ℤ) (m : Fin N → ℤ) :
    shiftedDyadicCube e k m = {x | shiftedDyadicIndex e k x = m} :=
  (rfl)

/-- Index of the unique scale-`(k + 1)` parent cube containing `shiftedDyadicCube e k m`. -/
def shiftedDyadicParent {N : ℕ} (e : Fin N → Fin 3) (k : ℤ) (m : Fin N → ℤ) : Fin N → ℤ :=
  fun i ↦ (m i - if Even k then (if e i = 1 then 1 else 0) else (if e i = 2 then 1 else 0)) / 2

/-- Definitional unfolding of `shiftedDyadicParent`. -/
theorem shiftedDyadicParent_def {N : ℕ} (e : Fin N → Fin 3) (k : ℤ) (m : Fin N → ℤ) :
    shiftedDyadicParent e k m =
      fun i ↦
        (m i - if Even k then (if e i = 1 then 1 else 0) else (if e i = 2 then 1 else 0)) / 2 :=
  (rfl)

section CubeAPI

variable {N : ℕ} {e : Fin N → Fin 3} {j k : ℤ} {m m' : Fin N → ℤ}
  {x y : EuclideanSpace ℝ (Fin N)}

@[simp]
theorem mem_shiftedDyadicCube : x ∈ shiftedDyadicCube e k m ↔ shiftedDyadicIndex e k x = m := by
  rw [shiftedDyadicCube_def]
  rfl

/-- Every point `x` belongs to the shifted dyadic cube indexed by `shiftedDyadicIndex e k x`. -/
theorem mem_shiftedDyadicCube_self (e : Fin N → Fin 3) (k : ℤ)
    (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ shiftedDyadicCube e k (shiftedDyadicIndex e k x) :=
  mem_shiftedDyadicCube.2 rfl

/-- Product-interval representation of `shiftedDyadicCube e k m`. -/
theorem shiftedDyadicCube_eq_pi (e : Fin N → Fin 3) (k : ℤ) (m : Fin N → ℤ) :
    shiftedDyadicCube e k m =
      (MeasurableEquiv.toLp 2 (Fin N → ℝ)).symm ⁻¹'
        Set.univ.pi fun i ↦
          Set.Ico (((m i : ℝ) + shiftFrac (e i) k) * 2 ^ k)
            (((m i : ℝ) + 1 + shiftFrac (e i) k) * 2 ^ k) := by
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  ext x
  simp only [mem_shiftedDyadicCube, funext_iff, shiftedDyadicIndex_apply, Int.floor_eq_iff,
    mem_preimage, MeasurableEquiv.coe_toLp_symm, mem_univ_pi, mem_Ico]
  refine forall_congr' fun i ↦ ?_
  constructor
  · rintro ⟨h1, h2'⟩
    constructor
    · rw [← le_div_iff₀ h2]; linarith
    · rw [← div_lt_iff₀ h2]; linarith
  · rintro ⟨h1, h2'⟩
    rw [← le_div_iff₀ h2] at h1
    rw [← div_lt_iff₀ h2] at h2'
    exact ⟨by linarith, by linarith⟩

theorem mem_shiftedDyadicCube_iff_Ico :
    x ∈ shiftedDyadicCube e k m ↔
      ∀ i : Fin N,
        ((m i : ℝ) + shiftFrac (e i) k) * 2 ^ k ≤ x i ∧
          x i < ((m i : ℝ) + 1 + shiftFrac (e i) k) * 2 ^ k := by
  rw [shiftedDyadicCube_eq_pi]
  simp only [mem_preimage, MeasurableEquiv.coe_toLp_symm, mem_univ_pi, mem_Ico]

/-- Measurability of `shiftedDyadicCube e k m`. -/
theorem measurableSet_shiftedDyadicCube (e : Fin N → Fin 3) (k : ℤ) (m : Fin N → ℤ) :
    MeasurableSet (shiftedDyadicCube e k m) := by
  rw [shiftedDyadicCube_eq_pi]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
    (MeasurableEquiv.toLp 2 (Fin N → ℝ)).symm.measurable

/-- Every shifted dyadic cube `shiftedDyadicCube e k m` is nonempty. -/
theorem shiftedDyadicCube_nonempty (e : Fin N → Fin 3) (k : ℤ) (m : Fin N → ℤ) :
    (shiftedDyadicCube e k m).Nonempty := by
  refine ⟨(MeasurableEquiv.toLp 2 (Fin N → ℝ))
      fun i ↦ ((m i : ℝ) + shiftFrac (e i) k) * 2 ^ k, ?_⟩
  rw [mem_shiftedDyadicCube_iff_Ico]
  intro i
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  simp only [MeasurableEquiv.coe_toLp]
  exact ⟨le_rfl, by nlinarith⟩

@[simp]
theorem disjoint_shiftedDyadicCube :
    Disjoint (shiftedDyadicCube e k m) (shiftedDyadicCube e k m') ↔ m ≠ m' := by
  refine ⟨fun h hm ↦ ?_, fun h ↦ Set.disjoint_left.2 fun _ hx hx' ↦ h (hx.symm.trans hx')⟩
  subst hm
  exact (shiftedDyadicCube_nonempty e k m).ne_empty (disjoint_self.1 h)

/-- Recurrence expressing the scale-`(k + 1)` index of `x` as `shiftedDyadicParent` of the
scale-`k` index. -/
theorem shiftedDyadicIndex_add_one (e : Fin N → Fin 3) (k : ℤ)
    (x : EuclideanSpace ℝ (Fin N)) :
    shiftedDyadicIndex e (k + 1) x = shiftedDyadicParent e k (shiftedDyadicIndex e k x) := by
  ext i
  rw [shiftedDyadicIndex_apply, shiftedDyadicParent_def]
  dsimp only
  rw [shiftedDyadicIndex_apply, zpow_add_one₀ two_ne_zero]
  set u : ℝ := x i / 2 ^ k - shiftFrac (e i) k
  set c : ℤ := shiftCarry (e i) k
  have hcarry : (c : ℝ) = 2 * shiftFrac (e i) (k + 1) - shiftFrac (e i) k :=
    (two_mul_shiftFrac_add_one_sub_eq_shiftCarry (e i) k).symm
  have hrew :
      x i / (2 ^ k * 2) - shiftFrac (e i) (k + 1) =
        (u - (c : ℝ)) / ((2 : ℕ) : ℝ) := by
    dsimp only [u]
    rw [hcarry, Nat.cast_ofNat]
    ring
  rw [hrew, Int.floor_div_natCast, Int.floor_sub_intCast]
  rfl

/-- Every shifted dyadic cube is contained in its parent cube at scale `k + 1`. -/
theorem shiftedDyadicCube_subset_parent (e : Fin N → Fin 3) (k : ℤ) (m : Fin N → ℤ) :
    shiftedDyadicCube e k m ⊆ shiftedDyadicCube e (k + 1) (shiftedDyadicParent e k m) := by
  intro x hx
  rw [mem_shiftedDyadicCube] at hx ⊢
  rw [shiftedDyadicIndex_add_one, hx]

private lemma shiftedDyadicIndex_eq_of_le (hjk : j ≤ k)
    (h : shiftedDyadicIndex e j x = shiftedDyadicIndex e j y) :
    shiftedDyadicIndex e k x = shiftedDyadicIndex e k y := by
  induction k, hjk using Int.leInduction with
  | base => exact h
  | succ k _ ih => rw [shiftedDyadicIndex_add_one, shiftedDyadicIndex_add_one, ih]

/-- Any cube at scale `j ≤ k` containing `x` is contained in the scale-`k` cube containing `x`. -/
theorem shiftedDyadicCube_subset_of_le (hjk : j ≤ k) (hx : x ∈ shiftedDyadicCube e j m) :
    shiftedDyadicCube e j m ⊆ shiftedDyadicCube e k (shiftedDyadicIndex e k x) :=
  fun _ hy ↦ shiftedDyadicIndex_eq_of_le hjk (hy.trans hx.symm)

/-- Nesting dichotomy for shifted dyadic cubes in the same grid `e` at scales `j ≤ k`. -/
theorem shiftedDyadicCube_subset_or_disjoint (hjk : j ≤ k) (m m' : Fin N → ℤ) :
    shiftedDyadicCube e j m ⊆ shiftedDyadicCube e k m' ∨
      Disjoint (shiftedDyadicCube e j m) (shiftedDyadicCube e k m') := by
  rw [or_iff_not_imp_right, Set.not_disjoint_iff]
  rintro ⟨x, hxj, hxk⟩
  rw [← mem_shiftedDyadicCube.1 hxk]
  exact shiftedDyadicCube_subset_of_le hjk hxj

/-- Lebesgue volume of a shifted dyadic cube `Q^e(k, m)` in `EuclideanSpace ℝ (Fin N)`. -/
theorem volume_shiftedDyadicCube (e : Fin N → Fin 3) (k : ℤ) (m : Fin N → ℤ) :
    volume (shiftedDyadicCube e k m) = ENNReal.ofReal ((2 ^ k) ^ N) := by
  rw [shiftedDyadicCube_eq_pi,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin N)).measure_preimage_equiv,
    volume_pi_pi]
  have hsub : ∀ i : Fin N,
      volume (Set.Ico (((m i : ℝ) + shiftFrac (e i) k) * 2 ^ k)
        (((m i : ℝ) + 1 + shiftFrac (e i) k) * 2 ^ k)) = ENNReal.ofReal (2 ^ k) := fun i ↦ by
    rw [Real.volume_Ico]
    congr 1
    ring
  simp_rw [hsub]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (zpow_nonneg zero_le_two k)]

/-- Positivity of `volume (shiftedDyadicCube e k m)`. -/
theorem volume_shiftedDyadicCube_pos (e : Fin N → Fin 3) (k : ℤ) (m : Fin N → ℤ) :
    0 < volume (shiftedDyadicCube e k m) := by
  rw [volume_shiftedDyadicCube]
  exact ENNReal.ofReal_pos.2 (by positivity)

/-- Finiteness of `volume (shiftedDyadicCube e k m)`. -/
theorem volume_shiftedDyadicCube_ne_top (e : Fin N → Fin 3) (k : ℤ) (m : Fin N → ℤ) :
    volume (shiftedDyadicCube e k m) ≠ ∞ := by
  rw [volume_shiftedDyadicCube]
  exact ENNReal.ofReal_ne_top

/-- Volume scaling by `2 ^ N` between consecutive scales `k` and `k + 1`. -/
theorem volume_shiftedDyadicCube_add_one (e : Fin N → Fin 3) (k : ℤ) (m m' : Fin N → ℤ) :
    volume (shiftedDyadicCube e (k + 1) m') = 2 ^ N * volume (shiftedDyadicCube e k m) := by
  simp [volume_shiftedDyadicCube, zpow_add_one₀, mul_pow, ENNReal.ofReal_mul, mul_comm]

/-- Maximal disjoint subfamily of shifted dyadic cubes for any scale-bounded family `T`. -/
theorem exists_subset_pairwiseDisjoint_forall_shiftedDyadicCube_subset
    {T : Set (ℤ × (Fin N → ℤ))} {K₀ : ℤ} (hT : ∀ q ∈ T, q.1 ≤ K₀) :
    ∃ T' ⊆ T, T'.PairwiseDisjoint (fun q ↦ shiftedDyadicCube e q.1 q.2) ∧
      ∀ q ∈ T, ∃ q' ∈ T', shiftedDyadicCube e q.1 q.2 ⊆ shiftedDyadicCube e q'.1 q'.2 := by
  refine ⟨{q ∈ T | ∀ q' ∈ T, shiftedDyadicCube e q.1 q.2 ⊆ shiftedDyadicCube e q'.1 q'.2 →
      q'.1 ≤ q.1}, sep_subset _ _, ?_, fun q hq ↦ ?_⟩
  · have key : ∀ q ∈ {q ∈ T | ∀ q' ∈ T,
        shiftedDyadicCube e q.1 q.2 ⊆ shiftedDyadicCube e q'.1 q'.2 → q'.1 ≤ q.1},
        ∀ q' ∈ T, q.1 ≤ q'.1 → q ≠ q' →
        Disjoint (shiftedDyadicCube e q.1 q.2) (shiftedDyadicCube e q'.1 q'.2) := by
      intro q hq q' hq' hle hne
      refine (shiftedDyadicCube_subset_or_disjoint hle q.2 q'.2).resolve_left fun hsub ↦ hne ?_
      have heq : q.1 = q'.1 := le_antisymm hle (hq.2 q' hq' hsub)
      rw [← heq] at hsub
      exact Prod.ext heq (not_not.1 fun h ↦
        (shiftedDyadicCube_nonempty e _ _).ne_empty
          ((disjoint_shiftedDyadicCube.2 h).eq_bot_of_le hsub))
    intro q hq q' hq' hne
    rcases le_total q.1 q'.1 with h | h
    · exact key q hq q' hq'.1 h hne
    · exact (key q' hq' q hq.1 h hne.symm).symm
  · obtain ⟨j₀, ⟨q₀, hq₀T, rfl, hq₀⟩, hmax⟩ := Int.exists_greatest_of_bdd
      (P := fun j ↦ ∃ q' ∈ T, q'.1 = j ∧
        shiftedDyadicCube e q.1 q.2 ⊆ shiftedDyadicCube e q'.1 q'.2)
      ⟨K₀, fun j ⟨q', hq', hqj, _⟩ ↦ hqj ▸ hT q' hq'⟩ ⟨q.1, q, hq, rfl, subset_rfl⟩
    exact ⟨q₀, ⟨hq₀T, fun q' hq' hsub ↦ hmax _ ⟨q', hq', rfl, hq₀.trans hsub⟩⟩, hq₀⟩

end CubeAPI

end ShiftedDyadic

/-! ### 2. Bilateral Ball-Cube Covering and Containment -/

section BallCubeCovering

private lemma exists_shift_Icc_subset_Ico_1d {k : ℤ} {a b : ℝ}
    (hdiff : 3 * (b - a) ≤ 2 * 2 ^ k) :
    ∃ (s : Fin 3) (m : ℤ),
      Set.Icc a b ⊆
        Set.Ico (((m : ℝ) + shiftFrac s k) * 2 ^ k)
          (((m : ℝ) + 1 + shiftFrac s k) * 2 ^ k) := by
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  set u : ℝ := a / 2 ^ k
  set v : ℝ := b / 2 ^ k
  have hvu : v - u ≤ 2 / 3 := by
    have hsub : v - u = (b - a) / 2 ^ k := by simp only [u, v]; ring
    rw [hsub, div_le_div_iff₀ h2 (by norm_num : (0 : ℝ) < 3)]
    linarith
  set n : ℤ := ⌊3 * u⌋
  have hn_le : (n : ℝ) ≤ 3 * u := Int.floor_le (3 * u)
  have hn_lt : 3 * u < (n : ℝ) + 1 := Int.lt_floor_add_one (3 * u)
  have hv_lt : 3 * v < (n : ℝ) + 3 := by linarith
  set q : ℤ := n / 3
  set r : ℤ := n % 3
  have hnr : n = 3 * q + r := (Int.mul_ediv_add_emod n 3).symm
  have hr0 : 0 ≤ r := Int.emod_nonneg n (by norm_num)
  have hr3 : r < 3 := Int.emod_lt_of_pos n (by norm_num)
  obtain ⟨s, hs⟩ := exists_shiftFrac_eq k ⟨r.toNat, by omega⟩
  refine ⟨s, q, fun y hy ↦ ?_⟩
  have hr_nat : (r.toNat : ℝ) = (r : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hr0
  have hms : (q : ℝ) + shiftFrac s k = (n : ℝ) / 3 := by
    rw [hs, hr_nat, hnr]
    push_cast
    ring
  rw [hms]
  have hy1 : u ≤ y / 2 ^ k := (div_le_div_iff_of_pos_right h2).2 hy.1
  have hy2 : y / 2 ^ k ≤ v := (div_le_div_iff_of_pos_right h2).2 hy.2
  have ha_eq : u * 2 ^ k = a := div_mul_cancel₀ a h2.ne'
  have hb_eq : v * 2 ^ k = b := div_mul_cancel₀ b h2.ne'
  constructor
  · rw [← le_div_iff₀ h2]
    linarith
  · rw [← div_lt_iff₀ h2]
    linarith

private lemma ball_subset_shiftedDyadicCube_of_le {N : ℕ} (x : EuclideanSpace ℝ (Fin N))
    {t : ℝ} {k : ℤ} (hkt : 3 * t ≤ 2 ^ k) :
    ∃ (e : Fin N → Fin 3) (m : Fin N → ℤ),
      Metric.ball x t ⊆ shiftedDyadicCube e k m := by
  have h1d : ∀ i : Fin N, ∃ p : Fin 3 × ℤ,
      Set.Icc (x i - t) (x i + t) ⊆
        Set.Ico (((p.2 : ℝ) + shiftFrac p.1 k) * 2 ^ k)
          (((p.2 : ℝ) + 1 + shiftFrac p.1 k) * 2 ^ k) := fun i ↦ by
    obtain ⟨s, m, hsm⟩ := exists_shift_Icc_subset_Ico_1d (k := k) (a := x i - t) (b := x i + t)
      (by linarith)
    exact ⟨(s, m), hsm⟩
  choose p hp using h1d
  refine ⟨fun i ↦ (p i).1, fun i ↦ (p i).2, fun y hy ↦ ?_⟩
  rw [mem_shiftedDyadicCube_iff_Ico]
  intro i
  have hyx : |y i - x i| < t := by
    have hle : |y i - x i| ≤ ‖y - x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) i
    exact hle.trans_lt (mem_ball.1 hy)
  have hyi : y i ∈ Set.Icc (x i - t) (x i + t) := by
    rw [Set.mem_Icc]
    have h1 := (abs_lt.mp hyx).1
    have h2 := (abs_lt.mp hyx).2
    exact ⟨by linarith, by linarith⟩
  exact hp i hyi

/-- **Bilateral ball-to-cube covering**: every Euclidean ball `B(x, t)` (`t > 0`) is contained in a
shifted dyadic cube `Q^e(k, m)` of side length `2^k ∈ [3 t, 6 t)`. -/
theorem exists_shiftedDyadicCube_ball_subset {N : ℕ} (x : EuclideanSpace ℝ (Fin N))
    {t : ℝ} (ht : 0 < t) :
    ∃ (e : Fin N → Fin 3) (k : ℤ) (m : Fin N → ℤ),
      3 * t ≤ 2 ^ k ∧ 2 ^ k < 6 * t ∧ Metric.ball x t ⊆ shiftedDyadicCube e k m := by
  obtain ⟨j, hj⟩ := exists_mem_Ico_zpow (by linarith : 0 < 3 * t) one_lt_two
  by_cases heq : (2 : ℝ) ^ j = 3 * t
  · obtain ⟨e, m, hsub⟩ := ball_subset_shiftedDyadicCube_of_le x (by linarith : 3 * t ≤ 2 ^ j)
    exact ⟨e, j, m, by linarith, by linarith, hsub⟩
  · have hlo : 3 * t ≤ 2 ^ (j + 1) := hj.2.le
    have hhi : (2 : ℝ) ^ (j + 1) < 6 * t := by
      rw [zpow_add_one₀ two_ne_zero]
      linarith [lt_of_le_of_ne hj.1 heq]
    obtain ⟨e, m, hsub⟩ := ball_subset_shiftedDyadicCube_of_le x hlo
    exact ⟨e, j + 1, m, hlo, hhi, hsub⟩

/-- Dyadic-radius ball-to-cube covering: `B(x, 2^j)` is contained in a shifted dyadic cube of
scale `j + 2`. -/
theorem exists_shiftedDyadicCube_ball_zpow_subset {N : ℕ} (x : EuclideanSpace ℝ (Fin N))
    (j : ℤ) :
    ∃ (e : Fin N → Fin 3) (m : Fin N → ℤ),
      Metric.ball x ((2 : ℝ) ^ j) ⊆ shiftedDyadicCube e (j + 2) m := by
  have hle : 3 * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 2) := by
    rw [zpow_add₀ two_ne_zero]
    norm_num
    linarith [zpow_pos (two_pos : (0 : ℝ) < 2) j]
  exact ball_subset_shiftedDyadicCube_of_le x hle

/-- Every shifted dyadic cube `Q^e(k, m)` containing `y` is contained in the closed ball
`closedBall y (√N · 2^k)`. -/
theorem shiftedDyadicCube_subset_closedBall {N : ℕ} {e : Fin N → Fin 3} {k : ℤ}
    {m : Fin N → ℤ} {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ shiftedDyadicCube e k m) :
    shiftedDyadicCube e k m ⊆ Metric.closedBall y (Real.sqrt N * 2 ^ k) := by
  intro z hz
  rw [mem_shiftedDyadicCube_iff_Ico] at hy hz
  rw [Metric.mem_closedBall, dist_eq_norm]
  have h2k : (0 : ℝ) ≤ 2 ^ k := zpow_nonneg zero_le_two k
  have hsq : ‖z - y‖ ^ 2 ≤ (Real.sqrt N * 2 ^ k) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ i : Fin N, ‖(z - y) i‖ ^ 2 ≤ (2 ^ k) ^ 2 := fun i ↦ by
      have hyi := hy i
      have hzi := hz i
      have habs : |z i - y i| ≤ 2 ^ k := abs_le.mpr ⟨by linarith, by linarith⟩
      simpa [Real.norm_eq_abs, sq_abs] using sq_le_sq' (by linarith [abs_nonneg (z i - y i)]) habs
    calc ∑ i : Fin N, ‖(z - y) i‖ ^ 2
        ≤ ∑ _i : Fin N, (2 ^ k) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (N : ℝ) * (2 ^ k) ^ 2 := by simp
      _ = (Real.sqrt N * 2 ^ k) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  nlinarith [norm_nonneg (z - y), mul_nonneg (Real.sqrt_nonneg N) h2k]

/-- For `N ≥ 1`, every shifted dyadic cube `Q^e(k, m)` containing `y` is contained in the open
ball `ball y (√N · 2^k)`. -/
theorem shiftedDyadicCube_subset_ball {N : ℕ} [NeZero N] {e : Fin N → Fin 3} {k : ℤ}
    {m : Fin N → ℤ} {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ shiftedDyadicCube e k m) :
    shiftedDyadicCube e k m ⊆ Metric.ball y (Real.sqrt N * 2 ^ k) := by
  intro z hz
  rw [mem_shiftedDyadicCube_iff_Ico] at hy hz
  rw [Metric.mem_ball, dist_eq_norm]
  have h2k : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  have hsq : ‖z - y‖ ^ 2 < (Real.sqrt N * 2 ^ k) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ i : Fin N, ‖(z - y) i‖ ^ 2 < (2 ^ k) ^ 2 := fun i ↦ by
      have hyi := hy i
      have hzi := hz i
      have habs : |z i - y i| < 2 ^ k := abs_lt.mpr ⟨by linarith, by linarith⟩
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, sq_lt_sq, abs_of_pos h2k]
      exact habs
    calc ∑ i : Fin N, ‖(z - y) i‖ ^ 2
        < ∑ _i : Fin N, (2 ^ k) ^ 2 :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hcoord i
      _ = (N : ℝ) * (2 ^ k) ^ 2 := by simp
      _ = (Real.sqrt N * 2 ^ k) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  have hpos : 0 ≤ Real.sqrt N * 2 ^ k := mul_nonneg (Real.sqrt_nonneg N) h2k.le
  nlinarith [norm_nonneg (z - y)]

end BallCubeCovering

end TauCeti.PDE
