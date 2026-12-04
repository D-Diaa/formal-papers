module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Rank-One Cutting-and-Stacking Towers and Interval Realizations

Combinatorial specification of rank-one cutting-and-stacking towers, their cumulative parameters
(stage heights, cut products, widths, total measures, subcolumn offsets, and nested base
offsets), geometric interval realizations in `[0, ∞)`, and a concrete infinite-measure witness
`RankOne.exampleTower`.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace RankOne

/-! ### 1. Rank-One Tower Structure and Combinatorial Quantities -/

/-- Combinatorial specification of a rank-one cutting-and-stacking tower with positive initial
height, at least two subcolumns per stage, and at least one spacer above every subcolumn. -/
structure Tower where
  /-- Height (number of levels) of the initial stage-`0` Rokhlin tower. -/
  baseHeight : ℕ
  /-- The initial tower has positive height. -/
  baseHeight_pos : 0 < baseHeight
  /-- Number of equal-width subcolumns cut at stage `j`. -/
  cuts : ℕ → ℕ
  /-- Every cutting stage divides the tower into at least two subcolumns. -/
  two_le_cuts : ∀ j, 2 ≤ cuts j
  /-- Number of spacer levels placed above subcolumn `i` at stage `j`. -/
  spacers : ∀ j, Fin (cuts j) → ℕ
  /-- At least one spacer level is stacked above every subcolumn. -/
  spacers_pos : ∀ j i, 1 ≤ spacers j i

namespace Tower

/-- Number of levels in the stage-`j` Rokhlin tower. -/
def height (T : Tower) : ℕ → ℕ
  | 0 => T.baseHeight
  | j + 1 => T.cuts j * T.height j + ∑ i : Fin (T.cuts j), T.spacers j i

@[simp] lemma height_zero (T : Tower) : T.height 0 = T.baseHeight := by rfl

@[simp] lemma height_succ (T : Tower) (j : ℕ) :
    T.height (j + 1) = T.cuts j * T.height j + ∑ i : Fin (T.cuts j), T.spacers j i := by rfl

private lemma sum_spacers_pos (T : Tower) (j : ℕ) :
    0 < ∑ i : Fin (T.cuts j), T.spacers j i := by
  have : T.cuts j ≤ ∑ i : Fin (T.cuts j), T.spacers j i := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ T.spacers_pos j i
  have := T.two_le_cuts j; omega

/-- Every stage tower has positive height. -/
theorem height_pos (T : Tower) (j : ℕ) : 0 < T.height j := by
  cases j with
  | zero => exact T.baseHeight_pos
  | succ j => exact lt_of_lt_of_le (T.sum_spacers_pos j) (Nat.le_add_left _ _)

/-- The tower height strictly more than doubles at each cutting-and-stacking stage. -/
theorem two_mul_height_lt_succ (T : Tower) (j : ℕ) : 2 * T.height j < T.height (j + 1) := by
  have := Nat.mul_le_mul_right (T.height j) (T.two_le_cuts j)
  have := T.sum_spacers_pos j; rw [height_succ]; omega

/-- The sequence of tower heights is strictly increasing. -/
theorem strictMono_height (T : Tower) : StrictMono T.height :=
  strictMono_nat_of_lt_succ fun j ↦ by
    have := T.two_mul_height_lt_succ j; have := T.height_pos j; omega

/-- Cumulative product of the first `j` cutting numbers. -/
def cutProd (T : Tower) : ℕ → ℕ
  | 0 => 1
  | j + 1 => T.cutProd j * T.cuts j

@[simp] lemma cutProd_zero (T : Tower) : T.cutProd 0 = 1 := by rfl

@[simp] lemma cutProd_succ (T : Tower) (j : ℕ) :
    T.cutProd (j + 1) = T.cutProd j * T.cuts j := by rfl

/-- Every cumulative cut product is positive. -/
theorem cutProd_pos (T : Tower) (j : ℕ) : 0 < T.cutProd j := by
  induction j with
  | zero => simp
  | succ j ih => exact Nat.mul_pos ih (by have := T.two_le_cuts j; omega)

/-- The cumulative cut product grows at least as fast as `2 ^ j`. -/
theorem two_pow_le_cutProd (T : Tower) (j : ℕ) : 2 ^ j ≤ T.cutProd j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, cutProd_succ]; exact Nat.mul_le_mul ih (T.two_le_cuts j)

/-- Common Lebesgue width of every level in the stage-`j` tower. -/
noncomputable def width (T : Tower) (j : ℕ) : ℝ := (T.cutProd j : ℝ)⁻¹

lemma width_def (T : Tower) (j : ℕ) : T.width j = (T.cutProd j : ℝ)⁻¹ := by rfl

@[simp] lemma width_zero (T : Tower) : T.width 0 = 1 := by simp [width_def]

/-- Every stage level width is strictly positive. -/
theorem width_pos (T : Tower) (j : ℕ) : 0 < T.width j := by
  rw [width_def, inv_pos]; exact Nat.cast_pos.mpr (T.cutProd_pos j)

/-- Cutting into `T.cuts j` equal subcolumns divides the level width by `T.cuts j`. -/
theorem width_succ (T : Tower) (j : ℕ) : T.width (j + 1) = T.width j / (T.cuts j : ℝ) := by
  rw [width_def, width_def, cutProd_succ, Nat.cast_mul, mul_inv, div_eq_mul_inv]

/-- Multiplying the stage-`(j + 1)` width by `T.cuts j` recovers the stage-`j` width. -/
theorem cuts_mul_width_succ (T : Tower) (j : ℕ) :
    (T.cuts j : ℝ) * T.width (j + 1) = T.width j := by
  rw [width_succ, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by have := T.two_le_cuts j; omega))]

/-- Stage level widths are antitone in the stage index `j`. -/
theorem width_antitone (T : Tower) : Antitone T.width := fun _ _ h ↦ by
  have hm : Monotone T.cutProd := monotone_nat_of_le_succ fun j ↦
    Nat.le_mul_of_pos_right _ (by have := T.two_le_cuts j; omega)
  rw [width_def, width_def]
  exact inv_anti₀ (Nat.cast_pos.mpr (T.cutProd_pos _)) (Nat.cast_le.mpr (hm h))

/-- The stage level widths converge to `0`. -/
theorem tendsto_width_zero (T : Tower) : Tendsto T.width atTop (𝓝 0) := by
  refine squeeze_zero (fun j ↦ (T.width_pos j).le) (fun j ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  rw [width_def, one_div, inv_pow]
  exact inv_anti₀ (by positivity) (by exact_mod_cast T.two_pow_le_cutProd j)

/-- Total Lebesgue measure of the stage-`j` tower. -/
noncomputable def towerMeasure (T : Tower) (j : ℕ) : ℝ := (T.height j : ℝ) * T.width j

lemma towerMeasure_def (T : Tower) (j : ℕ) :
    T.towerMeasure j = (T.height j : ℝ) * T.width j := by rfl

@[simp] lemma towerMeasure_zero (T : Tower) : T.towerMeasure 0 = (T.baseHeight : ℝ) := by
  simp [towerMeasure_def]

/-- Every stage tower has strictly positive total measure. -/
theorem towerMeasure_pos (T : Tower) (j : ℕ) : 0 < T.towerMeasure j :=
  mul_pos (Nat.cast_pos.mpr (T.height_pos j)) (T.width_pos j)

/-- Adding stage-`j` spacers increases the total tower measure by the total spacer mass. -/
theorem towerMeasure_succ (T : Tower) (j : ℕ) :
    T.towerMeasure (j + 1) =
      T.towerMeasure j +
        ((∑ i : Fin (T.cuts j), T.spacers j i : ℕ) : ℝ) * T.width (j + 1) := by
  rw [towerMeasure_def, towerMeasure_def, height_succ, Nat.cast_add, Nat.cast_mul, add_mul,
    mul_assoc, mul_left_comm (T.cuts j : ℝ), T.cuts_mul_width_succ j]

/-- Total tower measure strictly increases at every stage. -/
theorem towerMeasure_lt_succ (T : Tower) (j : ℕ) : T.towerMeasure j < T.towerMeasure (j + 1) := by
  rw [towerMeasure_succ]
  have := mul_pos (Nat.cast_pos.mpr (T.sum_spacers_pos j)) (T.width_pos (j + 1)); linarith

/-- The sequence of total tower measures is strictly increasing. -/
theorem strictMono_towerMeasure (T : Tower) : StrictMono T.towerMeasure :=
  strictMono_nat_of_lt_succ T.towerMeasure_lt_succ

/-- Starting level index of subcolumn `i` inside the stage-`(j + 1)` tower. -/
def colOffset (T : Tower) (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => T.colOffset j i + T.height j + if h : i < T.cuts j then T.spacers j ⟨i, h⟩ else 0

@[simp] lemma colOffset_zero (T : Tower) (j : ℕ) : T.colOffset j 0 = 0 := by rfl

lemma colOffset_succ (T : Tower) (j i : ℕ) :
    T.colOffset j (i + 1) =
      T.colOffset j i + T.height j + if h : i < T.cuts j then T.spacers j ⟨i, h⟩ else 0 := by
  rfl

lemma colOffset_succ_of_lt (T : Tower) {j i : ℕ} (hi : i < T.cuts j) :
    T.colOffset j (i + 1) = T.colOffset j i + T.height j + T.spacers j ⟨i, hi⟩ := by
  simp [colOffset_succ, hi]

private def spacerPrefixSum (T : Tower) (j i : ℕ) : ℕ :=
  ∑ i' ∈ (Finset.univ : Finset (Fin (T.cuts j))).filter (fun i' ↦ i'.1 < i), T.spacers j i'

private lemma spacerPrefixSum_succ (T : Tower) {j i : ℕ} (hi : i < T.cuts j) :
    T.spacerPrefixSum j (i + 1) = T.spacerPrefixSum j i + T.spacers j ⟨i, hi⟩ := by
  have hfilt : (Finset.univ : Finset (Fin (T.cuts j))).filter (fun i' ↦ i'.1 < i + 1) =
      insert ⟨i, hi⟩
        ((Finset.univ : Finset (Fin (T.cuts j))).filter (fun i' ↦ i'.1 < i)) := by
    ext i'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [spacerPrefixSum, hfilt, Finset.sum_insert (by simp), add_comm]; rfl

private lemma spacerPrefixSum_cuts (T : Tower) (j : ℕ) :
    T.spacerPrefixSum j (T.cuts j) = ∑ i' : Fin (T.cuts j), T.spacers j i' := by
  rw [spacerPrefixSum]; congr 1; ext i'; simp

private lemma spacerPrefixSum_mono (T : Tower) (j : ℕ) : Monotone (T.spacerPrefixSum j) :=
  fun _ _ hab ↦ Finset.sum_le_sum_of_subset fun _ hi' ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢; omega

/-- Evaluating `Tower.colOffset j` at `T.cuts j` yields `T.height (j + 1)`. -/
theorem colOffset_cuts (T : Tower) (j : ℕ) : T.colOffset j (T.cuts j) = T.height (j + 1) := by
  have haux : ∀ i ≤ T.cuts j,
      T.colOffset j i = i * T.height j + T.spacerPrefixSum j i := fun i hi ↦ by
    induction i with
    | zero => simp [spacerPrefixSum]
    | succ i ih =>
      have hlt : i < T.cuts j := Nat.lt_of_succ_le hi
      rw [T.colOffset_succ_of_lt hlt, ih hlt.le, T.spacerPrefixSum_succ hlt, add_mul, one_mul]
      omega
  rw [haux (T.cuts j) le_rfl, T.spacerPrefixSum_cuts, height_succ]

/-- Subcolumn offsets are strictly increasing in the subcolumn index. -/
theorem strictMono_colOffset (T : Tower) (j : ℕ) : StrictMono (T.colOffset j) :=
  strictMono_nat_of_lt_succ fun i ↦ by rw [colOffset_succ]; have := T.height_pos j; omega

/-- Subcolumn offsets are strictly increasing on `[0, T.cuts j]`. -/
theorem strictMonoOn_colOffset (T : Tower) (j : ℕ) :
    StrictMonoOn (T.colOffset j) (Set.Iic (T.cuts j)) :=
  (T.strictMono_colOffset j).strictMonoOn _

/-- Above every subcolumn `i < T.cuts j`, at least one spacer separates it from the next. -/
theorem colOffset_add_height_lt_succ (T : Tower) {j i : ℕ} (hi : i < T.cuts j) :
    T.colOffset j i + T.height j < T.colOffset j (i + 1) := by
  rw [T.colOffset_succ_of_lt hi]; have := T.spacers_pos j ⟨i, hi⟩; omega

/-- For `i < T.cuts j`, the next subcolumn offset `T.colOffset j (i + 1)` does not exceed
`T.height (j + 1)`. -/
theorem colOffset_succ_le_height (T : Tower) {j i : ℕ} (hi : i < T.cuts j) :
    T.colOffset j (i + 1) ≤ T.height (j + 1) := by
  rw [← T.colOffset_cuts j]; exact (T.strictMono_colOffset j).monotone (Nat.add_one_le_iff.mpr hi)

private lemma colOffset_succ_le_of_lt (T : Tower) (j : ℕ) {i₁ i₂ : ℕ} (h : i₁ < i₂) :
    T.colOffset j (i₁ + 1) ≤ T.colOffset j i₂ :=
  (T.strictMono_colOffset j).monotone (Nat.add_one_le_iff.mpr h)

/-- Finite set of stage-`j` level indices that make up the stage-`J` base `T.base J`. -/
def subOffsets (T : Tower) (J : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | j + 1 =>
    if J ≤ j then
      (Finset.range (T.cuts j)).biUnion fun i ↦ (T.subOffsets J j).image (· + T.colOffset j i)
    else {0}

lemma subOffsets_of_le (T : Tower) {J j : ℕ} (h : j ≤ J) : T.subOffsets J j = {0} := by
  cases j with | zero => rfl | succ j => simp [subOffsets, show ¬ J ≤ j by omega]

lemma subOffsets_succ_of_le (T : Tower) {J j : ℕ} (h : J ≤ j) :
    T.subOffsets J (j + 1) =
      (Finset.range (T.cuts j)).biUnion
        fun i ↦ (T.subOffsets J j).image (· + T.colOffset j i) := by
  simp [subOffsets, h]

/-- Membership characterization for `T.subOffsets J (j + 1)` when `J ≤ j`. -/
theorem mem_subOffsets_succ_iff (T : Tower) {J j c : ℕ} (hJj : J ≤ j) :
    c ∈ T.subOffsets J (j + 1) ↔
      ∃ a ∈ T.subOffsets J j, ∃ i < T.cuts j, a + T.colOffset j i = c := by
  rw [T.subOffsets_succ_of_le hJj, Finset.mem_biUnion]
  simp only [Finset.mem_range, Finset.mem_image]
  exact ⟨fun ⟨i, hi, a, ha, h⟩ ↦ ⟨a, ha, i, hi, h⟩, fun ⟨a, ha, i, hi, h⟩ ↦ ⟨i, hi, a, ha, h⟩⟩

/-- Level `0` always belongs to `T.subOffsets J j`. -/
theorem zero_mem_subOffsets (T : Tower) (J j : ℕ) : 0 ∈ T.subOffsets J j := by
  induction j with
  | zero => simp [subOffsets]
  | succ j ih =>
    by_cases h : J ≤ j
    · exact (T.mem_subOffsets_succ_iff h).mpr
        ⟨0, ih, 0, by have := T.two_le_cuts j; omega, by simp⟩
    · rw [T.subOffsets_of_le (by omega)]; simp

/-- The finite set `T.subOffsets J j` always has positive cardinality. -/
theorem card_subOffsets_pos (T : Tower) (J j : ℕ) : 0 < (T.subOffsets J j).card :=
  Finset.card_pos.mpr ⟨0, T.zero_mem_subOffsets J j⟩

/-- Every stage-`j` subcopy of the stage-`J` tower fits inside the stage-`j` tower. -/
theorem add_height_le_of_mem_subOffsets (T : Tower) {J j a : ℕ}
    (ha : a ∈ T.subOffsets J j) (hJj : J ≤ j) : a + T.height J ≤ T.height j := by
  induction j, hJj using Nat.le_induction generalizing a with
  | base => rw [T.subOffsets_of_le le_rfl, Finset.mem_singleton] at ha; subst ha; simp
  | succ j hJj ih =>
    rcases (T.mem_subOffsets_succ_iff hJj).mp ha with ⟨b, hb, i, hi, rfl⟩
    have := ih hb; have := T.colOffset_add_height_lt_succ hi
    have := T.colOffset_succ_le_height hi; omega

/-- Every offset `a ∈ T.subOffsets J j` satisfies `a < T.height j` when `J ≤ j`. -/
theorem mem_subOffsets_lt_height (T : Tower) {J j a : ℕ}
    (ha : a ∈ T.subOffsets J j) (hJj : J ≤ j) : a < T.height j := by
  have := T.add_height_le_of_mem_subOffsets ha hJj
  have := T.height_pos J
  omega

/-- At stage `j + 1` with `J ≤ j`, every subcopy of the stage-`J` tower leaves room for at least
the final stage-`j` spacer block before reaching `T.height (j + 1)`. -/
theorem add_height_add_last_spacer_le_of_mem_subOffsets (T : Tower) {J j a : ℕ}
    (ha : a ∈ T.subOffsets J (j + 1)) (hJj : J ≤ j) :
    a + T.height J + T.spacers j ⟨T.cuts j - 1, by have := T.two_le_cuts j; omega⟩ ≤
      T.height (j + 1) := by
  rcases (T.mem_subOffsets_succ_iff hJj).mp ha with ⟨b, hb, i, hi, rfl⟩
  have := T.add_height_le_of_mem_subOffsets hb hJj; have hc := T.two_le_cuts j
  have hlast := T.colOffset_succ_of_lt (j := j) (i := T.cuts j - 1) (by omega)
  rw [show T.cuts j - 1 + 1 = T.cuts j by omega, T.colOffset_cuts j] at hlast
  by_cases hil : i = T.cuts j - 1
  · subst hil; omega
  · have := (T.strictMono_colOffset j).monotone (by omega : i + 1 ≤ T.cuts j - 1)
    have := T.colOffset_add_height_lt_succ hi; omega

/-- When `J < j`, every `a ∈ T.subOffsets J j` satisfies `a + T.height J < T.height j`. -/
theorem add_height_lt_of_mem_subOffsets (T : Tower) {J j a : ℕ}
    (ha : a ∈ T.subOffsets J j) (hJj : J < j) : a + T.height J < T.height j := by
  cases j with
  | zero => omega
  | succ k =>
    have := T.add_height_add_last_spacer_le_of_mem_subOffsets ha (by omega)
    have := T.spacers_pos k ⟨T.cuts k - 1, by have := T.two_le_cuts k; omega⟩; omega

private lemma add_colOffset_sep (T : Tower) {J j a₁ a₂ i₁ i₂ : ℕ} (hJj : J ≤ j)
    (ha₁ : a₁ ∈ T.subOffsets J j) (hi₁ : i₁ < T.cuts j) (hlt : i₁ < i₂) :
    a₁ + T.colOffset j i₁ + T.height J ≤ a₂ + T.colOffset j i₂ := by
  have := T.add_height_le_of_mem_subOffsets ha₁ hJj
  have := T.colOffset_add_height_lt_succ hi₁; have := T.colOffset_succ_le_of_lt j hlt; omega

/-- Distinct offsets in `T.subOffsets J j` are separated by at least `T.height J`. -/
theorem subOffsets_sep (T : Tower) {J j a₁ a₂ : ℕ}
    (ha₁ : a₁ ∈ T.subOffsets J j) (ha₂ : a₂ ∈ T.subOffsets J j) (hlt : a₁ < a₂) :
    a₁ + T.height J ≤ a₂ := by
  by_cases hJj : J ≤ j
  · induction j, hJj using Nat.le_induction generalizing a₁ a₂ with
    | base => rw [T.subOffsets_of_le le_rfl, Finset.mem_singleton] at ha₁ ha₂; omega
    | succ j hJj ih =>
      rcases (T.mem_subOffsets_succ_iff hJj).mp ha₁ with ⟨b₁, hb₁, i₁, hi₁, rfl⟩
      rcases (T.mem_subOffsets_succ_iff hJj).mp ha₂ with ⟨b₂, hb₂, i₂, hi₂, rfl⟩
      rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
      · exact T.add_colOffset_sep hJj hb₁ hi₁ hi
      · have := ih hb₁ hb₂ (by omega); omega
      · have := T.add_colOffset_sep (a₂ := b₁) hJj hb₂ hi₂ hi; have := T.height_pos J; omega
  · rw [T.subOffsets_of_le (by omega), Finset.mem_singleton] at ha₁ ha₂; omega

/-- Injectivity of the representation `a + T.colOffset j i` for `a ∈ T.subOffsets J j` and
`i < T.cuts j`. -/
theorem subOffsets_add_colOffset_inj (T : Tower) {J j a₁ a₂ i₁ i₂ : ℕ}
    (hJj : J ≤ j) (ha₁ : a₁ ∈ T.subOffsets J j) (ha₂ : a₂ ∈ T.subOffsets J j)
    (hi₁ : i₁ < T.cuts j) (hi₂ : i₂ < T.cuts j)
    (heq : a₁ + T.colOffset j i₁ = a₂ + T.colOffset j i₂) : a₁ = a₂ ∧ i₁ = i₂ := by
  have := T.height_pos J
  rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
  · have := T.add_colOffset_sep (a₂ := a₂) hJj ha₁ hi₁ hi; omega
  · exact ⟨by omega, rfl⟩
  · have := T.add_colOffset_sep (a₂ := a₁) hJj ha₂ hi₂ hi; omega

/-- The number of stage-`j` base subcopies multiplied by `T.cutProd J` equals `T.cutProd j`. -/
theorem card_subOffsets_mul_cutProd (T : Tower) {J j : ℕ} (hJj : J ≤ j) :
    (T.subOffsets J j).card * T.cutProd J = T.cutProd j := by
  induction j, hJj using Nat.le_induction with
  | base => simp [T.subOffsets_of_le le_rfl]
  | succ j hJj ih =>
    rw [T.subOffsets_succ_of_le hJj, Finset.card_biUnion]
    · simp only [Finset.card_image_of_injective _ (add_left_injective _),
        Finset.sum_const, Finset.card_range, smul_eq_mul]; rw [cutProd_succ, ← ih]; ring
    · intro i₁ hi₁ i₂ hi₂ hne; rw [Finset.coe_range, Set.mem_Iio] at hi₁ hi₂
      exact Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
        rcases Finset.mem_image.mp hx₁ with ⟨b₁, hb₁, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨b₂, hb₂, heq⟩
        exact hne (T.subOffsets_add_colOffset_inj hJj hb₁ hb₂ hi₁ hi₂ heq.symm).2

/-! ### 2. Geometric Realization as Half-Open Intervals in `[0, ∞)` -/

private def findColAux (T : Tower) (j l : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if T.colOffset j k ≤ l then k else T.findColAux j l k

private lemma findColAux_spec (T : Tower) (j l : ℕ) :
    ∀ n, l < T.colOffset j n →
      T.findColAux j l n < n ∧
        T.colOffset j (T.findColAux j l n) ≤ l ∧ l < T.colOffset j (T.findColAux j l n + 1)
  | 0, hl => by simp at hl
  | k + 1, hl => by
    simp only [findColAux]; split_ifs with h
    · exact ⟨Nat.lt_succ_self k, h, hl⟩
    · obtain ⟨h1, h2, h3⟩ := T.findColAux_spec j l k (by omega)
      exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩

private def findCol (T : Tower) (j l : ℕ) : ℕ := T.findColAux j l (T.cuts j)

private lemma findCol_spec (T : Tower) {j l : ℕ} (hl : l < T.height (j + 1)) :
    T.findCol j l < T.cuts j ∧
      T.colOffset j (T.findCol j l) ≤ l ∧ l < T.colOffset j (T.findCol j l + 1) :=
  T.findColAux_spec j l (T.cuts j) (by rwa [T.colOffset_cuts j])

private lemma findCol_eq_of_bounds (T : Tower) {j l i : ℕ}
    (hi : i < T.cuts j) (hlo : T.colOffset j i ≤ l) (hhi : l < T.colOffset j (i + 1)) :
    T.findCol j l = i := by
  obtain ⟨_, hlo', hhi'⟩ := T.findCol_spec (lt_of_lt_of_le hhi (T.colOffset_succ_le_height hi))
  rcases lt_trichotomy (T.findCol j l) i with h | h | h
  · have := T.colOffset_succ_le_of_lt j h; omega
  · exact h
  · have := T.colOffset_succ_le_of_lt j h; omega

/-- Left endpoint in `[0, ∞)` of level `l` in the stage-`j` tower (`0` for `l ≥ T.height j`). -/
noncomputable def levelLeft (T : Tower) : ℕ → ℕ → ℝ
  | 0, l => (l : ℝ)
  | j + 1, l =>
    if l < T.height (j + 1) then
      let i := T.findCol j l
      if l < T.colOffset j i + T.height j then
        T.levelLeft j (l - T.colOffset j i) + (i : ℝ) * T.width (j + 1)
      else
        T.towerMeasure j +
          ((T.spacerPrefixSum j i + (l - (T.colOffset j i + T.height j)) : ℕ) : ℝ) *
            T.width (j + 1)
    else 0

@[simp] lemma levelLeft_zero (T : Tower) (l : ℕ) : T.levelLeft 0 l = (l : ℝ) := by rfl

/-- Left endpoint of a subcolumn level at stage `j + 1`. -/
theorem levelLeft_succ_col (T : Tower) {j i r : ℕ} (hi : i < T.cuts j) (hr : r < T.height j) :
    T.levelLeft (j + 1) (T.colOffset j i + r) = T.levelLeft j r + (i : ℝ) * T.width (j + 1) := by
  have hhi : T.colOffset j i + r < T.colOffset j (i + 1) := by
    have := T.colOffset_add_height_lt_succ hi; omega
  have hlt := lt_of_lt_of_le hhi (T.colOffset_succ_le_height hi)
  have hcol := T.findCol_eq_of_bounds hi (Nat.le_add_right _ _) hhi
  simp only [levelLeft, hlt, ↓reduceIte, hcol, Nat.add_lt_add_iff_left, hr,
    Nat.add_sub_cancel_left]

/-- Left endpoint of a spacer level at stage `j + 1`. -/
theorem levelLeft_succ_spacer (T : Tower) {j i t : ℕ}
    (hi : i < T.cuts j) (ht : t < T.spacers j ⟨i, hi⟩) :
    T.levelLeft (j + 1) (T.colOffset j i + T.height j + t) =
      T.towerMeasure j +
        (((∑ i' ∈ (Finset.univ : Finset (Fin (T.cuts j))).filter (fun i' ↦ i'.1 < i),
            T.spacers j i') + t : ℕ) : ℝ) * T.width (j + 1) := by
  have hhi : T.colOffset j i + T.height j + t < T.colOffset j (i + 1) := by
    rw [T.colOffset_succ_of_lt hi]; omega
  have hlt := lt_of_lt_of_le hhi (T.colOffset_succ_le_height hi)
  have hcol := T.findCol_eq_of_bounds hi (by omega) hhi
  have hnot : ¬ T.colOffset j i + T.height j + t < T.colOffset j i + T.height j := by omega
  simp only [levelLeft, hlt, ↓reduceIte, hcol, hnot, Nat.add_sub_cancel_left, spacerPrefixSum]

@[simp] lemma levelLeft_zero_level (T : Tower) (j : ℕ) : T.levelLeft j 0 = 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    simpa [ih] using T.levelLeft_succ_col (j := j) (i := 0) (r := 0)
      (by have := T.two_le_cuts j; omega) (T.height_pos j)

/-- Half-open interval realization of level `l` at stage `j`. -/
noncomputable def level (T : Tower) (j l : ℕ) : Set ℝ :=
  Set.Ico (T.levelLeft j l) (T.levelLeft j l + T.width j)

lemma level_def (T : Tower) (j l : ℕ) :
    T.level j l = Set.Ico (T.levelLeft j l) (T.levelLeft j l + T.width j) := by rfl

lemma measurableSet_level (T : Tower) (j l : ℕ) : MeasurableSet (T.level j l) := measurableSet_Ico

/-- Base level `T.level j 0` of the stage-`j` tower. -/
noncomputable def base (T : Tower) (j : ℕ) : Set ℝ := T.level j 0

lemma base_def (T : Tower) (j : ℕ) : T.base j = T.level j 0 := by rfl

/-- The stage-`j` base is the half-open interval `[0, T.width j)`. -/
theorem base_eq_Ico (T : Tower) (j : ℕ) : T.base j = Set.Ico 0 (T.width j) := by
  simp [base_def, level_def]

lemma measurableSet_base (T : Tower) (j : ℕ) :
    MeasurableSet (T.base j) :=
  T.measurableSet_level j 0

/-- Ambient interval `[0, T.towerMeasure j)` occupied by the stage-`j` tower. -/
noncomputable def towerSet (T : Tower) (j : ℕ) : Set ℝ := Set.Ico 0 (T.towerMeasure j)

lemma towerSet_def (T : Tower) (j : ℕ) : T.towerSet j = Set.Ico 0 (T.towerMeasure j) := by rfl

@[simp] theorem mem_towerSet_iff (T : Tower) (j : ℕ) (x : ℝ) :
    x ∈ T.towerSet j ↔ 0 ≤ x ∧ x < T.towerMeasure j := by
  rw [towerSet_def, Set.mem_Ico]

lemma measurableSet_towerSet (T : Tower) (j : ℕ) :
    MeasurableSet (T.towerSet j) :=
  measurableSet_Ico

private lemma biUnion_Ico_add_mul (a w : ℝ) (hw : 0 < w) (n : ℕ) :
    (⋃ k ∈ Finset.range n, Set.Ico (a + (k : ℝ) * w) (a + ((k : ℝ) + 1) * w)) =
      Set.Ico a (a + (n : ℝ) * w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert, ih, Set.union_comm,
      Set.Ico_union_Ico_eq_Ico (le_add_of_nonneg_right (by positivity)) (by linarith)]
    push_cast; rfl

private lemma disjoint_Ico_add_mul {a w : ℝ} (hw : 0 < w) {m n : ℕ} (hne : m ≠ n) :
    Disjoint (Set.Ico (a + (m : ℝ) * w) (a + ((m : ℝ) + 1) * w))
      (Set.Ico (a + (n : ℝ) * w) (a + ((n : ℝ) + 1) * w)) :=
  Set.disjoint_left.mpr fun _ hxm hxn ↦ by
    rcases lt_or_gt_of_ne hne with h | h
    · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.add_one_le_iff.mpr h
      nlinarith [hxm.2, hxn.1]
    · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.add_one_le_iff.mpr h
      nlinarith [hxn.2, hxm.1]

/-- Splitting a stage-`j` level into its `T.cuts j` subcolumn levels at stage `j + 1`. -/
theorem level_split (T : Tower) {j l : ℕ} (hl : l < T.height j) :
    T.level j l = ⋃ i : Fin (T.cuts j), T.level (j + 1) (T.colOffset j i + l) := by
  rw [level_def, ← T.cuts_mul_width_succ j, ← biUnion_Ico_add_mul _ _ (T.width_pos (j + 1))]
  ext x; simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
  refine ⟨fun ⟨i, hi, hx⟩ ↦ ⟨⟨i, hi⟩, ?_⟩, fun ⟨⟨i, hi⟩, hx⟩ ↦ ⟨i, hi, ?_⟩⟩
  · rw [level_def, T.levelLeft_succ_col hi hl]; simpa [add_assoc, add_mul, one_mul] using hx
  · rw [level_def, T.levelLeft_succ_col hi hl] at hx; simpa [add_assoc, add_mul, one_mul] using hx

private lemma level_succ_col_subset (T : Tower) {j i r : ℕ}
    (hi : i < T.cuts j) (hr : r < T.height j) :
    T.level (j + 1) (T.colOffset j i + r) ⊆ T.level j r := by
  rw [T.level_split hr]; exact Set.subset_iUnion_of_subset ⟨i, hi⟩ subset_rfl

/-- Every spacer level at stage `j + 1` lies in `[T.towerMeasure j, T.towerMeasure (j + 1))`. -/
theorem spacer_level_subset_Ico (T : Tower) {j i t : ℕ}
    (hi : i < T.cuts j) (ht : t < T.spacers j ⟨i, hi⟩) :
    T.level (j + 1) (T.colOffset j i + T.height j + t) ⊆
      Set.Ico (T.towerMeasure j) (T.towerMeasure (j + 1)) := fun x hx ↦ by
  rw [level_def, T.levelLeft_succ_spacer hi ht] at hx
  change x ∈ Set.Ico (T.towerMeasure j + ((T.spacerPrefixSum j i + t : ℕ) : ℝ) * T.width (j + 1))
    (T.towerMeasure j + ((T.spacerPrefixSum j i + t : ℕ) : ℝ) * T.width (j + 1) +
      T.width (j + 1)) at hx
  have hsum : T.spacerPrefixSum j i + t + 1 ≤ ∑ i' : Fin (T.cuts j), T.spacers j i' := by
    rw [← T.spacerPrefixSum_cuts j]
    exact (by rw [T.spacerPrefixSum_succ hi]; omega :
      T.spacerPrefixSum j i + t + 1 ≤ T.spacerPrefixSum j (i + 1)).trans
      (T.spacerPrefixSum_mono j (Nat.add_one_le_iff.mpr hi))
  have hsumR : ((T.spacerPrefixSum j i + t : ℕ) : ℝ) + 1 ≤
      ((∑ i' : Fin (T.cuts j), T.spacers j i' : ℕ) : ℝ) := by exact_mod_cast hsum
  have hw := T.width_pos (j + 1)
  have : 0 ≤ ((T.spacerPrefixSum j i + t : ℕ) : ℝ) * T.width (j + 1) := by positivity
  rw [T.towerMeasure_succ j]
  exact ⟨by linarith [hx.1], by have := mul_le_mul_of_nonneg_right hsumR hw.le; linarith [hx.2]⟩

private lemma exists_spacer_index (T : Tower) (j : ℕ) :
    ∀ n ≤ T.cuts j, ∀ m < T.spacerPrefixSum j n,
      ∃ (i : ℕ) (hi : i < T.cuts j) (t : ℕ),
        t < T.spacers j ⟨i, hi⟩ ∧ T.spacerPrefixSum j i + t = m
  | 0, _, _, hm => by simp [spacerPrefixSum] at hm
  | k + 1, hk, m, hm => by
    have hklt : k < T.cuts j := Nat.lt_of_succ_le hk; rw [T.spacerPrefixSum_succ hklt] at hm
    by_cases h : m < T.spacerPrefixSum j k
    · exact T.exists_spacer_index j k hklt.le m h
    · exact ⟨k, hklt, m - T.spacerPrefixSum j k, by omega, by omega⟩

private lemma spacerIndex_inj (T : Tower) {j i₁ i₂ t₁ t₂ : ℕ}
    (hi₁ : i₁ < T.cuts j) (hi₂ : i₂ < T.cuts j)
    (ht₁ : t₁ < T.spacers j ⟨i₁, hi₁⟩) (ht₂ : t₂ < T.spacers j ⟨i₂, hi₂⟩)
    (heq : T.spacerPrefixSum j i₁ + t₁ = T.spacerPrefixSum j i₂ + t₂) : i₁ = i₂ ∧ t₁ = t₂ := by
  rcases lt_trichotomy i₁ i₂ with h | rfl | h
  · have := T.spacerPrefixSum_succ hi₁
    have := T.spacerPrefixSum_mono j (Nat.add_one_le_iff.mpr h); omega
  · exact ⟨rfl, by omega⟩
  · have := T.spacerPrefixSum_succ hi₂
    have := T.spacerPrefixSum_mono j (Nat.add_one_le_iff.mpr h); omega

private lemma level_succ_cases (T : Tower) {j l : ℕ} (hl : l < T.height (j + 1)) :
    (∃ i < T.cuts j, ∃ r < T.height j, T.colOffset j i + r = l) ∨
      (∃ (i : ℕ) (hi : i < T.cuts j) (t : ℕ),
        t < T.spacers j ⟨i, hi⟩ ∧ T.colOffset j i + T.height j + t = l) := by
  obtain ⟨hi, hlo, hhi⟩ := T.findCol_spec hl; set i := T.findCol j l
  by_cases hc : l < T.colOffset j i + T.height j
  · exact Or.inl ⟨i, hi, l - T.colOffset j i, by omega, by omega⟩
  · rw [T.colOffset_succ_of_lt hi] at hhi
    exact Or.inr ⟨i, hi, l - (T.colOffset j i + T.height j), by omega, by omega⟩

/-- Every stage-`j` level `l < T.height j` is contained in `T.towerSet j`. -/
theorem level_subset_towerSet (T : Tower) {j l : ℕ} (hl : l < T.height j) :
    T.level j l ⊆ T.towerSet j := by
  induction j generalizing l with
  | zero =>
    intro x hx; rw [level_def, levelLeft_zero, width_zero] at hx
    rw [towerSet_def, towerMeasure_zero]
    have hle : (l : ℝ) + 1 ≤ (T.baseHeight : ℝ) := by exact_mod_cast Nat.add_one_le_iff.mpr hl
    exact ⟨le_trans (Nat.cast_nonneg l) hx.1, lt_of_lt_of_le hx.2 hle⟩
  | succ j ih =>
    rcases T.level_succ_cases hl with ⟨i, hi, r, hr, rfl⟩ | ⟨i, hi, t, ht, rfl⟩
    · exact (T.level_succ_col_subset hi hr).trans
        ((ih hr).trans (by
          rw [towerSet_def, towerSet_def]
          exact Set.Ico_subset_Ico_right (T.towerMeasure_lt_succ j).le))
    · exact (T.spacer_level_subset_Ico hi ht).trans
        (by
          rw [towerSet_def]
          exact Set.Ico_subset_Ico_left (T.towerMeasure_pos j).le)

/-- The `T.height j` levels of stage `j` are pairwise disjoint. -/
theorem pairwiseDisjoint_level (T : Tower) (j : ℕ) :
    Set.PairwiseDisjoint (Finset.range (T.height j) : Set ℕ) (T.level j) := by
  induction j with
  | zero =>
    intro l₁ _ l₂ _ hne; change Disjoint (T.level 0 l₁) (T.level 0 l₂)
    simpa [level_def] using disjoint_Ico_add_mul (a := 0) (w := 1) zero_lt_one hne
  | succ j ih =>
    have hdis_ts :
        Disjoint (T.towerSet j) (Set.Ico (T.towerMeasure j) (T.towerMeasure (j + 1))) :=
      Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
        rw [mem_towerSet_iff] at hx₁
        linarith [hx₁.2, hx₂.1]
    intro l₁ hl₁ l₂ hl₂ hne; rw [Finset.coe_range, Set.mem_Iio] at hl₁ hl₂
    change Disjoint (T.level (j + 1) l₁) (T.level (j + 1) l₂)
    rcases T.level_succ_cases hl₁ with ⟨i₁, hi₁, r₁, hr₁, rfl⟩ | ⟨i₁, hi₁, t₁, ht₁, rfl⟩ <;>
      rcases T.level_succ_cases hl₂ with ⟨i₂, hi₂, r₂, hr₂, rfl⟩ | ⟨i₂, hi₂, t₂, ht₂, rfl⟩
    · by_cases hr : r₁ = r₂
      · subst hr
        rw [level_def, level_def, T.levelLeft_succ_col hi₁ hr₁, T.levelLeft_succ_col hi₂ hr₂]
        simpa [add_assoc, add_mul, one_mul] using
          disjoint_Ico_add_mul (a := T.levelLeft j r₁) (T.width_pos (j + 1)) fun h ↦
            hne (by rw [h])
      · exact (ih (Finset.mem_coe.mpr (Finset.mem_range.mpr hr₁))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr hr₂)) hr).mono
          (T.level_succ_col_subset hi₁ hr₁) (T.level_succ_col_subset hi₂ hr₂)
    · exact hdis_ts.mono ((T.level_succ_col_subset hi₁ hr₁).trans (T.level_subset_towerSet hr₁))
        (T.spacer_level_subset_Ico hi₂ ht₂)
    · exact hdis_ts.symm.mono (T.spacer_level_subset_Ico hi₁ ht₁)
        ((T.level_succ_col_subset hi₂ hr₂).trans (T.level_subset_towerSet hr₂))
    · have hmne : T.spacerPrefixSum j i₁ + t₁ ≠ T.spacerPrefixSum j i₂ + t₂ := fun h ↦ by
        obtain ⟨rfl, rfl⟩ := T.spacerIndex_inj hi₁ hi₂ ht₁ ht₂ h; exact hne rfl
      rw [level_def, level_def, T.levelLeft_succ_spacer hi₁ ht₁, T.levelLeft_succ_spacer hi₂ ht₂]
      simpa [spacerPrefixSum, add_assoc, add_mul, one_mul] using
        disjoint_Ico_add_mul (a := T.towerMeasure j) (T.width_pos (j + 1)) hmne

/-- Any two distinct stage-`j` levels below `T.height j` are disjoint. -/
theorem disjoint_level (T : Tower) {j l₁ l₂ : ℕ}
    (h₁ : l₁ < T.height j) (h₂ : l₂ < T.height j) (hne : l₁ ≠ l₂) :
    Disjoint (T.level j l₁) (T.level j l₂) :=
  T.pairwiseDisjoint_level j (Finset.mem_coe.mpr (Finset.mem_range.mpr h₁))
    (Finset.mem_coe.mpr (Finset.mem_range.mpr h₂)) hne

/-- The `T.height j` levels of stage `j` partition `T.towerSet j`. -/
theorem biUnion_level_eq_towerSet (T : Tower) (j : ℕ) :
    (⋃ l ∈ Finset.range (T.height j), T.level j l) = T.towerSet j := by
  induction j with
  | zero =>
    simpa [level_def, towerSet_def] using
      biUnion_Ico_add_mul (a := 0) (w := 1) zero_lt_one T.baseHeight
  | succ j ih =>
    refine Set.Subset.antisymm
      (Set.iUnion₂_subset fun _ hl ↦ T.level_subset_towerSet (Finset.mem_range.mp hl))
      fun x hx ↦ ?_
    rw [mem_towerSet_iff] at hx
    by_cases hxold : x < T.towerMeasure j
    · have hxmem : x ∈ T.towerSet j := (T.mem_towerSet_iff j x).mpr ⟨hx.1, hxold⟩
      rw [← ih, Set.mem_iUnion₂] at hxmem; rcases hxmem with ⟨r, hr, hxr⟩
      rw [Finset.mem_range] at hr; rw [T.level_split hr, Set.mem_iUnion] at hxr
      rcases hxr with ⟨⟨i, hi⟩, hxi⟩
      have := T.colOffset_add_height_lt_succ hi; have := T.colOffset_succ_le_height hi
      exact Set.mem_iUnion₂.mpr ⟨T.colOffset j i + r, Finset.mem_range.mpr (by omega), hxi⟩
    · have hxsp : x ∈ Set.Ico (T.towerMeasure j) (T.towerMeasure (j + 1)) :=
        ⟨not_lt.mp hxold, hx.2⟩
      rw [T.towerMeasure_succ j, ← biUnion_Ico_add_mul (T.towerMeasure j) (T.width (j + 1))
        (T.width_pos (j + 1)), Set.mem_iUnion₂] at hxsp
      rcases hxsp with ⟨m, hm, hxm⟩; rw [Finset.mem_range, ← T.spacerPrefixSum_cuts j] at hm
      obtain ⟨i, hi, t, ht, rfl⟩ := T.exists_spacer_index j (T.cuts j) le_rfl m hm
      have h1 : T.colOffset j i + T.height j + t < T.colOffset j (i + 1) := by
        rw [T.colOffset_succ_of_lt hi]; omega
      refine Set.mem_iUnion₂.mpr ⟨T.colOffset j i + T.height j + t,
        Finset.mem_range.mpr (lt_of_lt_of_le h1 (T.colOffset_succ_le_height hi)), ?_⟩
      rw [level_def, T.levelLeft_succ_spacer hi ht]
      simpa [spacerPrefixSum, add_assoc, add_mul, one_mul] using hxm

/-- For `J ≤ j`, the stage-`J` base is the union of stage-`j` levels indexed by
`T.subOffsets J j`. -/
theorem base_eq_biUnion_subOffsets (T : Tower) {J j : ℕ} (hJj : J ≤ j) :
    T.base J = ⋃ a ∈ T.subOffsets J j, T.level j a := by
  induction j, hJj using Nat.le_induction with
  | base => simp [T.subOffsets_of_le le_rfl, base_def]
  | succ j hJj ih =>
    rw [ih]; ext x; simp only [Set.mem_iUnion, T.mem_subOffsets_succ_iff hJj, exists_prop]
    have halt : ∀ a ∈ T.subOffsets J j, a < T.height j := fun a ha ↦
      T.mem_subOffsets_lt_height ha hJj
    exact ⟨fun ⟨a, ha, hxa⟩ ↦ by
        rw [T.level_split (halt a ha), Set.mem_iUnion] at hxa; rcases hxa with ⟨⟨i, hi⟩, hxi⟩
        exact ⟨a + T.colOffset j i, ⟨a, ha, i, hi, rfl⟩, by simpa [add_comm] using hxi⟩,
      fun ⟨_, ⟨a, ha, i, hi, rfl⟩, hxb⟩ ↦ ⟨a, ha, by
        rw [T.level_split (halt a ha), Set.mem_iUnion]
        exact ⟨⟨i, hi⟩, by simpa [add_comm] using hxb⟩⟩⟩

/-- Every stage-`j` level has Lebesgue measure `ENNReal.ofReal (T.width j)`. -/
theorem volume_level (T : Tower) (j l : ℕ) :
    volume (T.level j l) = ENNReal.ofReal (T.width j) := by
  rw [level_def, Real.volume_Ico, add_sub_cancel_left]

/-- The stage-`j` base has Lebesgue measure `ENNReal.ofReal (T.width j)`. -/
theorem volume_base (T : Tower) (j : ℕ) :
    volume (T.base j) = ENNReal.ofReal (T.width j) := T.volume_level j 0

end Tower

/-! ### 3. Concrete Non-Vacuity Witness -/

/-- Concrete infinite-measure rank-one tower with `baseHeight = 2`, `cuts j = 2`, and
`spacers j i = 2 * height j = 4 * 6 ^ j` at every stage `j`. -/
def exampleTower : Tower where
  baseHeight := 2
  baseHeight_pos := by norm_num
  cuts := fun _ ↦ 2
  two_le_cuts := fun _ ↦ le_rfl
  spacers := fun j _ ↦ 2 * (2 * 6 ^ j)
  spacers_pos := fun j _ ↦ by have := Nat.one_le_pow j 6 (by norm_num); omega

/-- Explicit formula `exampleTower.height j = 2 * 6 ^ j`. -/
theorem exampleTower_height (j : ℕ) : exampleTower.height j = 2 * 6 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Tower.height_succ, ih]
    change 2 * (2 * 6 ^ j) + ∑ _i : Fin 2, 2 * (2 * 6 ^ j) = 2 * 6 ^ (j + 1)
    simp only [Fin.sum_univ_two, pow_succ]; ring

/-- Every spacer block of `exampleTower` has height `2 * exampleTower.height j`. -/
theorem exampleTower_spacers (j : ℕ) (i : Fin (exampleTower.cuts j)) :
    exampleTower.spacers j i = 2 * exampleTower.height j := by rw [exampleTower_height]; rfl

/-- In particular, `exampleTower` satisfies the zero-wraparound spacer-height condition. -/
theorem exampleTower_height_le_spacers (j : ℕ) (i : Fin (exampleTower.cuts j)) :
    exampleTower.height j ≤ exampleTower.spacers j i := by rw [exampleTower_spacers]; omega

/-- Explicit formula `exampleTower.towerMeasure j = 2 * 3 ^ j`. -/
theorem exampleTower_towerMeasure (j : ℕ) : exampleTower.towerMeasure j = 2 * (3 : ℝ) ^ j := by
  have hcut : exampleTower.cutProd j = 2 ^ j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Tower.cutProd_succ, ih, pow_succ]; rfl
  rw [Tower.towerMeasure_def, Tower.width_def, exampleTower_height, hcut]; push_cast
  have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
  have h6 : (6 : ℝ) ^ j = (2 : ℝ) ^ j * (3 : ℝ) ^ j := by rw [← mul_pow]; norm_num
  rw [h6]; field_simp [h2]

/-- The total tower measure of `exampleTower` diverges to `+∞`. -/
theorem tendsto_exampleTower_towerMeasure : Tendsto exampleTower.towerMeasure atTop atTop := by
  have h : exampleTower.towerMeasure = fun j ↦ 2 * (3 : ℝ) ^ j :=
    funext exampleTower_towerMeasure
  rw [h]; exact Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3))

end RankOne
