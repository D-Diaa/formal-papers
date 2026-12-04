/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.HalfSpaceGreen
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Upper Half-Plane Conormal Differential Operators and Weight Function

This module develops multi-index combinatorics on `ℕ × ℕ × ℕ` (including the finite
convolution-separation identity of Kukavica–Vicol), a smooth conormal boundary-layer weight
`ConormalSobolev.conormalWeight δ y` equal to `δ * y` for `y ≤ 1 / 2` and `δ * y / (1 + y)` for
`y ≥ 1`, coordinate and mixed partial derivatives `partialT`, `partialX`, `partialY`,
`mixedPartialDeriv`, weighted conormal derivatives `weightedConormalDeriv`, `conormalDeriv`, and
the stretched boundary-layer operator `innerConormalDeriv`, together with exact normal commutator
identities on `ℝ × EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `ConormalSobolev.halfPlanePoint`, `ConormalSobolev.halfPlanePoint_eq_halfSpaceSlice`,
  `ConormalSobolev.halfPlanePoint_mem_verticalUpperHalfSpace_iff`: coordinate embedding into
  `EuclideanSpace ℝ (Fin 2)` bridged to `TauCeti.PDE.verticalUpperHalfSpace 1`.
* `ConormalSobolev.multiOrder`, `ConormalSobolev.multiLe`, `ConormalSobolev.multiAdd`,
  `ConormalSobolev.multiSub`, `ConormalSobolev.indexFinset`, `ConormalSobolev.indexFinsetEq`,
  `ConormalSobolev.parabolicIndexFinset`, `ConormalSobolev.sum_multiIndex_conv_eq`: 3D
  multi-index operations and the finite sum convolution identity.
* `ConormalSobolev.conormalCutoff`, `ConormalSobolev.smoothPositiveShift`,
  `ConormalSobolev.conormalWeight`: smooth conormal cutoff and weight function with regularity,
  endpoint exactness, positivity, and derivative bounds.
* `ConormalSobolev.partialT`, `ConormalSobolev.partialX`, `ConormalSobolev.partialY`,
  `ConormalSobolev.mixedPartialDeriv`, `ConormalSobolev.weightedConormalDeriv`,
  `ConormalSobolev.conormalDeriv`, `ConormalSobolev.innerConormalDeriv`: coordinate, mixed, and
  conormal differential operators.
* `ConormalSobolev.partialY_weightedConormalDeriv_sub`,
  `ConormalSobolev.partialY_conormalDeriv_sub`,
  `ConormalSobolev.partialZ_innerConormalDeriv_sub`: normal derivative commutator identities.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology

namespace ConormalSobolev

/-! ### 1. Half-plane coordinates and bridges to `TauCeti.PDE` -/

section Coordinates

/-- Embed `(x, y) ∈ ℝ × ℝ` into `EuclideanSpace ℝ (Fin 2)`. -/
def halfPlanePoint (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

theorem halfPlanePoint_def (x y : ℝ) :
    halfPlanePoint x y = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y] := by rfl

@[simp]
theorem halfPlanePoint_apply_zero (x y : ℝ) : halfPlanePoint x y 0 = x := by rfl

@[simp]
theorem halfPlanePoint_apply_one (x y : ℝ) : halfPlanePoint x y 1 = y := by rfl

@[simp]
theorem halfPlanePoint_eta (p : EuclideanSpace ℝ (Fin 2)) :
    halfPlanePoint (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl

theorem halfPlanePoint_eq_halfSpaceSlice (x y : ℝ) :
    halfPlanePoint x y = TauCeti.PDE.halfSpaceSlice 1 y (WithLp.toLp 2 ![x]) := by
  ext i
  fin_cases i
  · change x = TauCeti.PDE.halfSpaceSlice 1 y (WithLp.toLp 2 ![x]) (0 : Fin 1).castSucc
    rw [TauCeti.PDE.halfSpaceSlice_castSucc]
    rfl
  · change y = TauCeti.PDE.halfSpaceSlice 1 y (WithLp.toLp 2 ![x]) (Fin.last 1)
    rw [TauCeti.PDE.halfSpaceSlice_last]

theorem halfPlanePoint_mem_verticalUpperHalfSpace_iff (x y : ℝ) :
    halfPlanePoint x y ∈ TauCeti.PDE.verticalUpperHalfSpace 1 ↔ 0 < y := by
  rw [TauCeti.PDE.mem_verticalUpperHalfSpace_iff]
  rfl

end Coordinates

/-! ### 2. Multi-index combinatorics on `ℕ × ℕ × ℕ` -/

section MultiIndex

/-- Total order `|α| = α₁ + α₂ + α₃` of a 3D multi-index `α = (α₁, α₂, α₃)`. -/
def multiOrder (α : ℕ × ℕ × ℕ) : ℕ := α.1 + α.2.1 + α.2.2

theorem multiOrder_def (α : ℕ × ℕ × ℕ) :
    multiOrder α = α.1 + α.2.1 + α.2.2 := by rfl

@[simp]
theorem multiOrder_zero : multiOrder (0, 0, 0) = 0 := by rfl

/-- Componentwise partial order `β ≤ α` on `ℕ × ℕ × ℕ`. -/
def multiLe (β α : ℕ × ℕ × ℕ) : Prop :=
  β.1 ≤ α.1 ∧ β.2.1 ≤ α.2.1 ∧ β.2.2 ≤ α.2.2

theorem multiLe_iff (β α : ℕ × ℕ × ℕ) :
    multiLe β α ↔ β.1 ≤ α.1 ∧ β.2.1 ≤ α.2.1 ∧ β.2.2 ≤ α.2.2 := by rfl

instance instDecidableRelMultiLe : DecidableRel multiLe :=
  fun β α ↦ inferInstanceAs (Decidable (β.1 ≤ α.1 ∧ β.2.1 ≤ α.2.1 ∧ β.2.2 ≤ α.2.2))

/-- Componentwise addition `α + β` on `ℕ × ℕ × ℕ`. -/
def multiAdd (α β : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (α.1 + β.1, α.2.1 + β.2.1, α.2.2 + β.2.2)

theorem multiAdd_def (α β : ℕ × ℕ × ℕ) :
    multiAdd α β = (α.1 + β.1, α.2.1 + β.2.1, α.2.2 + β.2.2) := by rfl

/-- Componentwise truncated subtraction `α - β` on `ℕ × ℕ × ℕ`. -/
def multiSub (α β : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (α.1 - β.1, α.2.1 - β.2.1, α.2.2 - β.2.2)

theorem multiSub_def (α β : ℕ × ℕ × ℕ) :
    multiSub α β = (α.1 - β.1, α.2.1 - β.2.1, α.2.2 - β.2.2) := by rfl

@[simp]
theorem multiOrder_multiAdd (α β : ℕ × ℕ × ℕ) :
    multiOrder (multiAdd α β) = multiOrder α + multiOrder β := by
  simp only [multiOrder_def, multiAdd_def]
  omega

theorem multiAdd_multiSub_cancel {α β : ℕ × ℕ × ℕ} (h : multiLe β α) :
    multiAdd β (multiSub α β) = α := by
  rcases α with ⟨a₁, a₂, a₃⟩
  rcases β with ⟨b₁, b₂, b₃⟩
  simp only [multiLe_iff] at h
  rcases h with ⟨h₁, h₂, h₃⟩
  simp only [multiAdd_def, multiSub_def]
  ext <;> dsimp only <;> omega

theorem multiSub_multiAdd_cancel_left (β γ : ℕ × ℕ × ℕ) :
    multiSub (multiAdd β γ) β = γ := by
  rcases β with ⟨b₁, b₂, b₃⟩
  rcases γ with ⟨c₁, c₂, c₃⟩
  simp only [multiAdd_def, multiSub_def]
  ext <;> dsimp only <;> omega

theorem multiLe_multiAdd_left (β γ : ℕ × ℕ × ℕ) :
    multiLe β (multiAdd β γ) := by
  simp [multiLe_iff, multiAdd_def]

theorem multiOrder_multiSub {α β : ℕ × ℕ × ℕ} (h : multiLe β α) :
    multiOrder (multiSub α β) = multiOrder α - multiOrder β := by
  rcases α with ⟨a₁, a₂, a₃⟩
  rcases β with ⟨b₁, b₂, b₃⟩
  simp only [multiLe_iff] at h
  rcases h with ⟨h₁, h₂, h₃⟩
  simp only [multiOrder_def, multiSub_def]
  omega

private lemma mem_boxFinset_of_multiOrder_le {α : ℕ × ℕ × ℕ} {m : ℕ}
    (h : multiOrder α ≤ m) :
    α ∈ (Finset.range (m + 1)) ×ˢ ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))) := by
  rw [multiOrder_def] at h
  simp only [Finset.mem_product, Finset.mem_range]
  omega

/-- Finite set of multi-indices `α` with `α₁ ≤ l` and `|α| ≤ m`. -/
def indexFinset (l m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (m + 1)) ×ˢ ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1)))).filter
    (fun α ↦ α.1 ≤ l ∧ multiOrder α ≤ m)

@[simp]
theorem mem_indexFinset_iff {l m : ℕ} {α : ℕ × ℕ × ℕ} :
    α ∈ indexFinset l m ↔ α.1 ≤ l ∧ multiOrder α ≤ m := by
  rw [indexFinset, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_boxFinset_of_multiOrder_le h.2, h⟩⟩

theorem indexFinset_mono {l₁ l₂ m₁ m₂ : ℕ} (hl : l₁ ≤ l₂) (hm : m₁ ≤ m₂) :
    indexFinset l₁ m₁ ⊆ indexFinset l₂ m₂ := by
  intro α hα
  rw [mem_indexFinset_iff] at hα ⊢
  exact ⟨hα.1.trans hl, hα.2.trans hm⟩

@[simp]
theorem indexFinset_zero_zero : indexFinset 0 0 = {(0, 0, 0)} := by
  ext α
  rcases α with ⟨a₁, a₂, a₃⟩
  simp only [mem_indexFinset_iff, multiOrder_def, Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- Finite set of multi-indices `α` of exact total order `|α| = m`. -/
def indexFinsetEq (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (m + 1)) ×ˢ ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1)))).filter
    (fun α ↦ multiOrder α = m)

@[simp]
theorem mem_indexFinsetEq_iff {m : ℕ} {α : ℕ × ℕ × ℕ} :
    α ∈ indexFinsetEq m ↔ multiOrder α = m := by
  rw [indexFinsetEq, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_boxFinset_of_multiOrder_le (le_of_eq h), h⟩⟩

@[simp]
theorem indexFinsetEq_zero : indexFinsetEq 0 = {(0, 0, 0)} := by
  ext α
  rcases α with ⟨a₁, a₂, a₃⟩
  simp only [mem_indexFinsetEq_iff, multiOrder_def, Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- Finite set of parabolic tangential multi-indices `2 * α₁ + α₂ ≤ m` with `α₃ = 0`. -/
def parabolicIndexFinset (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (m + 1)) ×ˢ ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1)))).filter
    (fun α ↦ 2 * α.1 + α.2.1 ≤ m ∧ α.2.2 = 0)

@[simp]
theorem mem_parabolicIndexFinset_iff {m : ℕ} {α : ℕ × ℕ × ℕ} :
    α ∈ parabolicIndexFinset m ↔ 2 * α.1 + α.2.1 ≤ m ∧ α.2.2 = 0 := by
  rw [parabolicIndexFinset, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨mem_boxFinset_of_multiOrder_le ?_, h⟩⟩
  rw [multiOrder_def, h.2]
  omega

theorem parabolicIndexFinset_mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    parabolicIndexFinset m₁ ⊆ parabolicIndexFinset m₂ := by
  intro α hα
  rw [mem_parabolicIndexFinset_iff] at hα ⊢
  exact ⟨hα.1.trans hm, hα.2⟩

/-- Finite multi-index convolution-separation identity (Kukavica–Vicol):
`∑_{|α|=m} ∑_{|β|=j, β ≤ α} x_β y_{α - β} = (∑_{|β|=j} x_β) (∑_{|γ|=m-j} y_γ)`. -/
theorem sum_multiIndex_conv_eq {R : Type*} [NonUnitalNonAssocSemiring R]
    (x y : ℕ × ℕ × ℕ → R) {j m : ℕ} (hj : j ≤ m) :
    ∑ α ∈ indexFinsetEq m,
        ∑ β ∈ (indexFinsetEq j).filter (fun β ↦ multiLe β α), x β * y (multiSub α β) =
      (∑ β ∈ indexFinsetEq j, x β) * (∑ γ ∈ indexFinsetEq (m - j), y γ) := by
  rw [Finset.sum_mul_sum, Finset.sum_sigma', ← Finset.sum_product']
  symm
  refine Finset.sum_nbij'
    (fun p ↦ (⟨multiAdd p.1 p.2, p.1⟩ : Sigma fun _ ↦ ℕ × ℕ × ℕ))
    (fun q ↦ (q.2, multiSub q.1 q.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, mem_indexFinsetEq_iff] at hp
    simp only [Finset.mem_sigma, Finset.mem_filter, mem_indexFinsetEq_iff]
    refine ⟨by rw [multiOrder_multiAdd, hp.1, hp.2]; omega,
      hp.1, multiLe_multiAdd_left p.1 p.2⟩
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_filter, mem_indexFinsetEq_iff] at hq
    simp only [Finset.mem_product, mem_indexFinsetEq_iff]
    exact ⟨hq.2.1, by rw [multiOrder_multiSub hq.2.2, hq.1, hq.2.1]⟩
  · intro p _
    rcases p with ⟨p₁, p₂⟩
    simp [multiSub_multiAdd_cancel_left]
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_filter, mem_indexFinsetEq_iff] at hq
    rcases q with ⟨q₁, q₂⟩
    dsimp only
    rw [multiAdd_multiSub_cancel hq.2.2]
  · intro p _
    dsimp only
    rw [multiSub_multiAdd_cancel_left]

end MultiIndex

/-! ### 3. Smooth conormal weight function -/

section Weight

/-- Smooth cutoff equal to `1` on `(-∞, 1 / 2]` and `0` on `[1, ∞)`. -/
def conormalCutoff (y : ℝ) : ℝ :=
  1 - Real.smoothTransition (2 * y - 1)

theorem conormalCutoff_def (y : ℝ) :
    conormalCutoff y = 1 - Real.smoothTransition (2 * y - 1) := by rfl

theorem contDiff_conormalCutoff : ContDiff ℝ (⊤ : ℕ∞) conormalCutoff :=
  contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem conormalCutoff_of_le_half {y : ℝ} (hy : y ≤ 1 / 2) :
    conormalCutoff y = 1 := by
  have harg : 2 * y - 1 ≤ 0 := by linarith
  rw [conormalCutoff_def, Real.smoothTransition.zero_of_nonpos harg, sub_zero]

theorem conormalCutoff_of_one_le {y : ℝ} (hy : 1 ≤ y) :
    conormalCutoff y = 0 := by
  have harg : 1 ≤ 2 * y - 1 := by linarith
  rw [conormalCutoff_def, Real.smoothTransition.one_of_one_le harg, sub_self]

theorem conormalCutoff_nonneg (y : ℝ) : 0 ≤ conormalCutoff y := by
  have hle : Real.smoothTransition (2 * y - 1) ≤ 1 := Real.smoothTransition.le_one (2 * y - 1)
  rw [conormalCutoff_def]
  linarith

theorem conormalCutoff_le_one (y : ℝ) : conormalCutoff y ≤ 1 := by
  have hnn : 0 ≤ Real.smoothTransition (2 * y - 1) := Real.smoothTransition.nonneg (2 * y - 1)
  rw [conormalCutoff_def]
  linarith

/-- Globally positive smooth shift equal to `1 + y` on `[0, ∞)` and bounded below by `3 / 4`. -/
def smoothPositiveShift (y : ℝ) : ℝ :=
  1 + y * Real.smoothTransition (4 * y + 1)

theorem smoothPositiveShift_def (y : ℝ) :
    smoothPositiveShift y = 1 + y * Real.smoothTransition (4 * y + 1) := by rfl

theorem contDiff_smoothPositiveShift : ContDiff ℝ (⊤ : ℕ∞) smoothPositiveShift :=
  contDiff_const.add
    (contDiff_id.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).add contDiff_const)))

theorem smoothPositiveShift_of_nonneg {y : ℝ} (hy : 0 ≤ y) :
    smoothPositiveShift y = 1 + y := by
  have harg : 1 ≤ 4 * y + 1 := by linarith
  rw [smoothPositiveShift_def, Real.smoothTransition.one_of_one_le harg, mul_one]

theorem three_fourths_le_smoothPositiveShift (y : ℝ) :
    (3 / 4 : ℝ) ≤ smoothPositiveShift y := by
  rw [smoothPositiveShift_def]
  by_cases hy0 : 0 ≤ y
  · rw [Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 4 * y + 1)]
    linarith
  · push Not at hy0
    by_cases hy4 : 4 * y + 1 ≤ 0
    · rw [Real.smoothTransition.zero_of_nonpos hy4]
      norm_num
    · push Not at hy4
      have hle : Real.smoothTransition (4 * y + 1) ≤ 1 :=
        Real.smoothTransition.le_one (4 * y + 1)
      have hmul : y * 1 ≤ y * Real.smoothTransition (4 * y + 1) :=
        mul_le_mul_of_nonpos_left hle hy0.le
      linarith

theorem smoothPositiveShift_pos (y : ℝ) : 0 < smoothPositiveShift y :=
  lt_of_lt_of_le (by norm_num) (three_fourths_le_smoothPositiveShift y)

theorem smoothPositiveShift_ne_zero (y : ℝ) : smoothPositiveShift y ≠ 0 :=
  (smoothPositiveShift_pos y).ne'

/-- Smooth conormal boundary-layer weight `ψ(y)` satisfying `ψ(y) = δ y` for `y ≤ 1 / 2` and
`ψ(y) = δ y / (1 + y)` for `y ≥ 1`. -/
def conormalWeight (δ y : ℝ) : ℝ :=
  δ * (conormalCutoff y * y + (1 - conormalCutoff y) * (y / smoothPositiveShift y))

theorem conormalWeight_def (δ y : ℝ) :
    conormalWeight δ y =
      δ * (conormalCutoff y * y + (1 - conormalCutoff y) * (y / smoothPositiveShift y)) := by rfl

theorem conormalWeight_smul (δ y : ℝ) :
    conormalWeight δ y = δ * conormalWeight 1 y := by
  simp [conormalWeight_def]

@[simp]
theorem conormalWeight_zero_right (δ : ℝ) : conormalWeight δ 0 = 0 := by
  simp [conormalWeight_def]

theorem contDiff_conormalWeight (δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (conormalWeight δ) := by
  unfold conormalWeight
  refine contDiff_const.mul ((contDiff_conormalCutoff.mul contDiff_id).add ?_)
  refine (contDiff_const.sub contDiff_conormalCutoff).mul ?_
  exact contDiff_id.div contDiff_smoothPositiveShift smoothPositiveShift_ne_zero

theorem conormalWeight_of_le_half (δ : ℝ) {y : ℝ} (hy : y ≤ 1 / 2) :
    conormalWeight δ y = δ * y := by
  simp [conormalWeight_def, conormalCutoff_of_le_half hy]

theorem conormalWeight_of_one_le (δ : ℝ) {y : ℝ} (hy : 1 ≤ y) :
    conormalWeight δ y = δ * y / (1 + y) := by
  rw [conormalWeight_def, conormalCutoff_of_one_le hy,
    smoothPositiveShift_of_nonneg (by linarith)]
  ring

theorem conormalWeight_div_le_self {δ y : ℝ} (hδ : 0 ≤ δ) (hy : 0 ≤ y) :
    δ * y / (1 + y) ≤ conormalWeight δ y := by
  rw [conormalWeight_def, smoothPositiveShift_of_nonneg hy]
  have hc0 : 0 ≤ conormalCutoff y := conormalCutoff_nonneg y
  have hc1 : 0 ≤ 1 - conormalCutoff y := sub_nonneg.mpr (conormalCutoff_le_one y)
  have h1y : 0 < 1 + y := by linarith
  have hdiv : y / (1 + y) ≤ y := div_le_self hy (by linarith)
  have hconv : y / (1 + y) ≤ conormalCutoff y * y + (1 - conormalCutoff y) * (y / (1 + y)) := by
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hconv hδ
  simpa [mul_div_assoc'] using hmul

theorem conormalWeight_le_mul {δ y : ℝ} (hδ : 0 ≤ δ) (hy : 0 ≤ y) :
    conormalWeight δ y ≤ δ * y := by
  rw [conormalWeight_def, smoothPositiveShift_of_nonneg hy]
  have hc0 : 0 ≤ conormalCutoff y := conormalCutoff_nonneg y
  have hc1 : 0 ≤ 1 - conormalCutoff y := sub_nonneg.mpr (conormalCutoff_le_one y)
  have hdiv : y / (1 + y) ≤ y := div_le_self hy (by linarith)
  have hconv : conormalCutoff y * y + (1 - conormalCutoff y) * (y / (1 + y)) ≤ y := by
    nlinarith
  exact mul_le_mul_of_nonneg_left hconv hδ

theorem conormalWeight_nonneg {δ y : ℝ} (hδ : 0 ≤ δ) (hy : 0 ≤ y) :
    0 ≤ conormalWeight δ y := by
  refine le_trans ?_ (conormalWeight_div_le_self hδ hy)
  exact div_nonneg (mul_nonneg hδ hy) (by linarith)

theorem conormalWeight_pos {δ y : ℝ} (hδ : 0 < δ) (hy : 0 < y) :
    0 < conormalWeight δ y := by
  refine lt_of_lt_of_le ?_ (conormalWeight_div_le_self hδ.le hy.le)
  exact div_pos (mul_pos hδ hy) (by linarith)

theorem conormalWeight_le_const {δ y : ℝ} (hδ : 0 ≤ δ) (hy : 0 ≤ y) :
    conormalWeight δ y ≤ δ := by
  rw [conormalWeight_def, smoothPositiveShift_of_nonneg hy]
  have hc0 : 0 ≤ conormalCutoff y := conormalCutoff_nonneg y
  have hc1 : 0 ≤ 1 - conormalCutoff y := sub_nonneg.mpr (conormalCutoff_le_one y)
  have h1y : 0 < 1 + y := by linarith
  have hdiv1 : y / (1 + y) ≤ 1 := (div_le_one h1y).mpr (by linarith)
  have hcut : conormalCutoff y * y ≤ conormalCutoff y * 1 := by
    by_cases hy1 : y ≤ 1
    · exact mul_le_mul_of_nonneg_left hy1 hc0
    · push Not at hy1
      rw [conormalCutoff_of_one_le hy1.le]
      simp
  have hconv : conormalCutoff y * y + (1 - conormalCutoff y) * (y / (1 + y)) ≤ 1 := by
    nlinarith
  simpa using mul_le_mul_of_nonneg_left hconv hδ

theorem conormalWeight_div_le_one {δ y : ℝ} (hδ : 0 < δ) (hy : 0 < y) :
    conormalWeight δ y / (δ * y) ≤ 1 :=
  (div_le_one (mul_pos hδ hy)).mpr (conormalWeight_le_mul hδ.le hy.le)

theorem deriv_conormalWeight_bounded (δ : ℝ) :
    ∃ C > 0, ∀ y : ℝ, |deriv (conormalWeight δ) y| ≤ C * |δ| := by
  have hcont : Continuous (fun y ↦ |deriv (conormalWeight 1) y|) :=
    ((contDiff_conormalWeight 1).continuous_deriv (by simp)).abs
  obtain ⟨y₀, _, hy₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hcont.continuousOn
  refine ⟨max 1 (|deriv (conormalWeight 1) y₀|), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun y ↦ ?_⟩
  have hderiv : deriv (conormalWeight δ) y = δ * deriv (conormalWeight 1) y := by
    have hfun : conormalWeight δ = fun z ↦ δ * conormalWeight 1 z :=
      funext (conormalWeight_smul δ)
    rw [hfun]
    exact deriv_const_mul δ ((contDiff_conormalWeight 1).differentiable (by simp) y)
  rw [hderiv, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg δ)
  by_cases hy_half : y < 1 / 2
  · have hev : conormalWeight 1 =ᶠ[𝓝 y] fun z ↦ z := by
      filter_upwards [Iio_mem_nhds hy_half] with z hz
      simpa using conormalWeight_of_le_half 1 hz.le
    rw [hev.deriv_eq, deriv_id'']
    simp
  · push Not at hy_half
    by_cases hy_one : y ≤ 1
    · exact le_trans (hy₀ ⟨by linarith, hy_one⟩) (le_max_right _ _)
    · push Not at hy_one
      have hev : conormalWeight 1 =ᶠ[𝓝 y] fun z ↦ z / (1 + z) := by
        filter_upwards [Ioi_mem_nhds hy_one] with z hz
        simpa using conormalWeight_of_one_le 1 hz.le
      have hd : HasDerivAt (fun z : ℝ ↦ z / (1 + z)) ((1 + y) ^ 2)⁻¹ y := by
        have hnum : HasDerivAt (fun z : ℝ ↦ z) 1 y := hasDerivAt_id y
        have hden : HasDerivAt (fun z : ℝ ↦ 1 + z) 1 y := (hasDerivAt_id y).const_add 1
        have hne : (1 + y) ≠ 0 := by linarith
        convert hnum.div hden hne using 1
        field_simp [hne]
        ring
      rw [hev.deriv_eq, hd.deriv]
      have hpos : 0 < (1 + y) ^ 2 := by positivity
      have hge : (1 : ℝ) ≤ (1 + y) ^ 2 := by nlinarith
      rw [abs_of_pos (inv_pos.mpr hpos)]
      exact le_trans (inv_le_one_of_one_le₀ hge) (le_max_left _ _)

end Weight

/-! ### 4. Coordinate, mixed, and conormal differential operators -/

section Operators

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Time derivative `∂_t u(t, p)` for `u : ℝ → EuclideanSpace ℝ (Fin 2) → F`. -/
def partialT (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : F :=
  deriv (fun s ↦ u s p) t

theorem partialT_def (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) :
    partialT u = fun t p ↦ deriv (fun s ↦ u s p) t := by rfl

theorem partialT_apply (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    partialT u t p = deriv (fun s ↦ u s p) t := by rfl

/-- Tangential spatial partial derivative `∂_x f` on `EuclideanSpace ℝ (Fin 2)`. -/
def partialX (f : EuclideanSpace ℝ (Fin 2) → F) (p : EuclideanSpace ℝ (Fin 2)) : F :=
  PaperLib.Analysis.PDE.partialDeriv (0 : Fin 2) f p

theorem partialX_def (f : EuclideanSpace ℝ (Fin 2) → F) :
    partialX f = PaperLib.Analysis.PDE.partialDeriv (0 : Fin 2) f := by rfl

theorem partialX_apply (f : EuclideanSpace ℝ (Fin 2) → F) (p : EuclideanSpace ℝ (Fin 2)) :
    partialX f p = PaperLib.Analysis.PDE.partialDeriv (0 : Fin 2) f p := by rfl

/-- Normal spatial partial derivative `∂_y f` on `EuclideanSpace ℝ (Fin 2)`. -/
def partialY (f : EuclideanSpace ℝ (Fin 2) → F) (p : EuclideanSpace ℝ (Fin 2)) : F :=
  PaperLib.Analysis.PDE.partialDeriv (1 : Fin 2) f p

theorem partialY_def (f : EuclideanSpace ℝ (Fin 2) → F) :
    partialY f = PaperLib.Analysis.PDE.partialDeriv (1 : Fin 2) f := by rfl

theorem partialY_apply (f : EuclideanSpace ℝ (Fin 2) → F) (p : EuclideanSpace ℝ (Fin 2)) :
    partialY f p = PaperLib.Analysis.PDE.partialDeriv (1 : Fin 2) f p := by rfl

@[simp]
theorem partialT_zero (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    partialT (0 : ℝ → EuclideanSpace ℝ (Fin 2) → F) t p = 0 := by
  simp [partialT_def]

@[simp]
theorem partialX_zero (p : EuclideanSpace ℝ (Fin 2)) :
    partialX (0 : EuclideanSpace ℝ (Fin 2) → F) p = 0 := by
  simp [partialX_def]

@[simp]
theorem partialY_zero (p : EuclideanSpace ℝ (Fin 2)) :
    partialY (0 : EuclideanSpace ℝ (Fin 2) → F) p = 0 := by
  simp [partialY_def]

theorem partialX_add {f g : EuclideanSpace ℝ (Fin 2) → F} {p : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialX (f + g) p = partialX f p + partialX g p := by
  exact PaperLib.Analysis.PDE.partialDeriv_add (0 : Fin 2) hf hg

theorem partialY_add {f g : EuclideanSpace ℝ (Fin 2) → F} {p : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialY (f + g) p = partialY f p + partialY g p := by
  exact PaperLib.Analysis.PDE.partialDeriv_add (1 : Fin 2) hf hg

theorem partialX_smul (c : ℝ) {f : EuclideanSpace ℝ (Fin 2) → F} {p : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f p) :
    partialX (fun q ↦ c • f q) p = c • partialX f p := by
  exact PaperLib.Analysis.PDE.partialDeriv_const_smul (0 : Fin 2) c hf

theorem partialY_smul (c : ℝ) {f : EuclideanSpace ℝ (Fin 2) → F} {p : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f p) :
    partialY (fun q ↦ c • f q) p = c • partialY f p := by
  exact PaperLib.Analysis.PDE.partialDeriv_const_smul (1 : Fin 2) c hf

/-- Unweighted mixed partial derivative `∂_x^{α₂} ∂_y^{α₃} ∂_t^{α₁} u(t, p)`. -/
def mixedPartialDeriv (α : ℕ × ℕ × ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F)
    (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : F :=
  (partialX^[α.2.1] (partialY^[α.2.2] (fun q ↦ iteratedDeriv α.1 (fun s ↦ u s q) t))) p

theorem mixedPartialDeriv_def (α : ℕ × ℕ × ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F)
    (t : ℝ) :
    mixedPartialDeriv α u t =
      partialX^[α.2.1] (partialY^[α.2.2] (fun q ↦ iteratedDeriv α.1 (fun s ↦ u s q) t)) := by
  rfl

@[simp]
theorem mixedPartialDeriv_zero_idx (u : ℝ → EuclideanSpace ℝ (Fin 2) → F)
    (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    mixedPartialDeriv (0, 0, 0) u t p = u t p := by rfl

@[simp]
theorem mixedPartialDeriv_zero (α : ℕ × ℕ × ℕ) (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    mixedPartialDeriv α (0 : ℝ → EuclideanSpace ℝ (Fin 2) → F) t p = 0 := by
  have h1 : (fun q : EuclideanSpace ℝ (Fin 2) ↦
      iteratedDeriv α.1 (fun s : ℝ ↦ (0 : ℝ → EuclideanSpace ℝ (Fin 2) → F) s q) t) = 0 := by
    ext q; simp
  have h2 : ∀ k : ℕ, partialY^[k] (0 : EuclideanSpace ℝ (Fin 2) → F) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; ext q; simp
  have h3 : ∀ k : ℕ, partialX^[k] (0 : EuclideanSpace ℝ (Fin 2) → F) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; ext q; simp
  rw [mixedPartialDeriv, h1, h2, h3]
  rfl

theorem mixedPartialDeriv_partialX_succ (α : ℕ × ℕ × ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    partialX (mixedPartialDeriv α u t) p =
      mixedPartialDeriv (α.1, α.2.1 + 1, α.2.2) u t p := by
  rw [mixedPartialDeriv_def, mixedPartialDeriv, Function.iterate_succ_apply']

/-- General weighted conormal derivative `w(y)^{α₃} ∂_x^{α₂} ∂_y^{α₃} ∂_t^{α₁} u(t, p)`. -/
def weightedConormalDeriv (w : ℝ → ℝ) (α : ℕ × ℕ × ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : F :=
  (w (p 1)) ^ α.2.2 • mixedPartialDeriv α u t p

theorem weightedConormalDeriv_def (w : ℝ → ℝ) (α : ℕ × ℕ × ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    weightedConormalDeriv w α u t p = (w (p 1)) ^ α.2.2 • mixedPartialDeriv α u t p := by rfl

theorem weightedConormalDeriv_zero_idx (w : ℝ → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F)
    (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    weightedConormalDeriv w (0, 0, 0) u t p = u t p := by
  simp [weightedConormalDeriv_def]

@[simp]
theorem weightedConormalDeriv_alpha3_zero (w : ℝ → ℝ) (α₁ α₂ : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    weightedConormalDeriv w (α₁, α₂, 0) u t p = mixedPartialDeriv (α₁, α₂, 0) u t p := by
  simp [weightedConormalDeriv_def]

@[simp]
theorem weightedConormalDeriv_zero (w : ℝ → ℝ) (α : ℕ × ℕ × ℕ) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    weightedConormalDeriv w α (0 : ℝ → EuclideanSpace ℝ (Fin 2) → F) t p = 0 := by
  simp [weightedConormalDeriv_def]

/-- Half-plane conormal derivative `∂^α u = ψ(y)^{α₃} ∂_x^{α₂} ∂_y^{α₃} ∂_t^{α₁} u`
for the smooth cutoff weight `ψ = conormalWeight δ`. -/
def conormalDeriv (δ : ℝ) (α : ℕ × ℕ × ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F)
    (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : F :=
  weightedConormalDeriv (conormalWeight δ) α u t p

theorem conormalDeriv_def (δ : ℝ) (α : ℕ × ℕ × ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    conormalDeriv δ α u t p =
      (conormalWeight δ (p 1)) ^ α.2.2 • mixedPartialDeriv α u t p := by rfl

theorem conormalDeriv_zero_idx (δ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F)
    (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    conormalDeriv δ (0, 0, 0) u t p = u t p := by
  exact weightedConormalDeriv_zero_idx (conormalWeight δ) u t p

@[simp]
theorem conormalDeriv_alpha3_zero (δ : ℝ) (α₁ α₂ : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    conormalDeriv δ (α₁, α₂, 0) u t p = mixedPartialDeriv (α₁, α₂, 0) u t p := by
  exact weightedConormalDeriv_alpha3_zero (conormalWeight δ) α₁ α₂ u t p

@[simp]
theorem conormalDeriv_zero (δ : ℝ) (α : ℕ × ℕ × ℕ) (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    conormalDeriv δ α (0 : ℝ → EuclideanSpace ℝ (Fin 2) → F) t p = 0 := by
  exact weightedConormalDeriv_zero (conormalWeight δ) α t p

/-- Inner boundary-layer conormal derivative
`\widehat{∂}^α u = (δ z)^{α₃} ∂_x^{α₂} ∂_z^{α₃} ∂_t^{α₁} u` with `z = p 1`. -/
def innerConormalDeriv (δ : ℝ) (α : ℕ × ℕ × ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F)
    (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : F :=
  weightedConormalDeriv (fun z ↦ δ * z) α u t p

theorem innerConormalDeriv_def (δ : ℝ) (α : ℕ × ℕ × ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    innerConormalDeriv δ α u t p =
      (δ * p 1) ^ α.2.2 • mixedPartialDeriv α u t p := by rfl

theorem innerConormalDeriv_zero_idx (δ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F)
    (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    innerConormalDeriv δ (0, 0, 0) u t p = u t p := by
  exact weightedConormalDeriv_zero_idx (fun z ↦ δ * z) u t p

@[simp]
theorem innerConormalDeriv_alpha3_zero (δ : ℝ) (α₁ α₂ : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    innerConormalDeriv δ (α₁, α₂, 0) u t p = mixedPartialDeriv (α₁, α₂, 0) u t p := by
  exact weightedConormalDeriv_alpha3_zero (fun z ↦ δ * z) α₁ α₂ u t p

@[simp]
theorem innerConormalDeriv_zero (δ : ℝ) (α : ℕ × ℕ × ℕ) (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    innerConormalDeriv δ α (0 : ℝ → EuclideanSpace ℝ (Fin 2) → F) t p = 0 := by
  exact weightedConormalDeriv_zero (fun z ↦ δ * z) α t p

end Operators

/-! ### 5. Regularity and normal-derivative commutator identities -/

section Commutator

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma contDiffOn_slice_of_prod {n : WithTop ℕ∞}
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {V : ℝ × EuclideanSpace ℝ (Fin 2) → F} (hV : ContDiffOn ℝ n V (I ×ˢ Ω))
    {t : ℝ} (ht : t ∈ I) :
    ContDiffOn ℝ n (fun q ↦ V (t, q)) Ω := by
  have hmap : ContDiffOn ℝ n (fun q : EuclideanSpace ℝ (Fin 2) ↦ (t, q)) Ω :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  exact hV.comp hmap (fun q hq ↦ ⟨ht, hq⟩)

private lemma deriv_fst_eq_fderiv_prod {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hI : IsOpen I) (hΩ : IsOpen Ω)
    {V : ℝ × EuclideanSpace ℝ (Fin 2) → F}
    (hV : ContDiffOn ℝ 1 V (I ×ˢ Ω)) {t : ℝ} (ht : t ∈ I)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Ω) :
    deriv (fun s ↦ V (s, p)) t = fderiv ℝ V (t, p) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) := by
  have hdiff : DifferentiableAt ℝ V (t, p) :=
    (hV.contDiffAt ((hI.prod hΩ).mem_nhds ⟨ht, hp⟩)).differentiableAt (by simp)
  have hpath : HasDerivAt (fun s : ℝ ↦ (s, p)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t p)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt t hpath).deriv

private lemma partialDeriv_snd_eq_fderiv_prod {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hI : IsOpen I) (hΩ : IsOpen Ω)
    {V : ℝ × EuclideanSpace ℝ (Fin 2) → F}
    (hV : ContDiffOn ℝ 1 V (I ×ˢ Ω)) {t : ℝ} (ht : t ∈ I)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Ω) (i : Fin 2) :
    PaperLib.Analysis.PDE.partialDeriv i (fun q ↦ V (t, q)) p =
      fderiv ℝ V (t, p) ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)) := by
  have hdiff : DifferentiableAt ℝ V (t, p) :=
    (hV.contDiffAt ((hI.prod hΩ).mem_nhds ⟨ht, hp⟩)).differentiableAt (by simp)
  have hpath : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ (t, q))
      (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) p :=
    (hasFDerivAt_const t p).prodMk (hasFDerivAt_id p)
  have hc := hdiff.hasFDerivAt.comp p hpath
  rw [PaperLib.Analysis.PDE.partialDeriv_apply,
    show (fun q ↦ V (t, q)) = V ∘ fun q ↦ (t, q) from rfl,
    hc.fderiv, ContinuousLinearMap.comp_apply]
  rfl

private lemma contDiffOn_iteratedDeriv_fst {k : ℕ} {n : WithTop ℕ∞}
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hI : IsOpen I) (hΩ : IsOpen Ω)
    {V : ℝ × EuclideanSpace ℝ (Fin 2) → F}
    (hV : ContDiffOn ℝ n V (I ×ˢ Ω)) :
    ∀ {m : WithTop ℕ∞}, m + (k : WithTop ℕ∞) ≤ n →
      ContDiffOn ℝ m (fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        iteratedDeriv k (fun s ↦ V (s, z.2)) z.1) (I ×ˢ Ω) := by
  induction k with
  | zero =>
    intro m hm
    simpa [iteratedDeriv_zero] using hV.of_le hm
  | succ k ih =>
    intro m hm
    have hm1 : m + 1 + (k : WithTop ℕ∞) ≤ n := by
      simpa [Nat.cast_add, add_assoc, add_comm (1 : WithTop ℕ∞)] using hm
    have ihk : ContDiffOn ℝ (m + 1) (fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        iteratedDeriv k (fun s ↦ V (s, z.2)) z.1) (I ×ˢ Ω) := ih hm1
    let ev : ((ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] F) →L[ℝ] F :=
      ContinuousLinearMap.apply ℝ F ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))
    have hfderiv : ContDiffOn ℝ m (fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (fun w : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          iteratedDeriv k (fun s ↦ V (s, w.2)) w.1) z
          ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))) (I ×ˢ Ω) :=
      ev.contDiff.comp_contDiffOn
        ((ihk.fderivWithin (hI.prod hΩ).uniqueDiffOn le_rfl).congr
          (fun z hz ↦ by rw [fderivWithin_of_isOpen (hI.prod hΩ) hz]))
    refine hfderiv.congr (fun z hz ↦ ?_)
    rw [iteratedDeriv_succ]
    exact deriv_fst_eq_fderiv_prod hI hΩ (ihk.of_le (by simp)) hz.1 hz.2

private lemma contDiffOn_iterate_partialDeriv {k m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {g : EuclideanSpace ℝ (Fin 2) → F} (i : Fin 2)
    (hg : ContDiffOn ℝ ((m + k : ℕ) : WithTop ℕ∞) g Ω) :
    ContDiffOn ℝ (m : WithTop ℕ∞) ((PaperLib.Analysis.PDE.partialDeriv i)^[k] g) Ω := by
  induction k generalizing m with
  | zero => simpa using hg
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hg' : ContDiffOn ℝ (((m + 1) + k : ℕ) : WithTop ℕ∞) g Ω := by
      simpa [add_assoc, add_comm 1 k] using hg
    have hih : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞)
        ((PaperLib.Analysis.PDE.partialDeriv i)^[k] g) Ω := ih hg'
    refine PaperLib.Analysis.PDE.ContDiffOn.partialDeriv hih hΩ ?_ i
    push_cast
    exact le_rfl

private lemma partialDeriv_deriv_comm {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hI : IsOpen I) (hΩ : IsOpen Ω)
    {V : ℝ × EuclideanSpace ℝ (Fin 2) → F}
    (hV : ContDiffOn ℝ 2 V (I ×ˢ Ω))
    {t : ℝ} (ht : t ∈ I) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Ω) (i : Fin 2) :
    PaperLib.Analysis.PDE.partialDeriv i (fun q ↦ deriv (fun s ↦ V (s, q)) t) p =
      deriv (fun s ↦ PaperLib.Analysis.PDE.partialDeriv i (fun q ↦ V (s, q)) p) t := by
  let dT : ℝ × EuclideanSpace ℝ (Fin 2) := ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))
  let dS : ℝ × EuclideanSpace ℝ (Fin 2) := ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))
  have hV_at : ContDiffAt ℝ 2 V (t, p) := hV.contDiffAt ((hI.prod hΩ).mem_nhds ⟨ht, hp⟩)
  have hV1 : ContDiffOn ℝ 1 V (I ×ˢ Ω) := hV.of_le (by norm_num)
  have hfd_at : DifferentiableAt ℝ (fderiv ℝ V) (t, p) :=
    (hV_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h_lhs : PaperLib.Analysis.PDE.partialDeriv i (fun q ↦ deriv (fun s ↦ V (s, q)) t) p =
      fderiv ℝ (fderiv ℝ V) (t, p) dS dT := by
    have hev : (fun q ↦ deriv (fun s ↦ V (s, q)) t) =ᶠ[𝓝 p]
        fun q ↦ fderiv ℝ V (t, q) dT := by
      filter_upwards [hΩ.mem_nhds hp] with q hq
      exact deriv_fst_eq_fderiv_prod hI hΩ hV1 ht hq
    rw [PaperLib.Analysis.PDE.partialDeriv_congr_nhds i hev]
    have hpath : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ (t, q))
        (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) p :=
      (hasFDerivAt_const t p).prodMk (hasFDerivAt_id p)
    have hcomp := hfd_at.hasFDerivAt.comp p hpath
    have hclm := (ContinuousLinearMap.apply ℝ F dT).hasFDerivAt.comp p hcomp
    rw [PaperLib.Analysis.PDE.partialDeriv_apply,
      show (fun q ↦ fderiv ℝ V (t, q) dT) =
        ((ContinuousLinearMap.apply ℝ F dT) ∘
          ((fderiv ℝ V) ∘ fun q ↦ (t, q))) from rfl,
      hclm.fderiv]
    rfl
  have h_rhs : deriv (fun s ↦ PaperLib.Analysis.PDE.partialDeriv i (fun q ↦ V (s, q)) p) t =
      fderiv ℝ (fderiv ℝ V) (t, p) dT dS := by
    have hev : (fun s ↦ PaperLib.Analysis.PDE.partialDeriv i (fun q ↦ V (s, q)) p) =ᶠ[𝓝 t]
        fun s ↦ fderiv ℝ V (s, p) dS := by
      filter_upwards [hI.mem_nhds ht] with s hs
      exact partialDeriv_snd_eq_fderiv_prod hI hΩ hV1 hs hp i
    rw [hev.deriv_eq]
    have hpath : HasDerivAt (fun s : ℝ ↦ (s, p)) dT t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t p)
    have hcomp : HasDerivAt (fun s : ℝ ↦ fderiv ℝ V (s, p))
        (fderiv ℝ (fderiv ℝ V) (t, p) dT) t :=
      hfd_at.hasFDerivAt.comp_hasDerivAt t hpath
    have hclm : HasDerivAt (fun s ↦ fderiv ℝ V (s, p) dS)
        (fderiv ℝ (fderiv ℝ V) (t, p) dT dS) t :=
      (ContinuousLinearMap.apply ℝ F dS).hasFDerivAt.comp_hasDerivAt t hcomp
    exact hclm.deriv
  rw [h_lhs, h_rhs, (hV_at.isSymmSndFDerivAt (by simp)).eq]

private lemma partialY_iteratedDeriv_comm {k : ℕ}
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hI : IsOpen I) (hΩ : IsOpen Ω)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → F}
    (hu : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry u) (I ×ˢ Ω)) :
    ∀ {t : ℝ}, t ∈ I → ∀ {p : EuclideanSpace ℝ (Fin 2)}, p ∈ Ω →
      partialY (fun q ↦ iteratedDeriv k (fun s ↦ u s q) t) p =
        iteratedDeriv k (fun s ↦ partialY (u s) p) t := by
  induction k with
  | zero =>
    intro t _ p _
    simp [iteratedDeriv_zero]
  | succ k ih =>
    intro t ht p hp
    have hu_k : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry u) (I ×ˢ Ω) :=
      hu.of_le (by exact_mod_cast Nat.le_succ (k + 1))
    have hV : ContDiffOn ℝ 2 (fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        iteratedDeriv k (fun s ↦ Function.uncurry u (s, z.2)) z.1) (I ×ˢ Ω) := by
      refine contDiffOn_iteratedDeriv_fst hI hΩ hu ?_
      rw [show (2 : WithTop ℕ∞) + (k : WithTop ℕ∞) = ((k + 2 : ℕ) : WithTop ℕ∞) by
        push_cast; ring]
    have hev_t : (fun s ↦ iteratedDeriv k (fun r ↦ partialY (u r) p) s) =ᶠ[𝓝 t]
        fun s ↦ partialY (fun q ↦ iteratedDeriv k (fun r ↦ u r q) s) p := by
      filter_upwards [hI.mem_nhds ht] with s hs
      exact (ih hu_k hs hp).symm
    calc
      partialY (fun q ↦ iteratedDeriv (k + 1) (fun s ↦ u s q) t) p
          = partialY (fun q ↦ deriv (fun s ↦ iteratedDeriv k (fun r ↦ u r q) s) t) p := by
              simp only [iteratedDeriv_succ]
      _ = deriv (fun s ↦ partialY (fun q ↦ iteratedDeriv k (fun r ↦ u r q) s) p) t :=
            partialDeriv_deriv_comm hI hΩ hV ht hp (1 : Fin 2)
      _ = deriv (fun s ↦ iteratedDeriv k (fun r ↦ partialY (u r) p) s) t :=
            hev_t.deriv_eq.symm
      _ = iteratedDeriv (k + 1) (fun s ↦ partialY (u s) p) t := by
            simp only [iteratedDeriv_succ]

private lemma iterate_partialX_congr_nhds {k : ℕ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin 2) → F} {p : EuclideanSpace ℝ (Fin 2)}
    (h : g₁ =ᶠ[𝓝 p] g₂) :
    partialX^[k] g₁ p = partialX^[k] g₂ p := by
  induction k generalizing p with
  | zero => exact h.eq_of_nhds
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine PaperLib.Analysis.PDE.partialDeriv_congr_nhds (0 : Fin 2) ?_
    filter_upwards [eventually_eventually_nhds.mpr h] with q hq
    exact ih hq

private lemma iterate_partialY_congr_nhds {k : ℕ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin 2) → F} {p : EuclideanSpace ℝ (Fin 2)}
    (h : g₁ =ᶠ[𝓝 p] g₂) :
    partialY^[k] g₁ p = partialY^[k] g₂ p := by
  induction k generalizing p with
  | zero => exact h.eq_of_nhds
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine PaperLib.Analysis.PDE.partialDeriv_congr_nhds (1 : Fin 2) ?_
    filter_upwards [eventually_eventually_nhds.mpr h] with q hq
    exact ih hq

private lemma partialY_iterate_partialX_comm {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {g : EuclideanSpace ℝ (Fin 2) → F}
    (hg : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g Ω)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Ω) :
    partialY (partialX^[k] g) p = partialX^[k] (partialY g) p := by
  induction k generalizing g p with
  | zero => rfl
  | succ k ih =>
    have hg1 : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (partialX g) Ω := by
      refine PaperLib.Analysis.PDE.ContDiffOn.partialDeriv hg hΩ ?_ (0 : Fin 2)
      push_cast
      exact le_rfl
    have hg2 : ContDiffOn ℝ 2 g Ω :=
      hg.of_le (by exact_mod_cast (by omega : 2 ≤ k + 1 + 1))
    have hcomm : partialY (partialX g) =ᶠ[𝓝 p] partialX (partialY g) := by
      filter_upwards [hΩ.mem_nhds hp] with q hq
      exact PaperLib.Analysis.PDE.partialDeriv_comm (hg2.contDiffAt (hΩ.mem_nhds hq)) 1 0
    calc
      partialY (partialX^[k + 1] g) p
          = partialY (partialX^[k] (partialX g)) p := by rw [Function.iterate_succ_apply]
      _ = partialX^[k] (partialY (partialX g)) p := ih hg1 hp
      _ = partialX^[k] (partialX (partialY g)) p := iterate_partialX_congr_nhds hcomm
      _ = partialX^[k + 1] (partialY g) p := by rw [Function.iterate_succ_apply]

private lemma partialY_mixedPartialDeriv {α : ℕ × ℕ × ℕ}
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hI : IsOpen I) (hΩ : IsOpen Ω)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → F}
    (hu : ContDiffOn ℝ ((multiOrder α + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry u) (I ×ˢ Ω))
    {t : ℝ} (ht : t ∈ I) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Ω) :
    partialY (mixedPartialDeriv α u t) p =
      mixedPartialDeriv α (fun s ↦ partialY (u s)) t p := by
  have hu_t : ContDiffOn ℝ ((α.2.1 + α.2.2 + 1 : ℕ) : WithTop ℕ∞)
      (fun q ↦ iteratedDeriv α.1 (fun s ↦ u s q) t) Ω := by
    have h1 := contDiffOn_iteratedDeriv_fst hI hΩ hu (m := ((α.2.1 + α.2.2 + 1 : ℕ) : WithTop ℕ∞))
      (by
        rw [multiOrder_def]
        exact_mod_cast (by omega : α.2.1 + α.2.2 + 1 + α.1 ≤ α.1 + α.2.1 + α.2.2 + 1))
    simpa [Function.uncurry] using contDiffOn_slice_of_prod h1 ht
  have hg : ContDiffOn ℝ ((α.2.1 + 1 : ℕ) : WithTop ℕ∞)
      (partialY^[α.2.2] (fun q ↦ iteratedDeriv α.1 (fun s ↦ u s q) t)) Ω := by
    refine contDiffOn_iterate_partialDeriv (k := α.2.2) (m := α.2.1 + 1) hΩ (1 : Fin 2) ?_
    rwa [show ((α.2.1 + 1) + α.2.2 : ℕ) = α.2.1 + α.2.2 + 1 by omega]
  have hu_a1 : ContDiffOn ℝ ((α.1 + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry u) (I ×ˢ Ω) :=
    hu.of_le (by
      rw [multiOrder_def]
      exact_mod_cast (by omega : α.1 + 1 ≤ α.1 + α.2.1 + α.2.2 + 1))
  have hcomm_t : partialY (fun q ↦ iteratedDeriv α.1 (fun s ↦ u s q) t) =ᶠ[𝓝 p]
      fun q ↦ iteratedDeriv α.1 (fun s ↦ partialY (u s) q) t := by
    filter_upwards [hΩ.mem_nhds hp] with q hq
    exact partialY_iteratedDeriv_comm hI hΩ hu_a1 ht hq
  calc
    partialY (mixedPartialDeriv α u t) p
        = partialY (partialX^[α.2.1]
            (partialY^[α.2.2] (fun q ↦ iteratedDeriv α.1 (fun s ↦ u s q) t))) p := rfl
    _ = partialX^[α.2.1] (partialY
          (partialY^[α.2.2] (fun q ↦ iteratedDeriv α.1 (fun s ↦ u s q) t))) p :=
          partialY_iterate_partialX_comm hΩ hg hp
    _ = partialX^[α.2.1] (partialY^[α.2.2]
          (partialY (fun q ↦ iteratedDeriv α.1 (fun s ↦ u s q) t))) p := by
          rw [← Function.iterate_succ_apply' partialY α.2.2, Function.iterate_succ_apply]
    _ = partialX^[α.2.1] (partialY^[α.2.2]
          (fun q ↦ iteratedDeriv α.1 (fun s ↦ partialY (u s) q) t)) p :=
          iterate_partialX_congr_nhds (by
            filter_upwards [eventually_eventually_nhds.mpr hcomm_t] with q hq
            exact iterate_partialY_congr_nhds hq)
    _ = mixedPartialDeriv α (fun s ↦ partialY (u s)) t p := rfl

private lemma mixedPartialDeriv_succ_alpha3 {α₁ α₂ k : ℕ}
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hI : IsOpen I) (hΩ : IsOpen Ω)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → F}
    (hu : ContDiffOn ℝ ((multiOrder (α₁, α₂, k + 1) + 1 : ℕ) : WithTop ℕ∞)
      (Function.uncurry u) (I ×ˢ Ω))
    {t : ℝ} (ht : t ∈ I) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Ω) :
    mixedPartialDeriv (α₁, α₂, k + 1) u t p =
      mixedPartialDeriv (α₁, α₂, k) (fun s ↦ partialY (u s)) t p := by
  have hu_a1 : ContDiffOn ℝ ((α₁ + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry u) (I ×ˢ Ω) :=
    hu.of_le (by
      rw [multiOrder_def]
      exact_mod_cast (by omega : α₁ + 1 ≤ α₁ + α₂ + (k + 1) + 1))
  have hcomm_t : partialY (fun q ↦ iteratedDeriv α₁ (fun s ↦ u s q) t) =ᶠ[𝓝 p]
      fun q ↦ iteratedDeriv α₁ (fun s ↦ partialY (u s) q) t := by
    filter_upwards [hΩ.mem_nhds hp] with q hq
    exact partialY_iteratedDeriv_comm hI hΩ hu_a1 ht hq
  rw [mixedPartialDeriv, mixedPartialDeriv]
  dsimp only
  rw [Function.iterate_succ_apply]
  exact iterate_partialX_congr_nhds (by
    filter_upwards [eventually_eventually_nhds.mpr hcomm_t] with q hq
    exact iterate_partialY_congr_nhds hq)

private lemma differentiableAt_mixedPartialDeriv {α : ℕ × ℕ × ℕ}
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hI : IsOpen I) (hΩ : IsOpen Ω)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → F}
    (hu : ContDiffOn ℝ ((multiOrder α + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry u) (I ×ˢ Ω))
    {t : ℝ} (ht : t ∈ I) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Ω) :
    DifferentiableAt ℝ (mixedPartialDeriv α u t) p := by
  have hu_t : ContDiffOn ℝ ((α.2.1 + α.2.2 + 1 : ℕ) : WithTop ℕ∞)
      (fun q ↦ iteratedDeriv α.1 (fun s ↦ u s q) t) Ω := by
    have h1 := contDiffOn_iteratedDeriv_fst hI hΩ hu (m := ((α.2.1 + α.2.2 + 1 : ℕ) : WithTop ℕ∞))
      (by
        rw [multiOrder_def]
        exact_mod_cast (by omega : α.2.1 + α.2.2 + 1 + α.1 ≤ α.1 + α.2.1 + α.2.2 + 1))
    simpa [Function.uncurry] using contDiffOn_slice_of_prod h1 ht
  have hg : ContDiffOn ℝ ((α.2.1 + 1 : ℕ) : WithTop ℕ∞)
      (partialY^[α.2.2] (fun q ↦ iteratedDeriv α.1 (fun s ↦ u s q) t)) Ω := by
    refine contDiffOn_iterate_partialDeriv (k := α.2.2) (m := α.2.1 + 1) hΩ (1 : Fin 2) ?_
    rwa [show ((α.2.1 + 1) + α.2.2 : ℕ) = α.2.1 + α.2.2 + 1 by omega]
  have hm : ContDiffOn ℝ 1 (mixedPartialDeriv α u t) Ω := by
    refine contDiffOn_iterate_partialDeriv (k := α.2.1) (m := 1) hΩ (0 : Fin 2) ?_
    rwa [show (1 + α.2.1 : ℕ) = α.2.1 + 1 by omega]
  exact (hm.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)

private lemma partialY_comp_weight_pow {w : ℝ → ℝ} {y₀ : ℝ}
    (hw : DifferentiableAt ℝ w y₀) (k : ℕ) {p : EuclideanSpace ℝ (Fin 2)} (hp : p 1 = y₀) :
    DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ (w (q 1)) ^ k) p ∧
      partialY (fun q : EuclideanSpace ℝ (Fin 2) ↦ (w (q 1)) ^ k) p =
        (k : ℝ) * (w (p 1)) ^ (k - 1) * deriv w (p 1) := by
  subst hp
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hd_pow : HasDerivAt (fun y : ℝ ↦ (w y) ^ k)
      ((k : ℝ) * (w (p 1)) ^ (k - 1) * deriv w (p 1)) (p 1) :=
    hw.hasDerivAt.pow k
  have hf_pow := hd_pow.hasFDerivAt.comp p L.hasFDerivAt
  refine ⟨hf_pow.differentiableAt, ?_⟩
  rw [partialY_apply, PaperLib.Analysis.PDE.partialDeriv_apply,
    show (fun q : EuclideanSpace ℝ (Fin 2) ↦ (w (q 1)) ^ k) =
      (fun y : ℝ ↦ (w y) ^ k) ∘ L from rfl,
    hf_pow.fderiv, ContinuousLinearMap.comp_apply]
  have hL : L (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 1 := by simp [L]
  rw [hL, ContinuousLinearMap.toSpanSingleton_apply, one_smul]

/-- Normal derivative commutator identity for a general weighted conormal derivative:
`∂_y (∂_w^α u(t, ·))(p) - ∂_w^α (∂_y u)(t, p) = α₃ w'(p₂) ∂_w^{α - (0,0,1)} (∂_y u)(t, p)`. -/
theorem partialY_weightedConormalDeriv_sub {w : ℝ → ℝ} {α : ℕ × ℕ × ℕ}
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hI : IsOpen I) (hΩ : IsOpen Ω)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → F}
    (hu : ContDiffOn ℝ ((multiOrder α + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry u) (I ×ˢ Ω))
    {t : ℝ} (ht : t ∈ I) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Ω)
    (hw : DifferentiableAt ℝ w (p 1)) :
    partialY (weightedConormalDeriv w α u t) p -
        weightedConormalDeriv w α (fun s ↦ partialY (u s)) t p =
      ((α.2.2 : ℝ) * deriv w (p 1)) •
        weightedConormalDeriv w (multiSub α (0, 0, 1)) (fun s ↦ partialY (u s)) t p := by
  have hdiff_m : DifferentiableAt ℝ (mixedPartialDeriv α u t) p :=
    differentiableAt_mixedPartialDeriv hI hΩ hu ht hp
  have ⟨hdiff_w, hpar_w⟩ := partialY_comp_weight_pow hw α.2.2 rfl
  have hprod : partialY (weightedConormalDeriv w α u t) p =
      partialY (fun q ↦ (w (q 1)) ^ α.2.2) p • mixedPartialDeriv α u t p +
        (w (p 1)) ^ α.2.2 • partialY (mixedPartialDeriv α u t) p :=
    PaperLib.Analysis.PDE.partialDeriv_fun_smul (1 : Fin 2) hdiff_w hdiff_m
  rw [hprod, hpar_w, partialY_mixedPartialDeriv hI hΩ hu ht hp, weightedConormalDeriv_def,
    add_sub_cancel_right]
  rcases α with ⟨α₁, α₂, α₃⟩
  cases α₃ with
  | zero => simp
  | succ k =>
    have hm : mixedPartialDeriv (α₁, α₂, k + 1) u t p =
        mixedPartialDeriv (α₁, α₂, k) (fun s ↦ partialY (u s)) t p :=
      mixedPartialDeriv_succ_alpha3 hI hΩ hu ht hp
    rw [hm]
    simp only [multiSub_def, Nat.sub_zero, Nat.add_sub_cancel, weightedConormalDeriv_def]
    rw [smul_smul]
    congr 1
    ring

/-- Normal derivative commutator identity for the half-plane conormal derivative `conormalDeriv δ`:
`∂_y (∂^α u(t, ·))(p) - ∂^α (∂_y u)(t, p) = α₃ ψ_δ'(p₂) ∂^{α - (0,0,1)} (∂_y u)(t, p)`. -/
theorem partialY_conormalDeriv_sub {δ : ℝ} {α : ℕ × ℕ × ℕ}
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hI : IsOpen I) (hΩ : IsOpen Ω)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → F}
    (hu : ContDiffOn ℝ ((multiOrder α + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry u) (I ×ˢ Ω))
    {t : ℝ} (ht : t ∈ I) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Ω) :
    partialY (conormalDeriv δ α u t) p -
        conormalDeriv δ α (fun s ↦ partialY (u s)) t p =
      ((α.2.2 : ℝ) * deriv (conormalWeight δ) (p 1)) •
        conormalDeriv δ (multiSub α (0, 0, 1)) (fun s ↦ partialY (u s)) t p :=
  partialY_weightedConormalDeriv_sub hI hΩ hu ht hp
    ((contDiff_conormalWeight δ).differentiable (by simp) (p 1))

/-- Normal derivative commutator identity for the inner boundary-layer derivative
`innerConormalDeriv δ`:
`∂_z (\widehat{∂}^α u(t, ·))(p) - \widehat{∂}^α (∂_z u)(t, p) =
  α₃ δ \widehat{∂}^{α - (0,0,1)} (∂_z u)(t, p)`. -/
theorem partialZ_innerConormalDeriv_sub {δ : ℝ} {α : ℕ × ℕ × ℕ}
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hI : IsOpen I) (hΩ : IsOpen Ω)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → F}
    (hu : ContDiffOn ℝ ((multiOrder α + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry u) (I ×ˢ Ω))
    {t : ℝ} (ht : t ∈ I) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Ω) :
    partialY (innerConormalDeriv δ α u t) p -
        innerConormalDeriv δ α (fun s ↦ partialY (u s)) t p =
      ((α.2.2 : ℝ) * δ) •
        innerConormalDeriv δ (multiSub α (0, 0, 1)) (fun s ↦ partialY (u s)) t p := by
  have hw : DifferentiableAt ℝ (fun z : ℝ ↦ δ * z) (p 1) :=
    differentiableAt_id.const_mul δ
  have hcomm := partialY_weightedConormalDeriv_sub (w := fun z : ℝ ↦ δ * z) hI hΩ hu ht hp hw
  have hderiv : deriv (fun z : ℝ ↦ δ * z) (p 1) = δ := by simp
  rw [hderiv] at hcomm
  change partialY (weightedConormalDeriv (fun z ↦ δ * z) α u t) p -
      weightedConormalDeriv (fun z ↦ δ * z) α (fun s ↦ partialY (u s)) t p =
    ((α.2.2 : ℝ) * δ) •
      weightedConormalDeriv (fun z ↦ δ * z) (multiSub α (0, 0, 1)) (fun s ↦ partialY (u s)) t p
  exact hcomm

end Commutator

end ConormalSobolev
