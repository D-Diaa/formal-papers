/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.EvenlyConvex.Sets
public import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Open Half-Spaces, Hull Calculus, and Evenly Convex Witnesses

Extending `PaperLib.Analysis.Convex.EvenlyConvex.Sets` (which defines
`PaperLib.EvenlyConvex.IsEvenlyConvex` and `PaperLib.EvenlyConvex.evenlyConvexHull`), this module
develops:

1. **Open half-spaces**: `PaperLib.EvenlyConvex.openHalfSpace`, convexity, openness, full-space
   criterion, and representation of closed half-spaces as countable intersections of open
   half-spaces.
2. **Separation and operation lemmas**: `PaperLib.EvenlyConvex.isEvenlyConvex_openHalfSpace`,
   `PaperLib.EvenlyConvex.IsEvenlyConvex.biInter`,
   `PaperLib.EvenlyConvex.isEvenlyConvex_closedHalfSpace`,
   `PaperLib.EvenlyConvex.isEvenlyConvex_iff_forall_notMem_exists_openHalfSpace`,
   `PaperLib.EvenlyConvex.isEvenlyConvex_iff_forall_notMem_exists_ne_zero_strongDual`,
   `PaperLib.EvenlyConvex.isEvenlyConvex_singleton_of_separatingDual`, and translation, negation,
   scaling, and product-equivalence rules.
3. **Evenly convex hull calculus**:
   `PaperLib.EvenlyConvex.isEvenlyConvex_iff_evenlyConvexHull_eq`,
   `PaperLib.EvenlyConvex.evenlyConvexHull_singleton_of_separatingDual`,
   `PaperLib.EvenlyConvex.Dense.evenlyConvexHull_eq_univ`,
   `PaperLib.EvenlyConvex.mem_evenlyConvexHull_iff_forall_openHalfSpace`, compatibility with
   translations, negation, scaling, Minkowski sums
   (`PaperLib.EvenlyConvex.evenlyConvexHull_add_evenlyConvexHull`), products
   (`PaperLib.EvenlyConvex.evenlyConvexHull_prod`), and support-function invariance.
4. **Benchmark and counterexample witnesses in `ℝ × ℝ`**: a salient pointed convex cone
   (`PaperLib.EvenlyConvex.nonEConvPointedCone`) that fails to be evenly convex, and two evenly
   convex sets (`PaperLib.EvenlyConvex.parabolaEpigraph`, `PaperLib.EvenlyConvex.posXAxis`) whose
   Minkowski sum is not evenly convex.

## Main definitions

* `PaperLib.EvenlyConvex.openHalfSpace`: open half-space `{x : E | l x < α}` determined by
  `l : StrongDual ℝ E` and `α : ℝ`.
* `PaperLib.EvenlyConvex.nonEConvPointedCone`: a salient pointed convex cone in `ℝ × ℝ` that fails
  to be evenly convex.
* `PaperLib.EvenlyConvex.parabolaEpigraph`, `PaperLib.EvenlyConvex.posXAxis`: two evenly convex
  sets in `ℝ × ℝ` whose Minkowski sum is not evenly convex.

## Main results

* Open half-space API: `PaperLib.EvenlyConvex.openHalfSpace_def`,
  `PaperLib.EvenlyConvex.mem_openHalfSpace`, `PaperLib.EvenlyConvex.convex_openHalfSpace`,
  `PaperLib.EvenlyConvex.isOpen_openHalfSpace`, `PaperLib.EvenlyConvex.openHalfSpace_eq_univ_iff`,
  and `PaperLib.EvenlyConvex.closedHalfSpace_eq_iInter_openHalfSpace`.
* Separation and linear operations: `PaperLib.EvenlyConvex.isEvenlyConvex_openHalfSpace`,
  `PaperLib.EvenlyConvex.IsEvenlyConvex.biInter`,
  `PaperLib.EvenlyConvex.isEvenlyConvex_closedHalfSpace`,
  `PaperLib.EvenlyConvex.isEvenlyConvex_iff_forall_notMem_exists_openHalfSpace`,
  `PaperLib.EvenlyConvex.isEvenlyConvex_iff_forall_notMem_exists_ne_zero_strongDual`,
  `PaperLib.EvenlyConvex.isEvenlyConvex_singleton_of_separatingDual`,
  `PaperLib.EvenlyConvex.isEvenlyConvex_vadd_iff`, `PaperLib.EvenlyConvex.IsEvenlyConvex.neg`,
  `PaperLib.EvenlyConvex.isEvenlyConvex_neg_iff`, `PaperLib.EvenlyConvex.IsEvenlyConvex.smul₀`,
  `PaperLib.EvenlyConvex.IsEvenlyConvex.smul`, and `PaperLib.EvenlyConvex.isEvenlyConvex_prod_iff`.
* Evenly convex hull calculus: `PaperLib.EvenlyConvex.isEvenlyConvex_iff_evenlyConvexHull_eq`,
  `PaperLib.EvenlyConvex.evenlyConvexHull_singleton_of_separatingDual`,
  `PaperLib.EvenlyConvex.Dense.evenlyConvexHull_eq_univ`,
  `PaperLib.EvenlyConvex.mem_evenlyConvexHull_iff_forall_openHalfSpace`,
  `PaperLib.EvenlyConvex.evenlyConvexHull_vadd`, `PaperLib.EvenlyConvex.evenlyConvexHull_neg`,
  `PaperLib.EvenlyConvex.evenlyConvexHull_smul₀`, `PaperLib.EvenlyConvex.evenlyConvexHull_smul`,
  `PaperLib.EvenlyConvex.evenlyConvexHull_add_evenlyConvexHull_subset`,
  `PaperLib.EvenlyConvex.evenlyConvexHull_add_left`,
  `PaperLib.EvenlyConvex.evenlyConvexHull_add_right`,
  `PaperLib.EvenlyConvex.evenlyConvexHull_add_evenlyConvexHull`,
  `PaperLib.EvenlyConvex.evenlyConvexHull_prod`,
  `PaperLib.EvenlyConvex.sSup_image_coe_evenlyConvexHull`, and
  `PaperLib.EvenlyConvex.forall_coe_lt_iff_evenlyConvexHull`.
* Planar counterexamples: `PaperLib.EvenlyConvex.not_isEvenlyConvex_nonEConvPointedCone`,
  `PaperLib.EvenlyConvex.isEvenlyConvex_parabolaEpigraph`,
  `PaperLib.EvenlyConvex.isEvenlyConvex_posXAxis`, and
  `PaperLib.EvenlyConvex.not_isEvenlyConvex_parabolaEpigraph_add_posXAxis`.

## References

* W. Fenchel, *A remark on convex sets and polarity*, Medd. Lunds Univ. Mat. Sem. (1952),
  Tome Supplémentaire, 82–89.
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press (1970),
  DOI `10.1515/9781400873173`.
* J.-B. Hiriart-Urruty and C. Lemaréchal, *Fundamentals of Convex Analysis*, Springer Berlin
  Heidelberg (2001), DOI `10.1007/978-3-642-56468-0`.
* A. Daniilidis and J. E. Martínez-Legaz, *Characterizations of evenly convex sets and evenly
  quasiconvex functions*, J. Math. Anal. Appl. 273 (2002), 58–66,
  DOI `10.1016/s0022-247x(02)00206-8`.
* C. Zălinescu, *Convex Analysis in General Vector Spaces*, World Scientific (2002),
  DOI `10.1142/5021`.
* M. A. Goberna and M. M. L. Rodríguez, *Analyzing linear systems containing strict inequalities
  via evenly convex hulls*, European J. Oper. Res. 169 (2005), 1079–1095,
  DOI `10.1016/j.ejor.2003.12.028`.
* M. D. Fajardo and J. Vidal, *Stable strong Fenchel and Lagrange duality for evenly convex
  optimization problems*, Optimization 65 (2016), 1675–1691,
  DOI `10.1080/02331934.2016.1167207`.
-/

public section

open Set
open scoped Pointwise

namespace PaperLib.EvenlyConvex

section OpenHalfSpace

variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]

/-- The open half-space `{x : E | l x < α}` determined by a continuous linear functional
`l : StrongDual ℝ E` and threshold `α : ℝ`. -/
def openHalfSpace (l : StrongDual ℝ E) (α : ℝ) : Set E :=
  {x : E | l x < α}

/-- Definitional expansion of `PaperLib.EvenlyConvex.openHalfSpace`. -/
theorem openHalfSpace_def (l : StrongDual ℝ E) (α : ℝ) :
    openHalfSpace l α = {x : E | l x < α} := by exact rfl

/-- Membership characterization for `PaperLib.EvenlyConvex.openHalfSpace`. -/
@[simp, grind =]
theorem mem_openHalfSpace {l : StrongDual ℝ E} {α : ℝ} {x : E} :
    x ∈ openHalfSpace l α ↔ l x < α := Iff.rfl

/-- Every open half-space is convex. -/
theorem convex_openHalfSpace (l : StrongDual ℝ E) (α : ℝ) : Convex ℝ (openHalfSpace l α) :=
  convex_halfSpace_lt l.isLinear α

/-- Every open half-space is open in `E`. -/
theorem isOpen_openHalfSpace (l : StrongDual ℝ E) (α : ℝ) : IsOpen (openHalfSpace l α) :=
  isOpen_lt l.continuous continuous_const

/-- An open half-space equals all of `E` iff the defining functional is `0` and the threshold is
positive. -/
theorem openHalfSpace_eq_univ_iff (l : StrongDual ℝ E) (α : ℝ) :
    openHalfSpace l α = Set.univ ↔ l = 0 ∧ 0 < α := by
  constructor
  · intro h
    have hα : 0 < α := by
      have h0 : (0 : E) ∈ openHalfSpace l α := h ▸ Set.mem_univ (0 : E)
      simpa using h0
    refine ⟨ContinuousLinearMap.ext fun x ↦ ?_, hα⟩
    rw [zero_apply]
    by_contra hx
    have hy : (((α + 1) / l x) • x) ∈ openHalfSpace l α := h ▸ Set.mem_univ _
    rw [mem_openHalfSpace, map_smul, smul_eq_mul, div_mul_cancel₀ _ hx] at hy
    linarith
  · rintro ⟨rfl, hα⟩
    ext x
    simpa [mem_openHalfSpace] using hα

/-- Every closed half-space `{x : E | l x ≤ α}` is a countable intersection of open half-spaces. -/
theorem closedHalfSpace_eq_iInter_openHalfSpace (l : StrongDual ℝ E) (α : ℝ) :
    {x : E | l x ≤ α} = ⋂ n : ℕ, openHalfSpace l (α + 1 / ((n : ℝ) + 1)) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, mem_openHalfSpace]
  constructor
  · intro h n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · intro h
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact (h n).trans (by linarith)

end OpenHalfSpace

section IsEvenlyConvexCore

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- Every open half-space is evenly convex. -/
theorem isEvenlyConvex_openHalfSpace (l : StrongDual ℝ E) (α : ℝ) :
    IsEvenlyConvex (openHalfSpace l α) :=
  isEvenlyConvex_setOf_lt l α

/-- A bounded intersection of evenly convex sets is evenly convex. -/
theorem IsEvenlyConvex.biInter {ι : Type*} {s : Set ι} {F : ι → Set E}
    (hF : ∀ i ∈ s, IsEvenlyConvex (F i)) : IsEvenlyConvex (⋂ i ∈ s, F i) :=
  isEvenlyConvex_iInter fun i ↦ isEvenlyConvex_iInter fun hi ↦ hF i hi

/-- Every closed half-space `{x : E | l x ≤ α}` is evenly convex. -/
theorem isEvenlyConvex_closedHalfSpace (l : StrongDual ℝ E) (α : ℝ) :
    IsEvenlyConvex {x : E | l x ≤ α} := by
  rw [closedHalfSpace_eq_iInter_openHalfSpace]
  exact isEvenlyConvex_iInter fun n ↦ isEvenlyConvex_openHalfSpace l _

/-- Half-space separation characterization of even convexity. -/
theorem isEvenlyConvex_iff_forall_notMem_exists_openHalfSpace {C : Set E} :
    IsEvenlyConvex C ↔
      ∀ x₀ ∉ C, ∃ (l : StrongDual ℝ E) (α : ℝ), C ⊆ openHalfSpace l α ∧ x₀ ∉ openHalfSpace l α := by
  rw [isEvenlyConvex_iff_lt]
  constructor
  · intro h x₀ hx₀
    obtain ⟨l, hl⟩ := h x₀ hx₀
    exact ⟨l, l x₀, fun x hx ↦ hl x hx, by simp⟩
  · intro h x₀ hx₀
    obtain ⟨l, α, hC, hnx⟩ := h x₀ hx₀
    rw [mem_openHalfSpace, not_lt] at hnx
    exact ⟨l, fun x hx ↦ lt_of_lt_of_le (hC hx) hnx⟩

/-- When `StrongDual ℝ E` separates points on a nontrivial space, every outside point of an evenly
convex set is strictly separated by a **nonzero** continuous linear functional. -/
theorem isEvenlyConvex_iff_forall_notMem_exists_ne_zero_strongDual
    [SeparatingDual ℝ E] [Nontrivial E] {C : Set E} :
    IsEvenlyConvex C ↔ ∀ x₀ ∉ C, ∃ l : StrongDual ℝ E, l ≠ 0 ∧ ∀ x ∈ C, l x < l x₀ := by
  rw [isEvenlyConvex_iff_lt]
  constructor
  · intro h x₀ hx₀
    rcases C.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · obtain ⟨u, v, huv⟩ := exists_pair_ne E
      obtain ⟨l, hl⟩ := SeparatingDual.exists_ne_zero (R := ℝ) (sub_ne_zero.mpr huv)
      refine ⟨l, fun h0 ↦ hl (by simp [h0]), by simp⟩
    · obtain ⟨l, hl⟩ := h x₀ hx₀
      exact ⟨l, fun h0 ↦ by have := hl y hy; simp [h0] at this, hl⟩
  · intro h x₀ hx₀
    obtain ⟨l, -, hl⟩ := h x₀ hx₀
    exact ⟨l, hl⟩

/-- Every singleton `{x}` is evenly convex when the continuous dual separates points. -/
theorem isEvenlyConvex_singleton_of_separatingDual [SeparatingDual ℝ E] (x : E) :
    IsEvenlyConvex ({x} : Set E) := by
  rw [isEvenlyConvex_iff_lt]
  intro y hy
  obtain ⟨l, hl⟩ := SeparatingDual.exists_ne_zero (R := ℝ) (sub_ne_zero.mpr (Ne.symm hy))
  rw [map_sub, sub_ne_zero] at hl
  rcases lt_or_gt_of_ne hl with hlt | hgt
  · refine ⟨l, fun z hz ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hz]
    exact hlt
  · refine ⟨-l, fun z hz ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hz]
    simp [hgt]

end IsEvenlyConvexCore

section Operations

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- Translation invariance of even convexity. -/
theorem isEvenlyConvex_vadd_iff {C : Set E} (a : E) :
    IsEvenlyConvex (a +ᵥ C) ↔ IsEvenlyConvex C :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd (-a), fun h ↦ h.vadd a⟩

/-- Negation preserves even convexity. -/
theorem IsEvenlyConvex.neg {C : Set E} (hC : IsEvenlyConvex C) : IsEvenlyConvex (-C) := by
  rw [isEvenlyConvex_iff_lt] at hC ⊢
  intro x₀ hx₀
  obtain ⟨l, hl⟩ := hC (-x₀) (by simpa using hx₀)
  refine ⟨-l, fun x hx ↦ ?_⟩
  have h := hl (-x) (Set.mem_neg.mp hx)
  simp only [neg_apply, map_neg, neg_lt_neg_iff] at h ⊢
  exact h

/-- Negation invariance of even convexity. -/
theorem isEvenlyConvex_neg_iff {C : Set E} : IsEvenlyConvex (-C) ↔ IsEvenlyConvex C :=
  ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

/-- Nonzero scalar multiplication preserves even convexity. -/
theorem IsEvenlyConvex.smul₀ {C : Set E} (hC : IsEvenlyConvex C) {r : ℝ} (hr : r ≠ 0) :
    IsEvenlyConvex (r • C) := by
  rw [isEvenlyConvex_iff_lt] at hC ⊢
  intro x₀ hx₀
  have hx₀' : r⁻¹ • x₀ ∉ C := fun hmem ↦ hx₀ ⟨r⁻¹ • x₀, hmem, by simp [hr]⟩
  obtain ⟨l, hl⟩ := hC (r⁻¹ • x₀) hx₀'
  refine ⟨r⁻¹ • l, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h := hl x hx
  simp only [smul_apply, map_smul, smul_eq_mul] at h ⊢
  rw [mul_inv_cancel_left₀ hr]
  exact h

/-- Any scalar multiplication preserves even convexity when the continuous dual separates points. -/
theorem IsEvenlyConvex.smul [SeparatingDual ℝ E] {C : Set E} (hC : IsEvenlyConvex C) (r : ℝ) :
    IsEvenlyConvex (r • C) := by
  rcases ne_or_eq r 0 with hr | rfl
  · exact hC.smul₀ hr
  · rcases C.eq_empty_or_nonempty with rfl | hne
    · rw [Set.smul_set_empty]
      exact hC
    · rw [Set.zero_smul_set hne]
      exact isEvenlyConvex_singleton_of_separatingDual (0 : E)

/-- A product `C ×ˢ D` of nonempty sets is evenly convex iff both `C` and `D` are evenly convex. -/
theorem isEvenlyConvex_prod_iff {F : Type*} [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    {C : Set E} {D : Set F} (hC : C.Nonempty) (hD : D.Nonempty) :
    IsEvenlyConvex (C ×ˢ D) ↔ IsEvenlyConvex C ∧ IsEvenlyConvex D := by
  refine ⟨fun hCD ↦ ⟨?_, ?_⟩, fun ⟨hc, hd⟩ ↦ hc.prod hd⟩
  · rw [isEvenlyConvex_iff_lt] at hCD ⊢
    intro x₀ hx₀
    obtain ⟨y₀, hy₀⟩ := hD
    obtain ⟨l, hl⟩ := hCD (x₀, y₀) fun h ↦ hx₀ h.1
    refine ⟨l.comp (ContinuousLinearMap.inl ℝ E F), fun x hx ↦ ?_⟩
    have hxy := hl (x, y₀) ⟨hx, hy₀⟩
    have hsplit (a : E) : l (a, y₀) = l (a, 0) + l (0, y₀) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [hsplit x, hsplit x₀] at hxy
    simpa [ContinuousLinearMap.comp_apply] using lt_of_add_lt_add_right hxy
  · rw [isEvenlyConvex_iff_lt] at hCD ⊢
    intro y₀ hy₀
    obtain ⟨x₀, hx₀⟩ := hC
    obtain ⟨l, hl⟩ := hCD (x₀, y₀) fun h ↦ hy₀ h.2
    refine ⟨l.comp (ContinuousLinearMap.inr ℝ E F), fun y hy ↦ ?_⟩
    have hxy := hl (x₀, y) ⟨hx₀, hy⟩
    have hsplit (b : F) : l (x₀, b) = l (x₀, 0) + l (0, b) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [hsplit y, hsplit y₀] at hxy
    simpa [ContinuousLinearMap.comp_apply] using lt_of_add_lt_add_left hxy

end Operations

section Hull

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- A set is evenly convex iff it equals its evenly convex hull. -/
theorem isEvenlyConvex_iff_evenlyConvexHull_eq {C : Set E} :
    IsEvenlyConvex C ↔ evenlyConvexHull C = C :=
  ⟨IsEvenlyConvex.evenlyConvexHull_eq, fun h ↦ h ▸ isEvenlyConvex_evenlyConvexHull C⟩

/-- When the continuous dual separates points, every singleton is its own evenly convex hull. -/
@[simp]
theorem evenlyConvexHull_singleton_of_separatingDual [SeparatingDual ℝ E] (x : E) :
    evenlyConvexHull ({x} : Set E) = {x} :=
  (isEvenlyConvex_singleton_of_separatingDual x).evenlyConvexHull_eq

/-- Open half-space membership characterization of `PaperLib.EvenlyConvex.evenlyConvexHull`. -/
theorem mem_evenlyConvexHull_iff_forall_openHalfSpace {C : Set E} {x : E} :
    x ∈ evenlyConvexHull C ↔
      ∀ (l : StrongDual ℝ E) (α : ℝ), C ⊆ openHalfSpace l α → l x < α := by
  rw [mem_evenlyConvexHull_iff_forall_strongDual]
  constructor
  · intro h l α hsub
    obtain ⟨y, hyC, hxy⟩ := h l
    exact lt_of_le_of_lt hxy (hsub hyC)
  · intro hx l
    by_contra hlt
    push Not at hlt
    have hsub : C ⊆ openHalfSpace l (l x) := fun y hy ↦ hlt y hy
    exact (lt_irrefl (l x)) (hx l (l x) hsub)

/-- A dense subset of a real topological vector space has evenly convex hull equal to `Set.univ`. -/
theorem Dense.evenlyConvexHull_eq_univ {C : Set E} (hC : Dense C) :
    evenlyConvexHull C = Set.univ := by
  refine Set.Subset.antisymm (Set.subset_univ _) fun x _ ↦ ?_
  rw [mem_evenlyConvexHull_iff_forall_openHalfSpace]
  intro l α hsub
  by_contra hx
  rw [not_lt] at hx
  by_cases hl : l = 0
  · subst hl
    obtain ⟨y, hyC⟩ := hC.inter_open_nonempty Set.univ isOpen_univ ⟨x, trivial⟩
    have hy := hsub hyC.2
    simp only [mem_openHalfSpace, zero_apply] at hy hx
    linarith
  · obtain ⟨v, hv⟩ : ∃ v : E, l v ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hl (ContinuousLinearMap.ext h0)
    set d : E := if 0 < l v then v else -v
    have hd : 0 < l d := by
      by_cases hvpos : 0 < l v
      · simp [d, hvpos]
      · have hvneg : l v < 0 := lt_of_le_of_ne (le_of_not_gt hvpos) hv
        simp [d, hvpos, hvneg]
    have hopen : IsOpen {z : E | α < l z} := isOpen_lt continuous_const l.continuous
    have hne : ({z : E | α < l z} : Set E).Nonempty := ⟨x + d, by
      rw [Set.mem_ofPred_eq, map_add]
      linarith⟩
    obtain ⟨y, hyU, hyC⟩ := hC.inter_open_nonempty {z : E | α < l z} hopen hne
    exact not_lt_of_gt hyU (mem_openHalfSpace.mp (hsub hyC))

/-- Translation commutes with `PaperLib.EvenlyConvex.evenlyConvexHull`. -/
theorem evenlyConvexHull_vadd (a : E) (C : Set E) :
    evenlyConvexHull (a +ᵥ C) = a +ᵥ evenlyConvexHull C := by
  refine Set.Subset.antisymm ?_ ?_
  · exact evenlyConvexHull_min
      (Set.vadd_set_mono (subset_evenlyConvexHull C))
      ((isEvenlyConvex_evenlyConvexHull C).vadd a)
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_evenlyConvexHull_iff_forall_strongDual] at hx ⊢
    intro l
    obtain ⟨y, hyC, hxy⟩ := hx l
    refine ⟨a + y, Set.mem_vadd_set.mpr ⟨y, hyC, rfl⟩, ?_⟩
    simp only [vadd_eq_add, map_add]
    linarith

/-- Negation commutes with `PaperLib.EvenlyConvex.evenlyConvexHull`. -/
theorem evenlyConvexHull_neg (C : Set E) :
    evenlyConvexHull (-C) = -evenlyConvexHull C := by
  refine Set.Subset.antisymm ?_ ?_
  · exact evenlyConvexHull_min
      (Set.neg_subset_neg.mpr (subset_evenlyConvexHull C))
      (isEvenlyConvex_evenlyConvexHull C).neg
  · intro x hx
    rw [Set.mem_neg, mem_evenlyConvexHull_iff_forall_strongDual] at hx
    rw [mem_evenlyConvexHull_iff_forall_strongDual]
    intro l
    obtain ⟨y, hyC, hxy⟩ := hx (-l)
    refine ⟨-y, Set.neg_mem_neg.mpr hyC, ?_⟩
    simp only [neg_apply, map_neg, neg_neg] at hxy
    rw [map_neg]
    exact hxy

/-- Nonzero scaling commutes with `PaperLib.EvenlyConvex.evenlyConvexHull`. -/
theorem evenlyConvexHull_smul₀ {r : ℝ} (hr : r ≠ 0) (C : Set E) :
    evenlyConvexHull (r • C) = r • evenlyConvexHull C := by
  refine Set.Subset.antisymm ?_ ?_
  · exact evenlyConvexHull_min
      (Set.smul_set_mono (subset_evenlyConvexHull C))
      ((isEvenlyConvex_evenlyConvexHull C).smul₀ hr)
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_evenlyConvexHull_iff_forall_strongDual] at hx ⊢
    intro l
    obtain ⟨y, hyC, hxy⟩ := hx (r • l)
    refine ⟨r • y, Set.smul_mem_smul_set hyC, ?_⟩
    simpa [map_smul, smul_apply, smul_eq_mul] using hxy

/-- Arbitrary scaling commutes with `PaperLib.EvenlyConvex.evenlyConvexHull` under
`[SeparatingDual ℝ E]`. -/
theorem evenlyConvexHull_smul [SeparatingDual ℝ E] (r : ℝ) (C : Set E) :
    evenlyConvexHull (r • C) = r • evenlyConvexHull C := by
  rcases ne_or_eq r 0 with hr | rfl
  · exact evenlyConvexHull_smul₀ hr C
  · rcases C.eq_empty_or_nonempty with rfl | hne
    · simp
    · have hne' : (evenlyConvexHull C).Nonempty := hne.mono (subset_evenlyConvexHull C)
      rw [Set.zero_smul_set hne, Set.zero_smul_set hne']
      exact (isEvenlyConvex_singleton_of_separatingDual (0 : E)).evenlyConvexHull_eq

/-- **Goberna–Rodríguez hull additivity inclusion**:
`evenlyConvexHull A + evenlyConvexHull B ⊆ evenlyConvexHull (A + B)`. -/
theorem evenlyConvexHull_add_evenlyConvexHull_subset (A B : Set E) :
    evenlyConvexHull A + evenlyConvexHull B ⊆ evenlyConvexHull (A + B) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  rw [mem_evenlyConvexHull_iff_forall_strongDual] at hx hy ⊢
  intro l
  obtain ⟨a, ha, hxa⟩ := hx l
  obtain ⟨b, hb, hyb⟩ := hy l
  refine ⟨a + b, Set.add_mem_add ha hb, ?_⟩
  rw [map_add, map_add]
  exact add_le_add hxa hyb

/-- Absorbing `evenlyConvexHull` in the left summand under an outer `evenlyConvexHull`. -/
theorem evenlyConvexHull_add_left (A B : Set E) :
    evenlyConvexHull (evenlyConvexHull A + B) = evenlyConvexHull (A + B) := by
  refine Set.Subset.antisymm ?_
    (evenlyConvexHull_mono (Set.add_subset_add_right (subset_evenlyConvexHull A)))
  exact evenlyConvexHull_min
    ((Set.add_subset_add_left (subset_evenlyConvexHull B)).trans
      (evenlyConvexHull_add_evenlyConvexHull_subset A B))
    (isEvenlyConvex_evenlyConvexHull (A + B))

/-- Absorbing `evenlyConvexHull` in the right summand under an outer `evenlyConvexHull`. -/
theorem evenlyConvexHull_add_right (A B : Set E) :
    evenlyConvexHull (A + evenlyConvexHull B) = evenlyConvexHull (A + B) := by
  rw [add_comm A (evenlyConvexHull B), evenlyConvexHull_add_left, add_comm]

/-- Absorbing `evenlyConvexHull` in both summands under an outer `evenlyConvexHull`. -/
@[simp]
theorem evenlyConvexHull_add_evenlyConvexHull (A B : Set E) :
    evenlyConvexHull (evenlyConvexHull A + evenlyConvexHull B) = evenlyConvexHull (A + B) := by
  rw [evenlyConvexHull_add_left, evenlyConvexHull_add_right]

/-- The evenly convex hull commutes with Cartesian products. -/
theorem evenlyConvexHull_prod {F : Type*} [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    (C : Set E) (D : Set F) :
    evenlyConvexHull (C ×ˢ D) = evenlyConvexHull C ×ˢ evenlyConvexHull D := by
  refine Set.Subset.antisymm ?_ ?_
  · exact evenlyConvexHull_min
      (Set.prod_mono (subset_evenlyConvexHull C) (subset_evenlyConvexHull D))
      ((isEvenlyConvex_evenlyConvexHull C).prod (isEvenlyConvex_evenlyConvexHull D))
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [mem_evenlyConvexHull_iff_forall_strongDual] at hx hy ⊢
    intro l
    obtain ⟨c, hc, hxc⟩ := hx (l.comp (ContinuousLinearMap.inl ℝ E F))
    obtain ⟨d, hd, hyd⟩ := hy (l.comp (ContinuousLinearMap.inr ℝ E F))
    refine ⟨(c, d), ⟨hc, hd⟩, ?_⟩
    have hsplit (a : E) (b : F) :
        l (a, b) = l.comp (ContinuousLinearMap.inl ℝ E F) a +
          l.comp (ContinuousLinearMap.inr ℝ E F) b := by
      simp [← map_add]
    rw [hsplit x y, hsplit c d]
    exact add_le_add hxc hyd

/-- The extended-real supremum of any continuous linear functional over `evenlyConvexHull C`
coincides with its supremum over `C`. -/
theorem sSup_image_coe_evenlyConvexHull (l : StrongDual ℝ E) (C : Set E) :
    sSup ((fun x ↦ (l x : EReal)) '' evenlyConvexHull C) =
      sSup ((fun x ↦ (l x : EReal)) '' C) := by
  refine le_antisymm ?_ (sSup_le_sSup (Set.image_mono (subset_evenlyConvexHull C)))
  refine sSup_le ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hyC, hxy⟩ := mem_evenlyConvexHull_iff_forall_strongDual.mp hx l
  exact le_trans (EReal.coe_le_coe_iff.mpr hxy) (le_sSup ⟨y, hyC, rfl⟩)

/-- Strict upper bounds in `EReal` for a continuous linear functional on `C` coincide with strict
upper bounds on `evenlyConvexHull C`. -/
theorem forall_coe_lt_iff_evenlyConvexHull (l : StrongDual ℝ E) (C : Set E) (s : EReal) :
    (∀ x ∈ C, (l x : EReal) < s) ↔ ∀ x ∈ evenlyConvexHull C, (l x : EReal) < s := by
  constructor
  · intro h x hx
    obtain ⟨y, hyC, hxy⟩ := mem_evenlyConvexHull_iff_forall_strongDual.mp hx l
    exact lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hxy) (h y hyC)
  · exact fun h x hx ↦ h x (subset_evenlyConvexHull C hx)

end Hull

section Witnesses

/-- A salient pointed convex cone in `ℝ × ℝ` that fails to be evenly convex:
`{(x, y) | (0 < x ∧ 0 ≤ y) ∨ (x = 0 ∧ y = 0)}`. -/
def nonEConvPointedCone : PointedCone ℝ (ℝ × ℝ) where
  carrier := {p : ℝ × ℝ | (0 < p.1 ∧ 0 ≤ p.2) ∨ (p.1 = 0 ∧ p.2 = 0)}
  zero_mem' := Or.inr ⟨rfl, rfl⟩
  add_mem' {a b} ha hb := by
    rcases ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
    · rcases hb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
      · exact Or.inl ⟨add_pos ha1 hb1, add_nonneg ha2 hb2⟩
      · have hb0 : b = 0 := Prod.ext hb1 hb2
        rw [hb0, add_zero]
        exact Or.inl ⟨ha1, ha2⟩
    · have ha0 : a = 0 := Prod.ext ha1 ha2
      rw [ha0, zero_add]
      exact hb
  smul_mem' c {a} ha := by
    rcases eq_or_lt_of_le c.2 with hc | hc
    · have hc0 : c = 0 := Subtype.ext hc.symm
      rw [hc0, zero_smul]
      exact Or.inr ⟨rfl, rfl⟩
    · rcases ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
      · exact Or.inl ⟨mul_pos hc ha1, mul_nonneg hc.le ha2⟩
      · have ha0 : a = 0 := Prod.ext ha1 ha2
        rw [ha0, smul_zero]
        exact Or.inr ⟨rfl, rfl⟩

/-- Membership characterization for `PaperLib.EvenlyConvex.nonEConvPointedCone`. -/
@[simp, grind =]
theorem mem_nonEConvPointedCone (p : ℝ × ℝ) :
    p ∈ nonEConvPointedCone ↔ (0 < p.1 ∧ 0 ≤ p.2) ∨ (p.1 = 0 ∧ p.2 = 0) :=
  Iff.rfl

/-- `PaperLib.EvenlyConvex.nonEConvPointedCone` strictly contains `⊥`. -/
theorem nonEConvPointedCone_ne_bot : nonEConvPointedCone ≠ ⊥ := by
  intro h
  have h1 : ((1 : ℝ), (0 : ℝ)) ∈ nonEConvPointedCone := Or.inl ⟨zero_lt_one, le_rfl⟩
  rw [h] at h1
  simp at h1

/-- `PaperLib.EvenlyConvex.nonEConvPointedCone` is a proper cone (`≠ ⊤`). -/
theorem nonEConvPointedCone_ne_top : nonEConvPointedCone ≠ ⊤ := by
  intro h
  have h1 : ((-1 : ℝ), (0 : ℝ)) ∈ (⊤ : PointedCone ℝ (ℝ × ℝ)) := trivial
  rw [← h, mem_nonEConvPointedCone] at h1
  rcases h1 with ⟨hlt, _⟩ | ⟨heq, _⟩ <;> linarith

/-- `PaperLib.EvenlyConvex.nonEConvPointedCone` is salient. -/
theorem salient_nonEConvPointedCone :
    ∀ p ∈ nonEConvPointedCone, -p ∈ nonEConvPointedCone → p = 0 := by
  intro p hp hnp
  rcases hp with ⟨hp1, _⟩ | ⟨hp1, hp2⟩
  · rcases hnp with ⟨hnp1, _⟩ | ⟨hnp1, _⟩
    · simp only [Prod.fst_neg] at hnp1
      linarith
    · simp only [Prod.fst_neg, neg_eq_zero] at hnp1
      exact absurd hnp1 hp1.ne'
  · exact Prod.ext hp1 hp2

/-- `(0, 1)` does not belong to `nonEConvPointedCone`, yet belongs to its evenly convex hull;
consequently `nonEConvPointedCone` is not evenly convex. -/
theorem not_isEvenlyConvex_nonEConvPointedCone :
    ((0 : ℝ), (1 : ℝ)) ∉ (nonEConvPointedCone : Set (ℝ × ℝ)) ∧
    ((0 : ℝ), (1 : ℝ)) ∈ evenlyConvexHull (nonEConvPointedCone : Set (ℝ × ℝ)) ∧
    ¬ IsEvenlyConvex (nonEConvPointedCone : Set (ℝ × ℝ)) := by
  have hnot : ((0 : ℝ), (1 : ℝ)) ∉ (nonEConvPointedCone : Set (ℝ × ℝ)) := by
    intro h
    rw [SetLike.mem_coe, mem_nonEConvPointedCone] at h
    rcases h with ⟨h0, _⟩ | ⟨_, h1⟩ <;> linarith
  have hhull : ((0 : ℝ), (1 : ℝ)) ∈ evenlyConvexHull (nonEConvPointedCone : Set (ℝ × ℝ)) := by
    rw [mem_evenlyConvexHull_iff_forall_strongDual]
    intro l
    set a := l (1, 0)
    set b := l (0, 1)
    by_cases hb : b ≤ 0
    · refine ⟨(0, 0), Or.inr ⟨rfl, rfl⟩, ?_⟩
      change l (0, 1) ≤ l (0 : ℝ × ℝ)
      rw [map_zero]
      exact hb
    · push Not at hb
      refine ⟨(1, (|a| + 2 * b) / b), Or.inl ⟨zero_lt_one, by positivity⟩, ?_⟩
      have hsplit : ((1 : ℝ), (|a| + 2 * b) / b) =
          (1, 0) + ((|a| + 2 * b) / b) • (0, 1) := by ext <;> simp
      rw [hsplit, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hb.ne']
      change b ≤ a + (|a| + 2 * b)
      linarith [neg_le_abs a]
  exact ⟨hnot, hhull, fun he ↦ hnot (he.evenlyConvexHull_eq ▸ hhull)⟩

/-- Epigraph of `x ↦ x^2` in `ℝ × ℝ`, a closed convex (hence evenly convex) set. -/
def parabolaEpigraph : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 ≤ p.2}

/-- Definitional expansion of `PaperLib.EvenlyConvex.parabolaEpigraph`. -/
theorem parabolaEpigraph_def : parabolaEpigraph = {p : ℝ × ℝ | p.1 ^ 2 ≤ p.2} := by exact rfl

/-- Membership characterization for `PaperLib.EvenlyConvex.parabolaEpigraph`. -/
@[simp, grind =]
theorem mem_parabolaEpigraph {p : ℝ × ℝ} : p ∈ parabolaEpigraph ↔ p.1 ^ 2 ≤ p.2 := Iff.rfl

/-- `PaperLib.EvenlyConvex.parabolaEpigraph` is evenly convex (being closed and convex). -/
theorem isEvenlyConvex_parabolaEpigraph : IsEvenlyConvex parabolaEpigraph := by
  have hconv : Convex ℝ parabolaEpigraph := by
    rintro ⟨x₁, y₁⟩ hx₁ ⟨x₂, y₂⟩ hx₂ a b ha hb hab
    rw [mem_parabolaEpigraph] at hx₁ hx₂ ⊢
    dsimp only at hx₁ hx₂
    change (a * x₁ + b * x₂) ^ 2 ≤ a * y₁ + b * y₂
    have hsq : 0 ≤ a * b * (x₁ - x₂) ^ 2 := by positivity
    have hid :
        (a * x₁ + b * x₂) ^ 2 = (a + b) * (a * x₁ ^ 2 + b * x₂ ^ 2) - a * b * (x₁ - x₂) ^ 2 := by
      ring
    rw [hab, one_mul] at hid
    have hcomb : a * x₁ ^ 2 + b * x₂ ^ 2 ≤ a * y₁ + b * y₂ :=
      add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb)
    linarith
  have hcl : IsClosed parabolaEpigraph :=
    isClosed_le (continuous_fst.pow 2) continuous_snd
  exact isEvenlyConvex_of_isClosed hconv hcl

/-- The open positive horizontal ray `{(x, 0) | 0 < x}` in `ℝ × ℝ`. -/
def posXAxis : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ p.2 = 0}

/-- Definitional expansion of `PaperLib.EvenlyConvex.posXAxis`. -/
theorem posXAxis_def : posXAxis = {p : ℝ × ℝ | 0 < p.1 ∧ p.2 = 0} := by exact rfl

/-- Membership characterization for `PaperLib.EvenlyConvex.posXAxis`. -/
@[simp, grind =]
theorem mem_posXAxis {p : ℝ × ℝ} : p ∈ posXAxis ↔ 0 < p.1 ∧ p.2 = 0 := Iff.rfl

/-- `PaperLib.EvenlyConvex.posXAxis` is evenly convex. -/
theorem isEvenlyConvex_posXAxis : IsEvenlyConvex posXAxis := by
  have heq : posXAxis =
      openHalfSpace (-ContinuousLinearMap.fst ℝ ℝ ℝ) 0 ∩
        {p : ℝ × ℝ | ContinuousLinearMap.snd ℝ ℝ ℝ p ≤ 0} ∩
        {p : ℝ × ℝ | (-ContinuousLinearMap.snd ℝ ℝ ℝ) p ≤ 0} := by
    ext p
    simp [le_antisymm_iff, and_assoc]
  rw [heq]
  exact ((isEvenlyConvex_openHalfSpace _ _).inter (isEvenlyConvex_closedHalfSpace _ _)).inter
    (isEvenlyConvex_closedHalfSpace _ _)

/-- **Minkowski sum counterexample**: `parabolaEpigraph` and `posXAxis` are both evenly convex,
yet their Minkowski sum excludes `(0, 0)` while `(0, 0)` lies in its evenly convex hull; hence
`parabolaEpigraph + posXAxis` is not evenly convex. -/
theorem not_isEvenlyConvex_parabolaEpigraph_add_posXAxis :
    ((0 : ℝ), (0 : ℝ)) ∉ parabolaEpigraph + posXAxis ∧
    ((0 : ℝ), (0 : ℝ)) ∈ evenlyConvexHull (parabolaEpigraph + posXAxis) ∧
    ¬ IsEvenlyConvex (parabolaEpigraph + posXAxis) := by
  have hnot : ((0 : ℝ), (0 : ℝ)) ∉ parabolaEpigraph + posXAxis := by
    rintro ⟨p, hp, q, hq, hpq⟩
    rw [mem_parabolaEpigraph] at hp
    rw [mem_posXAxis] at hq
    have hf : p.1 + q.1 = 0 := congrArg Prod.fst hpq
    have hs : p.2 + q.2 = 0 := congrArg Prod.snd hpq
    have hp1 : p.1 = 0 := by nlinarith [hq.1, hq.2, hp, hf, hs]
    linarith [hq.1, hp1, hf]
  have hhull : ((0 : ℝ), (0 : ℝ)) ∈ evenlyConvexHull (parabolaEpigraph + posXAxis) := by
    rw [mem_evenlyConvexHull_iff_forall_strongDual]
    intro l
    set a := l (1, 0)
    set b := l (0, 1)
    by_cases ha : 0 ≤ a
    · refine ⟨(1, 0), ⟨(0, 0), by simp, (1, 0), by simp, by simp⟩, ?_⟩
      change l (0 : ℝ × ℝ) ≤ l (1, 0)
      rw [map_zero]
      exact ha
    · push Not at ha
      set ε : ℝ := (-a) / (8 * (|b| + 1))
      have hden : 0 < 8 * (|b| + 1) := by positivity
      have hε : 0 < ε := div_pos (neg_pos.mpr ha) hden
      refine ⟨(-ε, 4 * ε ^ 2),
        ⟨(-2 * ε, 4 * ε ^ 2), by rw [mem_parabolaEpigraph]; linarith,
         (ε, 0), by simp [hε], by ext <;> simp; ring⟩, ?_⟩
      have hsplit : (-ε, 4 * ε ^ 2) = (-ε) • (1, 0) + (4 * ε ^ 2) • (0, 1) := by ext <;> simp
      change l (0 : ℝ × ℝ) ≤ l (-ε, 4 * ε ^ 2)
      rw [map_zero, hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      change 0 ≤ (-ε) * a + 4 * ε ^ 2 * b
      have hb_abs : -|b| ≤ b := neg_abs_le b
      have hquad : 4 * ε * b ≥ -4 * ε * |b| := by nlinarith [hε.le, hb_abs]
      have hlin : -a - 4 * ε * |b| ≥ -a / 2 := by
        have h1 : 4 * ε * |b| = (-a) * |b| / (2 * (|b| + 1)) := by
          dsimp [ε]
          have hpos : (|b| + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hpos]
          ring
        have h2 : |b| / (2 * (|b| + 1)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) zero_lt_two]
          linarith [abs_nonneg b]
        have h3 : 4 * ε * |b| ≤ (-a) * (1 / 2) := by
          rw [h1, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left h2 (neg_pos.mpr ha).le
        linarith
      nlinarith [hε.le, hquad, hlin]
  exact ⟨hnot, hhull, fun he ↦ hnot (he.evenlyConvexHull_eq ▸ hhull)⟩

end Witnesses

end PaperLib.EvenlyConvex
