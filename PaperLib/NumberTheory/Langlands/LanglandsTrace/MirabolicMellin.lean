/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Order

import Mathlib.Analysis.Complex.Liouville

/-!
# Liouville Strip Boundedness, Left-Translation Stabilizers, and Shifted Meromorphic Products

This module develops three standalone foundations in complex analysis and group theory:

* **Three-region Liouville boundedness, constancy, and vanishing**:
  `PaperLib.NumberTheory.Langlands.isBounded_range_of_strip_and_halfPlane_bounded` deduces
  boundedness of the range of `f : ℂ → E` over all of `ℂ` from norm bounds on a left half-plane
  `{s : ℂ | s.re ≤ a₀}`, a right half-plane `{s : ℂ | b₀ ≤ s.re}`, and the bridging vertical strip
  `{s : ℂ | a₀ ≤ s.re ∧ s.re ≤ b₀}`. Combining this with Liouville's theorem yields constancy
  (`PaperLib.NumberTheory.Langlands.exists_const_forall_eq_of_entire_strip_and_halfPlane_bounded`),
  limit identification along `x → +∞` in `ℝ`
  (`PaperLib.NumberTheory.Langlands.eq_const_of_entire_strip_and_halfPlane_bounded`), and
  vanishing (`PaperLib.NumberTheory.Langlands.eq_zero_of_entire_strip_and_halfPlane_bounded`).
* **Left-translation stabilizer subgroups and subgroup-closure invariance**:
  `PaperLib.NumberTheory.Langlands.leftInvariantSubgroup` constructs the subgroup
  `{h : G | ∀ g : G, U (h * g) = U g}` for `U : G → α`, identifies it with
  `MulAction.stabilizer G U` under the left-regular action
  (`PaperLib.NumberTheory.Langlands.leftInvariantSubgroup_eq_stabilizer`), characterizes subgroup
  containment (`PaperLib.NumberTheory.Langlands.closure_le_leftInvariantSubgroup_iff` and
  `PaperLib.NumberTheory.Langlands.closure_union_le_leftInvariantSubgroup`), and establishes
  functoriality under postcomposition and evaluation on constant and identity maps.
* **Meromorphic orders and pole obstructions for finite shifted products**:
  `PaperLib.NumberTheory.Langlands.shiftedProduct` defines `G s * ∏ j : ι, f j (s + c j)` over a
  finite index type `ι`. `PaperLib.NumberTheory.Langlands.meromorphicOrderAt_shiftedProduct`
  computes its meromorphic order at any `s₀ : ℂ`, isolating negative-order pole obstructions to
  analyticity and entireness
  (`PaperLib.NumberTheory.Langlands.meromorphicOrderAt_shiftedProduct_sub`,
  `PaperLib.NumberTheory.Langlands.not_analyticAt_shiftedProduct_of_order_neg`,
  `PaperLib.NumberTheory.Langlands.not_differentiable_shiftedProduct_of_order_neg`),
  minimal-real-part variants, and index-cardinality collapse
  (`PaperLib.NumberTheory.Langlands.card_eq_one_of_forall_min_re_entire_shiftedProduct`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.Langlands.leftInvariantSubgroup`
* `PaperLib.NumberTheory.Langlands.shiftedProduct`

## Main results

* `PaperLib.NumberTheory.Langlands.isBounded_range_of_strip_and_halfPlane_bounded`
* `PaperLib.NumberTheory.Langlands.exists_const_forall_eq_of_entire_strip_and_halfPlane_bounded`
* `PaperLib.NumberTheory.Langlands.eq_const_of_entire_strip_and_halfPlane_bounded`
* `PaperLib.NumberTheory.Langlands.eq_zero_of_entire_strip_and_halfPlane_bounded`
* `PaperLib.NumberTheory.Langlands.mem_leftInvariantSubgroup_iff`
* `PaperLib.NumberTheory.Langlands.leftInvariantSubgroup_eq_stabilizer`
* `PaperLib.NumberTheory.Langlands.subset_leftInvariantSubgroup_iff`
* `PaperLib.NumberTheory.Langlands.closure_le_leftInvariantSubgroup_iff`
* `PaperLib.NumberTheory.Langlands.closure_union_le_leftInvariantSubgroup`
* `PaperLib.NumberTheory.Langlands.leftInvariant_of_mem_of_le_closure_union`
* `PaperLib.NumberTheory.Langlands.leftInvariantSubgroup_le_comp`
* `PaperLib.NumberTheory.Langlands.leftInvariantSubgroup_comp_of_injective`
* `PaperLib.NumberTheory.Langlands.leftInvariantSubgroup_const`
* `PaperLib.NumberTheory.Langlands.leftInvariantSubgroup_id`
* `PaperLib.NumberTheory.Langlands.shiftedProduct_apply`
* `PaperLib.NumberTheory.Langlands.meromorphicOrderAt_shiftedProduct`
* `PaperLib.NumberTheory.Langlands.meromorphicOrderAt_shiftedProduct_sub`
* `PaperLib.NumberTheory.Langlands.not_analyticAt_shiftedProduct_of_order_neg`
* `PaperLib.NumberTheory.Langlands.not_differentiable_shiftedProduct_of_order_neg`
* `PaperLib.NumberTheory.Langlands.meromorphicOrderAt_shiftedProduct_of_min_re`
* `PaperLib.NumberTheory.Langlands.not_analyticAt_shiftedProduct_of_min_re`
* `PaperLib.NumberTheory.Langlands.not_differentiable_shiftedProduct_of_min_re`
* `PaperLib.NumberTheory.Langlands.card_eq_one_of_forall_min_re_entire_shiftedProduct`

## References

* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company, Chapter 10,
  ISBN 0-07-100276-6.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Chapter I,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

Liouville theorem, vertical strip, stabilizer subgroup, left translation, meromorphic order,
shifted product
-/

public section

namespace PaperLib.NumberTheory.Langlands

/-! ### Liouville constancy and vanishing from strip and half-plane boundedness -/

section StripAndHalfPlaneBoundedness

/-- Three-region norm boundedness: if `f : ℂ → E` has norms bounded above on `{s : ℂ | s.re ≤ a₀}`,
`{s : ℂ | b₀ ≤ s.re}`, and the bridging vertical strip `{s : ℂ | a₀ ≤ s.re ∧ s.re ≤ b₀}`, then
`Set.range f` is bounded in `E`. -/
theorem isBounded_range_of_strip_and_halfPlane_bounded {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} {a₀ b₀ : ℝ}
    (hleft : BddAbove ((norm ∘ f) '' {s : ℂ | s.re ≤ a₀}))
    (hright : BddAbove ((norm ∘ f) '' {s : ℂ | b₀ ≤ s.re}))
    (hstrip : BddAbove ((norm ∘ f) '' {s : ℂ | a₀ ≤ s.re ∧ s.re ≤ b₀})) :
    Bornology.IsBounded (Set.range f) := by
  rw [isBounded_iff_forall_norm_le]
  obtain ⟨CL, hCL⟩ := hleft
  obtain ⟨CR, hCR⟩ := hright
  obtain ⟨CS, hCS⟩ := hstrip
  refine ⟨max CL (max CR CS), ?_⟩
  rintro _ ⟨z, rfl⟩
  by_cases hzL : z.re ≤ a₀
  · exact (hCL ⟨z, hzL, rfl⟩).trans (le_max_left _ _)
  · by_cases hzR : b₀ ≤ z.re
    · exact (hCR ⟨z, hzR, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
    · have hzS : a₀ ≤ z.re ∧ z.re ≤ b₀ := ⟨le_of_not_ge hzL, le_of_not_ge hzR⟩
      exact (hCS ⟨z, hzS, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Three-region Liouville constancy: an entire function `f : ℂ → E` bounded in norm on a left
half-plane `{s : ℂ | s.re ≤ a₀}`, a right half-plane `{s : ℂ | b₀ ≤ s.re}`, and the bridging
vertical strip `{s : ℂ | a₀ ≤ s.re ∧ s.re ≤ b₀}` is constant. -/
theorem exists_const_forall_eq_of_entire_strip_and_halfPlane_bounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} (hf : Differentiable ℂ f)
    {a₀ b₀ : ℝ}
    (hleft : BddAbove ((norm ∘ f) '' {s : ℂ | s.re ≤ a₀}))
    (hright : BddAbove ((norm ∘ f) '' {s : ℂ | b₀ ≤ s.re}))
    (hstrip : BddAbove ((norm ∘ f) '' {s : ℂ | a₀ ≤ s.re ∧ s.re ≤ b₀})) :
    ∃ c : E, ∀ z : ℂ, f z = c :=
  hf.exists_const_forall_eq_of_bounded
    (isBounded_range_of_strip_and_halfPlane_bounded hleft hright hstrip)

/-- Under the hypotheses of `exists_const_forall_eq_of_entire_strip_and_halfPlane_bounded`, if
`f (x : ℂ) → c` as `x → +∞` along `ℝ`, then `f z = c` for all `z : ℂ`. -/
theorem eq_const_of_entire_strip_and_halfPlane_bounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} (hf : Differentiable ℂ f) {a₀ b₀ : ℝ}
    (hleft : BddAbove ((norm ∘ f) '' {s : ℂ | s.re ≤ a₀}))
    (hright : BddAbove ((norm ∘ f) '' {s : ℂ | b₀ ≤ s.re}))
    (hstrip : BddAbove ((norm ∘ f) '' {s : ℂ | a₀ ≤ s.re ∧ s.re ≤ b₀}))
    {c : E} (hlim : Filter.Tendsto (fun x : ℝ ↦ f (x : ℂ)) Filter.atTop (nhds c)) :
    ∀ z : ℂ, f z = c := by
  obtain ⟨c₀, hc₀⟩ :=
    exists_const_forall_eq_of_entire_strip_and_halfPlane_bounded hf hleft hright hstrip
  have hconst : (fun x : ℝ ↦ f (x : ℂ)) = fun _ : ℝ ↦ c₀ := funext fun x ↦ hc₀ (x : ℂ)
  have hc_eq : c₀ = c := tendsto_nhds_unique (hconst ▸ tendsto_const_nhds) hlim
  exact fun z ↦ (hc₀ z).trans hc_eq

/-- Three-region Liouville vanishing: under the hypotheses of
`exists_const_forall_eq_of_entire_strip_and_halfPlane_bounded`, if `f (x : ℂ) → 0` as `x → +∞`
along `ℝ`, then `f = 0`. -/
theorem eq_zero_of_entire_strip_and_halfPlane_bounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} (hf : Differentiable ℂ f) {a₀ b₀ : ℝ}
    (hleft : BddAbove ((norm ∘ f) '' {s : ℂ | s.re ≤ a₀}))
    (hright : BddAbove ((norm ∘ f) '' {s : ℂ | b₀ ≤ s.re}))
    (hstrip : BddAbove ((norm ∘ f) '' {s : ℂ | a₀ ≤ s.re ∧ s.re ≤ b₀}))
    (hdecay : Filter.Tendsto (fun x : ℝ ↦ f (x : ℂ)) Filter.atTop (nhds 0)) :
    f = 0 :=
  funext (eq_const_of_entire_strip_and_halfPlane_bounded hf hleft hright hstrip hdecay)

end StripAndHalfPlaneBoundedness

/-! ### Left-translation stabilizer subgroups and subgroup-closure invariance -/

section LeftInvariantSubgroup

/-- The subgroup `{h : G | ∀ g : G, U (h * g) = U g}` of elements under which `U : G → α` is left
translation-invariant. -/
def leftInvariantSubgroup {G α : Type*} [Group G] (U : G → α) : Subgroup G where
  carrier := {h : G | ∀ g : G, U (h * g) = U g}
  one_mem' g := by rw [one_mul]
  mul_mem' {h₁ h₂} hh₁ hh₂ g := by rw [mul_assoc, hh₁, hh₂]
  inv_mem' {h} hh g := by
    have hstep := hh (h⁻¹ * g)
    rw [mul_inv_cancel_left] at hstep
    exact hstep.symm

/-- Membership characterization for `leftInvariantSubgroup U`. -/
@[grind =]
theorem mem_leftInvariantSubgroup_iff {G α : Type*} [Group G] {U : G → α} {h : G} :
    h ∈ leftInvariantSubgroup U ↔ ∀ g : G, U (h * g) = U g :=
  Iff.rfl

/-- Under the left-regular group action `(h • f) g = f (h⁻¹ * g)` on `G → α`, the subgroup
`leftInvariantSubgroup U` coincides with `MulAction.stabilizer G U`. -/
theorem leftInvariantSubgroup_eq_stabilizer {G α : Type*} [Group G] [MulAction G (G → α)]
    (hsmul : ∀ (h : G) (f : G → α) (g : G), (h • f) g = f (h⁻¹ * g)) (U : G → α) :
    leftInvariantSubgroup U = MulAction.stabilizer G U := by
  ext h
  rw [MulAction.mem_stabilizer_iff, funext_iff]
  simp_rw [hsmul]
  rw [← Subgroup.inv_mem_iff (H := leftInvariantSubgroup U), mem_leftInvariantSubgroup_iff]

/-- Subset characterization for `leftInvariantSubgroup U`. -/
theorem subset_leftInvariantSubgroup_iff {G α : Type*} [Group G] {P : Set G} {U : G → α} :
    P ⊆ (leftInvariantSubgroup U : Set G) ↔ ∀ p ∈ P, ∀ g : G, U (p * g) = U g :=
  Iff.rfl

/-- Subgroup-closure containment characterization for `leftInvariantSubgroup U`. -/
theorem closure_le_leftInvariantSubgroup_iff {G α : Type*} [Group G] {P : Set G} {U : G → α} :
    Subgroup.closure P ≤ leftInvariantSubgroup U ↔ ∀ p ∈ P, ∀ g : G, U (p * g) = U g := by
  rw [Subgroup.closure_le, subset_leftInvariantSubgroup_iff]

/-- If `U = V`, `U` is left-invariant under `P₀`, and `V` is left-invariant under `Q₀`, then the
subgroup generated by `P₀ ∪ Q₀` is contained in `leftInvariantSubgroup U`. -/
theorem closure_union_le_leftInvariantSubgroup {G α : Type*} [Group G] {P₀ Q₀ : Set G}
    {U V : G → α} (hUV : U = V) (hP : ∀ p ∈ P₀, ∀ g : G, U (p * g) = U g)
    (hQ : ∀ q ∈ Q₀, ∀ g : G, V (q * g) = V g) :
    Subgroup.closure (P₀ ∪ Q₀) ≤ leftInvariantSubgroup U := by
  rw [closure_le_leftInvariantSubgroup_iff]
  rintro x (hxP | hxQ) g
  · exact hP x hxP g
  · rw [hUV]
    exact hQ x hxQ g

/-- Every element of a subgroup `Γ ≤ Subgroup.closure (P₀ ∪ Q₀)` left-stabilizes `U` whenever
`U = V`, `U` is left-invariant under `P₀`, and `V` is left-invariant under `Q₀`. -/
theorem leftInvariant_of_mem_of_le_closure_union {G α : Type*} [Group G] {P₀ Q₀ : Set G}
    {U V : G → α} (hUV : U = V) (hP : ∀ p ∈ P₀, ∀ g : G, U (p * g) = U g)
    (hQ : ∀ q ∈ Q₀, ∀ g : G, V (q * g) = V g) {Γ : Subgroup G}
    (hΓ : Γ ≤ Subgroup.closure (P₀ ∪ Q₀)) {γ : G} (hγ : γ ∈ Γ) (g : G) :
    U (γ * g) = U g :=
  closure_union_le_leftInvariantSubgroup hUV hP hQ (hΓ hγ) g

/-- Left-translation invariance is preserved under postcomposition. -/
theorem leftInvariantSubgroup_le_comp {G α β : Type*} [Group G] (φ : α → β) (U : G → α) :
    leftInvariantSubgroup U ≤ leftInvariantSubgroup (φ ∘ U) := fun _ hh g ↦
  congrArg φ (hh g)

/-- Postcomposition with an injective map preserves `leftInvariantSubgroup` identically. -/
theorem leftInvariantSubgroup_comp_of_injective {G α β : Type*} [Group G] {φ : α → β}
    (hφ : Function.Injective φ) (U : G → α) :
    leftInvariantSubgroup (φ ∘ U) = leftInvariantSubgroup U := by
  ext h
  simp only [mem_leftInvariantSubgroup_iff, Function.comp_apply, hφ.eq_iff]

/-- Every constant function on `G` is left-invariant under the full group `G`. -/
@[simp]
theorem leftInvariantSubgroup_const {G α : Type*} [Group G] (a : α) :
    leftInvariantSubgroup (fun _ : G ↦ a) = ⊤ := by
  ext h
  simp [mem_leftInvariantSubgroup_iff]

/-- The identity map on `G` has trivial left-translation stabilizer `⊥`. -/
@[simp]
theorem leftInvariantSubgroup_id {G : Type*} [Group G] :
    leftInvariantSubgroup (id : G → G) = ⊥ := by
  ext h
  simp only [mem_leftInvariantSubgroup_iff, id_eq, Subgroup.mem_bot]
  refine ⟨fun hh ↦ ?_, fun hh g ↦ by rw [hh, one_mul]⟩
  simpa using hh 1

end LeftInvariantSubgroup

/-! ### Meromorphic orders and pole obstructions for finite shifted products -/

section ShiftedProduct

/-- The finite shifted product `G s * ∏ j : ι, f j (s + c j)` for a function `G : ℂ → ℂ`,
complex shifts `c : ι → ℂ`, and indexed factor functions `f : ι → ℂ → ℂ`. -/
@[expose] def shiftedProduct {ι : Type*} [Fintype ι] (G : ℂ → ℂ) (c : ι → ℂ) (f : ι → ℂ → ℂ)
    (s : ℂ) : ℂ :=
  G s * ∏ j : ι, f j (s + c j)

/-- Pointwise evaluation of `shiftedProduct G c f` at `s : ℂ`. -/
@[simp, grind =]
theorem shiftedProduct_apply {ι : Type*} [Fintype ι] (G : ℂ → ℂ) (c : ι → ℂ) (f : ι → ℂ → ℂ)
    (s : ℂ) :
    shiftedProduct G c f s = G s * ∏ j : ι, f j (s + c j) :=
  rfl

private lemma re_le_re_sub_add {s₀ a b : ℂ} (hab : a.re ≤ b.re) :
    s₀.re ≤ (s₀ - a + b).re := by
  simp only [Complex.add_re, Complex.sub_re]
  linarith

/-- Additivity of `meromorphicOrderAt` for `shiftedProduct G c f` at an arbitrary `s₀ : ℂ`. -/
theorem meromorphicOrderAt_shiftedProduct {ι : Type*} [Fintype ι] {G : ℂ → ℂ} {c : ι → ℂ}
    {f : ι → ℂ → ℂ} {s₀ : ℂ} (hG : MeromorphicAt G s₀)
    (hf : ∀ j : ι, MeromorphicAt (f j) (s₀ + c j)) :
    meromorphicOrderAt (shiftedProduct G c f) s₀ =
      meromorphicOrderAt G s₀ + ∑ j : ι, meromorphicOrderAt (f j) (s₀ + c j) := by
  have hshift : ∀ j ∈ (Finset.univ : Finset ι), MeromorphicAt (fun s : ℂ ↦ f j (s + c j)) s₀ :=
    fun j _ ↦ MeromorphicAt.comp_analyticAt (f := f j) (g := fun s : ℂ ↦ s + c j) (hf j)
      (analyticAt_id.add analyticAt_const)
  have hfn : shiftedProduct G c f = G * fun s ↦ ∏ j : ι, f j (s + c j) :=
    funext (shiftedProduct_apply G c f)
  rw [hfn, meromorphicOrderAt_mul hG (MeromorphicAt.fun_prod hshift),
    meromorphicOrderAt_fun_prod hshift]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt

/-- Isolated factor order at `s₀ - c j₀`: if `G` is analytic and nonvanishing at `s₀ - c j₀`,
each `f j` is meromorphic at `s₀ - c j₀ + c j`, and every `j ≠ j₀` has meromorphic order `0` at
`s₀ - c j₀ + c j`, then `meromorphicOrderAt (shiftedProduct G c f) (s₀ - c j₀)` equals
`meromorphicOrderAt (f j₀) s₀`. -/
theorem meromorphicOrderAt_shiftedProduct_sub {ι : Type*} [Fintype ι] {G : ℂ → ℂ} {c : ι → ℂ}
    {f : ι → ℂ → ℂ} (j₀ : ι) (s₀ : ℂ)
    (hG_an : AnalyticAt ℂ G (s₀ - c j₀)) (hG_ne : G (s₀ - c j₀) ≠ 0)
    (hf : ∀ j : ι, MeromorphicAt (f j) (s₀ - c j₀ + c j))
    (hzero : ∀ j : ι, j ≠ j₀ → meromorphicOrderAt (f j) (s₀ - c j₀ + c j) = (0 : ℤ)) :
    meromorphicOrderAt (shiftedProduct G c f) (s₀ - c j₀) = meromorphicOrderAt (f j₀) s₀ := by
  classical
  rw [meromorphicOrderAt_shiftedProduct hG_an.meromorphicAt hf]
  have hG_ord : meromorphicOrderAt G (s₀ - c j₀) = 0 := by
    rw [hG_an.meromorphicOrderAt_eq, hG_an.analyticOrderAt_eq_zero.mpr hG_ne]
    rfl
  rw [hG_ord, zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), sub_add_cancel]
  have hrest :
      ∑ j ∈ Finset.univ.erase j₀, meromorphicOrderAt (f j) (s₀ - c j₀ + c j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ (hzero j (Finset.ne_of_mem_erase hj)).trans WithTop.coe_zero
  rw [hrest, add_zero]

/-- If `f j₀` has negative meromorphic order at `s₀` and the remaining factors have order `0` at
`s₀ - c j₀ + c j` while `G` is analytic and nonvanishing at `s₀ - c j₀`, then
`shiftedProduct G c f` is not analytic at `s₀ - c j₀`. -/
theorem not_analyticAt_shiftedProduct_of_order_neg {ι : Type*} [Fintype ι] {G : ℂ → ℂ}
    {c : ι → ℂ} {f : ι → ℂ → ℂ} (j₀ : ι) (s₀ : ℂ)
    (hG_an : AnalyticAt ℂ G (s₀ - c j₀)) (hG_ne : G (s₀ - c j₀) ≠ 0)
    (hf : ∀ j : ι, MeromorphicAt (f j) (s₀ - c j₀ + c j))
    (hpole : meromorphicOrderAt (f j₀) s₀ < (0 : WithTop ℤ))
    (hzero : ∀ j : ι, j ≠ j₀ → meromorphicOrderAt (f j) (s₀ - c j₀ + c j) = (0 : ℤ)) :
    ¬ AnalyticAt ℂ (shiftedProduct G c f) (s₀ - c j₀) := by
  intro han
  have hnonneg : (0 : WithTop ℤ) ≤ meromorphicOrderAt (shiftedProduct G c f) (s₀ - c j₀) :=
    han.meromorphicOrderAt_nonneg
  rw [meromorphicOrderAt_shiftedProduct_sub j₀ s₀ hG_an hG_ne hf hzero] at hnonneg
  exact absurd hnonneg (not_le_of_gt hpole)

/-- Under the hypotheses of `not_analyticAt_shiftedProduct_of_order_neg`, `shiftedProduct G c f` is
not entire on `ℂ`. -/
theorem not_differentiable_shiftedProduct_of_order_neg {ι : Type*} [Fintype ι] {G : ℂ → ℂ}
    {c : ι → ℂ} {f : ι → ℂ → ℂ} (j₀ : ι) (s₀ : ℂ)
    (hG_an : AnalyticAt ℂ G (s₀ - c j₀)) (hG_ne : G (s₀ - c j₀) ≠ 0)
    (hf : ∀ j : ι, MeromorphicAt (f j) (s₀ - c j₀ + c j))
    (hpole : meromorphicOrderAt (f j₀) s₀ < (0 : WithTop ℤ))
    (hzero : ∀ j : ι, j ≠ j₀ → meromorphicOrderAt (f j) (s₀ - c j₀ + c j) = (0 : ℤ)) :
    ¬ Differentiable ℂ (shiftedProduct G c f) := fun hdiff ↦
  not_analyticAt_shiftedProduct_of_order_neg j₀ s₀ hG_an hG_ne hf hpole hzero
    (hdiff.analyticAt (s₀ - c j₀))

/-- Minimal-real-part order transfer: if `(c j₀).re ≤ (c j).re` for all `j : ι` and every
off-index factor `f j` (`j ≠ j₀`) has meromorphic order `0` on `{w : ℂ | s₀.re ≤ w.re}`, then
`meromorphicOrderAt (shiftedProduct G c f) (s₀ - c j₀) = meromorphicOrderAt (f j₀) s₀`. -/
theorem meromorphicOrderAt_shiftedProduct_of_min_re {ι : Type*} [Fintype ι] {G : ℂ → ℂ}
    {c : ι → ℂ} {f : ι → ℂ → ℂ} (j₀ : ι) (s₀ : ℂ)
    (hmin : ∀ j : ι, (c j₀).re ≤ (c j).re)
    (hG_an : AnalyticAt ℂ G (s₀ - c j₀)) (hG_ne : G (s₀ - c j₀) ≠ 0)
    (hf : ∀ j : ι, MeromorphicAt (f j) (s₀ - c j₀ + c j))
    (hzero : ∀ j : ι, j ≠ j₀ → ∀ w : ℂ, s₀.re ≤ w.re → meromorphicOrderAt (f j) w = (0 : ℤ)) :
    meromorphicOrderAt (shiftedProduct G c f) (s₀ - c j₀) = meromorphicOrderAt (f j₀) s₀ :=
  meromorphicOrderAt_shiftedProduct_sub j₀ s₀ hG_an hG_ne hf fun j hj ↦
    hzero j hj (s₀ - c j₀ + c j) (re_le_re_sub_add (hmin j))

/-- Minimal-real-part non-analyticity obstruction at `s₀ - c j₀`. -/
theorem not_analyticAt_shiftedProduct_of_min_re {ι : Type*} [Fintype ι] {G : ℂ → ℂ}
    {c : ι → ℂ} {f : ι → ℂ → ℂ} (j₀ : ι) (s₀ : ℂ)
    (hmin : ∀ j : ι, (c j₀).re ≤ (c j).re)
    (hG_an : AnalyticAt ℂ G (s₀ - c j₀)) (hG_ne : G (s₀ - c j₀) ≠ 0)
    (hf : ∀ j : ι, MeromorphicAt (f j) (s₀ - c j₀ + c j))
    (hpole : meromorphicOrderAt (f j₀) s₀ < (0 : WithTop ℤ))
    (hzero : ∀ j : ι, j ≠ j₀ → ∀ w : ℂ, s₀.re ≤ w.re → meromorphicOrderAt (f j) w = (0 : ℤ)) :
    ¬ AnalyticAt ℂ (shiftedProduct G c f) (s₀ - c j₀) :=
  not_analyticAt_shiftedProduct_of_order_neg j₀ s₀ hG_an hG_ne hf hpole fun j hj ↦
    hzero j hj (s₀ - c j₀ + c j) (re_le_re_sub_add (hmin j))

/-- Minimal-real-part non-entireness obstruction for `shiftedProduct G c f`. -/
theorem not_differentiable_shiftedProduct_of_min_re {ι : Type*} [Fintype ι] {G : ℂ → ℂ}
    {c : ι → ℂ} {f : ι → ℂ → ℂ} (j₀ : ι) (s₀ : ℂ)
    (hmin : ∀ j : ι, (c j₀).re ≤ (c j).re)
    (hG_an : AnalyticAt ℂ G (s₀ - c j₀)) (hG_ne : G (s₀ - c j₀) ≠ 0)
    (hf : ∀ j : ι, MeromorphicAt (f j) (s₀ - c j₀ + c j))
    (hpole : meromorphicOrderAt (f j₀) s₀ < (0 : WithTop ℤ))
    (hzero : ∀ j : ι, j ≠ j₀ → ∀ w : ℂ, s₀.re ≤ w.re → meromorphicOrderAt (f j) w = (0 : ℤ)) :
    ¬ Differentiable ℂ (shiftedProduct G c f) :=
  not_differentiable_shiftedProduct_of_order_neg j₀ s₀ hG_an hG_ne hf hpole fun j hj ↦
    hzero j hj (s₀ - c j₀ + c j) (re_le_re_sub_add (hmin j))

/-- Index-cardinality collapse from shifted pole obstructions: if `ι` is finite and nonempty and
`2 ≤ Fintype.card ι` implies that every minimal-real-part index `j₀ : ι` admits an entire
`shiftedProduct G c f` satisfying the point-order pole hypotheses at `s₀ - c j₀`, then
`Fintype.card ι = 1`. -/
theorem card_eq_one_of_forall_min_re_entire_shiftedProduct {ι : Type*} [Fintype ι] [Nonempty ι]
    (c : ι → ℂ) (s₀ : ℂ)
    (htwist : 2 ≤ Fintype.card ι → ∀ j₀ : ι, (∀ j : ι, (c j₀).re ≤ (c j).re) →
      ∃ (G : ℂ → ℂ) (f : ι → ℂ → ℂ),
        AnalyticAt ℂ G (s₀ - c j₀) ∧ G (s₀ - c j₀) ≠ 0 ∧
        (∀ j : ι, MeromorphicAt (f j) (s₀ - c j₀ + c j)) ∧
        meromorphicOrderAt (f j₀) s₀ < (0 : WithTop ℤ) ∧
        (∀ j : ι, j ≠ j₀ → meromorphicOrderAt (f j) (s₀ - c j₀ + c j) = (0 : ℤ)) ∧
        Differentiable ℂ (shiftedProduct G c f)) :
    Fintype.card ι = 1 := by
  by_contra hne
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  have hcard : 2 ≤ Fintype.card ι := by omega
  obtain ⟨j₀, -, hj₀_min⟩ := Finset.exists_min_image Finset.univ (fun j : ι ↦ (c j).re)
    Finset.univ_nonempty
  obtain ⟨G, f, hG_an, hG_ne, hf, hpole, hzero, hentire⟩ :=
    htwist hcard j₀ fun j ↦ hj₀_min j (Finset.mem_univ j)
  exact not_differentiable_shiftedProduct_of_order_neg j₀ s₀ hG_an hG_ne hf hpole hzero hentire

end ShiftedProduct

end PaperLib.NumberTheory.Langlands

end
