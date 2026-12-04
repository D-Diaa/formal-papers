/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Convex.Polytope.BinaryScalarProduct
public import PaperLib.Geometry.Convex.Polytope.SignedHypercube

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Maximal Binary Scalar Product Pairs, Hyperplane Slices, and Orthogonality Bounds

This module develops the Galois duality, hyperplane slice symmetries, lexicographic pivot
normalization, and complementary subspace-dimension bounds for finite binary scalar product pairs
in finite-dimensional real inner product spaces (Kupavskii and Weltge, *J. Combin. Theory Ser. B*
**156** (2022), Section 2; Kupavskii and Tsarev, *European J. Combin.* **135** (2026), Section 2.1):

1. **Binary dual sets and maximal pairs** (`Convex.binaryDualFinset`,
   `Convex.IsMaximalInnerBinaryPair`, `Convex.exists_maximalInnerBinaryPair_superset`): for any
   spanning finite set `A ⊆ E`, the dual binary locus `{x ∈ E | ∀ a ∈ A, ⟪a, x⟫ ∈ {0, 1}}` is
   finite, and iterating it twice embeds any spanning binary scalar product pair into an
   inclusion-maximal spanning pair.
2. **Hyperplane slices and normalized optimal pivots** (`Convex.binarySliceZero`,
   `Convex.binarySliceOne`, `Convex.exists_optimal_maximalInnerBinaryPair`): translating `A` by an
   element of `A` and negating the corresponding half of `B` preserves cardinalities, spanning,
   maximality, and unordered slice affine dimensions, yielding a nonzero pivot `b_d ∈ B` maximizing
   `max(dim A₀, dim A₁)`, breaking ties by minimizing `min(|A₀|, |A₁|)`, and normalized so that
   `|A₁| ≤ |A₀|`.
3. **Subspace restriction and orthogonal dimension bounds** (`Convex.exists_submodule_binaryPair`,
   `Convex.card_le_two_pow_finrank_vectorSpan_of_innerPair`,
   `Convex.card_le_two_pow_finrank_span_of_signFlip`,
   `Convex.finrank_vectorSpan_add_finrank_span_le`,
   `Convex.finrank_vectorSpan_insert_gt_of_inner_ne`): establishes Inequality 3 of
   Kupavskii–Weltge (`|A_i| ≤ 2 ^ dim A_i`, `|B_i| ≤ 2 ^ dim(span B_i)`, and
   `dim A_i + dim(span B_i) ≤ d`) and strict affine-dimension growth across hyperplanes.

## Main declarations

- `Convex.IsMaximalInnerBinaryPair`, `Convex.isMaximalInnerBinaryPair_def`,
  `Convex.isMaximalInnerBinaryPair_iff`, `Convex.binaryDualFinset`,
  `Convex.exists_maximalInnerBinaryPair_superset`.
- `Convex.binarySliceZero`, `Convex.binarySliceOne`,
  `Convex.exists_optimal_maximalInnerBinaryPair`.
- `Convex.exists_submodule_binaryPair`,
  `Convex.card_le_two_pow_finrank_vectorSpan_of_innerPair`,
  `Convex.card_le_two_pow_finrank_span_of_signFlip`,
  `Convex.finrank_vectorSpan_add_finrank_span_le`,
  `Convex.finrank_vectorSpan_insert_gt_of_inner_ne`.
-/

public section

open scoped RealInnerProductSpace

namespace Convex

/-! ### 1. Binary duals and inclusion-maximal binary scalar product pairs -/

section BinaryDual

/-- Two sets `A, B ⊆ E` form an **inclusion-maximal inner binary scalar product pair** if each set
is the exact `{0, 1}`-inner-product dual of the other. -/
def IsMaximalInnerBinaryPair (𝕜 : Type*) {E : Type*} [Zero 𝕜] [One 𝕜] [Inner 𝕜 E]
    (A B : Set E) : Prop :=
  (∀ x : E, x ∈ A ↔ ∀ b ∈ B, inner 𝕜 x b = 0 ∨ inner 𝕜 x b = 1) ∧
    (∀ y : E, y ∈ B ↔ ∀ a ∈ A, inner 𝕜 a y = 0 ∨ inner 𝕜 a y = 1)

/-- Definitional expansion of `Convex.IsMaximalInnerBinaryPair`. -/
theorem isMaximalInnerBinaryPair_def (𝕜 : Type*) {E : Type*} [Zero 𝕜] [One 𝕜] [Inner 𝕜 E]
    (A B : Set E) :
    IsMaximalInnerBinaryPair 𝕜 A B =
      ((∀ x : E, x ∈ A ↔ ∀ b ∈ B, inner 𝕜 x b = 0 ∨ inner 𝕜 x b = 1) ∧
        (∀ y : E, y ∈ B ↔ ∀ a ∈ A, inner 𝕜 a y = 0 ∨ inner 𝕜 a y = 1)) := by
  unfold IsMaximalInnerBinaryPair
  rfl

/-- Elementwise characterization of `Convex.IsMaximalInnerBinaryPair`. -/
@[simp, grind =]
theorem isMaximalInnerBinaryPair_iff (𝕜 : Type*) {E : Type*} [Zero 𝕜] [One 𝕜] [Inner 𝕜 E]
    {A B : Set E} :
    IsMaximalInnerBinaryPair 𝕜 A B ↔
      (∀ x : E, x ∈ A ↔ ∀ b ∈ B, inner 𝕜 x b = 0 ∨ inner 𝕜 x b = 1) ∧
        (∀ y : E, y ∈ B ↔ ∀ a ∈ A, inner 𝕜 a y = 0 ∨ inner 𝕜 a y = 1) := by
  unfold IsMaximalInnerBinaryPair
  exact Iff.rfl

/-- Every maximal inner binary scalar product pair is an inner binary scalar product pair. -/
theorem IsMaximalInnerBinaryPair.isInnerBinaryScalarProductPair (𝕜 : Type*) {E : Type*}
    [Zero 𝕜] [One 𝕜] [Inner 𝕜 E] {A B : Set E} (h : IsMaximalInnerBinaryPair 𝕜 A B) :
    IsInnerBinaryScalarProductPair 𝕜 A B := by
  rw [isMaximalInnerBinaryPair_iff] at h
  rw [isInnerBinaryScalarProductPair_iff]
  exact fun a ha b hb ↦ (h.1 a).mp ha b hb

/-- Symmetry of `Convex.IsMaximalInnerBinaryPair` over `ℝ`. -/
theorem IsMaximalInnerBinaryPair.symm {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A B : Set E} (h : IsMaximalInnerBinaryPair ℝ A B) :
    IsMaximalInnerBinaryPair ℝ B A := by
  rw [isMaximalInnerBinaryPair_iff] at h ⊢
  refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
  · simpa [real_inner_comm] using h.2 y
  · simpa [real_inner_comm] using h.1 x

/-- In a maximal real inner binary scalar product pair, `0` belongs to the left set. -/
theorem IsMaximalInnerBinaryPair.zero_mem_left {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A B : Set E} (h : IsMaximalInnerBinaryPair ℝ A B) :
    (0 : E) ∈ A :=
  ((isMaximalInnerBinaryPair_iff ℝ).mp h).1 0 |>.mpr fun _ _ ↦ Or.inl (inner_zero_left _)

/-- In a maximal real inner binary scalar product pair, `0` belongs to the right set. -/
theorem IsMaximalInnerBinaryPair.zero_mem_right {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A B : Set E} (h : IsMaximalInnerBinaryPair ℝ A B) :
    (0 : E) ∈ B :=
  h.symm.zero_mem_left

/-- If `A` spans `E` and `(A, B)` is an inner binary scalar product pair, then no nonzero element of
`B` has its negative in `B`. -/
theorem IsInnerBinaryScalarProductPair.neg_notMem_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A B : Set E} (hspanA : Submodule.span ℝ A = ⊤)
    (hpair : IsInnerBinaryScalarProductPair ℝ A B) {b : E} (hb : b ∈ B) (hb0 : b ≠ 0) :
    -b ∉ B := by
  intro hnb
  have horth : ∀ a ∈ A, ⟪a, b⟫ = 0 := fun a ha ↦ by
    have h1 := (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a ha b hb
    have h2 := (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a ha (-b) hnb
    rw [inner_neg_right] at h2
    rcases h1 with h0 | h1' <;> rcases h2 with h0' | hm1 <;> linarith
  have hall : ∀ x : E, ⟪x, b⟫ = 0 := fun x ↦ by
    have hx : x ∈ Submodule.span ℝ A := hspanA ▸ trivial
    induction hx using Submodule.span_induction with
    | mem y hy => exact horth y hy
    | zero => exact inner_zero_left b
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [real_inner_smul_left, hx, mul_zero]
  exact hb0 (inner_self_eq_zero.mp (hall b))

/-- Corollary of `IsInnerBinaryScalarProductPair.neg_notMem_right` for maximal pairs. -/
theorem IsMaximalInnerBinaryPair.neg_notMem_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A B : Set E} (hspanA : Submodule.span ℝ A = ⊤)
    (h : IsMaximalInnerBinaryPair ℝ A B) {b : E} (hb : b ∈ B) (hb0 : b ≠ 0) :
    -b ∉ B :=
  (h.isInnerBinaryScalarProductPair ℝ).neg_notMem_right hspanA hb hb0

private lemma finite_binaryDualSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Finset E} (hspan : Submodule.span ℝ (A : Set E) = ⊤) :
    {x : E | ∀ a ∈ A, ⟪a, x⟫ = 0 ∨ ⟪a, x⟫ = 1}.Finite := by
  classical
  obtain ⟨κ, a, ha_inj, hspan_a, _⟩ := exists_linearIndependent' ℝ (fun x : A ↦ (x : E))
  have : Finite κ := Finite.of_injective a ha_inj
  have hspan_top : Submodule.span ℝ (Set.range fun k : κ ↦ (a k : E)) = ⊤ := by
    have h1 : Set.range (fun k : κ ↦ (a k : E)) = Set.range ((fun x : A ↦ (x : E)) ∘ a) := rfl
    have h2 : Set.range (fun x : A ↦ (x : E)) = (A : Set E) := Subtype.range_coe
    rw [h1, hspan_a, h2, hspan]
  let S := {x : E | ∀ u ∈ A, ⟪u, x⟫ = 0 ∨ ⟪u, x⟫ = 1}
  let enc : S → (κ → Bool) := fun x k ↦ decide (⟪(a k : E), x.1⟫ = 1)
  have henc_inj : Function.Injective enc := by
    intro x₁ x₂ heq
    apply Subtype.ext
    have hbasis : ∀ k : κ, ⟪(a k : E), x₁.1 - x₂.1⟫ = 0 := fun k ↦ by
      have hk := congrFun heq k
      dsimp only [enc] at hk
      rw [inner_sub_right, sub_eq_zero]
      rcases x₁.2 (a k : E) (a k).2 with h1 | h1 <;>
        rcases x₂.2 (a k : E) (a k).2 with h2 | h2
      · exact h1.trans h2.symm
      · simp [h1, h2, zero_ne_one] at hk
      · simp [h1, h2] at hk
      · exact h1.trans h2.symm
    have hall : ∀ y : E, ⟪y, x₁.1 - x₂.1⟫ = 0 := fun y ↦ by
      have hy : y ∈ Submodule.span ℝ (Set.range fun k : κ ↦ (a k : E)) := hspan_top ▸ trivial
      induction hy using Submodule.span_induction with
      | mem z hz => obtain ⟨k, rfl⟩ := hz; exact hbasis k
      | zero => exact inner_zero_left _
      | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
      | smul c u _ hu => rw [real_inner_smul_left, hu, mul_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hall (x₁.1 - x₂.1)))
  exact Set.finite_coe_iff.mp (Finite.of_injective enc henc_inj)

/-- The finite **binary dual set** `{x ∈ E | ∀ a ∈ A, ⟪a, x⟫ ∈ {0, 1}}` associated to a spanning
finite set `A : Finset E`. -/
noncomputable def binaryDualFinset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Finset E} (hspan : Submodule.span ℝ (A : Set E) = ⊤) : Finset E :=
  (finite_binaryDualSet hspan).toFinset

/-- Membership characterization of `Convex.binaryDualFinset`. -/
@[simp, grind =]
theorem mem_binaryDualFinset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Finset E} (hspan : Submodule.span ℝ (A : Set E) = ⊤) {x : E} :
    x ∈ binaryDualFinset hspan ↔ ∀ a ∈ A, ⟪a, x⟫ = 0 ∨ ⟪a, x⟫ = 1 := by
  unfold binaryDualFinset
  simp

/-- Every spanning inner binary scalar product pair `(A, B)` is contained in an inclusion-maximal
spanning pair `(A', B')`. -/
theorem exists_maximalInnerBinaryPair_superset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A B : Finset E}
    (hspanA : Submodule.span ℝ (A : Set E) = ⊤)
    (hspanB : Submodule.span ℝ (B : Set E) = ⊤)
    (hpair : IsInnerBinaryScalarProductPair ℝ (A : Set E) (B : Set E)) :
    ∃ A' B' : Finset E,
      A ⊆ A' ∧ B ⊆ B' ∧
      Submodule.span ℝ (A' : Set E) = ⊤ ∧
      Submodule.span ℝ (B' : Set E) = ⊤ ∧
      IsMaximalInnerBinaryPair ℝ (A' : Set E) (B' : Set E) := by
  let B' : Finset E := binaryDualFinset hspanA
  have hBB' : B ⊆ B' := fun b hb ↦ (mem_binaryDualFinset hspanA).mpr fun a ha ↦
    (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a ha b hb
  have hspanB' : Submodule.span ℝ (B' : Set E) = ⊤ :=
    eq_top_iff.mpr (hspanB.symm.le.trans (Submodule.span_mono (Finset.coe_subset.mpr hBB')))
  let A' : Finset E := binaryDualFinset hspanB'
  have hAA' : A ⊆ A' := fun a ha ↦ (mem_binaryDualFinset hspanB').mpr fun b hb ↦ by
    rw [real_inner_comm]
    exact (mem_binaryDualFinset hspanA).mp hb a ha
  have hspanA' : Submodule.span ℝ (A' : Set E) = ⊤ :=
    eq_top_iff.mpr (hspanA.symm.le.trans (Submodule.span_mono (Finset.coe_subset.mpr hAA')))
  refine ⟨A', B', hAA', hBB', hspanA', hspanB', ?_⟩
  rw [isMaximalInnerBinaryPair_iff]
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · simp only [A', Finset.mem_coe, mem_binaryDualFinset]
    exact ⟨fun hx b hb ↦ by rw [real_inner_comm]; exact hx b hb,
      fun hx b hb ↦ by rw [real_inner_comm]; exact hx b hb⟩
  · simp only [B', Finset.mem_coe, mem_binaryDualFinset]
    refine ⟨fun hy a ha ↦ ?_, fun hy a ha ↦ hy a (hAA' ha)⟩
    rw [real_inner_comm]
    exact (mem_binaryDualFinset hspanB').mp ha y ((mem_binaryDualFinset hspanA).mpr hy)

end BinaryDual

/-! ### 2. Binary hyperplane slices and optimal pivot normalization -/

section SlicesAndPivot

/-- The `0`-slice `{a ∈ A | ⟪a, b⟫ = 0}` of a finite set `A` with respect to `b`. -/
noncomputable def binarySliceZero {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Finset E) (b : E) : Finset E := by
  classical
  exact A.filter fun a ↦ ⟪a, b⟫ = 0

/-- The `1`-slice `{a ∈ A | ⟪a, b⟫ = 1}` of a finite set `A` with respect to `b`. -/
noncomputable def binarySliceOne {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Finset E) (b : E) : Finset E := by
  classical
  exact A.filter fun a ↦ ⟪a, b⟫ = 1

/-- Membership characterization of `Convex.binarySliceZero`. -/
@[simp, grind =]
theorem mem_binarySliceZero {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Finset E} {b a : E} :
    a ∈ binarySliceZero A b ↔ a ∈ A ∧ ⟪a, b⟫ = 0 := by
  unfold binarySliceZero
  classical
  exact Finset.mem_filter

/-- Membership characterization of `Convex.binarySliceOne`. -/
@[simp, grind =]
theorem mem_binarySliceOne {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Finset E} {b a : E} :
    a ∈ binarySliceOne A b ↔ a ∈ A ∧ ⟪a, b⟫ = 1 := by
  unfold binarySliceOne
  classical
  exact Finset.mem_filter

/-- Disjointness of `binarySliceZero A b` and `binarySliceOne A b`. -/
theorem disjoint_binarySliceZero_binarySliceOne {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : Finset E) (b : E) :
    Disjoint (binarySliceZero A b) (binarySliceOne A b) := by
  rw [Finset.disjoint_left]
  intro a h0 h1
  have eq0 := (mem_binarySliceZero.mp h0).2
  have eq1 := (mem_binarySliceOne.mp h1).2
  linarith

/-- Partition cardinality identity `|A₀(b)| + |A₁(b)| = |A|` when `b` has `{0, 1}` inner products
with `A`. -/
theorem card_binarySliceZero_add_card_binarySliceOne {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A : Finset E} {b : E}
    (hbin : ∀ a ∈ A, ⟪a, b⟫ = 0 ∨ ⟪a, b⟫ = 1) :
    (binarySliceZero A b).card + (binarySliceOne A b).card = A.card := by
  classical
  have hunion : binarySliceZero A b ∪ binarySliceOne A b = A := by
    ext a
    simp only [Finset.mem_union, mem_binarySliceZero, mem_binarySliceOne]
    refine ⟨fun h ↦ h.elim And.left And.left, fun ha ↦ ?_⟩
    rcases hbin a ha with h0 | h1
    · exact Or.inl ⟨ha, h0⟩
    · exact Or.inr ⟨ha, h1⟩
  rw [← Finset.card_union_of_disjoint (disjoint_binarySliceZero_binarySliceOne A b), hunion]

/-- If `A` spans `E` and `b ≠ 0` has `{0, 1}` inner products with `A`, then `binarySliceOne A b`
is nonempty. -/
theorem binarySliceOne_nonempty_of_span_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A : Finset E} {b : E}
    (hspanA : Submodule.span ℝ (A : Set E) = ⊤)
    (hbin : ∀ a ∈ A, ⟪a, b⟫ = 0 ∨ ⟪a, b⟫ = 1) (hb : b ≠ 0) :
    (binarySliceOne A b).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have horth : ∀ a ∈ A, ⟪a, b⟫ = 0 := fun a ha ↦
    (hbin a ha).resolve_right fun h1 ↦ by
      have : a ∈ binarySliceOne A b := mem_binarySliceOne.mpr ⟨ha, h1⟩
      simp [hne] at this
  have hall : ∀ x : E, ⟪x, b⟫ = 0 := fun x ↦ by
    have hx : x ∈ Submodule.span ℝ (A : Set E) := hspanA ▸ trivial
    induction hx using Submodule.span_induction with
    | mem y hy => exact horth y hy
    | zero => exact inner_zero_left b
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [real_inner_smul_left, hx, mul_zero]
  exact hb (inner_self_eq_zero.mp (hall b))

private noncomputable def shiftLeftSet {E : Type*} [AddGroup E] [DecidableEq E]
    (A : Finset E) (a₀ : E) : Finset E :=
  A.image fun a ↦ a - a₀

private noncomputable def flipRightMap {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a₀ b : E) : E :=
  if ⟪a₀, b⟫ = 0 then b else -b

private lemma vectorSpan_shiftLeftSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] (S : Finset E) (a₀ : E) :
    vectorSpan ℝ ((S.image fun a ↦ a - a₀ : Finset E) : Set E) = vectorSpan ℝ (S : Set E) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · simp
  · rw [Finset.coe_image, vectorSpan_eq_span_vsub_set_right ℝ hs₀,
      vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_image_of_mem (fun a ↦ a - a₀) hs₀)]
    congr 1
    ext v
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, by simp only [vsub_eq_sub]; abel⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a - a₀, Set.mem_image_of_mem _ ha, by simp only [vsub_eq_sub]; abel⟩

private lemma shift_flip_preserves_maximal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [DecidableEq E] {A B : Finset E}
    (hspanA : Submodule.span ℝ (A : Set E) = ⊤)
    (hspanB : Submodule.span ℝ (B : Set E) = ⊤)
    (hmax : IsMaximalInnerBinaryPair ℝ (A : Set E) (B : Set E))
    {a₀ : E} (ha₀ : a₀ ∈ A) :
    let A₁ := shiftLeftSet A a₀
    let B₁ := B.image (flipRightMap a₀)
    A₁.card = A.card ∧ B₁.card = B.card ∧
      Submodule.span ℝ (A₁ : Set E) = ⊤ ∧
      Submodule.span ℝ (B₁ : Set E) = ⊤ ∧
      IsMaximalInnerBinaryPair ℝ (A₁ : Set E) (B₁ : Set E) ∧
      (∀ b ∈ B, flipRightMap a₀ b ∈ B₁ ∧ (b ≠ 0 → flipRightMap a₀ b ≠ 0) ∧
        ((⟪a₀, b⟫ = 0 →
          binarySliceZero A₁ (flipRightMap a₀ b) = shiftLeftSet (binarySliceZero A b) a₀ ∧
          binarySliceOne A₁ (flipRightMap a₀ b) = shiftLeftSet (binarySliceOne A b) a₀) ∧
        (⟪a₀, b⟫ = 1 →
          binarySliceZero A₁ (flipRightMap a₀ b) = shiftLeftSet (binarySliceOne A b) a₀ ∧
          binarySliceOne A₁ (flipRightMap a₀ b) = shiftLeftSet (binarySliceZero A b) a₀))) ∧
      (∀ b' ∈ B₁, ∃ b ∈ B, flipRightMap a₀ b = b') := by
  intro A₁ B₁
  have hpair := hmax.isInnerBinaryScalarProductPair ℝ
  have ha₀_bin : ∀ b ∈ B, ⟪a₀, b⟫ = 0 ∨ ⟪a₀, b⟫ = 1 :=
    fun b hb ↦ (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a₀ ha₀ b hb
  have hshift_inj : Function.Injective (fun a : E ↦ a - a₀) := sub_left_injective
  have hflip_inj : Set.InjOn (flipRightMap a₀) (B : Set E) := by
    intro b₁ hb₁ b₂ hb₂ heq
    dsimp only [flipRightMap] at heq
    split_ifs at heq with h1 h2 h2
    · exact heq
    · exfalso
      have hb₂_1 : ⟪a₀, b₂⟫ = 1 := (ha₀_bin b₂ hb₂).resolve_left h2
      have := congrArg (fun x ↦ ⟪a₀, x⟫) heq
      rw [h1, inner_neg_right, hb₂_1] at this
      linarith
    · exfalso
      have hb₁_1 : ⟪a₀, b₁⟫ = 1 := (ha₀_bin b₁ hb₁).resolve_left h1
      have := congrArg (fun x ↦ ⟪a₀, x⟫) heq
      rw [h2, inner_neg_right, hb₁_1] at this
      linarith
    · exact neg_injective heq
  have hcardA : A₁.card = A.card := Finset.card_image_of_injective _ hshift_inj
  have hcardB : B₁.card = B.card := Finset.card_image_of_injOn hflip_inj
  have h0A : (0 : E) ∈ A := hmax.zero_mem_left
  have hspanA₁ : Submodule.span ℝ (A₁ : Set E) = ⊤ := by
    rw [eq_top_iff, ← hspanA, Submodule.span_le]
    intro a ha
    have hna₀ : -a₀ ∈ A₁ := Finset.mem_image.mpr ⟨0, h0A, zero_sub a₀⟩
    have ha_sub : a - a₀ ∈ A₁ := Finset.mem_image_of_mem _ ha
    have heq : a = (a - a₀) - (-a₀) := by abel
    rw [heq]
    exact Submodule.sub_mem _ (Submodule.subset_span ha_sub) (Submodule.subset_span hna₀)
  have hspanB₁ : Submodule.span ℝ (B₁ : Set E) = ⊤ := by
    rw [eq_top_iff, ← hspanB, Submodule.span_le]
    intro b hb
    have hmem : flipRightMap a₀ b ∈ B₁ := Finset.mem_image_of_mem _ hb
    dsimp only [flipRightMap] at hmem
    split_ifs at hmem with h0
    · exact Submodule.subset_span hmem
    · rw [show b = -(-b) from (neg_neg b).symm]
      exact Submodule.neg_mem _ (Submodule.subset_span hmem)
  have hinner_eq : ∀ (x : E) (b : E), b ∈ B →
      ((⟪x - a₀, flipRightMap a₀ b⟫ = 0 ∨ ⟪x - a₀, flipRightMap a₀ b⟫ = 1) ↔
        (⟪x, b⟫ = 0 ∨ ⟪x, b⟫ = 1)) := by
    intro x b hb
    rcases ha₀_bin b hb with h0 | h1
    · simp [flipRightMap, h0, inner_sub_left]
    · simp only [flipRightMap, h1, one_ne_zero, ↓reduceIte, inner_neg_right, inner_sub_left]
      constructor <;> (rintro (h | h); (right; linarith); (left; linarith))
  have hmax₁ : IsMaximalInnerBinaryPair ℝ (A₁ : Set E) (B₁ : Set E) := by
    rw [isMaximalInnerBinaryPair_iff]
    have hmax_iff := (isMaximalInnerBinaryPair_iff ℝ).mp hmax
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · constructor
      · rintro hx b' hb'
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb')
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        exact (hinner_eq a b hb).mpr ((hmax_iff.1 a).mp ha b hb)
      · intro hx
        have hx_add : x + a₀ ∈ (A : Set E) := (hmax_iff.1 (x + a₀)).mpr fun b hb ↦ by
          have hb' : flipRightMap a₀ b ∈ B₁ := Finset.mem_image_of_mem _ hb
          have h1 := hx (flipRightMap a₀ b) hb'
          rw [show x = (x + a₀) - a₀ by abel] at h1
          exact (hinner_eq (x + a₀) b hb).mp h1
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x + a₀, hx_add, add_sub_cancel_right x a₀⟩)
    · constructor
      · rintro hy a' ha'
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha')
        exact (hinner_eq a b hb).mpr ((hmax_iff.2 b).mp hb a ha)
      · intro hy
        have h0_mem : -a₀ ∈ A₁ := Finset.mem_image.mpr ⟨0, h0A, zero_sub a₀⟩
        have hy_a₀ : ⟪-a₀, y⟫ = 0 ∨ ⟪-a₀, y⟫ = 1 := hy (-a₀) h0_mem
        rcases hy_a₀ with h0y | h1y
        · have ha₀y : ⟪a₀, y⟫ = 0 := by rw [inner_neg_left] at h0y; linarith
          have hyB : y ∈ (B : Set E) := (hmax_iff.2 y).mpr fun a ha ↦ by
            have h := hy (a - a₀) (Finset.mem_image_of_mem _ ha)
            rwa [inner_sub_left, ha₀y, sub_zero] at h
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨y, hyB, by simp [flipRightMap, ha₀y]⟩)
        · have ha₀_ny : ⟪a₀, -y⟫ = 1 := by
            rw [inner_neg_left] at h1y
            rw [inner_neg_right]
            linarith
          have hnyB : -y ∈ (B : Set E) := (hmax_iff.2 (-y)).mpr fun a ha ↦ by
            have h := hy (a - a₀) (Finset.mem_image_of_mem _ ha)
            rw [inner_sub_left] at h
            rw [inner_neg_right]
            have ha₀y : ⟪a₀, y⟫ = -1 := by rw [inner_neg_right] at ha₀_ny; linarith
            rw [ha₀y] at h
            rcases h with h0 | h1
            · right; linarith
            · left; linarith
          have hne0 : ⟪a₀, -y⟫ ≠ 0 := by linarith
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨-y, hnyB, by simp only [flipRightMap, hne0, ↓reduceIte, neg_neg]⟩)
  refine ⟨hcardA, hcardB, hspanA₁, hspanB₁, hmax₁, fun b hb ↦ ?_, fun b' hb' ↦ ?_⟩
  · refine ⟨Finset.mem_image_of_mem _ hb, fun hb0 ↦ ?_, ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩⟩
    · dsimp only [flipRightMap]
      split_ifs
      · exact hb0
      · exact neg_ne_zero.mpr hb0
    · refine ⟨?_, ?_⟩ <;>
      · ext x
        simp only [mem_binarySliceZero, mem_binarySliceOne, A₁, shiftLeftSet, Finset.mem_image,
          flipRightMap, h0, ↓reduceIte]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hinn⟩
          rw [inner_sub_left, h0, sub_zero] at hinn
          exact ⟨a, ⟨ha, hinn⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hinn⟩, rfl⟩
          exact ⟨⟨a, ha, rfl⟩, by rw [inner_sub_left, h0, sub_zero, hinn]⟩
    · have hne : ⟪a₀, b⟫ ≠ 0 := by linarith
      refine ⟨?_, ?_⟩
      · ext x
        simp only [mem_binarySliceZero, mem_binarySliceOne, A₁, shiftLeftSet, Finset.mem_image,
          flipRightMap, hne, ↓reduceIte, inner_neg_right]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hinn⟩
          rw [inner_sub_left, h1] at hinn
          exact ⟨a, ⟨ha, by linarith⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hinn⟩, rfl⟩
          exact ⟨⟨a, ha, rfl⟩, by rw [inner_sub_left, h1, hinn]; ring⟩
      · ext x
        simp only [mem_binarySliceZero, mem_binarySliceOne, A₁, shiftLeftSet, Finset.mem_image,
          flipRightMap, hne, ↓reduceIte, inner_neg_right]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hinn⟩
          rw [inner_sub_left, h1] at hinn
          exact ⟨a, ⟨ha, by linarith⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hinn⟩, rfl⟩
          exact ⟨⟨a, ha, rfl⟩, by rw [inner_sub_left, h1, hinn]; ring⟩
  · exact Finset.mem_image.mp hb'

/-- **Normalized Lexicographic Pivot Theorem**: every spanning inner binary scalar product pair
`(A, B)` in a real inner product space `E` of dimension `≥ 1` can be enlarged and transformed by an
affine-sign symmetry to an inclusion-maximal spanning pair `(A', B')` with `B'.card ≤ A'.card`,
`A.card * B.card ≤ A'.card * B'.card`, `min A.card B.card ≤ B'.card`, and a nonzero pivot
`b_d ∈ B'` satisfying `|A₁(b_d)| ≤ |A₀(b_d)|` that lexicographically maximizes
`max(dim A₀(b), dim A₁(b))` and then minimizes `min(|A₀(b)|, |A₁(b)|)` over `b ∈ B' \ {0}`. -/
theorem exists_optimal_maximalInnerBinaryPair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (hd : 1 ≤ Module.finrank ℝ E) {A B : Finset E}
    (hspanA : Submodule.span ℝ (A : Set E) = ⊤)
    (hspanB : Submodule.span ℝ (B : Set E) = ⊤)
    (hpair : IsInnerBinaryScalarProductPair ℝ (A : Set E) (B : Set E)) :
    ∃ (A' B' : Finset E) (b_d : E),
      Submodule.span ℝ (A' : Set E) = ⊤ ∧
      Submodule.span ℝ (B' : Set E) = ⊤ ∧
      IsMaximalInnerBinaryPair ℝ (A' : Set E) (B' : Set E) ∧
      A.card * B.card ≤ A'.card * B'.card ∧
      min A.card B.card ≤ B'.card ∧
      B'.card ≤ A'.card ∧
      b_d ∈ B' ∧ b_d ≠ 0 ∧
      (binarySliceOne A' b_d).card ≤ (binarySliceZero A' b_d).card ∧
      (∀ b ∈ B', b ≠ 0 →
        max (Module.finrank ℝ (vectorSpan ℝ (binarySliceZero A' b : Set E)))
            (Module.finrank ℝ (vectorSpan ℝ (binarySliceOne A' b : Set E))) ≤
          max (Module.finrank ℝ (vectorSpan ℝ (binarySliceZero A' b_d : Set E)))
              (Module.finrank ℝ (vectorSpan ℝ (binarySliceOne A' b_d : Set E)))) ∧
      (∀ b ∈ B', b ≠ 0 →
        max (Module.finrank ℝ (vectorSpan ℝ (binarySliceZero A' b : Set E)))
            (Module.finrank ℝ (vectorSpan ℝ (binarySliceOne A' b : Set E))) =
          max (Module.finrank ℝ (vectorSpan ℝ (binarySliceZero A' b_d : Set E)))
              (Module.finrank ℝ (vectorSpan ℝ (binarySliceOne A' b_d : Set E))) →
        (binarySliceOne A' b_d).card ≤
          min (binarySliceZero A' b).card (binarySliceOne A' b).card) := by
  classical
  obtain ⟨A₁, B₁, hAA₁, hBB₁, hspanA₁, hspanB₁, hmax₁⟩ :=
    exists_maximalInnerBinaryPair_superset hspanA hspanB hpair
  have hcard_mul₁ : A.card * B.card ≤ A₁.card * B₁.card :=
    Nat.mul_le_mul (Finset.card_le_card hAA₁) (Finset.card_le_card hBB₁)
  have hmin₁ : min A.card B.card ≤ min A₁.card B₁.card :=
    min_le_min (Finset.card_le_card hAA₁) (Finset.card_le_card hBB₁)
  obtain ⟨A₂, B₂, hspanA₂, hspanB₂, hmax₂, hmul₂, hmin₂, hBA₂⟩ :
      ∃ A₂ B₂ : Finset E,
        Submodule.span ℝ (A₂ : Set E) = ⊤ ∧
        Submodule.span ℝ (B₂ : Set E) = ⊤ ∧
        IsMaximalInnerBinaryPair ℝ (A₂ : Set E) (B₂ : Set E) ∧
        A.card * B.card ≤ A₂.card * B₂.card ∧
        min A.card B.card ≤ B₂.card ∧ B₂.card ≤ A₂.card := by
    by_cases hle : B₁.card ≤ A₁.card
    · exact ⟨A₁, B₁, hspanA₁, hspanB₁, hmax₁, hcard_mul₁,
        hmin₁.trans (min_eq_right hle).le, hle⟩
    · refine ⟨B₁, A₁, hspanB₁, hspanA₁, hmax₁.symm, ?_, ?_, by omega⟩
      · rw [Nat.mul_comm B₁.card]; exact hcard_mul₁
      · exact hmin₁.trans (min_le_left _ _)
  let φ : Finset E → E → ℕ := fun S b ↦
    max (Module.finrank ℝ (vectorSpan ℝ (binarySliceZero S b : Set E)))
        (Module.finrank ℝ (vectorSpan ℝ (binarySliceOne S b : Set E)))
  let μ : Finset E → E → ℕ := fun S b ↦
    min (binarySliceZero S b).card (binarySliceOne S b).card
  let Bnz : Finset E := B₂.erase 0
  have hBnz : Bnz.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsub : (B₂ : Set E) ⊆ ({0} : Set E) := fun x hx ↦ by
      by_cases hx0 : x = 0
      · exact Set.mem_singleton_iff.mpr hx0
      · exfalso
        have : x ∈ Bnz := Finset.mem_erase.mpr ⟨hx0, hx⟩
        simp [hemp] at this
    have hbot : Submodule.span ℝ (B₂ : Set E) ≤ ⊥ := by
      refine (Submodule.span_mono hsub).trans ?_
      simp
    have htop_bot : (⊤ : Submodule ℝ E) ≤ ⊥ := hspanB₂ ▸ hbot
    have hdim0 : Module.finrank ℝ E ≤ 0 := by
      have := Submodule.finrank_mono htop_bot
      rwa [finrank_top, finrank_bot] at this
    omega
  let maxPhi : ℕ := (Bnz.image (φ A₂)).max' (hBnz.image _)
  let Mset : Finset E := Bnz.filter fun b ↦ φ A₂ b = maxPhi
  have hMset : Mset.Nonempty := by
    obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp ((Bnz.image (φ A₂)).max'_mem (hBnz.image _))
    exact ⟨b, Finset.mem_filter.mpr ⟨hb, hbeq⟩⟩
  let minMu : ℕ := (Mset.image (μ A₂)).min' (hMset.image _)
  obtain ⟨b₀, hb₀M, hb₀_mu⟩ := Finset.mem_image.mp ((Mset.image (μ A₂)).min'_mem (hMset.image _))
  have hb₀_nz : b₀ ∈ Bnz := (Finset.mem_filter.mp hb₀M).1
  have hb₀_phi : φ A₂ b₀ = maxPhi := (Finset.mem_filter.mp hb₀M).2
  have hb₀B : b₀ ∈ B₂ := Finset.mem_of_mem_erase hb₀_nz
  have hb₀_ne : b₀ ≠ 0 := Finset.ne_of_mem_erase hb₀_nz
  have hphi_opt : ∀ b ∈ B₂, b ≠ 0 → φ A₂ b ≤ φ A₂ b₀ := fun b hb hb_ne ↦ by
    rw [hb₀_phi]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hb_ne, hb⟩))
  have hmu_opt : ∀ b ∈ B₂, b ≠ 0 → φ A₂ b = φ A₂ b₀ → μ A₂ b₀ ≤ μ A₂ b :=
    fun b hb hb_ne hpeq ↦ by
      rw [hb₀_mu]
      refine Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hb_ne, hb⟩, hpeq.trans hb₀_phi⟩))
  by_cases hcard_le : (binarySliceOne A₂ b₀).card ≤ (binarySliceZero A₂ b₀).card
  · refine ⟨A₂, B₂, b₀, hspanA₂, hspanB₂, hmax₂, hmul₂, hmin₂, hBA₂, hb₀B, hb₀_ne, hcard_le,
      hphi_opt, fun b hb hb_ne hpeq ↦ ?_⟩
    have h1 : (binarySliceOne A₂ b₀).card = μ A₂ b₀ := (min_eq_right hcard_le).symm
    rw [h1]
    exact hmu_opt b hb hb_ne hpeq
  · push Not at hcard_le
    have hb₀_bin : ∀ a ∈ A₂, ⟪a, b₀⟫ = 0 ∨ ⟪a, b₀⟫ = 1 :=
      fun a ha ↦ (isInnerBinaryScalarProductPair_iff ℝ).mp
        (hmax₂.isInnerBinaryScalarProductPair ℝ) a ha b₀ hb₀B
    obtain ⟨a₀, ha₀_one⟩ := binarySliceOne_nonempty_of_span_top hspanA₂ hb₀_bin hb₀_ne
    obtain ⟨ha₀A, ha₀_inn⟩ := mem_binarySliceOne.mp ha₀_one
    obtain ⟨hcA, hcB, hsA₃, hsB₃, hmax₃, hmap, hsurj⟩ :=
      shift_flip_preserves_maximal hspanA₂ hspanB₂ hmax₂ ha₀A
    let A₃ := shiftLeftSet A₂ a₀
    let B₃ := B₂.image (flipRightMap a₀)
    let b_d := flipRightMap a₀ b₀
    have hb₀_spec := hmap b₀ hb₀B
    have hbd_B₃ : b_d ∈ B₃ := hb₀_spec.1
    have hbd_ne : b_d ≠ 0 := hb₀_spec.2.1 hb₀_ne
    have hbd_slices := hb₀_spec.2.2.2 ha₀_inn
    have hshift_card : ∀ S : Finset E, (shiftLeftSet S a₀).card = S.card :=
      fun S ↦ Finset.card_image_of_injective _ sub_left_injective
    have hshift_dim : ∀ S : Finset E,
        Module.finrank ℝ (vectorSpan ℝ (shiftLeftSet S a₀ : Set E)) =
          Module.finrank ℝ (vectorSpan ℝ (S : Set E)) := fun S ↦ by
      dsimp only [shiftLeftSet]
      exact congrArg (fun W : Submodule ℝ E ↦ Module.finrank ℝ ↥W) (vectorSpan_shiftLeftSet S a₀)
    have hphi_inv : ∀ b ∈ B₂, φ A₃ (flipRightMap a₀ b) = φ A₂ b := fun b hb ↦ by
      have hbin_a₀ : ⟪a₀, b⟫ = 0 ∨ ⟪a₀, b⟫ = 1 :=
        (isInnerBinaryScalarProductPair_iff ℝ).mp
          (hmax₂.isInnerBinaryScalarProductPair ℝ) a₀ ha₀A b hb
      rcases hbin_a₀ with h0 | h1
      · obtain ⟨hz, ho⟩ := (hmap b hb).2.2.1 h0
        dsimp only [φ]
        rw [hz, ho, hshift_dim, hshift_dim]
      · obtain ⟨hz, ho⟩ := (hmap b hb).2.2.2 h1
        dsimp only [φ]
        rw [hz, ho, hshift_dim, hshift_dim, max_comm]
    have hmu_inv : ∀ b ∈ B₂, μ A₃ (flipRightMap a₀ b) = μ A₂ b := fun b hb ↦ by
      have hbin_a₀ : ⟪a₀, b⟫ = 0 ∨ ⟪a₀, b⟫ = 1 :=
        (isInnerBinaryScalarProductPair_iff ℝ).mp
          (hmax₂.isInnerBinaryScalarProductPair ℝ) a₀ ha₀A b hb
      rcases hbin_a₀ with h0 | h1
      · obtain ⟨hz, ho⟩ := (hmap b hb).2.2.1 h0
        dsimp only [μ]
        rw [hz, ho, hshift_card, hshift_card]
      · obtain ⟨hz, ho⟩ := (hmap b hb).2.2.2 h1
        dsimp only [μ]
        rw [hz, ho, hshift_card, hshift_card, min_comm]
    have hbd_le : (binarySliceOne A₃ b_d).card ≤ (binarySliceZero A₃ b_d).card := by
      rw [hbd_slices.1, hbd_slices.2, hshift_card, hshift_card]
      omega
    refine ⟨A₃, B₃, b_d, hsA₃, hsB₃, hmax₃, ?_, ?_, ?_, hbd_B₃, hbd_ne, hbd_le, ?_, ?_⟩
    · rwa [hcA, hcB]
    · rwa [hcB]
    · rwa [hcA, hcB]
    · intro b' hb' hb'_ne
      obtain ⟨b, hb, rfl⟩ := hsurj b' hb'
      have hb_ne : b ≠ 0 := fun h0 ↦ hb'_ne (by simp [flipRightMap, h0])
      change φ A₃ (flipRightMap a₀ b) ≤ φ A₃ b_d
      rw [hphi_inv b hb, hphi_inv b₀ hb₀B]
      exact hphi_opt b hb hb_ne
    · intro b' hb' hb'_ne hpeq
      obtain ⟨b, hb, rfl⟩ := hsurj b' hb'
      have hb_ne : b ≠ 0 := fun h0 ↦ hb'_ne (by simp [flipRightMap, h0])
      change φ A₃ (flipRightMap a₀ b) = φ A₃ b_d at hpeq
      rw [hphi_inv b hb, hphi_inv b₀ hb₀B] at hpeq
      have h1 : (binarySliceOne A₃ b_d).card = μ A₃ b_d := (min_eq_right hbd_le).symm
      change (binarySliceOne A₃ b_d).card ≤ μ A₃ (flipRightMap a₀ b)
      rw [h1, hmu_inv b₀ hb₀B]
      exact (hmu_opt b hb hb_ne hpeq).trans_eq (hmu_inv b hb).symm

end SlicesAndPivot

/-! ### 3. Subspace restriction and orthogonal dimension bounds (Inequality 3) -/

section SubspaceAndOrthogonality

/-- Restricting a binary scalar product pair `(X, Y)` that spans a submodule `V ≤ E` produces a
spanning binary scalar product pair in `↥V` of identical cardinalities. -/
theorem exists_submodule_binaryPair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Submodule ℝ E) {X Y : Finset E}
    (hXV : (X : Set E) ⊆ V) (hYV : (Y : Set E) ⊆ V)
    (hspanX : Submodule.span ℝ (X : Set E) = V)
    (hspanY : Submodule.span ℝ (Y : Set E) = V)
    (hpair : IsInnerBinaryScalarProductPair ℝ (X : Set E) (Y : Set E)) :
    ∃ X_V Y_V : Finset ↥V,
      X_V.card = X.card ∧ Y_V.card = Y.card ∧
      Submodule.span ℝ (X_V : Set ↥V) = ⊤ ∧
      Submodule.span ℝ (Y_V : Set ↥V) = ⊤ ∧
      IsInnerBinaryScalarProductPair ℝ (X_V : Set ↥V) (Y_V : Set ↥V) := by
  classical
  let liftSet : ∀ S : Finset E, (S : Set E) ⊆ V → Finset ↥V :=
    fun S hS ↦ S.attach.image fun s ↦ ⟨s.1, hS s.2⟩
  have hcard : ∀ S hS, (liftSet S hS).card = S.card := fun S hS ↦ by
    dsimp only [liftSet]
    refine (Finset.card_image_of_injective _ fun u v h ↦ ?_).trans Finset.card_attach
    exact Subtype.ext (congrArg (fun z : ↥V ↦ (z : E)) h)
  have hspan : ∀ (S : Finset E) (hS : (S : Set E) ⊆ V),
      Submodule.span ℝ (S : Set E) = V →
      Submodule.span ℝ (liftSet S hS : Set ↥V) = ⊤ := fun S hS hS_eq ↦ by
    apply Submodule.map_injective_of_injective V.injective_subtype
    rw [Submodule.map_span, Submodule.map_top, V.range_subtype]
    have himg : V.subtype '' (liftSet S hS : Set ↥V) = (S : Set E) := by
      ext z
      constructor
      · rintro ⟨_, hmem, rfl⟩
        obtain ⟨⟨s, hs⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
        exact hs
      · intro hz
        exact ⟨⟨z, hS hz⟩,
          Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩), rfl⟩
    rw [himg, hS_eq]
  refine ⟨liftSet X hXV, liftSet Y hYV, hcard X hXV, hcard Y hYV,
    hspan X hXV hspanX, hspan Y hYV hspanY, ?_⟩
  rw [isInnerBinaryScalarProductPair_iff]
  intro x hx y hy
  obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨⟨b, hb⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  rw [Submodule.coe_inner]
  exact (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a ha b hb

/-- **Inequality 3, Part 1**: if `(A, B)` is an inner binary scalar product pair and `B` spans `E`,
then any subset `S ⊆ A` satisfies `S.card ≤ 2 ^ dim(affspan S)`. -/
theorem card_le_two_pow_finrank_vectorSpan_of_innerPair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A B S : Finset E}
    (hspanB : Submodule.span ℝ (B : Set E) = ⊤)
    (hpair : IsInnerBinaryScalarProductPair ℝ (A : Set E) (B : Set E))
    (hSA : S ⊆ A) :
    S.card ≤ 2 ^ Module.finrank ℝ (vectorSpan ℝ (S : Set E)) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · simp
  · let V : Submodule ℝ E := vectorSpan ℝ (S : Set E)
    let S₀ : Finset E := S.image fun s ↦ s - s₀
    have hS₀_card : S₀.card = S.card := Finset.card_image_of_injective _ sub_left_injective
    have hS₀_span : Submodule.span ℝ (S₀ : Set E) = V := by
      rw [Finset.coe_image]
      exact (vectorSpan_eq_span_vsub_set_right ℝ hs₀).symm
    have hS₀_sub : (S₀ : Set E) ⊆ V := hS₀_span ▸ Submodule.subset_span
    let B' : Finset E := B.image fun b ↦ if ⟪s₀, b⟫ = 0 then b else -b
    have hspanB' : Submodule.span ℝ (B' : Set E) = ⊤ := by
      rw [eq_top_iff, ← hspanB, Submodule.span_le]
      intro b hb
      have hmem : (if ⟪s₀, b⟫ = 0 then b else -b) ∈ B' := Finset.mem_image_of_mem _ hb
      split_ifs at hmem
      · exact Submodule.subset_span hmem
      · rw [show b = -(-b) from (neg_neg b).symm]
        exact Submodule.neg_mem _ (Submodule.subset_span hmem)
    let B_proj : Finset E := B'.image (V.starProjection : E →ₗ[ℝ] E)
    have hB_sub : (B_proj : Set E) ⊆ V := by
      intro y hy
      obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact V.starProjection_apply_mem b'
    have hB_span : Submodule.span ℝ (B_proj : Set E) = V := by
      refine le_antisymm (Submodule.span_le.mpr hB_sub) fun v hv ↦ ?_
      have hv_top : v ∈ Submodule.map (V.starProjection : E →ₗ[ℝ] E)
          (Submodule.span ℝ (B' : Set E)) := by
        rw [hspanB']
        refine ⟨v, trivial, ?_⟩
        exact V.eq_starProjection_of_mem_orthogonal hv (by simp)
      rw [Submodule.map_span] at hv_top
      refine Submodule.span_mono ?_ hv_top
      rintro _ ⟨b', hb', rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hb')
    have hpair_V : IsInnerBinaryScalarProductPair ℝ (S₀ : Set E) (B_proj : Set E) := by
      rw [isInnerBinaryScalarProductPair_iff]
      intro x hx y hy
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have hs_mem : s - s₀ ∈ V := hS₀_sub hx
      have hproj_eq : ⟪s - s₀, V.starProjection b'⟫ = ⟪s - s₀, b'⟫ := by
        have h := V.starProjection_inner_eq_zero b' (s - s₀) hs_mem
        rw [inner_sub_left, real_inner_comm (s - s₀) b',
          real_inner_comm (s - s₀) (V.starProjection b')] at h
        linarith
      change ⟪s - s₀, V.starProjection b'⟫ = 0 ∨ ⟪s - s₀, V.starProjection b'⟫ = 1
      rw [hproj_eq]
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
      have hs₀_bin := (isInnerBinaryScalarProductPair_iff ℝ).mp hpair s₀ (hSA hs₀) b hb
      have hs_bin := (isInnerBinaryScalarProductPair_iff ℝ).mp hpair s (hSA hs) b hb
      rcases hs₀_bin with h0 | h1
      · simp only [h0, ↓reduceIte, inner_sub_left, sub_zero]
        exact hs_bin
      · simp only [h1, one_ne_zero, ↓reduceIte, inner_neg_right, inner_sub_left]
        rcases hs_bin with hs0 | hs1
        · right; linarith
        · left; linarith
    obtain ⟨X_V, Y_V, hcX, _, _, hspY, hpV⟩ :=
      exists_submodule_binaryPair V hS₀_sub hB_sub hS₀_span hB_span hpair_V
    have hbound := hpV.symm.card_le_two_pow hspY
    rwa [hcX, hS₀_card] at hbound

/-- **Inequality 3, Part 2**: if `(A, B)` is an inner binary scalar product pair with `A` spanning
`E`, and `S : Finset E` is an antipodal-free set whose elements come from `B ∪ (-B)`, then
`S.card ≤ 2 ^ dim(span S)`. -/
theorem card_le_two_pow_finrank_span_of_signFlip {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A B S : Finset E}
    (hspanA : Submodule.span ℝ (A : Set E) = ⊤)
    (hpair : IsInnerBinaryScalarProductPair ℝ (A : Set E) (B : Set E))
    (hSB : ∀ s ∈ S, s ∈ B ∨ -s ∈ B)
    (hant : IsAntipodalFree (S : Set E)) :
    S.card ≤ 2 ^ Module.finrank ℝ (Submodule.span ℝ (S : Set E)) := by
  classical
  let orig : E → E := fun s ↦ if s ∈ B then s else -s
  have horig_mem : ∀ s ∈ S, orig s ∈ B := fun s hs ↦ by
    dsimp only [orig]
    split_ifs with h
    · exact h
    · exact (hSB s hs).resolve_left h
  have horig_inj : Set.InjOn orig (S : Set E) := by
    intro s₁ hs₁ s₂ hs₂ heq
    dsimp only [orig] at heq
    split_ifs at heq with h1 h2 h2
    · exact heq
    · have hs₂_eq : s₂ = -s₁ := neg_eq_iff_eq_neg.mp heq.symm
      have h0 : s₁ = 0 := (isAntipodalFree_iff.mp hant) s₁ hs₁ (hs₂_eq ▸ hs₂)
      rw [hs₂_eq, h0, neg_zero]
    · have hs₁_eq : s₁ = -s₂ := neg_eq_iff_eq_neg.mp heq
      have h0 : s₂ = 0 := (isAntipodalFree_iff.mp hant) s₂ hs₂ (hs₁_eq ▸ hs₁)
      rw [hs₁_eq, h0, neg_zero]
    · exact neg_injective heq
  let S_orig : Finset E := S.image orig
  have hcard_eq : S_orig.card = S.card := Finset.card_image_of_injOn horig_inj
  let V : Submodule ℝ E := Submodule.span ℝ (S : Set E)
  have hspan_eq : Submodule.span ℝ (S_orig : Set E) = V := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro y hy
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      dsimp only [orig]
      split_ifs
      · exact Submodule.subset_span hs
      · exact Submodule.neg_mem _ (Submodule.subset_span hs)
    · rw [Submodule.span_le]
      intro s hs
      have hmem : orig s ∈ (S_orig : Set E) := Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs)
      dsimp only [orig] at hmem
      split_ifs at hmem
      · exact Submodule.subset_span hmem
      · rw [show s = -(-s) from (neg_neg s).symm]
        exact Submodule.neg_mem _ (Submodule.subset_span hmem)
  have hS_sub : (S_orig : Set E) ⊆ V := hspan_eq ▸ Submodule.subset_span
  let A_proj : Finset E := A.image (V.starProjection : E →ₗ[ℝ] E)
  have hA_sub : (A_proj : Set E) ⊆ V := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact V.starProjection_apply_mem a
  have hA_span : Submodule.span ℝ (A_proj : Set E) = V := by
    refine le_antisymm (Submodule.span_le.mpr hA_sub) fun v hv ↦ ?_
    have hv_top : v ∈ Submodule.map (V.starProjection : E →ₗ[ℝ] E)
        (Submodule.span ℝ (A : Set E)) := by
      rw [hspanA]
      exact ⟨v, trivial, V.eq_starProjection_of_mem_orthogonal hv (by simp)⟩
    rw [Submodule.map_span] at hv_top
    refine Submodule.span_mono ?_ hv_top
    rintro _ ⟨a, ha, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha)
  have hpair_V : IsInnerBinaryScalarProductPair ℝ (A_proj : Set E) (S_orig : Set E) := by
    rw [isInnerBinaryScalarProductPair_iff]
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    have hyV : y ∈ V := hS_sub hy
    have hproj_eq : ⟪V.starProjection a, y⟫ = ⟪a, y⟫ := by
      have h := V.starProjection_inner_eq_zero a y hyV
      rw [inner_sub_left] at h
      linarith
    change ⟪V.starProjection a, y⟫ = 0 ∨ ⟪V.starProjection a, y⟫ = 1
    rw [hproj_eq]
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a ha (orig s) (horig_mem s hs)
  obtain ⟨_, Y_V, _, hcY, hspX, _, hpV⟩ :=
    exists_submodule_binaryPair V hA_sub hS_sub hA_span hspan_eq hpair_V
  have hbound := hpV.card_le_two_pow hspX
  rwa [hcY, hcard_eq] at hbound

/-- **Inequality 3, Part 3**: if every vector in `Y ⊆ E` has constant inner product across `X ⊆ E`,
then `dim(affspan X) + dim(span Y) ≤ dim E`. -/
theorem finrank_vectorSpan_add_finrank_span_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X Y : Set E}
    (hconst : ∀ y ∈ Y, ∀ x₁ ∈ X, ∀ x₂ ∈ X, ⟪x₁, y⟫ = ⟪x₂, y⟫) :
    Module.finrank ℝ (vectorSpan ℝ X) + Module.finrank ℝ (Submodule.span ℝ Y) ≤
      Module.finrank ℝ E := by
  have horth : vectorSpan ℝ X ≤ (Submodule.span ℝ Y)ᗮ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    dsimp only
    rw [vsub_eq_sub, SetLike.mem_coe, Submodule.mem_orthogonal']
    intro w hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
      rw [inner_sub_left, hconst y hy x₁ hx₁ x₂ hx₂, sub_self]
    | zero => exact inner_zero_right _
    | add u v _ _ hu hv => rw [inner_add_right, hu, hv, add_zero]
    | smul c u _ hu => rw [real_inner_smul_right, hu, mul_zero]
  have hle := Submodule.finrank_mono horth
  have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ Y)
  omega

/-- Adjoining a point `p` with `⟪p, u⟫ ≠ c` to a nonempty set `S ⊆ {x | ⟪x, u⟫ = c}` strictly
increases `dim(affspan S)`. -/
theorem finrank_vectorSpan_insert_gt_of_inner_ne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} (hne : S.Nonempty)
    {u p : E} {c : ℝ} (hS : ∀ x ∈ S, ⟪x, u⟫ = c) (hp : ⟪p, u⟫ ≠ c) :
    Module.finrank ℝ (vectorSpan ℝ S) + 1 ≤ Module.finrank ℝ (vectorSpan ℝ (insert p S)) := by
  obtain ⟨s₀, hs₀⟩ := hne
  have hle : vectorSpan ℝ S ≤ vectorSpan ℝ (insert p S) :=
    vectorSpan_mono ℝ (Set.subset_insert p S)
  have horth : ∀ v ∈ vectorSpan ℝ S, ⟪v, u⟫ = 0 := fun v hv ↦ by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hs₀] at hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, hx, rfl⟩ := hw
      change ⟪x - s₀, u⟫ = 0
      rw [inner_sub_left, hS x hx, hS s₀ hs₀, sub_self]
    | zero => exact inner_zero_left u
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul r x _ hx => rw [real_inner_smul_left, hx, mul_zero]
  have hmem_ins : p - s₀ ∈ vectorSpan ℝ (insert p S) :=
    vsub_mem_vectorSpan ℝ (Set.mem_insert p S) (Set.mem_insert_of_mem p hs₀)
  have hnot_mem : p - s₀ ∉ vectorSpan ℝ S := fun hmem ↦ by
    have h0 := horth (p - s₀) hmem
    rw [inner_sub_left, hS s₀ hs₀, sub_eq_zero] at h0
    exact hp h0
  have hlt : vectorSpan ℝ S < vectorSpan ℝ (insert p S) :=
    lt_of_le_not_ge hle fun hge ↦ hnot_mem (hge hmem_ins)
  exact Submodule.finrank_lt_finrank_of_lt hlt

end SubspaceAndOrthogonality

end Convex
