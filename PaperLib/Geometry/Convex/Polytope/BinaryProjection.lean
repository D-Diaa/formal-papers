/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Convex.Polytope.BinaryDual

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Hyperplane Projection Decomposition for Binary Scalar Product Pairs

This module formalizes the orthogonal hyperplane projection decomposition for binary scalar product
pairs under standard Lean axioms (A. Kupavskii and S. Weltge, *J. Combin. Theory Ser. B* **156**
(2022), 18–30; A. Kupavskii and D. Tsarev, *European J. Combin.* **135** (2026), 104376,
Section 2.1):

1. **Line-complement projection and antipodal-free sign normalization** (`Convex.orthLineProj`,
   `Convex.signedFlipFinset`): projecting orthogonally onto `b_d^⊥` after negating vectors in
   `B ∩ A₀^⊥` whose inner products on `A₁ - a₁_ref` take `-1` preserves cardinality, spanning, and
   `{0, 1}` inner products on `A₀`, while eliminating opposite nonzero points in the projected
   image (Claim 1).
2. **Fiber bound and three-part decomposition** (`Convex.projSingletons`, `Convex.projZeroDoubles`,
   `Convex.projOneDoubles`): every projected vector has at most `2` preimages in `B̂` (Claim 2),
   partitioning `B̂ = B* ⊔ B₀ ⊔ B₁` into 1-preimage points `B*` and 2-preimage fibers `B₀` (constant
   `0` on `A₀`) and `B₁ ⊆ B` (constant `0` or `1` on `A₁`, paired by `+ b_d`), satisfying the exact
   slack identity
   `|A| * |B| + (|A₀| - |A₁|) * |B*| = 2 * |A₀| * |π(B̂)| + |A₁| * (|B₀| + |B₁|)` (Inequality 1)
   and the cross-bounds `|A₁| * |B₁| ≤ 2 ^ d`, `|A₀| * (|B₀| + 2) ≤ 2 ^ d` (Claim 5 and (4)).

## Main declarations

- `Convex.orthLineProj`, `Convex.orthLineProj_def`, `Convex.orthLineProj_apply`.
- `Convex.signedFlipFinset`, `Convex.projSingletons`, `Convex.projZeroDoubles`,
  `Convex.projOneDoubles`.
- `Convex.card_fiber_orthLineProj_le_two`, `Convex.fiber_orthLineProj_zero`,
  `Convex.projPartition_spec`, `Convex.projOneDoubles_fiber_pair`.
- `Convex.projZeroDoubles_eq_empty_of_finrank_eq`,
  `Convex.signedFlipFinset_eq_self_of_finrank_eq`.
- `Convex.card_mul_add_slack_eq`, `Convex.card_slice_mul_doubles_le`.
-/

public section

open scoped RealInnerProductSpace

namespace Convex

/-! ### 1. Orthogonal line-complement projection and antipodal-free sign flip (Claim 1) -/

section OrthLineProjAndSignFlip

/-- Orthogonal projection `x ↦ x - (⟪x, u⟫ / ⟪u, u⟫) • u` onto `(ℝ ∙ u)ᗮ` inside `E`. -/
noncomputable def orthLineProj {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) : E →ₗ[ℝ] E where
  toFun x := x - (⟪x, u⟫ / ⟪u, u⟫) • u
  map_add' x y := by
    simp only [inner_add_left, add_div, add_smul]
    abel
  map_smul' c x := by
    simp only [real_inner_smul_left, mul_div_assoc, mul_smul, RingHom.id_apply, smul_sub]

/-- Definitional expansion of `Convex.orthLineProj`. -/
theorem orthLineProj_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u x : E) : orthLineProj u x = x - (⟪x, u⟫ / ⟪u, u⟫) • u := by
  unfold orthLineProj
  rfl

/-- Pointwise evaluation of `Convex.orthLineProj`. -/
@[simp, grind =]
theorem orthLineProj_apply {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u x : E) : orthLineProj u x = x - (⟪x, u⟫ / ⟪u, u⟫) • u :=
  orthLineProj_def u x

/-- For `u ≠ 0`, `orthLineProj u x` is orthogonal to `u`. -/
theorem inner_orthLineProj_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : u ≠ 0) (x : E) : ⟪orthLineProj u x, u⟫ = 0 := by
  have huu : ⟪u, u⟫ ≠ 0 := inner_self_ne_zero.mpr hu
  rw [orthLineProj_apply, inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ huu, sub_self]

/-- `orthLineProj u u = 0` for `u ≠ 0`. -/
theorem orthLineProj_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : u ≠ 0) : orthLineProj u u = 0 := by
  have huu : ⟪u, u⟫ ≠ 0 := inner_self_ne_zero.mpr hu
  rw [orthLineProj_apply, div_self huu, one_smul, sub_self]

/-- Vectors orthogonal to `u` have unchanged inner product against `orthLineProj u x`. -/
theorem inner_orthLineProj_of_orth {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u a : E} (ha : ⟪a, u⟫ = 0) (x : E) : ⟪a, orthLineProj u x⟫ = ⟪a, x⟫ := by
  rw [orthLineProj_apply, inner_sub_right, real_inner_smul_right, ha, mul_zero, sub_zero]

/-- Equal projections under `orthLineProj u` imply collinear difference along `u`. -/
theorem sub_eq_smul_of_orthLineProj_eq {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u x y : E} (heq : orthLineProj u x = orthLineProj u y) :
    x - y = (⟪x - y, u⟫ / ⟪u, u⟫) • u := by
  have h0 : orthLineProj u (x - y) = 0 := by rw [map_sub, heq, sub_self]
  rw [orthLineProj_apply] at h0
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0)

private noncomputable def signedFlipElem {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A₀ A₁ : Finset E) (a₁_ref b : E) : E := by
  classical
  exact if (∀ a ∈ A₀, ⟪a, b⟫ = 0) ∧ (∃ a₁ ∈ A₁, ⟪a₁ - a₁_ref, b⟫ = -1) then -b else b

/-- Signed modification `B̂` of `B` along `(A₀, A₁, a₁_ref)` from Claim 1 of Kupavskii–Weltge:
negates `b ∈ B` precisely when `b ⊥ A₀` and `∃ a₁ ∈ A₁, ⟪a₁ - a₁_ref, b⟫ = -1`. -/
noncomputable def signedFlipFinset {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A₀ A₁ B : Finset E) (a₁_ref : E) : Finset E := by
  classical
  exact B.image (signedFlipElem A₀ A₁ a₁_ref)

private lemma signedFlipElem_zero {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A₀ A₁ : Finset E) (a₁_ref : E) : signedFlipElem A₀ A₁ a₁_ref 0 = 0 := by
  unfold signedFlipElem
  simp

private lemma signedFlipElem_pivot {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Finset E) {b_d a₁_ref : E} (ha₁_ref : a₁_ref ∈ binarySliceOne A b_d) :
    signedFlipElem (binarySliceZero A b_d) (binarySliceOne A b_d) a₁_ref b_d = b_d := by
  unfold signedFlipElem
  have href1 : ⟪a₁_ref, b_d⟫ = 1 := (mem_binarySliceOne.mp ha₁_ref).2
  have hnot : ¬ ((∀ a ∈ binarySliceZero A b_d, ⟪a, b_d⟫ = 0) ∧
      (∃ a₁ ∈ binarySliceOne A b_d, ⟪a₁ - a₁_ref, b_d⟫ = -1)) := by
    rintro ⟨_, ⟨a₁, ha₁, hm1⟩⟩
    have ha1 : ⟪a₁, b_d⟫ = 1 := (mem_binarySliceOne.mp ha₁).2
    rw [inner_sub_left, ha1, href1, sub_self] at hm1
    norm_num at hm1
  split_ifs
  rfl

/-- **Claim 1 Specification**: `B̂ = signedFlipFinset A₀ A₁ B a₁_ref` preserves cardinality and
spanning, contains `0` and `b_d`, retains `{0, 1}` inner products on `A₀`, keeps every element not
orthogonal to `A₀` unflipped in `B`, ensures nonnegative `{0, 1}` inner products on `A₁ - a₁_ref`
whenever orthogonal to `A₀`, and makes `(orthLineProj b_d) '' B̂` antipodal-free. -/
theorem signedFlipFinset_spec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] {A B : Finset E} {b_d a₁_ref : E}
    (hspanA : Submodule.span ℝ (A : Set E) = ⊤)
    (hspanB : Submodule.span ℝ (B : Set E) = ⊤)
    (hpair : IsInnerBinaryScalarProductPair ℝ (A : Set E) (B : Set E))
    (h0B : (0 : E) ∈ B) (hbdB : b_d ∈ B) (hbd_ne : b_d ≠ 0)
    (ha₁_ref : a₁_ref ∈ binarySliceOne A b_d) :
    let A₀ := binarySliceZero A b_d
    let A₁ := binarySliceOne A b_d
    let B_hat := signedFlipFinset A₀ A₁ B a₁_ref
    B_hat.card = B.card ∧
      Submodule.span ℝ (B_hat : Set E) = ⊤ ∧
      (0 : E) ∈ B_hat ∧ b_d ∈ B_hat ∧
      (∀ x ∈ B_hat, x ∈ B ∨ -x ∈ B) ∧
      IsAntipodalFree (B_hat : Set E) ∧
      (∀ a ∈ A₀, ∀ x ∈ B_hat, ⟪a, x⟫ = 0 ∨ ⟪a, x⟫ = 1) ∧
      (∀ x ∈ B_hat, (∃ a ∈ A₀, ⟪a, x⟫ ≠ 0) → x ∈ B) ∧
      (∀ x ∈ B_hat, (∀ a ∈ A₀, ⟪a, x⟫ = 0) →
        ∀ a₁ ∈ A₁, ⟪a₁ - a₁_ref, x⟫ = 0 ∨ ⟪a₁ - a₁_ref, x⟫ = 1) ∧
      IsAntipodalFree ((B_hat.image (orthLineProj b_d) : Finset E) : Set E) := by
  intro A₀ A₁ B_hat
  have hmem_image : ∀ x, x ∈ B_hat ↔ ∃ b ∈ B, signedFlipElem A₀ A₁ a₁_ref b = x := by
    intro x
    unfold B_hat signedFlipFinset
    simp [Finset.mem_image]
  have hf_pm : ∀ b, signedFlipElem A₀ A₁ a₁_ref b = b ∨ signedFlipElem A₀ A₁ a₁_ref b = -b := by
    intro b
    unfold signedFlipElem
    split_ifs with h
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hf_inj : Set.InjOn (signedFlipElem A₀ A₁ a₁_ref) (B : Set E) := by
    intro b₁ hb₁ b₂ hb₂ heq
    rcases hf_pm b₁ with h1 | h1 <;> rcases hf_pm b₂ with h2 | h2 <;> rw [h1, h2] at heq
    · exact heq
    · by_cases hb₁0 : b₁ = 0
      · subst hb₁0; symm; exact neg_eq_zero.mp heq.symm
      · exfalso
        have hnb₁ : -b₁ = b₂ := neg_eq_iff_eq_neg.mpr heq
        exact hpair.neg_notMem_right hspanA hb₁ hb₁0 (hnb₁.symm ▸ hb₂)
    · by_cases hb₂0 : b₂ = 0
      · subst hb₂0; exact neg_eq_zero.mp heq
      · exfalso
        have hb₁0 : b₁ ≠ 0 := fun h0 ↦ hb₂0 (by rw [← heq, h0, neg_zero])
        exact hpair.neg_notMem_right hspanA hb₁ hb₁0 (heq.symm ▸ hb₂)
    · exact neg_injective heq
  have hcard : B_hat.card = B.card := by
    unfold B_hat signedFlipFinset
    convert Finset.card_image_of_injOn hf_inj
  have hspan : Submodule.span ℝ (B_hat : Set E) = ⊤ := by
    rw [eq_top_iff, ← hspanB, Submodule.span_le]
    intro b hb
    have hmem : signedFlipElem A₀ A₁ a₁_ref b ∈ (B_hat : Set E) :=
      Finset.mem_coe.mpr ((hmem_image _).mpr ⟨b, hb, rfl⟩)
    rcases hf_pm b with hpos | hneg
    · rw [hpos] at hmem; exact Submodule.subset_span hmem
    · rw [hneg] at hmem
      rw [show b = -(-b) from (neg_neg b).symm]
      exact Submodule.neg_mem _ (Submodule.subset_span hmem)
  have h0_mem : (0 : E) ∈ B_hat :=
    (hmem_image 0).mpr ⟨0, h0B, signedFlipElem_zero A₀ A₁ a₁_ref⟩
  have hbd_mem : b_d ∈ B_hat :=
    (hmem_image b_d).mpr ⟨b_d, hbdB, signedFlipElem_pivot A ha₁_ref⟩
  have horig : ∀ x ∈ B_hat, x ∈ B ∨ -x ∈ B := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := (hmem_image x).mp hx
    rcases hf_pm b with hpos | hneg
    · rw [hpos]; exact Or.inl hb
    · rw [hneg, neg_neg]; exact Or.inr hb
  have hant_Bhat : IsAntipodalFree (B_hat : Set E) := by
    rw [isAntipodalFree_iff]
    intro x hx hnx
    by_contra hx0
    obtain ⟨b₁, hb₁, rfl⟩ := (hmem_image x).mp hx
    obtain ⟨b₂, hb₂, hb₂_eq⟩ := (hmem_image (-signedFlipElem A₀ A₁ a₁_ref b₁)).mp hnx
    have hb₁_ne : b₁ ≠ 0 := fun h0 ↦ hx0 (h0 ▸ signedFlipElem_zero A₀ A₁ a₁_ref)
    rcases hf_pm b₁ with h1 | h1 <;> rcases hf_pm b₂ with h2 | h2
    · rw [h1, h2] at hb₂_eq
      exact hpair.neg_notMem_right hspanA hb₁ hb₁_ne (hb₂_eq ▸ hb₂)
    · rw [h1, h2, neg_inj] at hb₂_eq
      rw [← hb₂_eq] at h1 hb₁_ne
      have h2z : (2 : ℝ) • b₂ = 0 := by
        rw [two_smul]
        exact add_eq_zero_iff_eq_neg.mpr (h1.symm.trans h2)
      exact hb₁_ne ((smul_eq_zero.mp h2z).resolve_left two_ne_zero)
    · rw [h1, h2, neg_neg] at hb₂_eq
      rw [← hb₂_eq] at h1 hb₁_ne
      have h2z : (2 : ℝ) • b₂ = 0 := by
        rw [two_smul]
        exact add_eq_zero_iff_eq_neg.mpr (h2.symm.trans h1)
      exact hb₁_ne ((smul_eq_zero.mp h2z).resolve_left two_ne_zero)
    · rw [h1, h2, neg_neg] at hb₂_eq
      have hnb₁ : -b₁ = b₂ := neg_eq_iff_eq_neg.mpr hb₂_eq.symm
      exact hpair.neg_notMem_right hspanA hb₁ hb₁_ne (hnb₁.symm ▸ hb₂)
  have hA₀_bin : ∀ a ∈ A₀, ∀ x ∈ B_hat, ⟪a, x⟫ = 0 ∨ ⟪a, x⟫ = 1 := by
    intro a ha x hx
    obtain ⟨b, hb, rfl⟩ := (hmem_image x).mp hx
    unfold signedFlipElem
    split_ifs with hcond
    · rw [inner_neg_right, hcond.1 a ha, neg_zero]
      exact Or.inl rfl
    · exact (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a (mem_binarySliceZero.mp ha).1 b hb
  have hunflipped : ∀ x ∈ B_hat, (∃ a ∈ A₀, ⟪a, x⟫ ≠ 0) → x ∈ B := by
    intro x hx ⟨a, ha, hne⟩
    obtain ⟨b, hb, rfl⟩ := (hmem_image x).mp hx
    unfold signedFlipElem at hne ⊢
    split_ifs at hne ⊢ with hcond
    · rw [inner_neg_right, hcond.1 a ha, neg_zero] at hne
      exact absurd rfl hne
    · exact hb
  have href_A : a₁_ref ∈ A := (mem_binarySliceOne.mp ha₁_ref).1
  have hA₁_diff : ∀ x ∈ B_hat, (∀ a ∈ A₀, ⟪a, x⟫ = 0) →
      ∀ a₁ ∈ A₁, ⟪a₁ - a₁_ref, x⟫ = 0 ∨ ⟪a₁ - a₁_ref, x⟫ = 1 := by
    intro x hx horth a₁ ha₁
    obtain ⟨b, hb, rfl⟩ := (hmem_image x).mp hx
    have ha₁_A : a₁ ∈ A := (mem_binarySliceOne.mp ha₁).1
    have hb_a₁ := (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a₁ ha₁_A b hb
    have hb_ref := (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a₁_ref href_A b hb
    have horth_b : ∀ a ∈ A₀, ⟪a, b⟫ = 0 := fun a ha ↦ by
      have h0 := horth a ha
      rcases hf_pm b with hp | hn
      · rwa [hp] at h0
      · rw [hn, inner_neg_right, neg_eq_zero] at h0; exact h0
    unfold signedFlipElem
    split_ifs with hcond
    · obtain ⟨a₂, ha₂, hm1⟩ := hcond.2
      have ha₂_bin := (isInnerBinaryScalarProductPair_iff ℝ).mp hpair
        a₂ (mem_binarySliceOne.mp ha₂).1 b hb
      rw [inner_sub_left] at hm1
      have href1 : ⟪a₁_ref, b⟫ = 1 := by
        rcases ha₂_bin with h0 | h1 <;> rcases hb_ref with h0' | h1' <;> linarith
      rw [inner_neg_right, inner_sub_left, href1]
      rcases hb_a₁ with h0 | h1
      · right; linarith
      · left; linarith
    · push Not at hcond
      have hno_m1 := hcond horth_b
      rw [inner_sub_left]
      rcases hb_a₁ with h0 | h1 <;> rcases hb_ref with h0' | h1'
      · left; linarith
      · exfalso
        apply hno_m1 a₁ ha₁
        rw [inner_sub_left, h0, h1']
        norm_num
      · right; linarith
      · left; linarith
  have hant_proj : IsAntipodalFree ((B_hat.image (orthLineProj b_d) : Finset E) : Set E) := by
    rw [isAntipodalFree_iff]
    intro u hu hnu
    by_contra hu_ne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hnu)
    have hsum_proj : orthLineProj b_d (x + y) = 0 := by
      rw [map_add, hy_eq, add_neg_cancel]
    have horth_xy : ∀ v : E, ⟪v, b_d⟫ = 0 → ⟪v, x + y⟫ = 0 := fun v hv ↦ by
      rw [← inner_orthLineProj_of_orth hv, hsum_proj, inner_zero_right]
    have hx_A₀ : ∀ a ∈ A₀, ⟪a, x⟫ = 0 := fun a ha ↦ by
      have ha_bd : ⟪a, b_d⟫ = 0 := (mem_binarySliceZero.mp ha).2
      have hsum0 : ⟪a, x⟫ + ⟪a, y⟫ = 0 := by
        rw [← inner_add_right]; exact horth_xy a ha_bd
      rcases hA₀_bin a ha x hx with h0 | h1 <;> rcases hA₀_bin a ha y hy with h0' | h1' <;>
        linarith
    have hy_A₀ : ∀ a ∈ A₀, ⟪a, y⟫ = 0 := fun a ha ↦ by
      have ha_bd : ⟪a, b_d⟫ = 0 := (mem_binarySliceZero.mp ha).2
      have hsum0 : ⟪a, x⟫ + ⟪a, y⟫ = 0 := by
        rw [← inner_add_right]; exact horth_xy a ha_bd
      rw [hx_A₀ a ha, zero_add] at hsum0
      exact hsum0
    have hx_A₁ : ∀ a₁ ∈ A₁, ⟪a₁ - a₁_ref, x⟫ = 0 := fun a₁ ha₁ ↦ by
      have hdiff_bd : ⟪a₁ - a₁_ref, b_d⟫ = 0 := by
        rw [inner_sub_left, (mem_binarySliceOne.mp ha₁).2, (mem_binarySliceOne.mp ha₁_ref).2,
          sub_self]
      have hsum0 : ⟪a₁ - a₁_ref, x⟫ + ⟪a₁ - a₁_ref, y⟫ = 0 := by
        rw [← inner_add_right]; exact horth_xy (a₁ - a₁_ref) hdiff_bd
      rcases hA₁_diff x hx hx_A₀ a₁ ha₁ with h0 | h1 <;>
        rcases hA₁_diff y hy hy_A₀ a₁ ha₁ with h0' | h1' <;> linarith
    obtain ⟨b, hb, rfl⟩ := (hmem_image x).mp hx
    have hb_A₀ : ∀ a ∈ A₀, ⟪a, b⟫ = 0 := fun a ha ↦ by
      have h0 := hx_A₀ a ha
      rcases hf_pm b with hp | hn
      · rwa [hp] at h0
      · rw [hn, inner_neg_right, neg_eq_zero] at h0; exact h0
    have hb_A₁_const : ∀ a₁ ∈ A₁, ⟪a₁, b⟫ = ⟪a₁_ref, b⟫ := fun a₁ ha₁ ↦ by
      have h0 := hx_A₁ a₁ ha₁
      rcases hf_pm b with hp | hn
      · rw [hp, inner_sub_left] at h0; linarith
      · rw [hn, inner_neg_right, inner_sub_left] at h0; linarith
    have hb_bin : ∀ a ∈ A, ⟪a, b_d⟫ = 0 ∨ ⟪a, b_d⟫ = 1 :=
      fun a ha ↦ (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a ha b_d hbdB
    rcases (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a₁_ref href_A b hb with hc0 | hc1
    · have hall0 : ∀ a ∈ A, ⟪a, b⟫ = 0 := fun a ha ↦ by
        rcases hb_bin a ha with h0 | h1
        · exact hb_A₀ a (mem_binarySliceZero.mpr ⟨ha, h0⟩)
        · rw [hb_A₁_const a (mem_binarySliceOne.mpr ⟨ha, h1⟩), hc0]
      have hb_zero : b = 0 := by
        have htop : ∀ z : E, ⟪z, b⟫ = 0 := fun z ↦ by
          have hz : z ∈ Submodule.span ℝ (A : Set E) := hspanA ▸ trivial
          induction hz using Submodule.span_induction with
          | mem w hw => exact hall0 w hw
          | zero => exact inner_zero_left b
          | add w₁ w₂ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
          | smul r w _ hw => rw [real_inner_smul_left, hw, mul_zero]
        exact inner_self_eq_zero.mp (htop b)
      exact hu_ne (by simp [hb_zero, signedFlipElem_zero])
    · have hall_bd : ∀ a ∈ A, ⟪a, b - b_d⟫ = 0 := fun a ha ↦ by
        rw [inner_sub_right]
        rcases hb_bin a ha with h0 | h1
        · rw [hb_A₀ a (mem_binarySliceZero.mpr ⟨ha, h0⟩), h0, sub_self]
        · rw [hb_A₁_const a (mem_binarySliceOne.mpr ⟨ha, h1⟩), hc1, h1, sub_self]
      have hb_eq_bd : b = b_d := by
        have htop : ∀ z : E, ⟪z, b - b_d⟫ = 0 := fun z ↦ by
          have hz : z ∈ Submodule.span ℝ (A : Set E) := hspanA ▸ trivial
          induction hz using Submodule.span_induction with
          | mem w hw => exact hall_bd w hw
          | zero => exact inner_zero_left _
          | add w₁ w₂ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
          | smul r w _ hw => rw [real_inner_smul_left, hw, mul_zero]
        exact sub_eq_zero.mp (inner_self_eq_zero.mp (htop (b - b_d)))
      subst hb_eq_bd
      exact hu_ne (by rw [signedFlipElem_pivot A ha₁_ref, orthLineProj_self hbd_ne])
  exact ⟨hcard, hspan, h0_mem, hbd_mem, horig, hant_Bhat, hA₀_bin, hunflipped, hA₁_diff,
    hant_proj⟩

end OrthLineProjAndSignFlip

/-! ### 2. Fiber bound (Claim 2), three-part partition (Claim 4), and Inequalities 1 & (4) -/

section FiberPartition

/-- Subset `B* ⊆ B̂` of elements with a unique preimage in `B̂` under `orthLineProj b_d`. -/
noncomputable def projSingletons {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B_hat : Finset E) (b_d : E) : Finset E := by
  classical
  exact B_hat.filter fun x ↦
    (B_hat.filter fun y ↦ orthLineProj b_d y = orthLineProj b_d x).card = 1

/-- Subset `B₀ ⊆ B̂ \ B*` of 2-preimage elements over nonzero projections orthogonal to `A₀`. -/
noncomputable def projZeroDoubles {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A₀ B_hat : Finset E) (b_d : E) : Finset E := by
  classical
  exact B_hat.filter fun x ↦
    2 ≤ (B_hat.filter fun y ↦ orthLineProj b_d y = orthLineProj b_d x).card ∧
      orthLineProj b_d x ≠ 0 ∧ ∀ a ∈ A₀, ⟪a, orthLineProj b_d x⟫ = 0

/-- Subset `B₁ ⊆ B̂ \ B*` of 2-preimage elements over `0` or projections not orthogonal to `A₀`. -/
noncomputable def projOneDoubles {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A₀ B_hat : Finset E) (b_d : E) : Finset E := by
  classical
  exact B_hat.filter fun x ↦
    2 ≤ (B_hat.filter fun y ↦ orthLineProj b_d y = orthLineProj b_d x).card ∧
      (orthLineProj b_d x = 0 ∨ ∃ a ∈ A₀, ⟪a, orthLineProj b_d x⟫ ≠ 0)

/-- The fiber of `signedFlipFinset` over `0` under `orthLineProj b_d` is `{0, b_d}`. -/
theorem fiber_orthLineProj_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] {A B : Finset E} {b_d a₁_ref : E}
    (hspanA : Submodule.span ℝ (A : Set E) = ⊤)
    (hspanB : Submodule.span ℝ (B : Set E) = ⊤)
    (hpair : IsInnerBinaryScalarProductPair ℝ (A : Set E) (B : Set E))
    (h0B : (0 : E) ∈ B) (hbdB : b_d ∈ B) (hbd_ne : b_d ≠ 0)
    (ha₁_ref : a₁_ref ∈ binarySliceOne A b_d) :
    (signedFlipFinset (binarySliceZero A b_d) (binarySliceOne A b_d) B a₁_ref).filter
        (fun y ↦ orthLineProj b_d y = 0) = {0, b_d} := by
  have hspec := signedFlipFinset_spec hspanA hspanB hpair h0B hbdB hbd_ne ha₁_ref
  let B_hat := signedFlipFinset (binarySliceZero A b_d) (binarySliceOne A b_d) B a₁_ref
  have href_A : a₁_ref ∈ A := (mem_binarySliceOne.mp ha₁_ref).1
  have href1 : ⟪a₁_ref, b_d⟫ = 1 := (mem_binarySliceOne.mp ha₁_ref).2
  ext y
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hy, hproj0⟩
    have hy_smul : y = (⟪y, b_d⟫ / ⟪b_d, b_d⟫) • b_d := by
      have := sub_eq_smul_of_orthLineProj_eq (u := b_d) (x := y) (y := 0)
        (by rw [hproj0, map_zero])
      simpa using this
    rcases hspec.2.2.2.2.1 y hy with hyB | hnyB
    · have hbin := (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a₁_ref href_A y hyB
      have hcoeff : ⟪y, b_d⟫ / ⟪b_d, b_d⟫ = ⟪a₁_ref, y⟫ := by
        conv_rhs => rw [hy_smul, real_inner_smul_right, href1, mul_one]
      rw [← hcoeff] at hbin
      rcases hbin with h0 | h1
      · left; rw [hy_smul, h0, zero_smul]
      · right; rw [hy_smul, h1, one_smul]
    · have hbin := (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a₁_ref href_A (-y) hnyB
      have hcoeff : -(⟪y, b_d⟫ / ⟪b_d, b_d⟫) = ⟪a₁_ref, -y⟫ := by
        conv_rhs => rw [inner_neg_right, hy_smul, real_inner_smul_right, href1, mul_one]
      rcases hbin with h0 | h1
      · left
        have hc0 : ⟪y, b_d⟫ / ⟪b_d, b_d⟫ = 0 := by linarith
        rw [hy_smul, hc0, zero_smul]
      · exfalso
        have hy_neg_bd : y = -b_d := by
          have hcm1 : ⟪y, b_d⟫ / ⟪b_d, b_d⟫ = -1 := by linarith
          rw [hy_smul, hcm1, neg_one_smul]
        subst hy_neg_bd
        exact hbd_ne ((isAntipodalFree_iff.mp hspec.2.2.2.2.2.1) b_d hspec.2.2.2.1 hy)
  · rintro (rfl | rfl)
    · exact ⟨hspec.2.2.1, map_zero _⟩
    · exact ⟨hspec.2.2.2.1, orthLineProj_self hbd_ne⟩

/-- **Claim 2**: every vector in `(orthLineProj b_d) '' B̂` has at most `2` preimages in `B̂`. -/
theorem card_fiber_orthLineProj_le_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] {A B : Finset E} {b_d a₁_ref : E}
    (hspanA : Submodule.span ℝ (A : Set E) = ⊤)
    (hspanB : Submodule.span ℝ (B : Set E) = ⊤)
    (hpair : IsInnerBinaryScalarProductPair ℝ (A : Set E) (B : Set E))
    (h0B : (0 : E) ∈ B) (hbdB : b_d ∈ B) (hbd_ne : b_d ≠ 0)
    (ha₁_ref : a₁_ref ∈ binarySliceOne A b_d) (u : E) :
    ((signedFlipFinset (binarySliceZero A b_d) (binarySliceOne A b_d) B a₁_ref).filter
      fun y ↦ orthLineProj b_d y = u).card ≤ 2 := by
  let A₀ := binarySliceZero A b_d
  let A₁ := binarySliceOne A b_d
  let B_hat := signedFlipFinset A₀ A₁ B a₁_ref
  have hspec := signedFlipFinset_spec hspanA hspanB hpair h0B hbdB hbd_ne ha₁_ref
  have href_A : a₁_ref ∈ A := (mem_binarySliceOne.mp ha₁_ref).1
  have href1 : ⟪a₁_ref, b_d⟫ = 1 := (mem_binarySliceOne.mp ha₁_ref).2
  by_cases hu0 : u = 0
  · subst hu0
    rw [fiber_orthLineProj_zero hspanA hspanB hpair h0B hbdB hbd_ne ha₁_ref]
    exact Finset.card_insert_le 0 {b_d}
  · by_cases horth : ∀ a ∈ A₀, ⟪a, u⟫ = 0
    · -- Over u ≠ 0 in A₀^⊥, B has at most 1 preimage of u and at most 1 preimage of -u
      have hsingle_orig : ∀ v : E, v ≠ 0 → (∀ a ∈ A₀, ⟪a, v⟫ = 0) →
          (B.filter fun b ↦ orthLineProj b_d b = v).card ≤ 1 := by
        intro v hv_ne hv_orth
        rw [Finset.card_le_one]
        intro b₁ hb₁ b₂ hb₂
        rw [Finset.mem_filter] at hb₁ hb₂
        by_contra hne
        have hdiff := sub_eq_smul_of_orthLineProj_eq (hb₁.2.trans hb₂.2.symm)
        set γ : ℝ := ⟪b₁ - b₂, b_d⟫ / ⟪b_d, b_d⟫
        have hγ_ne : γ ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp (by rw [hdiff, h0, zero_smul]))
        have hγ_pm : γ = 1 ∨ γ = -1 := by
          have h1 := (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a₁_ref href_A b₁ hb₁.1
          have h2 := (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a₁_ref href_A b₂ hb₂.1
          have hd : ⟪a₁_ref, b₁ - b₂⟫ = γ := by
            rw [hdiff, real_inner_smul_right, href1, mul_one]
          rw [inner_sub_right] at hd
          rcases h1 with h0 | h1' <;> rcases h2 with h0' | h1''
          · exact absurd (by linarith : γ = 0) hγ_ne
          · right; linarith
          · left; linarith
          · exact absurd (by linarith : γ = 0) hγ_ne
        have hbd_bin : ∀ a ∈ A, ⟪a, b_d⟫ = 0 ∨ ⟪a, b_d⟫ = 1 :=
          fun a ha ↦ (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a ha b_d hbdB
        rcases hγ_pm with hγ1 | hγm1
        · have hb₂_zero_all : ∀ a ∈ A, ⟪a, b₂⟫ = 0 := fun a ha ↦ by
            rcases hbd_bin a ha with ha0 | ha1
            · rw [← inner_orthLineProj_of_orth ha0, hb₂.2]
              exact hv_orth a (mem_binarySliceZero.mpr ⟨ha, ha0⟩)
            · have hd : ⟪a, b₁⟫ - ⟪a, b₂⟫ = 1 := by
                rw [← inner_sub_right, hdiff, hγ1, one_smul, ha1]
              rcases (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a ha b₁ hb₁.1 with h0 | h1 <;>
                rcases (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a ha b₂ hb₂.1 with h0' | h1'
                <;> linarith
          have hb₂0 : b₂ = 0 := by
            have hall : ∀ z : E, ⟪z, b₂⟫ = 0 := fun z ↦ by
              have hz : z ∈ Submodule.span ℝ (A : Set E) := hspanA ▸ trivial
              induction hz using Submodule.span_induction with
              | mem w hw => exact hb₂_zero_all w hw
              | zero => exact inner_zero_left b₂
              | add w₁ w₂ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
              | smul r w _ hw => rw [real_inner_smul_left, hw, mul_zero]
            exact inner_self_eq_zero.mp (hall b₂)
          exact hv_ne (by rw [← hb₂.2, hb₂0, map_zero])
        · have hb₁_zero_all : ∀ a ∈ A, ⟪a, b₁⟫ = 0 := fun a ha ↦ by
            rcases hbd_bin a ha with ha0 | ha1
            · rw [← inner_orthLineProj_of_orth ha0, hb₁.2]
              exact hv_orth a (mem_binarySliceZero.mpr ⟨ha, ha0⟩)
            · have hd : ⟪a, b₁⟫ - ⟪a, b₂⟫ = -1 := by
                rw [← inner_sub_right, hdiff, hγm1, neg_one_smul, inner_neg_right, ha1]
              rcases (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a ha b₁ hb₁.1 with h0 | h1 <;>
                rcases (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a ha b₂ hb₂.1 with h0' | h1'
                <;> linarith
          have hb₁0 : b₁ = 0 := by
            have hall : ∀ z : E, ⟪z, b₁⟫ = 0 := fun z ↦ by
              have hz : z ∈ Submodule.span ℝ (A : Set E) := hspanA ▸ trivial
              induction hz using Submodule.span_induction with
              | mem w hw => exact hb₁_zero_all w hw
              | zero => exact inner_zero_left b₁
              | add w₁ w₂ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
              | smul r w _ hw => rw [real_inner_smul_left, hw, mul_zero]
            exact inner_self_eq_zero.mp (hall b₁)
          exact hv_ne (by rw [← hb₁.2, hb₁0, map_zero])
      let F_pos := B.filter fun b ↦ orthLineProj b_d b = u
      let F_neg := B.filter fun b ↦ orthLineProj b_d b = -u
      have hsub : (B_hat.filter fun y ↦ orthLineProj b_d y = u) ⊆
          F_pos ∪ F_neg.image Neg.neg := by
        intro y hy
        rw [Finset.mem_filter] at hy
        rcases hspec.2.2.2.2.1 y hy.1 with hyB | hnyB
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyB, hy.2⟩)
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-y, ?_, neg_neg y⟩)
          exact Finset.mem_filter.mpr ⟨hnyB, by rw [map_neg, hy.2]⟩
      have hc1 := hsingle_orig u hu0 horth
      have hc2 := hsingle_orig (-u) (neg_ne_zero.mpr hu0) fun a ha ↦ by
        rw [inner_neg_right, horth a ha, neg_zero]
      calc (B_hat.filter fun y ↦ orthLineProj b_d y = u).card
          ≤ (F_pos ∪ F_neg.image Neg.neg).card := Finset.card_le_card hsub
        _ ≤ F_pos.card + (F_neg.image Neg.neg).card := Finset.card_union_le _ _
        _ ≤ F_pos.card + F_neg.card := Nat.add_le_add_left Finset.card_image_le _
        _ ≤ 1 + 1 := Nat.add_le_add hc1 hc2
    · push Not at horth
      obtain ⟨a₀, ha₀, ha₀_ne⟩ := horth
      have ha₀_bd : ⟪a₀, b_d⟫ = 0 := (mem_binarySliceZero.mp ha₀).2
      let F := B_hat.filter fun y ↦ orthLineProj b_d y = u
      have hF_in_B : ∀ y ∈ F, y ∈ B := fun y hy ↦ by
        rw [Finset.mem_filter] at hy
        refine hspec.2.2.2.2.2.2.2.1 y hy.1 ⟨a₀, ha₀, ?_⟩
        rwa [← inner_orthLineProj_of_orth ha₀_bd, hy.2]
      let evalRef : F → Bool := fun y ↦ decide (⟪a₁_ref, y.1⟫ = 1)
      have heval_inj : Function.Injective evalRef := by
        intro y₁ y₂ heq
        apply Subtype.ext
        have hy₁ := Finset.mem_filter.mp y₁.2
        have hy₂ := Finset.mem_filter.mp y₂.2
        have hdiff := sub_eq_smul_of_orthLineProj_eq (hy₁.2.trans hy₂.2.symm)
        have hbin₁ := (isInnerBinaryScalarProductPair_iff ℝ).mp hpair
          a₁_ref href_A y₁.1 (hF_in_B y₁.1 y₁.2)
        have hbin₂ := (isInnerBinaryScalarProductPair_iff ℝ).mp hpair
          a₁_ref href_A y₂.1 (hF_in_B y₂.1 y₂.2)
        have hinner_eq : ⟪a₁_ref, y₁.1⟫ = ⟪a₁_ref, y₂.1⟫ := by
          dsimp only [evalRef] at heq
          rcases hbin₁ with h0 | h1 <;> rcases hbin₂ with h0' | h1'
          · exact h0.trans h0'.symm
          · simp [h0, h1', zero_ne_one] at heq
          · simp [h1, h0'] at heq
          · exact h1.trans h1'.symm
        have hγ0 : ⟪y₁.1 - y₂.1, b_d⟫ / ⟪b_d, b_d⟫ = 0 := by
          have hd := congrArg (fun z ↦ ⟪a₁_ref, z⟫) hdiff
          rw [inner_sub_right, hinner_eq, sub_self, real_inner_smul_right, href1, mul_one] at hd
          exact hd.symm
        rw [hγ0, zero_smul] at hdiff
        exact sub_eq_zero.mp hdiff
      calc F.card = Fintype.card F := (Fintype.card_coe F).symm
        _ ≤ Fintype.card Bool := Fintype.card_le_of_injective evalRef heval_inj
        _ = 2 := Fintype.card_bool

/-- **Three-Part Partition Specification**: `B̂` and `(orthLineProj b_d) '' B̂` decompose into
pairwise disjoint parts `(B*, B₀, B₁)` with `|B*| = |π(B*)|`, `|B₀| = 2 |π(B₀)|`,
`|B₁| = 2 |π(B₁)|`, `0, b_d ∈ B₁ ⊆ B`, and `B₀ ⊆ A₀^⊥`. -/
theorem projPartition_spec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] {A B : Finset E} {b_d a₁_ref : E}
    (hspanA : Submodule.span ℝ (A : Set E) = ⊤)
    (hspanB : Submodule.span ℝ (B : Set E) = ⊤)
    (hpair : IsInnerBinaryScalarProductPair ℝ (A : Set E) (B : Set E))
    (h0B : (0 : E) ∈ B) (hbdB : b_d ∈ B) (hbd_ne : b_d ≠ 0)
    (ha₁_ref : a₁_ref ∈ binarySliceOne A b_d) :
    let A₀ := binarySliceZero A b_d
    let A₁ := binarySliceOne A b_d
    let B_hat := signedFlipFinset A₀ A₁ B a₁_ref
    let π := orthLineProj b_d
    let B_star := projSingletons B_hat b_d
    let B_zero := projZeroDoubles A₀ B_hat b_d
    let B_one := projOneDoubles A₀ B_hat b_d
    Disjoint B_star B_zero ∧ Disjoint B_star B_one ∧ Disjoint B_zero B_one ∧
      B_star ∪ B_zero ∪ B_one = B_hat ∧
      B_star.card + B_zero.card + B_one.card = B.card ∧
      Disjoint (B_star.image π) (B_zero.image π) ∧
      Disjoint (B_star.image π) (B_one.image π) ∧
      Disjoint (B_zero.image π) (B_one.image π) ∧
      (B_star.image π) ∪ (B_zero.image π) ∪ (B_one.image π) = B_hat.image π ∧
      B_star.card = (B_star.image π).card ∧
      B_zero.card = 2 * (B_zero.image π).card ∧
      B_one.card = 2 * (B_one.image π).card ∧
      (0 : E) ∈ B_one ∧ b_d ∈ B_one ∧ B_one ⊆ B ∧
      (∀ x ∈ B_zero, ∀ a ∈ A₀, ⟪a, x⟫ = 0) := by
  intro A₀ A₁ B_hat π B_star B_zero B_one
  have hspec := signedFlipFinset_spec hspanA hspanB hpair h0B hbdB hbd_ne ha₁_ref
  have hmem_star : ∀ x, x ∈ B_star ↔
      x ∈ B_hat ∧ (B_hat.filter fun y ↦ π y = π x).card = 1 := by
    intro x; unfold B_star projSingletons; simp [π]
  have hmem_zero : ∀ x, x ∈ B_zero ↔
      x ∈ B_hat ∧ 2 ≤ (B_hat.filter fun y ↦ π y = π x).card ∧
        π x ≠ 0 ∧ ∀ a ∈ A₀, ⟪a, π x⟫ = 0 := by
    intro x; unfold B_zero projZeroDoubles; simp [π]
  have hmem_one : ∀ x, x ∈ B_one ↔
      x ∈ B_hat ∧ 2 ≤ (B_hat.filter fun y ↦ π y = π x).card ∧
        (π x = 0 ∨ ∃ a ∈ A₀, ⟪a, π x⟫ ≠ 0) := by
    intro x; unfold B_one projOneDoubles; simp [π]
  have hdisj_sz : Disjoint B_star B_zero := Finset.disjoint_left.mpr fun x hs hz ↦ by
    have h1 := (hmem_star x).mp hs; have h2 := (hmem_zero x).mp hz; omega
  have hdisj_so : Disjoint B_star B_one := Finset.disjoint_left.mpr fun x hs ho ↦ by
    have h1 := (hmem_star x).mp hs; have h2 := (hmem_one x).mp ho; omega
  have hdisj_zo : Disjoint B_zero B_one := Finset.disjoint_left.mpr fun x hz ho ↦ by
    rcases ((hmem_one x).mp ho).2.2 with h0 | ⟨a, ha, hne⟩
    · exact ((hmem_zero x).mp hz).2.2.1 h0
    · exact hne (((hmem_zero x).mp hz).2.2.2 a ha)
  have hunion : B_star ∪ B_zero ∪ B_one = B_hat := by
    ext x
    simp only [Finset.mem_union, hmem_star, hmem_zero, hmem_one]
    constructor
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    · intro hx
      have hpos : 1 ≤ (B_hat.filter fun y ↦ π y = π x).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
      rcases eq_or_lt_of_le hpos with heq1 | hgt1
      · exact Or.inl (Or.inl ⟨hx, heq1.symm⟩)
      · by_cases hp0 : π x = 0
        · exact Or.inr ⟨hx, hgt1, Or.inl hp0⟩
        · by_cases horth : ∀ a ∈ A₀, ⟪a, π x⟫ = 0
          · exact Or.inl (Or.inr ⟨hx, hgt1, hp0, horth⟩)
          · push Not at horth
            exact Or.inr ⟨hx, hgt1, Or.inr horth⟩
  have hcard_sum : B_star.card + B_zero.card + B_one.card = B.card := by
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_so, hdisj_zo⟩),
      Finset.card_union_of_disjoint hdisj_sz, hspec.1] at hc
    exact hc
  have hdisj_isz : Disjoint (B_star.image π) (B_zero.image π) := by
    rw [Finset.disjoint_left]
    intro u hus huz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hus
    obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp huz
    have h1 := ((hmem_star x).mp hx).2
    have h2 := ((hmem_zero y).mp hy).2.1
    rw [hy_eq] at h2; omega
  have hdisj_iso : Disjoint (B_star.image π) (B_one.image π) := by
    rw [Finset.disjoint_left]
    intro u hus huo
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hus
    obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp huo
    have h1 := ((hmem_star x).mp hx).2
    have h2 := ((hmem_one y).mp hy).2.1
    rw [hy_eq] at h2; omega
  have hdisj_izo : Disjoint (B_zero.image π) (B_one.image π) := by
    rw [Finset.disjoint_left]
    intro u huz huo
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp huz
    obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp huo
    have hz := ((hmem_zero x).mp hx).2.2
    have ho := ((hmem_one y).mp hy).2.2
    rw [hy_eq] at ho
    rcases ho with h0 | ⟨a, ha, hne⟩
    · exact hz.1 h0
    · exact hne (hz.2 a ha)
  have hunion_img : (B_star.image π) ∪ (B_zero.image π) ∪ (B_one.image π) = B_hat.image π := by
    rw [← Finset.image_union, ← Finset.image_union, hunion]
  have hstar_card : B_star.card = (B_star.image π).card := by
    symm
    refine Finset.card_image_of_injOn fun x hx y hy hxy ↦ ?_
    have hx' := (hmem_star x).mp hx
    have hy' := (hmem_star y).mp hy
    have hmem_x : x ∈ B_hat.filter (fun z ↦ π z = π x) := Finset.mem_filter.mpr ⟨hx'.1, rfl⟩
    have hmem_y : y ∈ B_hat.filter (fun z ↦ π z = π x) := Finset.mem_filter.mpr ⟨hy'.1, hxy.symm⟩
    exact Finset.card_le_one.mp hx'.2.le x hmem_x y hmem_y
  have htwo_fiber : ∀ S : Finset E, S ⊆ B_hat →
      (∀ x ∈ S, 2 ≤ (B_hat.filter fun z ↦ π z = π x).card) →
      (∀ x ∈ S, ∀ y ∈ B_hat, π y = π x → y ∈ S) →
      S.card = 2 * (S.image π).card := by
    intro S hSB hge2 hfull
    rw [Finset.card_eq_sum_card_image π S]
    have hfib : ∀ u ∈ S.image π, (S.filter fun z ↦ π z = u).card = 2 := by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      have heq_f : (S.filter fun z ↦ π z = π x) = (B_hat.filter fun z ↦ π z = π x) := by
        ext z
        simp only [Finset.mem_filter]
        exact ⟨fun h ↦ ⟨hSB h.1, h.2⟩, fun h ↦ ⟨hfull x hx z h.1 h.2, h.2⟩⟩
      rw [heq_f]
      exact le_antisymm
        (card_fiber_orthLineProj_le_two hspanA hspanB hpair h0B hbdB hbd_ne ha₁_ref (π x))
        (hge2 x hx)
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hzero_card : B_zero.card = 2 * (B_zero.image π).card :=
    htwo_fiber B_zero (fun x hx ↦ ((hmem_zero x).mp hx).1)
      (fun x hx ↦ ((hmem_zero x).mp hx).2.1)
      (fun x hx y hy hxy ↦ by
        have hx' := (hmem_zero x).mp hx
        exact (hmem_zero y).mpr ⟨hy, by rw [hxy]; exact hx'.2.1,
          by rw [hxy]; exact hx'.2.2.1, by simpa [hxy] using hx'.2.2.2⟩)
  have hone_card : B_one.card = 2 * (B_one.image π).card :=
    htwo_fiber B_one (fun x hx ↦ ((hmem_one x).mp hx).1)
      (fun x hx ↦ ((hmem_one x).mp hx).2.1)
      (fun x hx y hy hxy ↦ by
        have hx' := (hmem_one x).mp hx
        exact (hmem_one y).mpr ⟨hy, by rw [hxy]; exact hx'.2.1, by rw [hxy]; exact hx'.2.2⟩)
  have hfib0 := fiber_orthLineProj_zero hspanA hspanB hpair h0B hbdB hbd_ne ha₁_ref
  have hcard_fib0 : (B_hat.filter fun y ↦ π y = 0).card = 2 := by
    rw [hfib0, Finset.card_pair hbd_ne.symm]
  have h0_B₁ : (0 : E) ∈ B_one := (hmem_one 0).mpr
    ⟨hspec.2.2.1, by rw [map_zero, hcard_fib0], Or.inl (map_zero _)⟩
  have hbd_B₁ : b_d ∈ B_one := (hmem_one b_d).mpr
    ⟨hspec.2.2.2.1, by rw [orthLineProj_self hbd_ne, hcard_fib0], Or.inl (orthLineProj_self hbd_ne)⟩
  have hB₁_sub : B_one ⊆ B := by
    intro x hx
    obtain ⟨hx_hat, _, hcases⟩ := (hmem_one x).mp hx
    rcases hcases with hp0 | ⟨a, ha, hne⟩
    · have hx_fib : x ∈ ({0, b_d} : Finset E) := by
        rw [← hfib0]
        exact Finset.mem_filter.mpr ⟨hx_hat, hp0⟩
      rcases Finset.mem_insert.mp hx_fib with rfl | hbd
      · exact h0B
      · rw [Finset.mem_singleton.mp hbd]; exact hbdB
    · refine hspec.2.2.2.2.2.2.2.1 x hx_hat ⟨a, ha, ?_⟩
      rwa [← inner_orthLineProj_of_orth (mem_binarySliceZero.mp ha).2]
  have hB₀_orth : ∀ x ∈ B_zero, ∀ a ∈ A₀, ⟪a, x⟫ = 0 := by
    intro x hx a ha
    rw [← inner_orthLineProj_of_orth (mem_binarySliceZero.mp ha).2]
    exact ((hmem_zero x).mp hx).2.2.2 a ha
  exact ⟨hdisj_sz, hdisj_so, hdisj_zo, hunion, hcard_sum, hdisj_isz, hdisj_iso, hdisj_izo,
    hunion_img, hstar_card, hzero_card, hone_card, h0_B₁, hbd_B₁, hB₁_sub, hB₀_orth⟩

/-- **Fiber Pairing on `B₁` (Claim 4 on `B₁`)**: every vector in `B₁` has constant `{0}` or `{1}`
inner product on `A₁`, and every `u ∈ π(B₁)` has preimage `{b₀, b₀ + b_d} ⊆ B₁` where `b₀` is
identically `0` on `A₁` and `b₀ + b_d` is identically `1` on `A₁`. -/
theorem projOneDoubles_fiber_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] {A B : Finset E} {b_d a₁_ref : E}
    (hspanA : Submodule.span ℝ (A : Set E) = ⊤)
    (hspanB : Submodule.span ℝ (B : Set E) = ⊤)
    (hpair : IsInnerBinaryScalarProductPair ℝ (A : Set E) (B : Set E))
    (h0B : (0 : E) ∈ B) (hbdB : b_d ∈ B) (hbd_ne : b_d ≠ 0)
    (ha₁_ref : a₁_ref ∈ binarySliceOne A b_d) :
    let A₀ := binarySliceZero A b_d
    let A₁ := binarySliceOne A b_d
    let B_hat := signedFlipFinset A₀ A₁ B a₁_ref
    let B_one := projOneDoubles A₀ B_hat b_d
    (∀ b ∈ B_one, (∀ a₁ ∈ A₁, ⟪a₁, b⟫ = 0) ∨ (∀ a₁ ∈ A₁, ⟪a₁, b⟫ = 1)) ∧
      (∀ u ∈ B_one.image (orthLineProj b_d),
        ∃ b₀ ∈ B_one, orthLineProj b_d b₀ = u ∧
          (∀ a₁ ∈ A₁, ⟪a₁, b₀⟫ = 0) ∧ b₀ + b_d ∈ B_one) := by
  intro A₀ A₁ B_hat B_one
  have hpart := projPartition_spec hspanA hspanB hpair h0B hbdB hbd_ne ha₁_ref
  have hB₁_sub_B : B_one ⊆ B := hpart.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let π := orthLineProj b_d
  have hmem_one : ∀ x, x ∈ B_one ↔
      x ∈ B_hat ∧ 2 ≤ (B_hat.filter fun y ↦ π y = π x).card ∧
        (π x = 0 ∨ ∃ a ∈ A₀, ⟪a, π x⟫ ≠ 0) := by
    intro x; unfold B_one projOneDoubles; simp [π]
  have htwo_pair : ∀ x ∈ B_one, ∃ y ∈ B_one, y ≠ x ∧ π y = π x := by
    intro x hx
    have hx' := (hmem_one x).mp hx
    let Fx := B_hat.filter fun y ↦ π y = π x
    have hxFx : x ∈ Fx := Finset.mem_filter.mpr ⟨hx'.1, rfl⟩
    have hpos : 0 < (Fx.erase x).card := by
      have hc := Finset.card_erase_add_one hxFx
      have hge : 2 ≤ Fx.card := hx'.2.1
      omega
    obtain ⟨y, hy_er⟩ := Finset.card_pos.mp hpos
    obtain ⟨hy_ne, hy_mem⟩ := Finset.mem_erase.mp hy_er
    have hy_f := Finset.mem_filter.mp hy_mem
    refine ⟨y, (hmem_one y).mpr ⟨hy_f.1, by rw [hy_f.2]; exact hx'.2.1,
      by rw [hy_f.2]; exact hx'.2.2⟩, hy_ne, hy_f.2⟩
  have hpair_diff : ∀ x ∈ B_one, ∀ y ∈ B_one, y ≠ x → π y = π x →
      ((∀ a₁ ∈ A₁, ⟪a₁, x⟫ = 0) ∧ y = x + b_d) ∨
        ((∀ a₁ ∈ A₁, ⟪a₁, x⟫ = 1) ∧ x = y + b_d) := by
    intro x hx y hy hne hπeq
    have hdiff := sub_eq_smul_of_orthLineProj_eq hπeq.symm
    set γ : ℝ := ⟪x - y, b_d⟫ / ⟪b_d, b_d⟫
    have hγ_ne : γ ≠ 0 := fun h0 ↦ hne.symm (sub_eq_zero.mp (by rw [hdiff, h0, zero_smul]))
    have href_A : a₁_ref ∈ A := (mem_binarySliceOne.mp ha₁_ref).1
    have href1 : ⟪a₁_ref, b_d⟫ = 1 := (mem_binarySliceOne.mp ha₁_ref).2
    have hx_ref := (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a₁_ref href_A x (hB₁_sub_B hx)
    have hy_ref := (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a₁_ref href_A y (hB₁_sub_B hy)
    have hd_ref : ⟪a₁_ref, x⟫ - ⟪a₁_ref, y⟫ = γ := by
      rw [← inner_sub_right, hdiff, real_inner_smul_right, href1, mul_one]
    have hγ_pm : γ = -1 ∨ γ = 1 := by
      rcases hx_ref with h0 | h1 <;> rcases hy_ref with h0' | h1'
      · exact absurd (by linarith : γ = 0) hγ_ne
      · left; linarith
      · right; linarith
      · exact absurd (by linarith : γ = 0) hγ_ne
    rcases hγ_pm with hγm1 | hγ1
    · left
      refine ⟨fun a₁ ha₁ ↦ ?_, by
        have h1 : x - y = -b_d := by rw [hdiff, hγm1, neg_one_smul]
        calc y = x - (x - y) := by abel
          _ = x - (-b_d) := by rw [h1]
          _ = x + b_d := sub_neg_eq_add x b_d⟩
      have ha₁_A : a₁ ∈ A := (mem_binarySliceOne.mp ha₁).1
      have ha₁_1 : ⟪a₁, b_d⟫ = 1 := (mem_binarySliceOne.mp ha₁).2
      have hda : ⟪a₁, x⟫ - ⟪a₁, y⟫ = -1 := by
        rw [← inner_sub_right, hdiff, hγm1, neg_one_smul, inner_neg_right, ha₁_1]
      rcases (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a₁ ha₁_A x (hB₁_sub_B hx) with h0 | h1
        <;> rcases (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a₁ ha₁_A y (hB₁_sub_B hy)
        with h0' | h1' <;> linarith
    · right
      refine ⟨fun a₁ ha₁ ↦ ?_, by
        have h1 : x - y = b_d := by rw [hdiff, hγ1, one_smul]
        exact sub_eq_iff_eq_add'.mp h1⟩
      have ha₁_A : a₁ ∈ A := (mem_binarySliceOne.mp ha₁).1
      have ha₁_1 : ⟪a₁, b_d⟫ = 1 := (mem_binarySliceOne.mp ha₁).2
      have hda : ⟪a₁, x⟫ - ⟪a₁, y⟫ = 1 := by
        rw [← inner_sub_right, hdiff, hγ1, one_smul, ha₁_1]
      rcases (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a₁ ha₁_A x (hB₁_sub_B hx) with h0 | h1
        <;> rcases (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a₁ ha₁_A y (hB₁_sub_B hy)
        with h0' | h1' <;> linarith
  refine ⟨fun b hb ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨y, hy, hne, hπeq⟩ := htwo_pair b hb
    rcases hpair_diff b hb y hy hne hπeq with ⟨h0, _⟩ | ⟨h1, _⟩
    · exact Or.inl h0
    · exact Or.inr h1
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, hne, hπeq⟩ := htwo_pair x hx
    rcases hpair_diff x hx y hy hne hπeq with ⟨h0, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨x, hx, rfl, h0, hy⟩
    · obtain ⟨h0y, _⟩ | ⟨_, hy_eq⟩ := hpair_diff y hy (y + b_d) hx hne.symm hπeq.symm
      · exact ⟨y, hy, hπeq, h0y, hx⟩
      · exfalso
        have hbb : (2 : ℝ) • b_d = 0 := by
          rw [two_smul]
          calc b_d + b_d = (y + b_d + b_d) - y := by abel
            _ = y - y := by rw [← hy_eq]
            _ = 0 := sub_self y
        exact hbd_ne ((smul_eq_zero.mp hbb).resolve_left two_ne_zero)

/-- When `dim(span A₀) = dim E - 1` (`dim E ≥ 1`), `projZeroDoubles` is empty (`B₀ = ∅`). -/
theorem projZeroDoubles_eq_empty_of_finrank_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A B : Finset E} {b_d a₁_ref : E}
    (hd : 1 ≤ Module.finrank ℝ E) (hbd_ne : b_d ≠ 0)
    (hdim : Module.finrank ℝ (Submodule.span ℝ (binarySliceZero A b_d : Set E)) =
      Module.finrank ℝ E - 1) :
    projZeroDoubles (binarySliceZero A b_d)
      (signedFlipFinset (binarySliceZero A b_d) (binarySliceOne A b_d) B a₁_ref) b_d = ∅ := by
  classical
  let A₀ := binarySliceZero A b_d
  let U : Submodule ℝ E := (Submodule.span ℝ ({b_d} : Set E))ᗮ
  let U₀ : Submodule ℝ E := Submodule.span ℝ (A₀ : Set E)
  have hU₀_le : U₀ ≤ U := by
    rw [Submodule.span_le]
    intro a ha
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact (mem_binarySliceZero.mp ha).2
  have hU_dim : Module.finrank ℝ U = Module.finrank ℝ E - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({b_d} : Set E))
    rw [finrank_span_singleton hbd_ne] at hsum
    change 1 + Module.finrank ℝ U = Module.finrank ℝ E at hsum
    omega
  have hU₀_eq : U₀ = U := Submodule.eq_of_le_of_finrank_eq hU₀_le (hdim.trans hU_dim.symm)
  ext x
  unfold projZeroDoubles
  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro _ _ hp_ne horth
  have hp_mem_U : orthLineProj b_d x ∈ U := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact inner_orthLineProj_right hbd_ne x
  have hp_mem_U₀ : orthLineProj b_d x ∈ U₀ := hU₀_eq.symm ▸ hp_mem_U
  have hall0 : ∀ w ∈ U₀, ⟪w, orthLineProj b_d x⟫ = 0 := fun w hw ↦ by
    induction hw using Submodule.span_induction with
    | mem a ha => exact horth a ha
    | zero => exact inner_zero_left _
    | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    | smul c u _ hu => rw [real_inner_smul_left, hu, mul_zero]
  exact hp_ne (inner_self_eq_zero.mp (hall0 _ hp_mem_U₀))

/-- When `dim(span A₀) = dim E - 1` (`dim E ≥ 1`), no element of `B` is negated by
`signedFlipFinset`, so `B̂ = B`. -/
theorem signedFlipFinset_eq_self_of_finrank_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A B : Finset E} {b_d a₁_ref : E}
    (hd : 1 ≤ Module.finrank ℝ E)
    (hbd_ne : b_d ≠ 0) (ha₁_ref : a₁_ref ∈ binarySliceOne A b_d)
    (hdim : Module.finrank ℝ (Submodule.span ℝ (binarySliceZero A b_d : Set E)) =
      Module.finrank ℝ E - 1) :
    signedFlipFinset (binarySliceZero A b_d) (binarySliceOne A b_d) B a₁_ref = B := by
  classical
  let A₀ := binarySliceZero A b_d
  let A₁ := binarySliceOne A b_d
  let U : Submodule ℝ E := (Submodule.span ℝ ({b_d} : Set E))ᗮ
  let U₀ : Submodule ℝ E := Submodule.span ℝ (A₀ : Set E)
  have hU₀_le : U₀ ≤ U := by
    rw [Submodule.span_le]
    intro a ha
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact (mem_binarySliceZero.mp ha).2
  have hU_dim : Module.finrank ℝ U = Module.finrank ℝ E - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({b_d} : Set E))
    rw [finrank_span_singleton hbd_ne] at hsum
    change 1 + Module.finrank ℝ U = Module.finrank ℝ E at hsum
    omega
  have hU₀_eq : U₀ = U := Submodule.eq_of_le_of_finrank_eq hU₀_le (hdim.trans hU_dim.symm)
  have hid : ∀ b ∈ B, signedFlipElem A₀ A₁ a₁_ref b = b := by
    intro b _hb
    unfold signedFlipElem
    split_ifs with hcond
    · exfalso
      have hp_U : orthLineProj b_d b ∈ U := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
        exact inner_orthLineProj_right hbd_ne b
      have hp_U₀ : orthLineProj b_d b ∈ U₀ := hU₀_eq.symm ▸ hp_U
      have hp0 : orthLineProj b_d b = 0 := by
        have hall0 : ∀ w ∈ U₀, ⟪w, orthLineProj b_d b⟫ = 0 := fun w hw ↦ by
          induction hw using Submodule.span_induction with
          | mem a ha =>
            rw [inner_orthLineProj_of_orth (mem_binarySliceZero.mp ha).2, hcond.1 a ha]
          | zero => exact inner_zero_left _
          | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
          | smul c u _ hu => rw [real_inner_smul_left, hu, mul_zero]
        exact inner_self_eq_zero.mp (hall0 _ hp_U₀)
      have hb_smul : b = (⟪b, b_d⟫ / ⟪b_d, b_d⟫) • b_d := by
        have := sub_eq_smul_of_orthLineProj_eq (u := b_d) (x := b) (y := 0)
          (by rw [hp0, map_zero])
        simpa using this
      obtain ⟨a₁, ha₁, hm1⟩ := hcond.2
      rw [hb_smul, inner_sub_left, real_inner_smul_right, real_inner_smul_right,
        (mem_binarySliceOne.mp ha₁).2, (mem_binarySliceOne.mp ha₁_ref).2, sub_self] at hm1
      norm_num at hm1
    · rfl
  unfold signedFlipFinset
  ext x
  simp only [Finset.mem_image]
  exact ⟨fun ⟨b, hb, heq⟩ ↦ (hid b hb ▸ heq) ▸ hb, fun hx ↦ ⟨x, hx, hid x hx⟩⟩

/-- **Exact Inequality 1 Slack Identity**: when `|A₁| ≤ |A₀|`,
`|A| * |B| + (|A₀| - |A₁|) * |B*| = 2 * |A₀| * |π(B̂)| + |A₁| * (|B₀| + |B₁|)`. -/
theorem card_mul_add_slack_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] {A B : Finset E} {b_d a₁_ref : E}
    (hspanA : Submodule.span ℝ (A : Set E) = ⊤)
    (hspanB : Submodule.span ℝ (B : Set E) = ⊤)
    (hpair : IsInnerBinaryScalarProductPair ℝ (A : Set E) (B : Set E))
    (h0B : (0 : E) ∈ B) (hbdB : b_d ∈ B) (hbd_ne : b_d ≠ 0)
    (ha₁_ref : a₁_ref ∈ binarySliceOne A b_d)
    (hcard_le : (binarySliceOne A b_d).card ≤ (binarySliceZero A b_d).card) :
    let A₀ := binarySliceZero A b_d
    let A₁ := binarySliceOne A b_d
    let B_hat := signedFlipFinset A₀ A₁ B a₁_ref
    let π := orthLineProj b_d
    let B_star := projSingletons B_hat b_d
    let B_zero := projZeroDoubles A₀ B_hat b_d
    let B_one := projOneDoubles A₀ B_hat b_d
    A.card * B.card + (A₀.card - A₁.card) * B_star.card =
      2 * A₀.card * (B_hat.image π).card + A₁.card * (B_zero.card + B_one.card) := by
  intro A₀ A₁ B_hat π B_star B_zero B_one
  have hpart := projPartition_spec hspanA hspanB hpair h0B hbdB hbd_ne ha₁_ref
  have hA_sum : A₀.card + A₁.card = A.card :=
    card_binarySliceZero_add_card_binarySliceOne fun a ha ↦
      (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a ha b_d hbdB
  have hB_sum : B_star.card + B_zero.card + B_one.card = B.card := hpart.2.2.2.2.1
  have himg_sum : (B_hat.image π).card =
      (B_star.image π).card + (B_zero.image π).card + (B_one.image π).card := by
    have hc := congrArg Finset.card hpart.2.2.2.2.2.2.2.2.1
    rw [Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr ⟨hpart.2.2.2.2.2.2.1, hpart.2.2.2.2.2.2.2.1⟩),
      Finset.card_union_of_disjoint hpart.2.2.2.2.2.1] at hc
    exact hc.symm
  have hs_c : B_star.card = (B_star.image π).card := hpart.2.2.2.2.2.2.2.2.2.1
  have hz_c : B_zero.card = 2 * (B_zero.image π).card := hpart.2.2.2.2.2.2.2.2.2.2.1
  have ho_c : B_one.card = 2 * (B_one.image π).card := hpart.2.2.2.2.2.2.2.2.2.2.2.1
  have h2img : 2 * (B_hat.image π).card = 2 * B_star.card + B_zero.card + B_one.card := by omega
  have hsub_add : A₀.card - A₁.card + A₁.card = A₀.card := Nat.sub_add_cancel hcard_le
  calc A.card * B.card + (A₀.card - A₁.card) * B_star.card
      = (A₀.card + A₁.card) * (B_star.card + B_zero.card + B_one.card) +
          (A₀.card - A₁.card) * B_star.card := by rw [← hA_sum, ← hB_sum]
    _ = A₀.card * (B_star.card + B_zero.card + B_one.card) +
          (A₁.card * B_star.card + (A₀.card - A₁.card) * B_star.card) +
          A₁.card * (B_zero.card + B_one.card) := by ring
    _ = A₀.card * (B_star.card + B_zero.card + B_one.card) +
          A₀.card * B_star.card + A₁.card * (B_zero.card + B_one.card) := by
        rw [← Nat.add_mul, add_comm A₁.card, hsub_add]
    _ = A₀.card * (2 * B_star.card + B_zero.card + B_one.card) +
          A₁.card * (B_zero.card + B_one.card) := by ring
    _ = 2 * A₀.card * (B_hat.image π).card + A₁.card * (B_zero.card + B_one.card) := by
        rw [← h2img]; ring

/-- **Claim 5 and Equation (4)**: `|A₁| * |B₁| ≤ 2 ^ d` and `|A₀| * (|B₀| + 2) ≤ 2 ^ d`. -/
theorem card_slice_mul_doubles_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A B : Finset E} {b_d a₁_ref : E}
    (hspanA : Submodule.span ℝ (A : Set E) = ⊤)
    (hspanB : Submodule.span ℝ (B : Set E) = ⊤)
    (hpair : IsInnerBinaryScalarProductPair ℝ (A : Set E) (B : Set E))
    (h0B : (0 : E) ∈ B) (hbdB : b_d ∈ B) (hbd_ne : b_d ≠ 0)
    (ha₁_ref : a₁_ref ∈ binarySliceOne A b_d) :
    let A₀ := binarySliceZero A b_d
    let A₁ := binarySliceOne A b_d
    let B_hat := signedFlipFinset A₀ A₁ B a₁_ref
    let B_zero := projZeroDoubles A₀ B_hat b_d
    let B_one := projOneDoubles A₀ B_hat b_d
    A₁.card * B_one.card ≤ 2 ^ Module.finrank ℝ E ∧
      A₀.card * (B_zero.card + 2) ≤ 2 ^ Module.finrank ℝ E := by
  classical
  intro A₀ A₁ B_hat B_zero B_one
  have hspec := signedFlipFinset_spec hspanA hspanB hpair h0B hbdB hbd_ne ha₁_ref
  have hpart := projPartition_spec hspanA hspanB hpair h0B hbdB hbd_ne ha₁_ref
  have hfib_one := (projOneDoubles_fiber_pair hspanA hspanB hpair h0B hbdB hbd_ne ha₁_ref).1
  have hA₁_sub : A₁ ⊆ A := fun a ha ↦ (mem_binarySliceOne.mp ha).1
  have hA₀_sub : A₀ ⊆ A := fun a ha ↦ (mem_binarySliceZero.mp ha).1
  have hA₁_card := card_le_two_pow_finrank_vectorSpan_of_innerPair hspanB hpair hA₁_sub
  have hA₀_card := card_le_two_pow_finrank_vectorSpan_of_innerPair hspanB hpair hA₀_sub
  have hB₁_sub_B : B_one ⊆ B := hpart.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hB₁_card := card_le_two_pow_finrank_span_of_signFlip hspanA hpair
    (fun s hs ↦ Or.inl (hB₁_sub_B hs))
    (hspec.2.2.2.2.2.1.mono (Finset.coe_subset.mpr fun x hx ↦
      (by unfold B_one projOneDoubles at hx; exact (Finset.mem_filter.mp hx).1)))
  have hdim₁ : Module.finrank ℝ (vectorSpan ℝ (A₁ : Set E)) +
      Module.finrank ℝ (Submodule.span ℝ (B_one : Set E)) ≤ Module.finrank ℝ E := by
    refine finrank_vectorSpan_add_finrank_span_le fun y hy x₁ hx₁ x₂ hx₂ ↦ ?_
    rcases hfib_one y hy with h0 | h1
    · rw [h0 x₁ hx₁, h0 x₂ hx₂]
    · rw [h1 x₁ hx₁, h1 x₂ hx₂]
  have hprod₁ : A₁.card * B_one.card ≤ 2 ^ Module.finrank ℝ E := by
    calc A₁.card * B_one.card
        ≤ 2 ^ Module.finrank ℝ (vectorSpan ℝ (A₁ : Set E)) *
            2 ^ Module.finrank ℝ (Submodule.span ℝ (B_one : Set E)) :=
          Nat.mul_le_mul hA₁_card hB₁_card
      _ = 2 ^ (Module.finrank ℝ (vectorSpan ℝ (A₁ : Set E)) +
            Module.finrank ℝ (Submodule.span ℝ (B_one : Set E))) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ Module.finrank ℝ E := Nat.pow_le_pow_right (by omega) hdim₁
  let B₀_ext : Finset E := insert 0 (insert b_d B_zero)
  have h0_not_B₀ : (0 : E) ∉ B_zero :=
    Finset.disjoint_right.mp hpart.2.2.1 hpart.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbd_not_B₀ : b_d ∉ B_zero :=
    Finset.disjoint_right.mp hpart.2.2.1 hpart.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hB₀_ext_card : B₀_ext.card = B_zero.card + 2 := by
    have h0_not_ins : (0 : E) ∉ insert b_d B_zero := by
      rw [Finset.mem_insert]
      rintro (h0bd | h0z)
      · exact hbd_ne h0bd.symm
      · exact h0_not_B₀ h0z
    rw [Finset.card_insert_of_notMem h0_not_ins, Finset.card_insert_of_notMem hbd_not_B₀]
  have hB₀_ext_sub : B₀_ext ⊆ B_hat := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hspec.2.2.1
    · rcases Finset.mem_insert.mp hx' with rfl | hxz
      · exact hspec.2.2.2.1
      · unfold B_zero projZeroDoubles at hxz; exact (Finset.mem_filter.mp hxz).1
  have hB₀_ext_card_le := card_le_two_pow_finrank_span_of_signFlip hspanA hpair
    (fun s hs ↦ hspec.2.2.2.2.1 s (hB₀_ext_sub hs))
    (hspec.2.2.2.2.2.1.mono (Finset.coe_subset.mpr hB₀_ext_sub))
  have hdim₀ : Module.finrank ℝ (vectorSpan ℝ (A₀ : Set E)) +
      Module.finrank ℝ (Submodule.span ℝ (B₀_ext : Set E)) ≤ Module.finrank ℝ E := by
    refine finrank_vectorSpan_add_finrank_span_le fun y hy x₁ hx₁ x₂ hx₂ ↦ ?_
    have hy0 : ∀ a ∈ A₀, ⟪a, y⟫ = 0 := by
      intro a ha
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact inner_zero_right a
      · rcases Finset.mem_insert.mp hy' with rfl | hyz
        · exact (mem_binarySliceZero.mp ha).2
        · exact hpart.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 y hyz a ha
    rw [hy0 x₁ hx₁, hy0 x₂ hx₂]
  have hprod₀ : A₀.card * (B_zero.card + 2) ≤ 2 ^ Module.finrank ℝ E := by
    rw [← hB₀_ext_card]
    calc A₀.card * B₀_ext.card
        ≤ 2 ^ Module.finrank ℝ (vectorSpan ℝ (A₀ : Set E)) *
            2 ^ Module.finrank ℝ (Submodule.span ℝ (B₀_ext : Set E)) :=
          Nat.mul_le_mul hA₀_card hB₀_ext_card_le
      _ = 2 ^ (Module.finrank ℝ (vectorSpan ℝ (A₀ : Set E)) +
            Module.finrank ℝ (Submodule.span ℝ (B₀_ext : Set E))) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ Module.finrank ℝ E := Nat.pow_le_pow_right (by omega) hdim₀
  exact ⟨hprod₁, hprod₀⟩

end FiberPartition

end Convex
