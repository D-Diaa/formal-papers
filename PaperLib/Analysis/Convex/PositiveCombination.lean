/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Tactic.Positivity
import TauCeti.Topology.Semicontinuity.CompactInfimum

/-!
# Positive Convex Combinations and Strict Affine Upper Bounds

This module develops compactness, connectedness, and semicontinuity machinery for finite convex
combinations of convex lower semicontinuous functions on compact convex sets, together with strict
linear and affine upper bounds for concave upper semicontinuous functions and sharp boundary
semicontinuity counterexamples, all proved under standard Lean axioms.

## Main definitions

- `PaperLib.Convex.convexComboFun`, `PaperLib.Convex.nonposLocus`,
  `PaperLib.Convex.IsFinConvexCombo`: pointwise convex combinations `(1 - t) f₀ + t f₁`,
  nonpositive loci `{x ∈ X | f x ≤ 0}`, and finite convex combinations of indexed families.
- `PaperLib.Convex.boundaryJumpConvex₀`, `PaperLib.Convex.boundaryJumpConcave`,
  `PaperLib.Convex.boundaryJumpLinearFamily`, `PaperLib.Convex.parabolaRegion`,
  `PaperLib.Convex.parabolaConcave`: 1D boundary-jump and 2D curved-boundary
  Gale–Klee–Rockafellar counterexample constructions.

## Main results

- `PaperLib.Convex.ConcaveOn.continuous_of_univ`, `PaperLib.Convex.ConvexOn.continuous_of_univ`,
  `PaperLib.Convex.ConcaveOn.comp_monotone_univ`,
  `PaperLib.Convex.UpperSemicontinuousOn.comp_concaveOn_monotone`: global continuity on
  finite-dimensional real normed spaces and preservation under monotone concave post-composition.
- `PaperLib.Convex.disjoint_nonposLocus_of_pos_or_pos`, `PaperLib.Convex.convexOn_convexComboFun`,
  `PaperLib.Convex.lowerSemicontinuousOn_convexComboFun`,
  `PaperLib.Convex.LowerSemicontinuousOn.isCompact_nonposLocus`,
  `PaperLib.Convex.LowerSemicontinuousOn.isClosed_nonposLocus`,
  `PaperLib.Convex.nonposLocus_convexComboFun_subset_or_subset`,
  `PaperLib.Convex.isClosed_Icc_inter_nonposLocus_nonempty`: compactness, closedness, and
  connectedness properties of nonpositive loci and convex combinations.
- `PaperLib.Convex.exists_pos_convexCombo_of_convexOn_lowerSemicontinuousOn`,
  `PaperLib.Convex.isFinConvexCombo_single`, `PaperLib.Convex.exists_isFinConvexCombo_real`,
  `PaperLib.Convex.exists_not_isFinConvexCombo_real`,
  `PaperLib.Convex.exists_pos_fin_convexCombo_of_convexOn_lowerSemicontinuousOn`: two-function
  and finite-family positive convex combination theorems on compact convex sets.
- `PaperLib.Convex.exists_strict_convex_upper_bound_of_concaveOn_upperSemicontinuousOn`,
`PaperLib.Convex.exists_strict_continuousLinearMap_upper_bound_of_concaveOn_upperSemicontinuousOn`,
`PaperLib.Convex.exists_strict_continuousAffineMap_upper_bound_of_concaveOn_upperSemicontinuousOn`:
  global strict convex, continuous linear, and continuous affine upper bounds for concave upper
  semicontinuous functions on compact convex sets.
- `PaperLib.Convex.not_exists_pos_convexCombo_boundaryJumpConvex₀`,
  `PaperLib.Convex.not_exists_strict_upper_bound_boundaryJumpConcave`,
  `PaperLib.Convex.isCompact_parabolaRegion`, `PaperLib.Convex.convex_parabolaRegion`,
  `PaperLib.Convex.concaveOn_parabolaConcave`,
  `PaperLib.Convex.upperSemicontinuousOn_parabolaConcave`,
  `PaperLib.Convex.not_lowerSemicontinuousOn_parabolaConcave`,
  `PaperLib.Convex.not_continuousOn_parabolaConcave`: sharp boundary semicontinuity
  counterexamples.

## References

- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  doi:10.1515/9781400873173.
- J. Borwein and A. Lewis, *Convex Analysis and Nonlinear Optimization*, Springer, 2006,
  doi:10.1007/978-0-387-31256-9.
- M. Sion, "On general minimax theorems", *Pacific Journal of Mathematics* 8 (1958), 171–176,
  doi:10.2140/pjm.1958.8.171.
- J.-B. Hiriart-Urruty and C. Lemaréchal, *Convex Analysis and Minimization Algorithms I*,
  Springer, 1993, doi:10.1007/978-3-662-02796-7.
-/

public section

open Set

namespace PaperLib.Convex

/-! ### Concave and convex continuity and monotone composition -/

section ConcaveContinuity

/-- A concave real-valued function on a finite-dimensional real normed space is continuous. -/
theorem ConcaveOn.continuous_of_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ConcaveOn ℝ Set.univ f) : Continuous f :=
  continuousOn_univ.mp (hf.continuousOn isOpen_univ)

/-- A convex real-valued function on a finite-dimensional real normed space is continuous. -/
theorem ConvexOn.continuous_of_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) : Continuous f :=
  continuousOn_univ.mp (hf.continuousOn isOpen_univ)

/-- Post-composition of a concave function with a globally concave monotone function `ℝ → ℝ` is
concave. -/
theorem ConcaveOn.comp_monotone_univ {E : Type*} [AddCommMonoid E] [SMul ℝ E] {X : Set E}
    {f : E → ℝ} {g : ℝ → ℝ} (hg : ConcaveOn ℝ Set.univ g) (hf : ConcaveOn ℝ X f)
    (hgm : Monotone g) : ConcaveOn ℝ X (g ∘ f) :=
  ⟨hf.1, fun x hx y hy _ _ ha hb hab ↦
    (hg.2 (mem_univ (f x)) (mem_univ (f y)) ha hb hab).trans (hgm (hf.2 hx hy ha hb hab))⟩

/-- Post-composition of an upper semicontinuous function with a globally concave monotone function
`ℝ → ℝ` is upper semicontinuous. -/
theorem UpperSemicontinuousOn.comp_concaveOn_monotone {E : Type*} [TopologicalSpace E] {X : Set E}
    {f : E → ℝ} {b : ℝ → ℝ} (hf : UpperSemicontinuousOn f X) (hb : ConcaveOn ℝ Set.univ b)
    (hbm : Monotone b) : UpperSemicontinuousOn (b ∘ f) X :=
  (ConcaveOn.continuous_of_univ hb).comp_upperSemicontinuousOn hf hbm

end ConcaveContinuity

/-! ### Convex combinations and nonpositive loci -/

section ConvexComboBasic

/-- Pointwise convex combination `(1 - t) * f₀ x + t * f₁ x` of two real-valued functions. -/
@[expose] def convexComboFun {E : Type*} (f₀ f₁ : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  (1 - t) * f₀ x + t * f₁ x

theorem convexComboFun_def {E : Type*} (f₀ f₁ : E → ℝ) (t : ℝ) :
    convexComboFun f₀ f₁ t = fun x ↦ (1 - t) * f₀ x + t * f₁ x := rfl

@[simp, grind =]
theorem convexComboFun_apply {E : Type*} (f₀ f₁ : E → ℝ) (t : ℝ) (x : E) :
    convexComboFun f₀ f₁ t x = (1 - t) * f₀ x + t * f₁ x := rfl

@[simp, grind =]
theorem convexComboFun_zero {E : Type*} (f₀ f₁ : E → ℝ) :
    convexComboFun f₀ f₁ 0 = f₀ := by ext x; simp [convexComboFun]

@[simp, grind =]
theorem convexComboFun_one {E : Type*} (f₀ f₁ : E → ℝ) :
    convexComboFun f₀ f₁ 1 = f₁ := by ext x; simp [convexComboFun]

/-- The nonpositive locus `{x ∈ X | f x ≤ 0}` of a real-valued function on a set `X`. -/
@[expose] def nonposLocus {E : Type*} (X : Set E) (f : E → ℝ) : Set E :=
  {x : E | x ∈ X ∧ f x ≤ 0}

theorem nonposLocus_def {E : Type*} (X : Set E) (f : E → ℝ) :
    nonposLocus X f = {x : E | x ∈ X ∧ f x ≤ 0} := rfl

@[simp, grind =]
theorem mem_nonposLocus_iff {E : Type*} {X : Set E} {f : E → ℝ} {x : E} :
    x ∈ nonposLocus X f ↔ x ∈ X ∧ f x ≤ 0 := Iff.rfl

theorem nonposLocus_subset {E : Type*} (X : Set E) (f : E → ℝ) :
    nonposLocus X f ⊆ X := fun _ hx ↦ hx.1

private lemma nonposLocus_eq_inter_preimage {E : Type*} (X : Set E) (f : E → ℝ) :
    nonposLocus X f = X ∩ f ⁻¹' Set.Iic 0 := rfl

/-- If at every point of `X` at least one of `f₀` or `f₁` is strictly positive, then their
nonpositive loci on `X` are disjoint. -/
theorem disjoint_nonposLocus_of_pos_or_pos {E : Type*} {X : Set E} {f₀ f₁ : E → ℝ}
    (hpos : ∀ x ∈ X, 0 < f₀ x ∨ 0 < f₁ x) :
    Disjoint (nonposLocus X f₀) (nonposLocus X f₁) :=
  Set.disjoint_left.mpr fun x hx₀ hx₁ ↦
    (hpos x hx₀.1).elim (not_lt_of_ge hx₀.2) (not_lt_of_ge hx₁.2)

/-- A convex combination of two convex functions on `X` with parameter `t ∈ [0, 1]` is convex on
`X`. -/
theorem convexOn_convexComboFun {E : Type*} [AddCommMonoid E] [SMul ℝ E] {X : Set E}
    {f₀ f₁ : E → ℝ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hf₀ : ConvexOn ℝ X f₀) (hf₁ : ConvexOn ℝ X f₁) :
    ConvexOn ℝ X (convexComboFun f₀ f₁ t) := by
  refine ⟨hf₀.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h0 := hf₀.2 hx hy ha hb hab
  have h1 := hf₁.2 hx hy ha hb hab
  simp only [convexComboFun_apply, smul_eq_mul] at h0 h1 ⊢
  nlinarith [sub_nonneg.mpr ht.2, ht.1]

private lemma lowerSemicontinuousOn_const_mul {E : Type*} [TopologicalSpace E] {X : Set E}
    {f : E → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : LowerSemicontinuousOn f X) :
    LowerSemicontinuousOn (fun x ↦ c * f x) X :=
  (continuous_const.mul continuous_id).comp_lowerSemicontinuousOn hf fun _ _ hle ↦
    mul_le_mul_of_nonneg_left hle hc

/-- A convex combination of two lower semicontinuous functions on `X` with parameter `t ∈ [0, 1]`
is lower semicontinuous on `X`. -/
theorem lowerSemicontinuousOn_convexComboFun {E : Type*} [TopologicalSpace E] {X : Set E}
    {f₀ f₁ : E → ℝ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hf₀ : LowerSemicontinuousOn f₀ X) (hf₁ : LowerSemicontinuousOn f₁ X) :
    LowerSemicontinuousOn (convexComboFun f₀ f₁ t) X := by
  simpa only [convexComboFun_def] using
    (lowerSemicontinuousOn_const_mul (sub_nonneg.mpr ht.2) hf₀).add
      (lowerSemicontinuousOn_const_mul ht.1 hf₁)

/-- The nonpositive locus of a lower semicontinuous function on a compact set is compact. -/
theorem LowerSemicontinuousOn.isCompact_nonposLocus {E : Type*} [TopologicalSpace E] {X : Set E}
    {f : E → ℝ} (hf : LowerSemicontinuousOn f X) (hX : IsCompact X) :
    IsCompact (nonposLocus X f) :=
  nonposLocus_eq_inter_preimage X f ▸ hf.isCompact_inter_preimage_Iic hX 0

/-- The nonpositive locus of a lower semicontinuous function on a compact set in a T2 space is
closed. -/
theorem LowerSemicontinuousOn.isClosed_nonposLocus {E : Type*} [TopologicalSpace E] [T2Space E]
    {X : Set E} {f : E → ℝ} (hf : LowerSemicontinuousOn f X) (hX : IsCompact X) :
    IsClosed (nonposLocus X f) :=
  (LowerSemicontinuousOn.isCompact_nonposLocus hf hX).isClosed

/-- For convex lower semicontinuous `f₀, f₁` on `X` whose pointwise maximum is positive, the
nonpositive locus of `(1 - t) f₀ + t f₁` on `X` is contained in either the nonpositive locus of
`f₀` or that of `f₁`. -/
theorem nonposLocus_convexComboFun_subset_or_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {X : Set E} {f₀ f₁ : E → ℝ}
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hf₀ : ConvexOn ℝ X f₀) (hf₁ : ConvexOn ℝ X f₁)
    (hlsc₀ : LowerSemicontinuousOn f₀ X) (hlsc₁ : LowerSemicontinuousOn f₁ X)
    (hpos : ∀ x ∈ X, 0 < f₀ x ∨ 0 < f₁ x) :
    nonposLocus X (convexComboFun f₀ f₁ t) ⊆ nonposLocus X f₀ ∨
      nonposLocus X (convexComboFun f₀ f₁ t) ⊆ nonposLocus X f₁ := by
  set S : Set E := nonposLocus X (convexComboFun f₀ f₁ t)
  have hS_conv : Convex ℝ S := (convexOn_convexComboFun ht hf₀ hf₁).convex_le 0
  have hS_sub : S ⊆ nonposLocus X f₀ ∪ nonposLocus X f₁ := fun x hx ↦ by
    by_contra hnot
    simp only [mem_union, mem_nonposLocus_iff, not_or, not_and, not_le] at hnot
    have hcomb : 0 < convexComboFun f₀ f₁ t x := by
      rw [convexComboFun_apply]
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simpa using hnot.1 hx.1
      · linarith [mul_nonneg (sub_nonneg.mpr ht.2) (hnot.1 hx.1).le, mul_pos ht0 (hnot.2 hx.1)]
    exact not_lt_of_ge hx.2 hcomb
  obtain ⟨v₀, hv₀_cl, hv₀_eq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp hlsc₀ 0
  obtain ⟨v₁, hv₁_cl, hv₁_eq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp hlsc₁ 0
  have hv₀_loc : nonposLocus X f₀ = X ∩ v₀ := (nonposLocus_eq_inter_preimage X f₀).trans hv₀_eq
  have hv₁_loc : nonposLocus X f₁ = X ∩ v₁ := (nonposLocus_eq_inter_preimage X f₁).trans hv₁_eq
  have hS_cov : S ⊆ v₀ ∪ v₁ := fun x hx ↦
    (hS_sub hx).elim (fun h ↦ Or.inl (hv₀_loc ▸ h).2) (fun h ↦ Or.inr (hv₁_loc ▸ h).2)
  have hS_disj : S ∩ (v₀ ∩ v₁) = ∅ := eq_empty_iff_forall_notMem.mpr fun x ⟨hxS, hxv₀, hxv₁⟩ ↦
    Set.disjoint_left.mp (disjoint_nonposLocus_of_pos_or_pos hpos)
      (show x ∈ nonposLocus X f₀ from hv₀_loc.symm ▸ ⟨hxS.1, hxv₀⟩)
      (show x ∈ nonposLocus X f₁ from hv₁_loc.symm ▸ ⟨hxS.1, hxv₁⟩)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hS_conv.isPreconnected
      v₀ v₁ hv₀_cl hv₁_cl hS_cov hS_disj with hsub | hsub
  · exact Or.inl fun x hx ↦ hv₀_loc.symm ▸ ⟨hx.1, hsub hx⟩
  · exact Or.inr fun x hx ↦ hv₁_loc.symm ▸ ⟨hx.1, hsub hx⟩

private lemma lowerSemicontinuous_continuous_mul_nonneg {Z : Type*} [TopologicalSpace Z]
    {a g : Z → ℝ} (ha : Continuous a) (ha_nonneg : ∀ z, 0 ≤ a z) (hg : LowerSemicontinuous g) :
    LowerSemicontinuous fun z ↦ a z * g z := by
  intro z₀ c hc
  rcases eq_or_lt_of_le (ha_nonneg z₀) with ha0 | hapos
  · have hcneg : c < 0 := by simpa [← ha0] using hc
    set M : ℝ := max 1 (1 - g z₀)
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have ha_small : ∀ᶠ z in nhds z₀, a z < -c / M :=
      ha.continuousAt.tendsto.eventually
        (Iio_mem_nhds (by rw [← ha0]; exact div_pos (neg_pos.mpr hcneg) hMpos))
    filter_upwards [hg z₀ (g z₀ - 1) (by linarith), ha_small] with z hgz haz
    have hazM : a z * M < -c := (lt_div_iff₀ hMpos).mp haz
    have hmul : a z * (-M) ≤ a z * g z :=
      mul_le_mul_of_nonneg_left (by linarith [le_max_right (1 : ℝ) (1 - g z₀)]) (ha_nonneg z)
    linarith
  · have hdiv : c / a z₀ < g z₀ := (div_lt_iff₀ hapos).mpr (by simpa [mul_comm] using hc)
    obtain ⟨b, hb_lt, hb_gt⟩ := exists_between hdiv
    have ha_near : ∀ᶠ z in nhds z₀, c < a z * b :=
      (ha.mul continuous_const).continuousAt.tendsto.eventually (Ioi_mem_nhds <| by
        have hcb : c < b * a z₀ := (div_lt_iff₀ hapos).mp hb_lt
        change c < a z₀ * b; linarith)
    filter_upwards [hg z₀ b hb_gt, ha_near] with z hbz hab
    exact hab.trans_le (mul_le_mul_of_nonneg_left hbz.le (ha_nonneg z))

/-- For a compact subset `S ⊆ X` and lower semicontinuous functions `f₀, f₁` on `X`, the set of
parameters `t ∈ [0, 1]` for which `(1 - t) f₀ + t f₁` is nonpositive at some point of `S` is
closed in `ℝ`. -/
theorem isClosed_Icc_inter_nonposLocus_nonempty {E : Type*} [TopologicalSpace E] {X S : Set E}
    {f₀ f₁ : E → ℝ} (hSX : S ⊆ X) (hS : IsCompact S)
    (hlsc₀ : LowerSemicontinuousOn f₀ X) (hlsc₁ : LowerSemicontinuousOn f₁ X) :
    IsClosed {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧
      (nonposLocus S (convexComboFun f₀ f₁ t)).Nonempty} := by
  by_cases hSne : S.Nonempty
  · have hcompS : CompactSpace S := isCompact_iff_compactSpace.mp hS
    have hneS : Nonempty S := hSne.to_subtype
    let F : S × Set.Icc (0 : ℝ) 1 → ℝ := fun p ↦ convexComboFun f₀ f₁ p.2.1 p.1.1
    have hF_lsc : LowerSemicontinuous F := by
      have h0 : LowerSemicontinuous fun p : S × Set.Icc (0 : ℝ) 1 ↦ (1 - p.2.1) * f₀ p.1.1 :=
        lowerSemicontinuous_continuous_mul_nonneg
          (continuous_const.sub (continuous_subtype_val.comp continuous_snd))
          (fun p ↦ sub_nonneg.mpr p.2.2.2)
          ((lowerSemicontinuous_restrict_iff.mpr (hlsc₀.mono hSX)).comp continuous_fst)
      have h1 : LowerSemicontinuous fun p : S × Set.Icc (0 : ℝ) 1 ↦ p.2.1 * f₁ p.1.1 :=
        lowerSemicontinuous_continuous_mul_nonneg (continuous_subtype_val.comp continuous_snd)
          (fun p ↦ p.2.2.1)
          ((lowerSemicontinuous_restrict_iff.mpr (hlsc₁.mono hSX)).comp continuous_fst)
      simpa only [F, convexComboFun_apply] using h0.add h1
    let g : Set.Icc (0 : ℝ) 1 → ℝ := fun t ↦ ⨅ x : S, F (x, t)
    have hcl_img : IsClosed (Subtype.val '' (g ⁻¹' Set.Iic 0)) :=
      isClosed_Icc.isClosedEmbedding_subtypeVal.isClosedMap _
        (hF_lsc.iInf_of_compactSpace.isClosed_preimage 0)
    convert hcl_img using 1
    ext t
    simp only [mem_ofPred_eq, mem_image, mem_preimage, mem_Iic, Subtype.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨ht, ⟨x, hxS, hle⟩⟩
      let τ : Set.Icc (0 : ℝ) 1 := ⟨t, ht⟩
      have hbdd : BddBelow (range fun y : S ↦ F (y, τ)) := image_univ ▸
        ((hF_lsc.comp (Continuous.prodMk_left τ)).lowerSemicontinuousOn univ).bddBelow_of_isCompact
          isCompact_univ
      exact ⟨t, ht, (ciInf_le hbdd ⟨x, hxS⟩).trans hle, rfl⟩
    · rintro ⟨t', ht', hg_le, rfl⟩
      let τ : Set.Icc (0 : ℝ) 1 := ⟨t', ht'⟩
      obtain ⟨x₀, hx₀⟩ := (hF_lsc.comp (Continuous.prodMk_left τ)).exists_iInf_eq
      exact ⟨ht', x₀.1, x₀.2, hx₀.symm.trans_le hg_le⟩
  · have hEq : {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧
        (nonposLocus S (convexComboFun f₀ f₁ t)).Nonempty} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ ⟨_, ⟨x, hxS, _⟩⟩ ↦ hSne ⟨x, hxS⟩
    exact hEq ▸ isClosed_empty

end ConvexComboBasic

/-! ### Positive convex combinations on compact convex sets -/

section PositiveCombinations

/-- **Two-function positive convex combination theorem**: if `f₀` and `f₁` are convex and lower
semicontinuous on a compact set `X` (convexity of `X` is given by `hf₀.1`) and at every point of
`X` at least one of `f₀` or `f₁` is strictly positive, then there exists `t ∈ [0, 1]` such that
`(1 - t) * f₀ x + t * f₁ x > 0` for every `x ∈ X`. -/
theorem exists_pos_convexCombo_of_convexOn_lowerSemicontinuousOn {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {X : Set E}
    {f₀ f₁ : E → ℝ} (hX : IsCompact X) (hf₀ : ConvexOn ℝ X f₀) (hf₁ : ConvexOn ℝ X f₁)
    (hlsc₀ : LowerSemicontinuousOn f₀ X) (hlsc₁ : LowerSemicontinuousOn f₁ X)
    (hpos : ∀ x ∈ X, 0 < f₀ x ∨ 0 < f₁ x) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ X, 0 < (1 - t) * f₀ x + t * f₁ x := by
  by_contra hno
  push Not at hno
  set S₀ : Set E := nonposLocus X f₀
  set S₁ : Set E := nonposLocus X f₁
  set A₀ : Set ℝ :=
    {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ (nonposLocus S₀ (convexComboFun f₀ f₁ t)).Nonempty}
  set A₁ : Set ℝ :=
    {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ (nonposLocus S₁ (convexComboFun f₀ f₁ t)).Nonempty}
  have hA₀_cl : IsClosed A₀ := isClosed_Icc_inter_nonposLocus_nonempty (nonposLocus_subset X f₀)
    (LowerSemicontinuousOn.isCompact_nonposLocus hlsc₀ hX) hlsc₀ hlsc₁
  have hA₁_cl : IsClosed A₁ := isClosed_Icc_inter_nonposLocus_nonempty (nonposLocus_subset X f₁)
    (LowerSemicontinuousOn.isCompact_nonposLocus hlsc₁ hX) hlsc₀ hlsc₁
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ A₀ ∪ A₁ := fun t ht ↦ by
    obtain ⟨x, hxX, hle⟩ := hno t ht
    exact (nonposLocus_convexComboFun_subset_or_subset ht hf₀ hf₁ hlsc₀ hlsc₁ hpos).elim
      (fun h ↦ Or.inl ⟨ht, ⟨x, h ⟨hxX, hle⟩, hle⟩⟩)
      (fun h ↦ Or.inr ⟨ht, ⟨x, h ⟨hxX, hle⟩, hle⟩⟩)
  have hdisj : Set.Icc (0 : ℝ) 1 ∩ (A₀ ∩ A₁) = ∅ := eq_empty_iff_forall_notMem.mpr
    fun t ⟨ht, ⟨_, ⟨x₀, hx₀S₀, hle₀⟩⟩, ⟨_, ⟨x₁, hx₁S₁, hle₁⟩⟩⟩ ↦
      (nonposLocus_convexComboFun_subset_or_subset ht hf₀ hf₁ hlsc₀ hlsc₁ hpos).elim
        (fun h ↦ Set.disjoint_left.mp (disjoint_nonposLocus_of_pos_or_pos hpos)
          (h ⟨hx₁S₁.1, hle₁⟩) hx₁S₁)
        (fun h ↦ Set.disjoint_left.mp (disjoint_nonposLocus_of_pos_or_pos hpos)
          hx₀S₀ (h ⟨hx₀S₀.1, hle₀⟩))
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Icc
      A₀ A₁ hA₀_cl hA₁_cl hcov hdisj with hsub | hsub
  · obtain ⟨_, ⟨x, hxS₀, hle⟩⟩ := hsub ⟨zero_le_one, le_rfl⟩
    rw [convexComboFun_one] at hle
    exact Set.disjoint_left.mp (disjoint_nonposLocus_of_pos_or_pos hpos) hxS₀ ⟨hxS₀.1, hle⟩
  · obtain ⟨_, ⟨x, hxS₁, hle⟩⟩ := hsub ⟨le_rfl, zero_le_one⟩
    rw [convexComboFun_zero] at hle
    exact Set.disjoint_left.mp (disjoint_nonposLocus_of_pos_or_pos hpos) ⟨hxS₁.1, hle⟩ hxS₁

/-- Predicate stating that `h : E → ℝ` is a finite convex combination of members `f (p i)` indexed
by points `p i ∈ X`. -/
@[expose] def IsFinConvexCombo {E : Type*} (X : Set E) (f : E → E → ℝ) (h : E → ℝ) : Prop :=
  ∃ (n : ℕ) (_ : 0 < n) (p : Fin n → E) (_ : ∀ i, p i ∈ X) (w : Fin n → ℝ),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∀ y, h y = ∑ i, w i * f (p i) y

theorem isFinConvexCombo_def {E : Type*} (X : Set E) (f : E → E → ℝ) (h : E → ℝ) :
    IsFinConvexCombo X f h ↔
      ∃ (n : ℕ) (_ : 0 < n) (p : Fin n → E) (_ : ∀ i, p i ∈ X) (w : Fin n → ℝ),
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∀ y, h y = ∑ i, w i * f (p i) y := Iff.rfl

@[grind =]
theorem isFinConvexCombo_iff {E : Type*} {X : Set E} {f : E → E → ℝ} {h : E → ℝ} :
    IsFinConvexCombo X f h ↔
      ∃ (n : ℕ) (_ : 0 < n) (p : Fin n → E) (_ : ∀ i, p i ∈ X) (w : Fin n → ℝ),
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∀ y, h y = ∑ i, w i * f (p i) y := Iff.rfl

/-- Every single member `f x` with `x ∈ X` is a finite convex combination of `f` over `X`. -/
theorem isFinConvexCombo_single {E : Type*} {X : Set E} {f : E → E → ℝ} {x : E} (hx : x ∈ X) :
    IsFinConvexCombo X f (f x) :=
  ⟨1, zero_lt_one, fun _ ↦ x, fun _ ↦ hx, fun _ ↦ 1, fun _ ↦ zero_le_one, by simp, fun _ ↦ by simp⟩

/-- Non-vacuity witness: on `ℝ`, `fun _ ↦ 1` is a finite convex combination of `fun x _ ↦ x` over
`[0, 1]`. -/
theorem exists_isFinConvexCombo_real :
    ∃ h : ℝ → ℝ, IsFinConvexCombo (Set.Icc (0 : ℝ) 1) (fun x _ ↦ x) h :=
  ⟨fun _ ↦ 1, isFinConvexCombo_single ⟨zero_le_one, le_rfl⟩⟩

/-- Non-tautology witness: on `ℝ`, `fun _ ↦ 2` is not a finite convex combination of `fun x _ ↦ x`
over `[0, 1]`. -/
theorem exists_not_isFinConvexCombo_real :
    ∃ h : ℝ → ℝ, ¬ IsFinConvexCombo (Set.Icc (0 : ℝ) 1) (fun x _ ↦ x) h := by
  refine ⟨fun _ ↦ 2, ?_⟩
  rintro ⟨n, _, p, hp, w, hw, hwsum, heq⟩
  have hle : ∑ i : Fin n, w i * p i ≤ ∑ i : Fin n, w i * 1 :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hp i).2 (hw i)
  have hval := heq 0
  simp only [mul_one, hwsum] at hle
  linarith

private lemma isFinConvexCombo_convexComboFun {E : Type*} {X : Set E} {f : E → E → ℝ}
    {h₀ h₁ : E → ℝ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hh₀ : IsFinConvexCombo X f h₀) (hh₁ : IsFinConvexCombo X f h₁) :
    IsFinConvexCombo X f (convexComboFun h₀ h₁ t) := by
  obtain ⟨n₀, hn₀, p₀, hp₀, w₀, hw₀, hw₀sum, heq₀⟩ := hh₀
  obtain ⟨n₁, _, p₁, hp₁, w₁, hw₁, hw₁sum, heq₁⟩ := hh₁
  refine ⟨n₀ + n₁, Nat.add_pos_left hn₀ n₁, Fin.append p₀ p₁,
    Fin.addCases (fun a ↦ by simpa only [Fin.append_left] using hp₀ a)
      (fun b ↦ by simpa only [Fin.append_right] using hp₁ b),
    Fin.append (fun i ↦ (1 - t) * w₀ i) (fun j ↦ t * w₁ j),
    Fin.addCases
      (fun a ↦ by simpa only [Fin.append_left] using mul_nonneg (sub_nonneg.mpr ht.2) (hw₀ a))
      (fun b ↦ by simpa only [Fin.append_right] using mul_nonneg ht.1 (hw₁ b)),
    by rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right, ← Finset.mul_sum,
      hw₀sum, hw₁sum]; ring,
    fun y ↦ by rw [convexComboFun_apply, heq₀ y, heq₁ y, Fin.sum_univ_add]; simp only [
      Fin.append_left, Fin.append_right, Finset.mul_sum, mul_assoc]⟩

private lemma convexOn_of_isFinConvexCombo {E : Type*} [AddCommMonoid E] [SMul ℝ E] {X : Set E}
    {f : E → E → ℝ} {h : E → ℝ} (hconv : Convex ℝ X)
    (hf : ∀ x ∈ X, ConvexOn ℝ X (f x)) (hh : IsFinConvexCombo X f h) : ConvexOn ℝ X h := by
  obtain ⟨n, _, p, hp, w, hw, _, heq⟩ := hh
  refine ⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [heq (a • x + b • y), heq x, heq y, smul_eq_mul, smul_eq_mul,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hfi := (hf (p i) (hp i)).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hfi
  linarith [mul_le_mul_of_nonneg_left hfi (hw i)]

private lemma lowerSemicontinuousOn_of_isFinConvexCombo {E : Type*} [TopologicalSpace E]
    {X : Set E} {f : E → E → ℝ} {h : E → ℝ}
    (hf : ∀ x ∈ X, LowerSemicontinuousOn (f x) X) (hh : IsFinConvexCombo X f h) :
    LowerSemicontinuousOn h X := by
  obtain ⟨n, _, p, hp, w, hw, _, heq⟩ := hh
  rw [show h = fun y ↦ ∑ i : Fin n, w i * f (p i) y from funext heq]
  have hsum : ∀ s : Finset (Fin n),
      LowerSemicontinuousOn (fun y ↦ ∑ i ∈ s, w i * f (p i) y) X := fun s ↦ by
    classical
    exact Finset.induction_on s (by simpa only [Finset.sum_empty] using lowerSemicontinuousOn_const)
      fun a s ha ih ↦ by
        simpa only [Finset.sum_insert ha] using
          (lowerSemicontinuousOn_const_mul (hw a) (hf (p a) (hp a))).add ih
  exact hsum Finset.univ

private lemma reduce_fin_pos_cover {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {X : Set E} {f : E → E → ℝ}
    (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hf : ∀ x ∈ X, ConvexOn ℝ X (f x) ∧ LowerSemicontinuousOn (f x) X)
    {m : ℕ} (hm : 2 ≤ m) {h : Fin m → E → ℝ}
    (hh_comb : ∀ j, IsFinConvexCombo X f (h j)) (hcov : ∀ y ∈ X, ∃ j, 0 < h j y) :
    ∃ h' : Fin (m - 1) → E → ℝ, (∀ k, IsFinConvexCombo X f (h' k)) ∧
      ∀ y ∈ X, ∃ k, 0 < h' k y := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let X' : Set E := {y ∈ X | ∀ j : Fin (m - 2), h ⟨j.1 + 2, by omega⟩ y ≤ 0}
  have hX'_sub : X' ⊆ X := fun _ hy ↦ hy.1
  have hX'_conv : Convex ℝ X' := by
    have hEq : X' = X ∩ ⋂ j : Fin (m - 2), nonposLocus X (h ⟨j.1 + 2, by omega⟩) := by
      ext y; simp only [X', mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_nonposLocus_iff]
      exact ⟨fun ⟨hy, hall⟩ ↦ ⟨hy, fun j ↦ ⟨hy, hall j⟩⟩, fun ⟨hy, hall⟩ ↦ ⟨hy, fun j ↦ (hall j).2⟩⟩
    exact hEq ▸ hX_conv.inter (convex_iInter fun j ↦
      (convexOn_of_isFinConvexCombo hX_conv (fun x hx ↦ (hf x hx).1)
        (hh_comb ⟨j.1 + 2, by omega⟩)).convex_le 0)
  have hX'_comp : IsCompact X' := by
    choose v hv_cl hv_eq using fun j : Fin (m - 2) ↦
      lowerSemicontinuousOn_iff_preimage_Iic.mp
        (lowerSemicontinuousOn_of_isFinConvexCombo (fun x hx ↦ (hf x hx).2)
          (hh_comb ⟨j.1 + 2, by omega⟩)) 0
    have hEq : X' = X ∩ ⋂ j : Fin (m - 2), v j := by
      ext y; simp only [X', mem_ofPred_eq, mem_inter_iff, mem_iInter]
      exact ⟨fun ⟨hy, hall⟩ ↦ ⟨hy, fun j ↦ (hv_eq j ▸ show y ∈ X ∩ _ from ⟨hy, hall j⟩).2⟩,
        fun ⟨hy, hall⟩ ↦ ⟨hy, fun j ↦ ((hv_eq j).symm ▸ show y ∈ X ∩ v j from ⟨hy, hall j⟩).2⟩⟩
    exact hEq ▸ hX_comp.inter_right (isClosed_iInter hv_cl)
  have hpos' : ∀ y ∈ X', 0 < h i0 y ∨ 0 < h i1 y := fun y hy ↦ by
    obtain ⟨j, hjpos⟩ := hcov y hy.1
    by_cases hj0 : j.1 = 0
    · exact Or.inl (by convert hjpos using 2; exact Fin.ext hj0.symm)
    · by_cases hj1 : j.1 = 1
      · exact Or.inr (by convert hjpos using 2; exact Fin.ext hj1.symm)
      · have hge2 : 2 ≤ j.1 := by omega
        have hjle := hy.2 ⟨j.1 - 2, by omega⟩
        have hjeq : (⟨j.1 - 2 + 2, by omega⟩ : Fin m) = j := Fin.ext (Nat.sub_add_cancel hge2)
        rw [hjeq] at hjle
        exact False.elim (not_lt_of_ge hjle hjpos)
  obtain ⟨t, ht, htpos⟩ := exists_pos_convexCombo_of_convexOn_lowerSemicontinuousOn hX'_comp
    ((convexOn_of_isFinConvexCombo hX_conv (fun x hx ↦ (hf x hx).1) (hh_comb i0)).subset
      hX'_sub hX'_conv)
    ((convexOn_of_isFinConvexCombo hX_conv (fun x hx ↦ (hf x hx).1) (hh_comb i1)).subset
      hX'_sub hX'_conv)
    ((lowerSemicontinuousOn_of_isFinConvexCombo (fun x hx ↦ (hf x hx).2) (hh_comb i0)).mono hX'_sub)
    ((lowerSemicontinuousOn_of_isFinConvexCombo (fun x hx ↦ (hf x hx).2) (hh_comb i1)).mono hX'_sub)
    hpos'
  refine ⟨fun k ↦ if hk : k.1 = 0 then convexComboFun (h i0) (h i1) t
      else h ⟨k.1 + 1, by omega⟩, fun k ↦ ?_, fun y hyX ↦ ?_⟩
  · by_cases hk : k.1 = 0
    · simpa only [hk, ↓reduceDIte] using
        isFinConvexCombo_convexComboFun ht (hh_comb i0) (hh_comb i1)
    · simpa only [hk, ↓reduceDIte] using hh_comb ⟨k.1 + 1, by omega⟩
  · by_cases hy' : y ∈ X'
    · exact ⟨⟨0, by omega⟩, by simpa only [↓reduceDIte, convexComboFun_apply] using htpos y hy'⟩
    · simp only [X', mem_ofPred_eq, hyX, true_and, not_forall, not_le] at hy'
      obtain ⟨j, hjpos⟩ := hy'
      exact ⟨⟨j.1 + 1, by omega⟩,
        by simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte] using hjpos⟩

/-- **Finite-family positive convex combination theorem**: if `X` is a compact convex set and
`f : E → E → ℝ` is a family of functions such that for every `x ∈ X`, `f x` is convex and lower
semicontinuous on `X` with `0 < f x x`, then there exists a finite convex combination of members
of `{f x | x ∈ X}` that is strictly positive everywhere on `X`. -/
theorem exists_pos_fin_convexCombo_of_convexOn_lowerSemicontinuousOn {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {X : Set E}
    {f : E → E → ℝ} (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hf : ∀ x ∈ X, ConvexOn ℝ X (f x) ∧ LowerSemicontinuousOn (f x) X ∧ 0 < f x x) :
    ∃ (n : ℕ) (_ : 0 < n) (p : Fin n → E) (_ : X.Nonempty → ∀ i, p i ∈ X) (w : Fin n → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∀ y ∈ X, 0 < ∑ i, w i * f (p i) y := by
  by_cases hXne : X.Nonempty
  · classical
    let P : ℕ → Prop := fun m ↦ 0 < m ∧
      ∃ h : Fin m → E → ℝ, (∀ j, IsFinConvexCombo X f (h j)) ∧ ∀ y ∈ X, ∃ j, 0 < h j y
    have hP_ex : ∃ m, P m := by
      have hdisj : Disjoint X (⋂ x ∈ X, f x ⁻¹' Set.Iic 0) :=
        Set.disjoint_left.mpr fun x hxX hxI ↦ by
          simp only [mem_iInter, mem_preimage, mem_Iic] at hxI
          exact not_lt_of_ge (hxI x hxX) (hf x hxX).2.2
      obtain ⟨u, hu⟩ :=
        (LowerSemicontinuousOn.disjoint_biInter_preimage_Iic_iff_exists_finset hX_comp
          (fun x hx ↦ (hf x hx).2.1)).mp hdisj
      obtain ⟨x₀, hx₀⟩ := hXne
      obtain ⟨i₀, hi₀u, _⟩ := hu x₀ hx₀
      let e : Fin u.card ≃ {x // x ∈ u} := (Fintype.equivFinOfCardEq (Fintype.card_coe u)).symm
      refine ⟨u.card, Finset.card_pos.mpr ⟨i₀, hi₀u⟩, fun j ↦ f (e j).1.1,
        fun j ↦ isFinConvexCombo_single (e j).1.2, fun y hyX ↦ ?_⟩
      obtain ⟨i, hiu, hpos⟩ := hu y hyX
      exact ⟨e.symm ⟨i, hiu⟩, by simpa only [Equiv.apply_symm_apply] using hpos⟩
    let m : ℕ := Nat.find hP_ex
    obtain ⟨hm_pos, h, hh_comb, hcov⟩ := Nat.find_spec hP_ex
    have hm_eq : m = 1 := by
      by_contra hne1
      obtain ⟨h', hh'_comb, hcov'⟩ := reduce_fin_pos_cover hX_comp hX_conv
        (fun x hx ↦ ⟨(hf x hx).1, (hf x hx).2.1⟩) (by omega) hh_comb hcov
      exact Nat.find_min hP_ex (show m - 1 < m by omega) ⟨by omega, h', hh'_comb, hcov'⟩
    let i0 : Fin m := ⟨0, hm_pos⟩
    obtain ⟨n, hn, p, hp, w, hw, hwsum, heq⟩ := hh_comb i0
    refine ⟨n, hn, p, fun _ ↦ hp, w, hw, hwsum, fun y hyX ↦ ?_⟩
    obtain ⟨j, hjpos⟩ := hcov y hyX
    rw [← heq y, ← show j = i0 from Fin.ext (by omega)]
    exact hjpos
  · exact ⟨1, zero_lt_one, fun _ ↦ 0, fun hne ↦ False.elim (hXne hne), fun _ ↦ 1,
      fun _ ↦ zero_le_one, by simp, fun y hyX ↦ False.elim (hXne ⟨y, hyX⟩)⟩

end PositiveCombinations

/-! ### Strict upper bounds for concave upper semicontinuous functions -/

section StrictUpperBounds

/-- If `g` is concave and upper semicontinuous on a compact convex set `X`, and `u : E → E → ℝ`
is a family of convex lower semicontinuous functions on `X` satisfying `g x < u x x` for every
`x ∈ X`, then some finite convex combination of members of `{u x | x ∈ X}` strictly dominates `g`
everywhere on `X`. -/
theorem exists_strict_convex_upper_bound_of_concaveOn_upperSemicontinuousOn {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {X : Set E} {g : E → ℝ} {u : E → E → ℝ} (hX_comp : IsCompact X) (hg_conc : ConcaveOn ℝ X g)
    (hg_usc : UpperSemicontinuousOn g X)
    (hu : ∀ x ∈ X, ConvexOn ℝ X (u x) ∧ LowerSemicontinuousOn (u x) X ∧ g x < u x x) :
    ∃ (n : ℕ) (_ : 0 < n) (p : Fin n → E) (_ : X.Nonempty → ∀ i, p i ∈ X) (w : Fin n → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∀ y ∈ X, g y < ∑ i, w i * u (p i) y := by
  let f : E → E → ℝ := fun x y ↦ u x y - g y
  have hf : ∀ x ∈ X, ConvexOn ℝ X (f x) ∧ LowerSemicontinuousOn (f x) X ∧ 0 < f x x :=
    fun x hx ↦ ⟨⟨hg_conc.1, fun y hy z hz a b ha hb hab ↦ by
        have h1 := (hu x hx).1.2 hy hz ha hb hab
        have h2 := hg_conc.2 hy hz ha hb hab
        simp only [f, smul_eq_mul] at h1 h2 ⊢; linarith⟩,
      by simpa only [f, sub_eq_add_neg, Pi.neg_apply] using
        (hu x hx).2.1.add (lowerSemicontinuousOn_neg_iff.mpr hg_usc),
      sub_pos.mpr (hu x hx).2.2⟩
  obtain ⟨n, hn, p, hp, w, hw, hwsum, hpos⟩ :=
    exists_pos_fin_convexCombo_of_convexOn_lowerSemicontinuousOn hX_comp hg_conc.1 hf
  refine ⟨n, hn, p, hp, w, hw, hwsum, fun y hyX ↦ ?_⟩
  have hhy := hpos y hyX
  simp only [f, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hwsum, one_mul] at hhy
  linarith

/-- If `g` is concave and upper semicontinuous on a compact convex set `X`, and
`L : E → (E →L[ℝ] ℝ)` satisfies `g x < L x x` for every `x ∈ X`, then some finite convex
combination of the continuous linear functionals `{L x | x ∈ X}` strictly dominates `g` on `X`. -/
theorem exists_strict_continuousLinearMap_upper_bound_of_concaveOn_upperSemicontinuousOn
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {X : Set E} {g : E → ℝ} {L : E → (E →L[ℝ] ℝ)}
    (hX_comp : IsCompact X) (hg_conc : ConcaveOn ℝ X g) (hg_usc : UpperSemicontinuousOn g X)
    (hL : ∀ x ∈ X, g x < L x x) :
    ∃ (n : ℕ) (_ : 0 < n) (p : Fin n → E) (_ : X.Nonempty → ∀ i, p i ∈ X) (w : Fin n → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∀ y ∈ X, g y < ∑ i, w i * L (p i) y :=
  exists_strict_convex_upper_bound_of_concaveOn_upperSemicontinuousOn hX_comp hg_conc hg_usc
    fun x hx ↦ ⟨(L x).toLinearMap.convexOn hg_conc.1,
      (L x).continuous.continuousOn.lowerSemicontinuousOn, hL x hx⟩

/-- If `g` is concave and upper semicontinuous on a compact convex set `X`, and
`L : E → (E →L[ℝ] ℝ)`, `c : E → ℝ` satisfy `g x < L x x + c x` for every `x ∈ X`, then some
finite convex combination of the continuous affine maps `y ↦ L x y + c x` strictly dominates `g`
on `X`. -/
theorem exists_strict_continuousAffineMap_upper_bound_of_concaveOn_upperSemicontinuousOn
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {X : Set E} {g : E → ℝ} {L : E → (E →L[ℝ] ℝ)} {c : E → ℝ}
    (hX_comp : IsCompact X) (hg_conc : ConcaveOn ℝ X g) (hg_usc : UpperSemicontinuousOn g X)
    (hA : ∀ x ∈ X, g x < L x x + c x) :
    ∃ (n : ℕ) (_ : 0 < n) (p : Fin n → E) (_ : X.Nonempty → ∀ i, p i ∈ X) (w : Fin n → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∀ y ∈ X, g y < ∑ i, w i * (L (p i) y + c (p i)) :=
  exists_strict_convex_upper_bound_of_concaveOn_upperSemicontinuousOn hX_comp hg_conc hg_usc
    fun x hx ↦ ⟨((L x).toLinearMap.convexOn hg_conc.1).add_const (c x),
      ((L x).continuous.add continuous_const).continuousOn.lowerSemicontinuousOn, hA x hx⟩

end StrictUpperBounds

/-! ### Sharp boundary semicontinuity counterexamples -/

section Counterexamples

/-- 1D convex function on `[0, 1]` with an upward boundary jump at `0`: value `1` at `0` and `-1`
away from `0`. -/
@[expose] noncomputable def boundaryJumpConvex₀ (x : ℝ) : ℝ :=
  if x = 0 then 1 else -1

theorem boundaryJumpConvex₀_def (x : ℝ) :
    boundaryJumpConvex₀ x = if x = 0 then 1 else -1 := rfl

@[simp, grind =]
theorem boundaryJumpConvex₀_zero : boundaryJumpConvex₀ 0 = 1 := by simp [boundaryJumpConvex₀]

@[simp, grind =]
theorem boundaryJumpConvex₀_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    boundaryJumpConvex₀ x = -1 := by simp [boundaryJumpConvex₀, hx]

/-- `boundaryJumpConvex₀` is convex on `[0, 1]`. -/
theorem convexOn_boundaryJumpConvex₀ : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) boundaryJumpConvex₀ := by
  refine LinearOrder.convexOn_of_lt (convex_Icc 0 1) fun x hx y hy hxy a b ha hb hab ↦ ?_
  have hy_pos : 0 < y := lt_of_le_of_lt hx.1 hxy
  have hcomb_pos : 0 < a • x + b • y := by
    simp only [smul_eq_mul]; linarith [mul_nonneg ha.le hx.1, mul_pos hb hy_pos]
  rw [boundaryJumpConvex₀_of_ne_zero hcomb_pos.ne', boundaryJumpConvex₀_of_ne_zero hy_pos.ne']
  by_cases hx0 : x = 0
  · subst hx0; simp only [boundaryJumpConvex₀_zero, smul_eq_mul]; linarith
  · simp only [boundaryJumpConvex₀_of_ne_zero hx0, smul_eq_mul]; linarith

/-- At every point of `[0, 1]`, at least one of `boundaryJumpConvex₀ x` or `x` is strictly
positive. -/
theorem pos_or_pos_boundaryJumpConvex₀ :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < boundaryJumpConvex₀ x ∨ 0 < x := fun x hx ↦
  (eq_or_lt_of_le hx.1).elim (fun h ↦ Or.inl (by simp [← h])) Or.inr

/-- No convex combination of `boundaryJumpConvex₀` and `id` is strictly positive everywhere on
`[0, 1]`, showing lower semicontinuity is essential in the two-function combination theorem. -/
theorem not_exists_pos_convexCombo_boundaryJumpConvex₀ :
    ¬ ∃ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      0 < (1 - t) * boundaryJumpConvex₀ x + t * x := by
  rintro ⟨t, ht, hpos⟩
  have ht_lt1 : t < 1 := by
    have h0 := hpos 0 ⟨le_rfl, zero_le_one⟩
    simp only [boundaryJumpConvex₀_zero, mul_one, mul_zero, add_zero] at h0; linarith
  let x : ℝ := min 1 ((1 - t) / 2)
  have hx_pos : 0 < x := lt_min zero_lt_one (by linarith)
  have hval := hpos x ⟨hx_pos.le, min_le_left _ _⟩
  rw [boundaryJumpConvex₀_of_ne_zero hx_pos.ne'] at hval
  linarith [mul_le_mul ht.2 (min_le_right _ _ : x ≤ (1 - t) / 2) hx_pos.le zero_le_one]

/-- 1D concave function on `[0, 1]` with a downward boundary jump at `0`: value `-1 / 2` at `0` and
`1 / 2` away from `0`. -/
@[expose] noncomputable def boundaryJumpConcave (x : ℝ) : ℝ :=
  if x = 0 then -1 / 2 else 1 / 2

theorem boundaryJumpConcave_def (x : ℝ) :
    boundaryJumpConcave x = if x = 0 then -1 / 2 else 1 / 2 := rfl

@[simp, grind =]
theorem boundaryJumpConcave_zero : boundaryJumpConcave 0 = -1 / 2 := by simp [boundaryJumpConcave]

@[simp, grind =]
theorem boundaryJumpConcave_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    boundaryJumpConcave x = 1 / 2 := by simp [boundaryJumpConcave, hx]

/-- Family of continuous linear functionals on `ℝ` strictly dominating `boundaryJumpConcave` at
each diagonal point `x ∈ [0, 1]`. -/
@[expose] noncomputable def boundaryJumpLinearFamily (x : ℝ) : ℝ →L[ℝ] ℝ :=
  if x = 0 then -ContinuousLinearMap.id ℝ ℝ else (1 / x) • ContinuousLinearMap.id ℝ ℝ

theorem boundaryJumpLinearFamily_def (x : ℝ) :
    boundaryJumpLinearFamily x =
      if x = 0 then -ContinuousLinearMap.id ℝ ℝ else (1 / x) • ContinuousLinearMap.id ℝ ℝ := rfl

@[simp, grind =]
theorem boundaryJumpLinearFamily_zero :
    boundaryJumpLinearFamily 0 = -ContinuousLinearMap.id ℝ ℝ := by simp [boundaryJumpLinearFamily]

@[simp, grind =]
theorem boundaryJumpLinearFamily_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    boundaryJumpLinearFamily x = (1 / x) • ContinuousLinearMap.id ℝ ℝ := by
  simp [boundaryJumpLinearFamily, hx]

/-- `boundaryJumpConcave` is concave on `[0, 1]`. -/
theorem concaveOn_boundaryJumpConcave : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) boundaryJumpConcave := by
  refine LinearOrder.concaveOn_of_lt (convex_Icc 0 1) fun x hx y hy hxy a b ha hb hab ↦ ?_
  have hy_pos : 0 < y := lt_of_le_of_lt hx.1 hxy
  have hcomb_pos : 0 < a • x + b • y := by
    simp only [smul_eq_mul]; linarith [mul_nonneg ha.le hx.1, mul_pos hb hy_pos]
  rw [boundaryJumpConcave_of_ne_zero hcomb_pos.ne', boundaryJumpConcave_of_ne_zero hy_pos.ne']
  by_cases hx0 : x = 0
  · subst hx0; simp only [boundaryJumpConcave_zero, smul_eq_mul]; linarith
  · simp only [boundaryJumpConcave_of_ne_zero hx0, smul_eq_mul]; linarith

/-- At every `x ∈ [0, 1]`, `boundaryJumpLinearFamily x` strictly dominates `boundaryJumpConcave` at
`x`. -/
theorem lt_diag_boundaryJumpLinearFamily :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, boundaryJumpConcave x < boundaryJumpLinearFamily x x := fun x _ ↦ by
  by_cases hx0 : x = 0
  · subst hx0
    simp only [boundaryJumpConcave_zero, boundaryJumpLinearFamily_zero, neg_apply,
      ContinuousLinearMap.id_apply, neg_zero]; norm_num
  · simp only [boundaryJumpConcave_of_ne_zero hx0, boundaryJumpLinearFamily_of_ne_zero hx0,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, one_div]
    rw [inv_mul_cancel₀ hx0]; norm_num

/-- No finite convex combination of `boundaryJumpLinearFamily` over `[0, 1]` strictly dominates
`boundaryJumpConcave` on `[0, 1]`, showing upper semicontinuity is essential in the strict linear
upper bound theorem. -/
theorem not_exists_strict_upper_bound_boundaryJumpConcave :
    ¬ ∃ (n : ℕ) (_ : 0 < n) (p : Fin n → ℝ) (_ : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (w : Fin n → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
        ∀ y ∈ Set.Icc (0 : ℝ) 1,
          boundaryJumpConcave y < ∑ i, w i * boundaryJumpLinearFamily (p i) y := by
  rintro ⟨n, _, p, hp, w, hw, _, hdom⟩
  classical
  let coeff : Fin n → ℝ := fun i ↦ if p i = 0 then 0 else (p i)⁻¹
  let S : ℝ := ∑ i, w i * coeff i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) <| by
    by_cases hpi : p i = 0
    · simp [coeff, hpi]
    · simp only [coeff, hpi, ↓reduceIte]; exact inv_nonneg.mpr (hp i).1
  let y : ℝ := min 1 (1 / (4 * (S + 1)))
  have hy_pos : 0 < y := lt_min zero_lt_one (by positivity)
  have hval := hdom y ⟨hy_pos.le, min_le_left _ _⟩
  rw [boundaryJumpConcave_of_ne_zero hy_pos.ne'] at hval
  have hsum_le : ∑ i, w i * boundaryJumpLinearFamily (p i) y ≤ S * y :=
    calc ∑ i, w i * boundaryJumpLinearFamily (p i) y
        ≤ ∑ i, w i * coeff i * y := Finset.sum_le_sum fun i _ ↦ by
          by_cases hpi : p i = 0
          · simp only [hpi, boundaryJumpLinearFamily_zero, neg_apply,
              ContinuousLinearMap.id_apply, coeff, ↓reduceIte, mul_zero, zero_mul]
            nlinarith [hw i, hy_pos]
          · simp only [boundaryJumpLinearFamily_of_ne_zero hpi, smul_apply,
              ContinuousLinearMap.id_apply, smul_eq_mul, one_div, coeff, hpi, ↓reduceIte, mul_assoc]
            exact le_rfl
      _ = S * y := by simp only [S, Finset.sum_mul]
  have hSy_le : S * y ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hS_nn).trans <| by
      rw [mul_one_div, div_le_div_iff₀ (by linarith : 0 < 4 * (S + 1)) (by norm_num : (0 : ℝ) < 4)]
      linarith
  linarith

/-- Compact convex parabolic region `{(x, y) ∈ ℝ² | 0 ≤ x, x² ≤ y ≤ 1}` in the plane. -/
@[expose] def parabolaRegion : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ^ 2 ≤ p.2 ∧ p.2 ≤ 1}

theorem parabolaRegion_def :
    parabolaRegion = {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ^ 2 ≤ p.2 ∧ p.2 ≤ 1} := rfl

@[grind =]
theorem mem_parabolaRegion_iff {p : ℝ × ℝ} :
    p ∈ parabolaRegion ↔ 0 ≤ p.1 ∧ p.1 ^ 2 ≤ p.2 ∧ p.2 ≤ 1 := Iff.rfl

/-- Gale–Klee–Rockafellar concave upper semicontinuous function on `parabolaRegion`, equal to
`1 - x² / (2 y)` for `y > 0` and `1` at `y ≤ 0`. -/
@[expose] noncomputable def parabolaConcave (p : ℝ × ℝ) : ℝ :=
  if p.2 ≤ 0 then 1 else 1 - p.1 ^ 2 / (2 * p.2)

theorem parabolaConcave_def (p : ℝ × ℝ) :
    parabolaConcave p = if p.2 ≤ 0 then 1 else 1 - p.1 ^ 2 / (2 * p.2) := rfl

@[simp, grind =]
theorem parabolaConcave_of_nonpos {p : ℝ × ℝ} (hp : p.2 ≤ 0) :
    parabolaConcave p = 1 := by simp [parabolaConcave, hp]

@[simp, grind =]
theorem parabolaConcave_of_pos {p : ℝ × ℝ} (hp : 0 < p.2) :
    parabolaConcave p = 1 - p.1 ^ 2 / (2 * p.2) := by simp [parabolaConcave, not_le_of_gt hp]

/-- `parabolaRegion` is compact in `ℝ × ℝ`. -/
theorem isCompact_parabolaRegion : IsCompact parabolaRegion := by
  have hsub : parabolaRegion ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨x, y⟩ ⟨hx0, hxy, hy1⟩
    exact ⟨⟨hx0, by nlinarith⟩, ⟨(sq_nonneg x).trans hxy, hy1⟩⟩
  have h2 : IsClosed {p : ℝ × ℝ | p.1 ^ 2 ≤ p.2} :=
    isClosed_le (continuous_fst.pow 2) continuous_snd
  have hcl : IsClosed parabolaRegion := by
    simpa only [parabolaRegion_def, ofPred_and] using
      (isClosed_le continuous_const continuous_fst).inter
        (h2.inter (isClosed_le continuous_snd continuous_const))
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl hsub

/-- `parabolaRegion` is convex in `ℝ × ℝ`. -/
theorem convex_parabolaRegion : Convex ℝ parabolaRegion := by
  rintro ⟨x₁, y₁⟩ ⟨hx₁, hxy₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hxy₂, hy₂⟩ a b ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_parabolaRegion_iff]
  refine ⟨by positivity, ?_, by nlinarith⟩
  have hsq : a * x₁ ^ 2 + b * x₂ ^ 2 - (a * x₁ + b * x₂) ^ 2 = a * b * (x₁ - x₂) ^ 2 := by
    have h1 : a ^ 2 = a - a * b := by nlinarith
    have h2 : b ^ 2 = b - a * b := by nlinarith
    nlinarith
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x₁ - x₂))]

private lemma parabola_quad_ineq (x₁ x₂ : ℝ) {y₁ y₂ a b : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a * y₁ + b * y₂) :
    (a * x₁ + b * x₂) ^ 2 / (2 * (a * y₁ + b * y₂)) ≤
      a * (x₁ ^ 2 / (2 * y₁)) + b * (x₂ ^ 2 / (2 * y₂)) := by
  rw [div_le_iff₀ (by linarith : 0 < 2 * (a * y₁ + b * y₂))]
  have hdiff : (a * (x₁ ^ 2 / (2 * y₁)) + b * (x₂ ^ 2 / (2 * y₂))) * (2 * (a * y₁ + b * y₂)) -
      (a * x₁ + b * x₂) ^ 2 = a * b * (x₁ * y₂ - x₂ * y₁) ^ 2 / (y₁ * y₂) := by field_simp; ring
  have hnn : 0 ≤ a * b * (x₁ * y₂ - x₂ * y₁) ^ 2 / (y₁ * y₂) := by positivity
  linarith

private lemma parabolaConcave_combo_zero {x y a b : ℝ} (hy : 0 ≤ y) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    a * parabolaConcave (0, 0) + b * parabolaConcave (x, y) ≤ parabolaConcave (b * x, b * y) := by
  rw [parabolaConcave_of_nonpos (p := (0, 0)) le_rfl]
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · rw [parabolaConcave_of_nonpos (p := (x, 0)) le_rfl,
      parabolaConcave_of_nonpos (p := (b * x, b * 0)) (by simp)]; linarith
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rw [parabolaConcave_of_pos (p := (x, y)) hy_pos,
        parabolaConcave_of_nonpos (p := (0 * x, 0 * y)) (by simp)]; linarith
    · rw [parabolaConcave_of_pos (p := (x, y)) hy_pos,
        parabolaConcave_of_pos (p := (b * x, b * y)) (mul_pos hb_pos hy_pos)]
      have heq : (b * x) ^ 2 / (2 * (b * y)) = b * (x ^ 2 / (2 * y)) := by
        field_simp [hb_pos.ne', hy_pos.ne']
      linarith

/-- `parabolaConcave` is concave on `parabolaRegion`. -/
theorem concaveOn_parabolaConcave : ConcaveOn ℝ parabolaRegion parabolaConcave := by
  refine ⟨convex_parabolaRegion, ?_⟩
  rintro ⟨x₁, y₁⟩ ⟨hx₁, hxy₁, _⟩ ⟨x₂, y₂⟩ ⟨hx₂, hxy₂, _⟩ a b ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  have hy₁_nn : 0 ≤ y₁ := (sq_nonneg x₁).trans hxy₁
  have hy₂_nn : 0 ≤ y₂ := (sq_nonneg x₂).trans hxy₂
  rcases eq_or_lt_of_le hy₁_nn with rfl | hy₁_pos
  · have hx₁0 : x₁ = 0 := by nlinarith
    subst hx₁0; simpa only [mul_zero, zero_add] using parabolaConcave_combo_zero hy₂_nn hb hab
  · rcases eq_or_lt_of_le hy₂_nn with rfl | hy₂_pos
    · have hx₂0 : x₂ = 0 := by nlinarith
      subst hx₂0
      simpa only [mul_zero, add_zero, add_comm] using
        parabolaConcave_combo_zero hy₁_nn ha (by linarith)
    · have hay_pos : 0 < a * y₁ + b * y₂ := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith
        · linarith [mul_pos ha_pos hy₁_pos, mul_nonneg hb hy₂_pos.le]
      rw [parabolaConcave_of_pos (p := (x₁, y₁)) hy₁_pos,
        parabolaConcave_of_pos (p := (x₂, y₂)) hy₂_pos,
        parabolaConcave_of_pos (p := (a * x₁ + b * x₂, a * y₁ + b * y₂)) hay_pos]
      linarith [parabola_quad_ineq x₁ x₂ hy₁_pos hy₂_pos ha hb hay_pos]

/-- `parabolaConcave` is upper semicontinuous on `parabolaRegion`. -/
theorem upperSemicontinuousOn_parabolaConcave :
    UpperSemicontinuousOn parabolaConcave parabolaRegion := by
  intro p _ c hc
  by_cases hp2 : p.2 ≤ 0
  · rw [parabolaConcave_of_nonpos hp2] at hc
    refine Filter.Eventually.of_forall fun q ↦ ?_
    change parabolaConcave q < c
    by_cases hq2 : q.2 ≤ 0
    · rw [parabolaConcave_of_nonpos hq2]; exact hc
    · rw [parabolaConcave_of_pos (lt_of_not_ge hq2)]
      linarith [div_nonneg (sq_nonneg q.1) (by linarith : (0 : ℝ) ≤ 2 * q.2)]
  · have hp2_pos : 0 < p.2 := lt_of_not_ge hp2
    have hcont : ContinuousAt (fun q : ℝ × ℝ ↦ 1 - q.1 ^ 2 / (2 * q.2)) p :=
      continuousAt_const.sub ((continuous_fst.pow 2).continuousAt.div
        (continuous_const.mul continuous_snd).continuousAt (by linarith))
    have hmem := continuous_snd.continuousAt.tendsto.eventually (Ioi_mem_nhds hp2_pos)
    have hlt := hcont.tendsto.eventually
      (Iio_mem_nhds (by rwa [parabolaConcave_of_pos hp2_pos] at hc))
    exact ((hmem.and hlt).filter_mono nhdsWithin_le_nhds).mono fun q ⟨hqpos, hqlt⟩ ↦ by
      change parabolaConcave q < c; rwa [parabolaConcave_of_pos hqpos]

/-- `parabolaConcave` fails to be lower semicontinuous on `parabolaRegion` at `(0, 0)`. -/
theorem not_lowerSemicontinuousOn_parabolaConcave :
    ¬ LowerSemicontinuousOn parabolaConcave parabolaRegion := by
  intro hlsc
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ parabolaRegion := ⟨le_rfl, by norm_num, by norm_num⟩
  have h0gt : (3 / 4 : ℝ) < parabolaConcave ((0 : ℝ), (0 : ℝ)) := by
    rw [parabolaConcave_of_nonpos (p := ((0 : ℝ), (0 : ℝ))) le_rfl]; norm_num
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hlsc ((0 : ℝ), (0 : ℝ)) h0 (3 / 4) h0gt)
  let t : ℝ := min (1 / 2) (ε / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
  have ht_le1 : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_eps : t ≤ ε / 2 := min_le_right _ _
  have hp_mem : (t, t ^ 2) ∈ parabolaRegion := ⟨ht_pos.le, le_rfl, by nlinarith⟩
  have hp_ball : (t, t ^ 2) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      abs_of_nonneg ht_pos.le, abs_of_nonneg (sq_nonneg t)]
    exact max_lt (by linarith) (by nlinarith)
  have hlt : (3 / 4 : ℝ) < parabolaConcave (t, t ^ 2) := hball ⟨hp_ball, hp_mem⟩
  rw [parabolaConcave_of_pos (p := (t, t ^ 2)) (sq_pos_of_pos ht_pos)] at hlt
  have hcalc : t ^ 2 / (2 * t ^ 2) = 1 / 2 := by field_simp [ht_pos.ne']
  linarith

/-- `parabolaConcave` is not continuous on `parabolaRegion`. -/
theorem not_continuousOn_parabolaConcave :
    ¬ ContinuousOn parabolaConcave parabolaRegion :=
  fun hc ↦ not_lowerSemicontinuousOn_parabolaConcave hc.lowerSemicontinuousOn

end Counterexamples

end PaperLib.Convex
