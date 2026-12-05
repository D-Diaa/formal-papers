module

public import PaperLib.Algebra.VectorLattice.KantorovichLattice
public import PaperLib.Algebra.VectorLattice.DedekindCompletion
public import Mathlib.Order.Sublattice

import Mathlib.Algebra.Order.Group.Pointwise.Bounds

/-!
# Ogasawara's Theorem and Kantorovich–Kusraev Operator Extension

Foundational Riesz-space theory of order-continuous linear operators, Ogasawara's theorem on the
Riesz subspace of order-continuous regular operators, and the Kantorovich–Kusraev extension of
order-continuous positive and regular operators to the Dedekind–MacNeille completion $E^\delta$:

1. **Positive order-continuity criteria and Ogasawara's theorem**: set and decreasing-net criteria
   `isOrderContinuous_positiveLinearMap_iff_isGLB_zero` and
   `isOrderContinuous_positiveLinearMap_iff_tendstoDown` for positive linear maps, linear closure,
   and Ogasawara's theorem (`OrderBoundedLinearMap.isOrderContinuous_posPart`, `_negPart`, `_abs`,
   `_sup`, `_inf`) when the codomain is Dedekind complete.
2. **Kantorovich–Kusraev extension of positive operators**: cut-supremum / cut-infimum extension
   `dedekindCompletionExt` of an order-continuous positive operator `T : E →ₚ[ℝ] F` to
   `DedekindCompletion E →ₚ[ℝ] F`, uniqueness of order-continuous extensions
   (`eq_of_isOrderContinuous_of_comp_of_eq`), and the Kantorovich–Kusraev existence equivalence
   `exists_isOrderContinuous_comp_of_eq_iff`.
3. **Extension of order-continuous regular operators and bundled Riesz isomorphism**: regular
   extension `dedekindCompletionBoundedExt`, full lattice and linear preservation, the Riesz
   subspace `orderContinuousSubmodule E F` (and `orderContinuousSublattice E F`), and the bundled
   linear equivalence `dedekindCompletionBoundedLinearEquiv` and order isomorphism
   `dedekindCompletionBoundedOrderIso` onto `orderContinuousSubmodule (DedekindCompletion E) F`.
4. **Non-vacuity and sharpness benchmarks**: order-continuous coordinate evaluation on
   `EventuallyConstSeq`, non-order-continuity of `eventualLimitPositiveLinearMap` along decreasing
   tail indicators, non-existence of an order-continuous extension to
   `DedekindCompletion EventuallyConstSeq`, and failure of raw cut-supremum additivity on
   `evenIndicatorCut` and `of 1 - evenIndicatorCut`.

## Main declarations

- `VectorLattice.isOrderContinuous_positiveLinearMap_iff_isGLB_zero`,
  `VectorLattice.isOrderContinuous_positiveLinearMap_iff_tendstoDown`,
  `VectorLattice.IsOrderContinuous.tendstoDown_zero`,
  `VectorLattice.OrderBoundedLinearMap.isOrderContinuous_posPart`,
  `VectorLattice.OrderBoundedLinearMap.isOrderContinuous_negPart`,
  `VectorLattice.OrderBoundedLinearMap.isOrderContinuous_abs`,
  `VectorLattice.OrderBoundedLinearMap.isOrderContinuous_sup`,
  `VectorLattice.OrderBoundedLinearMap.isOrderContinuous_inf`
- `VectorLattice.dedekindCompletionExt`, `VectorLattice.isLUB_dedekindCompletionExt_apply`,
  `VectorLattice.isGLB_dedekindCompletionExt_apply`, `VectorLattice.dedekindCompletionExt_eq_csInf`,
  `VectorLattice.isLUB_dedekindCompletionExt_nonneg`,
  `VectorLattice.isOrderContinuous_dedekindCompletionExt`,
  `VectorLattice.eq_of_isOrderContinuous_of_comp_of_eq`,
  `VectorLattice.exists_isOrderContinuous_comp_of_eq_iff`
- `VectorLattice.dedekindCompletionBoundedExt`,
  `VectorLattice.isOrderContinuous_dedekindCompletionBoundedExt`,
  `VectorLattice.dedekindCompletionBoundedExt_posPart`,
  `VectorLattice.dedekindCompletionBoundedExt_negPart`,
  `VectorLattice.dedekindCompletionBoundedExt_abs`,
  `VectorLattice.dedekindCompletionBoundedExt_sup`,
  `VectorLattice.dedekindCompletionBoundedExt_inf`
- `VectorLattice.orderContinuousSubmodule`, `VectorLattice.orderContinuousSublattice`,
  `VectorLattice.dedekindCompletionBoundedLinearEquiv`,
  `VectorLattice.dedekindCompletionBoundedOrderIso`
- `VectorLattice.evalAtPositiveLinearMap`,
  `VectorLattice.isOrderContinuous_evalAtPositiveLinearMap`,
  `VectorLattice.eventualLimitPositiveLinearMap`,
  `VectorLattice.not_isOrderContinuous_eventualLimitPositiveLinearMap`,
  `VectorLattice.eventualLimitCutSup`, `VectorLattice.not_additive_eventualLimitCutSup`
-/

@[expose] public section

open scoped Pointwise

namespace VectorLattice

open PaperLib.VectorLattice
open PaperLib (OrderBoundedLinearMap EventuallyConstSeq)

/-! ### Section 1: Positive Order-Continuity Criteria and Ogasawara's Theorem -/

section Ogasawara

/-- **Positive order-continuity criterion (set form)** for `T : E →ₚ[ℝ] F`: `T` is order continuous
if and only if `IsGLB (T '' S) 0` holds for every nonempty downward-directed set `S ⊆ E` satisfying
`IsGLB S 0`. -/
theorem isOrderContinuous_positiveLinearMap_iff_isGLB_zero
    {E F : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [Module ℝ F] (T : E →ₚ[ℝ] F) :
    IsOrderContinuous T ↔
      ∀ ⦃S : Set E⦄, S.Nonempty → DirectedOn (· ≥ ·) S → IsGLB S 0 → IsGLB (T '' S) 0 := by
  refine ⟨fun hT S ⟨s₀, hs₀⟩ hdir hglb ↦ ?_, fun hglb Γ _ _ _ x a ⟨S, hne, hdir, hS0, hbound⟩ ↦ ?_⟩
  · let Δ := OrderDual ↥S
    have _ : Nonempty Δ := ⟨OrderDual.toDual ⟨s₀, hs₀⟩⟩
    have _ : IsDirectedOrder Δ := ⟨fun i j ↦ by
      obtain ⟨s₃, hs₃, h₁, h₂⟩ := hdir _ (OrderDual.ofDual i).2 _ (OrderDual.ofDual j).2
      exact ⟨OrderDual.toDual ⟨s₃, hs₃⟩, h₁, h₂⟩⟩
    let z : Δ → E := fun d ↦ (OrderDual.ofDual d).1
    have hrange : Set.range z = S := Set.Subset.antisymm
      (by rintro _ ⟨d, rfl⟩; exact (OrderDual.ofDual d).2)
      (fun s hs ↦ ⟨OrderDual.toDual ⟨s, hs⟩, rfl⟩)
    have hz_down : TendstoDown z 0 := ⟨fun _ _ hij ↦ hij, hrange ▸ hglb⟩
    obtain ⟨W, _, _, hW0, hWbound⟩ : OrderTendsto (T ∘ z) 0 := by
      simpa [map_zero] using hT.orderTendsto (OrderTendsto.of_tendstoDown hz_down)
    refine ⟨by rintro _ ⟨s, hs, rfl⟩; exact T.map_nonneg (hglb.1 hs),
      fun w hw ↦ hW0.2 fun v hv ↦ ?_⟩
    obtain ⟨d₀, hd₀⟩ := hWbound v hv
    exact (hw ⟨(OrderDual.ofDual d₀).1, (OrderDual.ofDual d₀).2, rfl⟩).trans
      ((le_abs_self _).trans (by simpa using hd₀ d₀ le_rfl))
  · refine ⟨T '' S, hne.image T, ?_, hglb hne hdir hS0, ?_⟩
    · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩; obtain ⟨s₃, hs₃, h₁, h₂⟩ := hdir s₁ hs₁ s₂ hs₂
      exact ⟨T s₃, ⟨s₃, hs₃, rfl⟩, OrderHomClass.mono T h₁, OrderHomClass.mono T h₂⟩
    · rintro _ ⟨s, hs, rfl⟩; obtain ⟨α₀, hα₀⟩ := hbound s hs
      refine ⟨α₀, fun α hα ↦ ?_⟩; obtain ⟨h1, h2⟩ := abs_le'.mp (hα₀ α hα)
      change |T (x α) - T a| ≤ T s
      exact abs_le'.mpr ⟨by rw [← map_sub]; exact OrderHomClass.mono T h1,
        by rw [show -(T (x α) - T a) = T (-(x α - a)) by rw [map_neg, map_sub]]
           exact OrderHomClass.mono T h2⟩

/-- **Positive order-continuity criterion (net form)** for `T : E →ₚ[ℝ] F`: `T` is order continuous
if and only if `TendstoDown (T ∘ z) 0` holds whenever `TendstoDown z 0` on a nonempty directed index
set. -/
theorem isOrderContinuous_positiveLinearMap_iff_tendstoDown.{u, v}
    {E : Type u} {F : Type v} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [Module ℝ F] (T : E →ₚ[ℝ] F) :
    IsOrderContinuous T ↔
      ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (z : Γ → E),
        TendstoDown z 0 → TendstoDown (T ∘ z) 0 := by
  rw [isOrderContinuous_positiveLinearMap_iff_isGLB_zero]
  refine ⟨fun h Γ _ _ _ z hz ↦ ⟨fun _ _ hij ↦ OrderHomClass.mono T (hz.antitone hij), ?_⟩,
    fun h S ⟨s₀, hs₀⟩ hdir hglb ↦ ?_⟩
  · rw [Set.range_comp]; refine h (Set.range_nonempty z) ?_ hz.isGLB
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    exact ⟨z k, ⟨k, rfl⟩, hz.antitone hik, hz.antitone hjk⟩
  · let Δ : Type u := OrderDual ↥S
    have _ : Nonempty Δ := ⟨OrderDual.toDual ⟨s₀, hs₀⟩⟩
    have _ : IsDirectedOrder Δ := ⟨fun i j ↦ by
      obtain ⟨s₃, hs₃, h₁, h₂⟩ := hdir _ (OrderDual.ofDual i).2 _ (OrderDual.ofDual j).2
      exact ⟨OrderDual.toDual ⟨s₃, hs₃⟩, h₁, h₂⟩⟩
    let z : Δ → E := fun d ↦ (OrderDual.ofDual d).1
    have hrange : Set.range z = S := Set.Subset.antisymm
      (by rintro _ ⟨d, rfl⟩; exact (OrderDual.ofDual d).2)
      (fun s hs ↦ ⟨OrderDual.toDual ⟨s, hs⟩, rfl⟩)
    have hTz := (h z ⟨fun _ _ hij ↦ hij, hrange ▸ hglb⟩).isGLB
    rwa [Set.range_comp, hrange] at hTz

/-- Every order-continuous positive linear map preserves `TendstoDown` to `0` across arbitrary
universes. -/
theorem IsOrderContinuous.tendstoDown_zero
    {E F ι : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [Module ℝ F]
    [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {T : E →ₚ[ℝ] F} (hT : IsOrderContinuous T) {z : ι → E} (hz : TendstoDown z 0) :
    TendstoDown (T ∘ z) 0 := by
  refine ⟨fun _ _ hij ↦ OrderHomClass.mono T (hz.antitone hij), ?_⟩; rw [Set.range_comp]
  refine (isOrderContinuous_positiveLinearMap_iff_isGLB_zero T).mp hT
    (Set.range_nonempty z) ?_ hz.isGLB
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  exact ⟨z k, ⟨k, rfl⟩, hz.antitone hik, hz.antitone hjk⟩

section LinearClosure
variable {E F : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]
  [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]

/-- The zero order-bounded linear operator is order continuous. -/
theorem OrderBoundedLinearMap.isOrderContinuous_zero :
    IsOrderContinuous ⇑(0 : OrderBoundedLinearMap ℝ E F) :=
  fun _ _ _ _ _ _ _ ↦ by simpa [Function.comp_def] using orderTendsto_const (0 : F)

/-- Order-continuous order-bounded operators are closed under addition. -/
theorem OrderBoundedLinearMap.isOrderContinuous_add
    {S T : OrderBoundedLinearMap ℝ E F} (hS : IsOrderContinuous S) (hT : IsOrderContinuous T) :
    IsOrderContinuous ⇑(S + T) := fun _ _ _ _ _ _ hx ↦ by
  simpa [Function.comp_def] using (hS.orderTendsto hx).add (hT.orderTendsto hx)

/-- Order-continuous order-bounded operators are closed under scalar multiplication. -/
theorem OrderBoundedLinearMap.isOrderContinuous_smul [PosSMulMono ℝ F]
    (c : ℝ) {T : OrderBoundedLinearMap ℝ E F} (hT : IsOrderContinuous T) :
    IsOrderContinuous ⇑(c • T) := fun _ _ _ _ _ _ hx ↦ by
  simpa [Function.comp_def] using (hT.orderTendsto hx).smul c

/-- Order-continuous order-bounded operators are closed under negation. -/
theorem OrderBoundedLinearMap.isOrderContinuous_neg
    {T : OrderBoundedLinearMap ℝ E F} (hT : IsOrderContinuous T) :
    IsOrderContinuous ⇑(-T) := fun _ _ _ _ _ _ hx ↦ by
  simpa [Function.comp_def] using (hT.orderTendsto hx).neg

/-- Order-continuous order-bounded operators are closed under subtraction. -/
theorem OrderBoundedLinearMap.isOrderContinuous_sub
    {S T : OrderBoundedLinearMap ℝ E F} (hS : IsOrderContinuous S) (hT : IsOrderContinuous T) :
    IsOrderContinuous ⇑(S - T) := fun _ _ _ _ _ _ hx ↦ by
  simpa [Function.comp_def] using (hS.orderTendsto hx).sub (hT.orderTendsto hx)

/-- Reinterpreting `0 ≤ T` as `T.toPositiveLinearMap h0` preserves `IsOrderContinuous`. -/
theorem OrderBoundedLinearMap.isOrderContinuous_toPositiveLinearMap [IsOrderedAddMonoid E]
    {T : OrderBoundedLinearMap ℝ E F} (h0 : 0 ≤ T) (hT : IsOrderContinuous T) :
    IsOrderContinuous (T.toPositiveLinearMap h0) := hT
end LinearClosure

section LatticeClosure
variable {E F : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]
  [AddCommGroup F] [ConditionallyCompleteLattice F] [IsOrderedAddMonoid F]
  [Module ℝ F] [PosSMulMono ℝ F]

/-- **Ogasawara's theorem (`T⁺`)**: order continuity of `T : OrderBoundedLinearMap ℝ E F` into a
Dedekind complete vector lattice `F` implies order continuity of `T⁺`. -/
theorem OrderBoundedLinearMap.isOrderContinuous_posPart
    {T : OrderBoundedLinearMap ℝ E F} (hT : IsOrderContinuous T) :
    IsOrderContinuous (T⁺ : OrderBoundedLinearMap ℝ E F) := by
  let P : E →ₚ[ℝ] F := (T⁺).toPositiveLinearMap (posPart_nonneg T)
  change IsOrderContinuous P; rw [isOrderContinuous_positiveLinearMap_iff_isGLB_zero]
  intro S ⟨s₀, hs₀⟩ hdir hglb
  refine ⟨by rintro _ ⟨s, hs, rfl⟩; exact P.map_nonneg (hglb.1 hs), fun w hw ↦ ?_⟩
  have hy_bound : ∀ y ∈ Set.Icc 0 s₀, T y ≤ (T⁺) s₀ - w := fun y ⟨hy0, hys₀⟩ ↦ by
    let S₀ : Set E := {s ∈ S | s ≤ s₀}
    let Δ := OrderDual ↥S₀
    have _ : Nonempty Δ := ⟨OrderDual.toDual ⟨s₀, hs₀, le_rfl⟩⟩
    have _ : IsDirectedOrder Δ := ⟨fun i j ↦ by
      obtain ⟨s₃, hs₃, h₁, h₂⟩ := hdir _ (OrderDual.ofDual i).2.1 _ (OrderDual.ofDual j).2.1
      exact ⟨OrderDual.toDual ⟨s₃, hs₃, h₁.trans (OrderDual.ofDual i).2.2⟩, h₁, h₂⟩⟩
    let g : Δ → E := fun d ↦ y ⊓ (OrderDual.ofDual d).1
    have hg_down : TendstoDown g 0 := ⟨fun _ _ hij ↦ inf_le_inf_left y hij,
      by rintro _ ⟨d, rfl⟩; exact le_inf hy0 (hglb.1 (OrderDual.ofDual d).2.1), fun u hu ↦
        hglb.2 fun s hs ↦ by
          obtain ⟨t, htS, hts, hts₀⟩ := hdir s hs s₀ hs₀
          exact (hu ⟨OrderDual.toDual ⟨t, htS, hts₀⟩, rfl⟩).trans (inf_le_right.trans hts)⟩
    obtain ⟨W, _, _, hW0, hWbound⟩ : OrderTendsto (T ∘ g) 0 := by
      simpa [map_zero] using hT.orderTendsto (OrderTendsto.of_tendstoDown hg_down)
    have hle_zero : w + T y - (T⁺) s₀ ≤ 0 := hW0.2 fun v hv ↦ by
      obtain ⟨d₀, hd₀⟩ := hWbound v hv
      let s : E := (OrderDual.ofDual d₀).1
      have hsS : s ∈ S := (OrderDual.ofDual d₀).2.1
      have hss₀ : s ≤ s₀ := (OrderDual.ofDual d₀).2.2
      have hstep : (T⁺) s ≤ (T⁺) s₀ - T (y - y ⊓ s) := by
        refine (PaperLib.OrderBoundedLinearMap.isLUB_posPart_apply T (hglb.1 hsS)).2 ?_
        rintro _ ⟨z, ⟨hz0, hzs⟩, rfl⟩
        have hsup : (y - y ⊓ s) + s = y ⊔ s := sub_inf_add_eq_sup y s
        have hmem : (y - y ⊓ s) + z ∈ Set.Icc 0 s₀ :=
          ⟨add_nonneg (sub_nonneg.mpr inf_le_left) hz0,
            (add_le_add_right hzs _).trans (hsup.le.trans (sup_le hys₀ hss₀))⟩
        have hsum := (PaperLib.OrderBoundedLinearMap.isLUB_posPart_apply T (hglb.1 hs₀)).1
          ⟨(y - y ⊓ s) + z, hmem, rfl⟩
        rw [map_add] at hsum; exact le_sub_iff_add_le'.mpr hsum
      have h1 : w ≤ (T⁺) s₀ - (T y - T (y ⊓ s)) :=
        map_sub T y (y ⊓ s) ▸ (hw ⟨s, hsS, rfl⟩).trans hstep
      have hw_le_Tg : w + T y - (T⁺) s₀ ≤ T (y ⊓ s) := by
        calc w + T y - (T⁺) s₀ = w - ((T⁺) s₀ - T y) := by abel
          _ ≤ ((T⁺) s₀ - (T y - T (y ⊓ s))) - ((T⁺) s₀ - T y) := sub_le_sub_right h1 _
          _ = T (y ⊓ s) := by abel
      exact hw_le_Tg.trans ((le_abs_self _).trans (by simpa using hd₀ d₀ le_rfl))
    exact le_sub_iff_add_le.mpr (by
      calc T y + w = (w + T y - (T⁺) s₀) + (T⁺) s₀ := by abel
        _ ≤ 0 + (T⁺) s₀ := add_le_add_left hle_zero _
        _ = (T⁺) s₀ := zero_add _)
  have hs₀_le : (T⁺) s₀ ≤ (T⁺) s₀ - w :=
    (PaperLib.OrderBoundedLinearMap.isLUB_posPart_apply T (hglb.1 hs₀)).2 <| by
      rintro _ ⟨y, hy, rfl⟩; exact hy_bound y hy
  simpa using sub_le_sub_left hs₀_le ((T⁺) s₀)

/-- **Ogasawara's theorem (`T⁻`)**: order continuity of `T` implies order continuity of `T⁻`. -/
theorem OrderBoundedLinearMap.isOrderContinuous_negPart
    {T : OrderBoundedLinearMap ℝ E F} (hT : IsOrderContinuous T) :
    IsOrderContinuous (T⁻ : OrderBoundedLinearMap ℝ E F) := by
  rw [← posPart_neg]
  exact OrderBoundedLinearMap.isOrderContinuous_posPart
    (OrderBoundedLinearMap.isOrderContinuous_neg hT)

/-- **Ogasawara's theorem (`|T|`)**: order continuity of `T` implies order continuity of `|T|`. -/
theorem OrderBoundedLinearMap.isOrderContinuous_abs
    {T : OrderBoundedLinearMap ℝ E F} (hT : IsOrderContinuous T) :
    IsOrderContinuous (|T| : OrderBoundedLinearMap ℝ E F) := by
  rw [← posPart_add_negPart T]
  exact OrderBoundedLinearMap.isOrderContinuous_add
    (OrderBoundedLinearMap.isOrderContinuous_posPart hT)
    (OrderBoundedLinearMap.isOrderContinuous_negPart hT)

/-- Order-continuous order-bounded operators are closed under binary joins `S ⊔ T`. -/
theorem OrderBoundedLinearMap.isOrderContinuous_sup
    {S T : OrderBoundedLinearMap ℝ E F} (hS : IsOrderContinuous S) (hT : IsOrderContinuous T) :
    IsOrderContinuous ⇑(S ⊔ T) := by
  rw [show S ⊔ T = T + (S - T)⁺ from sup_eq_add_posPart_sub S T]
  exact OrderBoundedLinearMap.isOrderContinuous_add hT
    (OrderBoundedLinearMap.isOrderContinuous_posPart
      (OrderBoundedLinearMap.isOrderContinuous_sub hS hT))

/-- Order-continuous order-bounded operators are closed under binary meets `S ⊓ T`. -/
theorem OrderBoundedLinearMap.isOrderContinuous_inf
    {S T : OrderBoundedLinearMap ℝ E F} (hS : IsOrderContinuous S) (hT : IsOrderContinuous T) :
    IsOrderContinuous ⇑(S ⊓ T) := by
  rw [show S ⊓ T = -(-S ⊔ -T) by rw [neg_sup, neg_neg, neg_neg]]
  exact OrderBoundedLinearMap.isOrderContinuous_neg
    (OrderBoundedLinearMap.isOrderContinuous_sup
      (OrderBoundedLinearMap.isOrderContinuous_neg hS)
      (OrderBoundedLinearMap.isOrderContinuous_neg hT))
end LatticeClosure
end Ogasawara

/-! ### Section 2: Kantorovich–Kusraev Extension of Positive Operators -/

section CutHelpers

private lemma cut_le_of_mem_left_mem_right {E : Type*} [Preorder E]
    (u : DedekindCompletion E) {a b : E} (ha : a ∈ u.cut.left) (hb : b ∈ u.cut.right) :
    a ≤ b :=
  (u.cut.upperBounds_left ▸ hb) ha

private lemma cut_sup_mem_left {E : Type*} [SemilatticeSup E]
    (u : DedekindCompletion E) {a b : E} (ha : a ∈ u.cut.left) (hb : b ∈ u.cut.left) :
    a ⊔ b ∈ u.cut.left :=
  DedekindCut.principal_le_iff.mp ((DedekindCut.principal_sup a b).trans_le
    (sup_le (DedekindCut.principal_le_iff.mpr ha) (DedekindCut.principal_le_iff.mpr hb)))

private lemma cut_inf_mem_right {E : Type*} [SemilatticeInf E]
    (u : DedekindCompletion E) {a b : E} (ha : a ∈ u.cut.right) (hb : b ∈ u.cut.right) :
    a ⊓ b ∈ u.cut.right :=
  DedekindCut.le_principal_iff.mp ((le_inf (DedekindCut.le_principal_iff.mpr ha)
    (DedekindCut.le_principal_iff.mpr hb)).trans (DedekindCut.principal_inf a b).ge)

private lemma cut_right_sub_left_nonempty {E : Type*} [AddCommGroup E] [Preorder E]
    (u : DedekindCompletion E) : (u.cut.right - u.cut.left).Nonempty :=
  let ⟨a, ha⟩ := u.left_nonempty
  let ⟨b, hb⟩ := u.right_nonempty
  ⟨b - a, b, hb, a, ha, rfl⟩

private lemma cut_directedOn_right_sub_left {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] (u : DedekindCompletion E) :
    DirectedOn (· ≥ ·) (u.cut.right - u.cut.left) := by
  rintro _ ⟨b₁, hb₁, a₁, ha₁, rfl⟩ _ ⟨b₂, hb₂, a₂, ha₂, rfl⟩
  refine ⟨(b₁ ⊓ b₂) - (a₁ ⊔ a₂),
    ⟨b₁ ⊓ b₂, cut_inf_mem_right u hb₁ hb₂, a₁ ⊔ a₂, cut_sup_mem_left u ha₁ ha₂, rfl⟩,
    sub_le_sub inf_le_left le_sup_left, sub_le_sub inf_le_right le_sup_right⟩

private lemma cut_isGLB_right_sub_left {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [IsArchimedeanLatticeGroup E]
    (u : DedekindCompletion E) : IsGLB (u.cut.right - u.cut.left) 0 := by
  have heq : {d : E | ∃ a ∈ u.cut.left, ∃ b ∈ u.cut.right, d = b - a} =
      u.cut.right - u.cut.left := by
    ext d
    exact ⟨by rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨b, hb, a, ha, rfl⟩,
      by rintro ⟨b, hb, a, ha, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩⟩
  simpa only [heq] using DedekindCompletion.isGLB_sub_right_left u

private lemma cut_right_add {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    (u v : DedekindCompletion E) :
    (u + v).cut.right = upperBounds (Set.image2 (· + ·) u.cut.left v.cut.left) := by
  rw [← (u + v).cut.upperBounds_left]
  exact Order.upperBounds_dmClosure (Set.image2 (· + ·) u.cut.left v.cut.left)

/-- Bundled order-bounded linear map version of `DedekindCompletion.of`. -/
noncomputable def dedekindCompletionOfOrderBounded (E : Type*)
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E] :
    OrderBoundedLinearMap ℝ E (DedekindCompletion E) :=
  ⟨DedekindCompletion.of,
    PaperLib.LinearMap.IsOrderBounded.of_monotone fun _ _ h ↦
      DedekindCompletion.of_le_iff.mpr h⟩

@[simp] private lemma dedekindCompletionOfOrderBounded_apply {E : Type*}
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E] (x : E) :
    dedekindCompletionOfOrderBounded E x = DedekindCompletion.of x := rfl

/-- If `𝒮 ⊆ DedekindCompletion E` is nonempty, downward directed, and has `IsGLB 𝒮 0`, then
`{x : E | ∃ u ∈ 𝒮, u ≤ DedekindCompletion.of x}` is nonempty, downward directed, and has
`IsGLB _ 0` in `E`. -/
theorem isGLB_setOf_exists_le_dedekindCompletion_of
    {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
    {𝒮 : Set (DedekindCompletion E)}
    (hne : 𝒮.Nonempty) (hdir : DirectedOn (· ≥ ·) 𝒮) (hglb : IsGLB 𝒮 0) :
    {x : E | ∃ u ∈ 𝒮, u ≤ DedekindCompletion.of x}.Nonempty ∧
      DirectedOn (· ≥ ·) {x : E | ∃ u ∈ 𝒮, u ≤ DedekindCompletion.of x} ∧
      IsGLB {x : E | ∃ u ∈ 𝒮, u ≤ DedekindCompletion.of x} 0 := by
  let M : Set E := {x : E | ∃ u ∈ 𝒮, u ≤ DedekindCompletion.of x}
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨u₀, hu₀⟩ := hne
    obtain ⟨x₀, hx₀⟩ := DedekindCompletion.exists_of_ge u₀
    exact ⟨x₀, u₀, hu₀, hx₀⟩
  · rintro x₁ ⟨u₁, hu₁, h₁⟩ x₂ ⟨u₂, hu₂, h₂⟩
    obtain ⟨u₃, hu₃, h₃₁, h₃₂⟩ := hdir u₁ hu₁ u₂ hu₂
    refine ⟨x₁ ⊓ x₂, ⟨u₃, hu₃, ?_⟩, inf_le_left, inf_le_right⟩
    rw [DedekindCompletion.of_inf]
    exact le_inf (h₃₁.trans h₁) (h₃₂.trans h₂)
  · rintro x ⟨u, hu, hux⟩
    have h0x : (DedekindCompletion.of : E →ₗ[ℝ] DedekindCompletion E) 0 ≤
        DedekindCompletion.of x := by
      rw [map_zero]; exact (hglb.1 hu).trans hux
    exact DedekindCompletion.of_le_iff.mp h0x
  · intro w hw
    have hw0 : (DedekindCompletion.of : E →ₗ[ℝ] DedekindCompletion E) w ≤
        DedekindCompletion.of 0 := by
      rw [map_zero]
      refine hglb.2 fun u hu ↦ (DedekindCompletion.isGLB_principalCut_right u).2 ?_
      rintro _ ⟨b, hb, rfl⟩
      rw [← DedekindCompletion.of_apply, DedekindCompletion.of_le_iff]
      exact @hw b ⟨u, hu, DedekindCut.le_principal_iff.mpr hb⟩
    exact DedekindCompletion.of_le_iff.mp hw0

/-- Order convergence `x_α →^o a` in `E` is equivalent to `of ∘ x →^o of a` in
`DedekindCompletion E`. -/
theorem orderTendsto_dedekindCompletion_of_iff
    {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
    {x : Γ → E} {a : E} :
    OrderTendsto ((DedekindCompletion.of : E →ₗ[ℝ] DedekindCompletion E) ∘ x)
      (DedekindCompletion.of a) ↔ OrderTendsto x a := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨𝒮, hne, hdir, hglb, hbound⟩ := orderTendsto_iff.mp h
    obtain ⟨hMne, hMdir, hMglb⟩ := isGLB_setOf_exists_le_dedekindCompletion_of hne hdir hglb
    refine orderTendsto_iff.mpr
      ⟨{y : E | ∃ u ∈ 𝒮, u ≤ DedekindCompletion.of y}, hMne, hMdir, hMglb, ?_⟩
    rintro y ⟨u, hu, huy⟩
    obtain ⟨α₀, hα₀⟩ := hbound u hu
    refine ⟨α₀, fun α hα ↦ ?_⟩
    have hle : (DedekindCompletion.of : E →ₗ[ℝ] DedekindCompletion E) |x α - a| ≤
        DedekindCompletion.of y := by
      rw [DedekindCompletion.of_abs, map_sub]
      exact (hα₀ α hα).trans huy
    exact DedekindCompletion.of_le_iff.mp hle
  · obtain ⟨S, hne, hdir, hglb, hbound⟩ := orderTendsto_iff.mp h
    refine orderTendsto_iff.mpr
      ⟨(DedekindCompletion.of : E →ₗ[ℝ] DedekindCompletion E) '' S, hne.image _, ?_, ?_, ?_⟩
    · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
      obtain ⟨s₃, hs₃, h₁, h₂⟩ := hdir s₁ hs₁ s₂ hs₂
      exact ⟨DedekindCompletion.of s₃, ⟨s₃, hs₃, rfl⟩,
        DedekindCompletion.of_le_iff.mpr h₁, DedekindCompletion.of_le_iff.mpr h₂⟩
    · simpa only [map_zero] using DedekindCompletion.of_isRegularHom.isGLB hne hglb
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨α₀, hα₀⟩ := hbound s hs
      refine ⟨α₀, fun α hα ↦ ?_⟩
      change |DedekindCompletion.of (x α) - DedekindCompletion.of a| ≤ DedekindCompletion.of s
      rw [← map_sub, ← DedekindCompletion.of_abs, DedekindCompletion.of_le_iff]
      exact hα₀ α hα

end CutHelpers

/-- For `T : E →ₚ[ℝ] F` and `u : DedekindCompletion E`, `T '' u.cut.left` is bounded above in
`F`. -/
lemma bddAbove_image_left {E F : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]
    [AddCommGroup F] [ConditionallyCompleteLattice F] [Module ℝ F]
    (T : E →ₚ[ℝ] F) (u : DedekindCompletion E) : BddAbove (T '' u.cut.left) :=
  let ⟨b, hb⟩ := u.right_nonempty
  ⟨T b, by rintro _ ⟨a, ha, rfl⟩; exact OrderHomClass.mono T (cut_le_of_mem_left_mem_right u ha hb)⟩

/-- For `T : E →ₚ[ℝ] F` and `u : DedekindCompletion E`, `T '' u.cut.right` is bounded below in
`F`. -/
lemma bddBelow_image_right {E F : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]
    [AddCommGroup F] [ConditionallyCompleteLattice F] [Module ℝ F]
    (T : E →ₚ[ℝ] F) (u : DedekindCompletion E) : BddBelow (T '' u.cut.right) :=
  let ⟨a, ha⟩ := u.left_nonempty
  ⟨T a, by rintro _ ⟨b, hb, rfl⟩; exact OrderHomClass.mono T (cut_le_of_mem_left_mem_right u ha hb)⟩

/-- For an order-continuous `T : E →ₚ[ℝ] F`, `sSup (T '' u.cut.left)` coincides with the greatest
lower bound of `T '' u.cut.right`. -/
theorem isGLB_image_right_csSup_left
    {E F : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [IsArchimedeanLatticeGroup E]
    [AddCommGroup F] [ConditionallyCompleteLattice F] [IsOrderedAddMonoid F] [Module ℝ F]
    {T : E →ₚ[ℝ] F} (hT : IsOrderContinuous T) (u : DedekindCompletion E) :
    IsGLB (T '' u.cut.right) (sSup (T '' u.cut.left)) := by
  have hlub := isLUB_csSup (u.left_nonempty.image T) (bddAbove_image_left T u)
  have hglb_diff : IsGLB (T '' (u.cut.right - u.cut.left)) 0 :=
    (isOrderContinuous_positiveLinearMap_iff_isGLB_zero T).mp hT
      (cut_right_sub_left_nonempty u) (cut_directedOn_right_sub_left u) (cut_isGLB_right_sub_left u)
  refine ⟨?_, fun w hw ↦ sub_nonpos.mp (hglb_diff.2 ?_)⟩
  · rintro _ ⟨b, hb, rfl⟩; refine hlub.2 ?_; rintro _ ⟨a, ha, rfl⟩
    exact OrderHomClass.mono T (cut_le_of_mem_left_mem_right u ha hb)
  · rintro _ ⟨_, ⟨b, hb, a, ha, rfl⟩, rfl⟩; rw [map_sub]
    exact sub_le_sub (hw ⟨b, hb, rfl⟩) (hlub.1 ⟨a, ha, rfl⟩)

/-- **Uniqueness of order-continuous extensions** from `E` to `DedekindCompletion E` into any
lattice-ordered abelian group `G`. -/
theorem eq_of_isOrderContinuous_of_comp_of_eq
    {E G : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
    [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    {S₁ S₂ : DedekindCompletion E → G}
    (hS₁ : IsOrderContinuous S₁) (hS₂ : IsOrderContinuous S₂)
    (heq : ∀ x : E, S₁ (DedekindCompletion.of x) = S₂ (DedekindCompletion.of x)) :
    S₁ = S₂ := by
  funext u; obtain ⟨a₀, ha₀⟩ := u.left_nonempty
  let Δ := ↥u.cut.left
  have _ : Nonempty Δ := ⟨⟨a₀, ha₀⟩⟩
  have _ : IsDirectedOrder Δ := ⟨fun i j ↦
    ⟨⟨i.1 ⊔ j.1, cut_sup_mem_left u i.2 j.2⟩, le_sup_left, le_sup_right⟩⟩
  let net : Δ → DedekindCompletion E := fun d ↦ DedekindCompletion.of d.1
  have hdown : TendstoDown (fun d : Δ ↦ u - net d) 0 :=
    ⟨fun _ _ hij ↦ sub_le_sub_left (DedekindCompletion.of_le_iff.mpr hij) u,
     by rintro _ ⟨d, rfl⟩; exact sub_nonneg.mpr (DedekindCut.principal_le_iff.mpr d.2),
     fun w hw ↦ by
       have hu_le : u ≤ u - w := (DedekindCompletion.isLUB_principalCut_left u).2 <| by
         rintro _ ⟨a, ha, rfl⟩; exact le_sub_comm.mp (hw ⟨⟨a, ha⟩, rfl⟩)
       simpa using sub_le_sub_left hu_le u⟩
  have hconv : OrderTendsto net u := by
    simpa only [sub_sub_cancel, sub_zero] using
      (orderTendsto_const u).sub (OrderTendsto.of_tendstoDown hdown)
  exact ((show S₁ ∘ net = S₂ ∘ net from funext fun d ↦ heq d.1) ▸ hS₁.orderTendsto hconv).unique
    (hS₂.orderTendsto hconv)

/-- Any map `f : E → G` factoring through an order-continuous map on `DedekindCompletion E` along
`DedekindCompletion.of` is itself order continuous. -/
theorem isOrderContinuous_of_comp_of_eq
    {E G : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
    [AddCommGroup G] [Lattice G] {f : E → G} {S : DedekindCompletion E → G}
    (hS : IsOrderContinuous S) (hcomp : ∀ x : E, S (DedekindCompletion.of x) = f x) :
    IsOrderContinuous f := fun _ _ _ _ x a hx ↦ by
  have hconv := hS.orderTendsto (orderTendsto_dedekindCompletion_of_iff.mpr hx)
  rwa [show S ∘ (DedekindCompletion.of ∘ x) = f ∘ x from funext fun α ↦ hcomp (x α), hcomp a]
    at hconv

private lemma bounded_ext_eq_of_comp_eq
    {E F : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]
    {U₁ U₂ : OrderBoundedLinearMap ℝ (DedekindCompletion E) F}
    (hU₁ : IsOrderContinuous U₁) (hU₂ : IsOrderContinuous U₂)
    (heq : ∀ x : E, U₁ (DedekindCompletion.of x) = U₂ (DedekindCompletion.of x)) :
    U₁ = U₂ := by
  ext u; exact congrFun (eq_of_isOrderContinuous_of_comp_of_eq hU₁ hU₂ heq) u

section PositiveExtension
variable {E F : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
  [AddCommGroup F] [ConditionallyCompleteLattice F] [IsOrderedAddMonoid F]
  [Module ℝ F] [PosSMulMono ℝ F]

/-- **Kantorovich–Kusraev extension** $T^\delta : E^\delta \to F$ of an order-continuous positive
linear operator `T : E →ₚ[ℝ] F` into a Dedekind complete real vector lattice `F`. -/
noncomputable def dedekindCompletionExt (T : E →ₚ[ℝ] F) (hT : IsOrderContinuous T) :
    DedekindCompletion E →ₚ[ℝ] F := by
  refine PositiveLinearMap.mk₀
    { toFun := fun u ↦ sSup (T '' u.cut.left)
      map_add' := fun u v ↦ ?_
      map_smul' := fun r u ↦ ?_ }
    fun u hu ↦ ?_
  · have hlub_u := isLUB_csSup (u.left_nonempty.image T) (bddAbove_image_left T u)
    have hlub_v := isLUB_csSup (v.left_nonempty.image T) (bddAbove_image_left T v)
    have hlub_uv := isLUB_csSup ((u + v).left_nonempty.image T) (bddAbove_image_left T (u + v))
    have hglb_u := isGLB_image_right_csSup_left hT u
    have hglb_v := isGLB_image_right_csSup_left hT v
    refine le_antisymm (hlub_uv.2 ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      have hx_ub : ∀ b₁ ∈ u.cut.right, ∀ b₂ ∈ v.cut.right, x ≤ b₁ + b₂ := by
        intro b₁ hb₁ b₂ hb₂
        have hub : b₁ + b₂ ∈ (u + v).cut.right := by
          rw [← (u + v).cut.upperBounds_left]
          change b₁ + b₂ ∈
            upperBounds (Order.dmClosure E (Set.image2 (· + ·) u.cut.left v.cut.left))
          rw [Order.upperBounds_dmClosure]
          rintro _ ⟨a₁, ha₁, a₂, ha₂, rfl⟩
          exact add_le_add ((u.cut.upperBounds_left ▸ hb₁) ha₁)
            ((v.cut.upperBounds_left ▸ hb₂) ha₂)
        exact ((u + v).cut.upperBounds_left ▸ hub) hx
      have h1 : ∀ b₂ ∈ v.cut.right, T x - T b₂ ≤ sSup (T '' u.cut.left) := fun b₂ hb₂ ↦ by
        refine hglb_u.2 ?_; rintro _ ⟨b₁, hb₁, rfl⟩; rw [sub_le_iff_le_add, ← map_add]
        exact OrderHomClass.mono T (hx_ub b₁ hb₁ b₂ hb₂)
      refine sub_le_iff_le_add'.mp (hglb_v.2 ?_); rintro _ ⟨b₂, hb₂, rfl⟩
      exact sub_le_comm.mp (h1 b₂ hb₂)
    · rw [← le_sub_iff_add_le]; refine hlub_u.2 ?_
      rintro _ ⟨a₁, ha₁, rfl⟩; rw [le_sub_iff_add_le', ← le_sub_iff_add_le]; refine hlub_v.2 ?_
      rintro _ ⟨a₂, ha₂, rfl⟩; rw [le_sub_iff_add_le', ← map_add]
      exact hlub_uv.1 ⟨a₁ + a₂, Order.subset_dmClosure _ ⟨a₁, ha₁, a₂, ha₂, rfl⟩, rfl⟩
  · simp only [RingHom.id_apply]
    have hneg_map : ∀ w : DedekindCompletion E,
        sSup (T '' (-w).cut.left) = -sSup (T '' w.cut.left) := fun w ↦ by
      have hleft_neg : (-w).cut.left = Neg.neg '' w.cut.right := rfl
      rw [hleft_neg]
      have himg : T '' (Neg.neg '' w.cut.right) = Neg.neg '' (T '' w.cut.right) := by
        ext y; simp only [Set.mem_image]
        exact ⟨by rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨T b, ⟨b, hb, rfl⟩, (map_neg T b).symm⟩,
          by rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨-b, ⟨b, hb, rfl⟩, map_neg T b⟩⟩
      rw [himg]
      exact (isLUB_neg_iff_isGLB.mpr
        (by simpa using isGLB_image_right_csSup_left hT w)).csSup_eq
        ((w.right_nonempty.image T).image Neg.neg)
    have hpos_map : ∀ {c : ℝ} (hc : 0 < c) (w : DedekindCompletion E),
        sSup (T '' (c • w).cut.left) = c • sSup (T '' w.cut.left) := fun {c} hc w ↦ by
      have hleft_smul : (c • w).cut.left = (c • ·) '' w.cut.left := by
        ext y
        rw [← DedekindCut.principal_le_iff]
        change DedekindCompletion.of y ≤ c • w ↔ y ∈ (c • ·) '' w.cut.left
        rw [← inv_smul_le_iff_of_pos hc, ← map_smul]
        change DedekindCut.principal (c⁻¹ • y) ≤ w.cut ↔ y ∈ (c • ·) '' w.cut.left
        rw [DedekindCut.principal_le_iff]
        refine ⟨fun hy ↦ ⟨c⁻¹ • y, hy, smul_inv_smul₀ hc.ne' y⟩, ?_⟩
        rintro ⟨a, ha, rfl⟩
        simpa [inv_smul_smul₀ hc.ne'] using ha
      rw [hleft_smul]
      have himg : T '' ((c • ·) '' w.cut.left) = (c • ·) '' (T '' w.cut.left) := by
        ext y; simp only [Set.mem_image]
        exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨T a, ⟨a, ha, rfl⟩, (map_smul T c a).symm⟩,
          by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨c • a, ⟨a, ha, rfl⟩, map_smul T c a⟩⟩
      rw [himg]
      exact (isLUB_image_smul_of_pos hc
        (isLUB_csSup (w.left_nonempty.image T) (bddAbove_image_left T w))).csSup_eq
        ((w.left_nonempty.image T).image (c • ·))
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · rw [show r • u = -((-r) • u) by rw [neg_smul, neg_neg], hneg_map,
        hpos_map (neg_pos.mpr hr), neg_smul, neg_neg]
    · have hleft_zero : ((0 : ℝ) • u).cut.left = Set.Iic (0 : E) := by
        rw [zero_smul]; exact DedekindCut.left_principal 0
      rw [hleft_zero, zero_smul]
      exact (show IsLUB (T '' Set.Iic (0 : E)) 0 from
        ⟨by rintro _ ⟨a, ha, rfl⟩; simpa using OrderHomClass.mono T ha,
         fun y hy ↦ hy ⟨0, Set.self_mem_Iic, map_zero T⟩⟩).csSup_eq
        ⟨0, 0, Set.self_mem_Iic, map_zero T⟩
    · exact hpos_map hr u
  · have h0mem : (0 : E) ∈ u.cut.left := DedekindCut.principal_le_iff.mp hu
    simpa using (isLUB_csSup (u.left_nonempty.image T) (bddAbove_image_left T u)).1
      ⟨0, h0mem, rfl⟩

/-- Pointwise evaluation formula `dedekindCompletionExt T hT u = sSup (T '' u.cut.left)`. -/
@[grind =] theorem dedekindCompletionExt_apply (T : E →ₚ[ℝ] F) (hT : IsOrderContinuous T)
    (u : DedekindCompletion E) : dedekindCompletionExt T hT u = sSup (T '' u.cut.left) := rfl

/-- `dedekindCompletionExt T hT u` is the least upper bound of `T '' u.cut.left`. -/
theorem isLUB_dedekindCompletionExt_apply (T : E →ₚ[ℝ] F) (hT : IsOrderContinuous T)
    (u : DedekindCompletion E) : IsLUB (T '' u.cut.left) (dedekindCompletionExt T hT u) :=
  isLUB_csSup (u.left_nonempty.image T) (bddAbove_image_left T u)

/-- `dedekindCompletionExt T hT u` is the greatest lower bound of `T '' u.cut.right`. -/
theorem isGLB_dedekindCompletionExt_apply (T : E →ₚ[ℝ] F) (hT : IsOrderContinuous T)
    (u : DedekindCompletion E) : IsGLB (T '' u.cut.right) (dedekindCompletionExt T hT u) :=
  isGLB_image_right_csSup_left hT u

/-- Dual infimum formula `dedekindCompletionExt T hT u = sInf (T '' u.cut.right)`. -/
theorem dedekindCompletionExt_eq_csInf (T : E →ₚ[ℝ] F) (hT : IsOrderContinuous T)
    (u : DedekindCompletion E) : dedekindCompletionExt T hT u = sInf (T '' u.cut.right) :=
  ((isGLB_dedekindCompletionExt_apply T hT u).csInf_eq (u.right_nonempty.image T)).symm

/-- Positive supremum formula for `0 ≤ u`: supremum over `{T x | 0 ≤ x ∧ of x ≤ u}`. -/
theorem isLUB_dedekindCompletionExt_nonneg (T : E →ₚ[ℝ] F) (hT : IsOrderContinuous T)
    {u : DedekindCompletion E} (hu : 0 ≤ u) :
    IsLUB {y : F | ∃ x : E, 0 ≤ x ∧ DedekindCompletion.of x ≤ u ∧ T x = y}
      (dedekindCompletionExt T hT u) := by
  have hlub := isLUB_dedekindCompletionExt_apply T hT u
  refine ⟨by rintro _ ⟨x, _, hxu, rfl⟩; exact hlub.1 ⟨x, DedekindCut.principal_le_iff.mp hxu, rfl⟩,
    fun w hw ↦ hlub.2 ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  have ha_pos : a⁺ ∈ u.cut.left :=
    cut_sup_mem_left u ha (DedekindCut.principal_le_iff.mp hu)
  exact (OrderHomClass.mono T (le_posPart a)).trans
    (hw ⟨a⁺, posPart_nonneg a, DedekindCut.principal_le_iff.mpr ha_pos, rfl⟩)

/-- `dedekindCompletionExt T hT` extends `T` along `DedekindCompletion.of`. -/
theorem dedekindCompletionExt_of (T : E →ₚ[ℝ] F) (hT : IsOrderContinuous T) (x : E) :
    dedekindCompletionExt T hT (DedekindCompletion.of x) = T x := by
  refine (isLUB_dedekindCompletionExt_apply T hT (DedekindCompletion.of x)).unique ?_
  have hleft : (DedekindCompletion.of x).cut.left = Set.Iic x := DedekindCut.left_principal x
  rw [hleft]
  exact ⟨by rintro _ ⟨a, ha, rfl⟩; exact OrderHomClass.mono T ha,
    fun w hw ↦ hw ⟨x, Set.self_mem_Iic, rfl⟩⟩

@[simp] private lemma dedekindCompletionExt_principalCut
    (T : E →ₚ[ℝ] F) (hT : IsOrderContinuous T) (x : E) :
    dedekindCompletionExt T hT (DedekindCompletion.principalCut x) = T x :=
  dedekindCompletionExt_of T hT x

/-- `dedekindCompletionExt T hT` is order continuous on `DedekindCompletion E`. -/
theorem isOrderContinuous_dedekindCompletionExt (T : E →ₚ[ℝ] F) (hT : IsOrderContinuous T) :
    IsOrderContinuous (dedekindCompletionExt T hT) := by
  rw [isOrderContinuous_positiveLinearMap_iff_isGLB_zero]; intro 𝒮 hne hdir hglb
  obtain ⟨hSne, hSdir, hSglb⟩ := isGLB_setOf_exists_le_dedekindCompletion_of hne hdir hglb
  have hTS := (isOrderContinuous_positiveLinearMap_iff_isGLB_zero T).mp hT hSne hSdir hSglb
  refine ⟨by rintro _ ⟨u, hu, rfl⟩; exact (dedekindCompletionExt T hT).map_nonneg (hglb.1 hu),
    fun y hy ↦ hTS.2 ?_⟩
  rintro _ ⟨x, ⟨u, hu, hux⟩, rfl⟩; exact (hy ⟨u, hu, rfl⟩).trans
    ((OrderHomClass.mono (dedekindCompletionExt T hT) hux).trans_eq
      (dedekindCompletionExt_of T hT x))

/-- Uniqueness of `dedekindCompletionExt T hT` among all order-continuous maps `E^δ → F`
extending `T`. -/
theorem eq_dedekindCompletionExt_of_comp_of_eq (T : E →ₚ[ℝ] F) (hT : IsOrderContinuous T)
    {S : DedekindCompletion E → F} (hS : IsOrderContinuous S)
    (hcomp : ∀ x : E, S (DedekindCompletion.of x) = T x) :
    S = dedekindCompletionExt T hT :=
  eq_of_isOrderContinuous_of_comp_of_eq hS (isOrderContinuous_dedekindCompletionExt T hT)
    fun x ↦ (hcomp x).trans (dedekindCompletionExt_of T hT x).symm

/-- **Kantorovich–Kusraev equivalence**: `T : E →ₚ[ℝ] F` admits an order-continuous map on
`DedekindCompletion E` extending `T` if and only if `T` is order continuous. -/
theorem exists_isOrderContinuous_comp_of_eq_iff (T : E →ₚ[ℝ] F) :
    (∃ S : DedekindCompletion E → F,
      IsOrderContinuous S ∧ ∀ x : E, S (DedekindCompletion.of x) = T x) ↔
    IsOrderContinuous T :=
  ⟨fun ⟨_, hS, hcomp⟩ ↦ isOrderContinuous_of_comp_of_eq hS hcomp,
   fun hT ↦ ⟨dedekindCompletionExt T hT, isOrderContinuous_dedekindCompletionExt T hT,
     dedekindCompletionExt_of T hT⟩⟩

/-! ### Section 3: Extension of Order-Continuous Regular Operators and Bundled Riesz Isomorphism -/

/-- **Kantorovich–Kusraev extension of an order-continuous regular operator**:
$T^\delta := (T^+)^\delta - (T^-)^\delta \in \mathcal{L}_b(E^\delta, F)$. -/
noncomputable def dedekindCompletionBoundedExt
    (T : OrderBoundedLinearMap ℝ E F) (hT : IsOrderContinuous T) :
    OrderBoundedLinearMap ℝ (DedekindCompletion E) F :=
  PaperLib.OrderBoundedLinearMap.ofPositiveLinearMap
    (dedekindCompletionExt ((T⁺).toPositiveLinearMap (posPart_nonneg T))
      (OrderBoundedLinearMap.isOrderContinuous_toPositiveLinearMap (posPart_nonneg T)
        (OrderBoundedLinearMap.isOrderContinuous_posPart hT))) -
  PaperLib.OrderBoundedLinearMap.ofPositiveLinearMap
    (dedekindCompletionExt ((T⁻).toPositiveLinearMap (negPart_nonneg T))
      (OrderBoundedLinearMap.isOrderContinuous_toPositiveLinearMap (negPart_nonneg T)
        (OrderBoundedLinearMap.isOrderContinuous_negPart hT)))

/-- `dedekindCompletionBoundedExt T hT` extends `T` along `DedekindCompletion.of`. -/
theorem dedekindCompletionBoundedExt_of
    (T : OrderBoundedLinearMap ℝ E F) (hT : IsOrderContinuous T) (x : E) :
    dedekindCompletionBoundedExt T hT (DedekindCompletion.of x) = T x := by
  simp only [dedekindCompletionBoundedExt, sub_apply,
    PaperLib.OrderBoundedLinearMap.ofPositiveLinearMap_apply, dedekindCompletionExt_of,
    PaperLib.OrderBoundedLinearMap.toPositiveLinearMap_apply]
  rw [← sub_apply, posPart_sub_negPart]

@[simp] private lemma dedekindCompletionBoundedExt_principalCut
    (T : OrderBoundedLinearMap ℝ E F) (hT : IsOrderContinuous T) (x : E) :
    dedekindCompletionBoundedExt T hT (DedekindCompletion.principalCut x) = T x :=
  dedekindCompletionBoundedExt_of T hT x

/-- `dedekindCompletionBoundedExt T hT` is order continuous on `DedekindCompletion E`. -/
theorem isOrderContinuous_dedekindCompletionBoundedExt
    (T : OrderBoundedLinearMap ℝ E F) (hT : IsOrderContinuous T) :
    IsOrderContinuous (dedekindCompletionBoundedExt T hT) :=
  OrderBoundedLinearMap.isOrderContinuous_sub
    (isOrderContinuous_dedekindCompletionExt _
      (OrderBoundedLinearMap.isOrderContinuous_toPositiveLinearMap (posPart_nonneg T)
        (OrderBoundedLinearMap.isOrderContinuous_posPart hT)))
    (isOrderContinuous_dedekindCompletionExt _
      (OrderBoundedLinearMap.isOrderContinuous_toPositiveLinearMap (negPart_nonneg T)
        (OrderBoundedLinearMap.isOrderContinuous_negPart hT)))

/-- Uniqueness of `dedekindCompletionBoundedExt T hT` among all order-continuous maps
`DedekindCompletion E → F` extending `T`. -/
theorem eq_dedekindCompletionBoundedExt_of_comp_of_eq
    (T : OrderBoundedLinearMap ℝ E F) (hT : IsOrderContinuous T)
    {S : DedekindCompletion E → F} (hS : IsOrderContinuous S)
    (hcomp : ∀ x : E, S (DedekindCompletion.of x) = T x) :
    S = dedekindCompletionBoundedExt T hT :=
  eq_of_isOrderContinuous_of_comp_of_eq hS
    (isOrderContinuous_dedekindCompletionBoundedExt T hT)
    fun x ↦ (hcomp x).trans (dedekindCompletionBoundedExt_of T hT x).symm

/-- On nonnegative operators `0 ≤ T`, `dedekindCompletionBoundedExt` agrees with
`dedekindCompletionExt`. -/
theorem dedekindCompletionBoundedExt_eq_of_nonneg
    {T : OrderBoundedLinearMap ℝ E F} (hT : IsOrderContinuous T) (h0 : 0 ≤ T) :
    dedekindCompletionBoundedExt T hT = PaperLib.OrderBoundedLinearMap.ofPositiveLinearMap
      (dedekindCompletionExt (T.toPositiveLinearMap h0)
        (OrderBoundedLinearMap.isOrderContinuous_toPositiveLinearMap h0 hT)) :=
  bounded_ext_eq_of_comp_eq (isOrderContinuous_dedekindCompletionBoundedExt T hT)
    (isOrderContinuous_dedekindCompletionExt _
      (OrderBoundedLinearMap.isOrderContinuous_toPositiveLinearMap h0 hT)) fun x ↦ by simp

/-- `dedekindCompletionBoundedExt` maps `0` to `0`. -/
@[simp] theorem dedekindCompletionBoundedExt_zero :
    dedekindCompletionBoundedExt (0 : OrderBoundedLinearMap ℝ E F)
      OrderBoundedLinearMap.isOrderContinuous_zero = 0 :=
  bounded_ext_eq_of_comp_eq (isOrderContinuous_dedekindCompletionBoundedExt 0 _)
    OrderBoundedLinearMap.isOrderContinuous_zero fun _ ↦ by simp

/-- `dedekindCompletionBoundedExt` preserves addition. -/
theorem dedekindCompletionBoundedExt_add
    {S T : OrderBoundedLinearMap ℝ E F} (hS : IsOrderContinuous S) (hT : IsOrderContinuous T) :
    dedekindCompletionBoundedExt (S + T) (OrderBoundedLinearMap.isOrderContinuous_add hS hT) =
      dedekindCompletionBoundedExt S hS + dedekindCompletionBoundedExt T hT :=
  bounded_ext_eq_of_comp_eq (isOrderContinuous_dedekindCompletionBoundedExt (S + T) _)
    (OrderBoundedLinearMap.isOrderContinuous_add
      (isOrderContinuous_dedekindCompletionBoundedExt S hS)
      (isOrderContinuous_dedekindCompletionBoundedExt T hT)) fun x ↦ by simp

/-- `dedekindCompletionBoundedExt` preserves scalar multiplication. -/
theorem dedekindCompletionBoundedExt_smul
    (c : ℝ) {T : OrderBoundedLinearMap ℝ E F} (hT : IsOrderContinuous T) :
    dedekindCompletionBoundedExt (c • T) (OrderBoundedLinearMap.isOrderContinuous_smul c hT) =
      c • dedekindCompletionBoundedExt T hT :=
  bounded_ext_eq_of_comp_eq (isOrderContinuous_dedekindCompletionBoundedExt (c • T) _)
    (OrderBoundedLinearMap.isOrderContinuous_smul c
      (isOrderContinuous_dedekindCompletionBoundedExt T hT)) fun x ↦ by simp

/-- `dedekindCompletionBoundedExt` preserves negation. -/
theorem dedekindCompletionBoundedExt_neg
    {T : OrderBoundedLinearMap ℝ E F} (hT : IsOrderContinuous T) :
    dedekindCompletionBoundedExt (-T) (OrderBoundedLinearMap.isOrderContinuous_neg hT) =
      -dedekindCompletionBoundedExt T hT :=
  bounded_ext_eq_of_comp_eq (isOrderContinuous_dedekindCompletionBoundedExt (-T) _)
    (OrderBoundedLinearMap.isOrderContinuous_neg
      (isOrderContinuous_dedekindCompletionBoundedExt T hT)) fun x ↦ by simp

/-- `dedekindCompletionBoundedExt` preserves subtraction. -/
theorem dedekindCompletionBoundedExt_sub
    {S T : OrderBoundedLinearMap ℝ E F} (hS : IsOrderContinuous S) (hT : IsOrderContinuous T) :
    dedekindCompletionBoundedExt (S - T) (OrderBoundedLinearMap.isOrderContinuous_sub hS hT) =
      dedekindCompletionBoundedExt S hS - dedekindCompletionBoundedExt T hT :=
  bounded_ext_eq_of_comp_eq (isOrderContinuous_dedekindCompletionBoundedExt (S - T) _)
    (OrderBoundedLinearMap.isOrderContinuous_sub
      (isOrderContinuous_dedekindCompletionBoundedExt S hS)
      (isOrderContinuous_dedekindCompletionBoundedExt T hT)) fun x ↦ by simp

/-- `dedekindCompletionBoundedExt` preserves and reflects positivity. -/
@[simp] theorem dedekindCompletionBoundedExt_nonneg_iff
    {T : OrderBoundedLinearMap ℝ E F} (hT : IsOrderContinuous T) :
    0 ≤ dedekindCompletionBoundedExt T hT ↔ 0 ≤ T :=
  ⟨fun h x hx ↦ by
    have h0x : (0 : DedekindCompletion E) ≤ DedekindCompletion.of x := by
      rw [← map_zero (DedekindCompletion.of : E →ₗ[ℝ] DedekindCompletion E)]
      exact DedekindCompletion.of_le_iff.mpr hx
    simpa using h h0x,
   fun h ↦ dedekindCompletionBoundedExt_eq_of_nonneg hT h ▸
     PaperLib.OrderBoundedLinearMap.ofPositiveLinearMap_nonneg _⟩

/-- `dedekindCompletionBoundedExt` preserves and reflects `≤`. -/
@[simp] theorem dedekindCompletionBoundedExt_le_iff
    {S T : OrderBoundedLinearMap ℝ E F} (hS : IsOrderContinuous S) (hT : IsOrderContinuous T) :
    dedekindCompletionBoundedExt S hS ≤ dedekindCompletionBoundedExt T hT ↔ S ≤ T := by
  rw [← sub_nonneg, ← dedekindCompletionBoundedExt_sub hT hS,
    dedekindCompletionBoundedExt_nonneg_iff, sub_nonneg]

/-- `dedekindCompletionBoundedExt` commutes with positive parts: `(T⁺)^δ = (T^δ)⁺`. -/
theorem dedekindCompletionBoundedExt_posPart
    {T : OrderBoundedLinearMap ℝ E F} (hT : IsOrderContinuous T) :
    dedekindCompletionBoundedExt (T⁺) (OrderBoundedLinearMap.isOrderContinuous_posPart hT) =
      (dedekindCompletionBoundedExt T hT)⁺ := by
  let U : OrderBoundedLinearMap ℝ (DedekindCompletion E) F := (dedekindCompletionBoundedExt T hT)⁺
  have hU_oc : IsOrderContinuous U := OrderBoundedLinearMap.isOrderContinuous_posPart
    (isOrderContinuous_dedekindCompletionBoundedExt T hT)
  let R : OrderBoundedLinearMap ℝ E F := U.comp (dedekindCompletionOfOrderBounded E)
  have hR_oc : IsOrderContinuous R := isOrderContinuous_of_comp_of_eq hU_oc fun _ ↦ rfl
  have hR_ext : dedekindCompletionBoundedExt R hR_oc = U :=
    bounded_ext_eq_of_comp_eq (isOrderContinuous_dedekindCompletionBoundedExt R hR_oc) hU_oc
      fun x ↦ dedekindCompletionBoundedExt_of R hR_oc x
  have hR_nonneg : 0 ≤ R := fun x hx ↦ by
    have h0x : (0 : DedekindCompletion E) ≤ DedekindCompletion.of x := by
      rw [← map_zero (DedekindCompletion.of : E →ₗ[ℝ] DedekindCompletion E)]
      exact DedekindCompletion.of_le_iff.mpr hx
    exact PaperLib.OrderBoundedLinearMap.nonneg_iff.mp
      (posPart_nonneg (dedekindCompletionBoundedExt T hT)) h0x
  have hR_eq : R = T⁺ := le_antisymm
    (by rw [← dedekindCompletionBoundedExt_le_iff hR_oc
          (OrderBoundedLinearMap.isOrderContinuous_posPart hT), hR_ext]
        exact sup_le ((dedekindCompletionBoundedExt_le_iff hT
            (OrderBoundedLinearMap.isOrderContinuous_posPart hT)).mpr (le_posPart T))
          ((dedekindCompletionBoundedExt_nonneg_iff
            (OrderBoundedLinearMap.isOrderContinuous_posPart hT)).mpr (posPart_nonneg T)))
    (sup_le (by rw [← dedekindCompletionBoundedExt_le_iff hT hR_oc, hR_ext]; exact le_posPart _)
      hR_nonneg)
  exact (bounded_ext_eq_of_comp_eq (isOrderContinuous_dedekindCompletionBoundedExt (T⁺) _)
    (isOrderContinuous_dedekindCompletionBoundedExt R hR_oc) fun x ↦ by simp [hR_eq]).trans hR_ext

/-- `dedekindCompletionBoundedExt` commutes with negative parts: `(T⁻)^δ = (T^δ)⁻`. -/
theorem dedekindCompletionBoundedExt_negPart
    {T : OrderBoundedLinearMap ℝ E F} (hT : IsOrderContinuous T) :
    dedekindCompletionBoundedExt (T⁻) (OrderBoundedLinearMap.isOrderContinuous_negPart hT) =
      (dedekindCompletionBoundedExt T hT)⁻ := by
  have hneg := OrderBoundedLinearMap.isOrderContinuous_neg hT
  have heq : dedekindCompletionBoundedExt (T⁻)
      (OrderBoundedLinearMap.isOrderContinuous_negPart hT) = dedekindCompletionBoundedExt ((-T)⁺)
        (OrderBoundedLinearMap.isOrderContinuous_posPart hneg) :=
    bounded_ext_eq_of_comp_eq (isOrderContinuous_dedekindCompletionBoundedExt (T⁻) _)
      (isOrderContinuous_dedekindCompletionBoundedExt ((-T)⁺) _) fun x ↦ by simp [posPart_neg]
  rw [heq, dedekindCompletionBoundedExt_posPart hneg, dedekindCompletionBoundedExt_neg hT,
    posPart_neg]

/-- `dedekindCompletionBoundedExt` commutes with operator modulus: `|T|^δ = |T^δ|`. -/
theorem dedekindCompletionBoundedExt_abs
    {T : OrderBoundedLinearMap ℝ E F} (hT : IsOrderContinuous T) :
    dedekindCompletionBoundedExt |T| (OrderBoundedLinearMap.isOrderContinuous_abs hT) =
      |dedekindCompletionBoundedExt T hT| := by
  have hp := OrderBoundedLinearMap.isOrderContinuous_posPart hT
  have hn := OrderBoundedLinearMap.isOrderContinuous_negPart hT
  have heq : dedekindCompletionBoundedExt |T| (OrderBoundedLinearMap.isOrderContinuous_abs hT) =
      dedekindCompletionBoundedExt (T⁺ + T⁻) (OrderBoundedLinearMap.isOrderContinuous_add hp hn) :=
    bounded_ext_eq_of_comp_eq (isOrderContinuous_dedekindCompletionBoundedExt |T| _)
      (isOrderContinuous_dedekindCompletionBoundedExt (T⁺ + T⁻) _)
      fun x ↦ by simp only [dedekindCompletionBoundedExt_of, posPart_add_negPart]
  rw [heq, dedekindCompletionBoundedExt_add hp hn, dedekindCompletionBoundedExt_posPart hT,
    dedekindCompletionBoundedExt_negPart hT, posPart_add_negPart]

/-- `dedekindCompletionBoundedExt` commutes with binary joins:
`(S ⊔ T)^δ = S^δ ⊔ T^δ`. -/
theorem dedekindCompletionBoundedExt_sup
    {S T : OrderBoundedLinearMap ℝ E F} (hS : IsOrderContinuous S) (hT : IsOrderContinuous T) :
    dedekindCompletionBoundedExt (S ⊔ T) (OrderBoundedLinearMap.isOrderContinuous_sup hS hT) =
      dedekindCompletionBoundedExt S hS ⊔ dedekindCompletionBoundedExt T hT := by
  have hsub := OrderBoundedLinearMap.isOrderContinuous_sub hS hT
  have hp := OrderBoundedLinearMap.isOrderContinuous_posPart hsub
  have heq : dedekindCompletionBoundedExt (S ⊔ T)
      (OrderBoundedLinearMap.isOrderContinuous_sup hS hT) =
      dedekindCompletionBoundedExt (T + (S - T)⁺)
        (OrderBoundedLinearMap.isOrderContinuous_add hT hp) :=
    bounded_ext_eq_of_comp_eq (isOrderContinuous_dedekindCompletionBoundedExt (S ⊔ T) _)
      (isOrderContinuous_dedekindCompletionBoundedExt (T + (S - T)⁺) _)
      fun x ↦ by simp only [dedekindCompletionBoundedExt_of, ← sup_eq_add_posPart_sub]
  rw [heq, dedekindCompletionBoundedExt_add hT hp, dedekindCompletionBoundedExt_posPart hsub,
    dedekindCompletionBoundedExt_sub hS hT, ← sup_eq_add_posPart_sub]

/-- `dedekindCompletionBoundedExt` commutes with binary meets:
`(S ⊓ T)^δ = S^δ ⊓ T^δ`. -/
theorem dedekindCompletionBoundedExt_inf
    {S T : OrderBoundedLinearMap ℝ E F} (hS : IsOrderContinuous S) (hT : IsOrderContinuous T) :
    dedekindCompletionBoundedExt (S ⊓ T) (OrderBoundedLinearMap.isOrderContinuous_inf hS hT) =
      dedekindCompletionBoundedExt S hS ⊓ dedekindCompletionBoundedExt T hT := by
  have hSn := OrderBoundedLinearMap.isOrderContinuous_neg hS
  have hTn := OrderBoundedLinearMap.isOrderContinuous_neg hT
  have heq : dedekindCompletionBoundedExt (S ⊓ T)
      (OrderBoundedLinearMap.isOrderContinuous_inf hS hT) = -dedekindCompletionBoundedExt (-S ⊔ -T)
        (OrderBoundedLinearMap.isOrderContinuous_sup hSn hTn) :=
    bounded_ext_eq_of_comp_eq (isOrderContinuous_dedekindCompletionBoundedExt (S ⊓ T) _)
      (OrderBoundedLinearMap.isOrderContinuous_neg
        (isOrderContinuous_dedekindCompletionBoundedExt (-S ⊔ -T) _))
      fun x ↦ by simp [show S ⊓ T = -(-S ⊔ -T) by rw [neg_sup, neg_neg, neg_neg]]
  rw [heq, dedekindCompletionBoundedExt_sup hSn hTn, dedekindCompletionBoundedExt_neg hS,
    dedekindCompletionBoundedExt_neg hT, neg_sup, neg_neg, neg_neg]

end PositiveExtension

/-! #### Bundled Riesz Subspace and Kantorovich–Kusraev Riesz Isomorphism -/

section BundledRieszIsomorphism

/-- The `ℝ`-submodule $\mathcal{L}_n(E, F) \subseteq \mathcal{L}_b(E, F)$ of order-continuous
order-bounded linear operators. -/
def orderContinuousSubmodule (E F : Type*) [AddCommGroup E] [Lattice E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F] :
    Submodule ℝ (OrderBoundedLinearMap ℝ E F) where
  carrier := {T : OrderBoundedLinearMap ℝ E F | IsOrderContinuous T}
  zero_mem' := by exact OrderBoundedLinearMap.isOrderContinuous_zero
  add_mem' := by exact fun hS hT ↦ OrderBoundedLinearMap.isOrderContinuous_add hS hT
  smul_mem' := by exact fun c _ hT ↦ OrderBoundedLinearMap.isOrderContinuous_smul c hT

/-- Definitional carrier of `orderContinuousSubmodule E F`. -/
lemma orderContinuousSubmodule_def (E F : Type*) [AddCommGroup E] [Lattice E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F] :
    (orderContinuousSubmodule E F : Set (OrderBoundedLinearMap ℝ E F)) =
      {T : OrderBoundedLinearMap ℝ E F | IsOrderContinuous T} := rfl

/-- Membership in `orderContinuousSubmodule E F` is equivalent to `IsOrderContinuous T`. -/
@[simp, grind =] theorem mem_orderContinuousSubmodule
    {E F : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F]
    {T : OrderBoundedLinearMap ℝ E F} :
    T ∈ orderContinuousSubmodule E F ↔ IsOrderContinuous T := Iff.rfl

/-- Sublattice witness for order-continuous order-bounded linear operators into a Dedekind complete
codomain `F`. -/
def orderContinuousSublattice (E F : Type*) [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E]
    [AddCommGroup F] [ConditionallyCompleteLattice F] [IsOrderedAddMonoid F]
    [Module ℝ F] [PosSMulMono ℝ F] :
    Sublattice (OrderBoundedLinearMap ℝ E F) where
  carrier := {T : OrderBoundedLinearMap ℝ E F | IsOrderContinuous T}
  supClosed' := by exact fun _ hS _ hT ↦ OrderBoundedLinearMap.isOrderContinuous_sup hS hT
  infClosed' := by exact fun _ hS _ hT ↦ OrderBoundedLinearMap.isOrderContinuous_inf hS hT

/-- Definitional carrier of `orderContinuousSublattice E F`. -/
lemma orderContinuousSublattice_def (E F : Type*) [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E]
    [AddCommGroup F] [ConditionallyCompleteLattice F] [IsOrderedAddMonoid F]
    [Module ℝ F] [PosSMulMono ℝ F] :
    (orderContinuousSublattice E F : Set (OrderBoundedLinearMap ℝ E F)) =
      {T : OrderBoundedLinearMap ℝ E F | IsOrderContinuous T} := rfl

/-- Membership in `orderContinuousSublattice E F` is equivalent to `IsOrderContinuous T`. -/
@[simp, grind =] theorem mem_orderContinuousSublattice
    {E F : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E]
    [AddCommGroup F] [ConditionallyCompleteLattice F] [IsOrderedAddMonoid F]
    [Module ℝ F] [PosSMulMono ℝ F]
    {T : OrderBoundedLinearMap ℝ E F} :
    T ∈ orderContinuousSublattice E F ↔ IsOrderContinuous T := Iff.rfl

section SubmoduleLattice
variable {E F : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]
  [AddCommGroup F] [ConditionallyCompleteLattice F] [IsOrderedAddMonoid F]
  [Module ℝ F] [PosSMulMono ℝ F]

/-- Binary join on `orderContinuousSubmodule E F`. -/
noncomputable instance instMaxOrderContinuousSubmodule : Max (orderContinuousSubmodule E F) :=
  ⟨fun S T ↦ ⟨S.1 ⊔ T.1, by exact OrderBoundedLinearMap.isOrderContinuous_sup S.2 T.2⟩⟩

/-- Binary meet on `orderContinuousSubmodule E F`. -/
noncomputable instance instMinOrderContinuousSubmodule : Min (orderContinuousSubmodule E F) :=
  ⟨fun S T ↦ ⟨S.1 ⊓ T.1, by exact OrderBoundedLinearMap.isOrderContinuous_inf S.2 T.2⟩⟩

/-- Coercion of `orderContinuousSubmodule E F` preserves binary joins. -/
@[norm_cast] theorem coe_orderContinuousSubmodule_sup
    (S T : orderContinuousSubmodule E F) :
    ((S ⊔ T : orderContinuousSubmodule E F) : OrderBoundedLinearMap ℝ E F) =
      (S : OrderBoundedLinearMap ℝ E F) ⊔ T := rfl

/-- Coercion of `orderContinuousSubmodule E F` preserves binary meets. -/
@[norm_cast] theorem coe_orderContinuousSubmodule_inf
    (S T : orderContinuousSubmodule E F) :
    ((S ⊓ T : orderContinuousSubmodule E F) : OrderBoundedLinearMap ℝ E F) =
      (S : OrderBoundedLinearMap ℝ E F) ⊓ T := rfl

/-- Riesz sublattice `Lattice` instance on `orderContinuousSubmodule E F` sharing its
`Subtype.partialOrder`. -/
noncomputable instance instLatticeOrderContinuousSubmodule :
    Lattice (orderContinuousSubmodule E F) :=
  Subtype.coe_injective.lattice Subtype.val .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Translation-invariant ordered additive monoid structure on `orderContinuousSubmodule E F`. -/
instance instIsOrderedAddMonoidOrderContinuousSubmodule :
    IsOrderedAddMonoid (orderContinuousSubmodule E F) where
  add_le_add_left _ _ h c := add_le_add_left (Subtype.coe_le_coe.mpr h) c.1

/-- Nonnegative real scalar monotonicity on `orderContinuousSubmodule E F`. -/
instance instPosSMulMonoOrderContinuousSubmodule :
    PosSMulMono ℝ (orderContinuousSubmodule E F) where
  smul_le_smul_of_nonneg_left _ hr _ _ h :=
    Subtype.coe_le_coe.mp (smul_le_smul_of_nonneg_left (Subtype.coe_le_coe.mpr h) hr)

/-- Coercion of `orderContinuousSubmodule E F` preserves positive parts. -/
@[simp, norm_cast] theorem coe_orderContinuousSubmodule_posPart
    (T : orderContinuousSubmodule E F) :
    ((T⁺ : orderContinuousSubmodule E F) : OrderBoundedLinearMap ℝ E F) =
      (T : OrderBoundedLinearMap ℝ E F)⁺ := rfl

/-- Coercion of `orderContinuousSubmodule E F` preserves negative parts. -/
@[simp, norm_cast] theorem coe_orderContinuousSubmodule_negPart
    (T : orderContinuousSubmodule E F) :
    ((T⁻ : orderContinuousSubmodule E F) : OrderBoundedLinearMap ℝ E F) =
      (T : OrderBoundedLinearMap ℝ E F)⁻ := rfl

/-- Coercion of `orderContinuousSubmodule E F` preserves operator modulus. -/
@[simp, norm_cast] theorem coe_orderContinuousSubmodule_abs
    (T : orderContinuousSubmodule E F) :
    ((|T| : orderContinuousSubmodule E F) : OrderBoundedLinearMap ℝ E F) =
      |(T : OrderBoundedLinearMap ℝ E F)| := rfl
end SubmoduleLattice

section Equiv
variable (E F : Type*) [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
  [AddCommGroup F] [ConditionallyCompleteLattice F] [IsOrderedAddMonoid F]
  [Module ℝ F] [PosSMulMono ℝ F]

/-- **Kantorovich–Kusraev `ℝ`-linear equivalence** between `orderContinuousSubmodule E F` and
`orderContinuousSubmodule (DedekindCompletion E) F`, with inverse given by restriction along
`DedekindCompletion.of`. -/
noncomputable def dedekindCompletionBoundedLinearEquiv :
    orderContinuousSubmodule E F ≃ₗ[ℝ] orderContinuousSubmodule (DedekindCompletion E) F where
  toFun T := ⟨dedekindCompletionBoundedExt T.1 T.2,
    by exact isOrderContinuous_dedekindCompletionBoundedExt T.1 T.2⟩
  invFun U := ⟨U.1.comp (dedekindCompletionOfOrderBounded E),
    by exact isOrderContinuous_of_comp_of_eq U.2 fun _ ↦ rfl⟩
  left_inv T := by
    exact Subtype.ext
      (PaperLib.OrderBoundedLinearMap.ext fun x ↦ dedekindCompletionBoundedExt_of T.1 T.2 x)
  right_inv U := by
    let hR : IsOrderContinuous (U.1.comp (dedekindCompletionOfOrderBounded E)) :=
      isOrderContinuous_of_comp_of_eq U.2 fun _ ↦ rfl
    exact Subtype.ext (bounded_ext_eq_of_comp_eq
      (isOrderContinuous_dedekindCompletionBoundedExt _ hR) U.2
      fun x ↦ dedekindCompletionBoundedExt_of _ hR x)
  map_add' S T := by exact Subtype.ext (dedekindCompletionBoundedExt_add S.2 T.2)
  map_smul' c T := by exact Subtype.ext (dedekindCompletionBoundedExt_smul c T.2)

/-- **Kantorovich–Kusraev order isomorphism** between `orderContinuousSubmodule E F` and
`orderContinuousSubmodule (DedekindCompletion E) F`, with inverse given by restriction along
`DedekindCompletion.of`. -/
noncomputable def dedekindCompletionBoundedOrderIso :
    orderContinuousSubmodule E F ≃o orderContinuousSubmodule (DedekindCompletion E) F where
  toEquiv := (dedekindCompletionBoundedLinearEquiv E F).toEquiv
  map_rel_iff' {S T} := by exact dedekindCompletionBoundedExt_le_iff S.2 T.2

variable {E F}

/-- Forward underlying operator of `dedekindCompletionBoundedLinearEquiv`. -/
@[simp, grind =] theorem coe_dedekindCompletionBoundedLinearEquiv_apply
    (T : orderContinuousSubmodule E F) :
    (dedekindCompletionBoundedLinearEquiv E F T :
      OrderBoundedLinearMap ℝ (DedekindCompletion E) F) =
      dedekindCompletionBoundedExt T.1 T.2 := rfl

/-- Inverse underlying operator of `dedekindCompletionBoundedLinearEquiv` is restriction along
`dedekindCompletionOfOrderBounded E`. -/
@[simp, grind =] theorem coe_dedekindCompletionBoundedLinearEquiv_symm_apply
    (U : orderContinuousSubmodule (DedekindCompletion E) F) :
    ((dedekindCompletionBoundedLinearEquiv E F).symm U : OrderBoundedLinearMap ℝ E F) =
      U.1.comp (dedekindCompletionOfOrderBounded E) := rfl

/-- Forward application formula for `dedekindCompletionBoundedLinearEquiv`. -/
theorem dedekindCompletionBoundedLinearEquiv_apply (T : orderContinuousSubmodule E F) :
    dedekindCompletionBoundedLinearEquiv E F T =
      ⟨dedekindCompletionBoundedExt T.1 T.2,
        isOrderContinuous_dedekindCompletionBoundedExt T.1 T.2⟩ := rfl

/-- Inverse application formula for `dedekindCompletionBoundedLinearEquiv`. -/
theorem dedekindCompletionBoundedLinearEquiv_symm_apply
    (U : orderContinuousSubmodule (DedekindCompletion E) F) :
    (dedekindCompletionBoundedLinearEquiv E F).symm U =
      ⟨U.1.comp (dedekindCompletionOfOrderBounded E),
        isOrderContinuous_of_comp_of_eq U.2 fun _ ↦ rfl⟩ := rfl

/-- Forward underlying operator of `dedekindCompletionBoundedOrderIso`. -/
@[simp, grind =] theorem coe_dedekindCompletionBoundedOrderIso_apply
    (T : orderContinuousSubmodule E F) :
    (dedekindCompletionBoundedOrderIso E F T :
      OrderBoundedLinearMap ℝ (DedekindCompletion E) F) =
      dedekindCompletionBoundedExt T.1 T.2 := rfl

/-- Inverse underlying operator of `dedekindCompletionBoundedOrderIso` is restriction along
`dedekindCompletionOfOrderBounded E`. -/
@[simp, grind =] theorem coe_dedekindCompletionBoundedOrderIso_symm_apply
    (U : orderContinuousSubmodule (DedekindCompletion E) F) :
    ((dedekindCompletionBoundedOrderIso E F).symm U : OrderBoundedLinearMap ℝ E F) =
      U.1.comp (dedekindCompletionOfOrderBounded E) := rfl

/-- Forward application formula for `dedekindCompletionBoundedOrderIso`. -/
theorem dedekindCompletionBoundedOrderIso_apply (T : orderContinuousSubmodule E F) :
    dedekindCompletionBoundedOrderIso E F T = dedekindCompletionBoundedLinearEquiv E F T := rfl

/-- Inverse application formula for `dedekindCompletionBoundedOrderIso`. -/
theorem dedekindCompletionBoundedOrderIso_symm_apply
    (U : orderContinuousSubmodule (DedekindCompletion E) F) :
    (dedekindCompletionBoundedOrderIso E F).symm U =
      (dedekindCompletionBoundedLinearEquiv E F).symm U := rfl

/-- `dedekindCompletionBoundedLinearEquiv` preserves binary joins (is a Riesz isomorphism). -/
@[simp] theorem dedekindCompletionBoundedLinearEquiv_sup
    (S T : orderContinuousSubmodule E F) :
    dedekindCompletionBoundedLinearEquiv E F (S ⊔ T) =
      dedekindCompletionBoundedLinearEquiv E F S ⊔ dedekindCompletionBoundedLinearEquiv E F T :=
  Subtype.ext (dedekindCompletionBoundedExt_sup S.2 T.2)

/-- `dedekindCompletionBoundedLinearEquiv` preserves binary meets. -/
@[simp] theorem dedekindCompletionBoundedLinearEquiv_inf
    (S T : orderContinuousSubmodule E F) :
    dedekindCompletionBoundedLinearEquiv E F (S ⊓ T) =
      dedekindCompletionBoundedLinearEquiv E F S ⊓ dedekindCompletionBoundedLinearEquiv E F T :=
  Subtype.ext (dedekindCompletionBoundedExt_inf S.2 T.2)

/-- `dedekindCompletionBoundedLinearEquiv` preserves positive parts. -/
@[simp] theorem dedekindCompletionBoundedLinearEquiv_posPart
    (T : orderContinuousSubmodule E F) :
    dedekindCompletionBoundedLinearEquiv E F T⁺ =
      (dedekindCompletionBoundedLinearEquiv E F T)⁺ := by
  rw [posPart_def, dedekindCompletionBoundedLinearEquiv_sup, map_zero, ← posPart_def]

/-- `dedekindCompletionBoundedLinearEquiv` preserves negative parts. -/
@[simp] theorem dedekindCompletionBoundedLinearEquiv_negPart
    (T : orderContinuousSubmodule E F) :
    dedekindCompletionBoundedLinearEquiv E F T⁻ =
      (dedekindCompletionBoundedLinearEquiv E F T)⁻ := by
  rw [negPart_def, dedekindCompletionBoundedLinearEquiv_sup, map_neg, map_zero, ← negPart_def]

/-- `dedekindCompletionBoundedLinearEquiv` preserves operator modulus. -/
@[simp] theorem dedekindCompletionBoundedLinearEquiv_abs
    (T : orderContinuousSubmodule E F) :
    dedekindCompletionBoundedLinearEquiv E F |T| =
      |dedekindCompletionBoundedLinearEquiv E F T| := by
  rw [← posPart_add_negPart T, map_add, dedekindCompletionBoundedLinearEquiv_posPart,
    dedekindCompletionBoundedLinearEquiv_negPart, posPart_add_negPart]
end Equiv
end BundledRieszIsomorphism

/-! ### Section 4: Positive and Sharpness Witnesses on `EventuallyConstSeq` -/

section Witnesses

local instance instIsArchimedeanEventuallyConstSeq :
    IsArchimedeanLatticeGroup EventuallyConstSeq := by
  rw [isArchimedeanLatticeGroup_iff]; intro f g hf hg hbound; ext n
  exact IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le (hf n) (hg n) fun k ↦ hbound k n

/-- Dedekind cut in `DedekindCompletion EventuallyConstSeq` bounded below by sequences supported
on even indices and bounded above by sequences dominating the even-index indicator. -/
noncomputable def evenIndicatorCut : DedekindCompletion EventuallyConstSeq :=
  let L : Set EventuallyConstSeq :=
    {f : EventuallyConstSeq | ∀ n : ℕ, f.1 n ≤ if n % 2 = 0 then 1 else 0}
  { cut := (DedekindCut.normalCutOrderIso EventuallyConstSeq).symm
      ⟨Order.dmClosure EventuallyConstSeq L, Order.isNormalCut_dmClosure L⟩
    left_nonempty := ⟨0, Order.subset_dmClosure L fun n ↦ by
      change (0 : ℝ) ≤ if n % 2 = 0 then 1 else 0; split_ifs <;> norm_num⟩
    right_nonempty := ⟨1, by
      rw [DedekindCut.right_normalCutOrderIso_symm_apply, Order.upperBounds_dmClosure]
      intro f hf n
      refine (hf n).trans ?_
      change (if n % 2 = 0 then (1 : ℝ) else 0) ≤ (1 : EventuallyConstSeq).1 n
      rw [EventuallyConstSeq.coe_one]; split_ifs <;> norm_num⟩ }

private lemma mem_left_evenIndicatorCut {f : EventuallyConstSeq} :
    f ∈ evenIndicatorCut.cut.left ↔ ∀ n : ℕ, f.1 n ≤ if n % 2 = 0 then 1 else 0 := by
  let L : Set EventuallyConstSeq :=
    {g : EventuallyConstSeq | ∀ n : ℕ, g.1 n ≤ if n % 2 = 0 then 1 else 0}
  change f ∈ Order.dmClosure EventuallyConstSeq L ↔ f ∈ L
  refine ⟨fun hf n ↦ ?_, fun hf ↦ Order.subset_dmClosure L hf⟩
  let b : EventuallyConstSeq :=
    1 - EventuallyConstSeq.ofFinsupp (Finsupp.single n (if n % 2 = 0 then 0 else 1))
  have hb : b ∈ upperBounds L := fun g hg m ↦ by
    change g.1 m ≤ (1 : EventuallyConstSeq).1 m -
      (EventuallyConstSeq.ofFinsupp (Finsupp.single n (if n % 2 = 0 then 0 else 1))).1 m
    simp only [EventuallyConstSeq.coe_one, EventuallyConstSeq.coe_ofFinsupp]
    by_cases hmn : m = n
    · subst hmn
      have hgm := hg m
      simp only [Finsupp.single_eq_same]
      split_ifs at hgm ⊢ <;> linarith
    · have hgm := hg m
      simp only [Finsupp.single_eq_of_ne hmn]
      split_ifs at hgm ⊢ <;> linarith
  have hfb : f.1 n ≤ b.1 n := Order.mem_dmClosure_iff.mp hf b hb n
  change f.1 n ≤ (1 : EventuallyConstSeq).1 n -
    (EventuallyConstSeq.ofFinsupp (Finsupp.single n (if n % 2 = 0 then 0 else 1))).1 n at hfb
  simp only [EventuallyConstSeq.coe_one, EventuallyConstSeq.coe_ofFinsupp,
    Finsupp.single_eq_same] at hfb
  split_ifs at hfb ⊢ <;> linarith

private lemma mem_right_evenIndicatorCut {g : EventuallyConstSeq} :
    g ∈ evenIndicatorCut.cut.right ↔ ∀ n : ℕ, (if n % 2 = 0 then 1 else 0) ≤ g.1 n := by
  let L : Set EventuallyConstSeq :=
    {f : EventuallyConstSeq | ∀ n : ℕ, f.1 n ≤ if n % 2 = 0 then 1 else 0}
  have hright : evenIndicatorCut.cut.right = upperBounds L :=
    (DedekindCut.right_normalCutOrderIso_symm_apply _).trans (Order.upperBounds_dmClosure L)
  rw [hright]
  refine ⟨fun hg n ↦ ?_, fun hg f hf n ↦ (hf n).trans (hg n)⟩
  let e : EventuallyConstSeq :=
    EventuallyConstSeq.ofFinsupp (Finsupp.single n (if n % 2 = 0 then 1 else 0))
  have he : e ∈ L := fun m ↦ by
    by_cases hmn : m = n
    · subst hmn; simp [e]
    · simp only [e, EventuallyConstSeq.coe_ofFinsupp, Finsupp.single_eq_of_ne hmn]
      split_ifs <;> norm_num
  simpa [e] using (hg he n : e.1 n ≤ g.1 n)

private lemma evenIndicatorCut_nonneg :
    (0 : DedekindCompletion EventuallyConstSeq) ≤ evenIndicatorCut :=
  DedekindCut.principal_le_iff.mpr (mem_left_evenIndicatorCut.mpr fun n ↦ by
    change (0 : ℝ) ≤ if n % 2 = 0 then 1 else 0; split_ifs <;> norm_num)

private lemma evenIndicatorCut_le_of_one :
    evenIndicatorCut ≤ DedekindCompletion.of (1 : EventuallyConstSeq) :=
  DedekindCut.le_principal_iff.mpr (mem_right_evenIndicatorCut.mpr fun n ↦ by
    refine (by split_ifs <;> norm_num :
      (if n % 2 = 0 then (1 : ℝ) else 0) ≤ 1).trans_eq (EventuallyConstSeq.coe_one n).symm)

/-- Positive coordinate evaluation functional `f ↦ f.1 k` on `EventuallyConstSeq`. -/
def evalAtPositiveLinearMap (k : ℕ) : EventuallyConstSeq →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun f ↦ f.1 k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    fun _ hf ↦ hf k

/-- Evaluating `evalAtPositiveLinearMap k` at `f` returns `f.1 k`. -/
@[simp, grind =] theorem evalAtPositiveLinearMap_apply (k : ℕ) (f : EventuallyConstSeq) :
    evalAtPositiveLinearMap k f = f.1 k := rfl

/-- Coordinate evaluation `evalAtPositiveLinearMap k` is order continuous on
`EventuallyConstSeq`. -/
theorem isOrderContinuous_evalAtPositiveLinearMap (k : ℕ) :
    IsOrderContinuous (evalAtPositiveLinearMap k) := by
  rw [isOrderContinuous_positiveLinearMap_iff_isGLB_zero]
  intro S _ _ hglb
  refine ⟨by rintro _ ⟨f, hf, rfl⟩; exact hglb.1 hf k, fun c hc ↦ ?_⟩
  let w : EventuallyConstSeq := EventuallyConstSeq.ofFinsupp (Finsupp.single k (max c 0))
  have hw : w ∈ lowerBounds S := fun f hf n ↦ by
    by_cases hnk : n = k
    · subst hnk; simpa [w] using max_le (hc ⟨f, hf, rfl⟩) (hglb.1 hf n)
    · simpa [w, Finsupp.single_eq_of_ne hnk] using hglb.1 hf n
  have hw0 : max c 0 ≤ 0 := by simpa [w] using (hglb.2 hw k : w.1 k ≤ 0)
  exact (le_max_left c 0).trans hw0

/-- Positive benchmark: the Kantorovich–Kusraev extension of `evalAtPositiveLinearMap (2 * m)` sends
`evenIndicatorCut` to `1`. -/
theorem dedekindCompletionExt_evalAt_even (m : ℕ) :
    dedekindCompletionExt (evalAtPositiveLinearMap (2 * m))
      (isOrderContinuous_evalAtPositiveLinearMap (2 * m))
      evenIndicatorCut = 1 := by
  refine (isLUB_dedekindCompletionExt_apply _ _ _).unique ⟨?_, fun y hy ↦ ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    have hmod : (2 * m) % 2 = 0 := by omega
    simpa [hmod] using mem_left_evenIndicatorCut.mp hf (2 * m)
  · let e : EventuallyConstSeq := EventuallyConstSeq.ofFinsupp (Finsupp.single (2 * m) 1)
    have he : e ∈ evenIndicatorCut.cut.left := mem_left_evenIndicatorCut.mpr fun n ↦ by
      by_cases hnm : n = 2 * m
      · subst hnm; have hmod : (2 * m) % 2 = 0 := by omega
        simp [e, hmod]
      · simp only [e, EventuallyConstSeq.coe_ofFinsupp, Finsupp.single_eq_of_ne hnm]
        split_ifs <;> norm_num
    simpa [e] using hy ⟨e, he, rfl⟩

/-- Bundled positive linear functional `f ↦ f.eventualLimit` on `EventuallyConstSeq`. -/
noncomputable def eventualLimitPositiveLinearMap : EventuallyConstSeq →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    ((LinearMap.fst ℝ ℝ (ℕ →₀ ℝ)).comp EventuallyConstSeq.equivProdFinsupp.symm.toLinearMap)
    fun f hf ↦ by
      obtain ⟨N, hN⟩ := f.eventualLimit_spec.bddAbove
      have heq : ¬ f.1 (N + 1) ≠ f.eventualLimit := fun hne ↦ by have := hN hne; omega
      push Not at heq
      change 0 ≤ f.eventualLimit
      exact heq ▸ hf (N + 1)

/-- Evaluating `eventualLimitPositiveLinearMap` at `f` returns `f.eventualLimit`. -/
@[simp, grind =] theorem eventualLimitPositiveLinearMap_apply (f : EventuallyConstSeq) :
    eventualLimitPositiveLinearMap f = f.eventualLimit := rfl

/-- The eventual limit of `1 : EventuallyConstSeq` is `1`. -/
@[simp] theorem eventualLimit_one_eventuallyConstSeq :
    (1 : EventuallyConstSeq).eventualLimit = 1 :=
  (EventuallyConstSeq.eq_eventualLimit_of_finite (by simp [EventuallyConstSeq.coe_one])).symm

/-- `eventualLimitPositiveLinearMap` maps the constant-`1` sequence to `1`. -/
theorem eventualLimitPositiveLinearMap_one : eventualLimitPositiveLinearMap 1 = 1 := by simp

/-- Tail-indicator sequence `u_k = 1_{[k, ∞)}` in `EventuallyConstSeq`. -/
def tailIndicatorSeq (k : ℕ) : EventuallyConstSeq :=
  ⟨fun n ↦ if k ≤ n then 1 else 0, 1,
    (Set.finite_lt_nat k).subset fun n hn ↦ by
      simp only [Set.mem_ofPred_eq] at hn ⊢
      by_contra hge; exact hn (by simp [not_lt.mp hge])⟩

/-- `tailIndicatorSeq` decreases to `0` (`u_k ↓ 0`) in `EventuallyConstSeq`. -/
theorem tendstoDown_tailIndicatorSeq :
    TendstoDown tailIndicatorSeq (0 : EventuallyConstSeq) := by
  refine ⟨fun j k hjk n ↦ ?_, ?_, ?_⟩
  · change (if k ≤ n then (1 : ℝ) else 0) ≤ if j ≤ n then 1 else 0
    split_ifs with hkn hjn
    · exact le_rfl
    · exact (hjn (hjk.trans hkn)).elim
    · exact zero_le_one
    · exact le_rfl
  · rintro _ ⟨k, rfl⟩ n; change (0 : ℝ) ≤ if k ≤ n then 1 else 0; split_ifs <;> norm_num
  · intro w hw n
    simpa [tailIndicatorSeq] using (hw ⟨n + 1, rfl⟩ n : w.1 n ≤ (tailIndicatorSeq (n + 1)).1 n)

/-- Every tail-indicator sequence `tailIndicatorSeq k` has eventual limit `1`. -/
@[simp] theorem eventualLimit_tailIndicatorSeq (k : ℕ) :
    (tailIndicatorSeq k).eventualLimit = 1 := by
  refine (EventuallyConstSeq.eq_eventualLimit_of_finite ?_).symm
  refine (Set.finite_lt_nat k).subset fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq, tailIndicatorSeq] at hn ⊢
  by_contra hge; exact hn (by simp [not_lt.mp hge])

/-- `eventualLimitPositiveLinearMap` evaluates to `1` on every `tailIndicatorSeq k`. -/
theorem eventualLimitPositiveLinearMap_tailIndicatorSeq (k : ℕ) :
    eventualLimitPositiveLinearMap (tailIndicatorSeq k) = 1 := by simp

/-- **Sharpness witness**: `eventualLimitPositiveLinearMap` is positive and linear on
`EventuallyConstSeq`, yet is not order continuous. -/
theorem not_isOrderContinuous_eventualLimitPositiveLinearMap :
    ¬ IsOrderContinuous eventualLimitPositiveLinearMap := by
  intro hOC
  have hdown := IsOrderContinuous.tendstoDown_zero hOC tendstoDown_tailIndicatorSeq
  have hle : (1 : ℝ) ≤ 0 := hdown.isGLB.2 (by rintro _ ⟨k, rfl⟩; simp)
  linarith

/-- Consequently, `eventualLimitPositiveLinearMap` admits no order-continuous extension to
`DedekindCompletion EventuallyConstSeq`. -/
theorem not_exists_isOrderContinuous_comp_of_eq_eventualLimitPositiveLinearMap :
    ¬ ∃ S : DedekindCompletion EventuallyConstSeq → ℝ,
        IsOrderContinuous S ∧
        ∀ x : EventuallyConstSeq,
          S (DedekindCompletion.of x) = eventualLimitPositiveLinearMap x :=
  mt (exists_isOrderContinuous_comp_of_eq_iff eventualLimitPositiveLinearMap).mp
    not_isOrderContinuous_eventualLimitPositiveLinearMap

/-- Raw cut-supremum functional `u ↦ sSup (eventualLimitPositiveLinearMap '' u.cut.left)` on
`DedekindCompletion EventuallyConstSeq`. -/
noncomputable def eventualLimitCutSup
    (u : DedekindCompletion EventuallyConstSeq) : ℝ :=
  sSup (eventualLimitPositiveLinearMap '' u.cut.left)

/-- Definitional unfolding of `eventualLimitCutSup`. -/
lemma eventualLimitCutSup_def (u : DedekindCompletion EventuallyConstSeq) :
    eventualLimitCutSup u = sSup (eventualLimitPositiveLinearMap '' u.cut.left) := rfl

/-- On `evenIndicatorCut`, the raw cut-supremum of `eventualLimitPositiveLinearMap` vanishes. -/
theorem eventualLimitCutSup_evenIndicatorCut :
    eventualLimitCutSup evenIndicatorCut = 0 := by
  refine (isLUB_csSup
    (evenIndicatorCut.left_nonempty.image eventualLimitPositiveLinearMap)
    (bddAbove_image_left eventualLimitPositiveLinearMap evenIndicatorCut)).unique
    ⟨?_, fun y hy ↦ ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨N, hN⟩ := f.eventualLimit_spec.bddAbove
    have hodd_eq : ¬ f.1 (2 * (N + 1) + 1) ≠ f.eventualLimit := fun hne ↦ by have := hN hne; omega
    push Not at hodd_eq
    have hmod : (2 * (N + 1) + 1) % 2 ≠ 0 := by omega
    have hle := mem_left_evenIndicatorCut.mp hf (2 * (N + 1) + 1)
    simpa [hodd_eq, hmod] using hle
  · have h0 : (0 : EventuallyConstSeq) ∈ evenIndicatorCut.cut.left :=
      DedekindCut.principal_le_iff.mp evenIndicatorCut_nonneg
    simpa using hy ⟨0, h0, map_zero eventualLimitPositiveLinearMap⟩

/-- On the complementary odd-index cut `of 1 - evenIndicatorCut`, the raw cut-supremum of
`eventualLimitPositiveLinearMap` also vanishes. -/
theorem eventualLimitCutSup_of_one_sub_evenIndicatorCut :
    eventualLimitCutSup
      (DedekindCompletion.of (1 : EventuallyConstSeq) - evenIndicatorCut) = 0 := by
  set w := DedekindCompletion.of (1 : EventuallyConstSeq) - evenIndicatorCut
  refine (isLUB_csSup (w.left_nonempty.image eventualLimitPositiveLinearMap)
    (bddAbove_image_left eventualLimitPositiveLinearMap w)).unique ⟨?_, fun y hy ↦ ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    have h1mf : 1 - f ∈ evenIndicatorCut.cut.right := by
      have hf' : DedekindCompletion.of f ≤
          DedekindCompletion.of (1 : EventuallyConstSeq) - evenIndicatorCut :=
        DedekindCut.principal_le_iff.mpr hf
      rw [← DedekindCut.le_principal_iff]
      change evenIndicatorCut ≤ DedekindCompletion.of (1 - f)
      rw [map_sub]
      exact le_sub_iff_add_le.mpr ((add_comm _ _).trans_le (le_sub_iff_add_le.mp hf'))
    obtain ⟨N, hN⟩ := f.eventualLimit_spec.bddAbove
    have heven_eq : ¬ f.1 (2 * (N + 1)) ≠ f.eventualLimit := fun hne ↦ by have := hN hne; omega
    push Not at heven_eq
    have hmod : (2 * (N + 1)) % 2 = 0 := by omega
    have hle := mem_right_evenIndicatorCut.mp h1mf (2 * (N + 1))
    change (if (2 * (N + 1)) % 2 = 0 then (1 : ℝ) else 0) ≤
      (1 : EventuallyConstSeq).1 (2 * (N + 1)) - f.1 (2 * (N + 1)) at hle
    simp only [hmod, ↓reduceIte, EventuallyConstSeq.coe_one, heven_eq] at hle
    change eventualLimitPositiveLinearMap f ≤ 0
    rw [eventualLimitPositiveLinearMap_apply]; linarith
  · have hw0 : (0 : EventuallyConstSeq) ∈ w.cut.left :=
      DedekindCut.principal_le_iff.mp (sub_nonneg.mpr evenIndicatorCut_le_of_one)
    simpa using hy ⟨0, hw0, map_zero eventualLimitPositiveLinearMap⟩

/-- On the principal cut `of (1 : EventuallyConstSeq)`, the raw cut-supremum equals `1`. -/
theorem eventualLimitCutSup_of_one :
    eventualLimitCutSup (DedekindCompletion.of (1 : EventuallyConstSeq)) = 1 := by
  refine (isLUB_csSup
    ((DedekindCompletion.of (1 : EventuallyConstSeq)).left_nonempty.image
      eventualLimitPositiveLinearMap)
    (bddAbove_image_left eventualLimitPositiveLinearMap
      (DedekindCompletion.of (1 : EventuallyConstSeq)))).unique ⟨?_, fun y hy ↦ ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    have hleft : (DedekindCompletion.of (1 : EventuallyConstSeq)).cut.left = Set.Iic 1 :=
      DedekindCut.left_principal 1
    rw [hleft, Set.mem_Iic] at hf
    simpa using OrderHomClass.mono eventualLimitPositiveLinearMap hf
  · refine (show (1 : ℝ) = eventualLimitPositiveLinearMap 1 from
      eventualLimitPositiveLinearMap_one.symm).trans_le (hy ⟨1, ?_, rfl⟩)
    have hleft : (DedekindCompletion.of (1 : EventuallyConstSeq)).cut.left = Set.Iic 1 :=
      DedekindCut.left_principal 1
    rw [hleft]; exact Set.self_mem_Iic

/-- **Failure of raw cut-supremum additivity without order continuity**: the cut-supremum of
`eventualLimitPositiveLinearMap` vanishes on both `evenIndicatorCut` and `of 1 - evenIndicatorCut`,
yet equals `1` on their sum `of 1`. -/
theorem not_additive_eventualLimitCutSup :
    eventualLimitCutSup
      (evenIndicatorCut +
        (DedekindCompletion.of (1 : EventuallyConstSeq) - evenIndicatorCut)) ≠
    eventualLimitCutSup evenIndicatorCut +
      eventualLimitCutSup
        (DedekindCompletion.of (1 : EventuallyConstSeq) - evenIndicatorCut) := by
  rw [add_sub_cancel, eventualLimitCutSup_of_one, eventualLimitCutSup_evenIndicatorCut,
    eventualLimitCutSup_of_one_sub_evenIndicatorCut, add_zero]
  exact one_ne_zero

end Witnesses

end VectorLattice
