/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Network.Hoffman

/-!
# Bipartite Edge-Supported Couplings and Weighted Hall Duality

This module develops nonnegative edge-supported couplings between weighted finite sets along a
binary relation `R : α → β → Prop` and establishes the weighted Hall / supply--demand feasibility
duality theorem with additive-subgroup integrality over arbitrary linearly ordered additive
commutative groups, by reducing directly to Hoffman's prescribed-excess feasibility theorem
(`TauCeti.ExcessFlow.exists_mem_of_forall_cut_zero`). It also provides the equal-marginal
specialization for finite `SimpleGraph`s together with nontrivial positive and negative witnesses.

## Main declarations

* `TauCeti.IsEdgeSupportedCoupling`, `TauCeti.isEdgeSupportedCoupling_def`,
  `TauCeti.isEdgeSupportedCoupling_iff`: nonnegative couplings supported on a binary relation `R`
  with prescribed left and right marginals.
* `TauCeti.IsEdgeSupportedCoupling.sum_left_eq_sum_right`, `TauCeti.IsEdgeSupportedCoupling.symm`,
  `TauCeti.IsEdgeSupportedCoupling.congr`, `TauCeti.IsEdgeSupportedCoupling.smul`,
  `TauCeti.IsEdgeSupportedCoupling.mul_left`, `TauCeti.IsEdgeSupportedCoupling.map`,
  `TauCeti.IsEdgeSupportedCoupling.sum_le_of_closed`: total-mass balance, transpose, equivalence
  transport, scaling, monotone homomorphism transport, and weak Hall duality.
* `TauCeti.exists_isEdgeSupportedCoupling_mem_iff`, `TauCeti.exists_isEdgeSupportedCoupling_iff`,
  `TauCeti.not_exists_isEdgeSupportedCoupling_iff`: weighted Hall / supply--demand coupling
  duality with additive-subgroup integrality and strict obstruction certificates.
* `SimpleGraph.exists_isEdgeSupportedCoupling_mem_iff`,
  `SimpleGraph.exists_isEdgeSupportedCoupling_iff`,
  `SimpleGraph.not_exists_isEdgeSupportedCoupling_iff`,
  `SimpleGraph.exists_isEdgeSupportedCoupling_iff_forall_biUnion_neighborFinset`: equal-marginal
  coupling characterizations on finite simple graphs.
* `TauCeti.exists_nontrivial_isEdgeSupportedCoupling_and_not`,
  `SimpleGraph.exists_isEdgeSupportedCoupling_top_fin_two`,
  `SimpleGraph.not_exists_isEdgeSupportedCoupling_path_fin_three`: nontrivial positive and negative
  witnesses on `Fin 2` and `Fin 3` over `ℤ`.
-/

@[expose] public section

namespace TauCeti

open Finset

universe u u' v v' w

/-! ### Bipartite edge-supported couplings -/

section Defs

variable {α : Type u} {β : Type v} {K : Type w} [Fintype α] [Fintype β]
  [AddCommMonoid K] [Preorder K]

/-- A function `f : α → β → K` is an *edge-supported coupling* of vertex weights `w₁ : α → K` and
`w₂ : β → K` along a relation `R : α → β → Prop` if `f` is pointwise nonnegative, vanishes off `R`,
and has row sums `w₁` and column sums `w₂`. -/
def IsEdgeSupportedCoupling (R : α → β → Prop) (w₁ : α → K) (w₂ : β → K)
    (f : α → β → K) : Prop :=
  (∀ x y, 0 ≤ f x y) ∧
    (∀ x y, ¬ R x y → f x y = 0) ∧
    (∀ x, ∑ y, f x y = w₁ x) ∧
    (∀ y, ∑ x, f x y = w₂ y)

/-- Definitional unfolding of `TauCeti.IsEdgeSupportedCoupling`. -/
theorem isEdgeSupportedCoupling_def (R : α → β → Prop) (w₁ : α → K) (w₂ : β → K)
    (f : α → β → K) :
    IsEdgeSupportedCoupling R w₁ w₂ f =
      ((∀ x y, 0 ≤ f x y) ∧
        (∀ x y, ¬ R x y → f x y = 0) ∧
        (∀ x, ∑ y, f x y = w₁ x) ∧
        (∀ y, ∑ x, f x y = w₂ y)) :=
  rfl

@[simp, grind =]
theorem isEdgeSupportedCoupling_iff (R : α → β → Prop) (w₁ : α → K) (w₂ : β → K)
    (f : α → β → K) :
    IsEdgeSupportedCoupling R w₁ w₂ f ↔
      (∀ x y, 0 ≤ f x y) ∧
        (∀ x y, ¬ R x y → f x y = 0) ∧
        (∀ x, ∑ y, f x y = w₁ x) ∧
        (∀ y, ∑ x, f x y = w₂ y) :=
  Iff.rfl

namespace IsEdgeSupportedCoupling

variable {R R' : α → β → Prop} {w₁ : α → K} {w₂ : β → K} {f : α → β → K}

/-- Every entry of an edge-supported coupling is nonnegative. -/
theorem nonneg (hf : IsEdgeSupportedCoupling R w₁ w₂ f) (x : α) (y : β) : 0 ≤ f x y :=
  hf.1 x y

/-- An edge-supported coupling vanishes on every pair not related by `R`. -/
theorem eq_zero_of_not_rel (hf : IsEdgeSupportedCoupling R w₁ w₂ f) {x : α} {y : β}
    (h : ¬ R x y) : f x y = 0 :=
  hf.2.1 x y h

/-- The row sum of an edge-supported coupling at `x` equals `w₁ x`. -/
theorem sum_right (hf : IsEdgeSupportedCoupling R w₁ w₂ f) (x : α) : ∑ y, f x y = w₁ x :=
  hf.2.2.1 x

/-- The column sum of an edge-supported coupling at `y` equals `w₂ y`. -/
theorem sum_left (hf : IsEdgeSupportedCoupling R w₁ w₂ f) (y : β) : ∑ x, f x y = w₂ y :=
  hf.2.2.2 y

/-- The total mass of an edge-supported coupling equals the sum of its left marginal `w₁`. -/
theorem sum_sum_eq_sum_left (hf : IsEdgeSupportedCoupling R w₁ w₂ f) :
    ∑ x, ∑ y, f x y = ∑ x, w₁ x :=
  Fintype.sum_congr _ _ hf.sum_right

/-- The total mass of an edge-supported coupling equals the sum of its right marginal `w₂`. -/
theorem sum_sum_eq_sum_right (hf : IsEdgeSupportedCoupling R w₁ w₂ f) :
    ∑ x, ∑ y, f x y = ∑ y, w₂ y := by
  rw [Finset.sum_comm]
  exact Fintype.sum_congr _ _ hf.sum_left

/-- An edge-supported coupling enforces total-mass balance `∑ x, w₁ x = ∑ y, w₂ y`. -/
theorem sum_left_eq_sum_right (hf : IsEdgeSupportedCoupling R w₁ w₂ f) :
    ∑ x, w₁ x = ∑ y, w₂ y :=
  hf.sum_sum_eq_sum_left.symm.trans hf.sum_sum_eq_sum_right

/-- Enlarging the supporting relation preserves edge-supported couplings. -/
theorem mono_rel (hf : IsEdgeSupportedCoupling R w₁ w₂ f) (hR : ∀ x y, R x y → R' x y) :
    IsEdgeSupportedCoupling R' w₁ w₂ f :=
  ⟨hf.nonneg, fun x y h ↦ hf.eq_zero_of_not_rel fun hr ↦ h (hR x y hr), hf.sum_right, hf.sum_left⟩

/-- Transposing an edge-supported coupling swaps the two sides and reverses the relation. -/
theorem symm (hf : IsEdgeSupportedCoupling R w₁ w₂ f) :
    IsEdgeSupportedCoupling (flip R) w₂ w₁ (flip f) :=
  ⟨fun y x ↦ hf.nonneg x y, fun _ _ h ↦ hf.eq_zero_of_not_rel h, hf.sum_left, hf.sum_right⟩

/-- Transporting an edge-supported coupling along bijections of the two sides preserving `R`. -/
theorem congr {α' : Type u'} {β' : Type v'} [Fintype α'] [Fintype β']
    (hf : IsEdgeSupportedCoupling R w₁ w₂ f)
    (e₁ : α ≃ α') (e₂ : β ≃ β') {R'' : α' → β' → Prop}
    (hR : ∀ x y, R x y ↔ R'' (e₁ x) (e₂ y)) :
    IsEdgeSupportedCoupling R'' (w₁ ∘ e₁.symm) (w₂ ∘ e₂.symm)
      (fun x' y' ↦ f (e₁.symm x') (e₂.symm y')) := by
  refine ⟨fun x' y' ↦ hf.nonneg _ _, fun x' y' h ↦ hf.eq_zero_of_not_rel ?_, fun x' ↦ ?_,
    fun y' ↦ ?_⟩
  · intro hr
    exact h (by simpa using (hR (e₁.symm x') (e₂.symm y')).1 hr)
  · simpa [Function.comp_apply, Equiv.sum_comp e₂.symm (fun y ↦ f (e₁.symm x') y)] using
      hf.sum_right (e₁.symm x')
  · simpa [Function.comp_apply, Equiv.sum_comp e₁.symm (fun x ↦ f x (e₂.symm y'))] using
      hf.sum_left (e₂.symm y')

end IsEdgeSupportedCoupling

/-- The zero function is an edge-supported coupling of zero marginals for any relation `R`. -/
theorem isEdgeSupportedCoupling_zero (R : α → β → Prop) :
    IsEdgeSupportedCoupling R (0 : α → K) (0 : β → K) 0 :=
  ⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Transposing a coupling preserves `TauCeti.IsEdgeSupportedCoupling` in both directions. -/
theorem isEdgeSupportedCoupling_flip_iff (R : α → β → Prop) (w₁ : α → K) (w₂ : β → K)
    (f : α → β → K) :
    IsEdgeSupportedCoupling (flip R) w₂ w₁ (flip f) ↔ IsEdgeSupportedCoupling R w₁ w₂ f :=
  ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- `TauCeti.IsEdgeSupportedCoupling` is invariant under transport along bijections `e₁ : α ≃ α'`
and `e₂ : β ≃ β'` matching `R` and `R'`. -/
theorem isEdgeSupportedCoupling_congr_iff {α' : Type u'} {β' : Type v'} [Fintype α'] [Fintype β']
    (e₁ : α ≃ α') (e₂ : β ≃ β') {R : α → β → Prop} {R' : α' → β' → Prop}
    (hR : ∀ x y, R x y ↔ R' (e₁ x) (e₂ y)) (w₁ : α → K) (w₂ : β → K) (f : α → β → K) :
    IsEdgeSupportedCoupling R' (w₁ ∘ e₁.symm) (w₂ ∘ e₂.symm)
        (fun x' y' ↦ f (e₁.symm x') (e₂.symm y')) ↔
      IsEdgeSupportedCoupling R w₁ w₂ f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.congr e₁ e₂ hR⟩
  have h' := h.congr e₁.symm e₂.symm fun x' y' ↦ by
    simpa using (hR (e₁.symm x') (e₂.symm y')).symm
  simpa [Function.comp_def] using h'

/-- Transporting an edge-supported coupling along an order-preserving additive monoid homomorphism
yields an edge-supported coupling of the mapped marginals. -/
theorem IsEdgeSupportedCoupling.map {L F : Type*} [AddCommMonoid L] [Preorder L]
    [FunLike F K L] [AddMonoidHomClass F K L] {R : α → β → Prop} {w₁ : α → K} {w₂ : β → K}
    {f : α → β → K} (hf : IsEdgeSupportedCoupling R w₁ w₂ f) (φ : F) (hφ : Monotone φ) :
    IsEdgeSupportedCoupling R (φ ∘ w₁) (φ ∘ w₂) (fun x y ↦ φ (f x y)) := by
  refine ⟨fun x y ↦ ?_, fun x y h ↦ ?_, fun x ↦ ?_, fun y ↦ ?_⟩
  · simpa only [map_zero] using hφ (hf.nonneg x y)
  · dsimp only
    rw [hf.eq_zero_of_not_rel h, map_zero]
  · rw [← map_sum, hf.sum_right x, Function.comp_apply]
  · rw [← map_sum, hf.sum_left y, Function.comp_apply]

end Defs

section OrderedAddMonoid

variable {α : Type u} {β : Type v} {K : Type w} [Fintype α] [Fintype β]
  [AddCommMonoid K] [Preorder K] [IsOrderedAddMonoid K]

/-- Every left marginal value of an edge-supported coupling is nonnegative. -/
theorem IsEdgeSupportedCoupling.nonneg_left {R : α → β → Prop} {w₁ : α → K} {w₂ : β → K}
    {f : α → β → K} (hf : IsEdgeSupportedCoupling R w₁ w₂ f) (x : α) : 0 ≤ w₁ x := by
  rw [← hf.sum_right x]
  exact sum_nonneg fun y _ ↦ hf.nonneg x y

/-- Every right marginal value of an edge-supported coupling is nonnegative. -/
theorem IsEdgeSupportedCoupling.nonneg_right {R : α → β → Prop} {w₁ : α → K} {w₂ : β → K}
    {f : α → β → K} (hf : IsEdgeSupportedCoupling R w₁ w₂ f) (y : β) : 0 ≤ w₂ y := by
  rw [← hf.sum_left y]
  exact sum_nonneg fun x _ ↦ hf.nonneg x y

/-- The pointwise sum of two edge-supported couplings along `R` is an edge-supported coupling of
the summed marginals. -/
theorem IsEdgeSupportedCoupling.add {R : α → β → Prop} {w₁ w₁' : α → K} {w₂ w₂' : β → K}
    {f g : α → β → K} (hf : IsEdgeSupportedCoupling R w₁ w₂ f)
    (hg : IsEdgeSupportedCoupling R w₁' w₂' g) :
    IsEdgeSupportedCoupling R (w₁ + w₁') (w₂ + w₂') (f + g) := by
  refine ⟨fun x y ↦ add_nonneg (hf.nonneg x y) (hg.nonneg x y), fun x y h ↦ ?_, fun x ↦ ?_,
    fun y ↦ ?_⟩
  · simp [hf.eq_zero_of_not_rel h, hg.eq_zero_of_not_rel h]
  · simp [sum_add_distrib, hf.sum_right x, hg.sum_right x]
  · simp [sum_add_distrib, hf.sum_left y, hg.sum_left y]

/-- **Weak Hall duality for edge-supported couplings.** Whenever every `R`-neighbor of every
element of `A` lies in `B`, any edge-supported coupling forces `∑ x ∈ A, w₁ x ≤ ∑ y ∈ B, w₂ y`. -/
theorem IsEdgeSupportedCoupling.sum_le_of_closed {R : α → β → Prop} {w₁ : α → K} {w₂ : β → K}
    {f : α → β → K} (hf : IsEdgeSupportedCoupling R w₁ w₂ f) {A : Finset α} {B : Finset β}
    (hAB : ∀ x ∈ A, ∀ y, R x y → y ∈ B) :
    ∑ x ∈ A, w₁ x ≤ ∑ y ∈ B, w₂ y := by
  calc
    ∑ x ∈ A, w₁ x = ∑ x ∈ A, ∑ y, f x y :=
      sum_congr rfl fun x _ ↦ (hf.sum_right x).symm
    _ = ∑ x ∈ A, ∑ y ∈ B, f x y := by
      refine sum_congr rfl fun x hx ↦ (sum_subset (subset_univ B) ?_).symm
      intro y _ hyB
      exact hf.eq_zero_of_not_rel fun hR ↦ hyB (hAB x hx y hR)
    _ = ∑ y ∈ B, ∑ x ∈ A, f x y := sum_comm
    _ ≤ ∑ y ∈ B, ∑ x, f x y :=
      sum_le_sum fun y _ ↦ sum_le_univ_sum_of_nonneg fun x ↦ hf.nonneg x y
    _ = ∑ y ∈ B, w₂ y := sum_congr rfl fun y _ ↦ hf.sum_left y

end OrderedAddMonoid

section Scaling

variable {α : Type u} {β : Type v} [Fintype α] [Fintype β]

/-- Scaling an edge-supported coupling by a nonnegative scalar `c` scales both marginals by `c`. -/
theorem IsEdgeSupportedCoupling.smul {S K : Type*} [Semiring S] [Preorder S]
    [AddCommMonoid K] [Preorder K] [Module S K] [PosSMulMono S K]
    {R : α → β → Prop} {w₁ : α → K} {w₂ : β → K} {f : α → β → K}
    (hf : IsEdgeSupportedCoupling R w₁ w₂ f) {c : S} (hc : 0 ≤ c) :
    IsEdgeSupportedCoupling R (c • w₁) (c • w₂) (c • f) := by
  refine ⟨fun x y ↦ smul_nonneg hc (hf.nonneg x y), fun x y h ↦ ?_, fun x ↦ ?_, fun y ↦ ?_⟩
  · simp [hf.eq_zero_of_not_rel h]
  · simp [← Finset.smul_sum, hf.sum_right x]
  · simp [← Finset.smul_sum, hf.sum_left y]

/-- Multiplying an edge-supported coupling on the left by a nonnegative element `c` multiplies both
marginals by `c`. -/
theorem IsEdgeSupportedCoupling.mul_left {K : Type w} [Semiring K] [Preorder K] [PosMulMono K]
    {R : α → β → Prop} {w₁ : α → K} {w₂ : β → K} {f : α → β → K}
    (hf : IsEdgeSupportedCoupling R w₁ w₂ f) {c : K} (hc : 0 ≤ c) :
    IsEdgeSupportedCoupling R (fun x ↦ c * w₁ x) (fun y ↦ c * w₂ y) (fun x y ↦ c * f x y) := by
  refine ⟨fun x y ↦ mul_nonneg hc (hf.nonneg x y), fun x y h ↦ ?_, fun x ↦ ?_, fun y ↦ ?_⟩
  · dsimp only
    rw [hf.eq_zero_of_not_rel h, mul_zero]
  · rw [← mul_sum, hf.sum_right x]
  · rw [← mul_sum, hf.sum_left y]

end Scaling

/-! ### Weighted Hall coupling duality with subgroup integrality -/

section WeightedHallAux

variable {α : Type u} {β : Type v} {K : Type w}

private lemma sum_sum_elim_finset [AddCommGroup K]
    (w₁ : α → K) (w₂ : β → K) (S : Finset (α ⊕ β)) :
    ∑ v ∈ S, Sum.elim (fun x ↦ -w₁ x) w₂ v =
      (∑ y ∈ S.toRight, w₂ y) - ∑ x ∈ S.toLeft, w₁ x := by
  have hS : S = S.toLeft.disjSum S.toRight := (Finset.toLeft_disjSum_toRight (u := S)).symm
  conv_lhs => rw [hS]
  rw [Finset.sum_disjSum]
  simp only [Sum.elim_inl, Sum.elim_inr, sum_neg_distrib]
  abel

/-- Directed bipartite arrow family orienting each `R`-pair `(x, y)` from `Sum.inl x` to
`Sum.inr y`, with no other arrows. -/
private def bipartiteHom (R : α → β → Prop) : (α ⊕ β) → (α ⊕ β) → Type
  | Sum.inl x, Sum.inr y => PLift (R x y)
  | _, _ => Empty

/-- Canonical arrow in `bipartiteHom R` associated with a witness `R x y`. -/
private def bipartiteArrow {R : α → β → Prop} {x : α} {y : β} (h : R x y) :
    bipartiteHom R (Sum.inl x) (Sum.inr y) :=
  PLift.up h

private instance instFintypeBipartiteHom (R : α → β → Prop) [∀ x y, Decidable (R x y)] :
    ∀ u v : α ⊕ β, Fintype (bipartiteHom R u v)
  | Sum.inl x, Sum.inr y => by
      dsimp [bipartiteHom]
      infer_instance
  | Sum.inl _, Sum.inl _ => by dsimp [bipartiteHom]; infer_instance
  | Sum.inr _, Sum.inl _ => by dsimp [bipartiteHom]; infer_instance
  | Sum.inr _, Sum.inr _ => by dsimp [bipartiteHom]; infer_instance

private lemma sum_bipartiteHom_eq [AddCommMonoid K] {R : α → β → Prop}
    [∀ x y, Decidable (R x y)] (g : Assignment (bipartiteHom R) K) (x : α) (y : β) :
    (∑ e : bipartiteHom R (Sum.inl x) (Sum.inr y), g e) =
      if h : R x y then g (bipartiteArrow h) else 0 := by
  by_cases h : R x y
  · rw [dite_eq_left h]
    have : Unique (bipartiteHom R (Sum.inl x) (Sum.inr y)) :=
      ⟨⟨bipartiteArrow h⟩, fun ⟨_⟩ ↦ rfl⟩
    exact Fintype.sum_unique _
  · rw [dite_eq_right h]
    have : IsEmpty (bipartiteHom R (Sum.inl x) (Sum.inr y)) :=
      ⟨fun e ↦ h e.down⟩
    exact Fintype.sum_empty _

end WeightedHallAux

section WeightedHall

variable {α : Type u} {β : Type v} {K : Type w} [Fintype α] [Fintype β]

private lemma excessAt_bipartiteHom_inl [AddCommGroup K] {R : α → β → Prop}
    [∀ x y, Decidable (R x y)] (g : Assignment (bipartiteHom R) K) (x : α) :
    excessAt g (Sum.inl x) = -(∑ y, if h : R x y then g (bipartiteArrow h) else 0) := by
  rw [excessAt_def]
  have hin : ∑ w : α ⊕ β, ∑ e : bipartiteHom R w (Sum.inl x), g e = 0 := by
    rw [Fintype.sum_sum_type]
    have h1 : ∀ a : α, ∑ e : bipartiteHom R (Sum.inl a) (Sum.inl x), g e = 0 := fun _ ↦
      Finset.sum_eq_zero fun e _ ↦ e.elim
    have h2 : ∀ b : β, ∑ e : bipartiteHom R (Sum.inr b) (Sum.inl x), g e = 0 := fun _ ↦
      Finset.sum_eq_zero fun e _ ↦ e.elim
    simp [h1, h2]
  have hout : ∑ w : α ⊕ β, ∑ e : bipartiteHom R (Sum.inl x) w, g e =
      ∑ y, if h : R x y then g (bipartiteArrow h) else 0 := by
    rw [Fintype.sum_sum_type]
    have hl : ∀ a : α, ∑ e : bipartiteHom R (Sum.inl x) (Sum.inl a), g e = 0 := fun _ ↦
      Finset.sum_eq_zero fun e _ ↦ e.elim
    simp only [hl, sum_const_zero, zero_add]
    exact Fintype.sum_congr _ _ fun y ↦ sum_bipartiteHom_eq g x y
  rw [hin, hout, zero_sub]

private lemma excessAt_bipartiteHom_inr [AddCommGroup K] {R : α → β → Prop}
    [∀ x y, Decidable (R x y)] (g : Assignment (bipartiteHom R) K) (y : β) :
    excessAt g (Sum.inr y) = ∑ x, if h : R x y then g (bipartiteArrow h) else 0 := by
  rw [excessAt_def]
  have hout : ∑ w : α ⊕ β, ∑ e : bipartiteHom R (Sum.inr y) w, g e = 0 := by
    rw [Fintype.sum_sum_type]
    have h1 : ∀ a : α, ∑ e : bipartiteHom R (Sum.inr y) (Sum.inl a), g e = 0 := fun _ ↦
      Finset.sum_eq_zero fun e _ ↦ e.elim
    have h2 : ∀ b : β, ∑ e : bipartiteHom R (Sum.inr y) (Sum.inr b), g e = 0 := fun _ ↦
      Finset.sum_eq_zero fun e _ ↦ e.elim
    simp [h1, h2]
  have hin : ∑ w : α ⊕ β, ∑ e : bipartiteHom R w (Sum.inr y), g e =
      ∑ x, if h : R x y then g (bipartiteArrow h) else 0 := by
    rw [Fintype.sum_sum_type]
    have hr : ∀ b : β, ∑ e : bipartiteHom R (Sum.inr b) (Sum.inr y), g e = 0 := fun _ ↦
      Finset.sum_eq_zero fun e _ ↦ e.elim
    simp only [hr, sum_const_zero, add_zero]
    exact Fintype.sum_congr _ _ fun x ↦ sum_bipartiteHom_eq g x y
  rw [hin, hout, sub_zero]

variable [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- **Weighted Hall / supply--demand coupling duality with subgroup integrality.** Over any
linearly ordered additive commutative group `K` and additive subgroup `H ≤ K`, nonnegative weights
`w₁ : α → K` and `w₂ : β → K` lying in `H` admit an `H`-valued edge-supported coupling along `R` if
and only if they have equal total mass and satisfy the weighted Hall inequality
`∑ x ∈ A, w₁ x ≤ ∑ y ∈ B, w₂ y` whenever `B` contains all `R`-neighbors of `A`. -/
theorem exists_isEdgeSupportedCoupling_mem_iff
    {R : α → β → Prop} {w₁ : α → K} {w₂ : β → K}
    (hw₁ : ∀ x, 0 ≤ w₁ x) (hw₂ : ∀ y, 0 ≤ w₂ y)
    (H : AddSubgroup K) (hw₁H : ∀ x, w₁ x ∈ H) (hw₂H : ∀ y, w₂ y ∈ H) :
    (∃ f : α → β → K, IsEdgeSupportedCoupling R w₁ w₂ f ∧ ∀ x y, f x y ∈ H) ↔
      (∑ x, w₁ x = ∑ y, w₂ y) ∧
        ∀ (A : Finset α) (B : Finset β),
          (∀ x ∈ A, ∀ y, R x y → y ∈ B) → ∑ x ∈ A, w₁ x ≤ ∑ y ∈ B, w₂ y := by
  refine ⟨fun ⟨f, hf, _⟩ ↦ ⟨hf.sum_left_eq_sum_right, fun _ _ hAB ↦ hf.sum_le_of_closed hAB⟩,
    fun ⟨hsum, hhall⟩ ↦ ?_⟩
  classical
  let M : K := ∑ x, w₁ x
  have hM_nonneg : 0 ≤ M := sum_nonneg fun x _ ↦ hw₁ x
  have hM_mem : M ∈ H := sum_mem fun x _ ↦ hw₁H x
  let cap : Assignment (bipartiteHom R) K := fun _ _ _ ↦ M
  let b : (α ⊕ β) → K := Sum.elim (fun x ↦ -w₁ x) w₂
  have hcap : 0 ≤ cap := fun _ _ _ ↦ hM_nonneg
  have hb : ∑ v, b v = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [b, Sum.elim_inl, Sum.elim_inr, sum_neg_distrib, hsum, neg_add_cancel]
  have hcapH : ∀ ⦃u v⦄ (e : bipartiteHom R u v), cap e ∈ H := fun _ _ _ ↦ hM_mem
  have hbH : ∀ v, b v ∈ H := Sum.rec (fun x ↦ H.neg_mem (hw₁H x)) hw₂H
  have hcut : ∀ S : Finset (α ⊕ β), ∑ v ∈ S, b v ≤ arrowSum cap Sᶜ S := by
    intro S
    rw [sum_sum_elim_finset]
    by_cases hcross : ∃ x ∈ S.toLeftᶜ, ∃ y ∈ S.toRight, R x y
    · obtain ⟨x₀, hx₀, y₀, hy₀, hR₀⟩ := hcross
      have hx₀' : Sum.inl x₀ ∈ Sᶜ := by
        simpa [Finset.mem_compl, Finset.mem_toLeft] using hx₀
      have hy₀' : Sum.inr y₀ ∈ S := (Finset.mem_toRight).1 hy₀
      have hcap_le : M ≤ arrowSum cap Sᶜ S :=
        apply_le_arrowSum hcap hx₀' hy₀' (bipartiteArrow hR₀)
      calc
        (∑ y ∈ S.toRight, w₂ y) - ∑ x ∈ S.toLeft, w₁ x
          ≤ ∑ y ∈ S.toRight, w₂ y := sub_le_self _ (sum_nonneg fun x _ ↦ hw₁ x)
        _ ≤ ∑ y, w₂ y := sum_le_univ_sum_of_nonneg hw₂
        _ = M := hsum.symm
        _ ≤ arrowSum cap Sᶜ S := hcap_le
    · push Not at hcross
      have hclosed : ∀ x ∈ S.toLeftᶜ, ∀ y, R x y → y ∈ S.toRightᶜ := by
        intro x hx y hR
        rw [Finset.mem_compl]
        exact fun hy ↦ hcross x hx y hy hR
      have hle := hhall S.toLeftᶜ S.toRightᶜ hclosed
      have hbal :
          (∑ x ∈ S.toLeftᶜ, w₁ x) + ∑ x ∈ S.toLeft, w₁ x =
            (∑ y ∈ S.toRightᶜ, w₂ y) + ∑ y ∈ S.toRight, w₂ y := by
        rw [sum_compl_add_sum, sum_compl_add_sum, hsum]
      have hsub_nonpos : (∑ y ∈ S.toRight, w₂ y) - ∑ x ∈ S.toLeft, w₁ x ≤ 0 := by
        have hdiff :
            (∑ y ∈ S.toRight, w₂ y) - ∑ x ∈ S.toLeft, w₁ x =
              (∑ x ∈ S.toLeftᶜ, w₁ x) - ∑ y ∈ S.toRightᶜ, w₂ y :=
          sub_eq_sub_iff_add_eq_add.2 (by rw [add_comm, hbal, add_comm])
        rw [hdiff]
        exact sub_nonpos.2 hle
      exact hsub_nonpos.trans (arrowSum_nonneg hcap Sᶜ S)
  obtain ⟨g, hgH⟩ := ExcessFlow.exists_mem_of_forall_cut_zero hcap hb hcut H hcapH hbH
  refine ⟨fun x y ↦ if h : R x y then g.val (bipartiteArrow h) else 0, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x y
    dsimp only
    split_ifs with h
    · exact g.mem_Icc.1 _ _ (bipartiteArrow h)
    · exact le_rfl
  · intro x y h
    exact dite_eq_right h
  · intro x
    have hex := g.excessAt_eq (Sum.inl x)
    rw [excessAt_bipartiteHom_inl] at hex
    simpa [b] using congrArg Neg.neg hex
  · intro y
    have hex := g.excessAt_eq (Sum.inr y)
    rw [excessAt_bipartiteHom_inr] at hex
    simpa [b] using hex
  · intro x y
    dsimp only
    split_ifs with h
    · exact hgH (bipartiteArrow h)
    · exact H.zero_mem

/-- **Weighted Hall / supply--demand coupling duality.** Nonnegative vertex weights `w₁ : α → K`
and `w₂ : β → K` over a linearly ordered additive commutative group `K` admit an edge-supported
coupling along `R` if and only if they have equal total mass and satisfy
`∑ x ∈ A, w₁ x ≤ ∑ y ∈ B, w₂ y` whenever `B` contains all `R`-neighbors of `A`. -/
theorem exists_isEdgeSupportedCoupling_iff
    {R : α → β → Prop} {w₁ : α → K} {w₂ : β → K}
    (hw₁ : ∀ x, 0 ≤ w₁ x) (hw₂ : ∀ y, 0 ≤ w₂ y) :
    (∃ f : α → β → K, IsEdgeSupportedCoupling R w₁ w₂ f) ↔
      (∑ x, w₁ x = ∑ y, w₂ y) ∧
        ∀ (A : Finset α) (B : Finset β),
          (∀ x ∈ A, ∀ y, R x y → y ∈ B) → ∑ x ∈ A, w₁ x ≤ ∑ y ∈ B, w₂ y := by
  simpa using exists_isEdgeSupportedCoupling_mem_iff (R := R) hw₁ hw₂ ⊤
    (fun _ ↦ AddSubgroup.mem_top _) (fun _ ↦ AddSubgroup.mem_top _)

/-- Infeasibility of an edge-supported coupling is certified either by unequal total mass or by a
pair `(A, B)` closed under `R` with `∑ y ∈ B, w₂ y < ∑ x ∈ A, w₁ x`. -/
theorem not_exists_isEdgeSupportedCoupling_iff
    {R : α → β → Prop} {w₁ : α → K} {w₂ : β → K}
    (hw₁ : ∀ x, 0 ≤ w₁ x) (hw₂ : ∀ y, 0 ≤ w₂ y) :
    ¬ (∃ f : α → β → K, IsEdgeSupportedCoupling R w₁ w₂ f) ↔
      (∑ x, w₁ x ≠ ∑ y, w₂ y) ∨
        ∃ (A : Finset α) (B : Finset β),
          (∀ x ∈ A, ∀ y, R x y → y ∈ B) ∧ ∑ y ∈ B, w₂ y < ∑ x ∈ A, w₁ x := by
  rw [exists_isEdgeSupportedCoupling_iff hw₁ hw₂, not_and_or]
  push Not
  rfl

end WeightedHall

/-! ### Non-vacuity and non-tautology witness -/

section Witness

/-- Non-vacuity and non-tautology witness on the nontrivial carrier `Fin 2` over `ℤ`: for the
inequality relation `(· ≠ ·)` and unit weights, the off-diagonal indicator is an edge-supported
coupling whereas the zero function is not. -/
theorem exists_nontrivial_isEdgeSupportedCoupling_and_not :
    ∃ (α : Type) (_ : Fintype α) (_ : Nontrivial α) (R : α → α → Prop)
      (w₁ w₂ : α → ℤ) (f g : α → α → ℤ),
      IsEdgeSupportedCoupling R w₁ w₂ f ∧ ¬ IsEdgeSupportedCoupling R w₁ w₂ g := by
  refine ⟨Fin 2, inferInstance, inferInstance, (· ≠ ·), fun _ ↦ 1, fun _ ↦ 1,
    fun x y ↦ if x ≠ y then 1 else 0, 0, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x y
    dsimp only
    split_ifs <;> norm_num
  · intro x y h
    simp [h]
  · intro x
    fin_cases x <;> decide
  · intro y
    fin_cases y <;> decide
  · intro h
    have h0 := h.sum_right 0
    norm_num at h0

end Witness

end TauCeti

/-! ### Equal-marginal couplings on finite simple graphs -/

namespace SimpleGraph

open Finset

universe u w

section Coupling

variable {V : Type u} {K : Type w} [Fintype V]
  [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- **Subgroup-valued equal-marginal coupling duality on a finite simple graph.** Nonnegative
vertex weights `w : V → K` lying in an additive subgroup `H ≤ K` admit an `H`-valued
edge-supported coupling along `G.Adj` with both marginals equal to `w` if and only if
`∑ x ∈ A, w x ≤ ∑ y ∈ B, w y` whenever `B` contains all `G`-neighbors of `A`. -/
theorem exists_isEdgeSupportedCoupling_mem_iff (G : SimpleGraph V) {w : V → K}
    (hw : ∀ v, 0 ≤ w v) (H : AddSubgroup K) (hwH : ∀ v, w v ∈ H) :
    (∃ f : V → V → K, TauCeti.IsEdgeSupportedCoupling G.Adj w w f ∧ ∀ x y, f x y ∈ H) ↔
      ∀ (A B : Finset V),
        (∀ x ∈ A, ∀ y, G.Adj x y → y ∈ B) → ∑ x ∈ A, w x ≤ ∑ y ∈ B, w y := by
  simpa using TauCeti.exists_isEdgeSupportedCoupling_mem_iff (R := G.Adj) hw hw H hwH hwH

/-- **Equal-marginal coupling duality on a finite simple graph.** Nonnegative vertex weights
`w : V → K` admit an edge-supported coupling along `G.Adj` with both marginals equal to `w` if and
only if `∑ x ∈ A, w x ≤ ∑ y ∈ B, w y` whenever `B` contains all `G`-neighbors of `A`. -/
theorem exists_isEdgeSupportedCoupling_iff (G : SimpleGraph V) {w : V → K}
    (hw : ∀ v, 0 ≤ w v) :
    (∃ f : V → V → K, TauCeti.IsEdgeSupportedCoupling G.Adj w w f) ↔
      ∀ (A B : Finset V),
        (∀ x ∈ A, ∀ y, G.Adj x y → y ∈ B) → ∑ x ∈ A, w x ≤ ∑ y ∈ B, w y := by
  simpa using TauCeti.exists_isEdgeSupportedCoupling_iff (R := G.Adj) hw hw

/-- Infeasibility of an equal-marginal edge-supported coupling on `G` is witnessed by a closed pair
`(A, B)` with `∑ y ∈ B, w y < ∑ x ∈ A, w x`. -/
theorem not_exists_isEdgeSupportedCoupling_iff (G : SimpleGraph V) {w : V → K}
    (hw : ∀ v, 0 ≤ w v) :
    ¬ (∃ f : V → V → K, TauCeti.IsEdgeSupportedCoupling G.Adj w w f) ↔
      ∃ (A B : Finset V),
        (∀ x ∈ A, ∀ y, G.Adj x y → y ∈ B) ∧ ∑ y ∈ B, w y < ∑ x ∈ A, w x := by
  rw [exists_isEdgeSupportedCoupling_iff G hw]
  push Not
  rfl

/-- Neighborhood-finset formulation of equal-marginal coupling duality on a finite simple graph:
`w` admits an edge-supported coupling along `G.Adj` if and only if every `A : Finset V` has weight
at most the weight of its `G`-neighborhood `A.biUnion (fun x ↦ G.neighborFinset x)`. -/
theorem exists_isEdgeSupportedCoupling_iff_forall_biUnion_neighborFinset
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → K} (hw : ∀ v, 0 ≤ w v) :
    (∃ f : V → V → K, TauCeti.IsEdgeSupportedCoupling G.Adj w w f) ↔
      ∀ A : Finset V, ∑ x ∈ A, w x ≤ ∑ y ∈ A.biUnion (fun x ↦ G.neighborFinset x), w y := by
  rw [exists_isEdgeSupportedCoupling_iff G hw]
  refine ⟨fun h A ↦ h A _ fun x hx y hxy ↦ ?_, fun h A B hAB ↦ ?_⟩
  · exact mem_biUnion.2 ⟨x, hx, (G.mem_neighborFinset x y).2 hxy⟩
  · refine (h A).trans (sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ ↦ hw y)
    intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_biUnion.1 hy
    exact hAB x hx y ((G.mem_neighborFinset x y).1 hxy)

end Coupling

/-! ### Nontrivial positive and negative graph witnesses -/

section Witnesses

/-- Positive witness on the nontrivial complete graph `⊤ : SimpleGraph (Fin 2)` with constant
weight `1 : Fin 2 → ℤ`: the off-diagonal indicator is a `ℤ`-valued edge-supported coupling. -/
theorem exists_isEdgeSupportedCoupling_top_fin_two :
    ∃ f : Fin 2 → Fin 2 → ℤ,
      TauCeti.IsEdgeSupportedCoupling (⊤ : SimpleGraph (Fin 2)).Adj (fun _ ↦ 1) (fun _ ↦ 1) f := by
  refine ⟨fun x y ↦ if x ≠ y then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro x y
    dsimp only
    split_ifs <;> norm_num
  · intro x y h
    simp [top_adj] at h
    simp [h]
  · intro x
    fin_cases x <;> decide
  · intro y
    fin_cases y <;> decide

/-- The 3-vertex path graph `0 — 1 — 2` on `Fin 3`, used as a minimal obstruction witness for
equal-marginal edge-supported couplings. -/
private def pathFinThree : SimpleGraph (Fin 3) where
  Adj x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩

/-- Negative witness on the 3-vertex path graph `0 — 1 — 2` on `Fin 3` with constant weight
`1 : Fin 3 → ℤ`: the endpoint set `A = {0, 2}` has weight `2` while its neighborhood `B = {1}` has
weight `1`, ruling out any edge-supported coupling. -/
theorem not_exists_isEdgeSupportedCoupling_path_fin_three :
    ∃ (G : SimpleGraph (Fin 3)),
      ¬ ∃ f : Fin 3 → Fin 3 → ℤ,
        TauCeti.IsEdgeSupportedCoupling G.Adj (fun _ ↦ 1) (fun _ ↦ 1) f := by
  refine ⟨pathFinThree, fun ⟨f, hf⟩ ↦ ?_⟩
  have hclosed : ∀ x ∈ ({0, 2} : Finset (Fin 3)), ∀ y : Fin 3,
      pathFinThree.Adj x y → y ∈ ({1} : Finset (Fin 3)) := by
    intro x hx y hxy
    simp only [mem_insert, mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;>
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact h2 | exact absurd h1 (by decide)
  have hle := hf.sum_le_of_closed hclosed
  norm_num at hle

end Witnesses

end SimpleGraph
