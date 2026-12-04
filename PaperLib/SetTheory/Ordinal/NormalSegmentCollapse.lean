/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.CumulativeHierarchy.MostowskiCollapse
public import PaperLib.SetTheory.InnerModel.MostowskiCollapse
public import PaperLib.SetTheory.Ordinal.NormalSegment

import PaperLib.SetTheory.InnerModel.MostowskiRigidity
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.IsNormal
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.RelIso.Set
import Mathlib.Order.SuccPred.Limit
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.SetTheory.ZFC.Ordinal

/-!
# Normal Ordinal Segment Collapses and Fixed-Point Limit Closure

This module develops Mostowski collapses and fixed-point limit closure for normal functions on
initial ordinal segments (`Ordinal.IsNormalOn`, `Ordinal.segExtend`, `Ordinal.segDeriv`,
`Ordinal.segEnum`, `Ordinal.segInter`), unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Normal segment range collapses**: for any `Ordinal.IsNormalOn κ f` (on `Set.Iio δ` with
   `δ ≤ κ` and `1 < δ → f 0 < f 1`, unconditionally via `Ordinal.segExtend κ f`, and on
   `Set.Ico 1 δ` for `ω ≤ δ`), collapsing the image under `<` recovers the von Neumann ordinal
   `δ.toZFSet`, with `f⁻¹` acting as the order-collapse isomorphism (`isNormalOnIioRelIsoImage`,
   `isNormalOn_range_mostowskiCollapse_eq_segment`, `isNormalOn_segVal_mostowskiCollapse_eq_ord`,
   `isNormalOn_segEnum_mostowskiCollapse_eq_ord`).
2. **Fixed-point limit closure and derivative collapses**: bounded-supremum and strictly ascending
   supremum closure of fixed points (`isNormalOn_fixedPoint_limitClosure`,
   `isNormalOn_fixedPoint_iSup_of_strictMono`), orbit convergence
   (`isNormalOn_fixedPoint_iterate_limit`), Mostowski collapse of derivative value sets
   (`isNormalOn_segDeriv_mostowskiCollapse_eq_ord`), and common-value intersections
   (`isNormalOn_segInter_fixedPoint_limitClosure`).

## Main definitions

* `PaperLib.SetTheory.Ordinal.isNormalOnIioRelIsoImage`: order-collapse isomorphism `f⁻¹` from
  `(f '' Set.Iio δ, <)` onto `(Set.Iio δ, <)` for `Ordinal.IsNormalOn κ f`.

## Main results

* `PaperLib.SetTheory.Ordinal.strictMonoOn_Iio_of_isNormalOn`,
  `PaperLib.SetTheory.Ordinal.isNormalOnIioRelIsoImage_symm_apply`,
  `PaperLib.SetTheory.Ordinal.isNormalOnIioRelIsoImage_apply`,
  `PaperLib.SetTheory.Ordinal.isNormalOn_range_mostowskiCollapse_eq_segment`,
  `PaperLib.SetTheory.Ordinal.isNormalOn_range_mostowskiCollapse_inv_apply`,
  `PaperLib.SetTheory.Ordinal.isNormalOn_segExtend_range_mostowskiCollapse_eq_segment`,
  `PaperLib.SetTheory.Ordinal.isNormalOn_Ico_range_mostowskiCollapse_eq_sub`,
  `PaperLib.SetTheory.Ordinal.isNormalOn_Ico_range_mostowskiCollapse_eq_segment`,
  `PaperLib.SetTheory.Ordinal.isNormalOn_segVal_mostowskiCollapse_eq_ord`,
  `PaperLib.SetTheory.Ordinal.isNormalOn_segEnum_mostowskiCollapse_eq_ord`.
* `PaperLib.SetTheory.Ordinal.isNormalOn_fixedPoint_limitClosure`,
  `PaperLib.SetTheory.Ordinal.isNormalOn_fixedPoint_iSup_of_strictMono`,
  `PaperLib.SetTheory.Ordinal.isNormalOn_fixedPoint_iterate_limit`,
  `PaperLib.SetTheory.Ordinal.isNormalOn_segDeriv_mostowskiCollapse_eq_ord`,
  `PaperLib.SetTheory.Ordinal.isNormalOn_segInter_fixedPoint_limitClosure`.

## References

* T. Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag, Berlin, 2003, Chapters 2 and 8,
  ISBN 978-3-540-44085-7.
* A. Kanamori, *The Higher Infinite*, 2nd ed., Springer Monographs in Mathematics,
  Springer-Verlag, Berlin, 2003, Section 0, ISBN 978-3-540-88866-6.

## Tags

ordinal, normal function, closed unbounded set, fixed point, Mostowski collapse, regular cardinal
-/

public section

universe u v

open Cardinal Order Set Ordinal PaperLib.SetTheory.InnerModel

namespace PaperLib.SetTheory.Ordinal

private lemma mostowskiImage_subrel_congr {S₁ S₂ : Set Ordinal.{u}} (h : S₁ = S₂) :
    ZFSet.mostowskiImage.{u} (Subrel ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop) (· ∈ S₁)) =
      ZFSet.mostowskiImage.{u} (Subrel ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop) (· ∈ S₂)) := by
  subst h
  rfl

private lemma omega0_le_ord_of_aleph0_le' {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) : ω ≤ c.ord := by
  rw [← Cardinal.ord_aleph0]
  exact Cardinal.ord_le_ord.mpr hc

/-! ### Section 1: Normal Segment Order-Isomorphisms and Mostowski Collapse -/

section NormalSegmentCollapse

/-- A normal function `f` on `[1, κ)` with `1 < δ → f 0 < f 1` is strictly monotone on
`Set.Iio δ` for every `δ ≤ κ`. -/
theorem strictMonoOn_Iio_of_isNormalOn {κ δ : Ordinal.{u}} {f : Ordinal.{u} → Ordinal.{u}}
    (hf : Ordinal.IsNormalOn κ f) (hδ : δ ≤ κ) (h0 : 1 < δ → f 0 < f 1) :
    StrictMonoOn f (Set.Iio δ) := by
  intro x hx y hy hxy
  have hy1 : 1 ≤ y := one_le_iff_pos.2 ((bot_le (a := x)).trans_lt hxy)
  have h1δ : 1 < δ := hy1.trans_lt hy
  rcases eq_or_ne x 0 with rfl | hx0
  · have hyκ : y < κ := hy.trans_le hδ
    exact (h0 h1δ).trans_le (hf.monotoneOn le_rfl hy1 hyκ)
  · have hx1 : 1 ≤ x := one_le_iff_ne_zero.2 hx0
    exact hf.strictMonoOn hx1 hxy (hy.trans_le hδ)

/-- Order-collapse isomorphism `f⁻¹` from `(f '' Set.Iio δ, <)` onto `(Set.Iio δ, <)` for any
`Ordinal.IsNormalOn κ f` with `δ ≤ κ` and `1 < δ → f 0 < f 1`. -/
@[expose] noncomputable def isNormalOnIioRelIsoImage {κ δ : Ordinal.{u}}
    {f : Ordinal.{u} → Ordinal.{u}} (hf : Ordinal.IsNormalOn κ f) (hδ : δ ≤ κ)
    (h0 : 1 < δ → f 0 < f 1) :
    Subrel ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop) (· ∈ f '' Set.Iio δ) ≃r
      Subrel ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop) (· ∈ Set.Iio δ) where
  toFun y := ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
  invFun x := ⟨f x.1, x.1, x.2, rfl⟩
  left_inv y := Subtype.ext (Classical.choose_spec y.2).2
  right_inv x := by
    have hsm := strictMonoOn_Iio_of_isNormalOn hf hδ h0
    have hspec := Classical.choose_spec (⟨x.1, x.2, rfl⟩ : f x.1 ∈ f '' Set.Iio δ)
    exact Subtype.ext (hsm.injOn hspec.1 x.2 hspec.2)
  map_rel_iff' {y₁ y₂} := by
    have hsm := strictMonoOn_Iio_of_isNormalOn hf hδ h0
    have hs₁ := Classical.choose_spec y₁.2
    have hs₂ := Classical.choose_spec y₂.2
    change (Classical.choose y₁.2 < Classical.choose y₂.2) ↔ y₁.1 < y₂.1
    conv_rhs => rw [← hs₁.2, ← hs₂.2]
    exact (hsm.lt_iff_lt hs₁.1 hs₂.1).symm

/-- The inverse of `isNormalOnIioRelIsoImage` evaluates `f` on `x : Set.Iio δ`. -/
@[simp]
theorem isNormalOnIioRelIsoImage_symm_apply {κ δ : Ordinal.{u}}
    {f : Ordinal.{u} → Ordinal.{u}} (hf : Ordinal.IsNormalOn κ f) (hδ : δ ≤ κ)
    (h0 : 1 < δ → f 0 < f 1) (x : Set.Iio δ) :
    ((isNormalOnIioRelIsoImage hf hδ h0).symm x).1 = f x.1 :=
  rfl

/-- Applying `isNormalOnIioRelIsoImage` to `⟨f x, _⟩` recovers `x`. -/
@[simp]
theorem isNormalOnIioRelIsoImage_apply {κ δ : Ordinal.{u}}
    {f : Ordinal.{u} → Ordinal.{u}} (hf : Ordinal.IsNormalOn κ f) (hδ : δ ≤ κ)
    (h0 : 1 < δ → f 0 < f 1) {x : Ordinal.{u}} (hx : x < δ) :
    isNormalOnIioRelIsoImage hf hδ h0 ⟨f x, x, hx, rfl⟩ = ⟨x, hx⟩ :=
  (isNormalOnIioRelIsoImage hf hδ h0).apply_symm_apply ⟨x, hx⟩

/-- Mostowski collapsing the range `(f '' Set.Iio δ, <)` of any `Ordinal.IsNormalOn κ f` (with
`δ ≤ κ` and `1 < δ → f 0 < f 1`) recovers the exact von Neumann segment `δ.toZFSet` and maps
each `f x` to `x.toZFSet`. -/
theorem isNormalOn_range_mostowskiCollapse_eq_segment {κ δ : Ordinal.{u}}
    {f : Ordinal.{u} → Ordinal.{u}} (hf : Ordinal.IsNormalOn κ f) (hδ : δ ≤ κ)
    (h0 : 1 < δ → f 0 < f 1) :
    ZFSet.mostowskiCollapseSet.{u, u + 1}
        (Subrel ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop) (· ∈ f '' Set.Iio δ)) =
      δ.toZFSet ∧
    ZFSet.mostowskiImage.{u}
        (Subrel ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop) (· ∈ f '' Set.Iio δ)) =
      (δ.toZFSet : ZFClass.{u}) ∧
    ∀ x (hx : x < δ),
      ZFSet.mostowskiCollapse.{u, u + 1}
        (Subrel ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop) (· ∈ f '' Set.Iio δ))
        ⟨f x, x, hx, rfl⟩ = x.toZFSet := by
  have : Small.{u} (f '' Set.Iio δ) :=
    small_of_injective (isNormalOnIioRelIsoImage hf hδ h0).injective
  obtain ⟨hset, him, hval⟩ := mostowskiCollapse_of_relIso_Iio
    (isNormalOnIioRelIsoImage hf hδ h0)
  refine ⟨hset, him, fun x hx ↦ ?_⟩
  rw [hval ⟨f x, x, hx, rfl⟩, isNormalOnIioRelIsoImage_apply hf hδ h0 hx]

/-- Explicit `f⁻¹` collapse formula for any `y : f '' Set.Iio δ`. -/
theorem isNormalOn_range_mostowskiCollapse_inv_apply {κ δ : Ordinal.{u}}
    {f : Ordinal.{u} → Ordinal.{u}} (hf : Ordinal.IsNormalOn κ f) (hδ : δ ≤ κ)
    (h0 : 1 < δ → f 0 < f 1) (y : f '' Set.Iio δ) :
    ZFSet.mostowskiCollapse.{u, u + 1}
        (Subrel ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop) (· ∈ f '' Set.Iio δ)) y =
      ((isNormalOnIioRelIsoImage hf hδ h0 y).1).toZFSet := by
  have : Small.{u} (f '' Set.Iio δ) :=
    small_of_injective (isNormalOnIioRelIsoImage hf hδ h0).injective
  exact (mostowskiCollapse_of_relIso_Iio (isNormalOnIioRelIsoImage hf hδ h0)).2.2 y

private lemma isNormalOn_segExtend {κ : Ordinal.{u}} {f : Ordinal.{u} → Ordinal.{u}}
    (hf : Ordinal.IsNormalOn κ f) : Ordinal.IsNormalOn κ (Ordinal.segExtend κ f) where
  mapsTo _ hx₁ hxκ := by
    rw [Ordinal.segExtend_of_Ico hx₁ hxκ]
    exact hf.mapsTo hx₁ hxκ
  strictMonoOn _ _ hx₁ hxy hyκ := by
    rw [Ordinal.segExtend_of_Ico hx₁ (hxy.trans hyκ),
      Ordinal.segExtend_of_Ico (hx₁.trans hxy.le) hyκ]
    exact hf.strictMonoOn hx₁ hxy hyκ
  limit_eq x hx₁ hxκ hlim := by
    rw [Ordinal.segExtend_of_Ico hx₁ hxκ, hf.limit_eq hx₁ hxκ hlim]
    refine congrArg iSup (funext fun y ↦ ?_)
    exact (Ordinal.segExtend_of_Ico y.2.1 (y.2.2.trans hxκ)).symm

/-- Without any hypothesis on `f 0`, collapsing `(Ordinal.segExtend κ f '' Set.Iio δ, <)` for
`δ ≤ κ` recovers `δ.toZFSet` and sends `segExtend κ f x` to `x.toZFSet`. -/
theorem isNormalOn_segExtend_range_mostowskiCollapse_eq_segment {κ δ : Ordinal.{u}}
    {f : Ordinal.{u} → Ordinal.{u}} (hf : Ordinal.IsNormalOn κ f) (hδ : δ ≤ κ) :
    ZFSet.mostowskiCollapseSet.{u, u + 1}
        (Subrel ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop)
          (· ∈ Ordinal.segExtend κ f '' Set.Iio δ)) =
      δ.toZFSet ∧
    ∀ x (hx : x < δ),
      ZFSet.mostowskiCollapse.{u, u + 1}
        (Subrel ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop)
          (· ∈ Ordinal.segExtend κ f '' Set.Iio δ))
        ⟨Ordinal.segExtend κ f x, x, hx, rfl⟩ = x.toZFSet := by
  have h0 : 1 < δ → Ordinal.segExtend κ f 0 < Ordinal.segExtend κ f 1 := fun h1δ ↦ by
    rw [Ordinal.segExtend_zero, Ordinal.segExtend_of_Ico le_rfl (h1δ.trans_le hδ)]
    exact zero_lt_one.trans_le (hf.one_le le_rfl (h1δ.trans_le hδ))
  obtain ⟨hset, -, hval⟩ :=
    isNormalOn_range_mostowskiCollapse_eq_segment (isNormalOn_segExtend hf) hδ h0
  exact ⟨hset, hval⟩

/-- Without any hypothesis on `f 0`, collapsing `(f '' Set.Ico 1 δ, <)` for `1 ≤ δ ≤ κ` recovers
the von Neumann ordinal `(δ - 1).toZFSet`. -/
theorem isNormalOn_Ico_range_mostowskiCollapse_eq_sub {κ δ : Ordinal.{u}}
    {f : Ordinal.{u} → Ordinal.{u}} (hf : Ordinal.IsNormalOn κ f) (h1δ : 1 ≤ δ) (hδ : δ ≤ κ) :
    ZFSet.mostowskiCollapseSet.{u, u + 1}
        (Subrel ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop) (· ∈ f '' Set.Ico 1 δ)) =
      (δ - 1).toZFSet := by
  have heq : (1 : Ordinal.{u}) + (δ - 1) = δ := Ordinal.add_sub_cancel_of_le h1δ
  let g : Ordinal.{u} → Ordinal.{u} := fun x ↦ f (1 + x)
  have hsm : StrictMonoOn g (Set.Iio (δ - 1)) := by
    intro x _ y hy hxy
    have hx1 : 1 ≤ 1 + x := le_self_add
    have hy_lt : 1 + y < δ := ((add_lt_add_iff_left 1).mpr hy).trans_eq heq
    exact hf.strictMonoOn hx1 ((add_lt_add_iff_left 1).mpr hxy) (hy_lt.trans_le hδ)
  have himg : g '' Set.Iio (δ - 1) = f '' Set.Ico 1 δ := by
    ext y
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_Ico, g]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨1 + x, ⟨le_self_add, ((add_lt_add_iff_left 1).mpr hx).trans_eq heq⟩, rfl⟩
    · rintro ⟨z, ⟨hz1, hzδ⟩, rfl⟩
      refine ⟨z - 1, ?_, by rw [Ordinal.add_sub_cancel_of_le hz1]⟩
      rw [← add_lt_add_iff_left 1, Ordinal.add_sub_cancel_of_le hz1, heq]
      exact hzδ
  let e₀ : Subrel ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop) (· ∈ f '' Set.Ico 1 δ) ≃r
      Subrel ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop) (· ∈ g '' Set.Iio (δ - 1)) :=
    { toFun := fun y ↦ ⟨y.1, himg.symm ▸ y.2⟩
      invFun := fun y ↦ ⟨y.1, himg ▸ y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  let e₁ : Subrel ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop) (· ∈ g '' Set.Iio (δ - 1)) ≃r
      Subrel ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop) (· ∈ Set.Iio (δ - 1)) :=
    { toFun := fun y ↦ ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
      invFun := fun x ↦ ⟨g x.1, x.1, x.2, rfl⟩
      left_inv := fun y ↦ Subtype.ext (Classical.choose_spec y.2).2
      right_inv := fun x ↦ by
        have hspec := Classical.choose_spec (⟨x.1, x.2, rfl⟩ : g x.1 ∈ g '' Set.Iio (δ - 1))
        exact Subtype.ext (hsm.injOn hspec.1 x.2 hspec.2)
      map_rel_iff' := fun {y₁ y₂} ↦ by
        have hs₁ := Classical.choose_spec y₁.2
        have hs₂ := Classical.choose_spec y₂.2
        change (Classical.choose y₁.2 < Classical.choose y₂.2) ↔ y₁.1 < y₂.1
        conv_rhs => rw [← hs₁.2, ← hs₂.2]
        exact (hsm.lt_iff_lt hs₁.1 hs₂.1).symm }
  let e := e₀.trans e₁
  have : Small.{u} (f '' Set.Ico 1 δ) := small_of_injective e.injective
  exact (mostowskiCollapse_of_relIso_Iio e).1

/-- For `ω ≤ δ ≤ κ`, collapsing `(f '' Set.Ico 1 δ, <)` recovers `δ.toZFSet` without any
assumption on `f 0`. -/
theorem isNormalOn_Ico_range_mostowskiCollapse_eq_segment {κ δ : Ordinal.{u}}
    {f : Ordinal.{u} → Ordinal.{u}} (hf : Ordinal.IsNormalOn κ f) (hω : ω ≤ δ) (hδ : δ ≤ κ) :
    ZFSet.mostowskiCollapseSet.{u, u + 1}
        (Subrel ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop) (· ∈ f '' Set.Ico 1 δ)) =
      δ.toZFSet := by
  have h1ω : (1 : Ordinal.{u}) < ω := one_lt_omega0
  have h1δ : 1 ≤ δ := h1ω.le.trans hω
  have hadd : (1 : Ordinal.{u}) + δ = δ := by
    calc (1 : Ordinal.{u}) + δ
        = 1 + (ω + (δ - ω)) := by rw [Ordinal.add_sub_cancel_of_le hω]
      _ = (1 + ω) + (δ - ω) := (add_assoc 1 ω (δ - ω)).symm
      _ = ω + (δ - ω) := by rw [Ordinal.add_omega0 h1ω]
      _ = δ := Ordinal.add_sub_cancel_of_le hω
  have hsub : δ - 1 = δ := by
    conv_lhs => rw [← hadd]
    exact Ordinal.add_sub_cancel 1 δ
  rw [isNormalOn_Ico_range_mostowskiCollapse_eq_sub hf h1δ hδ, hsub]

/-- Collapsing the full segment value set `(Ordinal.segVal κ f, <)` for `ω ≤ κ` recovers
`(κ.toZFSet : ZFClass)` and its image `f '' Set.Ico 1 κ` collapses to `κ.toZFSet`. -/
theorem isNormalOn_segVal_mostowskiCollapse_eq_ord {κ : Ordinal.{u}}
    {f : Ordinal.{u} → Ordinal.{u}} (hf : Ordinal.IsNormalOn κ f) (hω : ω ≤ κ) :
    ZFSet.mostowskiImage.{u}
        (Subrel ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop) (· ∈ Ordinal.segVal κ f)) =
      (κ.toZFSet : ZFClass.{u}) ∧
    ZFSet.mostowskiCollapseSet.{u, u + 1}
        (Subrel ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop) (· ∈ f '' Set.Ico 1 κ)) =
      κ.toZFSet := by
  have hset := isNormalOn_Ico_range_mostowskiCollapse_eq_segment hf hω le_rfl
  refine ⟨?_, hset⟩
  rw [mostowskiImage_subrel_congr (Ordinal.segVal_def κ f),
    ← ZFSet.coe_mostowskiCollapseSet_eq_mostowskiImage, hset]

/-- Collapsing any closed unbounded set `S ⊆ Set.Ico 1 c.ord` (with `c` regular) recovers
`(c.ord.toZFSet : ZFClass)` via `Ordinal.isNormalOn_segEnum`. -/
theorem isNormalOn_segEnum_mostowskiCollapse_eq_ord {c : Cardinal.{u}} (hc : c.IsRegular)
    {S : Set Ordinal.{u}} (hsub : S ⊆ Set.Ico 1 c.ord)
    (hcof : ∀ b < c.ord, ∃ y ∈ S, b ≤ y)
    (hclosed : ∀ t ⊆ S, t.Nonempty → (∃ b < c.ord, ∀ y ∈ t, y ≤ b) → sSup t ∈ S) :
    ZFSet.mostowskiImage.{u}
        (Subrel ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop) (· ∈ S)) =
      (c.ord.toZFSet : ZFClass.{u}) := by
  obtain ⟨hnorm, hval⟩ := Ordinal.isNormalOn_segEnum hc S hsub hcof hclosed
  rw [mostowskiImage_subrel_congr hval.symm]
  exact (isNormalOn_segVal_mostowskiCollapse_eq_ord hnorm
    (omega0_le_ord_of_aleph0_le' hc.aleph0_le)).1

end NormalSegmentCollapse

/-! ### Section 2: Fixed-Point Limit Closure and Derivative Collapses -/

section FixedPointLimitClosure

/-- **Limit fixed-point closure**: for any `Ordinal.IsNormalOn κ f`, the set of fixed points of
`f` in `[1, κ)` is closed under suprema of nonempty `< κ`-bounded subsets. -/
theorem isNormalOn_fixedPoint_limitClosure {κ : Ordinal.{u}} {f : Ordinal.{u} → Ordinal.{u}}
    (hf : Ordinal.IsNormalOn κ f) {t : Set Ordinal.{u}}
    (ht_fp : ∀ y ∈ t, 1 ≤ y ∧ y < κ ∧ f y = y) (ht_ne : t.Nonempty)
    {b : Ordinal.{u}} (hb : b < κ) (hbd : ∀ y ∈ t, y ≤ b) :
    1 ≤ sSup t ∧ sSup t < κ ∧ f (sSup t) = sSup t := by
  have hbdd : BddAbove t := ⟨b, hbd⟩
  rcases ht_ne with ⟨y₀, hy₀⟩
  have hne' : t.Nonempty := ⟨y₀, hy₀⟩
  have hs1 : 1 ≤ sSup t := (ht_fp y₀ hy₀).1.trans (le_csSup hbdd hy₀)
  have hsκ : sSup t < κ := (csSup_le hne' hbd).trans_lt hb
  refine ⟨hs1, hsκ, le_antisymm ?_ (hf.le_apply hs1 hsκ)⟩
  by_cases hmem : sSup t ∈ t
  · exact (ht_fp (sSup t) hmem).2.2.le
  · rcases Ordinal.zero_or_succ_or_isSuccLimit (sSup t) with hs0 | ⟨w, hw⟩ | hlim
    · exact absurd hs1 (by simp [hs0])
    · have hwlt : w < sSup t := hw ▸ Order.lt_succ w
      obtain ⟨y, hy, hwy⟩ := (lt_csSup_iff hbdd hne').mp hwlt
      have hys : y = sSup t := le_antisymm (le_csSup hbdd hy) (hw ▸ Order.succ_le_of_lt hwy)
      exact (hmem (hys ▸ hy)).elim
    · rw [hf.limit_eq hs1 hsκ hlim]
      refine Ordinal.iSup_le fun z ↦ ?_
      obtain ⟨y, hy, hzy⟩ := (lt_csSup_iff hbdd hne').mp z.2.2
      have hfy := (ht_fp y hy).2
      have hlt : f z.1 < f y := hf.strictMonoOn z.2.1 hzy hfy.1
      rw [hfy.2] at hlt
      exact hlt.le.trans (le_csSup hbdd hy)

/-- Fixed points of `f` in `[1, κ)` are closed under strictly ascending `< κ`-bounded suprema. -/
theorem isNormalOn_fixedPoint_iSup_of_strictMono {κ : Ordinal.{u}}
    {f : Ordinal.{u} → Ordinal.{u}} (hf : Ordinal.IsNormalOn κ f) {ι : Type*} [Small.{u} ι]
    [Nonempty ι] [LinearOrder ι] [NoMaxOrder ι] {g : ι → Ordinal.{u}} (hg : StrictMono g)
    (hg1 : ∀ ν, 1 ≤ g ν) (hxκ : ⨆ ν, g ν < κ) (hfp : ∀ ν, f (g ν) = g ν) :
    f (⨆ ν, g ν) = ⨆ ν, g ν := by
  have hsup := (hf.apply_iSup_of_isSuccLimit hg hg1 hxκ).1
  simpa [hfp] using hsup

/-- Any `< κ`-bounded orbit `n ↦ f^[n] a` starting at `a ∈ [1, κ)` converges to a fixed point
of `f` in `[1, κ)`. -/
theorem isNormalOn_fixedPoint_iterate_limit {κ : Ordinal.{u}} {f : Ordinal.{u} → Ordinal.{u}}
    (hf : Ordinal.IsNormalOn κ f) {a : Ordinal.{u}} (ha1 : 1 ≤ a) (haκ : a < κ)
    (hlim : ⨆ n : ℕ, f^[n] a < κ) :
    1 ≤ ⨆ n : ℕ, f^[n] a ∧ f (⨆ n : ℕ, f^[n] a) = ⨆ n : ℕ, f^[n] a := by
  have hico : ∀ n : ℕ, 1 ≤ f^[n] a ∧ f^[n] a < κ := fun n ↦ by
    induction n with
    | zero => exact ⟨ha1, haκ⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hf.mapsTo ih.1 ih.2
  have hstep : ∀ n : ℕ, f^[n] a ≤ f^[n + 1] a := fun n ↦ by
    rw [Function.iterate_succ_apply']
    exact hf.le_apply (hico n).1 (hico n).2
  have hmono : Monotone (fun n : ℕ ↦ f^[n] a) := monotone_nat_of_le_succ hstep
  have hge1 : 1 ≤ ⨆ n : ℕ, f^[n] a := ha1.trans (Ordinal.le_iSup (fun n : ℕ ↦ f^[n] a) 0)
  refine ⟨hge1, ?_⟩
  by_cases hst : ∃ n : ℕ, f^[n + 1] a = f^[n] a
  · obtain ⟨n₀, hn₀⟩ := hst
    have hconst : ∀ m : ℕ, n₀ ≤ m → f^[m] a = f^[n₀] a := by
      intro m hm
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [← add_assoc, Function.iterate_succ_apply' f (n₀ + d) a,
          ih (Nat.le_add_right n₀ d), ← Function.iterate_succ_apply' f n₀ a, hn₀]
    have hsup : ⨆ n : ℕ, f^[n] a = f^[n₀] a := by
      refine le_antisymm (Ordinal.iSup_le fun m ↦ ?_) (Ordinal.le_iSup (fun n : ℕ ↦ f^[n] a) n₀)
      rcases le_total m n₀ with hm | hm
      · exact hmono hm
      · rw [hconst m hm]
    rw [hsup, ← Function.iterate_succ_apply' f n₀ a, hn₀]
  · push Not at hst
    have hsm : StrictMono (fun n : ℕ ↦ f^[n] a) :=
      strictMono_nat_of_lt_succ fun n ↦ lt_of_le_of_ne (hstep n) (Ne.symm (hst n))
    have happly := (hf.apply_iSup_of_isSuccLimit hsm (fun n ↦ (hico n).1) hlim).1
    rw [happly]
    refine le_antisymm (Ordinal.iSup_le fun n ↦ ?_) (Ordinal.iSup_le fun n ↦ ?_)
    · rw [← Function.iterate_succ_apply' f n a]
      exact Ordinal.le_iSup (fun m : ℕ ↦ f^[m] a) (n + 1)
    · exact (hstep n).trans (by
        rw [Function.iterate_succ_apply' f n a]
        exact Ordinal.le_iSup (fun m : ℕ ↦ f (f^[m] a)) n)

/-- For an uncountable regular cardinal `c`, collapsing the fixed-point set
`{y | 1 ≤ y ∧ y < c.ord ∧ f y = y}` of `Ordinal.IsNormalOn c.ord f` recovers
`(c.ord.toZFSet : ZFClass)` and its `segDeriv` image collapses to `c.ord.toZFSet`. -/
theorem isNormalOn_segDeriv_mostowskiCollapse_eq_ord {c : Cardinal.{u}} (hc : c.IsRegular)
    (hc₀ : c ≠ ℵ₀) {f : Ordinal.{u} → Ordinal.{u}} (hf : Ordinal.IsNormalOn c.ord f) :
    ZFSet.mostowskiImage.{u}
        (Subrel ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop)
          (· ∈ {y : Ordinal.{u} | 1 ≤ y ∧ y < c.ord ∧ f y = y})) =
      (c.ord.toZFSet : ZFClass.{u}) ∧
    ZFSet.mostowskiCollapseSet.{u, u + 1}
        (Subrel ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop)
          (· ∈ Ordinal.segDeriv c.ord f '' Set.Ico 1 c.ord)) =
      c.ord.toZFSet := by
  have heq : {y : Ordinal.{u} | 1 ≤ y ∧ y < c.ord ∧ f y = y} =
      Ordinal.segVal c.ord (Ordinal.segDeriv c.ord f) := by
    ext y
    exact (hf.mem_segVal_segDeriv_iff hc hc₀).symm
  have hcol := isNormalOn_segVal_mostowskiCollapse_eq_ord
    (hf.isNormalOn_segDeriv hc hc₀) (omega0_le_ord_of_aleph0_le' hc.aleph0_le)
  refine ⟨?_, hcol.2⟩
  rw [mostowskiImage_subrel_congr heq]
  exact hcol.1

/-- For an uncountable regular cardinal `c` and a `< c`-sized family `φ` of normal functions on
`[1, c.ord)`, `Ordinal.segInter c.ord φ` preserves limit fixed-point closure and collapses onto
`(c.ord.toZFSet : ZFClass)`. -/
theorem isNormalOn_segInter_fixedPoint_limitClosure {c : Cardinal.{u}} (hc : c.IsRegular)
    (hc₀ : c ≠ ℵ₀) {ι : Type v} [Nonempty ι]
    (hι : Cardinal.lift.{u} #ι < Cardinal.lift.{v} c)
    {φ : ι → Ordinal.{u} → Ordinal.{u}} (hφ : ∀ i, Ordinal.IsNormalOn c.ord (φ i)) :
    (∀ t ⊆ (⋂ i, Ordinal.segVal c.ord (φ i)), t.Nonempty →
      (∃ b < c.ord, ∀ y ∈ t, y ≤ b) → sSup t ∈ ⋂ i, Ordinal.segVal c.ord (φ i)) ∧
    ZFSet.mostowskiImage.{u}
      (Subrel ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop)
        (· ∈ ⋂ i, Ordinal.segVal c.ord (φ i))) = (c.ord.toZFSet : ZFClass.{u}) := by
  obtain ⟨hnorm, hval⟩ := Ordinal.isNormalOn_segInter hc hc₀ hι hφ
  refine ⟨fun t ht hne ⟨b, hb, hbd⟩ ↦ ?_, ?_⟩
  · have hlim : IsSuccLimit c.ord := Cardinal.isSuccLimit_ord hc.aleph0_le
    have hnorm_ext := hnorm.isNormal_segExtend hlim
    have ht' : t ⊆ Ordinal.segVal c.ord (Ordinal.segInter c.ord φ) := hval.symm ▸ ht
    have hsub_rng : t ⊆ Set.range (Ordinal.segExtend c.ord (Ordinal.segInter c.ord φ)) := by
      intro y hy
      obtain ⟨x, hx₁, hxc, rfl⟩ := Ordinal.mem_segVal_iff.mp (ht' hy)
      exact ⟨x, Ordinal.segExtend_of_Ico hx₁ hxc⟩
    obtain ⟨x, hx⟩ := hnorm_ext.dirSupClosed_range hsub_rng hne (.of_linearOrder _)
      (isLUB_csSup hne ⟨b, hbd⟩)
    rcases hne with ⟨y₀, hy₀⟩
    have hne' : t.Nonempty := ⟨y₀, hy₀⟩
    have hy₀1 : 1 ≤ y₀ := (hnorm.segVal_subset_Ico (ht' hy₀)).1
    have h1s : 1 ≤ sSup t := hy₀1.trans (le_csSup ⟨b, hbd⟩ hy₀)
    have hsc : sSup t < c.ord := (csSup_le hne' hbd).trans_lt hb
    have hx1 : 1 ≤ x := by
      by_contra! hx1
      have hx0 : x = 0 := by
        rcases eq_or_ne x 0 with rfl | hxne
        · rfl
        · exact absurd (one_le_iff_ne_zero.mpr hxne) hx1.not_ge
      rw [hx0, Ordinal.segExtend_zero] at hx
      exact (zero_lt_one.trans_le h1s).ne hx
    have hxc : x < c.ord := by
      by_contra! hcx
      have h1c : 1 ≤ c.ord := (h1s.trans_lt hsc).le
      rw [Ordinal.segExtend_of_le hcx h1c] at hx
      exact (hsc.trans_le hcx).ne hx.symm
    rw [Ordinal.segExtend_of_Ico hx1 hxc] at hx
    exact hval ▸ Ordinal.mem_segVal_iff.mpr ⟨x, hx1, hxc, hx⟩
  · rw [mostowskiImage_subrel_congr hval.symm]
    exact (isNormalOn_segVal_mostowskiCollapse_eq_ord hnorm
      (omega0_le_ord_of_aleph0_le' hc.aleph0_le)).1

/-- Non-vacuity witness on the regular uncountable cardinal `c = Cardinal.aleph 1` uniting
`Ordinal.segDeriv`, fixed-point limit closure, and Mostowski collapse to
`(aleph 1).ord.toZFSet`. -/
private theorem exists_isNormalOn_segDeriv_mostowskiCollapse_witness :
    ∃ (c : Cardinal.{u}) (_ : c.IsRegular) (_ : c ≠ ℵ₀) (f : Ordinal.{u} → Ordinal.{u}),
      Ordinal.IsNormalOn c.ord f ∧
      Ordinal.IsNormalOn c.ord (Ordinal.segDeriv c.ord f) ∧
      ZFSet.mostowskiCollapseSet.{u, u + 1}
        (Subrel ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop)
          (· ∈ Ordinal.segDeriv c.ord f '' Set.Ico 1 c.ord)) = c.ord.toZFSet := by
  have hc_reg : (Cardinal.aleph.{u} 1).IsRegular := Cardinal.isRegular_aleph_one
  have hc_ne : Cardinal.aleph.{u} 1 ≠ ℵ₀ := by
    rw [← Cardinal.aleph_zero]
    exact (Cardinal.aleph_lt_aleph.mpr zero_lt_one).ne'
  have hω_lt : ω < (Cardinal.aleph.{u} 1).ord := by
    rw [← Cardinal.ord_aleph0, Cardinal.lt_ord, Cardinal.card_ord, ← Cardinal.aleph_zero]
    exact Cardinal.aleph_lt_aleph.mpr zero_lt_one
  have hf : Ordinal.IsNormalOn (Cardinal.aleph.{u} 1).ord (ω ^ ·) :=
    Ordinal.isNormalOn_opow_of_ord hc_reg.aleph0_le Ordinal.one_lt_omega0 hω_lt
  exact ⟨Cardinal.aleph 1, hc_reg, hc_ne, (ω ^ ·), hf, hf.isNormalOn_segDeriv hc_reg hc_ne,
    (isNormalOn_segDeriv_mostowskiCollapse_eq_ord hc_reg hc_ne hf).2⟩

end FixedPointLimitClosure

end PaperLib.SetTheory.Ordinal

end
