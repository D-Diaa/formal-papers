module

public import PaperLib.Algebra.Order.LeftOrderable
public import Mathlib.Algebra.Order.Group.End

import Mathlib.Data.Rat.Denumerable
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Well-Ordering Cones, Dynamical Realization, and Non-Bi-Orderability of Order Automorphisms

This file develops left-orderability and dynamical realization for groups of order automorphisms
`α ≃o α` (`Homeo₊(ℝ) ≅ ℝ ≃o ℝ`):

1. **Well-ordering positive cones**: for any linear order `α` and well-ordering `r` on `α`, the set
   of order automorphisms moving their `r`-least non-fixed point upward is a left positive cone on
   `α ≃o α`, making `α ≃o α` left-orderable for every linear order `α`, while distinct choices of
   initial element (`0` vs `1`) yield distinct left positive cones on `ℝ ≃o ℝ`.
2. **Countable dynamical realization**: Dedekind-cut completion embeds `ℚ ≃o ℚ` into `ℝ ≃o ℝ` as a
   group homomorphism, and Cantor's isomorphism `(G ×ₗ ℚ) ≃o ℚ` characterizes countable
   left-orderable groups as subgroups of `ℝ ≃o ℝ`.
3. **Non-bi-orderability of `ℝ ≃o ℝ`**: an explicit period-`2` piecewise-linear order automorphism
   `OrderIso.periodTwoBump` commutes with `(OrderIso.addRight (1 : ℝ)) ^ 2` yet fails to commute
   with `OrderIso.addRight (1 : ℝ)`, refuting `Group.IsBiOrderable (ℝ ≃o ℝ)` via B. H. Neumann's
   root-commutativity theorem (`Commute.of_pow_left`).

## Main declarations

- `OrderIso.wellOrderPositiveCone`, `OrderIso.isLeftPositiveCone_wellOrderPositiveCone`,
  `Group.isLeftOrderable_orderIso`, `Group.isLeftOrderable_orderIso_real`,
  `Group.exists_ne_isLeftPositiveCone_orderIso_real`.
- `OrderIso.extendRatToReal`, `OrderIso.extendRatToReal_ratCast`,
  `OrderIso.extendRatToReal_injective`, `OrderIso.conjMulEquiv`, `OrderIso.lexMulLeft`,
  `Group.isLeftOrderable_iff_exists_injective_orderIso_real`.
- `OrderIso.periodTwoBump`, `OrderIso.commute_addRight_one_sq_periodTwoBump`,
  `OrderIso.not_commute_addRight_one_periodTwoBump`, `Group.not_isBiOrderable_orderIso_real`.
-/

@[expose] public section

/-! ### Well-ordering left positive cones on order-automorphism groups -/

namespace OrderIso

section WellOrderCone

private lemma inv_apply_eq_symm {α : Type*} [Preorder α] (f : α ≃o α) (x : α) :
    (f⁻¹ : α ≃o α) x = f.symm x := rfl

/-- Given a binary relation `r` on a preordered type `α`, `OrderIso.wellOrderPositiveCone r` is the
set of order automorphisms `f : α ≃o α` satisfying `x < f x` at some point `x` while fixing all
`y` with `r y x`. When `r` well-orders a linear order `α`, this forms a left positive cone. -/
def wellOrderPositiveCone {α : Type*} [Preorder α] (r : α → α → Prop) : _root_.Set (α ≃o α) :=
  {f : α ≃o α | ∃ x : α, x < f x ∧ ∀ y : α, r y x → f y = y}

/-- Definitional unfolding of `OrderIso.wellOrderPositiveCone`. -/
theorem wellOrderPositiveCone_def {α : Type*} [Preorder α] (r : α → α → Prop) :
    wellOrderPositiveCone r = {f : α ≃o α | ∃ x : α, x < f x ∧ ∀ y : α, r y x → f y = y} := rfl

/-- Membership criterion for `OrderIso.wellOrderPositiveCone`. -/
@[simp, grind =]
theorem mem_wellOrderPositiveCone_iff {α : Type*} [Preorder α] {r : α → α → Prop} {f : α ≃o α} :
    f ∈ wellOrderPositiveCone r ↔ ∃ x : α, x < f x ∧ ∀ y : α, r y x → f y = y := Iff.rfl

/-- For any linear order `α` and well-ordering `r` on `α`, `OrderIso.wellOrderPositiveCone r` is a
left positive cone on `α ≃o α`. -/
theorem isLeftPositiveCone_wellOrderPositiveCone {α : Type*} [LinearOrder α]
    (r : α → α → Prop) [IsWellOrder α r] :
    Group.IsLeftPositiveCone (wellOrderPositiveCone r) := by
  refine Group.isLeftPositiveCone_iff.mpr ⟨?_, ?_, ?_⟩
  · rintro f g ⟨xf, hxf, hminf⟩ ⟨xg, hxg, hming⟩
    rcases trichotomous_of r xf xg with hlt | rfl | hgt
    · refine ⟨xf, by simpa [RelIso.mul_apply, hming xf hlt] using hxf, fun y hy ↦ ?_⟩
      simp [RelIso.mul_apply, hminf y hy, hming y (IsTrans.trans y xf xg hy hlt)]
    · refine ⟨xf, hxf.trans (f.strictMono hxg), fun y hy ↦ ?_⟩
      simp [RelIso.mul_apply, hminf y hy, hming y hy]
    · refine ⟨xg, by simpa [RelIso.mul_apply, hminf xg hgt] using f.strictMono hxg, fun y hy ↦ ?_⟩
      simp [RelIso.mul_apply, hminf y (IsTrans.trans y xg xf hy hgt), hming y hy]
  · rintro ⟨x, hx, -⟩
    exact lt_irrefl x hx
  · intro f
    by_cases hf : f = 1
    · exact Or.inl hf
    · right
      have hne : {x : α | f x ≠ x}.Nonempty := by
        by_contra hemp
        rw [_root_.Set.not_nonempty_iff_eq_empty] at hemp
        refine hf ?_
        ext x
        by_contra hfx
        exact _root_.Set.eq_empty_iff_forall_notMem.mp hemp x hfx
      let wf : WellFounded r := IsWellOrder.wf
      let x₀ := wf.min {x : α | f x ≠ x} hne
      have hx₀ : f x₀ ≠ x₀ := wf.min_mem {x : α | f x ≠ x} hne
      have hmin : ∀ y : α, r y x₀ → f y = y := fun y hy ↦ by
        by_contra hfy
        exact wf.not_lt_min {x : α | f x ≠ x} hfy hy
      rcases lt_trichotomy x₀ (f x₀) with hlt | heq | hgt
      · exact Or.inl ⟨x₀, hlt, hmin⟩
      · exact False.elim (hx₀ heq.symm)
      · refine Or.inr ⟨x₀, ?_, fun y hy ↦ ?_⟩
        · rw [inv_apply_eq_symm]
          exact (f.symm_apply_apply x₀).symm.trans_lt (f.symm.strictMono hgt)
        · rw [inv_apply_eq_symm]
          exact (congrArg f.symm (hmin y hy)).symm.trans (f.symm_apply_apply y)

/-- Positive witness: in a nonempty linearly ordered additive group, right translation by `c > 0`
belongs to `OrderIso.wellOrderPositiveCone r` for every well-ordering `r`. -/
theorem addRight_mem_wellOrderPositiveCone {α : Type*} [AddGroup α] [LinearOrder α]
    [AddLeftMono α] [AddRightMono α] [Nonempty α] (r : α → α → Prop) [IsWellOrder α r]
    {c : α} (hc : 0 < c) :
    OrderIso.addRight c ∈ wellOrderPositiveCone r := by
  let wf : WellFounded r := IsWellOrder.wf
  let x₀ : α := wf.min _root_.Set.univ _root_.Set.univ_nonempty
  exact ⟨x₀, by simpa [OrderIso.addRight_apply] using lt_add_of_pos_right x₀ hc,
    fun y hy ↦ False.elim (wf.not_lt_min _root_.Set.univ (_root_.Set.mem_univ y) hy)⟩

/-- Negative witness: right translation by `c ≤ 0` never belongs to
`OrderIso.wellOrderPositiveCone r`. -/
theorem addRight_notMem_wellOrderPositiveCone_of_nonpos {α : Type*} [AddGroup α] [LinearOrder α]
    [AddLeftMono α] [AddRightMono α] (r : α → α → Prop) {c : α} (hc : c ≤ 0) :
    OrderIso.addRight c ∉ wellOrderPositiveCone r := by
  rintro ⟨x, hx, -⟩
  exact not_le_of_gt hx (by simpa [OrderIso.addRight_apply] using add_le_add_right hc x)

private noncomputable def doubleSubHalf : ℝ ≃o ℝ where
  toFun x := 2 * x - 1 / 2
  invFun y := (y + 1 / 2) / 2
  left_inv x := by ring
  right_inv y := by ring
  map_rel_iff' {x y} := by dsimp; constructor <;> intro h <;> linarith

/-- Negative witness on the relation: for the empty relation `fun _ _ : ℝ ↦ False`,
`OrderIso.wellOrderPositiveCone` is not a left positive cone on `ℝ ≃o ℝ` because both
`x ↦ 2x - 1/2` and its inverse strictly increase some real point. -/
theorem not_isLeftPositiveCone_wellOrderPositiveCone_false :
    ¬ Group.IsLeftPositiveCone (wellOrderPositiveCone (fun _ _ : ℝ ↦ False)) := by
  intro hP
  have hf : doubleSubHalf ∈ wellOrderPositiveCone (fun _ _ : ℝ ↦ False) :=
    ⟨1, by change (1 : ℝ) < 2 * 1 - 1 / 2; norm_num, fun _ h ↦ h.elim⟩
  have hfinv : doubleSubHalf⁻¹ ∈ wellOrderPositiveCone (fun _ _ : ℝ ↦ False) :=
    ⟨0, by change (0 : ℝ) < (0 + 1 / 2) / 2; norm_num, fun _ h ↦ h.elim⟩
  exact hP.inv_notMem hf hfinv

/-- Distinct well-orderings of `ℝ` with least elements `0` and `1` respectively induce distinct
left positive cones on `ℝ ≃o ℝ`. -/
theorem exists_wellOrderPositiveCone_real_ne :
    ∃ (r₀ r₁ : ℝ → ℝ → Prop) (_ : IsWellOrder ℝ r₀) (_ : IsWellOrder ℝ r₁),
      (∀ y : ℝ, ¬ r₀ y 0) ∧ (∀ y : ℝ, ¬ r₁ y 1) ∧
        wellOrderPositiveCone r₀ ≠ wellOrderPositiveCone r₁ := by
  classical
  let wf : WellFounded (WellOrderingRel (α := ℝ)) := IsWellOrder.wf
  let m : ℝ := wf.min _root_.Set.univ _root_.Set.univ_nonempty
  have hm : ∀ z : ℝ, ¬ WellOrderingRel z m := fun z hz ↦
    wf.not_lt_min _root_.Set.univ (_root_.Set.mem_univ z) hz
  let r₀ : ℝ → ℝ → Prop := Equiv.swap (0 : ℝ) m ⁻¹'o WellOrderingRel
  let r₁ : ℝ → ℝ → Prop := Equiv.swap (1 : ℝ) m ⁻¹'o WellOrderingRel
  have hr₀ : ∀ y : ℝ, ¬ r₀ y 0 := fun y hy ↦ hm _ (by simpa [r₀] using hy)
  have hr₁ : ∀ y : ℝ, ¬ r₁ y 1 := fun y hy ↦ hm _ (by simpa [r₁] using hy)
  refine ⟨r₀, r₁, inferInstance, inferInstance, hr₀, hr₁, fun hEq ↦ ?_⟩
  have hmem₀ : doubleSubHalf⁻¹ ∈ wellOrderPositiveCone r₀ :=
    ⟨0, by change (0 : ℝ) < (0 + 1 / 2) / 2; norm_num, fun y hy ↦ (hr₀ y hy).elim⟩
  have hmem₁ : doubleSubHalf ∈ wellOrderPositiveCone r₁ :=
    ⟨1, by change (1 : ℝ) < 2 * 1 - 1 / 2; norm_num, fun y hy ↦ (hr₁ y hy).elim⟩
  exact (isLeftPositiveCone_wellOrderPositiveCone r₀).inv_notMem (hEq ▸ hmem₁) hmem₀

end WellOrderCone

end OrderIso

namespace Group

/-- Every group of order automorphisms `α ≃o α` of a linear order `α` is left-orderable. -/
theorem isLeftOrderable_orderIso (α : Type*) [LinearOrder α] :
    Group.IsLeftOrderable (α ≃o α) :=
  Group.isLeftOrderable_iff_exists_leftPositiveCone.mpr
    ⟨OrderIso.wellOrderPositiveCone WellOrderingRel,
      OrderIso.isLeftPositiveCone_wellOrderPositiveCone WellOrderingRel⟩

/-- The group `ℝ ≃o ℝ` of order-preserving homeomorphisms of `ℝ` is left-orderable. -/
theorem isLeftOrderable_orderIso_real : Group.IsLeftOrderable (ℝ ≃o ℝ) :=
  Group.isLeftOrderable_orderIso ℝ

/-- Any group `G` admitting an injective homomorphism into `α ≃o α` for a linear order `α` is
left-orderable. -/
theorem IsLeftOrderable.of_injective_orderIso {G α : Type*} [Group G] [LinearOrder α]
    (φ : G →* (α ≃o α)) (hφ : Function.Injective φ) :
    Group.IsLeftOrderable G :=
  (Group.isLeftOrderable_orderIso α).of_injective φ hφ

/-- `ℝ ≃o ℝ` admits at least two distinct left positive cones. -/
theorem exists_ne_isLeftPositiveCone_orderIso_real :
    ∃ P₁ P₂ : Set (ℝ ≃o ℝ),
      P₁ ≠ P₂ ∧ Group.IsLeftPositiveCone P₁ ∧ Group.IsLeftPositiveCone P₂ := by
  obtain ⟨r₀, r₁, _, _, -, -, hne⟩ := OrderIso.exists_wellOrderPositiveCone_real_ne
  exact ⟨OrderIso.wellOrderPositiveCone r₀, OrderIso.wellOrderPositiveCone r₁, hne,
    OrderIso.isLeftPositiveCone_wellOrderPositiveCone r₀,
    OrderIso.isLeftPositiveCone_wellOrderPositiveCone r₁⟩

end Group

/-! ### Dedekind-cut extension `(ℚ ≃o ℚ) →* (ℝ ≃o ℝ)` and countable dynamical realization -/

namespace OrderIso

section DedekindExtension

private def ratLowerCutImage (f : ℚ ≃o ℚ) (x : ℝ) : _root_.Set ℝ :=
  (Rat.cast : ℚ → ℝ) '' (f '' {q : ℚ | (q : ℝ) < x})

private lemma ratLowerCutImage_nonempty (f : ℚ ≃o ℚ) (x : ℝ) :
    (ratLowerCutImage f x).Nonempty := by
  obtain ⟨q, hq⟩ := exists_rat_lt x
  exact ⟨(f q : ℝ), f q, ⟨q, hq, rfl⟩, rfl⟩

private lemma ratLowerCutImage_bddAbove (f : ℚ ≃o ℚ) (x : ℝ) :
    BddAbove (ratLowerCutImage f x) := by
  obtain ⟨r, hr⟩ := exists_rat_gt x
  refine ⟨(f r : ℝ), ?_⟩
  rintro _ ⟨_, ⟨q, hq : (q : ℝ) < x, rfl⟩, rfl⟩
  exact Rat.cast_le.mpr (f.strictMono (Rat.cast_lt.mp (hq.trans hr))).le

private noncomputable def extendRatFun (f : ℚ ≃o ℚ) (x : ℝ) : ℝ :=
  sSup (ratLowerCutImage f x)

private lemma cast_lt_extendRatFun (f : ℚ ≃o ℚ) {q : ℚ} {x : ℝ} (hq : (q : ℝ) < x) :
    (f q : ℝ) < extendRatFun f x := by
  obtain ⟨q', hqq', hq'x⟩ := exists_rat_btwn hq
  exact (Rat.cast_lt.mpr (f.strictMono (Rat.cast_lt.mp hqq'))).trans_le
    (le_csSup (ratLowerCutImage_bddAbove f x) ⟨f q', ⟨q', hq'x, rfl⟩, rfl⟩)

private lemma extendRatFun_le_cast (f : ℚ ≃o ℚ) {q : ℚ} {x : ℝ} (hx : x ≤ (q : ℝ)) :
    extendRatFun f x ≤ (f q : ℝ) := by
  refine csSup_le (ratLowerCutImage_nonempty f x) ?_
  rintro _ ⟨_, ⟨r, hr : (r : ℝ) < x, rfl⟩, rfl⟩
  exact Rat.cast_le.mpr (f.strictMono (Rat.cast_lt.mp (hr.trans_le hx))).le

private lemma extendRatFun_ratCast (f : ℚ ≃o ℚ) (q : ℚ) :
    extendRatFun f (q : ℝ) = (f q : ℝ) := by
  refine le_antisymm (extendRatFun_le_cast f le_rfl) ?_
  by_contra! hlt
  obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn hlt
  have hq₀ : f.symm r < q := by
    rw [← f.lt_iff_lt, f.apply_symm_apply]
    exact Rat.cast_lt.mp hr₂
  have hlt' := cast_lt_extendRatFun f (Rat.cast_lt.mpr hq₀)
  rw [f.apply_symm_apply] at hlt'
  exact lt_irrefl _ (hr₁.trans hlt')

private lemma extendRatFun_strictMono (f : ℚ ≃o ℚ) : StrictMono (extendRatFun f) := by
  intro x y hxy
  obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hxy
  exact (extendRatFun_le_cast f hxq.le).trans_lt (cast_lt_extendRatFun f hqy)

private lemma extendRatFun_refl (x : ℝ) : extendRatFun (OrderIso.refl ℚ) x = x := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (ratLowerCutImage_nonempty (OrderIso.refl ℚ) x) ?_
    rintro _ ⟨_, ⟨q, hq : (q : ℝ) < x, rfl⟩, rfl⟩
    exact hq.le
  · by_contra! hlt
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt
    exact lt_irrefl _ (hq₁.trans (cast_lt_extendRatFun (OrderIso.refl ℚ) hq₂))

private lemma extendRatFun_comp (f g : ℚ ≃o ℚ) (x : ℝ) :
    extendRatFun f (extendRatFun g x) = extendRatFun (g.trans f) x := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (ratLowerCutImage_nonempty f (extendRatFun g x)) ?_
    rintro _ ⟨_, ⟨r, hr : (r : ℝ) < extendRatFun g x, rfl⟩, rfl⟩
    rw [extendRatFun, lt_csSup_iff (ratLowerCutImage_bddAbove g x)
      (ratLowerCutImage_nonempty g x)] at hr
    obtain ⟨_, ⟨_, ⟨q, hqx : (q : ℝ) < x, rfl⟩, rfl⟩, hrq⟩ := hr
    have hf : (f r : ℝ) < (f (g q) : ℝ) := Rat.cast_lt.mpr (f.strictMono (Rat.cast_lt.mp hrq))
    exact hf.le.trans (cast_lt_extendRatFun (g.trans f) hqx).le
  · refine csSup_le (ratLowerCutImage_nonempty (g.trans f) x) ?_
    rintro _ ⟨_, ⟨q, hqx : (q : ℝ) < x, rfl⟩, rfl⟩
    exact (cast_lt_extendRatFun f (cast_lt_extendRatFun g hqx)).le

/-- Dedekind-cut order-automorphism extension `(ℚ ≃o ℚ) →* (ℝ ≃o ℝ)`, sending `f : ℚ ≃o ℚ` to
`x ↦ sSup ((Rat.cast : ℚ → ℝ) '' (f '' {q : ℚ | (q : ℝ) < x}))`. -/
noncomputable def extendRatToReal : (ℚ ≃o ℚ) →* (ℝ ≃o ℝ) where
  toFun f :=
    { toFun := fun x ↦ sSup ((Rat.cast : ℚ → ℝ) '' (f '' {q : ℚ | (q : ℝ) < x}))
      invFun := fun x ↦ sSup ((Rat.cast : ℚ → ℝ) '' (f.symm '' {q : ℚ | (q : ℝ) < x}))
      left_inv := fun x ↦ by
        change extendRatFun f.symm (extendRatFun f x) = x
        rw [extendRatFun_comp, OrderIso.self_trans_symm, extendRatFun_refl]
      right_inv := fun x ↦ by
        change extendRatFun f (extendRatFun f.symm x) = x
        rw [extendRatFun_comp, OrderIso.symm_trans_self, extendRatFun_refl]
      map_rel_iff' := fun {x y} ↦ by
        change extendRatFun f x ≤ extendRatFun f y ↔ x ≤ y
        refine ⟨fun h ↦ ?_, fun h ↦ (extendRatFun_strictMono f).monotone h⟩
        have h' := (extendRatFun_strictMono f.symm).monotone h
        rwa [extendRatFun_comp, extendRatFun_comp, OrderIso.self_trans_symm, extendRatFun_refl,
          extendRatFun_refl] at h' }
  map_one' := by
    ext x
    exact extendRatFun_refl x
  map_mul' f g := by
    ext x
    exact (extendRatFun_comp f g x).symm

/-- Explicit Dedekind-cut formula for `OrderIso.extendRatToReal f x`. -/
theorem extendRatToReal_apply_def (f : ℚ ≃o ℚ) (x : ℝ) :
    extendRatToReal f x = sSup ((Rat.cast : ℚ → ℝ) '' (f '' {q : ℚ | (q : ℝ) < x})) := rfl

/-- Explicit Dedekind-cut formula for `(OrderIso.extendRatToReal f).symm x`. -/
theorem extendRatToReal_symm_apply (f : ℚ ≃o ℚ) (x : ℝ) :
    (extendRatToReal f).symm x =
      sSup ((Rat.cast : ℚ → ℝ) '' (f.symm '' {q : ℚ | (q : ℝ) < x})) := rfl

/-- The inverse of `OrderIso.extendRatToReal f` is `OrderIso.extendRatToReal f.symm`. -/
@[simp, grind =]
theorem extendRatToReal_symm (f : ℚ ≃o ℚ) :
    (extendRatToReal f).symm = extendRatToReal f.symm := by
  ext x
  rfl

/-- `OrderIso.extendRatToReal f` agrees with `f` on rational numbers embedded in `ℝ`. -/
@[simp, grind =]
theorem extendRatToReal_ratCast (f : ℚ ≃o ℚ) (q : ℚ) :
    extendRatToReal f (q : ℝ) = (f q : ℝ) :=
  extendRatFun_ratCast f q

/-- Dedekind-cut extension `OrderIso.extendRatToReal` is injective. -/
theorem extendRatToReal_injective : Function.Injective extendRatToReal := by
  intro f g h
  ext q
  have hq : extendRatToReal f (q : ℝ) = extendRatToReal g (q : ℝ) := DFunLike.congr_fun h (q : ℝ)
  rw [extendRatToReal_ratCast, extendRatToReal_ratCast] at hq
  exact Rat.cast_injective hq

end DedekindExtension

section ConjugationAndLexAction

/-- Conjugation by an order isomorphism `e : α ≃o β` as a group isomorphism
`(α ≃o α) ≃* (β ≃o β)`. -/
def conjMulEquiv {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β) :
    (α ≃o α) ≃* (β ≃o β) where
  toFun f := e.symm.trans (f.trans e)
  invFun g := e.trans (g.trans e.symm)
  left_inv f := by ext x; simp
  right_inv g := by ext y; simp
  map_mul' f₁ f₂ := by ext y; simp [RelIso.mul_apply]

/-- Definitional unfolding of `OrderIso.conjMulEquiv`. -/
theorem conjMulEquiv_def {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β) :
    conjMulEquiv e =
      { toFun := fun f ↦ e.symm.trans (f.trans e)
        invFun := fun g ↦ e.trans (g.trans e.symm)
        left_inv := fun f ↦ by ext x; simp
        right_inv := fun g ↦ by ext y; simp
        map_mul' := fun f₁ f₂ ↦ by ext y; simp [RelIso.mul_apply] } := rfl

/-- Evaluates `OrderIso.conjMulEquiv e` on `f : α ≃o α` as `e.symm.trans (f.trans e)`. -/
@[simp, grind =]
theorem conjMulEquiv_apply {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β) (f : α ≃o α) :
    conjMulEquiv e f = e.symm.trans (f.trans e) := rfl

/-- Evaluates `(OrderIso.conjMulEquiv e).symm` on `g : β ≃o β` as `e.trans (g.trans e.symm)`. -/
@[simp, grind =]
theorem conjMulEquiv_symm_apply {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β)
    (g : β ≃o β) :
    (conjMulEquiv e).symm g = e.trans (g.trans e.symm) := rfl

/-- Left multiplication on the first coordinate of `G ×ₗ α` as a group homomorphism into
`(G ×ₗ α) ≃o (G ×ₗ α)`. -/
def lexMulLeft (G α : Type*) [Group G] [LinearOrder G] [MulLeftStrictMono G] [Preorder α] :
    G →* ((G ×ₗ α) ≃o (G ×ₗ α)) where
  toFun g :=
    { toFun := fun p ↦ toLex (g * (ofLex p).1, (ofLex p).2)
      invFun := fun p ↦ toLex (g⁻¹ * (ofLex p).1, (ofLex p).2)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp
      map_rel_iff' := fun {p₁ p₂} ↦ by
        simp only [Equiv.coe_fn_mk, Prod.Lex.le_iff, ofLex_toLex]
        refine ⟨?_, ?_⟩
        · rintro (hlt | ⟨heq, hle⟩)
          · exact Or.inl (by simpa using mul_lt_mul_right hlt g⁻¹)
          · exact Or.inr ⟨mul_left_cancel heq, hle⟩
        · rintro (hlt | ⟨heq, hle⟩)
          · exact Or.inl (mul_lt_mul_right hlt g)
          · exact Or.inr ⟨congrArg (g * ·) heq, hle⟩ }
  map_one' := by ext p; simp
  map_mul' g₁ g₂ := by ext p; simp [mul_assoc]

/-- Evaluates `OrderIso.lexMulLeft G α g` at `p : G ×ₗ α` by multiplying the first coordinate on the
left by `g`. -/
@[simp, grind =]
theorem lexMulLeft_apply {G α : Type*} [Group G] [LinearOrder G] [MulLeftStrictMono G]
    [Preorder α] (g : G) (p : G ×ₗ α) :
    lexMulLeft G α g p = toLex (g * (ofLex p).1, (ofLex p).2) := rfl

/-- Evaluates `(OrderIso.lexMulLeft G α g).symm` at `p : G ×ₗ α` by multiplying the first coordinate
on the left by `g⁻¹`. -/
@[simp, grind =]
theorem lexMulLeft_symm_apply {G α : Type*} [Group G] [LinearOrder G] [MulLeftStrictMono G]
    [Preorder α] (g : G) (p : G ×ₗ α) :
    (lexMulLeft G α g).symm p = toLex (g⁻¹ * (ofLex p).1, (ofLex p).2) := rfl

/-- When `α` is nonempty, `OrderIso.lexMulLeft G α` is injective. -/
theorem lexMulLeft_injective (G α : Type*) [Group G] [LinearOrder G] [MulLeftStrictMono G]
    [Preorder α] [Nonempty α] :
    Function.Injective (lexMulLeft G α) := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  intro g₁ g₂ h
  have hp := DFunLike.congr_fun h (toLex (1, a₀))
  simpa using congrArg (fun p : G ×ₗ α ↦ (ofLex p).1) hp

end ConjugationAndLexAction

end OrderIso

namespace Group

/-- Every countable group equipped with a left-invariant linear order embeds into `ℚ ≃o ℚ`. -/
theorem exists_injective_monoidHom_orderIso_rat_of_countable (G : Type*) [Group G] [Countable G]
    [LinearOrder G] [MulLeftStrictMono G] :
    ∃ ψ : G →* (ℚ ≃o ℚ), Function.Injective ψ := by
  have _ : Countable (G ×ₗ ℚ) := inferInstanceAs (Countable (G × ℚ))
  have _ : DenselyOrdered (G ×ₗ ℚ) := ⟨fun p₁ _ hlt ↦
    (Prod.Lex.lt_iff.mp hlt).elim
      (fun h1 ↦ ⟨toLex ((ofLex p₁).1, (ofLex p₁).2 + 1),
        Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, lt_add_one _⟩), Prod.Lex.lt_iff.mpr (Or.inl h1)⟩)
      (fun ⟨h1, h2⟩ ↦ (exists_between h2).elim fun q ⟨hq₁, hq₂⟩ ↦
        ⟨toLex ((ofLex p₁).1, q),
          Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, hq₁⟩), Prod.Lex.lt_iff.mpr (Or.inr ⟨h1, hq₂⟩)⟩)⟩
  have _ : NoMinOrder (G ×ₗ ℚ) := ⟨fun p ↦ ⟨toLex ((ofLex p).1, (ofLex p).2 - 1),
    Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, sub_one_lt _⟩)⟩⟩
  have _ : NoMaxOrder (G ×ₗ ℚ) := ⟨fun p ↦ ⟨toLex ((ofLex p).1, (ofLex p).2 + 1),
    Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, lt_add_one _⟩)⟩⟩
  obtain ⟨e⟩ := Order.iso_of_countable_dense (G ×ₗ ℚ) ℚ
  exact ⟨(OrderIso.conjMulEquiv e).toMonoidHom.comp (OrderIso.lexMulLeft G ℚ),
    (OrderIso.conjMulEquiv e).injective.comp (OrderIso.lexMulLeft_injective G ℚ)⟩

/-- Every countable group equipped with a left-invariant linear order embeds into `ℝ ≃o ℝ`. -/
theorem exists_injective_monoidHom_orderIso_real_of_countable (G : Type*) [Group G] [Countable G]
    [LinearOrder G] [MulLeftStrictMono G] :
    ∃ φ : G →* (ℝ ≃o ℝ), Function.Injective φ := by
  obtain ⟨ψ, hψ⟩ := exists_injective_monoidHom_orderIso_rat_of_countable G
  exact ⟨OrderIso.extendRatToReal.comp ψ, OrderIso.extendRatToReal_injective.comp hψ⟩

/-- **Countable Dynamical Realization Theorem**: a countable group `G` is left-orderable if and
only if `G` admits an injective group homomorphism into `ℝ ≃o ℝ`. -/
theorem isLeftOrderable_iff_exists_injective_orderIso_real {G : Type*} [Group G] [Countable G] :
    Group.IsLeftOrderable G ↔ ∃ φ : G →* (ℝ ≃o ℝ), Function.Injective φ := by
  refine ⟨fun hG ↦ ?_, fun ⟨φ, hφ⟩ ↦ Group.IsLeftOrderable.of_injective_orderIso φ hφ⟩
  obtain ⟨l, hL⟩ := Group.isLeftOrderable_iff.mp hG
  let _ := l
  have _ := hL
  exact exists_injective_monoidHom_orderIso_real_of_countable G

end Group

/-! ### Period-`2` piecewise-linear bump and non-bi-orderability of `ℝ ≃o ℝ` -/

namespace OrderIso

section PeriodTwoBump

private noncomputable def plBump (t : ℝ) : ℝ :=
  max (t / 2) (3 * t / 2 - 1)

private noncomputable def plBumpInv (s : ℝ) : ℝ :=
  min (2 * s) (2 * s / 3 + 2 / 3)

private lemma plBumpInv_plBump (t : ℝ) : plBumpInv (plBump t) = t := by
  simp only [plBump, plBumpInv]
  rcases le_total t 1 with ht | ht
  · rw [max_eq_left (by linarith), min_eq_left (by linarith)]; linarith
  · rw [max_eq_right (by linarith), min_eq_right (by linarith)]; linarith

private lemma plBump_plBumpInv (s : ℝ) : plBump (plBumpInv s) = s := by
  simp only [plBump, plBumpInv]
  rcases le_total s (1 / 2) with hs | hs
  · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; linarith
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; linarith

private lemma plBump_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ plBump t :=
  (div_nonneg ht (by norm_num)).trans (le_max_left _ _)

private lemma plBump_lt_two {t : ℝ} (ht : t < 2) : plBump t < 2 :=
  max_lt (by linarith) (by linarith)

private lemma plBumpInv_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ plBumpInv s :=
  le_min (by linarith) (by linarith)

private lemma plBumpInv_lt_two {s : ℝ} (hs : s < 2) : plBumpInv s < 2 :=
  (min_le_right _ _).trans_lt (by linarith)

private lemma plBump_mono : Monotone plBump :=
  fun _ _ hab ↦ max_le_max (by linarith) (by linarith)

private lemma plBumpInv_mono : Monotone plBumpInv :=
  fun _ _ hab ↦ min_le_min (by linarith) (by linarith)

private lemma rem_two_nonneg (x : ℝ) : 0 ≤ x - 2 * (⌊x / 2⌋ : ℝ) := by
  linarith [Int.floor_le (x / 2)]

private lemma rem_two_lt_two (x : ℝ) : x - 2 * (⌊x / 2⌋ : ℝ) < 2 := by
  linarith [Int.lt_floor_add_one (x / 2)]

private lemma floor_two_mul_add_div_two {k : ℤ} {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u < 2) :
    ⌊(2 * (k : ℝ) + u) / 2⌋ = k :=
  Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

private noncomputable def periodTwoFun (x : ℝ) : ℝ :=
  2 * (⌊x / 2⌋ : ℝ) + plBump (x - 2 * (⌊x / 2⌋ : ℝ))

private noncomputable def periodTwoInvFun (y : ℝ) : ℝ :=
  2 * (⌊y / 2⌋ : ℝ) + plBumpInv (y - 2 * (⌊y / 2⌋ : ℝ))

private lemma periodTwoInvFun_periodTwoFun (x : ℝ) : periodTwoInvFun (periodTwoFun x) = x := by
  have hf : ⌊periodTwoFun x / 2⌋ = ⌊x / 2⌋ :=
    floor_two_mul_add_div_two (plBump_nonneg (rem_two_nonneg x)) (plBump_lt_two (rem_two_lt_two x))
  dsimp [periodTwoInvFun]
  rw [hf]
  dsimp [periodTwoFun]
  rw [add_sub_cancel_left, plBumpInv_plBump]
  ring

private lemma periodTwoFun_periodTwoInvFun (y : ℝ) : periodTwoFun (periodTwoInvFun y) = y := by
  have hf : ⌊periodTwoInvFun y / 2⌋ = ⌊y / 2⌋ :=
    floor_two_mul_add_div_two (plBumpInv_nonneg (rem_two_nonneg y))
      (plBumpInv_lt_two (rem_two_lt_two y))
  dsimp [periodTwoFun]
  rw [hf]
  dsimp [periodTwoInvFun]
  rw [add_sub_cancel_left, plBump_plBumpInv]
  ring

private lemma periodTwoFun_mono : Monotone periodTwoFun := by
  intro x y hxy
  have hfl := Int.floor_mono (div_le_div_of_nonneg_right hxy (by norm_num : (0 : ℝ) ≤ 2))
  rcases lt_or_eq_of_le hfl with hlt | heq
  · have hle : (⌊x / 2⌋ : ℝ) + 1 ≤ (⌊y / 2⌋ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have hx2 : periodTwoFun x < 2 * (⌊x / 2⌋ : ℝ) + 2 := by
      dsimp [periodTwoFun]; linarith [plBump_lt_two (rem_two_lt_two x)]
    have hy0 : 2 * (⌊y / 2⌋ : ℝ) ≤ periodTwoFun y := by
      dsimp [periodTwoFun]; linarith [plBump_nonneg (rem_two_nonneg y)]
    linarith
  · dsimp [periodTwoFun]
    rw [heq]
    linarith [plBump_mono (by linarith : x - 2 * (⌊y / 2⌋ : ℝ) ≤ y - 2 * (⌊y / 2⌋ : ℝ))]

private lemma periodTwoInvFun_mono : Monotone periodTwoInvFun := by
  intro x y hxy
  have hfl := Int.floor_mono (div_le_div_of_nonneg_right hxy (by norm_num : (0 : ℝ) ≤ 2))
  rcases lt_or_eq_of_le hfl with hlt | heq
  · have hle : (⌊x / 2⌋ : ℝ) + 1 ≤ (⌊y / 2⌋ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have hx2 : periodTwoInvFun x < 2 * (⌊x / 2⌋ : ℝ) + 2 := by
      dsimp [periodTwoInvFun]; linarith [plBumpInv_lt_two (rem_two_lt_two x)]
    have hy0 : 2 * (⌊y / 2⌋ : ℝ) ≤ periodTwoInvFun y := by
      dsimp [periodTwoInvFun]; linarith [plBumpInv_nonneg (rem_two_nonneg y)]
    linarith
  · dsimp [periodTwoInvFun]
    rw [heq]
    linarith [plBumpInv_mono (by linarith : x - 2 * (⌊y / 2⌋ : ℝ) ≤ y - 2 * (⌊y / 2⌋ : ℝ))]

/-- Period-`2` two-slope piecewise-linear order automorphism of `ℝ`, mapping `2k + u` (`u ∈ [0, 2)`)
to `2k + max (u / 2) (3 * u / 2 - 1)`. -/
noncomputable def periodTwoBump : ℝ ≃o ℝ where
  toFun x :=
    2 * (⌊x / 2⌋ : ℝ) + max ((x - 2 * (⌊x / 2⌋ : ℝ)) / 2) (3 * (x - 2 * (⌊x / 2⌋ : ℝ)) / 2 - 1)
  invFun y :=
    2 * (⌊y / 2⌋ : ℝ) +
      min (2 * (y - 2 * (⌊y / 2⌋ : ℝ))) (2 * (y - 2 * (⌊y / 2⌋ : ℝ)) / 3 + 2 / 3)
  left_inv x := by exact periodTwoInvFun_periodTwoFun x
  right_inv y := by exact periodTwoFun_periodTwoInvFun y
  map_rel_iff' {x y} := by
    change periodTwoFun x ≤ periodTwoFun y ↔ x ≤ y
    refine ⟨fun h ↦ ?_, fun h ↦ periodTwoFun_mono h⟩
    simpa [periodTwoInvFun_periodTwoFun] using periodTwoInvFun_mono h

/-- Explicit forward evaluation formula for `OrderIso.periodTwoBump`. -/
@[simp, grind =]
theorem periodTwoBump_apply (x : ℝ) :
    periodTwoBump x =
      2 * (⌊x / 2⌋ : ℝ) +
        max ((x - 2 * (⌊x / 2⌋ : ℝ)) / 2) (3 * (x - 2 * (⌊x / 2⌋ : ℝ)) / 2 - 1) := rfl

/-- Explicit inverse evaluation formula for `OrderIso.periodTwoBump`. -/
@[simp, grind =]
theorem periodTwoBump_symm_apply (y : ℝ) :
    periodTwoBump.symm y =
      2 * (⌊y / 2⌋ : ℝ) +
        min (2 * (y - 2 * (⌊y / 2⌋ : ℝ))) (2 * (y - 2 * (⌊y / 2⌋ : ℝ)) / 3 + 2 / 3) := rfl

/-- `OrderIso.periodTwoBump` is equivariant under translation by `2`. -/
theorem periodTwoBump_add_two (x : ℝ) : periodTwoBump (x + 2) = periodTwoBump x + 2 := by
  simp only [periodTwoBump_apply]
  have hdiv : (x + 2) / 2 = x / 2 + (1 : ℤ) := by ring
  rw [hdiv, Int.floor_add_intCast, Int.cast_add, Int.cast_one]
  have hrem : x + 2 - 2 * ((⌊x / 2⌋ : ℝ) + 1) = x - 2 * (⌊x / 2⌋ : ℝ) := by ring
  rw [hrem]
  ring

/-- Translation `OrderIso.addRight (2 : ℝ)` commutes with `OrderIso.periodTwoBump`. -/
theorem commute_addRight_two_periodTwoBump :
    Commute (OrderIso.addRight (2 : ℝ)) periodTwoBump := by
  ext x
  change OrderIso.addRight (2 : ℝ) (periodTwoBump x) = periodTwoBump (OrderIso.addRight (2 : ℝ) x)
  rw [OrderIso.addRight_apply, OrderIso.addRight_apply, periodTwoBump_add_two]

/-- `(OrderIso.addRight (1 : ℝ)) ^ 2` commutes with `OrderIso.periodTwoBump`. -/
theorem commute_addRight_one_sq_periodTwoBump :
    Commute (OrderIso.addRight (1 : ℝ) ^ 2) periodTwoBump := by
  have hsq : OrderIso.addRight (1 : ℝ) ^ 2 = OrderIso.addRight (2 : ℝ) := by
    ext x
    simp [sq, RelIso.mul_apply, OrderIso.addRight_apply]
    ring
  rw [hsq]
  exact commute_addRight_two_periodTwoBump

/-- Unit translation `OrderIso.addRight (1 : ℝ)` does not commute with `OrderIso.periodTwoBump`. -/
theorem not_commute_addRight_one_periodTwoBump :
    ¬ Commute (OrderIso.addRight (1 : ℝ)) periodTwoBump := by
  intro h
  have h1 := DFunLike.congr_fun h 1
  simp only [RelIso.mul_apply, OrderIso.addRight_apply, periodTwoBump_apply] at h1
  have hf1 : ⌊(1 : ℝ) / 2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hf2 : ⌊((1 : ℝ) + 1) / 2⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [hf1, hf2] at h1
  simp only [Int.cast_zero, Int.cast_one] at h1
  have hm1 : max (((1 : ℝ) - 2 * 0) / 2) (3 * (1 - 2 * 0) / 2 - 1) = 1 / 2 := by
    rw [max_eq_left (by norm_num)]; norm_num
  have hm2 : max (((1 : ℝ) + 1 - 2 * 1) / 2) (3 * (1 + 1 - 2 * 1) / 2 - 1) = 0 := by
    rw [max_eq_left (by norm_num)]; norm_num
  linarith

end PeriodTwoBump

end OrderIso

namespace Group

/-- **Non-Bi-Orderability of `Homeo₊(ℝ)`**: the group `ℝ ≃o ℝ` of order automorphisms of `ℝ` is not
bi-orderable. -/
theorem not_isBiOrderable_orderIso_real : ¬ Group.IsBiOrderable (ℝ ≃o ℝ) := by
  intro hbi
  obtain ⟨l, hL, hR⟩ := Group.isBiOrderable_iff_exists_mulMono.mp hbi
  let _ := l
  have _ := hL
  have _ := hR
  exact OrderIso.not_commute_addRight_one_periodTwoBump
    (Commute.of_pow_left (by decide : 2 ≠ 0) OrderIso.commute_addRight_one_sq_periodTwoBump)

end Group
