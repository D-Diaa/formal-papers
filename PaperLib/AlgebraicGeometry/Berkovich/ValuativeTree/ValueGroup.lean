module

public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import Mathlib.RingTheory.Valuation.Quotient

/-!
# Additive Value Groups, Valuative Tree Orders, and Induced Valuations

This module develops foundational order-theoretic and valuation-theoretic infrastructure for
additive ring valuations `AddValuation A (WithTop Λ)`:

1. **Order-preserving additive homomorphisms (`OrderAddMonoidHom`)**:
   order-convexity of kernels (`ordConnected_ker`) and canonical lifts `withTopMap` to `WithTop`.
2. **Rooted valuative tree orders (`IsValuativeTreeOrder`)**:
   partially ordered types with `⊥` whose lower intervals are totally ordered, transfer across
   order isomorphisms, linear-order instance, and the non-example `Bool × Bool`.
3. **Value sets, value groups, corestriction, and pairwise differences (`AddValuation`)**:
   `valueSet`, `valueGroup`, `corestrict`, `toValueGroup`, `valueGroupSubtypeHom`,
   `untopValueGroup`, and `pairDiff`, together with the characterization of `valueGroup` as
   pairwise differences of finite values.
4. **Induced valuations on quotients, localizations, fraction rings, and residue fields**:
   `onQuot_mk`, `valueGroup_onQuot`, `quotientSupp`, `extendToLocalization`,
   `existsUnique_extendToLocalization`, `extendToFractionRing`, and `residueFieldValuation`.

## Main declarations

- `OrderAddMonoidHom.ordConnected_ker`, `OrderAddMonoidHom.withTopMap`: order-convexity of kernels
  and lifting `G →+o H` to `WithTop G →+o WithTop H`.
- `IsValuativeTreeOrder`: rooted partial orders with totally ordered lower intervals.
- `AddValuation.valueSet`, `AddValuation.valueGroup`, `AddValuation.corestrict`,
  `AddValuation.toValueGroup`, `AddValuation.valueGroupSubtypeHom`, `AddValuation.untopValueGroup`,
  `AddValuation.pairDiff`.
- `AddValuation.quotientSupp`, `AddValuation.extendToLocalization`,
  `AddValuation.extendToFractionRing`, `AddValuation.residueFieldValuation`.
-/

public section

namespace OrderAddMonoidHom

/-- The kernel of `φ : G →+o H` is an order-convex subset (`Set.OrdConnected`). -/
theorem ordConnected_ker {G H : Type*} [AddGroup G] [Preorder G] [AddZeroClass H] [PartialOrder H]
    (φ : G →+o H) : (φ.toAddMonoidHom.ker : Set G).OrdConnected :=
  ⟨fun _ hx _ hy _ hz ↦ AddMonoidHom.mem_ker.mpr <|
    le_antisymm ((OrderHomClass.mono φ hz.2).trans_eq (AddMonoidHom.mem_ker.mp hy))
      ((AddMonoidHom.mem_ker.mp hx).symm.trans_le (OrderHomClass.mono φ hz.1))⟩

section WithTop
variable {G H : Type*} [AddZeroClass G] [Preorder G] [AddZeroClass H] [Preorder H] (φ : G →+o H)

/-- Lift `φ : G →+o H` to `WithTop G →+o WithTop H` by sending `⊤` to `⊤`. -/
def withTopMap : WithTop G →+o WithTop H where
  toFun := WithTop.map φ
  map_zero' := by rw [← WithTop.coe_zero, WithTop.map_coe, map_zero, WithTop.coe_zero]
  map_add' x y := by cases x <;> cases y <;> simp [← WithTop.coe_add, map_add]
  monotone'
    | ⊤, ⊤, _ => le_rfl
    | ⊤, (b : G), h => absurd h (WithTop.not_top_le_coe b)
    | (_ : G), ⊤, _ => le_top
    | (_ : G), (_ : G), h => WithTop.coe_le_coe.mpr (OrderHomClass.mono φ (WithTop.coe_le_coe.mp h))

/-- The underlying function of `φ.withTopMap` is `WithTop.map φ`. -/
theorem withTopMap_def : ⇑φ.withTopMap = WithTop.map φ := (rfl)

/-- Evaluating `φ.withTopMap` at `x : WithTop G` returns `WithTop.map φ x`. -/
@[simp, grind =]
theorem withTopMap_apply (x : WithTop G) : φ.withTopMap x = WithTop.map φ x :=
  (rfl)

/-- `φ.withTopMap` preserves `⊤`. -/
theorem withTopMap_top : φ.withTopMap ⊤ = ⊤ := (rfl)
end WithTop
end OrderAddMonoidHom

section ValuativeTreeOrder

/-- A rooted *valuative tree order* on a partially ordered type `T` with `⊥` requires every lower
interval `{x : T | x ≤ z}` to be totally ordered. -/
class IsValuativeTreeOrder (T : Type*) [PartialOrder T] [OrderBot T] : Prop where
  /-- Any two elements below a common upper bound are comparable. -/
  le_total_of_le : ∀ ⦃x y z : T⦄, x ≤ z → y ≤ z → x ≤ y ∨ y ≤ x

/-- Characterization of `IsValuativeTreeOrder T` via comparability below a common upper bound. -/
@[grind =]
theorem isValuativeTreeOrder_iff (T : Type*) [PartialOrder T] [OrderBot T] :
    IsValuativeTreeOrder T ↔ ∀ ⦃x y z : T⦄, x ≤ z → y ≤ z → x ≤ y ∨ y ≤ x :=
  ⟨fun h ↦ h.le_total_of_le, fun h ↦ ⟨h⟩⟩

namespace IsValuativeTreeOrder

/-- Every linearly ordered type with a bottom element is a valuative tree order. -/
instance instOfLinearOrder (T : Type*) [LinearOrder T] [OrderBot T] :
    IsValuativeTreeOrder T where
  le_total_of_le _ _ _ _ _ := le_total _ _

variable {T : Type*} [PartialOrder T] [OrderBot T] [IsValuativeTreeOrder T]

/-- Upward propagation of incomparability along `x ≤ x'` and `y ≤ y'`. -/
theorem not_le_of_incomparable_of_le {x y x' y' : T} (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x)
    (hxx' : x ≤ x') (hyy' : y ≤ y') : ¬ x' ≤ y' :=
  fun hx'y' ↦ (le_total_of_le (hxx'.trans hx'y') hyy').elim hxy hyx

/-- Upward propagation of mutual incomparability. -/
theorem incomparable_of_incomparable_of_le {x y x' y' : T} (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x)
    (hxx' : x ≤ x') (hyy' : y ≤ y') : ¬ x' ≤ y' ∧ ¬ y' ≤ x' :=
  ⟨not_le_of_incomparable_of_le hxy hyx hxx' hyy', not_le_of_incomparable_of_le hyx hxy hyy' hxx'⟩

/-- Two incomparable elements in a valuative tree order admit no common upper bound. -/
theorem not_exists_le_and_le_of_incomparable {x y : T} (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x) :
    ¬ ∃ z : T, x ≤ z ∧ y ≤ z := fun ⟨_, hxz, hyz⟩ ↦ (le_total_of_le hxz hyz).elim hxy hyx
end IsValuativeTreeOrder

namespace OrderIso

/-- Transfer of `IsValuativeTreeOrder` across an order isomorphism `T₁ ≃o T₂`. -/
theorem isValuativeTreeOrder_iff {T₁ T₂ : Type*} [PartialOrder T₁] [OrderBot T₁]
    [PartialOrder T₂] [OrderBot T₂] (e : T₁ ≃o T₂) :
    IsValuativeTreeOrder T₁ ↔ IsValuativeTreeOrder T₂ := by
  simp only [_root_.isValuativeTreeOrder_iff]
  exact ⟨fun h _ _ _ hxz hyz ↦ by simpa using h (e.symm.monotone hxz) (e.symm.monotone hyz),
    fun h _ _ _ hxz hyz ↦ by simpa using h (e.monotone hxz) (e.monotone hyz)⟩
end OrderIso

/-- Negative witness for `IsValuativeTreeOrder`: `Bool × Bool` is not a valuative tree order. -/
theorem not_isValuativeTreeOrder_bool_prod : ¬ IsValuativeTreeOrder (Bool × Bool) := fun h ↦
  (@IsValuativeTreeOrder.le_total_of_le _ _ _ h (true, false) (false, true) (true, true)
    (by decide) (by decide)).elim (by decide) (by decide)
end ValuativeTreeOrder

namespace AddValuation

section GeneralSupp
variable {R Γ₀ : Type*} [CommRing R] [LinearOrderedAddCommMonoidWithTop Γ₀]

/-- The support ideal of an additive valuation with values in a nontrivial target is prime. -/
instance instIsPrimeSupp [Nontrivial Γ₀] (v : AddValuation R Γ₀) : v.supp.IsPrime := by
  obtain ⟨x, y, h⟩ := ‹Nontrivial Γ₀›
  have : Nontrivial (Multiplicative Γ₀ᵒᵈ) := ⟨.ofAdd (.toDual x), .ofAdd (.toDual y),
    fun heq ↦ h (OrderDual.toDual.injective (Multiplicative.ofAdd.injective heq))⟩
  exact inferInstanceAs (toValuation v).supp.IsPrime

/-- Evaluating `v.onQuot hJ` on `Ideal.Quotient.mk J a` returns `v a`. -/
@[simp]
theorem onQuot_mk (v : AddValuation R Γ₀) {J : Ideal R} (hJ : J ≤ v.supp) (a : R) :
    v.onQuot hJ (Ideal.Quotient.mk J a) = v a := (rfl)
end GeneralSupp

section LiftSubgroupAux
variable {Λ : Type*} [AddCommGroup Λ] {H : AddSubgroup Λ}
private def liftAddSubgroup : (x : WithTop Λ) → (∀ γ : Λ, x = ↑γ → γ ∈ H) → WithTop H
  | ⊤, _ => ⊤
  | (γ : Λ), h => ↑(⟨γ, h γ rfl⟩ : H)

private theorem map_val_liftAddSubgroup (x : WithTop Λ) (hx : ∀ γ : Λ, x = ↑γ → γ ∈ H) :
    WithTop.map (Subtype.val : H → Λ) (liftAddSubgroup x hx) = x := by cases x <;> rfl

private theorem map_val_eq_iff {x y : WithTop H} :
    WithTop.map (Subtype.val : H → Λ) x = WithTop.map Subtype.val y ↔ x = y := by
  cases x <;> cases y <;> simp

private theorem map_val_add (x y : WithTop H) :
    WithTop.map (Subtype.val : H → Λ) (x + y) =
      WithTop.map Subtype.val x + WithTop.map Subtype.val y := by cases x <;> cases y <;> rfl

private theorem map_val_le_iff [LinearOrder Λ] {x y : WithTop H} :
    WithTop.map (Subtype.val : H → Λ) x ≤ WithTop.map Subtype.val y ↔ x ≤ y := by
  cases x <;> cases y <;> simp
end LiftSubgroupAux

section ValueGroupAndInduced
variable {A Λ : Type*} [CommRing A] [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ]
  (μ : AddValuation A (WithTop Λ))

/-- The set `{γ : Λ | ∃ a : A, μ a = γ}` of finite values of `μ : AddValuation A (WithTop Λ)`. -/
def valueSet : Set Λ := {γ : Λ | ∃ a : A, μ a = (γ : WithTop Λ)}

/-- Definitional unfolding of `μ.valueSet`. -/
theorem valueSet_def : μ.valueSet = {γ : Λ | ∃ a : A, μ a = (γ : WithTop Λ)} := (rfl)

/-- Membership in `μ.valueSet` is equivalent to being a finite value `μ a` for some `a : A`. -/
@[simp, grind =]
theorem mem_valueSet_iff (γ : Λ) :
    γ ∈ μ.valueSet ↔ ∃ a : A, μ a = (γ : WithTop Λ) := Iff.rfl

/-- The image of `μ.valueSet` in `WithTop Λ` equals `μ '' (μ.supp : Set A)ᶜ`. -/
theorem coe_image_valueSet : ((↑) : Λ → WithTop Λ) '' μ.valueSet = μ '' (μ.supp : Set A)ᶜ := by
  ext x; simp only [Set.mem_image, mem_valueSet_iff, Set.mem_compl_iff, SetLike.mem_coe,
    mem_supp_iff]
  refine ⟨fun ⟨_, ⟨a, ha⟩, hx⟩ ↦ ⟨a, ha ▸ WithTop.coe_ne_top, ha.trans hx⟩, fun ⟨a, ha, hx⟩ ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.mp ha; exact ⟨γ, ⟨a, hγ.symm⟩, hγ.trans hx⟩

/-- Zero belongs to `μ.valueSet` as the valuation of `1`. -/
theorem zero_mem_valueSet : (0 : Λ) ∈ μ.valueSet := ⟨1, μ.map_one⟩

/-- `μ.valueSet` is closed under addition via ring multiplication. -/
theorem add_mem_valueSet {γ δ : Λ} (hγ : γ ∈ μ.valueSet) (hδ : δ ∈ μ.valueSet) :
    γ + δ ∈ μ.valueSet := by
  rcases hγ with ⟨a, ha⟩; rcases hδ with ⟨b, hb⟩
  exact ⟨a * b, by rw [μ.map_mul, ha, hb, WithTop.coe_add]⟩

/-- The additive value group of `μ : AddValuation A (WithTop Λ)`, generated by `μ.valueSet`. -/
def valueGroup : AddSubgroup Λ := AddSubgroup.closure μ.valueSet

/-- Definitional unfolding of `μ.valueGroup` as `AddSubgroup.closure μ.valueSet`. -/
theorem valueGroup_def : μ.valueGroup = AddSubgroup.closure μ.valueSet := (rfl)

/-- Every finite value in `μ.valueSet` belongs to `μ.valueGroup`. -/
theorem subset_valueGroup : μ.valueSet ⊆ (μ.valueGroup : Set Λ) := AddSubgroup.subset_closure

/-- If `μ a = (γ : WithTop Λ)`, then `γ ∈ μ.valueGroup`. -/
theorem mem_valueGroup_of_eq_coe {a : A} {γ : Λ} (h : μ a = (γ : WithTop Λ)) : γ ∈ μ.valueGroup :=
  μ.subset_valueGroup ⟨a, h⟩

/-- An element `x : Λ` lies in `μ.valueGroup` iff `x = γ - δ` for `γ, δ ∈ μ.valueSet`. -/
theorem mem_valueGroup_iff_exists_sub (x : Λ) :
    x ∈ μ.valueGroup ↔ ∃ γ ∈ μ.valueSet, ∃ δ ∈ μ.valueSet, x = γ - δ := by
  let H : AddSubgroup Λ :=
    { carrier := {y : Λ | ∃ γ ∈ μ.valueSet, ∃ δ ∈ μ.valueSet, y = γ - δ}
      zero_mem' := ⟨0, μ.zero_mem_valueSet, 0, μ.zero_mem_valueSet, (sub_self 0).symm⟩
      add_mem' := by
        rintro _ _ ⟨γ₁, hγ₁, δ₁, hδ₁, rfl⟩ ⟨γ₂, hγ₂, δ₂, hδ₂, rfl⟩
        exact ⟨γ₁ + γ₂, μ.add_mem_valueSet hγ₁ hγ₂, δ₁ + δ₂, μ.add_mem_valueSet hδ₁ hδ₂, by abel⟩
      neg_mem' := fun ⟨γ, hγ, δ, hδ, h⟩ ↦ ⟨δ, hδ, γ, hγ, h ▸ neg_sub γ δ⟩ }
  have hle : μ.valueGroup ≤ H := (AddSubgroup.closure_le H).mpr fun γ hγ ↦
    ⟨γ, hγ, 0, μ.zero_mem_valueSet, (sub_zero γ).symm⟩
  exact ⟨fun hx ↦ hle hx, fun ⟨_, hγ, _, hδ, h⟩ ↦
    h ▸ μ.valueGroup.sub_mem (μ.subset_valueGroup hγ) (μ.subset_valueGroup hδ)⟩

/-- Corestriction of `μ` to any additive subgroup `H ≤ Λ` containing `μ.valueSet`. -/
def corestrict (H : AddSubgroup Λ) (hH : μ.valueSet ⊆ H) : AddValuation A (WithTop H) :=
  AddValuation.of (fun a ↦ liftAddSubgroup (μ a) fun _ hγ ↦ hH ⟨a, hγ⟩)
    (by rw [← map_val_eq_iff, map_val_liftAddSubgroup, μ.map_zero, WithTop.map_top])
    (by rw [← map_val_eq_iff, map_val_liftAddSubgroup, μ.map_one]; rfl)
    (fun a b ↦ by
      rw [min_le_iff]; simp_rw [← map_val_le_iff, map_val_liftAddSubgroup]; exact μ.map_add' a b)
    (fun a b ↦ by
      rw [← map_val_eq_iff, map_val_add, map_val_liftAddSubgroup, map_val_liftAddSubgroup,
        map_val_liftAddSubgroup, μ.map_mul])

/-- Pushing `μ.corestrict H hH a` back to `WithTop Λ` via `Subtype.val` recovers `μ a`. -/
@[simp]
theorem map_val_corestrict (H : AddSubgroup Λ) (hH : μ.valueSet ⊆ H) (a : A) :
    WithTop.map Subtype.val (μ.corestrict H hH a) = μ a := map_val_liftAddSubgroup (μ a) _

/-- `μ.corestrict H hH a = ⊤` iff `μ a = ⊤`. -/
@[simp]
theorem corestrict_eq_top_iff (H : AddSubgroup Λ) (hH : μ.valueSet ⊆ H) (a : A) :
    μ.corestrict H hH a = ⊤ ↔ μ a = ⊤ := by
  rw [← μ.map_val_corestrict H hH a, WithTop.map_eq_top_iff]

/-- `μ.corestrict H hH a = x` iff `μ a = x.1` in `WithTop Λ`. -/
@[simp]
theorem corestrict_eq_coe_iff (H : AddSubgroup Λ) (hH : μ.valueSet ⊆ H) (a : A) (x : H) :
    μ.corestrict H hH a = (x : WithTop H) ↔ μ a = (x.1 : WithTop Λ) := by
  rw [← map_val_eq_iff, μ.map_val_corestrict, WithTop.map_coe]

/-- Corestriction of `μ : AddValuation A (WithTop Λ)` to `WithTop μ.valueGroup`. -/
def toValueGroup : AddValuation A (WithTop μ.valueGroup) :=
  μ.corestrict μ.valueGroup μ.subset_valueGroup

/-- Definitional unfolding of `μ.toValueGroup`. -/
theorem toValueGroup_def : μ.toValueGroup = μ.corestrict μ.valueGroup μ.subset_valueGroup := (rfl)

/-- The canonical ordered additive homomorphism `WithTop μ.valueGroup →+o WithTop Λ`. -/
def valueGroupSubtypeHom : WithTop μ.valueGroup →+o WithTop Λ :=
  OrderAddMonoidHom.withTopMap
    { toAddMonoidHom := μ.valueGroup.subtype, monotone' := fun _ _ h ↦ h }

/-- The underlying function of `μ.valueGroupSubtypeHom` is `WithTop.map μ.valueGroup.subtype`. -/
theorem valueGroupSubtypeHom_def : ⇑μ.valueGroupSubtypeHom = WithTop.map μ.valueGroup.subtype :=
  (rfl)

/-- Evaluating `μ.valueGroupSubtypeHom` at `x` returns `WithTop.map Subtype.val x`. -/
@[simp, grind =]
theorem valueGroupSubtypeHom_apply (x : WithTop μ.valueGroup) :
    μ.valueGroupSubtypeHom x = WithTop.map Subtype.val x := (rfl)

/-- `μ.valueGroupSubtypeHom` preserves `⊤`. -/
theorem valueGroupSubtypeHom_top : μ.valueGroupSubtypeHom ⊤ = ⊤ := (rfl)

/-- Pushing `μ.toValueGroup a` back to `WithTop Λ` via `Subtype.val` recovers `μ a`. -/
@[simp]
theorem map_subtype_toValueGroup (a : A) :
    WithTop.map Subtype.val (μ.toValueGroup a) = μ a :=
  μ.map_val_corestrict μ.valueGroup μ.subset_valueGroup a

/-- Mapping `μ.toValueGroup` along `μ.valueGroupSubtypeHom` recovers `μ`. -/
@[simp]
theorem map_valueGroupSubtypeHom_toValueGroup :
    μ.toValueGroup.map μ.valueGroupSubtypeHom μ.valueGroupSubtypeHom_top = μ :=
  ext μ.map_subtype_toValueGroup

/-- `μ.toValueGroup a = ⊤` iff `μ a = ⊤`. -/
@[simp]
theorem toValueGroup_eq_top_iff (a : A) : μ.toValueGroup a = ⊤ ↔ μ a = ⊤ :=
  μ.corestrict_eq_top_iff _ _ a

/-- `μ.toValueGroup` reflects and preserves `≤` compared to `μ`. -/
@[simp]
theorem toValueGroup_le_toValueGroup_iff (a b : A) :
    μ.toValueGroup a ≤ μ.toValueGroup b ↔ μ a ≤ μ b := by
  rw [← map_val_le_iff, μ.map_subtype_toValueGroup, μ.map_subtype_toValueGroup]

/-- `μ.toValueGroup` reflects and preserves `<` compared to `μ`. -/
@[simp]
theorem toValueGroup_lt_toValueGroup_iff (a b : A) :
    μ.toValueGroup a < μ.toValueGroup b ↔ μ a < μ b :=
  lt_iff_lt_of_le_iff_le (μ.toValueGroup_le_toValueGroup_iff b a)

/-- `μ.toValueGroup` reflects and preserves equality compared to `μ`. -/
@[simp]
theorem toValueGroup_eq_toValueGroup_iff (a b : A) :
    μ.toValueGroup a = μ.toValueGroup b ↔ μ a = μ b := by
  rw [← map_val_eq_iff, μ.map_subtype_toValueGroup, μ.map_subtype_toValueGroup]

/-- Corestricting `μ` to its value group preserves its support ideal. -/
@[simp]
theorem supp_toValueGroup : μ.toValueGroup.supp = μ.supp := by
  ext a; simp only [mem_supp_iff, toValueGroup_eq_top_iff]

/-- Extract the finite value of `μ` at `a : ↥μ.supp.primeCompl` as an element of `μ.valueGroup`. -/
def untopValueGroup (a : ↥μ.supp.primeCompl) : μ.valueGroup :=
  have ha : μ a.1 ≠ ⊤ := mt (μ.mem_supp_iff a.1).mpr a.2
  ⟨(μ a.1).untop ha, μ.subset_valueGroup ⟨a.1, (WithTop.coe_untop (μ a.1) ha).symm⟩⟩

/-- Coercing `μ.untopValueGroup a` to `Λ` equals `(μ a.1).untop _`. -/
theorem untopValueGroup_def (a : ↥μ.supp.primeCompl) :
    (μ.untopValueGroup a : Λ) = (μ a.1).untop (mt (μ.mem_supp_iff a.1).mpr a.2) := (rfl)

/-- Coercing `μ.untopValueGroup a` into `WithTop Λ` recovers `μ a.1`. -/
@[simp]
theorem coe_untopValueGroup (a : ↥μ.supp.primeCompl) :
    ((μ.untopValueGroup a : Λ) : WithTop Λ) = μ a.1 :=
  WithTop.coe_untop (μ a.1) (mt (μ.mem_supp_iff a.1).mpr a.2)

/-- An element `x : μ.valueGroup` equals `μ.untopValueGroup a` iff its coercion equals `μ a.1`. -/
theorem eq_untopValueGroup_iff (a : ↥μ.supp.primeCompl) (x : μ.valueGroup) :
    x = μ.untopValueGroup a ↔ ((x : Λ) : WithTop Λ) = μ a.1 := by
  rw [← μ.coe_untopValueGroup a, WithTop.coe_inj, Subtype.ext_iff]

/-- Coercing `μ.untopValueGroup a` into `WithTop μ.valueGroup` recovers `μ.toValueGroup a.1`. -/
@[simp]
theorem coe_toValueGroup_untopValueGroup (a : ↥μ.supp.primeCompl) :
    (μ.untopValueGroup a : WithTop μ.valueGroup) = μ.toValueGroup a.1 := by
  rw [← map_val_eq_iff, μ.map_subtype_toValueGroup]; exact μ.coe_untopValueGroup a

/-- `μ.untopValueGroup` maps `1` to `0`. -/
@[simp]
theorem untopValueGroup_one : μ.untopValueGroup 1 = 0 := by
  ext; rw [← WithTop.coe_inj, coe_untopValueGroup, Submonoid.coe_one, μ.map_one,
    AddSubgroup.coe_zero, WithTop.coe_zero]

/-- `μ.untopValueGroup` converts multiplication in `↥μ.supp.primeCompl` into addition. -/
@[simp]
theorem untopValueGroup_mul (a b : ↥μ.supp.primeCompl) :
    μ.untopValueGroup (a * b) = μ.untopValueGroup a + μ.untopValueGroup b := by
  ext; rw [← WithTop.coe_inj, AddSubgroup.coe_add, WithTop.coe_add, coe_untopValueGroup,
    coe_untopValueGroup, coe_untopValueGroup, Submonoid.coe_mul, μ.map_mul]

/-- Order comparison on `μ.untopValueGroup` agrees with order comparison under `μ`. -/
theorem untopValueGroup_le_iff (a b : ↥μ.supp.primeCompl) :
    μ.untopValueGroup a ≤ μ.untopValueGroup b ↔ μ a.1 ≤ μ b.1 := by
  rw [← Subtype.coe_le_coe, ← WithTop.coe_le_coe, coe_untopValueGroup, coe_untopValueGroup]

/-- Pairwise valuation difference `μ(a) - μ(b) ∈ μ.valueGroup` on `(↥μ.supp.primeCompl)²`. -/
def pairDiff (p : ↥μ.supp.primeCompl × ↥μ.supp.primeCompl) : μ.valueGroup :=
  μ.untopValueGroup p.1 - μ.untopValueGroup p.2

/-- Definitional unfolding of `μ.pairDiff`. -/
theorem pairDiff_def : μ.pairDiff = fun p ↦ μ.untopValueGroup p.1 - μ.untopValueGroup p.2 := (rfl)

/-- Evaluating `μ.pairDiff` at `p` returns `μ.untopValueGroup p.1 - μ.untopValueGroup p.2`. -/
@[simp, grind =]
theorem pairDiff_apply (p : ↥μ.supp.primeCompl × ↥μ.supp.primeCompl) :
    μ.pairDiff p = μ.untopValueGroup p.1 - μ.untopValueGroup p.2 := (rfl)

/-- `μ.pairDiff` converts componentwise multiplication into addition in `μ.valueGroup`. -/
theorem pairDiff_mul (p q : ↥μ.supp.primeCompl × ↥μ.supp.primeCompl) :
    μ.pairDiff (p * q) = μ.pairDiff p + μ.pairDiff q := by
  simp only [pairDiff_apply, Prod.fst_mul, Prod.snd_mul, untopValueGroup_mul]; abel

/-- Every element of `μ.valueGroup` is a pairwise difference `μ.pairDiff (a, b)`. -/
theorem pairDiff_surjective : Function.Surjective μ.pairDiff := by
  rintro ⟨x, hx⟩
  rcases (μ.mem_valueGroup_iff_exists_sub x).mp hx with ⟨γ, ⟨a, ha⟩, δ, ⟨b, hb⟩, rfl⟩
  have ha' : a ∈ μ.supp.primeCompl := mt (μ.mem_supp_iff a).mp (ha ▸ WithTop.coe_ne_top)
  have hb' : b ∈ μ.supp.primeCompl := mt (μ.mem_supp_iff b).mp (hb ▸ WithTop.coe_ne_top)
  refine ⟨(⟨a, ha'⟩, ⟨b, hb'⟩), Subtype.ext ?_⟩
  rw [pairDiff_apply, AddSubgroup.coe_sub,
    WithTop.coe_inj.mp ((μ.coe_untopValueGroup ⟨a, ha'⟩).trans ha),
    WithTop.coe_inj.mp ((μ.coe_untopValueGroup ⟨b, hb'⟩).trans hb)]

/-- Order comparison of pairwise valuation differences via cross-multiplication in `A`. -/
theorem pairDiff_le_iff (a₁ b₁ a₂ b₂ : ↥μ.supp.primeCompl) :
    μ.pairDiff (a₁, b₁) ≤ μ.pairDiff (a₂, b₂) ↔ μ (a₁.1 * b₂.1) ≤ μ (a₂.1 * b₁.1) := by
  rw [pairDiff_apply, pairDiff_apply, sub_le_sub_iff, ← untopValueGroup_mul,
    ← untopValueGroup_mul, untopValueGroup_le_iff, Submonoid.coe_mul, Submonoid.coe_mul]

/-- Descending `μ` to `A ⧸ J` for any `J ≤ μ.supp` preserves `valueGroup`. -/
@[simp]
theorem valueGroup_onQuot {J : Ideal A} (hJ : J ≤ μ.supp) :
    (μ.onQuot hJ).valueGroup = μ.valueGroup := by
  have hv : (μ.onQuot hJ).valueSet = μ.valueSet := by
    ext γ; simp only [mem_valueSet_iff]
    refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ⟨Ideal.Quotient.mk J a, ha⟩⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q; exact ⟨a, hq⟩
  rw [valueGroup_def, valueGroup_def, hv]

/-- The additive valuation induced by `μ` on the integral domain `A ⧸ μ.supp`. -/
def quotientSupp : AddValuation (A ⧸ μ.supp) (WithTop Λ) := μ.onQuot le_rfl

/-- Definitional unfolding of `μ.quotientSupp`. -/
theorem quotientSupp_def : μ.quotientSupp = μ.onQuot le_rfl := (rfl)

/-- Evaluating `μ.quotientSupp` on `Ideal.Quotient.mk μ.supp a` returns `μ a`. -/
@[simp, grind =]
theorem quotientSupp_mk (a : A) :
    μ.quotientSupp (Ideal.Quotient.mk μ.supp a) = μ a := (rfl)

/-- Pulling `μ.quotientSupp` back along the quotient map recovers `μ`. -/
@[simp]
theorem comap_quotientSupp : μ.quotientSupp.comap (Ideal.Quotient.mk μ.supp) = μ :=
  μ.onQuot_comap_eq le_rfl

/-- The quotient valuation `μ.quotientSupp` on `A ⧸ μ.supp` has trivial support `⊥`. -/
@[simp]
theorem supp_quotientSupp : μ.quotientSupp.supp = ⊥ := by
  rw [quotientSupp_def, μ.supp_quot le_rfl]; exact Ideal.map_quotient_self μ.supp

/-- The quotient valuation `μ.quotientSupp` has the same value group as `μ`. -/
@[simp]
theorem valueGroup_quotientSupp : μ.quotientSupp.valueGroup = μ.valueGroup :=
  μ.valueGroup_onQuot le_rfl
end ValueGroupAndInduced

section ComapAndField
variable {A B K Λ : Type*} [CommRing A] [CommRing B] [Field K]
  [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ]

/-- Pulling an additive valuation back along `f : A →+* B` maps `valueSet` into `μ.valueSet`. -/
theorem valueSet_comap_subset (f : A →+* B) (μ : AddValuation B (WithTop Λ)) :
    (μ.comap f).valueSet ⊆ μ.valueSet := fun _ ⟨a, ha⟩ ↦ ⟨f a, ha⟩

/-- Pulling an additive valuation back along `f : A →+* B` yields a subgroup of `μ.valueGroup`. -/
theorem valueGroup_comap_le (f : A →+* B) (μ : AddValuation B (WithTop Λ)) :
    (μ.comap f).valueGroup ≤ μ.valueGroup := AddSubgroup.closure_mono (valueSet_comap_subset f μ)

/-- Every additive valuation on a field `K` has trivial support ideal `⊥`. -/
@[simp]
theorem supp_eq_bot (v : AddValuation K (WithTop Λ)) : v.supp = ⊥ := by
  ext x; simp only [mem_supp_iff, top_iff, Ideal.mem_bot]

/-- Over a field `K`, the underlying set of `v.valueGroup` coincides with `v.valueSet`. -/
@[simp]
theorem coe_valueGroup_eq_valueSet (v : AddValuation K (WithTop Λ)) :
    (v.valueGroup : Set Λ) = v.valueSet := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) v.subset_valueGroup
  rcases (v.mem_valueGroup_iff_exists_sub x).mp hx with ⟨_, ⟨a, ha⟩, _, ⟨b, hb⟩, rfl⟩
  exact ⟨a / b, by rw [v.map_div, ha, hb]; rfl⟩

/-- Over a field `K`, `γ ∈ v.valueGroup` iff `γ = v a` for some nonzero `a : K`. -/
@[grind =]
theorem mem_valueGroup_field_iff (v : AddValuation K (WithTop Λ)) (γ : Λ) :
    γ ∈ v.valueGroup ↔ ∃ a : K, a ≠ 0 ∧ v a = (γ : WithTop Λ) := by
  rw [← SetLike.mem_coe, coe_valueGroup_eq_valueSet, mem_valueSet_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, v.ne_top_iff.mp (ha ▸ WithTop.coe_ne_top), ha⟩,
    fun ⟨a, _, ha⟩ ↦ ⟨a, ha⟩⟩
end ComapAndField

section Localization
variable {A Λ : Type*} [CommRing A] [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ]
  (μ : AddValuation A (WithTop Λ)) {S : Submonoid A} (hS : S ≤ μ.supp.primeCompl)
  (B : Type*) [CommRing B] [Algebra A B] [IsLocalization S B]

/-- Extend `μ : AddValuation A (WithTop Λ)` to any localization `B` at `S ≤ μ.supp.primeCompl`. -/
noncomputable def extendToLocalization : AddValuation B (WithTop Λ) :=
  ofValuation (Valuation.extendToLocalization (toValuation μ) hS B)

/-- Definitional unfolding of `μ.extendToLocalization hS B`. -/
theorem extendToLocalization_def :
    μ.extendToLocalization hS B =
      ofValuation (Valuation.extendToLocalization (toValuation μ) hS B) := (rfl)

/-- Evaluating `μ.extendToLocalization hS B` on a fraction `IsLocalization.mk' B a s` gives
`μ a - μ s`. -/
@[simp]
theorem extendToLocalization_mk' (a : A) (s : S) :
    μ.extendToLocalization hS B (IsLocalization.mk' B a s) = μ a - μ s := by
  rw [extendToLocalization_def, ofValuation_apply]
  exact (congrArg (fun x ↦ OrderDual.ofDual (Multiplicative.toAdd x))
    (Valuation.extendToLocalization_mk' (toValuation μ) hS B a s)).trans
    (sub_eq_add_neg (μ a) (μ s)).symm

/-- Evaluating `μ.extendToLocalization hS B` on `algebraMap A B a` returns `μ a`. -/
@[simp]
theorem extendToLocalization_algebraMap (a : A) :
    μ.extendToLocalization hS B (algebraMap A B a) = μ a :=
  Valuation.extendToLocalization_apply_map_apply (toValuation μ) hS B a

/-- Pulling `μ.extendToLocalization hS B` back along `algebraMap A B` recovers `μ`. -/
@[simp]
theorem comap_extendToLocalization :
    (μ.extendToLocalization hS B).comap (algebraMap A B) = μ :=
  ext (μ.extendToLocalization_algebraMap hS B)

/-- Any additive valuation on the localization `B` pulling back to `μ` equals
`μ.extendToLocalization hS B`. -/
theorem eq_extendToLocalization_of_comap_eq {ω : AddValuation B (WithTop Λ)}
    (hω : ω.comap (algebraMap A B) = μ) : ω = μ.extendToLocalization hS B := by
  ext x; obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective S x; rw [extendToLocalization_mk']
  have hω_app (c : A) : ω (algebraMap A B c) = μ c := DFunLike.congr_fun hω c
  have hmul : ω (IsLocalization.mk' B a s) + μ s = μ a := by
    have h1 := congrArg ω (IsLocalization.mk'_spec B a s); rwa [ω.map_mul, hω_app, hω_app] at h1
  obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.mp (mt (μ.mem_supp_iff s).mpr (hS s.2))
  cases hmk : ω (IsLocalization.mk' B a s) using WithTop.recTopCoe with
  | top => rw [hmk, top_add] at hmul; rw [← hmul, ← hγ]; rfl
  | coe β =>
    rw [hmk, ← hγ, ← WithTop.coe_add] at hmul
    rw [← hmul, ← hγ, ← WithTop.LinearOrderedAddCommGroup.coe_sub, add_sub_cancel_right]

/-- `μ.extendToLocalization hS B` is the unique additive valuation on `B` pulling back to `μ`. -/
theorem existsUnique_extendToLocalization (hS : S ≤ μ.supp.primeCompl)
    (B' : Type*) [CommRing B'] [Algebra A B'] [IsLocalization S B'] :
    ∃! ω : AddValuation B' (WithTop Λ), ω.comap (algebraMap A B') = μ :=
  ⟨μ.extendToLocalization hS B', μ.comap_extendToLocalization hS B',
    fun _ hω ↦ μ.eq_extendToLocalization_of_comap_eq hS B' hω⟩

/-- Extending `μ` to a localization `B` at `S ≤ μ.supp.primeCompl` preserves `valueGroup`. -/
@[simp]
theorem valueGroup_extendToLocalization :
    (μ.extendToLocalization hS B).valueGroup = μ.valueGroup := by
  refine le_antisymm ((AddSubgroup.closure_le _).mpr ?_) ?_
  · rintro γ ⟨x, hx⟩; obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective S x
    rw [extendToLocalization_mk'] at hx
    obtain ⟨δ, hδ⟩ := WithTop.ne_top_iff_exists.mp (mt (μ.mem_supp_iff s).mpr (hS s.2))
    obtain ⟨α, hα⟩ := WithTop.ne_top_iff_exists.mp
      (fun ha_top : μ a = ⊤ ↦ WithTop.top_ne_coe (by rwa [ha_top, ← hδ] at hx))
    rw [← hα, ← hδ, ← WithTop.LinearOrderedAddCommGroup.coe_sub, WithTop.coe_inj] at hx
    exact hx ▸ μ.valueGroup.sub_mem (μ.mem_valueGroup_of_eq_coe hα.symm)
      (μ.mem_valueGroup_of_eq_coe hδ.symm)
  · simpa [comap_extendToLocalization] using
      valueGroup_comap_le (algebraMap A B) (μ.extendToLocalization hS B)
end Localization

section Domain
variable {D Λ : Type*} [CommRing D] [IsDomain D]
  [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ]
  (ν : AddValuation D (WithTop Λ)) (hν : ν.supp = ⊥)
  (K : Type*) [Field K] [Algebra D K] [IsFractionRing D K]

/-- Extend an additive valuation `ν` (`ν.supp = ⊥`) on a domain `D` to a fraction field `K`. -/
noncomputable def extendToFractionRing : AddValuation K (WithTop Λ) :=
  ν.extendToLocalization
    (fun _ hd h0 ↦ nonZeroDivisors.ne_zero hd (Ideal.mem_bot.mp (hν ▸ h0))) K

/-- Definitional unfolding of `ν.extendToFractionRing hν K`. -/
theorem extendToFractionRing_def :
    ν.extendToFractionRing hν K =
      ν.extendToLocalization
        (fun _ hd h0 ↦ nonZeroDivisors.ne_zero hd (Ideal.mem_bot.mp (hν ▸ h0))) K := (rfl)

/-- Evaluating `ν.extendToFractionRing hν K` on `IsLocalization.mk' K a s` gives `ν a - ν s`. -/
theorem extendToFractionRing_mk' (a : D) (s : nonZeroDivisors D) :
    ν.extendToFractionRing hν K (IsLocalization.mk' K a s) = ν a - ν s :=
  ν.extendToLocalization_mk' _ K a s

/-- Evaluating `ν.extendToFractionRing hν K` on `algebraMap D K a` returns `ν a`. -/
@[simp]
theorem extendToFractionRing_algebraMap (a : D) :
    ν.extendToFractionRing hν K (algebraMap D K a) = ν a :=
  ν.extendToLocalization_algebraMap _ K a

/-- Pulling `ν.extendToFractionRing hν K` back along `algebraMap D K` recovers `ν`. -/
@[simp]
theorem comap_extendToFractionRing :
    (ν.extendToFractionRing hν K).comap (algebraMap D K) = ν := ν.comap_extendToLocalization _ K

/-- The fraction-field extension of `ν` has trivial support ideal `⊥`. -/
theorem supp_extendToFractionRing : (ν.extendToFractionRing hν K).supp = ⊥ := supp_eq_bot _

/-- Extending `ν` to a fraction field `K` preserves its value group. -/
@[simp]
theorem valueGroup_extendToFractionRing :
    (ν.extendToFractionRing hν K).valueGroup = ν.valueGroup := ν.valueGroup_extendToLocalization _ K
end Domain

section ResidueFieldValuation
variable {A Λ : Type*} [CommRing A] [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ]
  (μ : AddValuation A (WithTop Λ))

/-- The canonical additive valuation induced by `μ` on `FractionRing (A ⧸ μ.supp)`. -/
noncomputable def residueFieldValuation : AddValuation (FractionRing (A ⧸ μ.supp)) (WithTop Λ) :=
  μ.quotientSupp.extendToFractionRing μ.supp_quotientSupp (FractionRing (A ⧸ μ.supp))

/-- Definitional unfolding of `μ.residueFieldValuation`. -/
theorem residueFieldValuation_def :
    μ.residueFieldValuation =
      μ.quotientSupp.extendToFractionRing μ.supp_quotientSupp (FractionRing (A ⧸ μ.supp)) := (rfl)

/-- Evaluating `μ.residueFieldValuation` on `algebraMap _ _ x` returns `μ.quotientSupp x`. -/
@[simp]
theorem residueFieldValuation_algebraMap (x : A ⧸ μ.supp) :
    μ.residueFieldValuation (algebraMap (A ⧸ μ.supp) (FractionRing (A ⧸ μ.supp)) x) =
      μ.quotientSupp x :=
  μ.quotientSupp.extendToFractionRing_algebraMap μ.supp_quotientSupp (FractionRing (A ⧸ μ.supp)) x

/-- Evaluating `μ.residueFieldValuation` on a fraction `mk' x s` gives
`μ.quotientSupp x - μ.quotientSupp s`. -/
theorem residueFieldValuation_mk' (x : A ⧸ μ.supp) (s : nonZeroDivisors (A ⧸ μ.supp)) :
    μ.residueFieldValuation (IsLocalization.mk' (FractionRing (A ⧸ μ.supp)) x s) =
      μ.quotientSupp x - μ.quotientSupp s :=
  μ.quotientSupp.extendToFractionRing_mk' μ.supp_quotientSupp (FractionRing (A ⧸ μ.supp)) x s

/-- Evaluating `μ.residueFieldValuation` on a fraction of quotient classes `(mk a) / (mk s)` gives
`μ a - μ s.1`. -/
theorem residueFieldValuation_mk'_quotient (a : A) (s : ↥μ.supp.primeCompl) :
    μ.residueFieldValuation (IsLocalization.mk' (FractionRing (A ⧸ μ.supp))
      (Ideal.Quotient.mk μ.supp a)
      ⟨Ideal.Quotient.mk μ.supp s.1,
        mem_nonZeroDivisors_of_ne_zero fun h0 ↦ s.2 (Ideal.Quotient.eq_zero_iff_mem.mp h0)⟩) =
      μ a - μ s.1 := by rw [residueFieldValuation_mk', quotientSupp_mk, quotientSupp_mk]

/-- The induced valuation on `FractionRing (A ⧸ μ.supp)` has trivial support. -/
theorem supp_residueFieldValuation : μ.residueFieldValuation.supp = ⊥ := supp_eq_bot _

/-- The induced valuation on `FractionRing (A ⧸ μ.supp)` has the same value group as `μ`. -/
@[simp]
theorem valueGroup_residueFieldValuation :
    μ.residueFieldValuation.valueGroup = μ.valueGroup := by
  rw [residueFieldValuation_def, valueGroup_extendToFractionRing, valueGroup_quotientSupp]
end ResidueFieldValuation

end AddValuation
