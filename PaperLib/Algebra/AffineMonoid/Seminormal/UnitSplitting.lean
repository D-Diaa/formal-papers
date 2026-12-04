module

public import PaperLib.Algebra.AffineMonoid.Seminormal.Basic

/-!
# Unit-Group Splitting of Affine Monoids and Normal Affine Monoids

This module develops finite generation and torsion-freeness of unit groups `AddUnits M` and
`AddMonoid.unitAddSubmonoid M`, proves permanence of normality and unique division on
`AddCommMonoid.ReducedAddMonoid M`, constructs a splitting homomorphism
`AffineAddMonoid.reducedSection` and additive equivalences
`AddUnits M × ReducedAddMonoid M ≃+ M` and `unitAddSubmonoid M × ReducedAddMonoid M ≃+ M` whenever
`ReducedAddMonoid M` has unique division, characterizes pointed-affine unit splitting, and derives
dimension additivity `dim M = dim (AddUnits M) + dim (ReducedAddMonoid M)` for normal affine
monoids.

## Main declarations

- `Units.instHasUniqueRoots`, `AddUnits.instHasUniqueDiv`, `Units.instMonoidFG`,
  `AddUnits.instAddMonoidFG`: unique division and finite generation of unit groups.
- `AddMonoid.addUnitsEquivUnitAddSubmonoid`: canonical equivalence between `AddUnits M` and
  `AddMonoid.unitAddSubmonoid M`, with inherited cancellativity, finite generation, and unique
  division.
- `AddCommMonoid.isNormalAddMonoid_reducedAddMonoid`,
  `AddCommMonoid.hasUniqueDiv_reducedAddMonoid_of_isNormalAddMonoid`: permanence of normality and
  torsion-freeness on `ReducedAddMonoid M`.
- `AffineAddMonoid.exists_reducedSection`, `AffineAddMonoid.reducedSection`,
  `AffineAddMonoid.unitProdReducedEquiv`, `AffineAddMonoid.unitSubmonoidProdReducedEquiv`:
  splitting section and product decomposition of affine monoids.
- `AffineAddMonoid.exists_pointed_affine_unit_splitting_iff`,
  `AffineAddMonoid.exists_pointed_affine_unitSubmonoid_splitting_iff`,
  `AffineAddMonoid.nonempty_addEquiv_addUnits_prod_reduced`,
  `AffineAddMonoid.dim_eq_dim_addUnits_add_dim_reduced`,
  `AffineAddMonoid.dim_eq_dim_unitAddSubmonoid_add_dim_reduced`: characterization of pointed-affine
  unit splitting and Grothendieck dimension additivity.
-/

@[expose] public section

open Algebra Function

/-! ### Unit-Group Splitting of Affine Monoids and Normal Affine Monoids -/

section UnitSplitting

private lemma grothendieck_addLift_of {M G : Type*} [AddCommMonoid M] [AddCommGroup G]
    (f : M →+ G) (m : M) : GrothendieckAddGroup.lift f (GrothendieckAddGroup.of m) = f m :=
  DFunLike.congr_fun ((GrothendieckAddGroup.lift_symm_apply _).symm.trans
    (GrothendieckAddGroup.lift.symm_apply_apply f)) m

namespace Units

/-- If a monoid `M` has unique roots, its group of units `Mˣ` inherits unique roots. -/
@[to_additive /-- If an additive monoid `M` has unique division, its group of additive units
`AddUnits M` inherits unique division. -/]
instance instHasUniqueRoots {M : Type*} [Monoid M] [HasUniqueRoots M] : HasUniqueRoots Mˣ :=
  Function.Injective.hasUniqueRoots (coeHom M) val_injective

/-- The group of units `Mˣ` of any finitely generated commutative monoid `M` is finitely generated.
-/
@[to_additive /-- The group of additive units `AddUnits M` of any finitely generated additive
commutative monoid `M` is finitely generated. -/]
instance instMonoidFG {M : Type*} [CommMonoid M] [Monoid.FG M] : Monoid.FG Mˣ := by
  obtain ⟨S, hS⟩ := Monoid.exists_of_isMulFG M
  have hfin : ((↑) ⁻¹' (S : Set M) : Set Mˣ).Finite :=
    S.finite_toSet.preimage val_injective.injOn
  refine Monoid.fg_iff.mpr ⟨(↑) ⁻¹' (S : Set M), _root_.eq_top_iff.mpr fun u _ ↦ ?_, hfin⟩
  refine Submonoid.closure_induction
    (motive := fun y _ ↦ ∀ v : Mˣ, (v : M) = y → v ∈ Submonoid.closure ((↑) ⁻¹' (S : Set M)))
    (fun s hs v hv ↦ Submonoid.subset_closure (by rw [Set.mem_preimage, hv]; exact hs))
    (fun v hv ↦ by rw [show v = 1 from val_injective hv]; exact one_mem _)
    (fun a b _ _ iha ihb w hw ↦ ?_) (hS ▸ trivial : (u : M) ∈ Submonoid.closure (S : Set M)) u rfl
  have hxa : a * (b * (↑w⁻¹ : M)) = 1 := by rw [← mul_assoc, ← hw, mul_inv]
  have hxb : b * (a * (↑w⁻¹ : M)) = 1 := by rw [← mul_assoc, mul_comm b a, ← hw, mul_inv]
  rw [show w = ⟨a, b * (↑w⁻¹ : M), hxa, mul_comm a _ ▸ hxa⟩ *
    ⟨b, a * (↑w⁻¹ : M), hxb, mul_comm b _ ▸ hxb⟩ from val_injective hw]
  exact mul_mem (iha _ rfl) (ihb _ rfl)

end Units

namespace AddMonoid

/-- Canonical additive equivalence between `AddUnits M` and `AddMonoid.unitAddSubmonoid M`. -/
noncomputable def addUnitsEquivUnitAddSubmonoid (M : Type*) [AddCommMonoid M] :
    AddUnits M ≃+ unitAddSubmonoid M where
  toFun u := ⟨(u : M), u.isAddUnit⟩
  invFun x := x.2.addUnit
  left_inv _ := AddUnits.ext rfl
  right_inv x := Subtype.ext x.2.addUnit_spec
  map_add' _ _ := rfl

/-- Coercing `AddMonoid.addUnitsEquivUnitAddSubmonoid M u` to `M` recovers `(u : M)`. -/
@[simp, grind =]
lemma coe_addUnitsEquivUnitAddSubmonoid_apply {M : Type*} [AddCommMonoid M] (u : AddUnits M) :
    (addUnitsEquivUnitAddSubmonoid M u : M) = (u : M) := rfl

/-- Coercing `(AddMonoid.addUnitsEquivUnitAddSubmonoid M).symm x` to `M` recovers `(x : M)`. -/
@[simp, grind =]
lemma coe_addUnitsEquivUnitAddSubmonoid_symm_apply {M : Type*} [AddCommMonoid M]
    (x : unitAddSubmonoid M) :
    (((addUnitsEquivUnitAddSubmonoid M).symm x : AddUnits M) : M) = (x : M) := x.2.addUnit_spec

/-- The unit submonoid `unitAddSubmonoid M` of any additive commutative monoid is cancellative. -/
instance instIsCancelAddUnitAddSubmonoid {M : Type*} [AddCommMonoid M] :
    IsCancelAdd (unitAddSubmonoid M) :=
  (addUnitsEquivUnitAddSubmonoid M).symm.injective.isCancelAdd
    (addUnitsEquivUnitAddSubmonoid M).symm (map_add _)

/-- Cancellative additive commutative monoid structure on `unitAddSubmonoid M`. -/
instance instAddCancelCommMonoidUnitAddSubmonoid {M : Type*} [AddCommMonoid M] :
    AddCancelCommMonoid (unitAddSubmonoid M) :=
  { (unitAddSubmonoid M).toAddCommMonoid with add_left_cancel := fun _ _ _ ↦ add_left_cancel }

/-- Finite generation of `unitAddSubmonoid M` when `M` is finitely generated. -/
instance instAddMonoidFGUnitAddSubmonoid {M : Type*} [AddCommMonoid M] [AddMonoid.FG M] :
    AddMonoid.FG (unitAddSubmonoid M) :=
  AddMonoid.fg_of_surjective (addUnitsEquivUnitAddSubmonoid M).toAddMonoidHom
    (addUnitsEquivUnitAddSubmonoid M).surjective

/-- Unique division on `unitAddSubmonoid M` when `M` has unique division. -/
instance instHasUniqueDivUnitAddSubmonoid {M : Type*} [AddCommMonoid M] [HasUniqueDiv M] :
    HasUniqueDiv (unitAddSubmonoid M) :=
  Function.Injective.hasUniqueDiv (unitAddSubmonoid M).subtype
    (unitAddSubmonoid M).subtype_injective

end AddMonoid

namespace AddCommMonoid

/-- Cancellative additive commutative monoid structure on `ReducedAddMonoid M`. -/
instance instAddCancelCommMonoidReducedAddMonoid {M : Type*} [AddCommMonoid M] [IsCancelAdd M] :
    AddCancelCommMonoid (ReducedAddMonoid M) :=
  { instAddCommMonoidReducedAddMonoid M with add_left_cancel := fun _ _ _ ↦ add_left_cancel }

/-- If `M` is normal and cancellative, then `ReducedAddMonoid M` is normal. -/
instance instIsNormalAddMonoidReducedAddMonoid {M : Type*} [AddCommMonoid M] [IsCancelAdd M]
    [IsNormalAddMonoid M] : IsNormalAddMonoid (ReducedAddMonoid M) := by
  rw [isNormalAddMonoid_iff_of_isCancelAdd]; rintro x y n hn ⟨z, hz⟩
  obtain ⟨a, rfl⟩ := toReduced_surjective x; obtain ⟨b, rfl⟩ := toReduced_surjective y
  obtain ⟨c, rfl⟩ := toReduced_surjective z
  rw [← map_nsmul, ← map_nsmul, ← map_add, toReduced_eq_iff] at hz; obtain ⟨u, hu⟩ := hz
  have hrel : n • a = n • b + (c + ((-u : AddUnits M) : M)) := by
    rw [← add_assoc, ← hu, add_assoc, AddUnits.add_neg, add_zero]
  obtain ⟨d, rfl⟩ := (isNormalAddMonoid_iff_of_isCancelAdd (M := M)).mp inferInstance a b n hn
    ⟨_, hrel⟩
  exact ⟨toReduced d, map_add toReduced b d⟩

/-- Normality passes to `ReducedAddMonoid M` for normal cancellative additive commutative monoids.
-/
theorem isNormalAddMonoid_reducedAddMonoid {M : Type*} [AddCommMonoid M] [IsCancelAdd M]
    [IsNormalAddMonoid M] : IsNormalAddMonoid (ReducedAddMonoid M) := inferInstance

/-- If `M` is normal and cancellative, then `ReducedAddMonoid M` has unique division. -/
instance instHasUniqueDivReducedAddMonoidOfNormal {M : Type*} [AddCommMonoid M] [IsCancelAdd M]
    [IsNormalAddMonoid M] : HasUniqueDiv (ReducedAddMonoid M) := by
  rw [hasUniqueDiv_reducedAddMonoid_iff]; rintro a b k hk ⟨u, hu⟩
  obtain ⟨d₁, hd₁⟩ := (isNormalAddMonoid_iff_of_isCancelAdd (M := M)).mp inferInstance b a k hk
    ⟨(u : M), hu.symm⟩
  have hu' : k • a = k • b + ((-u : AddUnits M) : M) := by
    rw [← hu, add_assoc, AddUnits.add_neg, add_zero]
  obtain ⟨d₂, hd₂⟩ := (isNormalAddMonoid_iff_of_isCancelAdd (M := M)).mp inferInstance a b k hk
    ⟨((-u : AddUnits M) : M), hu'⟩
  have hd_zero : d₁ + d₂ = 0 :=
    add_left_cancel (a := a) (by rw [← add_assoc, ← hd₁, ← hd₂, add_zero])
  exact ⟨⟨d₁, d₂, hd_zero, add_comm d₁ d₂ ▸ hd_zero⟩, hd₁.symm⟩

/-- `ReducedAddMonoid M` of a normal cancellative additive commutative monoid has unique division.
-/
theorem hasUniqueDiv_reducedAddMonoid_of_isNormalAddMonoid {M : Type*} [AddCommMonoid M]
    [IsCancelAdd M] [IsNormalAddMonoid M] : HasUniqueDiv (ReducedAddMonoid M) := inferInstance

end AddCommMonoid

namespace AffineAddMonoid

section SplittingConstruction

variable (M : Type*) [AddCommMonoid M] [IsAffineAddMonoid M]
  [HasUniqueDiv (AddCommMonoid.ReducedAddMonoid M)]

/-- When `ReducedAddMonoid M` has unique division, it is an affine additive monoid. -/
theorem isAffineAddMonoid_reducedAddMonoid_of_hasUniqueDiv :
    IsAffineAddMonoid (AddCommMonoid.ReducedAddMonoid M) := inferInstance

/-- Every affine additive monoid whose reduced unit quotient has unique division admits an additive
homomorphism section `ReducedAddMonoid M →+ M` of `toReduced`. -/
theorem exists_reducedSection : ∃ s : AddCommMonoid.ReducedAddMonoid M →+ M,
      ∀ y : AddCommMonoid.ReducedAddMonoid M, AddCommMonoid.toReduced (s y) = y := by
  classical
  let R := AddCommMonoid.ReducedAddMonoid M
  let π : M →+ R := AddCommMonoid.toReduced
  let πLift : GrothendieckAddGroup M →+ GrothendieckAddGroup R :=
    GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp π)
  have hπLift_surj : Surjective πLift := fun z ↦ by
    obtain ⟨y₁, y₂, rfl⟩ := GrothendieckAddGroup.exists_eq_of_sub_of z
    obtain ⟨m₁, rfl⟩ := AddCommMonoid.toReduced_surjective y₁
    obtain ⟨m₂, rfl⟩ := AddCommMonoid.toReduced_surjective y₂
    exact ⟨GrothendieckAddGroup.of m₁ - GrothendieckAddGroup.of m₂, by
      rw [map_sub, grothendieck_addLift_of, grothendieck_addLift_of, AddMonoidHom.comp_apply,
        AddMonoidHom.comp_apply]⟩
  let B := Module.Free.chooseBasis ℤ (GrothendieckAddGroup R)
  choose g hg using fun i ↦ hπLift_surj (B i)
  let σLin : GrothendieckAddGroup R →ₗ[ℤ] GrothendieckAddGroup M := B.constr ℤ g
  have hπσ : ∀ z : GrothendieckAddGroup R, πLift (σLin z) = z := by
    have hcomp : πLift.toIntLinearMap.comp σLin = LinearMap.id := B.ext fun i ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply, AddMonoidHom.coe_toIntLinearMap]
      dsimp only [σLin]; rw [Module.Basis.constr_basis]; exact hg i
    exact fun z ↦ DFunLike.congr_fun hcomp z
  have hmem : ∀ y : R,
      σLin (GrothendieckAddGroup.of y) ∈ AddMonoidHom.mrange GrothendieckAddGroup.of := by
    intro y; obtain ⟨m, rfl⟩ := AddCommMonoid.toReduced_surjective y
    have hker : πLift (σLin (GrothendieckAddGroup.of (π m)) - GrothendieckAddGroup.of m) = 0 := by
      rw [map_sub, hπσ, grothendieck_addLift_of, AddMonoidHom.comp_apply, sub_self]
    obtain ⟨a, b, hab⟩ := GrothendieckAddGroup.exists_eq_of_sub_of
      (σLin (GrothendieckAddGroup.of (π m)) - GrothendieckAddGroup.of m)
    rw [hab, map_sub, grothendieck_addLift_of, grothendieck_addLift_of, AddMonoidHom.comp_apply,
      AddMonoidHom.comp_apply, sub_eq_zero] at hker
    obtain ⟨u, rfl⟩ :=
      AddCommMonoid.toReduced_eq_iff.mp (GrothendieckAddGroup.of_injective hker).symm
    exact ⟨m + (u : M), (map_add GrothendieckAddGroup.of m (u : M)).trans
      (sub_eq_iff_eq_add'.mp (hab.trans (by rw [map_add, add_sub_cancel_left]))).symm⟩
  choose sFun hsFun using hmem
  refine ⟨{ toFun := sFun
            map_zero' := GrothendieckAddGroup.of_injective
              (by rw [hsFun 0, map_zero, map_zero, map_zero])
            map_add' := fun y₁ y₂ ↦ GrothendieckAddGroup.of_injective
              (by rw [hsFun (y₁ + y₂), map_add, map_add, ← hsFun y₁, ← hsFun y₂, ← map_add]) },
    fun y ↦ GrothendieckAddGroup.of_injective ?_⟩
  change GrothendieckAddGroup.of (π (sFun y)) = GrothendieckAddGroup.of y
  rw [show GrothendieckAddGroup.of (π (sFun y)) = πLift (GrothendieckAddGroup.of (sFun y)) by
    rw [grothendieck_addLift_of, AddMonoidHom.comp_apply], hsFun y, hπσ]

/-- Chosen additive monoid homomorphism section `ReducedAddMonoid M →+ M` of `toReduced` when
`ReducedAddMonoid M` has unique division. -/
noncomputable def reducedSection : AddCommMonoid.ReducedAddMonoid M →+ M :=
  Classical.choose (exists_reducedSection M)

/-- `AddCommMonoid.toReduced` is a left inverse to `AffineAddMonoid.reducedSection M`. -/
@[simp, grind =]
theorem toReduced_reducedSection (y : AddCommMonoid.ReducedAddMonoid M) :
    AddCommMonoid.toReduced (reducedSection M y) = y :=
  Classical.choose_spec (exists_reducedSection M) y

/-- Explicit additive equivalence `AddUnits M × ReducedAddMonoid M ≃+ M` when `ReducedAddMonoid M`
has unique division. -/
noncomputable def unitProdReducedEquiv :
    AddUnits M × AddCommMonoid.ReducedAddMonoid M ≃+ M := by
  let φ : AddUnits M × AddCommMonoid.ReducedAddMonoid M →+ M :=
    { toFun := fun p ↦ (p.1 : M) + reducedSection M p.2, map_zero' := by simp
      map_add' := fun p q ↦ by
        rw [Prod.fst_add, Prod.snd_add, AddUnits.val_add, map_add, add_add_add_comm] }
  refine AddEquiv.ofBijective φ ⟨?_, fun m ↦ ?_⟩
  · rintro ⟨u₁, y₁⟩ ⟨u₂, y₂⟩ h
    dsimp only [φ, AddMonoidHom.coe_mk, AddHom.toFun_eq_coe, ZeroHom.coe_mk] at h
    have hy : y₁ = y₂ := by
      have hred := congrArg (AddCommMonoid.toReduced (M := M)) h
      simpa [AddCommMonoid.toReduced_eq_zero_iff.mpr u₁.isAddUnit,
        AddCommMonoid.toReduced_eq_zero_iff.mpr u₂.isAddUnit] using hred
    subst hy; exact Prod.ext (AddUnits.ext (add_right_cancel h)) rfl
  · obtain ⟨u, hu⟩ := AddCommMonoid.toReduced_eq_iff.mp (toReduced_reducedSection M
      (AddCommMonoid.toReduced m))
    exact ⟨(u, AddCommMonoid.toReduced m), (add_comm (u : M) _).trans hu⟩

/-- Pointwise evaluation of `AffineAddMonoid.unitProdReducedEquiv M`. -/
@[simp, grind =]
theorem unitProdReducedEquiv_apply (p : AddUnits M × AddCommMonoid.ReducedAddMonoid M) :
    unitProdReducedEquiv M p = (p.1 : M) + reducedSection M p.2 := rfl

/-- Applying `toReduced` after `unitProdReducedEquiv M` projects onto the second coordinate. -/
theorem toReduced_unitProdReducedEquiv (p : AddUnits M × AddCommMonoid.ReducedAddMonoid M) :
    AddCommMonoid.toReduced (unitProdReducedEquiv M p) = p.2 := by
  rw [unitProdReducedEquiv_apply, map_add,
    AddCommMonoid.toReduced_eq_zero_iff.mpr p.1.isAddUnit, zero_add, toReduced_reducedSection]

/-- The second coordinate of `(AffineAddMonoid.unitProdReducedEquiv M).symm m` is
`AddCommMonoid.toReduced m`. -/
@[simp]
theorem snd_unitProdReducedEquiv_symm (m : M) :
    ((unitProdReducedEquiv M).symm m).2 = AddCommMonoid.toReduced m :=
  ((toReduced_unitProdReducedEquiv M ((unitProdReducedEquiv M).symm m)).symm.trans
    (congrArg AddCommMonoid.toReduced (AddEquiv.apply_symm_apply _ m)))

/-- Explicit additive equivalence `unitAddSubmonoid M × ReducedAddMonoid M ≃+ M` when
`ReducedAddMonoid M` has unique division. -/
noncomputable def unitSubmonoidProdReducedEquiv :
    AddMonoid.unitAddSubmonoid M × AddCommMonoid.ReducedAddMonoid M ≃+ M :=
  ((AddMonoid.addUnitsEquivUnitAddSubmonoid M).symm.prodCongr (AddEquiv.refl _)).trans
    (unitProdReducedEquiv M)

/-- Definitional unfolding of `AffineAddMonoid.unitSubmonoidProdReducedEquiv`. -/
lemma unitSubmonoidProdReducedEquiv_def : unitSubmonoidProdReducedEquiv M =
      ((AddMonoid.addUnitsEquivUnitAddSubmonoid M).symm.prodCongr (AddEquiv.refl _)).trans
        (unitProdReducedEquiv M) := rfl

/-- Pointwise evaluation of `AffineAddMonoid.unitSubmonoidProdReducedEquiv M`. -/
@[simp, grind =]
theorem unitSubmonoidProdReducedEquiv_apply
    (p : AddMonoid.unitAddSubmonoid M × AddCommMonoid.ReducedAddMonoid M) :
    unitSubmonoidProdReducedEquiv M p = (p.1 : M) + reducedSection M p.2 := by
  rcases p with ⟨u, y⟩
  change unitProdReducedEquiv M ((AddMonoid.addUnitsEquivUnitAddSubmonoid M).symm u, y) = _
  rw [unitProdReducedEquiv_apply, AddMonoid.coe_addUnitsEquivUnitAddSubmonoid_symm_apply]

/-- The second coordinate of `(AffineAddMonoid.unitSubmonoidProdReducedEquiv M).symm m` is
`AddCommMonoid.toReduced m`. -/
@[simp]
theorem snd_unitSubmonoidProdReducedEquiv_symm (m : M) :
    ((unitSubmonoidProdReducedEquiv M).symm m).2 = AddCommMonoid.toReduced m :=
  snd_unitProdReducedEquiv_symm M m

end SplittingConstruction

/-- An affine additive monoid `M` splits as `M ≃+ AddUnits M × N` for some pointed affine additive
monoid `N` if and only if `ReducedAddMonoid M` has unique division. -/
theorem exists_pointed_affine_unit_splitting_iff.{u} (M : Type u) [AddCommMonoid M]
    [IsAffineAddMonoid M] :
    (∃ (N : Type u) (_ : AddCommMonoid N),
        IsAffineAddMonoid N ∧ Subsingleton (AddUnits N) ∧ Nonempty (M ≃+ AddUnits M × N)) ↔
      HasUniqueDiv (AddCommMonoid.ReducedAddMonoid M) := by
  constructor
  · rintro ⟨N, instN, hAffN, hSubN, ⟨e⟩⟩
    let _ := instN; let _ := hAffN; let _ := hSubN
    let π₂ : M →+ N := (AddMonoidHom.snd (AddUnits M) N).comp e.toAddMonoidHom
    have hcon : AddCommMonoid.unitAddCon M ≤ AddCon.ker π₂ := by
      rintro a b ⟨u, rfl⟩; change π₂ a = π₂ (a + (u : M))
      rw [map_add, isAddUnit_iff_eq_zero.mp (u.isAddUnit.map π₂), add_zero]
    refine Function.Injective.hasUniqueDiv ((AddCommMonoid.unitAddCon M).lift π₂ hcon)
      fun x y hxy ↦ ?_
    obtain ⟨a, rfl⟩ := AddCommMonoid.toReduced_surjective x
    obtain ⟨b, rfl⟩ := AddCommMonoid.toReduced_surjective y
    have hab : (e a).2 = (e b).2 := hxy
    let w : AddUnits M := (e b).1 - (e a).1
    let v : AddUnits M := ⟨e.symm (w, 0), e.symm (-w, 0),
      by rw [← map_add, Prod.mk_add_mk, add_neg_cancel, add_zero, Prod.mk_zero_zero, map_zero],
      by rw [← map_add, Prod.mk_add_mk, neg_add_cancel, add_zero, Prod.mk_zero_zero, map_zero]⟩
    refine AddCommMonoid.toReduced_eq_iff.mpr ⟨v, e.injective ?_⟩
    rw [map_add]; change e a + e (e.symm (w, 0)) = e b; rw [e.apply_symm_apply]
    refine Prod.ext ?_ (by dsimp only [Prod.snd_add]; rw [add_zero, hab])
    dsimp only [Prod.fst_add, w]; exact add_sub_cancel (e a).1 (e b).1
  · intro hDiv; let _ := hDiv
    exact ⟨AddCommMonoid.ReducedAddMonoid M, inferInstance, inferInstance, inferInstance,
      ⟨(unitProdReducedEquiv M).symm⟩⟩

/-- Unit-submonoid counterpart of `exists_pointed_affine_unit_splitting_iff`. -/
theorem exists_pointed_affine_unitSubmonoid_splitting_iff.{u} (M : Type u) [AddCommMonoid M]
    [IsAffineAddMonoid M] :
    (∃ (N : Type u) (_ : AddCommMonoid N),
        IsAffineAddMonoid N ∧ Subsingleton (AddUnits N) ∧
          Nonempty (M ≃+ AddMonoid.unitAddSubmonoid M × N)) ↔
      HasUniqueDiv (AddCommMonoid.ReducedAddMonoid M) := by
  rw [← exists_pointed_affine_unit_splitting_iff M]
  refine exists_congr fun N ↦ exists_congr fun instN ↦ ?_
  let _ := instN; refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun ⟨e⟩ ↦ ⟨e.trans ((AddMonoid.addUnitsEquivUnitAddSubmonoid M).symm.prodCongr
    (AddEquiv.refl N))⟩,
    fun ⟨e⟩ ↦ ⟨e.trans ((AddMonoid.addUnitsEquivUnitAddSubmonoid M).prodCongr (AddEquiv.refl N))⟩⟩

/-- For every normal affine additive monoid `M`, `ReducedAddMonoid M` is an affine additive monoid.
-/
theorem isAffineAddMonoid_reducedAddMonoid_of_isNormalAddMonoid (M : Type*) [AddCommMonoid M]
    [IsAffineAddMonoid M] [IsNormalAddMonoid M] :
    IsAffineAddMonoid (AddCommMonoid.ReducedAddMonoid M) := inferInstance

/-- Every normal affine additive monoid `M` decomposes as `M ≃+ AddUnits M × ReducedAddMonoid M`. -/
theorem nonempty_addEquiv_addUnits_prod_reduced (M : Type*) [AddCommMonoid M]
    [IsAffineAddMonoid M] [IsNormalAddMonoid M] :
    Nonempty (M ≃+ AddUnits M × AddCommMonoid.ReducedAddMonoid M) :=
  ⟨(unitProdReducedEquiv M).symm⟩

/-- For every normal affine additive monoid `M`,
`dim M = dim (AddUnits M) + dim (ReducedAddMonoid M)`. -/
theorem dim_eq_dim_addUnits_add_dim_reduced (M : Type*) [AddCancelCommMonoid M] [AddMonoid.FG M]
    [HasUniqueDiv M] [IsNormalAddMonoid M] :
    dim M = dim (AddUnits M) + dim (AddCommMonoid.ReducedAddMonoid M) :=
  (dim_congr (unitProdReducedEquiv M).symm).trans dim_prod

/-- For every normal affine additive monoid `M`,
`dim M = dim (unitAddSubmonoid M) + dim (ReducedAddMonoid M)`. -/
theorem dim_eq_dim_unitAddSubmonoid_add_dim_reduced (M : Type*) [AddCancelCommMonoid M]
    [AddMonoid.FG M] [HasUniqueDiv M] [IsNormalAddMonoid M] :
    dim M = dim (AddMonoid.unitAddSubmonoid M) + dim (AddCommMonoid.ReducedAddMonoid M) :=
  (dim_congr (unitSubmonoidProdReducedEquiv M).symm).trans dim_prod

end AffineAddMonoid

end UnitSplitting
