module

public import PaperLib.CategoryTheory.Exact.Semiexact.Homological
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Non-Additive Models of Semiexact and Homological Categories: Pointed Sets and Groups

This module constructs two fundamental non-additive models in Grandis's homological hierarchy and
establishes their complete elementwise exactness dictionary together with concrete sharpness and
axiom-separation counterexamples:

1. **Pointed sets `(Pointed.{u}, PaperLib.CategoryTheory.Pointed.nullIdeal)`**:
   Equipping `Pointed.{u}` with the closed ideal `PaperLib.CategoryTheory.Pointed.nullIdeal` of
   basepoint-valued maps, we construct explicit preimage kernels
   (`PaperLib.CategoryTheory.Pointed.kerPointedHom`) and range-collapsing `Option` cokernels
   (`PaperLib.CategoryTheory.Pointed.cokerPointedHom`), proving
   `IsSemiexact PaperLib.CategoryTheory.Pointed.nullIdeal`. We characterize `IsIdealMono`,
   `IsIdealEpi`, `idealKernels`, `idealCokernels`, `IsIdealExactMor`, and `IsExactAt`, prove
   `IsEx2 PaperLib.CategoryTheory.Pointed.nullIdeal` and
   `IsGrandisHomological PaperLib.CategoryTheory.Pointed.nullIdeal`, and construct explicit finite
   counterexamples in `Pointed.{0}` and `Pointed.{0}ᵒᵖ` where `β ≫ α = 𝟙 _` belongs to
   `idealCokernels` (with `IsIdealMono α` and `¬ Mono α`) while `α` fails to belong to
   `idealCokernels`.
2. **Groups `(GrpCat.{u}, PaperLib.CategoryTheory.MorphismProperty.zeroIdeal GrpCat.{u})`**:
   Equipping `GrpCat.{u}` with `PaperLib.CategoryTheory.MorphismProperty.zeroIdeal GrpCat.{u}`, we
   prove explicit ideal kernels (`f.hom.ker.subtype`) and normal-closure quotient cokernels,
   establishing `IsSemiexact (PaperLib.CategoryTheory.MorphismProperty.zeroIdeal GrpCat.{u})`
   together with the full group-theoretic dictionary for `IsIdealMono`, `IsIdealEpi`,
   `idealKernels`, `idealCokernels`, `IsIdealExactMor`, and `IsExactAt`. Finally, we prove the
   `(↠, ↣)` pullback stability law in `GrpCat.{u}` while exhibiting the normal chain
   `{1, sr 0} ◁ {1, r 2, sr 0, sr 2} ◁ DihedralGroup 4` showing
   `¬ IsEx2 (PaperLib.CategoryTheory.MorphismProperty.zeroIdeal GrpCat.{0})` and
   `¬ IsGrandisHomological (PaperLib.CategoryTheory.MorphismProperty.zeroIdeal GrpCat.{0})`.

## Main declarations

- `PaperLib.CategoryTheory.Pointed.nullIdeal`,
  `PaperLib.CategoryTheory.Pointed.instIsClosedIdealNullIdeal`,
  `PaperLib.CategoryTheory.Pointed.zeroIdeal_eq_nullIdeal`,
  `PaperLib.CategoryTheory.Pointed.kerPointedObj`,
  `PaperLib.CategoryTheory.Pointed.kerPointedHom`,
  `PaperLib.CategoryTheory.Pointed.cokerPointedObj`,
  `PaperLib.CategoryTheory.Pointed.cokerPointedHom`,
  `PaperLib.CategoryTheory.Pointed.instIsSemiexactNullIdeal`,
  `PaperLib.CategoryTheory.Pointed.isEmpty_preadditive`.
- `PaperLib.CategoryTheory.Pointed.isIdealMono_nullIdeal_iff`,
  `PaperLib.CategoryTheory.Pointed.isIdealEpi_nullIdeal_iff`,
  `PaperLib.CategoryTheory.Pointed.idealKernels_nullIdeal_iff`,
  `PaperLib.CategoryTheory.Pointed.idealCokernels_nullIdeal_iff`,
  `PaperLib.CategoryTheory.Pointed.isIdealExactMor_nullIdeal_iff`,
  `PaperLib.CategoryTheory.Pointed.isExactAt_nullIdeal_iff`.
- `PaperLib.CategoryTheory.Pointed.instIsStableUnderCompositionIdealKernelsNullIdeal`,
  `PaperLib.CategoryTheory.Pointed.instIsStableUnderCompositionIdealCokernelsNullIdeal`,
  `PaperLib.CategoryTheory.Pointed.isIdealExactMor_comp_nullIdeal`,
  `PaperLib.CategoryTheory.Pointed.exists_homologyFactorization_nullIdeal`,
  `PaperLib.CategoryTheory.Pointed.instIsEx2NullIdeal`,
  `PaperLib.CategoryTheory.Pointed.instIsGrandisHomologicalNullIdeal`,
  `PaperLib.CategoryTheory.Pointed.exists_comp_idealCokernels_not_idealCokernels_pointed`,
  `PaperLib.CategoryTheory.Pointed.exists_comp_idealKernels_not_idealKernels_pointedOp`.
- `PaperLib.CategoryTheory.GrpCat.zeroIdeal_grpCat_iff`,
  `PaperLib.CategoryTheory.GrpCat.isIdealKernel_ker_subtype`,
  `PaperLib.CategoryTheory.GrpCat.isIdealCokernel_mk_normalClosure`,
  `PaperLib.CategoryTheory.GrpCat.instIsSemiexactZeroIdealGrpCat`.
- `PaperLib.CategoryTheory.GrpCat.isIdealMono_zeroIdeal_grpCat_iff`,
  `PaperLib.CategoryTheory.GrpCat.isIdealEpi_zeroIdeal_grpCat_iff`,
  `PaperLib.CategoryTheory.GrpCat.idealKernels_zeroIdeal_grpCat_iff`,
  `PaperLib.CategoryTheory.GrpCat.idealCokernels_zeroIdeal_grpCat_iff`,
  `PaperLib.CategoryTheory.GrpCat.isIdealExactMor_zeroIdeal_grpCat_iff`,
  `PaperLib.CategoryTheory.GrpCat.isExactAt_zeroIdeal_grpCat_iff`,
  `PaperLib.CategoryTheory.GrpCat.isExactAt_zeroIdeal_grpCat_of_range_eq_ker`.
- `PaperLib.CategoryTheory.GrpCat.idealKernels_and_idealCokernels_of_isPullback_grpCat`,
  `PaperLib.CategoryTheory.GrpCat.exists_isPullback_idealCokernels_idealKernels_grpCat`,
  `PaperLib.CategoryTheory.GrpCat.not_isStableUnderComposition_idealKernels_grpCat`,
  `PaperLib.CategoryTheory.GrpCat.not_isEx2_zeroIdeal`,
  `PaperLib.CategoryTheory.GrpCat.not_isGrandisHomological_zeroIdeal`,
  `PaperLib.CategoryTheory.GrpCat.exists_idealKernels_comp_not_idealKernels_grpCat`.

## References

- Marco Grandis, *On the categorical foundations of homological and homotopical algebra*,
  Cah. Topol. Géom. Différ. Catég. **33** (1992), 135–175.
- Marco Grandis, *Homological Algebra: The Interplay of Homology with Distributive Lattices
  and Orthodox Semigroups*, World Scientific, Hackensack, NJ, 2012, ISBN 978-981-4407-06-9.
- Marco Grandis, *Homological Algebra in Strongly Non-Abelian Settings*, World Scientific,
  Hackensack, NJ, 2013, ISBN 978-981-4425-91-9.
- Saunders Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in
  Mathematics **5**, Springer-Verlag, New York, 1998, doi:10.1007/978-1-4757-4721-8.

-/

public section

open CategoryTheory Opposite
open PaperLib.CategoryTheory.MorphismProperty (IsIdeal IsClosedIdeal IsIdealKernel
  IsIdealCokernel HasIdealKernels HasIdealCokernels IsSemiexact IsIdealMono IsIdealEpi
  idealKernels idealCokernels IsIdealExactMor IsExactAt IsEx2 IsGrandisHomological
  trivialObj trivialObj_iff zeroIdeal zeroIdeal_iff coker coker_isIdealCokernel im_isIdealKernel
  isIdealKernel_iso_comp_iff isIdealKernel_comp_iso_iff isIdealCokernel_comp_iso_iff
  isIdealExactMor_iff_exists_cokernel_comp_kernel isExactAt_iff
  idealKernels_op_iff isIdealEpi_op_iff idealMonos_zeroIdeal_le_monomorphisms)
open PaperLib.CategoryTheory.ObjectProperty (idealOf_iff)

namespace PaperLib.CategoryTheory

universe u

/-! ## Pointed sets `(Pointed.{u}, PaperLib.CategoryTheory.Pointed.nullIdeal)` -/

namespace Pointed

open _root_.Pointed (Hom)

private lemma isIso_iff_bijective {X Y : _root_.Pointed.{u}} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective f.toFun := by
  refine ⟨fun _ ↦ ⟨fun a b h ↦ ?_, fun y ↦ ⟨(inv f).toFun y, ?_⟩⟩, fun hbij ↦ ?_⟩
  · have h1 := congr_fun (congr_arg Hom.toFun (IsIso.hom_inv_id f)) a
    have h2 := congr_fun (congr_arg Hom.toFun (IsIso.hom_inv_id f)) b
    dsimp at h1 h2
    rw [← h1, ← h2, h]
  · exact congr_fun (congr_arg Hom.toFun (IsIso.inv_hom_id f)) y
  · let e : X ≅ Y := _root_.Pointed.Iso.mk (Equiv.ofBijective f.toFun hbij) f.map_point
    have he : e.hom = f := Hom.ext rfl
    exact he ▸ inferInstance

/-- The two-sided ideal on `Pointed.{u}` consisting of morphisms mapping every element to the
codomain basepoint. -/
@[expose] def nullIdeal : MorphismProperty _root_.Pointed.{u} :=
  fun _ Y f ↦ ∀ x, f.toFun x = Y.point

lemma nullIdeal_def : nullIdeal.{u} = fun _ Y f ↦ ∀ x, f.toFun x = Y.point := rfl

@[grind =]
lemma nullIdeal_iff {X Y : _root_.Pointed.{u}} (f : X ⟶ Y) :
    nullIdeal f ↔ ∀ x, f.toFun x = Y.point := Iff.rfl

/-- `nullIdeal` is a two-sided ideal of morphisms in `Pointed.{u}`. -/
instance instIsIdealNullIdeal : IsIdeal nullIdeal.{u} where
  precomp f hg x := hg (f.toFun x)
  postcomp hg h x := by
    dsimp
    rw [hg x, h.map_point]

/-- An object `X : Pointed.{u}` is `nullIdeal`-trivial if and only if `Subsingleton X`. -/
theorem trivialObj_nullIdeal_iff (X : _root_.Pointed.{u}) :
    trivialObj nullIdeal X ↔ Subsingleton X := by
  rw [trivialObj_iff, nullIdeal_iff]
  exact ⟨fun h ↦ ⟨fun a b ↦ (h a).trans (h b).symm⟩, fun _ x ↦ Subsingleton.elim x X.point⟩

/-- `nullIdeal` is a closed ideal on `Pointed.{u}`, generated by one-point pointed types. -/
instance instIsClosedIdealNullIdeal : IsClosedIdeal nullIdeal.{u} where
  le_idealOf_trivialObj X Y f hf := by
    rw [idealOf_iff, ObjectProperty.factorsThrough_iff]
    let P₀ : _root_.Pointed.{u} := _root_.Pointed.of PUnit.unit.{u + 1}
    have hP₀ : trivialObj nullIdeal P₀ := (trivialObj_nullIdeal_iff P₀).2 inferInstance
    refine ⟨P₀, hP₀, ⟨fun _ ↦ PUnit.unit, rfl⟩, ⟨fun _ ↦ Y.point, rfl⟩, ?_⟩
    exact Hom.ext (funext fun x ↦ hf x)

private lemma isZero_of_punit : Limits.IsZero (_root_.Pointed.of PUnit.unit.{u + 1}) where
  unique_to Y := ⟨⟨⟨⟨fun _ ↦ Y.point, rfl⟩⟩, fun f ↦ Hom.ext (funext fun ⟨⟩ ↦ f.map_point)⟩⟩
  unique_from _ := ⟨⟨⟨⟨fun _ ↦ PUnit.unit, rfl⟩⟩, fun _ ↦ Hom.ext (funext fun _ ↦ rfl)⟩⟩

/-- `nullIdeal` coincides with `zeroIdeal Pointed.{u}`. -/
theorem zeroIdeal_eq_nullIdeal : zeroIdeal _root_.Pointed.{u} = nullIdeal.{u} := by
  ext X Y f
  rw [zeroIdeal_iff, ObjectProperty.factorsThrough_iff, nullIdeal_iff]
  refine ⟨fun ⟨Q, hQ, u, v, huv⟩ x ↦ ?_, fun hf ↦
    ⟨_root_.Pointed.of PUnit.unit.{u + 1}, isZero_of_punit, ⟨fun _ ↦ PUnit.unit, rfl⟩,
      ⟨fun _ ↦ Y.point, rfl⟩, Hom.ext (funext hf)⟩⟩
  rw [huv, hQ.eq_of_tgt u ⟨fun _ ↦ Q.point, rfl⟩]
  exact v.map_point

/-- Explicit kernel pointed type `{x : X // f.toFun x = Y.point}` of a morphism `f : X ⟶ Y` in
`Pointed.{u}`. -/
@[expose] def kerPointedObj {X Y : _root_.Pointed.{u}} (f : X ⟶ Y) : _root_.Pointed.{u} :=
  ⟨{x : X // f.toFun x = Y.point}, ⟨X.point, f.map_point⟩⟩

lemma kerPointedObj_def {X Y : _root_.Pointed.{u}} (f : X ⟶ Y) :
    kerPointedObj f = ⟨{x : X // f.toFun x = Y.point}, ⟨X.point, f.map_point⟩⟩ := rfl

/-- Inclusion morphism `kerPointedObj f ⟶ X` for `f : X ⟶ Y` in `Pointed.{u}`. -/
@[expose] def kerPointedHom {X Y : _root_.Pointed.{u}} (f : X ⟶ Y) : kerPointedObj f ⟶ X :=
  ⟨Subtype.val, rfl⟩

lemma kerPointedHom_def {X Y : _root_.Pointed.{u}} (f : X ⟶ Y) :
    kerPointedHom f = ⟨Subtype.val, rfl⟩ := rfl

@[simp]
lemma kerPointedHom_toFun {X Y : _root_.Pointed.{u}} (f : X ⟶ Y) (x : kerPointedObj f) :
    (kerPointedHom f).toFun x = x.1 := rfl

/-- `kerPointedHom f` is a `nullIdeal`-ideal kernel of `f`. -/
theorem isIdealKernel_kerPointedHom {X Y : _root_.Pointed.{u}} (f : X ⟶ Y) :
    IsIdealKernel nullIdeal (kerPointedHom f) f := by
  refine ⟨fun x ↦ x.2, fun W h hh ↦ ?_⟩
  refine ⟨⟨fun w ↦ ⟨h.toFun w, hh w⟩, Subtype.ext h.map_point⟩, Hom.ext rfl, fun u hu ↦ ?_⟩
  exact Hom.ext (funext fun w ↦ Subtype.ext (congr_fun (congr_arg Hom.toFun hu) w))

/-- `(Pointed.{u}, nullIdeal)` has all ideal kernels. -/
instance instHasIdealKernelsNullIdeal : HasIdealKernels nullIdeal.{u} where
  exists_idealKernel f := ⟨kerPointedObj f, kerPointedHom f, isIdealKernel_kerPointedHom f⟩

/-- Explicit cokernel pointed type `Option {y : Y // y ∉ Set.range f.toFun}` (pointed at `none`)
collapsing `Set.range f.toFun` to the basepoint. -/
@[expose] def cokerPointedObj {X Y : _root_.Pointed.{u}} (f : X ⟶ Y) : _root_.Pointed.{u} :=
  ⟨Option {y : Y // y ∉ Set.range f.toFun}, none⟩

lemma cokerPointedObj_def {X Y : _root_.Pointed.{u}} (f : X ⟶ Y) :
    cokerPointedObj f = ⟨Option {y : Y // y ∉ Set.range f.toFun}, none⟩ := rfl

/-- Canonical quotient map `Y ⟶ cokerPointedObj f` collapsing `Set.range f.toFun` to `none` and
sending `y ∉ Set.range f.toFun` to `some ⟨y, hy⟩`. -/
@[expose] noncomputable def cokerPointedHom {X Y : _root_.Pointed.{u}} (f : X ⟶ Y) :
    Y ⟶ cokerPointedObj f where
  toFun y := @dite _ (y ∈ Set.range f.toFun) (Classical.propDecidable _)
    (fun _ ↦ none) (fun hy ↦ some ⟨y, hy⟩)
  map_point := dite_eq_left_of_eq_true (eq_true ⟨X.point, f.map_point⟩)

lemma cokerPointedHom_def {X Y : _root_.Pointed.{u}} (f : X ⟶ Y) :
    (cokerPointedHom f).toFun =
      fun y ↦ @dite _ (y ∈ Set.range f.toFun) (Classical.propDecidable _)
        (fun _ ↦ none) (fun hy ↦ some ⟨y, hy⟩) := rfl

@[simp]
theorem cokerPointedHom_of_mem_range {X Y : _root_.Pointed.{u}} (f : X ⟶ Y) {y : Y}
    (hy : y ∈ Set.range f.toFun) : (cokerPointedHom f).toFun y = none :=
  dite_eq_left_of_eq_true (eq_true hy)

@[simp]
theorem cokerPointedHom_of_notMem_range {X Y : _root_.Pointed.{u}} (f : X ⟶ Y) {y : Y}
    (hy : y ∉ Set.range f.toFun) : (cokerPointedHom f).toFun y = some ⟨y, hy⟩ :=
  dite_eq_right_of_eq_false (eq_false hy)

/-- `cokerPointedHom f` is a `nullIdeal`-ideal cokernel of `f`. -/
theorem isIdealCokernel_cokerPointedHom {X Y : _root_.Pointed.{u}} (f : X ⟶ Y) :
    IsIdealCokernel nullIdeal f (cokerPointedHom f) := by
  refine ⟨fun x ↦ cokerPointedHom_of_mem_range f ⟨x, rfl⟩, fun W h hh ↦ ?_⟩
  refine ⟨⟨fun o ↦ Option.casesOn o W.point (fun y ↦ h.toFun y.1), rfl⟩, ?_, fun u hu ↦ ?_⟩
  · refine Hom.ext (funext fun y ↦ ?_)
    dsimp
    by_cases hy : y ∈ Set.range f.toFun
    · rcases hy with ⟨x, rfl⟩
      rw [cokerPointedHom_of_mem_range f ⟨x, rfl⟩]
      exact (hh x).symm
    · rw [cokerPointedHom_of_notMem_range f hy]
  · refine Hom.ext (funext fun o ↦ ?_)
    rcases o with _ | ⟨y, hy⟩
    · exact u.map_point
    · have hval := congr_fun (congr_arg Hom.toFun hu) y
      dsimp at hval
      rwa [cokerPointedHom_of_notMem_range f hy] at hval

/-- `(Pointed.{u}, nullIdeal)` has all ideal cokernels. -/
instance instHasIdealCokernelsNullIdeal : HasIdealCokernels nullIdeal.{u} where
  exists_idealCokernel f :=
    ⟨cokerPointedObj f, cokerPointedHom f, isIdealCokernel_cokerPointedHom f⟩

/-- `(Pointed.{u}, nullIdeal)` is a semiexact category. -/
instance instIsSemiexactNullIdeal : IsSemiexact nullIdeal.{u} where

/-! ### Elementwise characterizations in `Pointed.{u}` -/

/-- A morphism `f : X ⟶ Y` in `Pointed.{u}` is a `nullIdeal`-ideal monomorphism if and only if its
preimage of `Y.point` is `{X.point}`. -/
theorem isIdealMono_nullIdeal_iff {X Y : _root_.Pointed.{u}} (f : X ⟶ Y) :
    IsIdealMono nullIdeal f ↔ ∀ x, f.toFun x = Y.point → x = X.point := by
  refine ⟨fun hf x hx ↦ ?_, fun H W h hh w ↦ H (h.toFun w) (hh w)⟩
  exact hf (kerPointedHom f) (isIdealKernel_kerPointedHom f).comp_mem ⟨x, hx⟩

/-- A morphism `f : X ⟶ Y` in `Pointed.{u}` is a `nullIdeal`-ideal epimorphism if and only if
`f.toFun` is surjective. -/
theorem isIdealEpi_nullIdeal_iff {X Y : _root_.Pointed.{u}} (f : X ⟶ Y) :
    IsIdealEpi nullIdeal f ↔ Function.Surjective f.toFun := by
  refine ⟨fun hf y ↦ ?_, fun hsurj W h hh y ↦ ?_⟩
  · by_contra hy
    have hnone := hf (cokerPointedHom f) (isIdealCokernel_cokerPointedHom f).comp_mem y
    rw [cokerPointedHom_of_notMem_range f hy] at hnone
    cases hnone
  · obtain ⟨x, rfl⟩ := hsurj y
    exact hh x

/-- In `(Pointed.{u}, nullIdeal)`, the class `idealKernels nullIdeal` consists precisely of the
injective pointed maps. -/
theorem idealKernels_nullIdeal_iff {X Y : _root_.Pointed.{u}} (f : X ⟶ Y) :
    idealKernels nullIdeal f ↔ Function.Injective f.toFun := by
  refine ⟨fun ⟨Z, g, hfg⟩ a b hab ↦ ?_, fun hinj ↦ ⟨cokerPointedObj f, cokerPointedHom f, ?_⟩⟩
  · let e := hfg.uniqueIso (isIdealKernel_kerPointedHom g)
    have hbij := (isIso_iff_bijective e.hom).1 inferInstance
    have hcomp := congr_arg Hom.toFun (hfg.uniqueIso_hom_comp (isIdealKernel_kerPointedHom g))
    have heq : (e.hom.toFun a).1 = (e.hom.toFun b).1 := by
      have ha := congr_fun hcomp a
      have hb := congr_fun hcomp b
      dsimp at ha hb
      rw [ha, hb, hab]
    exact hbij.1 (Subtype.ext heq)
  · refine ⟨(isIdealCokernel_cokerPointedHom f).comp_mem, fun W h hh ↦ ?_⟩
    have hmem : ∀ w : W, h.toFun w ∈ Set.range f.toFun := fun w ↦ by
      by_contra hw
      have h0 := hh w
      dsimp at h0
      rw [cokerPointedHom_of_notMem_range f hw] at h0
      cases h0
    let liftFun : W → X := fun w ↦ Classical.choose (hmem w)
    have hlift : ∀ w, f.toFun (liftFun w) = h.toFun w :=
      fun w ↦ Classical.choose_spec (hmem w)
    have hpt : liftFun W.point = X.point :=
      hinj ((hlift W.point).trans (h.map_point.trans f.map_point.symm))
    refine ⟨⟨liftFun, hpt⟩, Hom.ext (funext hlift), fun u hu ↦ Hom.ext (funext fun w ↦ ?_)⟩
    exact hinj ((congr_fun (congr_arg Hom.toFun hu) w).trans (hlift w).symm)

/-- In `(Pointed.{u}, nullIdeal)`, the class `idealCokernels nullIdeal` consists precisely of the
surjective pointed maps injective outside the preimage of the codomain basepoint. -/
theorem idealCokernels_nullIdeal_iff {X Y : _root_.Pointed.{u}} (f : X ⟶ Y) :
    idealCokernels nullIdeal f ↔
      Function.Surjective f.toFun ∧
        ∀ x₁ x₂, f.toFun x₁ = f.toFun x₂ → f.toFun x₁ ≠ Y.point → x₁ = x₂ := by
  refine ⟨fun ⟨W, g, hgf⟩ ↦
      ⟨(isIdealEpi_nullIdeal_iff f).1 (IsIdealCokernel.isIdealEpi hgf), ?_⟩,
    fun ⟨hsurj, hinj_off⟩ ↦ ⟨kerPointedObj f, kerPointedHom f, ?_⟩⟩
  · intro x₁ x₂ h12 hne
    let e := (isIdealCokernel_cokerPointedHom g).uniqueIso hgf
    have hbij := (isIso_iff_bijective e.hom).1 inferInstance
    have hcomp := congr_arg Hom.toFun ((isIdealCokernel_cokerPointedHom g).comp_uniqueIso_hom hgf)
    have hx₁ : x₁ ∉ Set.range g.toFun := fun hm ↦ hne (by
      have h1 := (congr_fun hcomp x₁).symm
      dsimp at h1
      rw [h1, cokerPointedHom_of_mem_range g hm]
      exact e.hom.map_point)
    have hx₂ : x₂ ∉ Set.range g.toFun := fun hm ↦ hne (by
      rw [h12]
      have h2 := (congr_fun hcomp x₂).symm
      dsimp at h2
      rw [h2, cokerPointedHom_of_mem_range g hm]
      exact e.hom.map_point)
    have heq : e.hom.toFun (some ⟨x₁, hx₁⟩) = e.hom.toFun (some ⟨x₂, hx₂⟩) := by
      have h1 := (congr_fun hcomp x₁).symm
      have h2 := (congr_fun hcomp x₂).symm
      dsimp at h1 h2
      rw [cokerPointedHom_of_notMem_range g hx₁] at h1
      rw [cokerPointedHom_of_notMem_range g hx₂] at h2
      exact h1.symm.trans (h12.trans h2)
    exact congr_arg Subtype.val (Option.some.inj (hbij.1 heq))
  · refine ⟨(isIdealKernel_kerPointedHom f).comp_mem, fun Z h hh ↦ ?_⟩
    let sec : Y → X := fun y ↦ Classical.choose (hsurj y)
    have hsec : ∀ y, f.toFun (sec y) = y := fun y ↦ Classical.choose_spec (hsurj y)
    have hpt : h.toFun (sec Y.point) = Z.point := hh ⟨sec Y.point, hsec Y.point⟩
    refine ⟨⟨fun y ↦ h.toFun (sec y), hpt⟩, Hom.ext (funext fun x ↦ ?_), fun u hu ↦ ?_⟩
    · dsimp
      by_cases hx : f.toFun x = Y.point
      · have h1 : h.toFun (sec (f.toFun x)) = Z.point :=
          hh ⟨sec (f.toFun x), (hsec (f.toFun x)).trans hx⟩
        have h2 : h.toFun x = Z.point := hh ⟨x, hx⟩
        exact h1.trans h2.symm
      · rw [hinj_off (sec (f.toFun x)) x (hsec (f.toFun x))
          (by rw [hsec (f.toFun x)]; exact hx)]
    · refine Hom.ext (funext fun y ↦ ?_)
      have hy := congr_fun (congr_arg Hom.toFun hu) (sec y)
      dsimp at hy
      rwa [hsec y] at hy

/-- In `(Pointed.{u}, nullIdeal)`, a morphism `f : X ⟶ Y` is `nullIdeal`-exact if and only if
`f.toFun` is injective outside `f.toFun ⁻¹' {Y.point}`. -/
theorem isIdealExactMor_nullIdeal_iff {X Y : _root_.Pointed.{u}} (f : X ⟶ Y) :
    IsIdealExactMor nullIdeal f ↔
      ∀ x₁ x₂, f.toFun x₁ = f.toFun x₂ → f.toFun x₁ ≠ Y.point → x₁ = x₂ := by
  rw [isIdealExactMor_iff_exists_cokernel_comp_kernel]
  refine ⟨fun ⟨Q, q, i, hq, hi, hqi⟩ x₁ x₂ h12 hne ↦ ?_, fun hinj_off ↦ ?_⟩
  · subst hqi
    have hi_inj := (idealKernels_nullIdeal_iff i).1 hi
    have hq_coker := (idealCokernels_nullIdeal_iff q).1 hq
    refine hq_coker.2 x₁ x₂ (hi_inj h12) fun hq0 ↦ hne ?_
    dsimp
    rw [hq0, i.map_point]
  · let Q : _root_.Pointed.{u} := ⟨Set.range f.toFun, ⟨Y.point, X.point, f.map_point⟩⟩
    let q : X ⟶ Q := ⟨fun x ↦ ⟨f.toFun x, x, rfl⟩, Subtype.ext f.map_point⟩
    let i : Q ⟶ Y := ⟨Subtype.val, rfl⟩
    refine ⟨Q, q, i, (idealCokernels_nullIdeal_iff q).2 ⟨?_, ?_⟩,
      (idealKernels_nullIdeal_iff i).2 Subtype.val_injective, Hom.ext rfl⟩
    · rintro ⟨_, x, rfl⟩
      exact ⟨x, rfl⟩
    · intro x₁ x₂ h12 hne
      exact hinj_off x₁ x₂ (congr_arg Subtype.val h12) fun h0 ↦ hne (Subtype.ext h0)

/-- In `(Pointed.{u}, nullIdeal)`, a composable pair `(f, g)` is `nullIdeal`-exact at `Y` if and
only if `Set.range f.toFun = {y | g.toFun y = Z.point}`. -/
theorem isExactAt_nullIdeal_iff {X Y Z : _root_.Pointed.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsExactAt nullIdeal f g ↔ Set.range f.toFun = {y | g.toFun y = Z.point} := by
  let Im_f : _root_.Pointed.{u} := ⟨Set.range f.toFun, ⟨Y.point, X.point, f.map_point⟩⟩
  let im_f : Im_f ⟶ Y := ⟨Subtype.val, rfl⟩
  have him_coker : IsIdealKernel nullIdeal im_f (cokerPointedHom f) := by
    refine ⟨fun ⟨y, hy⟩ ↦ cokerPointedHom_of_mem_range f hy, fun W h hh ↦ ?_⟩
    have hmem : ∀ w, h.toFun w ∈ Set.range f.toFun := fun w ↦ by
      by_contra hw
      have h0 := hh w
      dsimp at h0
      rw [cokerPointedHom_of_notMem_range f hw] at h0
      cases h0
    refine ⟨⟨fun w ↦ ⟨h.toFun w, hmem w⟩, Subtype.ext h.map_point⟩, Hom.ext rfl, fun u hu ↦ ?_⟩
    exact Hom.ext (funext fun w ↦ Subtype.ext (congr_fun (congr_arg Hom.toFun hu) w))
  let eQ := (coker_isIdealCokernel nullIdeal f).uniqueIso (isIdealCokernel_cokerPointedHom f)
  have him_chosen : IsIdealKernel nullIdeal im_f (coker nullIdeal f) := by
    refine (isIdealKernel_comp_iso_iff im_f (coker nullIdeal f) eQ).1 ?_
    rwa [(coker_isIdealCokernel nullIdeal f).comp_uniqueIso_hom]
  have hex_iff : IsExactAt nullIdeal f g ↔ IsIdealKernel nullIdeal im_f g := by
    rw [isExactAt_iff,
      ← (im_isIdealKernel nullIdeal f).uniqueIso_hom_comp him_chosen,
      isIdealKernel_iso_comp_iff]
  rw [hex_iff]
  refine ⟨fun h ↦ Set.Subset.antisymm ?_ (fun y hy ↦ ?_), fun heq ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact h.comp_mem ⟨f.toFun x, ⟨x, rfl⟩⟩
  · let u := h.lift (kerPointedHom g) (isIdealKernel_kerPointedHom g).comp_mem
    have hu : (u.toFun ⟨y, hy⟩).1 = y :=
      congr_fun (congr_arg Hom.toFun
        (h.lift_comp (kerPointedHom g) (isIdealKernel_kerPointedHom g).comp_mem)) ⟨y, hy⟩
    rw [← hu]
    exact (u.toFun ⟨y, hy⟩).2
  · let eqv : Im_f ≃ kerPointedObj g :=
      { toFun z := ⟨z.1, (Set.ext_iff.1 heq z.1).1 z.2⟩
        invFun z := ⟨z.1, (Set.ext_iff.1 heq z.1).2 z.2⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    let e : Im_f ≅ kerPointedObj g := _root_.Pointed.Iso.mk eqv rfl
    have he : e.hom ≫ kerPointedHom g = im_f := Hom.ext rfl
    rw [← he]
    exact (isIdealKernel_iso_comp_iff e (kerPointedHom g) g).2
      (isIdealKernel_kerPointedHom g)

/-! ### Composition stability and counterexamples in `Pointed.{u}` -/

/-- `idealKernels nullIdeal` is closed under composition. -/
instance instIsStableUnderCompositionIdealKernelsNullIdeal :
    (idealKernels nullIdeal.{u}).IsStableUnderComposition where
  comp_mem f g hf hg :=
    (idealKernels_nullIdeal_iff (f ≫ g)).2
      (((idealKernels_nullIdeal_iff g).1 hg).comp ((idealKernels_nullIdeal_iff f).1 hf))

/-- `idealCokernels nullIdeal` is closed under composition. -/
instance instIsStableUnderCompositionIdealCokernelsNullIdeal :
    (idealCokernels nullIdeal.{u}).IsStableUnderComposition where
  comp_mem f g hf hg := by
    obtain ⟨hf_surj, hf_inj⟩ := (idealCokernels_nullIdeal_iff f).1 hf
    obtain ⟨hg_surj, hg_inj⟩ := (idealCokernels_nullIdeal_iff g).1 hg
    refine (idealCokernels_nullIdeal_iff (f ≫ g)).2 ⟨hg_surj.comp hf_surj, fun x₁ x₂ h12 hne ↦ ?_⟩
    have hf12 : f.toFun x₁ = f.toFun x₂ := hg_inj _ _ h12 hne
    refine hf_inj x₁ x₂ hf12 fun hf0 ↦ hne ?_
    dsimp
    rw [hf0, g.map_point]

/-- In `(Pointed.{u}, nullIdeal)`, every composite `i ≫ q` of an ideal kernel `i` followed by an
ideal cokernel `q` is `nullIdeal`-exact. -/
theorem isIdealExactMor_comp_nullIdeal {A B C_obj : _root_.Pointed.{u}} {i : A ⟶ B}
    {q : B ⟶ C_obj} (hi : idealKernels nullIdeal i) (hq : idealCokernels nullIdeal q) :
    IsIdealExactMor nullIdeal (i ≫ q) := by
  have hi_inj := (idealKernels_nullIdeal_iff i).1 hi
  obtain ⟨_, hq_inj⟩ := (idealCokernels_nullIdeal_iff q).1 hq
  exact (isIdealExactMor_nullIdeal_iff (i ≫ q)).2 fun a₁ a₂ h12 hne ↦
    hi_inj (hq_inj (i.toFun a₁) (i.toFun a₂) h12 hne)

/-- Subquotient homology factorization in `(Pointed.{u}, nullIdeal)`:
every composite `i ≫ q` of an ideal kernel `i` followed by an ideal cokernel `q` factors as an
ideal cokernel `π` followed by an ideal kernel `ι`. -/
theorem exists_homologyFactorization_nullIdeal {A B C_obj : _root_.Pointed.{u}} {i : A ⟶ B}
    {q : B ⟶ C_obj} (hi : idealKernels nullIdeal i) (hq : idealCokernels nullIdeal q) :
    ∃ (H : _root_.Pointed.{u}) (π : A ⟶ H) (ι : H ⟶ C_obj),
      idealCokernels nullIdeal π ∧ idealKernels nullIdeal ι ∧ i ≫ q = π ≫ ι := by
  obtain ⟨H, π, ι, hπ, hι, heq⟩ :=
    (isIdealExactMor_iff_exists_cokernel_comp_kernel nullIdeal (i ≫ q)).1
      (isIdealExactMor_comp_nullIdeal hi hq)
  exact ⟨H, π, ι, hπ, hι, heq.symm⟩

/-- `(Pointed.{u}, nullIdeal)` is a Grandis `ex2`-category. -/
instance instIsEx2NullIdeal : IsEx2 nullIdeal.{u} where
  idealKernels_isStableUnderComposition := inferInstance
  idealCokernels_isStableUnderComposition := inferInstance

/-- `(Pointed.{u}, nullIdeal)` is a Grandis homological (`ex3`) category. -/
instance instIsGrandisHomologicalNullIdeal : IsGrandisHomological nullIdeal.{u} where
  exists_homologyFactorization {_ _ _} {_ _} hi hq _ := exists_homologyFactorization_nullIdeal hi hq

/-- Two-element pointed type `(Fin 2, 0)` in `Pointed.{0}`. -/
abbrev finTwoPointed : _root_.Pointed.{0} := _root_.Pointed.of (0 : Fin 2)

/-- Three-element pointed type `(Fin 3, 0)` in `Pointed.{0}`. -/
abbrev finThreePointed : _root_.Pointed.{0} := _root_.Pointed.of (0 : Fin 3)

/-- Inclusion morphism `β : (Fin 2, 0) ⟶ (Fin 3, 0)` sending `0 ↦ 0` and `1 ↦ 1`. -/
@[expose] def pointedCancelBeta : finTwoPointed ⟶ finThreePointed := ⟨fun | 0 => 0 | 1 => 1, rfl⟩

/-- Collapsing morphism `α : (Fin 3, 0) ⟶ (Fin 2, 0)` sending `0 ↦ 0` and `1, 2 ↦ 1`. -/
@[expose] def pointedCancelAlpha : finThreePointed ⟶ finTwoPointed :=
  ⟨fun | 0 => 0 | 1 => 1 | 2 => 1, rfl⟩

@[simp]
theorem pointedCancelBeta_comp_alpha :
    pointedCancelBeta ≫ pointedCancelAlpha = 𝟙 finTwoPointed := by
  refine Hom.ext (funext fun x ↦ ?_)
  dsimp [pointedCancelBeta, pointedCancelAlpha]
  fin_cases x <;> rfl

/-- `pointedCancelBeta ≫ pointedCancelAlpha` belongs to `idealCokernels nullIdeal`. -/
theorem idealCokernels_pointedCancelBeta_comp_alpha :
    idealCokernels nullIdeal (pointedCancelBeta ≫ pointedCancelAlpha) := by
  rw [pointedCancelBeta_comp_alpha]
  exact CategoryTheory.MorphismProperty.ContainsIdentities.id_mem _

/-- `pointedCancelAlpha` is a `nullIdeal`-ideal monomorphism (`α ⁻¹' {0} = {0}`). -/
theorem isIdealMono_pointedCancelAlpha : IsIdealMono nullIdeal pointedCancelAlpha := by
  rw [isIdealMono_nullIdeal_iff]
  intro x hx
  fin_cases x
  · rfl
  · cases hx
  · cases hx

/-- `pointedCancelAlpha` is not a categorical monomorphism in `Pointed.{0}`. -/
theorem not_mono_pointedCancelAlpha : ¬ Mono pointedCancelAlpha := by
  intro hmono
  let β' : finTwoPointed ⟶ finThreePointed := ⟨fun | 0 => 0 | 1 => 2, rfl⟩
  have hcomp : pointedCancelBeta ≫ pointedCancelAlpha = β' ≫ pointedCancelAlpha := by
    refine Hom.ext (funext fun x ↦ ?_)
    dsimp [pointedCancelBeta, pointedCancelAlpha, β']
    fin_cases x <;> rfl
  have heq := (cancel_mono pointedCancelAlpha).1 hcomp
  have h1 : (1 : Fin 3) = 2 := congr_fun (congr_arg Hom.toFun heq) 1
  revert h1
  decide

/-- `pointedCancelAlpha` does not belong to `idealCokernels nullIdeal`. -/
theorem not_idealCokernels_pointedCancelAlpha :
    ¬ idealCokernels nullIdeal pointedCancelAlpha := by
  rw [idealCokernels_nullIdeal_iff]
  rintro ⟨_, hinj_off⟩
  have h12 : (1 : Fin 3) = 2 := hinj_off 1 2 rfl (by decide)
  revert h12
  decide

/-- Sharpness witness in `(Pointed.{0}, nullIdeal)`: there exist morphisms `β` and `α` such that
`β ≫ α` belongs to `idealCokernels nullIdeal` and `α` is a `nullIdeal`-ideal monomorphism, yet `α`
is not monic and does not belong to `idealCokernels nullIdeal`. -/
theorem exists_comp_idealCokernels_not_idealCokernels_pointed :
    ∃ (X Y Z : _root_.Pointed.{0}) (β : X ⟶ Y) (α : Y ⟶ Z),
      idealCokernels nullIdeal (β ≫ α) ∧ IsIdealMono nullIdeal α ∧ ¬ Mono α ∧
        ¬ idealCokernels nullIdeal α :=
  ⟨finTwoPointed, finThreePointed, finTwoPointed, pointedCancelBeta, pointedCancelAlpha,
    idealCokernels_pointedCancelBeta_comp_alpha, isIdealMono_pointedCancelAlpha,
    not_mono_pointedCancelAlpha, not_idealCokernels_pointedCancelAlpha⟩

/-- Dual sharpness witness in `(Pointed.{0}ᵒᵖ, nullIdeal.op)`: there exist morphisms `α` and `β`
such that `α ≫ β` belongs to `idealKernels nullIdeal.op` and `α` is a `nullIdeal.op`-ideal
epimorphism, yet `α` is not epic and does not belong to `idealKernels nullIdeal.op`. -/
theorem exists_comp_idealKernels_not_idealKernels_pointedOp :
    ∃ (X Y Z : _root_.Pointed.{0}ᵒᵖ) (α : X ⟶ Y) (β : Y ⟶ Z),
      idealKernels nullIdeal.op (α ≫ β) ∧ IsIdealEpi nullIdeal.op α ∧ ¬ Epi α ∧
        ¬ idealKernels nullIdeal.op α := by
  refine ⟨Opposite.op finTwoPointed, Opposite.op finThreePointed, Opposite.op finTwoPointed,
    pointedCancelAlpha.op, pointedCancelBeta.op, ?_, ?_, ?_, ?_⟩
  · rw [← op_comp, idealKernels_op_iff]
    exact idealCokernels_pointedCancelBeta_comp_alpha
  · rw [isIdealEpi_op_iff]
    exact isIdealMono_pointedCancelAlpha
  · intro hepi
    refine not_mono_pointedCancelAlpha ⟨fun {W} u v huv ↦ ?_⟩
    exact Quiver.Hom.op_inj ((cancel_epi pointedCancelAlpha.op).1
      (by rw [← op_comp, ← op_comp, huv]))
  · rw [idealKernels_op_iff]
    exact not_idealCokernels_pointedCancelAlpha

/-- The category `Pointed.{u}` of pointed types admits no `Preadditive` structure. -/
theorem isEmpty_preadditive : IsEmpty (Preadditive _root_.Pointed.{u}) := ⟨fun hP ↦ by
  have hZ : Limits.HasZeroObject _root_.Pointed.{u} :=
    ⟨⟨_root_.Pointed.of PUnit.unit.{u + 1}, isZero_of_punit⟩⟩
  have hle := @idealMonos_zeroIdeal_le_monomorphisms _root_.Pointed.{u} _ hP hZ
  rw [zeroIdeal_eq_nullIdeal] at hle
  let B₂ : _root_.Pointed.{u} := _root_.Pointed.of (ULift.up true : ULift.{u} Bool)
  let X₃ : _root_.Pointed.{u} := _root_.Pointed.of (ULift.up (0 : Fin 3) : ULift.{u} (Fin 3))
  let α : X₃ ⟶ B₂ := ⟨fun x ↦ ULift.up (decide (x.down = 0)), rfl⟩
  have hα : IsIdealMono nullIdeal α := (isIdealMono_nullIdeal_iff α).2 fun ⟨x⟩ hx ↦ by
    fin_cases x
    · rfl
    · cases hx
    · cases hx
  have hmono : Mono α := (CategoryTheory.MorphismProperty.monomorphisms.iff α).1 (hle α hα)
  let g₁ : B₂ ⟶ X₃ := ⟨fun b ↦ ULift.up (if b.down then 0 else 1), rfl⟩
  let g₂ : B₂ ⟶ X₃ := ⟨fun b ↦ ULift.up (if b.down then 0 else 2), rfl⟩
  have hcomp : g₁ ≫ α = g₂ ≫ α := Hom.ext (funext fun ⟨b⟩ ↦ by cases b <;> rfl)
  have heq := congr_arg ULift.down (congr_fun (congr_arg Hom.toFun ((cancel_mono α).1 hcomp))
    (ULift.up false))
  dsimp [g₁, g₂] at heq
  revert heq
  decide⟩

end Pointed

/-! ## Groups `(GrpCat.{u}, PaperLib.CategoryTheory.MorphismProperty.zeroIdeal GrpCat.{u})` -/

namespace GrpCat

open _root_.GrpCat (of ofHom hom_ext isZero_iff_subsingleton isZero_of_subsingleton)

private lemma isIso_grpCat_iff_bijective {X Y : _root_.GrpCat.{u}} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective f.hom :=
  ⟨fun _ ↦ (asIso f).groupIsoToMulEquiv.bijective,
   fun hbij ↦ (MulEquiv.ofBijective f.hom hbij).toGrpIso.isIso_hom⟩

/-- A morphism `f : X ⟶ Y` in `GrpCat.{u}` belongs to `zeroIdeal GrpCat.{u}` if and only if its
underlying homomorphism `f.hom` is trivial (`f.hom = 1`). -/
@[grind =]
theorem zeroIdeal_grpCat_iff {X Y : _root_.GrpCat.{u}} (f : X ⟶ Y) :
    zeroIdeal _root_.GrpCat.{u} f ↔ f.hom = 1 := by
  rw [zeroIdeal_iff, ObjectProperty.factorsThrough_iff]
  refine ⟨fun ⟨Q, hQ, u, v, huv⟩ ↦ ?_, fun hf ↦ ?_⟩
  · subst huv
    have : Subsingleton Q := isZero_iff_subsingleton.1 hQ
    ext x
    exact (congr_arg v (Subsingleton.elim (u x) 1)).trans v.hom.map_one
  · refine ⟨of PUnit.{u + 1}, isZero_of_subsingleton _, ofHom 1, ofHom 1, ?_⟩
    ext x
    simp [hf]

/-- Elementwise characterization of `zeroIdeal GrpCat.{u}`. -/
theorem zeroIdeal_grpCat_iff_forall {X Y : _root_.GrpCat.{u}} (f : X ⟶ Y) :
    zeroIdeal _root_.GrpCat.{u} f ↔ ∀ x : X, f x = 1 := by
  rw [zeroIdeal_grpCat_iff, DFunLike.ext_iff]
  rfl

/-- For any morphism `f : X ⟶ Y` in `GrpCat.{u}`, the subgroup inclusion `f.hom.ker.subtype` is a
`zeroIdeal GrpCat.{u}`-ideal kernel of `f`. -/
theorem isIdealKernel_ker_subtype {X Y : _root_.GrpCat.{u}} (f : X ⟶ Y) :
    IsIdealKernel (zeroIdeal _root_.GrpCat.{u})
      (ofHom f.hom.ker.subtype : of f.hom.ker ⟶ X) f := by
  refine ⟨(zeroIdeal_grpCat_iff_forall _).2 fun x ↦ x.2, fun W h hh ↦ ?_⟩
  have hh' : ∀ w : W, f (h w) = 1 := (zeroIdeal_grpCat_iff_forall _).1 hh
  refine ⟨ofHom (h.hom.codRestrict f.hom.ker hh'), hom_ext (MonoidHom.ext fun _ ↦ rfl),
    fun u hu ↦ hom_ext (MonoidHom.ext fun w ↦ Subtype.ext ?_)⟩
  exact ConcreteCategory.congr_hom hu w

/-- For any morphism `f : X ⟶ Y` in `GrpCat.{u}`, the quotient projection onto
`Y ⧸ Subgroup.normalClosure (f.hom.range : Set Y)` is a `zeroIdeal GrpCat.{u}`-ideal cokernel of
`f`. -/
theorem isIdealCokernel_mk_normalClosure {X Y : _root_.GrpCat.{u}} (f : X ⟶ Y) :
    IsIdealCokernel (zeroIdeal _root_.GrpCat.{u}) f
      (ofHom (QuotientGroup.mk' (Subgroup.normalClosure (f.hom.range : Set Y))) :
        Y ⟶ of (Y ⧸ Subgroup.normalClosure (f.hom.range : Set Y))) := by
  let N_f := Subgroup.normalClosure (f.hom.range : Set Y)
  refine ⟨(zeroIdeal_grpCat_iff_forall _).2 fun x ↦
    (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨x, rfl⟩),
    fun W h hh ↦ ?_⟩
  have hh' : ∀ x : X, h (f x) = 1 := (zeroIdeal_grpCat_iff_forall _).1 hh
  have hle : N_f ≤ h.hom.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨x, rfl⟩
    exact hh' x
  refine ⟨ofHom (QuotientGroup.lift N_f h.hom hle), hom_ext (MonoidHom.ext fun _ ↦ rfl),
    fun u hu ↦ hom_ext (MonoidHom.ext ((QuotientGroup.mk'_surjective N_f).forall.2 fun y ↦
      ConcreteCategory.congr_hom hu y))⟩

/-- `(GrpCat.{u}, zeroIdeal GrpCat.{u})` has all ideal kernels. -/
instance instHasIdealKernelsZeroIdealGrpCat :
    HasIdealKernels (zeroIdeal _root_.GrpCat.{u}) where
  exists_idealKernel f := ⟨of f.hom.ker, ofHom f.hom.ker.subtype, isIdealKernel_ker_subtype f⟩

/-- `(GrpCat.{u}, zeroIdeal GrpCat.{u})` has all ideal cokernels. -/
instance instHasIdealCokernelsZeroIdealGrpCat :
    HasIdealCokernels (zeroIdeal _root_.GrpCat.{u}) where
  exists_idealCokernel {_ Y} f :=
    ⟨of (Y ⧸ Subgroup.normalClosure (f.hom.range : Set Y)),
     ofHom (QuotientGroup.mk' (Subgroup.normalClosure (f.hom.range : Set Y))),
     isIdealCokernel_mk_normalClosure f⟩

/-- `(GrpCat.{u}, zeroIdeal GrpCat.{u})` is a semiexact category. -/
instance instIsSemiexactZeroIdealGrpCat :
    IsSemiexact (zeroIdeal _root_.GrpCat.{u}) where

/-! ### Group-theoretic characterizations in `GrpCat.{u}` -/

/-- In `(GrpCat.{u}, zeroIdeal GrpCat.{u})`, a morphism `f : X ⟶ Y` is an ideal monomorphism if
and only if `f.hom` is injective. -/
theorem isIdealMono_zeroIdeal_grpCat_iff {X Y : _root_.GrpCat.{u}} (f : X ⟶ Y) :
    IsIdealMono (zeroIdeal _root_.GrpCat.{u}) f ↔ Function.Injective f.hom := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  refine ⟨fun hf x hx ↦ ?_, fun H W h hh ↦ (zeroIdeal_grpCat_iff_forall _).2 fun w ↦ ?_⟩
  · have h0 := (zeroIdeal_grpCat_iff_forall _).1
      (hf (ofHom f.hom.ker.subtype) (isIdealKernel_ker_subtype f).comp_mem) ⟨x, hx⟩
    exact Subgroup.mem_bot.2 h0
  · exact Subgroup.mem_bot.1 (H ((zeroIdeal_grpCat_iff_forall _).1 hh w))

/-- In `(GrpCat.{u}, zeroIdeal GrpCat.{u})`, a morphism `f : X ⟶ Y` is an ideal epimorphism if and
only if the normal closure of `f.hom.range` in `Y` is `⊤`. -/
theorem isIdealEpi_zeroIdeal_grpCat_iff {X Y : _root_.GrpCat.{u}} (f : X ⟶ Y) :
    IsIdealEpi (zeroIdeal _root_.GrpCat.{u}) f ↔
      Subgroup.normalClosure (f.hom.range : Set Y) = ⊤ := by
  let N_f := Subgroup.normalClosure (f.hom.range : Set Y)
  refine ⟨fun hf ↦ eq_top_iff.2 fun y _ ↦ ?_,
    fun htop W h hh ↦ (zeroIdeal_grpCat_iff_forall _).2 ?_⟩
  · have h0 := (zeroIdeal_grpCat_iff_forall _).1
      (hf _ (isIdealCokernel_mk_normalClosure f).comp_mem) y
    exact (QuotientGroup.eq_one_iff y).1 h0
  · have hle : N_f ≤ h.hom.ker := by
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨x, rfl⟩
      exact (zeroIdeal_grpCat_iff_forall _).1 hh x
    intro y
    have hy : y ∈ N_f := by
      change y ∈ Subgroup.normalClosure (f.hom.range : Set Y)
      rw [htop]
      trivial
    exact hle hy

/-- In `(GrpCat.{u}, zeroIdeal GrpCat.{u})`, `idealKernels` consists precisely of the injective
group homomorphisms whose range subgroup is normal in the codomain. -/
theorem idealKernels_zeroIdeal_grpCat_iff {X Y : _root_.GrpCat.{u}} (f : X ⟶ Y) :
    idealKernels (zeroIdeal _root_.GrpCat.{u}) f ↔
      Function.Injective f.hom ∧ f.hom.range.Normal := by
  refine ⟨fun ⟨Z, g, hfg⟩ ↦ ?_, fun ⟨hinj, hnorm⟩ ↦ ?_⟩
  · let e := hfg.uniqueIso (isIdealKernel_ker_subtype g)
    have hcomp : e.hom ≫ ofHom g.hom.ker.subtype = f :=
      hfg.uniqueIso_hom_comp (isIdealKernel_ker_subtype g)
    have hbij := (isIso_grpCat_iff_bijective e.hom).1 inferInstance
    have hinj : Function.Injective f.hom := by
      rw [← hcomp]
      exact Subtype.val_injective.comp hbij.1
    have hrange : f.hom.range = g.hom.ker := by
      ext y
      refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hy ↦ ?_⟩
      · rw [← hx, ← hcomp]
        exact (e.hom x).2
      · obtain ⟨x, hx⟩ := hbij.2 ⟨y, hy⟩
        exact ⟨x, by rw [← hcomp]; exact congr_arg Subtype.val hx⟩
    exact ⟨hinj, hrange ▸ inferInstance⟩
  · let π : Y ⟶ of (Y ⧸ f.hom.range) := ofHom (QuotientGroup.mk' f.hom.range)
    have hbij : Function.Bijective f.hom.rangeRestrict :=
      ⟨fun a b h ↦ hinj (congr_arg Subtype.val h), f.hom.rangeRestrict_surjective⟩
    let e : X ≅ of π.hom.ker :=
      ((MulEquiv.ofBijective f.hom.rangeRestrict hbij).trans
        (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' f.hom.range).symm)).toGrpIso
    have he : e.hom ≫ ofHom π.hom.ker.subtype = f := hom_ext (MonoidHom.ext fun _ ↦ rfl)
    refine ⟨of (Y ⧸ f.hom.range), π, ?_⟩
    have hk' := (isIdealKernel_iso_comp_iff e _ π).2 (isIdealKernel_ker_subtype π)
    rwa [he] at hk'

/-- In `(GrpCat.{u}, zeroIdeal GrpCat.{u})`, `idealCokernels` consists precisely of the surjective
group homomorphisms. -/
theorem idealCokernels_zeroIdeal_grpCat_iff {X Y : _root_.GrpCat.{u}} (f : X ⟶ Y) :
    idealCokernels (zeroIdeal _root_.GrpCat.{u}) f ↔ Function.Surjective f.hom := by
  refine ⟨fun ⟨W, g, hgf⟩ ↦ ?_, fun hsurj ↦ ?_⟩
  · let e := (isIdealCokernel_mk_normalClosure g).uniqueIso hgf
    have hcomp := (isIdealCokernel_mk_normalClosure g).comp_uniqueIso_hom hgf
    have hbij := (isIso_grpCat_iff_bijective e.hom).1 inferInstance
    rw [← hcomp]
    exact hbij.2.comp (QuotientGroup.mk'_surjective _)
  · let k : of f.hom.ker ⟶ X := ofHom f.hom.ker.subtype
    let e : of (X ⧸ f.hom.ker) ≅ Y :=
      (QuotientGroup.quotientKerEquivOfSurjective f.hom hsurj).toGrpIso
    have hcl : Subgroup.normalClosure (k.hom.range : Set X) = f.hom.ker := by
      have hk_range : k.hom.range = f.hom.ker := Subgroup.range_subtype f.hom.ker
      rw [hk_range]
      exact Subgroup.normalClosure_eq_self f.hom.ker
    let eQ : of (X ⧸ Subgroup.normalClosure (k.hom.range : Set X)) ≅ of (X ⧸ f.hom.ker) :=
      (QuotientGroup.congr _ _ (MulEquiv.refl X) (by simpa using hcl)).toGrpIso
    have he : ofHom (QuotientGroup.mk' (Subgroup.normalClosure (k.hom.range : Set X))) ≫
        (eQ ≪≫ e).hom = f := hom_ext (MonoidHom.ext fun _ ↦ rfl)
    refine ⟨of f.hom.ker, k, ?_⟩
    have hc' := (isIdealCokernel_comp_iso_iff k _ (eQ ≪≫ e)).2
      (isIdealCokernel_mk_normalClosure k)
    rwa [he] at hc'

/-- `idealCokernels (zeroIdeal GrpCat.{u})` is closed under composition. -/
instance instIsStableUnderCompositionIdealCokernelsZeroIdealGrpCat :
    (idealCokernels (zeroIdeal _root_.GrpCat.{u})).IsStableUnderComposition where
  comp_mem f g hf hg :=
    (idealCokernels_zeroIdeal_grpCat_iff (f ≫ g)).2
      (((idealCokernels_zeroIdeal_grpCat_iff g).1 hg).comp
        ((idealCokernels_zeroIdeal_grpCat_iff f).1 hf))

/-- In `(GrpCat.{u}, zeroIdeal GrpCat.{u})`, a morphism `f : X ⟶ Y` is `zeroIdeal`-exact if and
only if its range `f.hom.range` is a normal subgroup of `Y`. -/
theorem isIdealExactMor_zeroIdeal_grpCat_iff {X Y : _root_.GrpCat.{u}} (f : X ⟶ Y) :
    IsIdealExactMor (zeroIdeal _root_.GrpCat.{u}) f ↔ f.hom.range.Normal := by
  rw [isIdealExactMor_iff_exists_cokernel_comp_kernel]
  refine ⟨fun ⟨Q, q, i, hq, hi, hqi⟩ ↦ ?_, fun hnorm ↦ ?_⟩
  · subst hqi
    have hq_surj := (idealCokernels_zeroIdeal_grpCat_iff q).1 hq
    obtain ⟨_, hi_norm⟩ := (idealKernels_zeroIdeal_grpCat_iff i).1 hi
    have hrange : (q ≫ i).hom.range = i.hom.range := by
      ext y
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨q x, hx⟩, fun ⟨z, hz⟩ ↦
        let ⟨x, hx⟩ := hq_surj z
        ⟨x, by simpa [hx] using hz⟩⟩
    exact hrange ▸ hi_norm
  · let q : X ⟶ of f.hom.range := ofHom f.hom.rangeRestrict
    let i : of f.hom.range ⟶ Y := ofHom f.hom.range.subtype
    refine ⟨of f.hom.range, q, i,
      (idealCokernels_zeroIdeal_grpCat_iff q).2 f.hom.rangeRestrict_surjective,
      (idealKernels_zeroIdeal_grpCat_iff i).2
        ⟨Subtype.val_injective, by dsimp [i]; rw [Subgroup.range_subtype]; exact hnorm⟩,
      hom_ext (MonoidHom.ext fun _ ↦ rfl)⟩

/-- In `(GrpCat.{u}, zeroIdeal GrpCat.{u})`, a composable pair `(f, g)` is `zeroIdeal`-exact at
`Y` if and only if `Subgroup.normalClosure (f.hom.range : Set Y) = g.hom.ker`. -/
theorem isExactAt_zeroIdeal_grpCat_iff {X Y Z : _root_.GrpCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsExactAt (zeroIdeal _root_.GrpCat.{u}) f g ↔
      Subgroup.normalClosure (f.hom.range : Set Y) = g.hom.ker := by
  let N_f := Subgroup.normalClosure (f.hom.range : Set Y)
  let π_f : Y ⟶ of (Y ⧸ N_f) := ofHom (QuotientGroup.mk' N_f)
  let im_f : of N_f ⟶ Y := ofHom N_f.subtype
  let eIm₀ : of N_f ≅ of π_f.hom.ker :=
    (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' N_f).symm).toGrpIso
  have him_π : IsIdealKernel (zeroIdeal _root_.GrpCat.{u}) im_f π_f := by
    have he : eIm₀.hom ≫ ofHom π_f.hom.ker.subtype = im_f :=
      hom_ext (MonoidHom.ext fun _ ↦ rfl)
    rw [← he]
    exact (isIdealKernel_iso_comp_iff eIm₀ _ π_f).2
      (isIdealKernel_ker_subtype π_f)
  let eQ := (coker_isIdealCokernel (zeroIdeal _root_.GrpCat.{u}) f).uniqueIso
    (isIdealCokernel_mk_normalClosure f)
  have him_coker : IsIdealKernel (zeroIdeal _root_.GrpCat.{u}) im_f
      (coker (zeroIdeal _root_.GrpCat.{u}) f) := by
    refine (isIdealKernel_comp_iso_iff im_f _ eQ).1 ?_
    rwa [(coker_isIdealCokernel (zeroIdeal _root_.GrpCat.{u}) f).comp_uniqueIso_hom]
  have hex_iff : IsExactAt (zeroIdeal _root_.GrpCat.{u}) f g ↔
      IsIdealKernel (zeroIdeal _root_.GrpCat.{u}) im_f g := by
    rw [isExactAt_iff,
      ← (im_isIdealKernel (zeroIdeal _root_.GrpCat.{u}) f).uniqueIso_hom_comp him_coker,
      isIdealKernel_iso_comp_iff]
  rw [hex_iff]
  refine ⟨fun h ↦ le_antisymm ?_ ?_, fun heq ↦ ?_⟩
  · intro y hy
    exact (zeroIdeal_grpCat_iff_forall _).1 h.comp_mem ⟨y, hy⟩
  · intro y hy
    let u := h.lift (ofHom g.hom.ker.subtype) (isIdealKernel_ker_subtype g).comp_mem
    have hu :=
      ConcreteCategory.congr_hom
        (h.lift_comp (ofHom g.hom.ker.subtype) (isIdealKernel_ker_subtype g).comp_mem) ⟨y, hy⟩
    change (u ⟨y, hy⟩ : Y) = y at hu
    rw [← hu]
    exact (u ⟨y, hy⟩).2
  · let e : of N_f ≅ of g.hom.ker := (MulEquiv.subgroupCongr heq).toGrpIso
    have he : e.hom ≫ ofHom g.hom.ker.subtype = im_f := hom_ext (MonoidHom.ext fun _ ↦ rfl)
    rw [← he]
    exact (isIdealKernel_iso_comp_iff e _ g).2 (isIdealKernel_ker_subtype g)

/-- Classical exactness `f.hom.range = g.hom.ker` implies categorical exactness
`IsExactAt (zeroIdeal GrpCat.{u}) f g` (since `g.hom.ker` is normal). -/
theorem isExactAt_zeroIdeal_grpCat_of_range_eq_ker {X Y Z : _root_.GrpCat.{u}}
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : f.hom.range = g.hom.ker) :
    IsExactAt (zeroIdeal _root_.GrpCat.{u}) f g := by
  rw [isExactAt_zeroIdeal_grpCat_iff, h]
  exact Subgroup.normalClosure_eq_self g.hom.ker

/-! ### `(↠, ↣)` pullback stability and failure of kernel transitivity in `GrpCat` -/

/-- Explicit fiber-product subgroup `{(x, y) : X × Y | p x = m y}` of `p : X ⟶ Z` and
`m : Y ⟶ Z` in `GrpCat.{u}`. -/
@[expose] def pullbackSubgroup {X Y Z : _root_.GrpCat.{u}} (p : X ⟶ Z) (m : Y ⟶ Z) :
    Subgroup (X × Y) where
  carrier := {xy | p xy.1 = m xy.2}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change p (a.1 * b.1) = m (a.2 * b.2)
    rw [map_mul, map_mul, ha, hb]
  inv_mem' {a} ha := by
    change p a.1⁻¹ = m a.2⁻¹
    rw [map_inv, map_inv, ha]

/-- First projection `of (pullbackSubgroup p m) ⟶ X` in `GrpCat.{u}`. -/
@[expose] def pullbackFst {X Y Z : _root_.GrpCat.{u}} (p : X ⟶ Z) (m : Y ⟶ Z) :
    of (pullbackSubgroup p m) ⟶ X :=
  ofHom ((MonoidHom.fst X Y).comp (pullbackSubgroup p m).subtype)

/-- Second projection `of (pullbackSubgroup p m) ⟶ Y` in `GrpCat.{u}`. -/
@[expose] def pullbackSnd {X Y Z : _root_.GrpCat.{u}} (p : X ⟶ Z) (m : Y ⟶ Z) :
    of (pullbackSubgroup p m) ⟶ Y :=
  ofHom ((MonoidHom.snd X Y).comp (pullbackSubgroup p m).subtype)

/-- `pullbackFst p m` and `pullbackSnd p m` form a pullback square over `p` and `m`
in `GrpCat.{u}`. -/
theorem isPullback_pullbackSubgroup {X Y Z : _root_.GrpCat.{u}} (p : X ⟶ Z) (m : Y ⟶ Z) :
    IsPullback (pullbackFst p m) (pullbackSnd p m) p m := by
  have hw : pullbackFst p m ≫ p = pullbackSnd p m ≫ m :=
    hom_ext (MonoidHom.ext fun xy ↦ xy.2)
  refine IsPullback.of_isLimit (Limits.PullbackCone.IsLimit.mk hw
    (fun s ↦ ofHom ((s.fst.hom.prod s.snd.hom).codRestrict (pullbackSubgroup p m) fun w ↦
      ConcreteCategory.congr_hom s.condition w))
    (fun _ ↦ hom_ext (MonoidHom.ext fun _ ↦ rfl))
    (fun _ ↦ hom_ext (MonoidHom.ext fun _ ↦ rfl))
    (fun s u hu₁ hu₂ ↦ hom_ext (MonoidHom.ext fun w ↦ Subtype.ext (Prod.ext
      (ConcreteCategory.congr_hom hu₁ w) (ConcreteCategory.congr_hom hu₂ w)))))

/-- The `(↠, ↣)` pullback law in `(GrpCat.{u}, zeroIdeal GrpCat.{u})`: for any ideal cokernel
`p : X ⟶ Z` and ideal kernel `m : Y ⟶ Z`, in any pullback square `IsPullback m' p' p m`, `m'`
belongs to `idealKernels` and `p'` belongs to `idealCokernels`. -/
theorem idealKernels_and_idealCokernels_of_isPullback_grpCat
    {P X Y Z : _root_.GrpCat.{u}} {m' : P ⟶ X} {p' : P ⟶ Y} {p : X ⟶ Z} {m : Y ⟶ Z}
    (hp : idealCokernels (zeroIdeal _root_.GrpCat.{u}) p)
    (hm : idealKernels (zeroIdeal _root_.GrpCat.{u}) m)
    (hPB : IsPullback m' p' p m) :
    idealKernels (zeroIdeal _root_.GrpCat.{u}) m' ∧
      idealCokernels (zeroIdeal _root_.GrpCat.{u}) p' := by
  have hp_surj := (idealCokernels_zeroIdeal_grpCat_iff p).1 hp
  obtain ⟨hm_inj, hm_norm⟩ := (idealKernels_zeroIdeal_grpCat_iff m).1 hm
  have hfst₀ : idealKernels (zeroIdeal _root_.GrpCat.{u}) (pullbackFst p m) := by
    refine (idealKernels_zeroIdeal_grpCat_iff _).2 ⟨fun a b hab ↦ ?_, ?_⟩
    · refine Subtype.ext (Prod.ext hab (hm_inj ?_))
      exact a.2.symm.trans ((congr_arg p hab).trans b.2)
    · have hrange : (pullbackFst p m).hom.range = m.hom.range.comap p.hom := by
        ext x
        exact ⟨fun ⟨xy, hxy⟩ ↦ ⟨xy.1.2, xy.2.symm.trans (congr_arg p hxy)⟩,
          fun ⟨y, hy⟩ ↦ ⟨⟨(x, y), hy.symm⟩, rfl⟩⟩
      rw [hrange]
      exact ⟨fun z hz g ↦ by
        rw [Subgroup.mem_comap] at hz ⊢
        simpa [map_mul, map_inv] using hm_norm.conj_mem (p z) hz (p g)⟩
  have hsnd₀ : idealCokernels (zeroIdeal _root_.GrpCat.{u}) (pullbackSnd p m) := by
    refine (idealCokernels_zeroIdeal_grpCat_iff _).2 fun y ↦ ?_
    obtain ⟨x, hx⟩ := hp_surj (m y)
    exact ⟨⟨(x, y), hx⟩, rfl⟩
  let e := hPB.isoIsPullback X Y (isPullback_pullbackSubgroup p m)
  refine ⟨?_, ?_⟩
  · rw [← hPB.isoIsPullback_hom_fst X Y (isPullback_pullbackSubgroup p m)]
    exact CategoryTheory.MorphismProperty.RespectsIso.precomp _ e.hom _ hfst₀
  · rw [← hPB.isoIsPullback_hom_snd X Y (isPullback_pullbackSubgroup p m)]
    exact CategoryTheory.MorphismProperty.RespectsIso.precomp _ e.hom _ hsnd₀

/-- Existence of `(↠, ↣)` pullbacks in `(GrpCat.{u}, zeroIdeal GrpCat.{u})`. -/
theorem exists_isPullback_idealCokernels_idealKernels_grpCat
    {X Y Z : _root_.GrpCat.{u}} {p : X ⟶ Z} {m : Y ⟶ Z}
    (hp : idealCokernels (zeroIdeal _root_.GrpCat.{u}) p)
    (hm : idealKernels (zeroIdeal _root_.GrpCat.{u}) m) :
    ∃ (P : _root_.GrpCat.{u}) (m' : P ⟶ X) (p' : P ⟶ Y),
      IsPullback m' p' p m ∧
        idealKernels (zeroIdeal _root_.GrpCat.{u}) m' ∧
        idealCokernels (zeroIdeal _root_.GrpCat.{u}) p' :=
  ⟨of (pullbackSubgroup p m), pullbackFst p m, pullbackSnd p m, isPullback_pullbackSubgroup p m,
    idealKernels_and_idealCokernels_of_isPullback_grpCat hp hm (isPullback_pullbackSubgroup p m)⟩

/-- Normal Klein four-subgroup `{r 0, r 2, sr 0, sr 2}` inside `DihedralGroup 4`. -/
@[expose] def dihedralFourKleinSubgroup : Subgroup (DihedralGroup 4) where
  carrier := {x | x = .r 0 ∨ x = .r 2 ∨ x = .sr 0 ∨ x = .sr 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro _ _ (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> decide
  inv_mem' := by
    rintro _ (rfl | rfl | rfl | rfl) <;> decide

@[simp]
theorem mem_dihedralFourKleinSubgroup_iff (x : DihedralGroup 4) :
    x ∈ dihedralFourKleinSubgroup ↔ x = .r 0 ∨ x = .r 2 ∨ x = .sr 0 ∨ x = .sr 2 := Iff.rfl

/-- `dihedralFourKleinSubgroup` is a normal subgroup of `DihedralGroup 4`. -/
instance instNormalDihedralFourKleinSubgroup : dihedralFourKleinSubgroup.Normal where
  conj_mem n hn g := by
    rw [mem_dihedralFourKleinSubgroup_iff] at hn ⊢
    rcases hn with rfl | rfl | rfl | rfl <;>
      rcases g with j | j <;>
      revert j <;>
      decide

/-- Two-element reflection subgroup `{r 0, sr 0}` inside `DihedralGroup 4`. -/
@[expose] def dihedralFourRefl : Subgroup (DihedralGroup 4) where
  carrier := {x | x = .r 0 ∨ x = .sr 0}
  one_mem' := Or.inl rfl
  mul_mem' := by rintro _ _ (rfl | rfl) (rfl | rfl) <;> decide
  inv_mem' := by rintro _ (rfl | rfl) <;> decide

@[simp]
theorem mem_dihedralFourRefl_iff (x : DihedralGroup 4) :
    x ∈ dihedralFourRefl ↔ x = .r 0 ∨ x = .sr 0 := Iff.rfl

/-- `{r 0, sr 0}` restricted to `dihedralFourKleinSubgroup` is normal in
`dihedralFourKleinSubgroup`. -/
instance instNormalReflSubgroupOfKlein :
    (dihedralFourRefl.subgroupOf dihedralFourKleinSubgroup).Normal where
  conj_mem n hn g := by
    rw [Subgroup.mem_subgroupOf, mem_dihedralFourRefl_iff] at hn ⊢
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
    rcases g with ⟨g, rfl | rfl | rfl | rfl⟩ <;>
      rcases n with ⟨n, _⟩ <;>
      dsimp at hn ⊢ <;>
      rcases hn with rfl | rfl <;>
      decide

/-- First inclusion `{r 0, sr 0} hookrightarrow {r 0, r 2, sr 0, sr 2}` in `GrpCat.{0}` belongs to
`idealKernels`. -/
theorem idealKernels_dihedralFour_first :
    idealKernels (zeroIdeal _root_.GrpCat.{0})
      (ofHom (dihedralFourRefl.subgroupOf dihedralFourKleinSubgroup).subtype :
        of (dihedralFourRefl.subgroupOf dihedralFourKleinSubgroup) ⟶
          of dihedralFourKleinSubgroup) :=
  (idealKernels_zeroIdeal_grpCat_iff _).2
    ⟨Subtype.val_injective, by dsimp; rw [Subgroup.range_subtype]; infer_instance⟩

/-- Second inclusion `{r 0, r 2, sr 0, sr 2} hookrightarrow DihedralGroup 4` in `GrpCat.{0}` belongs
to `idealKernels`. -/
theorem idealKernels_dihedralFour_second :
    idealKernels (zeroIdeal _root_.GrpCat.{0})
      (ofHom dihedralFourKleinSubgroup.subtype :
        of dihedralFourKleinSubgroup ⟶ of (DihedralGroup 4)) :=
  (idealKernels_zeroIdeal_grpCat_iff _).2
    ⟨Subtype.val_injective, by dsimp; rw [Subgroup.range_subtype]; infer_instance⟩

/-- The composite inclusion `{r 0, sr 0} hookrightarrow DihedralGroup 4` does not belong to
`idealKernels (zeroIdeal GrpCat.{0})`. -/
theorem not_idealKernels_dihedralFour_comp :
    ¬ idealKernels (zeroIdeal _root_.GrpCat.{0})
      ((ofHom (dihedralFourRefl.subgroupOf dihedralFourKleinSubgroup).subtype :
          of (dihedralFourRefl.subgroupOf dihedralFourKleinSubgroup) ⟶
            of dihedralFourKleinSubgroup) ≫
        (ofHom dihedralFourKleinSubgroup.subtype :
          of dihedralFourKleinSubgroup ⟶ of (DihedralGroup 4))) := by
  rw [idealKernels_zeroIdeal_grpCat_iff]
  rintro ⟨_, hnorm⟩
  let s₀ : dihedralFourKleinSubgroup := ⟨.sr 0, Or.inr (Or.inr (Or.inl rfl))⟩
  have hs₀ : (.sr 0 : DihedralGroup 4) ∈
      ((ofHom (dihedralFourRefl.subgroupOf dihedralFourKleinSubgroup).subtype :
          of (dihedralFourRefl.subgroupOf dihedralFourKleinSubgroup) ⟶
            of dihedralFourKleinSubgroup) ≫
        ofHom dihedralFourKleinSubgroup.subtype).hom.range :=
    ⟨⟨s₀, Or.inr rfl⟩, rfl⟩
  have hconj := hnorm.conj_mem (.sr 0) hs₀ (.r 1)
  rcases hconj with ⟨⟨⟨y, _⟩, hy⟩, hy_eq⟩
  have hy_val : y = DihedralGroup.sr 2 := by
    have hcalc : (DihedralGroup.r 1 : DihedralGroup 4) * .sr 0 * (DihedralGroup.r 1)⁻¹ =
        .sr 2 := by decide
    exact hy_eq.trans hcalc
  rw [Subgroup.mem_subgroupOf, mem_dihedralFourRefl_iff] at hy
  dsimp at hy
  rw [hy_val] at hy
  revert hy
  decide

/-- `idealKernels (zeroIdeal GrpCat.{0})` is not closed under composition. -/
theorem not_isStableUnderComposition_idealKernels_grpCat :
    ¬ (idealKernels (zeroIdeal _root_.GrpCat.{0})).IsStableUnderComposition := fun h ↦
  not_idealKernels_dihedralFour_comp
    (h.comp_mem _ _ idealKernels_dihedralFour_first idealKernels_dihedralFour_second)

/-- `(GrpCat.{0}, zeroIdeal GrpCat.{0})` is not a Grandis `ex2`-category. -/
theorem not_isEx2_zeroIdeal : ¬ IsEx2 (zeroIdeal _root_.GrpCat.{0}) := fun h ↦
  not_isStableUnderComposition_idealKernels_grpCat h.idealKernels_isStableUnderComposition

/-- `(GrpCat.{0}, zeroIdeal GrpCat.{0})` is not a Grandis homological category. -/
theorem not_isGrandisHomological_zeroIdeal :
    ¬ IsGrandisHomological (zeroIdeal _root_.GrpCat.{0}) := fun h ↦
  not_isEx2_zeroIdeal h.toIsEx2

/-- Concrete witness in `GrpCat.{0}` of composable ideal kernels whose composite is not an ideal
kernel. -/
theorem exists_idealKernels_comp_not_idealKernels_grpCat :
    ∃ (K H G : _root_.GrpCat.{0}) (i₁ : K ⟶ H) (i₂ : H ⟶ G),
      idealKernels (zeroIdeal _root_.GrpCat.{0}) i₁ ∧
      idealKernels (zeroIdeal _root_.GrpCat.{0}) i₂ ∧
      ¬ idealKernels (zeroIdeal _root_.GrpCat.{0}) (i₁ ≫ i₂) :=
  ⟨_, _, _, _, _, idealKernels_dihedralFour_first, idealKernels_dihedralFour_second,
    not_idealKernels_dihedralFour_comp⟩

end GrpCat

end PaperLib.CategoryTheory
