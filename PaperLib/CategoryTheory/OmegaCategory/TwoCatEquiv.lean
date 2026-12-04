module

public import PaperLib.CategoryTheory.OmegaCategory.StrictTwoCat

/-!
# Equivalence Between Single-Sorted Strict Two-Categories and Small Strict Bicategories

This module assembles the mutually inverse functors `CategoryTheory.strictTwoCatToStrictBicat`
and `CategoryTheory.strictBicatToStrictTwoCat`, their unit and counit natural isomorphisms, and
the categorical equivalence `CategoryTheory.strictTwoCatEquivStrictBicat` between
`CategoryTheory.StrictNCat.{u} 2` and `CategoryTheory.StrictBicat.{u}`:
1. **Mutually Inverse Functors**:
   - `CategoryTheory.strictTwoCatToStrictBicat : StrictNCat.{u} 2 ⥤ StrictBicat.{u}` sends each
     bundled single-sorted strict $2$-category `X` to `StrictBicat.of (StreetTwoCatObj X)` and
     each morphism `F : X ⟶ Y` to `StrictNCat.toStrictPseudofunctor F`.
   - `CategoryTheory.strictBicatToStrictTwoCat : StrictBicat.{u} ⥤ StrictNCat.{u} 2` sends each
     small strict bicategory `B` to `strictBicatToStrictTwoCatObj B` on `TwoCellSigma B` and each
     strict pseudofunctor `F` to `TwoCellSigma.mapPseudofunctor F`.
2. **Unit and Counit Natural Isomorphisms and Equivalence**:
   - `CategoryTheory.strictTwoCatUnitIso` identifies every single-sorted strict $2$-category `X`
     naturally with `TwoCellSigma (StreetTwoCatObj X)` by packaging each cell `x : X` with its
     $0$-dimensional and $1$-dimensional boundaries (`CategoryTheory.strictTwoCatUnitHom`,
     `CategoryTheory.strictTwoCatUnitInv`).
   - `CategoryTheory.strictTwoCatCounitIso` identifies `StreetTwoCatObj` of
     `strictBicatToStrictTwoCatObj B` naturally with `B` via `eqToHom` boundary transport
     (`CategoryTheory.transportTwoCell`, `CategoryTheory.strictTwoCatCounitHom`,
     `CategoryTheory.strictTwoCatCounitInv`), yielding the categorical equivalence
     `CategoryTheory.strictTwoCatEquivStrictBicat : StrictNCat.{u} 2 ≌ StrictBicat.{u}`.

## Main declarations

- `CategoryTheory.strictTwoCatToStrictBicat`,
  `CategoryTheory.strictBicatToStrictTwoCat`: canonical functors between `StrictNCat.{u} 2` and
  `StrictBicat.{u}`.
- `CategoryTheory.strictTwoCatUnitHom`, `CategoryTheory.strictTwoCatUnitInv`,
  `CategoryTheory.isOmegaPlusFunctor_strictTwoCatUnitInv`,
  `CategoryTheory.strictTwoCatUnitIsoComp`, `CategoryTheory.strictTwoCatUnitIso`: cellwise forward
  and inverse maps, $\omega^+$-functoriality, and naturality of the unit isomorphism.
- `CategoryTheory.transportTwoCell`, `CategoryTheory.strictTwoCatCounitHom`,
  `CategoryTheory.strictTwoCatCounitInv`, `CategoryTheory.strictTwoCatCounitIsoComp`,
  `CategoryTheory.strictTwoCatCounitIso`: endpoint-transport of $2$-cells and counit natural
  isomorphism.
- `CategoryTheory.strictTwoCatEquivStrictBicat`,
  `CategoryTheory.exists_nontrivial_strictTwoCatEquivStrictBicat`: equivalence of categories
  `StrictNCat.{u} 2 ≌ StrictBicat.{u}` and universe-polymorphic non-vacuity witness.
-/

@[expose] public section

namespace CategoryTheory

universe u

section Functors

/-- Canonical functor `StrictNCat 2 ⥤ StrictBicat` sending a single-sorted strict $2$-category `X`
to its multi-sorted strict bicategory `StreetTwoCatObj X` and a morphism `F` to
`StrictNCat.toStrictPseudofunctor F`. -/
@[simps]
def strictTwoCatToStrictBicat : StrictNCat.{u} 2 ⥤ StrictBicat.{u} where
  obj X := StrictBicat.of (StreetTwoCatObj X)
  map F := StrictNCat.toStrictPseudofunctor F
  map_id _ := StrictBicat.strictPseudofunctor_ext rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
  map_comp _ _ := StrictBicat.strictPseudofunctor_ext rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

/-- Structural unfolding equation for `strictTwoCatToStrictBicat`. -/
lemma strictTwoCatToStrictBicat_def :
    strictTwoCatToStrictBicat.{u} =
      { obj := fun X ↦ StrictBicat.of (StreetTwoCatObj X)
        map := fun F ↦ StrictNCat.toStrictPseudofunctor F
        map_id := strictTwoCatToStrictBicat.map_id
        map_comp := strictTwoCatToStrictBicat.map_comp } := rfl

/-- Canonical functor `StrictBicat ⥤ StrictNCat 2` sending a small strict bicategory `B` to its
total $2$-cell single-sorted strict $2$-category `strictBicatToStrictTwoCatObj B` on
`TwoCellSigma B`. -/
@[simps!]
def strictBicatToStrictTwoCat : StrictBicat.{u} ⥤ StrictNCat.{u} 2 where
  obj B := strictBicatToStrictTwoCatObj B
  map {B C} F := StrictNCat.Hom.mk'
    (X := strictBicatToStrictTwoCatObj B) (Y := strictBicatToStrictTwoCatObj C)
    (TwoCellSigma.mapPseudofunctor F)
    (IsOmegaPlusFunctor.ofTwoCat
      (isStreetTwoCat_ofStrictBicat B) (isStreetTwoCat_ofStrictBicat C)
      (isStreetOneFunctor_ofStrictBicatLow F) (isStreetOneFunctor_ofStrictBicatHigh F))
  map_id _ := OmegaPlusCat.Hom.ext_fn (funext fun ⟨_, _, _, _, _⟩ ↦ rfl)
  map_comp _ _ := OmegaPlusCat.Hom.ext_fn (funext fun ⟨_, _, _, _, _⟩ ↦ rfl)

/-- Structural unfolding equation for `strictBicatToStrictTwoCat`. -/
lemma strictBicatToStrictTwoCat_def :
    strictBicatToStrictTwoCat.{u} =
      { obj := strictBicatToStrictTwoCatObj
        map := strictBicatToStrictTwoCat.map
        map_id := strictBicatToStrictTwoCat.map_id
        map_comp := strictBicatToStrictTwoCat.map_comp } := rfl

/-- Underlying cell map of `strictBicatToStrictTwoCat.map F`. -/
@[simp, grind =]
lemma strictBicatToStrictTwoCat_map_fn {B C : StrictBicat.{u}} (F : B ⟶ C) :
    (strictBicatToStrictTwoCat.map F).fn = TwoCellSigma.mapPseudofunctor F := rfl

end Functors

section UnitIso

/-- Forward map of the unit isomorphism `X ⟶ strictBicatToStrictTwoCatObj (StreetTwoCatObj X)`
sending each cell `x : X` to itself packaged in `TwoCellSigma (StreetTwoCatObj X)` together with
its $0$-dimensional and $1$-dimensional boundaries. -/
def strictTwoCatUnitHom (X : StrictNCat.{u} 2) (x : X) :
    TwoCellSigma (StreetTwoCatObj X) :=
  let h2 := X.str.twoCat Nat.zero_lt_one
  let a : StreetTwoCatObj X := ⟨X.str.src 0 x, (X.str.level 0).isZeroCell_src x⟩
  let b : StreetTwoCatObj X := ⟨X.str.tgt 0 x, (X.str.level 0).isZeroCell_tgt x⟩
  let f : StreetTwoCatHom₁ a b :=
    ⟨X.str.src 1 x, (X.str.level 1).isZeroCell_src x,
      h2.src_low_src_high x, h2.tgt_low_src_high x⟩
  let g : StreetTwoCatHom₁ a b :=
    ⟨X.str.tgt 1 x, (X.str.level 1).isZeroCell_tgt x,
      h2.src_low_tgt_high x, h2.tgt_low_tgt_high x⟩
  ⟨a, b, f, g, ⟨x, rfl, rfl⟩⟩

/-- Unfolding equation for `strictTwoCatUnitHom`. -/
lemma strictTwoCatUnitHom_def (X : StrictNCat.{u} 2) (x : X) :
    strictTwoCatUnitHom X x =
      ⟨⟨X.str.src 0 x, (X.str.level 0).isZeroCell_src x⟩,
       ⟨X.str.tgt 0 x, (X.str.level 0).isZeroCell_tgt x⟩,
       ⟨X.str.src 1 x, (X.str.level 1).isZeroCell_src x,
         (X.str.twoCat Nat.zero_lt_one).src_low_src_high x,
         (X.str.twoCat Nat.zero_lt_one).tgt_low_src_high x⟩,
       ⟨X.str.tgt 1 x, (X.str.level 1).isZeroCell_tgt x,
         (X.str.twoCat Nat.zero_lt_one).src_low_tgt_high x,
         (X.str.twoCat Nat.zero_lt_one).tgt_low_tgt_high x⟩,
       ⟨x, rfl, rfl⟩⟩ := rfl

/-- Underlying $0$-source cell of `strictTwoCatUnitHom X x`. -/
@[simp, grind =]
lemma strictTwoCatUnitHom_dom₀_val (X : StrictNCat.{u} 2) (x : X) :
    (strictTwoCatUnitHom X x).dom₀.val = X.str.src 0 x := rfl

/-- Underlying $0$-target cell of `strictTwoCatUnitHom X x`. -/
@[simp, grind =]
lemma strictTwoCatUnitHom_cod₀_val (X : StrictNCat.{u} 2) (x : X) :
    (strictTwoCatUnitHom X x).cod₀.val = X.str.tgt 0 x := rfl

/-- Underlying $1$-source cell of `strictTwoCatUnitHom X x`. -/
@[simp, grind =]
lemma strictTwoCatUnitHom_dom₁_val (X : StrictNCat.{u} 2) (x : X) :
    (strictTwoCatUnitHom X x).dom₁.val = X.str.src 1 x := rfl

/-- Underlying $1$-target cell of `strictTwoCatUnitHom X x`. -/
@[simp, grind =]
lemma strictTwoCatUnitHom_cod₁_val (X : StrictNCat.{u} 2) (x : X) :
    (strictTwoCatUnitHom X x).cod₁.val = X.str.tgt 1 x := rfl

/-- Underlying $2$-cell element of `strictTwoCatUnitHom X x`. -/
@[simp, grind =]
lemma strictTwoCatUnitHom_hom₂_val (X : StrictNCat.{u} 2) (x : X) :
    (strictTwoCatUnitHom X x).hom₂.val = x := rfl

/-- Inverse map of the unit isomorphism `strictBicatToStrictTwoCatObj (StreetTwoCatObj X) ⟶ X`
extracting the underlying element `α.hom₂.val : X`. -/
def strictTwoCatUnitInv (X : StrictNCat.{u} 2) (α : TwoCellSigma (StreetTwoCatObj X)) : X :=
  α.hom₂.val

/-- Unfolding equation for `strictTwoCatUnitInv`. -/
lemma strictTwoCatUnitInv_def (X : StrictNCat.{u} 2)
    (α : TwoCellSigma (StreetTwoCatObj X)) :
    strictTwoCatUnitInv X α = α.hom₂.val := rfl

/-- Evaluation of `strictTwoCatUnitInv` on an explicit `TwoCellSigma` tuple. -/
@[simp, grind =]
lemma strictTwoCatUnitInv_mk (X : StrictNCat.{u} 2) (a b : StreetTwoCatObj X)
    (f g : StreetTwoCatHom₁ a b) (η : StreetTwoCatHom₂ f g) :
    strictTwoCatUnitInv X ⟨a, b, f, g, η⟩ = η.val := rfl

/-- `strictTwoCatUnitInv X` is a left inverse to `strictTwoCatUnitHom X`. -/
@[simp]
lemma strictTwoCatUnitInv_hom (X : StrictNCat.{u} 2) (x : X) :
    strictTwoCatUnitInv X (strictTwoCatUnitHom X x) = x := rfl

/-- Heterogeneous extensionality for `StreetTwoCatHom₁` across equal endpoint $0$-cells. -/
lemma streetTwoCatHom₁_heq_of_val {X : StrictNCat.{u} 2}
    {a₁ b₁ a₂ b₂ : StreetTwoCatObj X}
    (f₁ : StreetTwoCatHom₁ a₁ b₁) (f₂ : StreetTwoCatHom₁ a₂ b₂)
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hv : f₁.val = f₂.val) : HEq f₁ f₂ := by
  subst ha hb
  exact heq_of_eq (StreetTwoCatHom₁.ext hv)

/-- Heterogeneous extensionality for `StreetTwoCatHom₂` across equal $0$-cells and heterogeneously
equal $1$-cells. -/
lemma streetTwoCatHom₂_heq_of_val {X : StrictNCat.{u} 2}
    {a₁ b₁ a₂ b₂ : StreetTwoCatObj X} {f₁ g₁ : StreetTwoCatHom₁ a₁ b₁}
    {f₂ g₂ : StreetTwoCatHom₁ a₂ b₂}
    (η₁ : StreetTwoCatHom₂ f₁ g₁) (η₂ : StreetTwoCatHom₂ f₂ g₂)
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hf : HEq f₁ f₂) (hg : HEq g₁ g₂)
    (hv : η₁.val = η₂.val) : HEq η₁ η₂ := by
  subst ha hb
  cases eq_of_heq hf
  cases eq_of_heq hg
  exact heq_of_eq (StreetTwoCatHom₂.ext hv)

/-- `strictTwoCatUnitHom X` is a right inverse to `strictTwoCatUnitInv X`. -/
@[simp]
lemma strictTwoCatUnitHom_inv (X : StrictNCat.{u} 2) (α : TwoCellSigma (StreetTwoCatObj X)) :
    strictTwoCatUnitHom X (strictTwoCatUnitInv X α) = α := by
  rcases α with ⟨a, b, f, g, η⟩
  have ha_eq :
      (⟨X.str.src 0 η.val, (X.str.level 0).isZeroCell_src η.val⟩ :
        StreetTwoCatObj X) = a :=
    StreetTwoCatObj.ext (StreetTwoCatObj.src₀_of_hom₂ η)
  have hb_eq :
      (⟨X.str.tgt 0 η.val, (X.str.level 0).isZeroCell_tgt η.val⟩ :
        StreetTwoCatObj X) = b :=
    StreetTwoCatObj.ext (StreetTwoCatObj.tgt₀_of_hom₂ η)
  have hf_heq : HEq (strictTwoCatUnitHom X η.val).dom₁ f :=
    streetTwoCatHom₁_heq_of_val _ _ ha_eq hb_eq η.src₁_eq
  have hg_heq : HEq (strictTwoCatUnitHom X η.val).cod₁ g :=
    streetTwoCatHom₁_heq_of_val _ _ ha_eq hb_eq η.tgt₁_eq
  exact TwoCellSigma.ext_heq ha_eq hb_eq hf_heq hg_heq
    (streetTwoCatHom₂_heq_of_val _ _ ha_eq hb_eq hf_heq hg_heq rfl)

/-- The underlying-cell extraction `strictTwoCatUnitInv X` is an $\omega^+$-functor from
`strictBicatToStrictTwoCatObj (StrictBicat.of (StreetTwoCatObj X))` to `X`. -/
lemma isOmegaPlusFunctor_strictTwoCatUnitInv (X : StrictNCat.{u} 2) :
    IsOmegaPlusFunctor
      (strictBicatToStrictTwoCatObj (StrictBicat.of (StreetTwoCatObj X))).str
      X.str (strictTwoCatUnitInv X) := by
  have hdisc := (isStrictNCat_iff_level_eq_discrete 2 X.str).mp X.isStrictNCat
  refine (isOmegaPlusFunctor_iff
    (strictBicatToStrictTwoCatObj (StrictBicat.of (StreetTwoCatObj X))).str
    X.str (strictTwoCatUnitInv X)).mpr fun n ↦ ?_
  match n with
  | 0 =>
    refine (isStreetOneFunctor_iff
      ((strictBicatToStrictTwoCatObj (StrictBicat.of (StreetTwoCatObj X))).str.level 0)
      (X.str.level 0) (strictTwoCatUnitInv X)).mpr ?_
    rw [strictBicatToStrictTwoCatObj_str, StreetOmegaPlusCat.ofTwoCat_level_zero]
    refine ⟨fun α ↦ (StreetTwoCatObj.src₀_of_hom₂ α.hom₂).symm,
      fun α ↦ (StreetTwoCatObj.tgt₀_of_hom₂ α.hom₂).symm, ?_⟩
    rintro ⟨y', z, g₁, g₂, θ⟩ ⟨x, y, f₁, f₂, η⟩ h
    cases TwoCellSigma.idZero_inj h
    have hsrc : (X.str.level 0).src θ.val = (X.str.level 0).tgt η.val :=
      (StreetTwoCatObj.src₀_of_hom₂ θ).trans (StreetTwoCatObj.tgt₀_of_hom₂ η).symm
    refine ⟨hsrc, ?_⟩
    let x₀ : StreetTwoCatObj X := x
    let y₀ : StreetTwoCatObj X := y'
    let z₀ : StreetTwoCatObj X := z
    let f₁' : x₀ ⟶ y₀ := f₁
    let f₂' : x₀ ⟶ y₀ := f₂
    let g₁' : y₀ ⟶ z₀ := g₁
    let g₂' : y₀ ⟶ z₀ := g₂
    let η' : f₁' ⟶ f₂' := η
    let θ' : g₁' ⟶ g₂' := θ
    have heq₂ :
        (strictTwoCatUnitInv X
          ((StreetOneCat.ofStrictBicatLow (StrictBicat.of (StreetTwoCatObj X)).Carrier).comp
            ⟨y', z, g₁, g₂, θ⟩ ⟨x, y', f₁, f₂, η⟩ h)) =
          (StreetTwoCatObj.hComp (𝟙 f₁') θ' ≫ StreetTwoCatObj.hComp η' (𝟙 g₂')).val := rfl
    rw [heq₂, StreetTwoCatObj.hComp_comp, Category.id_comp, Category.comp_id,
      StreetTwoCatObj.hComp_val]
    rfl
  | 1 =>
    refine (isStreetOneFunctor_iff
      ((strictBicatToStrictTwoCatObj (StrictBicat.of (StreetTwoCatObj X))).str.level 1)
      (X.str.level 1) (strictTwoCatUnitInv X)).mpr ?_
    rw [strictBicatToStrictTwoCatObj_str, StreetOmegaPlusCat.ofTwoCat_level_one]
    refine ⟨fun α ↦ α.hom₂.src₁_eq.symm, fun α ↦ α.hom₂.tgt₁_eq.symm, ?_⟩
    rintro ⟨x₁, y₁, g₁, k₁, θ⟩ ⟨x₂, y₂, f₂, g₂, η⟩ h
    have hx : x₁ = x₂ := congrArg TwoCellSigma.dom₀ h
    have hy : y₁ = y₂ := congrArg TwoCellSigma.cod₀ h
    subst hx hy
    cases TwoCellSigma.idOne_inj h
    exact ⟨θ.src₁_eq.trans η.tgt₁_eq.symm, rfl⟩
  | k + 2 =>
    refine (isStreetOneFunctor_iff
      ((strictBicatToStrictTwoCatObj (StrictBicat.of (StreetTwoCatObj X))).str.level (k + 2))
      (X.str.level (k + 2)) (strictTwoCatUnitInv X)).mpr ?_
    rw [strictBicatToStrictTwoCatObj_str, StreetOmegaPlusCat.ofTwoCat_level_add_two,
      hdisc (k + 2) (Nat.le_add_left 2 k)]
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ h ↦ ⟨congrArg (strictTwoCatUnitInv X) h, rfl⟩⟩

/-- The cell-packaging map `strictTwoCatUnitHom X` is an $\omega^+$-functor from `X` to
`strictBicatToStrictTwoCatObj (StrictBicat.of (StreetTwoCatObj X))`. -/
lemma isOmegaPlusFunctor_strictTwoCatUnitHom (X : StrictNCat.{u} 2) :
    IsOmegaPlusFunctor X.str
      (strictBicatToStrictTwoCatObj (StrictBicat.of (StreetTwoCatObj X))).str
      (strictTwoCatUnitHom X) :=
  IsOmegaPlusFunctor.of_bijective_inv (isOmegaPlusFunctor_strictTwoCatUnitInv X)
    (strictTwoCatUnitInv_hom X) (strictTwoCatUnitHom_inv X)

/-- Unit component isomorphism
`X ≅ strictBicatToStrictTwoCat.obj (strictTwoCatToStrictBicat.obj X)` in `StrictNCat 2`. -/
def strictTwoCatUnitIsoComp (X : StrictNCat.{u} 2) :
    X ≅ strictBicatToStrictTwoCat.obj (strictTwoCatToStrictBicat.obj X) :=
  StrictNCat.isoOfBijective
    (X := X) (Y := strictBicatToStrictTwoCatObj (StrictBicat.of (StreetTwoCatObj X)))
    (strictTwoCatUnitHom X)
    (StrictNCat.Hom.mk'
      (X := strictBicatToStrictTwoCatObj (StrictBicat.of (StreetTwoCatObj X))) (Y := X)
      (strictTwoCatUnitInv X) (isOmegaPlusFunctor_strictTwoCatUnitInv X))
    (strictTwoCatUnitInv_hom X)
    (strictTwoCatUnitHom_inv X)

/-- Unfolding equation for `strictTwoCatUnitIsoComp`. -/
lemma strictTwoCatUnitIsoComp_def (X : StrictNCat.{u} 2) :
    strictTwoCatUnitIsoComp X =
      StrictNCat.isoOfBijective
        (X := X) (Y := strictBicatToStrictTwoCatObj (StrictBicat.of (StreetTwoCatObj X)))
        (strictTwoCatUnitHom X)
        (StrictNCat.Hom.mk'
          (X := strictBicatToStrictTwoCatObj (StrictBicat.of (StreetTwoCatObj X))) (Y := X)
          (strictTwoCatUnitInv X) (isOmegaPlusFunctor_strictTwoCatUnitInv X))
        (strictTwoCatUnitInv_hom X)
        (strictTwoCatUnitHom_inv X) := rfl

/-- Forward cell map of `strictTwoCatUnitIsoComp X`. -/
@[simp, grind =]
lemma strictTwoCatUnitIsoComp_hom_fn (X : StrictNCat.{u} 2) (x : X) :
    (strictTwoCatUnitIsoComp X).hom.fn x = strictTwoCatUnitHom X x := rfl

/-- Inverse cell map of `strictTwoCatUnitIsoComp X`. -/
@[simp, grind =]
lemma strictTwoCatUnitIsoComp_inv_fn (X : StrictNCat.{u} 2)
    (α : TwoCellSigma (StreetTwoCatObj X)) :
    (strictTwoCatUnitIsoComp X).inv.fn α = strictTwoCatUnitInv X α := rfl

/-- Unit natural isomorphism
`𝟭 (StrictNCat 2) ≅ strictTwoCatToStrictBicat ⋙ strictBicatToStrictTwoCat`. -/
def strictTwoCatUnitIso :
    𝟭 (StrictNCat.{u} 2) ≅ strictTwoCatToStrictBicat.{u} ⋙ strictBicatToStrictTwoCat.{u} :=
  NatIso.ofComponents strictTwoCatUnitIsoComp fun {_ Y} _ ↦ by
    rw [← cancel_mono (strictTwoCatUnitIsoComp Y).inv, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
    exact OmegaPlusCat.Hom.ext_fn rfl

/-- Unfolding equation for `strictTwoCatUnitIso`. -/
lemma strictTwoCatUnitIso_def :
    strictTwoCatUnitIso.{u} =
      NatIso.ofComponents strictTwoCatUnitIsoComp
        (fun {_ _} F ↦ strictTwoCatUnitIso.hom.naturality F) := rfl

/-- Forward component of `strictTwoCatUnitIso` at `X`. -/
@[simp, grind =]
lemma strictTwoCatUnitIso_hom_app (X : StrictNCat.{u} 2) :
    strictTwoCatUnitIso.hom.app X = (strictTwoCatUnitIsoComp X).hom := rfl

/-- Inverse component of `strictTwoCatUnitIso` at `X`. -/
@[simp, grind =]
lemma strictTwoCatUnitIso_inv_app (X : StrictNCat.{u} 2) :
    strictTwoCatUnitIso.inv.app X = (strictTwoCatUnitIsoComp X).inv := rfl

end UnitIso

section CounitIso

private lemma strictBicatVal_dom₀_congr {B : StrictBicat.{u}} {α β : TwoCellSigma B} (h : α = β) :
    α.dom₀ = β.dom₀ :=
  congrArg TwoCellSigma.dom₀ h

private lemma strictBicatVal_cod₀_congr {B : StrictBicat.{u}} {α β : TwoCellSigma B} (h : α = β) :
    α.cod₀ = β.cod₀ :=
  congrArg TwoCellSigma.cod₀ h

private lemma strictBicatZeroCell_eq {B : StrictBicat.{u}}
    (a : StreetTwoCatObj (strictBicatToStrictTwoCatObj B)) :
    TwoCellSigma.idZero (a.val : TwoCellSigma B).dom₀ = (a.val : TwoCellSigma B) :=
  a.isZeroCell

private lemma strictBicatOneCell_eq {B : StrictBicat.{u}}
    {a b : StreetTwoCatObj (strictBicatToStrictTwoCatObj B)}
    (f : StreetTwoCatHom₁ a b) :
    TwoCellSigma.idOne (f.val : TwoCellSigma B).dom₁ = (f.val : TwoCellSigma B) :=
  f.isOneCell

private lemma strictBicatOneCell_src₀_eq {B : StrictBicat.{u}}
    {a b : StreetTwoCatObj (strictBicatToStrictTwoCatObj B)}
    (f : StreetTwoCatHom₁ a b) :
    TwoCellSigma.idZero (f.val : TwoCellSigma B).dom₀ = (a.val : TwoCellSigma B) :=
  f.src₀_eq

private lemma strictBicatOneCell_tgt₀_eq {B : StrictBicat.{u}}
    {a b : StreetTwoCatObj (strictBicatToStrictTwoCatObj B)}
    (f : StreetTwoCatHom₁ a b) :
    TwoCellSigma.idZero (f.val : TwoCellSigma B).cod₀ = (b.val : TwoCellSigma B) :=
  f.tgt₀_eq

private lemma strictBicatHom₂_src₁_eq {B : StrictBicat.{u}}
    {a b : StreetTwoCatObj (strictBicatToStrictTwoCatObj B)}
    {f g : StreetTwoCatHom₁ a b} (η : StreetTwoCatHom₂ f g) :
    TwoCellSigma.idOne (η.val : TwoCellSigma B).dom₁ = (f.val : TwoCellSigma B) :=
  η.src₁_eq

private lemma strictBicatHom₂_tgt₁_eq {B : StrictBicat.{u}}
    {a b : StreetTwoCatObj (strictBicatToStrictTwoCatObj B)}
    {f g : StreetTwoCatHom₁ a b} (η : StreetTwoCatHom₂ f g) :
    TwoCellSigma.idOne (η.val : TwoCellSigma B).cod₁ = (g.val : TwoCellSigma B) :=
  η.tgt₁_eq

private lemma exists_strictBicatObj_eq {B : StrictBicat.{u}}
    (a : StreetTwoCatObj (strictBicatToStrictTwoCatObj B)) :
    ∃ x : B, a = ⟨TwoCellSigma.idZero x, rfl⟩ :=
  ⟨(a.val : TwoCellSigma B).dom₀, StreetTwoCatObj.ext (strictBicatZeroCell_eq a).symm⟩

private lemma exists_strictBicatHom₁_eq {B : StrictBicat.{u}} {x y : B}
    (f : StreetTwoCatHom₁ (X := strictBicatToStrictTwoCatObj B)
      ⟨TwoCellSigma.idZero x, rfl⟩ ⟨TwoCellSigma.idZero y, rfl⟩) :
    ∃ f₀ : x ⟶ y, f = ⟨TwoCellSigma.idOne f₀, rfl, rfl, rfl⟩ := by
  have hfs := strictBicatOneCell_src₀_eq f
  have hft := strictBicatOneCell_tgt₀_eq f
  have hf1 := strictBicatOneCell_eq f
  rcases f with ⟨⟨fx, fy, ff, fg, fη⟩, _, _, _⟩
  have hfx : fx = x := strictBicatVal_dom₀_congr (α := TwoCellSigma.idZero fx) hfs
  have hfy : fy = y := strictBicatVal_dom₀_congr (α := TwoCellSigma.idZero fy) hft
  subst hfx hfy
  have hfg : ff = fg := eq_of_heq (TwoCellSigma.mk.inj hf1).2.2.2.1
  subst hfg
  have hfη : 𝟙 ff = fη := eq_of_heq (TwoCellSigma.mk.inj hf1).2.2.2.2
  subst hfη
  exact ⟨ff, rfl⟩

private lemma exists_strictBicatHom₂_eq {B : StrictBicat.{u}} {x y : B} {f₀ g₀ : x ⟶ y}
    (η : StreetTwoCatHom₂ (X := strictBicatToStrictTwoCatObj B)
      (a := ⟨TwoCellSigma.idZero x, rfl⟩) (b := ⟨TwoCellSigma.idZero y, rfl⟩)
      ⟨TwoCellSigma.idOne f₀, rfl, rfl, rfl⟩ ⟨TwoCellSigma.idOne g₀, rfl, rfl, rfl⟩) :
    ∃ η₀ : f₀ ⟶ g₀, η = ⟨⟨x, y, f₀, g₀, η₀⟩, rfl, rfl⟩ := by
  have hηs := strictBicatHom₂_src₁_eq η
  have hηt := strictBicatHom₂_tgt₁_eq η
  rcases η with ⟨⟨ηx, ηy, ηf, ηg, η₂⟩, _, _⟩
  have hηx : ηx = x := strictBicatVal_dom₀_congr (α := TwoCellSigma.idOne ηf) hηs
  have hηy : ηy = y := strictBicatVal_cod₀_congr (α := TwoCellSigma.idOne ηf) hηs
  subst hηx hηy
  have hηf : ηf = f₀ := eq_of_heq (TwoCellSigma.mk.inj hηs).2.2.1
  have hηg : ηg = g₀ := eq_of_heq (TwoCellSigma.mk.inj hηt).2.2.2.1
  subst hηf hηg
  exact ⟨η₂, rfl⟩

private lemma strictBicatHom₂_ind {B : StrictBicat.{u}}
    {P : ∀ (a b : StreetTwoCatObj (strictBicatToStrictTwoCatObj B))
      (f g : StreetTwoCatHom₁ a b), StreetTwoCatHom₂ f g → Prop}
    (h : ∀ {x y : B} {f₀ g₀ : x ⟶ y} (η₀ : f₀ ⟶ g₀),
      P ⟨TwoCellSigma.idZero x, rfl⟩ ⟨TwoCellSigma.idZero y, rfl⟩
        ⟨TwoCellSigma.idOne f₀, rfl, rfl, rfl⟩
        ⟨TwoCellSigma.idOne g₀, rfl, rfl, rfl⟩
        ⟨⟨x, y, f₀, g₀, η₀⟩, rfl, rfl⟩)
    {a b : StreetTwoCatObj (strictBicatToStrictTwoCatObj B)}
    {f g : StreetTwoCatHom₁ a b} (η : StreetTwoCatHom₂ f g) : P a b f g η := by
  obtain ⟨_, rfl⟩ := exists_strictBicatObj_eq a
  obtain ⟨_, rfl⟩ := exists_strictBicatObj_eq b
  obtain ⟨_, rfl⟩ := exists_strictBicatHom₁_eq f
  obtain ⟨_, rfl⟩ := exists_strictBicatHom₁_eq g
  obtain ⟨η₀, rfl⟩ := exists_strictBicatHom₂_eq η
  exact h η₀

/-- Every $1$-cell `f : a ⟶ b` in `StreetTwoCatObj (strictBicatToStrictTwoCatObj B)` has
underlying $0$-source `(a.val : TwoCellSigma B).dom₀` in `B`. -/
lemma strictBicatOneCell_dom₀_eq {B : StrictBicat.{u}}
    {a b : StreetTwoCatObj (strictBicatToStrictTwoCatObj B)}
    (f : StreetTwoCatHom₁ a b) :
    (f.val : TwoCellSigma B).dom₀ = (a.val : TwoCellSigma B).dom₀ :=
  strictBicatVal_dom₀_congr (α := TwoCellSigma.idZero (f.val : TwoCellSigma B).dom₀)
    (β := (a.val : TwoCellSigma B)) (strictBicatOneCell_src₀_eq f)

/-- Every $1$-cell `f : a ⟶ b` in `StreetTwoCatObj (strictBicatToStrictTwoCatObj B)` has
underlying $0$-target `(b.val : TwoCellSigma B).dom₀` in `B`. -/
lemma strictBicatOneCell_cod₀_eq {B : StrictBicat.{u}}
    {a b : StreetTwoCatObj (strictBicatToStrictTwoCatObj B)}
    (f : StreetTwoCatHom₁ a b) :
    (f.val : TwoCellSigma B).cod₀ = (b.val : TwoCellSigma B).dom₀ :=
  strictBicatVal_dom₀_congr (α := TwoCellSigma.idZero (f.val : TwoCellSigma B).cod₀)
    (β := (b.val : TwoCellSigma B)) (strictBicatOneCell_tgt₀_eq f)

/-- Every $2$-cell `η : f ⟶ g` in `StreetTwoCatObj (strictBicatToStrictTwoCatObj B)` has
underlying $0$-source `(a.val : TwoCellSigma B).dom₀` in `B`. -/
lemma strictBicatHom₂_dom₀_eq {B : StrictBicat.{u}}
    {a b : StreetTwoCatObj (strictBicatToStrictTwoCatObj B)}
    {f g : StreetTwoCatHom₁ a b} (η : StreetTwoCatHom₂ f g) :
    (η.val : TwoCellSigma B).dom₀ = (a.val : TwoCellSigma B).dom₀ :=
  (strictBicatVal_dom₀_congr (α := TwoCellSigma.idOne (η.val : TwoCellSigma B).dom₁)
    (β := (f.val : TwoCellSigma B)) (strictBicatHom₂_src₁_eq η)).trans
    (strictBicatOneCell_dom₀_eq f)

/-- Every $2$-cell `η : f ⟶ g` in `StreetTwoCatObj (strictBicatToStrictTwoCatObj B)` has
underlying $0$-target `(b.val : TwoCellSigma B).dom₀` in `B`. -/
lemma strictBicatHom₂_cod₀_eq {B : StrictBicat.{u}}
    {a b : StreetTwoCatObj (strictBicatToStrictTwoCatObj B)}
    {f g : StreetTwoCatHom₁ a b} (η : StreetTwoCatHom₂ f g) :
    (η.val : TwoCellSigma B).cod₀ = (b.val : TwoCellSigma B).dom₀ :=
  (strictBicatVal_cod₀_congr (α := TwoCellSigma.idOne (η.val : TwoCellSigma B).dom₁)
    (β := (f.val : TwoCellSigma B)) (strictBicatHom₂_src₁_eq η)).trans
    (strictBicatOneCell_cod₀_eq f)

/-- Endpoint-transported $1$-source coherence for a $2$-cell `η : f ⟶ g` in
`StreetTwoCatObj (strictBicatToStrictTwoCatObj B)`. -/
lemma strictBicatHom₂_dom₁_eq {B : StrictBicat.{u}}
    {a b : StreetTwoCatObj (strictBicatToStrictTwoCatObj B)}
    {f g : StreetTwoCatHom₁ a b} (η : StreetTwoCatHom₂ f g) :
    eqToHom (strictBicatHom₂_dom₀_eq η).symm ≫
        (η.val : TwoCellSigma B).dom₁ ≫
        eqToHom (strictBicatHom₂_cod₀_eq η) =
      eqToHom (strictBicatOneCell_dom₀_eq f).symm ≫
        (f.val : TwoCellSigma B).dom₁ ≫
        eqToHom (strictBicatOneCell_cod₀_eq f) :=
  strictBicatHom₂_ind (P := fun _ _ f _ η ↦
    eqToHom (strictBicatHom₂_dom₀_eq η).symm ≫
        (η.val : TwoCellSigma B).dom₁ ≫
        eqToHom (strictBicatHom₂_cod₀_eq η) =
      eqToHom (strictBicatOneCell_dom₀_eq f).symm ≫
        (f.val : TwoCellSigma B).dom₁ ≫
        eqToHom (strictBicatOneCell_cod₀_eq f)) (fun _ ↦ rfl) η

/-- Endpoint-transported $1$-target coherence for a $2$-cell `η : f ⟶ g` in
`StreetTwoCatObj (strictBicatToStrictTwoCatObj B)`. -/
lemma strictBicatHom₂_cod₁_eq {B : StrictBicat.{u}}
    {a b : StreetTwoCatObj (strictBicatToStrictTwoCatObj B)}
    {f g : StreetTwoCatHom₁ a b} (η : StreetTwoCatHom₂ f g) :
    eqToHom (strictBicatHom₂_dom₀_eq η).symm ≫
        (η.val : TwoCellSigma B).cod₁ ≫
        eqToHom (strictBicatHom₂_cod₀_eq η) =
      eqToHom (strictBicatOneCell_dom₀_eq g).symm ≫
        (g.val : TwoCellSigma B).dom₁ ≫
        eqToHom (strictBicatOneCell_cod₀_eq g) :=
  strictBicatHom₂_ind (P := fun _ _ _ g η ↦
    eqToHom (strictBicatHom₂_dom₀_eq η).symm ≫
        (η.val : TwoCellSigma B).cod₁ ≫
        eqToHom (strictBicatHom₂_cod₀_eq η) =
      eqToHom (strictBicatOneCell_dom₀_eq g).symm ≫
        (g.val : TwoCellSigma B).dom₁ ≫
        eqToHom (strictBicatOneCell_cod₀_eq g)) (fun _ ↦ rfl) η

private lemma eqToHom_rfl_comp_eqToHom_rfl {B : Type u} [Bicategory.{u, u} B]
    [Bicategory.Strict B] {x y : B} (f : x ⟶ y) :
    eqToHom (rfl : x = x) ≫ f ≫ eqToHom (rfl : y = y) = f := by
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

/-- Transport a $2$-cell `η₂ : f ⟶ g` in a small strict bicategory across endpoint $0$-cell
equalities `hx : x = x'` and `hy : y = y'`. -/
def transportTwoCell {B : Type u} [Bicategory.{u, u} B] [Bicategory.Strict B]
    {x y x' y' : B} (hx : x = x') (hy : y = y') {f g : x ⟶ y} (η₂ : f ⟶ g) :
    (eqToHom hx.symm ≫ f ≫ eqToHom hy) ⟶ (eqToHom hx.symm ≫ g ≫ eqToHom hy) :=
  match hx, hy with
  | rfl, rfl =>
    eqToHom (by simp only [eqToHom_refl, Category.comp_id, Category.id_comp]) ≫
      η₂ ≫
      eqToHom (by simp only [eqToHom_refl, Category.comp_id, Category.id_comp])

/-- Unfolding equation for `transportTwoCell`. -/
lemma transportTwoCell_def {B : Type u} [Bicategory.{u, u} B] [Bicategory.Strict B]
    {x y x' y' : B} (hx : x = x') (hy : y = y') {f g : x ⟶ y} (η₂ : f ⟶ g) :
    transportTwoCell hx hy η₂ =
      match hx, hy with
      | rfl, rfl =>
        eqToHom (by simp only [eqToHom_refl, Category.comp_id, Category.id_comp]) ≫
          η₂ ≫
          eqToHom (by simp only [eqToHom_refl, Category.comp_id, Category.id_comp]) := rfl

/-- Reduction of `transportTwoCell` along reflexive $0$-cell equalities. -/
@[simp]
lemma transportTwoCell_rfl {B : Type u} [Bicategory.{u, u} B] [Bicategory.Strict B]
    {x y : B} {f g : x ⟶ y} (η₂ : f ⟶ g) :
    transportTwoCell (rfl : x = x) (rfl : y = y) η₂ =
      eqToHom (by simp only [eqToHom_refl, Category.comp_id, Category.id_comp]) ≫
        η₂ ≫
        eqToHom (by simp only [eqToHom_refl, Category.comp_id, Category.id_comp]) := rfl

private lemma transportTwoCell_heq {B : Type u} [Bicategory.{u, u} B] [Bicategory.Strict B]
    {x y : B} {f g f₀ g₀ : x ⟶ y} (η : f ⟶ g)
    (h1 : f₀ = eqToHom (rfl : x = x) ≫ f ≫ eqToHom (rfl : y = y))
    (h2 : eqToHom (rfl : x = x) ≫ g ≫ eqToHom (rfl : y = y) = g₀) :
    HEq (eqToHom h1 ≫ transportTwoCell rfl rfl η ≫ eqToHom h2) η := by
  rw [transportTwoCell_rfl]
  exact (eqToHom_comp_heq _ h1).trans
    ((comp_eqToHom_heq _ h2).trans
      ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)))

private lemma transportTwoCell_id {B : Type u} [Bicategory.{u, u} B] [Bicategory.Strict B]
    {x y : B} (f : x ⟶ y) {f₀ : x ⟶ y}
    (h1 : f₀ = eqToHom (rfl : x = x) ≫ f ≫ eqToHom (rfl : y = y))
    (h2 : eqToHom (rfl : x = x) ≫ f ≫ eqToHom (rfl : y = y) = f₀) :
    eqToHom h1 ≫ transportTwoCell rfl rfl (𝟙 f) ≫ eqToHom h2 = 𝟙 f₀ := by
  have hf₀ : f₀ = f := h1.trans (eqToHom_rfl_comp_eqToHom_rfl f)
  refine eq_of_heq ((transportTwoCell_heq (𝟙 f) h1 h2).trans ?_)
  subst hf₀; rfl

private lemma transportTwoCell_comp {B : Type u} [Bicategory.{u, u} B] [Bicategory.Strict B]
    {x y : B} {f g h : x ⟶ y} (η : f ⟶ g) (θ : g ⟶ h) {f₀ g₀ h₀ : x ⟶ y}
    (h1 : f₀ = eqToHom (rfl : x = x) ≫ f ≫ eqToHom (rfl : y = y))
    (h2 : eqToHom (rfl : x = x) ≫ h ≫ eqToHom (rfl : y = y) = h₀)
    (h3 : f₀ = eqToHom (rfl : x = x) ≫ f ≫ eqToHom (rfl : y = y))
    (h4 : eqToHom (rfl : x = x) ≫ g ≫ eqToHom (rfl : y = y) = g₀)
    (h5 : g₀ = eqToHom (rfl : x = x) ≫ g ≫ eqToHom (rfl : y = y))
    (h6 : eqToHom (rfl : x = x) ≫ h ≫ eqToHom (rfl : y = y) = h₀) :
    eqToHom h1 ≫ transportTwoCell rfl rfl (η ≫ θ) ≫ eqToHom h2 =
      (eqToHom h3 ≫ transportTwoCell rfl rfl η ≫ eqToHom h4) ≫
        (eqToHom h5 ≫ transportTwoCell rfl rfl θ ≫ eqToHom h6) := by
  have hf₀ : f₀ = f := h1.trans (eqToHom_rfl_comp_eqToHom_rfl f)
  have hg₀ : g₀ = g := h5.trans (eqToHom_rfl_comp_eqToHom_rfl g)
  have hh₀ : h₀ = h := h2.symm.trans (eqToHom_rfl_comp_eqToHom_rfl h)
  refine eq_of_heq ((transportTwoCell_heq (η ≫ θ) h1 h2).trans ?_)
  have hη := transportTwoCell_heq η h3 h4
  have hθ := transportTwoCell_heq θ h5 h6
  subst hf₀ hg₀ hh₀
  rw [eq_of_heq hη, eq_of_heq hθ]

private lemma transportTwoCell_whiskerLeft {B : Type u} [Bicategory.{u, u} B] [Bicategory.Strict B]
    {x y z : B} (f : x ⟶ y) {g₁ g₂ : y ⟶ z} (η : g₁ ⟶ g₂)
    {fg₁ fg₂ : x ⟶ z} {f' : x ⟶ y} {g₁' g₂' : y ⟶ z}
    (h1 : fg₁ = eqToHom (rfl : x = x) ≫ (f ≫ g₁) ≫ eqToHom (rfl : z = z))
    (h2 : eqToHom (rfl : x = x) ≫ (f ≫ g₂) ≫ eqToHom (rfl : z = z) = fg₂)
    (hf' : f' = eqToHom (rfl : x = x) ≫ f ≫ eqToHom (rfl : y = y))
    (h3 : fg₁ = f' ≫ g₁')
    (h4 : g₁' = eqToHom (rfl : y = y) ≫ g₁ ≫ eqToHom (rfl : z = z))
    (h5 : eqToHom (rfl : y = y) ≫ g₂ ≫ eqToHom (rfl : z = z) = g₂')
    (h6 : f' ≫ g₂' = fg₂) :
    eqToHom h1 ≫ transportTwoCell rfl rfl (TwoCellSigma.hComp₂ (𝟙 f) η) ≫ eqToHom h2 =
      eqToHom h3 ≫ Bicategory.whiskerLeft f'
        (eqToHom h4 ≫ transportTwoCell rfl rfl η ≫ eqToHom h5) ≫ eqToHom h6 := by
  have hff : f' = f := hf'.trans (eqToHom_rfl_comp_eqToHom_rfl f)
  have hg₁ : g₁' = g₁ := h4.trans (eqToHom_rfl_comp_eqToHom_rfl g₁)
  have hg₂ : g₂' = g₂ := h5.symm.trans (eqToHom_rfl_comp_eqToHom_rfl g₂)
  have hη := transportTwoCell_heq η h4 h5
  subst hff hg₁ hg₂
  refine eq_of_heq ((transportTwoCell_heq (TwoCellSigma.hComp₂ (𝟙 f') η) h1 h2).trans ?_)
  rw [TwoCellSigma.hComp₂_id_left, eq_of_heq hη]
  exact ((eqToHom_comp_heq _ h3).trans (comp_eqToHom_heq _ h6)).symm

private lemma transportTwoCell_whiskerRight {B : Type u} [Bicategory.{u, u} B] [Bicategory.Strict B]
    {x y z : B} {f₁ f₂ : x ⟶ y} (η : f₁ ⟶ f₂) (g : y ⟶ z)
    {f₁g f₂g : x ⟶ z} {f₁' f₂' : x ⟶ y} {g' : y ⟶ z}
    (h1 : f₁g = eqToHom (rfl : x = x) ≫ (f₁ ≫ g) ≫ eqToHom (rfl : z = z))
    (h2 : eqToHom (rfl : x = x) ≫ (f₂ ≫ g) ≫ eqToHom (rfl : z = z) = f₂g)
    (hg' : g' = eqToHom (rfl : y = y) ≫ g ≫ eqToHom (rfl : z = z))
    (h3 : f₁g = f₁' ≫ g')
    (h4 : f₁' = eqToHom (rfl : x = x) ≫ f₁ ≫ eqToHom (rfl : y = y))
    (h5 : eqToHom (rfl : x = x) ≫ f₂ ≫ eqToHom (rfl : y = y) = f₂')
    (h6 : f₂' ≫ g' = f₂g) :
    eqToHom h1 ≫ transportTwoCell rfl rfl (TwoCellSigma.hComp₂ η (𝟙 g)) ≫ eqToHom h2 =
      eqToHom h3 ≫ Bicategory.whiskerRight
        (eqToHom h4 ≫ transportTwoCell rfl rfl η ≫ eqToHom h5) g' ≫ eqToHom h6 := by
  have hgg : g' = g := hg'.trans (eqToHom_rfl_comp_eqToHom_rfl g)
  have hf₁ : f₁' = f₁ := h4.trans (eqToHom_rfl_comp_eqToHom_rfl f₁)
  have hf₂ : f₂' = f₂ := h5.symm.trans (eqToHom_rfl_comp_eqToHom_rfl f₂)
  have hη := transportTwoCell_heq η h4 h5
  subst hgg hf₁ hf₂
  refine eq_of_heq ((transportTwoCell_heq (TwoCellSigma.hComp₂ η (𝟙 g')) h1 h2).trans ?_)
  rw [TwoCellSigma.hComp₂_id_right, eq_of_heq hη]
  exact ((eqToHom_comp_heq _ h3).trans (comp_eqToHom_heq _ h6)).symm

/-- Forward `StrictPseudofunctor` of the counit isomorphism
`StreetTwoCatObj (strictBicatToStrictTwoCatObj B) ⟶ B`. -/
def strictTwoCatCounitHom (B : StrictBicat.{u}) :
    StrictPseudofunctor (StreetTwoCatObj (strictBicatToStrictTwoCatObj B)) B :=
  StrictPseudofunctor.mk''
    { obj a := (a.val : TwoCellSigma B).dom₀
      map {a b} f :=
        eqToHom (strictBicatOneCell_dom₀_eq f).symm ≫
          (f.val : TwoCellSigma B).dom₁ ≫
          eqToHom (strictBicatOneCell_cod₀_eq f)
      map₂ {a b} {f g} η :=
        eqToHom (strictBicatHom₂_dom₁_eq η).symm ≫
          transportTwoCell (strictBicatHom₂_dom₀_eq η) (strictBicatHom₂_cod₀_eq η)
            (η.val : TwoCellSigma B).hom₂ ≫
          eqToHom (strictBicatHom₂_cod₁_eq η)
      map₂_id {a b} f := by
        obtain ⟨_, rfl⟩ := exists_strictBicatObj_eq a
        obtain ⟨_, rfl⟩ := exists_strictBicatObj_eq b
        obtain ⟨f₀, rfl⟩ := exists_strictBicatHom₁_eq f
        exact transportTwoCell_id (B := B.Carrier) f₀ _ _
      map₂_comp {a b} {f g h} η θ := by
        obtain ⟨_, rfl⟩ := exists_strictBicatObj_eq a
        obtain ⟨_, rfl⟩ := exists_strictBicatObj_eq b
        obtain ⟨_, rfl⟩ := exists_strictBicatHom₁_eq f
        obtain ⟨_, rfl⟩ := exists_strictBicatHom₁_eq g
        obtain ⟨_, rfl⟩ := exists_strictBicatHom₁_eq h
        obtain ⟨η₀, rfl⟩ := exists_strictBicatHom₂_eq η
        obtain ⟨θ₀, rfl⟩ := exists_strictBicatHom₂_eq θ
        exact transportTwoCell_comp (B := B.Carrier) η₀ θ₀ _ _ _ _ _ _
      map_id a := by
        obtain ⟨x, rfl⟩ := exists_strictBicatObj_eq a
        exact eqToHom_rfl_comp_eqToHom_rfl (𝟙 x)
      map_comp {a b c} f g := by
        obtain ⟨_, rfl⟩ := exists_strictBicatObj_eq a
        obtain ⟨_, rfl⟩ := exists_strictBicatObj_eq b
        obtain ⟨_, rfl⟩ := exists_strictBicatObj_eq c
        obtain ⟨f₀, rfl⟩ := exists_strictBicatHom₁_eq f
        obtain ⟨g₀, rfl⟩ := exists_strictBicatHom₁_eq g
        change eqToHom (rfl : _ = _) ≫ (f₀ ≫ g₀) ≫ eqToHom (rfl : _ = _) =
          (eqToHom (rfl : _ = _) ≫ f₀ ≫ eqToHom (rfl : _ = _)) ≫
            eqToHom (rfl : _ = _) ≫ g₀ ≫ eqToHom (rfl : _ = _)
        rw [eqToHom_rfl_comp_eqToHom_rfl,
          eqToHom_rfl_comp_eqToHom_rfl,
          eqToHom_rfl_comp_eqToHom_rfl]
      map₂_whisker_left {a b c} f {g g'} η := by
        obtain ⟨_, rfl⟩ := exists_strictBicatObj_eq a
        obtain ⟨_, rfl⟩ := exists_strictBicatObj_eq b
        obtain ⟨_, rfl⟩ := exists_strictBicatObj_eq c
        obtain ⟨f₀, rfl⟩ := exists_strictBicatHom₁_eq f
        obtain ⟨_, rfl⟩ := exists_strictBicatHom₁_eq g
        obtain ⟨_, rfl⟩ := exists_strictBicatHom₁_eq g'
        obtain ⟨η₀, rfl⟩ := exists_strictBicatHom₂_eq η
        exact transportTwoCell_whiskerLeft (B := B.Carrier) f₀ η₀ _ _ rfl _ _ _ _
      map₂_whisker_right {a b c} {f f'} η g := by
        obtain ⟨_, rfl⟩ := exists_strictBicatObj_eq a
        obtain ⟨_, rfl⟩ := exists_strictBicatObj_eq b
        obtain ⟨_, rfl⟩ := exists_strictBicatObj_eq c
        obtain ⟨_, rfl⟩ := exists_strictBicatHom₁_eq f
        obtain ⟨_, rfl⟩ := exists_strictBicatHom₁_eq f'
        obtain ⟨g₀, rfl⟩ := exists_strictBicatHom₁_eq g
        obtain ⟨η₀, rfl⟩ := exists_strictBicatHom₂_eq η
        exact transportTwoCell_whiskerRight (B := B.Carrier) η₀ g₀ _ _ rfl _ _ _ _ }

/-- Structural unfolding equation for `strictTwoCatCounitHom`. -/
lemma strictTwoCatCounitHom_def (B : StrictBicat.{u}) :
    strictTwoCatCounitHom B =
      { toStrictlyUnitaryPseudofunctor :=
          { toPseudofunctor := (strictTwoCatCounitHom B).toPseudofunctor
            map_id := (strictTwoCatCounitHom B).map_id
            mapId_eq_eqToIso := (strictTwoCatCounitHom B).mapId_eq_eqToIso }
        map_comp := (strictTwoCatCounitHom B).map_comp
        mapComp_eq_eqToIso := (strictTwoCatCounitHom B).mapComp_eq_eqToIso } := rfl

/-- Object action of `strictTwoCatCounitHom B`. -/
@[simp, grind =]
lemma strictTwoCatCounitHom_obj (B : StrictBicat.{u})
    (a : StreetTwoCatObj (strictBicatToStrictTwoCatObj B)) :
    (strictTwoCatCounitHom B).obj a = (a.val : TwoCellSigma B).dom₀ := rfl

/-- $1$-morphism action of `strictTwoCatCounitHom B`. -/
@[simp]
lemma strictTwoCatCounitHom_map (B : StrictBicat.{u})
    {a b : StreetTwoCatObj (strictBicatToStrictTwoCatObj B)} (f : StreetTwoCatHom₁ a b) :
    (strictTwoCatCounitHom B).map f =
      eqToHom (strictBicatOneCell_dom₀_eq f).symm ≫
        (f.val : TwoCellSigma B).dom₁ ≫
        eqToHom (strictBicatOneCell_cod₀_eq f) := rfl

/-- $2$-morphism action of `strictTwoCatCounitHom B`. -/
@[simp]
lemma strictTwoCatCounitHom_map₂ (B : StrictBicat.{u})
    {a b : StreetTwoCatObj (strictBicatToStrictTwoCatObj B)}
    {f g : StreetTwoCatHom₁ a b} (η : StreetTwoCatHom₂ f g) :
    (strictTwoCatCounitHom B).map₂ η =
      eqToHom (strictBicatHom₂_dom₁_eq η).symm ≫
        transportTwoCell (strictBicatHom₂_dom₀_eq η) (strictBicatHom₂_cod₀_eq η)
          (η.val : TwoCellSigma B).hom₂ ≫
        eqToHom (strictBicatHom₂_cod₁_eq η) := rfl

/-- Inverse `StrictPseudofunctor` of the counit isomorphism
`B ⟶ StreetTwoCatObj (strictBicatToStrictTwoCatObj B)`. -/
def strictTwoCatCounitInv (B : StrictBicat.{u}) :
    StrictPseudofunctor B (StreetTwoCatObj (strictBicatToStrictTwoCatObj B)) :=
  StrictPseudofunctor.mk''
    { obj x := ⟨TwoCellSigma.idZero x, rfl⟩
      map {_ _} f := ⟨TwoCellSigma.idOne f, rfl, rfl, rfl⟩
      map₂ {x y} {f g} η := ⟨⟨x, y, f, g, η⟩, rfl, rfl⟩
      map₂_id _ := StreetTwoCatHom₂.ext rfl
      map₂_comp _ _ := StreetTwoCatHom₂.ext rfl
      map_id _ := StreetTwoCatHom₁.ext rfl
      map_comp f g := StreetTwoCatHom₁.ext (by
        change (⟨_, _, f ≫ g, f ≫ g, 𝟙 (f ≫ g)⟩ : TwoCellSigma B) =
          ⟨_, _, f ≫ g, f ≫ g, TwoCellSigma.hComp₂ (𝟙 f) (𝟙 g)⟩
        rw [TwoCellSigma.hComp₂_id])
      map₂_whisker_left {_ _ _} f {_ _} η := StreetTwoCatHom₂.ext (by
        rw [StreetTwoCatObj.hom₂_eqToHom_comp_val, StreetTwoCatObj.hom₂_comp_eqToHom_val]
        change (⟨_, _, _, _, Bicategory.whiskerLeft f η⟩ : TwoCellSigma B) =
          ⟨_, _, _, _, TwoCellSigma.hComp₂ (𝟙 f) η⟩
        simp only [TwoCellSigma.hComp₂_id_left])
      map₂_whisker_right {_ _ _} {_ _} η g := StreetTwoCatHom₂.ext (by
        rw [StreetTwoCatObj.hom₂_eqToHom_comp_val, StreetTwoCatObj.hom₂_comp_eqToHom_val]
        change (⟨_, _, _, _, Bicategory.whiskerRight η g⟩ : TwoCellSigma B) =
          ⟨_, _, _, _, TwoCellSigma.hComp₂ η (𝟙 g)⟩
        simp only [TwoCellSigma.hComp₂_id_right]) }

/-- Structural unfolding equation for `strictTwoCatCounitInv`. -/
lemma strictTwoCatCounitInv_def (B : StrictBicat.{u}) :
    strictTwoCatCounitInv B =
      { toStrictlyUnitaryPseudofunctor :=
          { toPseudofunctor := (strictTwoCatCounitInv B).toPseudofunctor
            map_id := (strictTwoCatCounitInv B).map_id
            mapId_eq_eqToIso := (strictTwoCatCounitInv B).mapId_eq_eqToIso }
        map_comp := (strictTwoCatCounitInv B).map_comp
        mapComp_eq_eqToIso := (strictTwoCatCounitInv B).mapComp_eq_eqToIso } := rfl

/-- Underlying total $2$-cell of `(strictTwoCatCounitInv B).obj x`. -/
@[simp, grind =]
lemma strictTwoCatCounitInv_obj_val (B : StrictBicat.{u}) (x : B) :
    ((strictTwoCatCounitInv B).obj x).val = TwoCellSigma.idZero x := rfl

/-- Underlying total $2$-cell of `(strictTwoCatCounitInv B).map f`. -/
@[simp, grind =]
lemma strictTwoCatCounitInv_map_val (B : StrictBicat.{u}) {x y : B} (f : x ⟶ y) :
    ((strictTwoCatCounitInv B).map f).val = TwoCellSigma.idOne f := rfl

/-- Underlying total $2$-cell of `(strictTwoCatCounitInv B).map₂ η`. -/
@[simp, grind =]
lemma strictTwoCatCounitInv_map₂_val (B : StrictBicat.{u}) {x y : B}
    {f g : x ⟶ y} (η : f ⟶ g) :
    ((strictTwoCatCounitInv B).map₂ η).val = ⟨x, y, f, g, η⟩ := rfl

/-- Counit component isomorphism
`strictTwoCatToStrictBicat.obj (strictBicatToStrictTwoCat.obj B) ≅ B` in `StrictBicat`. -/
def strictTwoCatCounitIsoComp (B : StrictBicat.{u}) :
    strictTwoCatToStrictBicat.obj (strictBicatToStrictTwoCat.obj B) ≅ B where
  hom := strictTwoCatCounitHom B
  inv := strictTwoCatCounitInv B
  hom_inv_id := by
    have h_obj : ∀ a : StreetTwoCatObj (strictBicatToStrictTwoCatObj B),
        (strictTwoCatCounitInv B).obj ((strictTwoCatCounitHom B).obj a) = a :=
      fun a ↦ StreetTwoCatObj.ext (strictBicatZeroCell_eq a)
    have h_map : ∀ {a b : StreetTwoCatObj (strictBicatToStrictTwoCatObj B)}
        (f : StreetTwoCatHom₁ a b),
        HEq ((strictTwoCatCounitInv B).map ((strictTwoCatCounitHom B).map f)) f := by
      intro a b f
      refine streetTwoCatHom₁_heq_of_val _ _ (h_obj a) (h_obj b) ?_
      obtain ⟨_, rfl⟩ := exists_strictBicatObj_eq a
      obtain ⟨_, rfl⟩ := exists_strictBicatObj_eq b
      obtain ⟨f₀, rfl⟩ := exists_strictBicatHom₁_eq f
      exact congrArg (TwoCellSigma.idOne (B := B.Carrier))
        (eqToHom_rfl_comp_eqToHom_rfl f₀)
    refine StrictBicat.strictPseudofunctor_ext
      (B := StrictBicat.of (StreetTwoCatObj (strictBicatToStrictTwoCatObj B)))
      (C := StrictBicat.of (StreetTwoCatObj (strictBicatToStrictTwoCatObj B)))
      (funext h_obj) h_map fun {a b} {f g} η ↦ ?_
    refine streetTwoCatHom₂_heq_of_val _ _ (h_obj a) (h_obj b) (h_map f) (h_map g) ?_
    exact strictBicatHom₂_ind (P := fun a b f g η ↦
      (((strictTwoCatCounitInv B).map₂ ((strictTwoCatCounitHom B).map₂ η)).val :
        TwoCellSigma B) = (η.val : TwoCellSigma B))
      (fun {x y} {f₀ g₀} η₀ ↦ TwoCellSigma.ext_heq rfl rfl
        (heq_of_eq (eqToHom_rfl_comp_eqToHom_rfl f₀))
        (heq_of_eq (eqToHom_rfl_comp_eqToHom_rfl g₀))
        (transportTwoCell_heq (B := B.Carrier) η₀ _ _)) η
  inv_hom_id := by
    exact StrictBicat.strictPseudofunctor_ext (B := B) (C := B) rfl
      (fun f ↦ heq_of_eq (eqToHom_rfl_comp_eqToHom_rfl f))
      (fun η ↦ transportTwoCell_heq (B := B.Carrier) η _ _)

/-- Structural unfolding equation for `strictTwoCatCounitIsoComp`. -/
lemma strictTwoCatCounitIsoComp_def (B : StrictBicat.{u}) :
    strictTwoCatCounitIsoComp B =
      { hom := strictTwoCatCounitHom B
        inv := strictTwoCatCounitInv B
        hom_inv_id := (strictTwoCatCounitIsoComp B).hom_inv_id
        inv_hom_id := (strictTwoCatCounitIsoComp B).inv_hom_id } := rfl

/-- Forward morphism of `strictTwoCatCounitIsoComp B`. -/
@[simp, grind =]
lemma strictTwoCatCounitIsoComp_hom (B : StrictBicat.{u}) :
    (strictTwoCatCounitIsoComp B).hom = strictTwoCatCounitHom B := rfl

/-- Inverse morphism of `strictTwoCatCounitIsoComp B`. -/
@[simp, grind =]
lemma strictTwoCatCounitIsoComp_inv (B : StrictBicat.{u}) :
    (strictTwoCatCounitIsoComp B).inv = strictTwoCatCounitInv B := rfl

/-- Counit natural isomorphism
`strictBicatToStrictTwoCat ⋙ strictTwoCatToStrictBicat ≅ 𝟭 StrictBicat`. -/
def strictTwoCatCounitIso :
    strictBicatToStrictTwoCat.{u} ⋙ strictTwoCatToStrictBicat.{u} ≅ 𝟭 StrictBicat.{u} :=
  NatIso.ofComponents strictTwoCatCounitIsoComp fun {B C} F ↦ by
    rw [← cancel_epi (strictTwoCatCounitIsoComp B).inv, Iso.inv_hom_id_assoc]
    exact StrictBicat.strictPseudofunctor_ext (B := B) (C := C) rfl
      (fun f ↦ heq_of_eq (eqToHom_rfl_comp_eqToHom_rfl (F.map f)))
      (fun η ↦ transportTwoCell_heq (B := C.Carrier) (F.map₂ η) _ _)

/-- Unfolding equation for `strictTwoCatCounitIso`. -/
lemma strictTwoCatCounitIso_def :
    strictTwoCatCounitIso.{u} =
      NatIso.ofComponents strictTwoCatCounitIsoComp
        (fun {_ _} F ↦ strictTwoCatCounitIso.hom.naturality F) := rfl

/-- Forward component of `strictTwoCatCounitIso` at `B`. -/
@[simp, grind =]
lemma strictTwoCatCounitIso_hom_app (B : StrictBicat.{u}) :
    strictTwoCatCounitIso.hom.app B = strictTwoCatCounitHom B := rfl

/-- Inverse component of `strictTwoCatCounitIso` at `B`. -/
@[simp, grind =]
lemma strictTwoCatCounitIso_inv_app (B : StrictBicat.{u}) :
    strictTwoCatCounitIso.inv.app B = strictTwoCatCounitInv B := rfl

end CounitIso

section Equivalence

/-- Canonical equivalence of categories `StrictNCat 2 ≌ StrictBicat` between single-sorted strict
$2$-categories and small strict bicategories (with strict pseudofunctors as morphisms). -/
def strictTwoCatEquivStrictBicat : StrictNCat.{u} 2 ≌ StrictBicat.{u} :=
  Equivalence.mk strictTwoCatToStrictBicat strictBicatToStrictTwoCat
    strictTwoCatUnitIso strictTwoCatCounitIso

/-- Unfolding equation for `strictTwoCatEquivStrictBicat`. -/
lemma strictTwoCatEquivStrictBicat_def :
    strictTwoCatEquivStrictBicat.{u} =
      Equivalence.mk strictTwoCatToStrictBicat strictBicatToStrictTwoCat
        strictTwoCatUnitIso strictTwoCatCounitIso := rfl

/-- Forward functor of `strictTwoCatEquivStrictBicat`. -/
@[simp, grind =]
lemma strictTwoCatEquivStrictBicat_functor :
    strictTwoCatEquivStrictBicat.{u}.functor = strictTwoCatToStrictBicat := rfl

/-- Inverse functor of `strictTwoCatEquivStrictBicat`. -/
@[simp, grind =]
lemma strictTwoCatEquivStrictBicat_inverse :
    strictTwoCatEquivStrictBicat.{u}.inverse = strictBicatToStrictTwoCat := rfl

/-- `strictTwoCatToStrictBicat` is an equivalence of categories. -/
instance instIsEquivalenceStrictTwoCatToStrictBicat :
    strictTwoCatToStrictBicat.{u}.IsEquivalence :=
  strictTwoCatEquivStrictBicat.{u}.isEquivalence_functor

/-- `strictBicatToStrictTwoCat` is an equivalence of categories. -/
instance instIsEquivalenceStrictBicatToStrictTwoCat :
    strictBicatToStrictTwoCat.{u}.IsEquivalence :=
  strictTwoCatEquivStrictBicat.{u}.isEquivalence_inverse

/-- Universe-polymorphic non-vacuity witness for `strictTwoCatEquivStrictBicat`: there exists a
nontrivial small strict bicategory `B` together with a non-identity strict pseudofunctor `F : B ⟶ B`
whose image under `strictBicatToStrictTwoCat` is a non-identity endomorphism in `StrictNCat 2` on a
nontrivial cell carrier, and whose round-trip conjugate under `strictTwoCatCounitIso` recovers
`F`. -/
lemma exists_nontrivial_strictTwoCatEquivStrictBicat :
    ∃ (B : StrictBicat.{u}) (_ : Nontrivial B)
      (_ : Nontrivial (strictBicatToStrictTwoCat.obj B))
      (F : B ⟶ B),
      F ≠ 𝟙 B ∧
      strictBicatToStrictTwoCat.map F ≠ 𝟙 (strictBicatToStrictTwoCat.obj B) ∧
      strictTwoCatCounitIso.inv.app B ≫
          strictTwoCatToStrictBicat.map (strictBicatToStrictTwoCat.map F) ≫
          strictTwoCatCounitIso.hom.app B = F := by
  obtain ⟨B, hNB, hNS, _, _, _, _, F, _, _, _, _, _, hF_ne_id, _, _, _⟩ :=
    exists_nontrivial_strictBicatLevels.{u}
  have hF_ne : F ≠ 𝟙 B := fun h ↦ hF_ne_id (by rw [h]; rfl)
  refine ⟨B, hNB, hNS, F, hF_ne, ?_, ?_⟩
  · intro hmap
    exact hF_ne (strictBicatToStrictTwoCat.map_injective
      (hmap.trans (strictBicatToStrictTwoCat.map_id B).symm))
  · have hnat := strictTwoCatCounitIso.hom.naturality F
    simp only [Functor.comp_map, Functor.id_map] at hnat
    rw [hnat, ← Category.assoc, strictTwoCatCounitIso_inv_app, strictTwoCatCounitIso_hom_app,
      ← strictTwoCatCounitIsoComp_inv, ← strictTwoCatCounitIsoComp_hom, Iso.inv_hom_id,
      Category.id_comp]

end Equivalence


end CategoryTheory
