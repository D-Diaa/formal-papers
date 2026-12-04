module

public import PaperLib.CategoryTheory.OmegaCategory.Defs
public import PaperLib.CategoryTheory.OmegaCategory.StrictBicat

/-!
# Single-Sorted Level Structures on Total Two-Cells of a Strict Bicategory

This module equips the total $2$-cell carrier `CategoryTheory.TwoCellSigma B` of a small
bicategory `B` with its horizontal and vertical single-sorted $1$-category structures in Street's
sense and proves their strict $2$-categorical compatibility and strict pseudofunctoriality:
1. **Horizontal Level-$0$ Structure (`CategoryTheory.StreetOneCat.ofStrictBicatLow`)**:
   For a small strict bicategory `B`, boundaries `TwoCellSigma.idZero α.dom₀` and
   `TwoCellSigma.idZero α.cod₀` together with functional-order horizontal Godement composition via
   `TwoCellSigma.hComp₂` form a `StreetOneCat` structure whose $0$-cells are the degenerate tuples
   `TwoCellSigma.idZero X`.
2. **Vertical Level-$1$ Structure (`CategoryTheory.StreetOneCat.ofStrictBicatHigh`)**:
   For any small bicategory `B`, boundaries `TwoCellSigma.idOne α.dom₁` and
   `TwoCellSigma.idOne α.cod₁` together with vertical composition in hom-categories form a
   `StreetOneCat` structure whose $0$-cells are the degenerate $1$-cell tuples
   `TwoCellSigma.idOne f`.
3. **Strict $2$-Category Compatibility and Functoriality**:
   For a small strict bicategory `B`, `(ofStrictBicatLow B, ofStrictBicatHigh B)` satisfies
   `CategoryTheory.IsStreetTwoCat`, and every `StrictPseudofunctor` between objects of
   `CategoryTheory.StrictBicat` induces a single-sorted $1$-functor at both levels via
   `TwoCellSigma.mapPseudofunctor`.

## Main declarations

- `CategoryTheory.StreetOneCat.ofStrictBicatLow`,
  `CategoryTheory.StreetOneCat.ofStrictBicatLow_def`,
  `CategoryTheory.StreetOneCat.ofStrictBicatLow_src`,
  `CategoryTheory.StreetOneCat.ofStrictBicatLow_tgt`,
  `CategoryTheory.StreetOneCat.ofStrictBicatLow_comp_same`,
  `CategoryTheory.StreetOneCat.ofStrictBicatLow_comp_idOne`,
  `CategoryTheory.StreetOneCat.isZeroCell_ofStrictBicatLow_iff`
- `CategoryTheory.StreetOneCat.ofStrictBicatHigh`,
  `CategoryTheory.StreetOneCat.ofStrictBicatHigh_def`,
  `CategoryTheory.StreetOneCat.ofStrictBicatHigh_src`,
  `CategoryTheory.StreetOneCat.ofStrictBicatHigh_tgt`,
  `CategoryTheory.StreetOneCat.ofStrictBicatHigh_comp_same`,
  `CategoryTheory.StreetOneCat.isZeroCell_ofStrictBicatHigh_iff`
- `CategoryTheory.isStreetTwoCat_ofStrictBicat`,
  `CategoryTheory.isStreetOneFunctor_ofStrictBicatLow`,
  `CategoryTheory.isStreetOneFunctor_ofStrictBicatHigh`,
  `CategoryTheory.exists_nontrivial_strictBicatLevels`
-/

namespace CategoryTheory

universe u

namespace StreetOneCat

private lemma hComp₂_id_left_heq {B : Type u} [Bicategory.{u, u} B] [Bicategory.Strict B]
    {x y : B} {f g : x ⟶ y} (η : f ⟶ g) :
    HEq (TwoCellSigma.hComp₂ (𝟙 (𝟙 x)) η) η := by
  rw [TwoCellSigma.hComp₂_id_left, Bicategory.id_whiskerLeft,
    Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.leftUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

private lemma hComp₂_id_right_heq {B : Type u} [Bicategory.{u, u} B] [Bicategory.Strict B]
    {x y : B} {f g : x ⟶ y} (η : f ⟶ g) :
    HEq (TwoCellSigma.hComp₂ η (𝟙 (𝟙 y))) η := by
  rw [TwoCellSigma.hComp₂_id_right, Bicategory.whiskerRight_id,
    Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

private lemma hComp₂_assoc_heq {B : Type u} [Bicategory.{u, u} B] [Bicategory.Strict B]
    {w x y z : B} {f₁ f₂ : w ⟶ x} {g₁ g₂ : x ⟶ y} {h₁ h₂ : y ⟶ z}
    (η : f₁ ⟶ f₂) (θ : g₁ ⟶ g₂) (κ : h₁ ⟶ h₂) :
    HEq (TwoCellSigma.hComp₂ (TwoCellSigma.hComp₂ η θ) κ)
      (TwoCellSigma.hComp₂ η (TwoCellSigma.hComp₂ θ κ)) := by
  simp only [TwoCellSigma.hComp₂_def, Bicategory.comp_whiskerLeft, Bicategory.whiskerRight_comp,
    Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, Bicategory.whisker_assoc,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  set m :=
    Bicategory.whiskerLeft f₁ (Bicategory.whiskerLeft g₁ κ) ≫
      Bicategory.whiskerLeft f₁ (Bicategory.whiskerRight θ h₂) ≫
      eqToHom (Bicategory.Strict.assoc f₁ g₂ h₂).symm ≫
      Bicategory.whiskerRight (Bicategory.whiskerRight η g₂) h₂
  have hl :
      eqToHom (Bicategory.Strict.assoc f₁ g₁ h₁) ≫
        Bicategory.whiskerLeft f₁ (Bicategory.whiskerLeft g₁ κ) ≫
        Bicategory.whiskerLeft f₁ (Bicategory.whiskerRight θ h₂) ≫
        eqToHom (Bicategory.Strict.assoc f₁ g₂ h₂).symm ≫
        Bicategory.whiskerRight (Bicategory.whiskerRight η g₂) h₂ =
      eqToHom (Bicategory.Strict.assoc f₁ g₁ h₁) ≫ m := by
    simp only [m]
  have hr :
      Bicategory.whiskerLeft f₁ (Bicategory.whiskerLeft g₁ κ) ≫
        Bicategory.whiskerLeft f₁ (Bicategory.whiskerRight θ h₂) ≫
        eqToHom (Bicategory.Strict.assoc f₁ g₂ h₂).symm ≫
        Bicategory.whiskerRight (Bicategory.whiskerRight η g₂) h₂ ≫
        eqToHom (Bicategory.Strict.assoc f₂ g₂ h₂) =
      m ≫ eqToHom (Bicategory.Strict.assoc f₂ g₂ h₂) := by
    simp only [m, Category.assoc]
  rw [hl, hr]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _).symm

/-- Horizontal (level-$0$) single-sorted $1$-category structure on `TwoCellSigma B` for a small
strict bicategory `B`, with boundaries `TwoCellSigma.idZero α.dom₀` and
`TwoCellSigma.idZero α.cod₀` and functional-order horizontal Godement composition via
`TwoCellSigma.hComp₂`. -/
@[expose] public def ofStrictBicatLow (B : Type u) [Bicategory.{u, u} B] [Bicategory.Strict B] :
    StreetOneCat (TwoCellSigma B) where
  src α := TwoCellSigma.idZero α.dom₀
  tgt α := TwoCellSigma.idZero α.cod₀
  comp
    | ⟨y', z, g₁, g₂, θ⟩, ⟨x, y, f₁, f₂, η⟩, h =>
      have hy : y' = y := TwoCellSigma.idZero_inj h
      by subst hy; exact ⟨x, z, f₁ ≫ g₁, f₂ ≫ g₂, TwoCellSigma.hComp₂ η θ⟩
  src_src _ := rfl
  tgt_src _ := rfl
  tgt_tgt _ := rfl
  src_tgt _ := rfl
  src_comp {a b} h := by
    rcases a with ⟨y', z, g₁, g₂, θ⟩; rcases b with ⟨x, y, f₁, f₂, η⟩
    cases TwoCellSigma.idZero_inj h; rfl
  tgt_comp_eq {a b} h := by
    rcases a with ⟨y', z, g₁, g₂, θ⟩; rcases b with ⟨x, y, f₁, f₂, η⟩
    cases TwoCellSigma.idZero_inj h; rfl
  comp_right_id {a v} hv h := by
    obtain ⟨z, rfl⟩ : ∃ z : B, v = ⟨z, z, 𝟙 z, 𝟙 z, 𝟙 (𝟙 z)⟩ :=
      ⟨v.cod₀, hv.symm.trans (TwoCellSigma.idZero_def v.cod₀)⟩
    rcases a with ⟨x, y, f, g, η⟩
    cases TwoCellSigma.idZero_inj h
    exact TwoCellSigma.ext_heq rfl rfl (heq_of_eq (Category.id_comp f))
      (heq_of_eq (Category.id_comp g)) (hComp₂_id_left_heq η)
  comp_left_id {u a} hu h := by
    obtain ⟨z, rfl⟩ : ∃ z : B, u = ⟨z, z, 𝟙 z, 𝟙 z, 𝟙 (𝟙 z)⟩ :=
      ⟨u.dom₀, hu.symm.trans (TwoCellSigma.idZero_def u.dom₀)⟩
    rcases a with ⟨x, y, f, g, η⟩
    cases TwoCellSigma.idZero_inj h
    exact TwoCellSigma.ext_heq rfl rfl (heq_of_eq (Category.comp_id f))
      (heq_of_eq (Category.comp_id g)) (hComp₂_id_right_heq η)
  comp_assoc' {a b c} hab hbc _ _ := by
    rcases a with ⟨y', z, h₁, h₂, κ⟩
    rcases b with ⟨x', y, g₁, g₂, θ⟩
    rcases c with ⟨w, x, f₁, f₂, η⟩
    cases TwoCellSigma.idZero_inj hab
    cases TwoCellSigma.idZero_inj hbc
    exact TwoCellSigma.ext_heq rfl rfl (heq_of_eq (Category.assoc f₁ g₁ h₁))
      (heq_of_eq (Category.assoc f₂ g₂ h₂)) (hComp₂_assoc_heq η θ κ)

/-- Eta-expansion of `StreetOneCat.ofStrictBicatLow` exposing its `src` and `tgt` fields. -/
public lemma ofStrictBicatLow_def (B : Type u) [Bicategory.{u, u} B] [Bicategory.Strict B] :
    ofStrictBicatLow B =
      { src := fun α ↦ TwoCellSigma.idZero α.dom₀,
        tgt := fun α ↦ TwoCellSigma.idZero α.cod₀,
        comp := (ofStrictBicatLow B).comp,
        src_src := (ofStrictBicatLow B).src_src, tgt_src := (ofStrictBicatLow B).tgt_src,
        tgt_tgt := (ofStrictBicatLow B).tgt_tgt, src_tgt := (ofStrictBicatLow B).src_tgt,
        src_comp := (ofStrictBicatLow B).src_comp, tgt_comp_eq := (ofStrictBicatLow B).tgt_comp_eq,
        comp_right_id := (ofStrictBicatLow B).comp_right_id,
        comp_left_id := (ofStrictBicatLow B).comp_left_id,
        comp_assoc' := (ofStrictBicatLow B).comp_assoc' } := rfl

/-- Source map of `StreetOneCat.ofStrictBicatLow B`. -/
@[simp, grind =]
public lemma ofStrictBicatLow_src {B : Type u} [Bicategory.{u, u} B] [Bicategory.Strict B]
    (α : TwoCellSigma B) :
    (ofStrictBicatLow B).src α = TwoCellSigma.idZero α.dom₀ := rfl

/-- Target map of `StreetOneCat.ofStrictBicatLow B`. -/
@[simp, grind =]
public lemma ofStrictBicatLow_tgt {B : Type u} [Bicategory.{u, u} B] [Bicategory.Strict B]
    (α : TwoCellSigma B) :
    (ofStrictBicatLow B).tgt α = TwoCellSigma.idZero α.cod₀ := rfl

/-- Horizontal composition in `StreetOneCat.ofStrictBicatLow B` on $2$-cells with matching
intermediate $0$-cell `y`. -/
@[simp]
public lemma ofStrictBicatLow_comp_same {B : Type u} [Bicategory.{u, u} B] [Bicategory.Strict B]
    {x y z : B} {f₁ f₂ : x ⟶ y} {g₁ g₂ : y ⟶ z} (η : f₁ ⟶ f₂) (θ : g₁ ⟶ g₂)
    (h : (ofStrictBicatLow B).src ⟨y, z, g₁, g₂, θ⟩ =
      (ofStrictBicatLow B).tgt ⟨x, y, f₁, f₂, η⟩) :
    (ofStrictBicatLow B).comp ⟨y, z, g₁, g₂, θ⟩ ⟨x, y, f₁, f₂, η⟩ h =
      ⟨x, z, f₁ ≫ g₁, f₂ ≫ g₂, TwoCellSigma.hComp₂ η θ⟩ := rfl

/-- Horizontal composition in `StreetOneCat.ofStrictBicatLow B` sends composable degenerate
$1$-cells `idOne g` and `idOne f` to `idOne (f ≫ g)`. -/
@[simp]
public lemma ofStrictBicatLow_comp_idOne {B : Type u} [Bicategory.{u, u} B] [Bicategory.Strict B]
    {x y z : B} (f : x ⟶ y) (g : y ⟶ z)
    (h : (ofStrictBicatLow B).src (TwoCellSigma.idOne g) =
      (ofStrictBicatLow B).tgt (TwoCellSigma.idOne f)) :
    (ofStrictBicatLow B).comp (TwoCellSigma.idOne g) (TwoCellSigma.idOne f) h =
      TwoCellSigma.idOne (f ≫ g) := by
  have h₀ : (ofStrictBicatLow B).src ⟨y, z, g, g, 𝟙 g⟩ =
      (ofStrictBicatLow B).tgt ⟨x, y, f, f, 𝟙 f⟩ := by
    simp only [ofStrictBicatLow_src, ofStrictBicatLow_tgt]
  have hcomp :
      (ofStrictBicatLow B).comp ⟨y, z, g, g, 𝟙 g⟩ ⟨x, y, f, f, 𝟙 f⟩ h₀ =
        ⟨x, z, f ≫ g, f ≫ g, 𝟙 (f ≫ g)⟩ := by
    rw [ofStrictBicatLow_comp_same, TwoCellSigma.hComp₂_id]
  exact ((ofStrictBicatLow B).comp_congr_cells (TwoCellSigma.idOne_def g)
    (TwoCellSigma.idOne_def f) h h₀).trans (hcomp.trans (TwoCellSigma.idOne_def (f ≫ g)).symm)

/-- A total $2$-cell in `TwoCellSigma B` is a $0$-cell of `StreetOneCat.ofStrictBicatLow B` if and
only if it has the form `TwoCellSigma.idZero X` for a $0$-cell `X : B`. -/
public lemma isZeroCell_ofStrictBicatLow_iff {B : Type u} [Bicategory.{u, u} B]
    [Bicategory.Strict B] (α : TwoCellSigma B) :
    (ofStrictBicatLow B).IsZeroCell α ↔ ∃ X : B, α = TwoCellSigma.idZero X := by
  rw [isZeroCell_iff, ofStrictBicatLow_src]
  exact ⟨fun h ↦ ⟨α.dom₀, h.symm⟩, fun ⟨X, hX⟩ ↦ by rw [hX, TwoCellSigma.idZero_dom₀]⟩

/-- Vertical (level-$1$) single-sorted $1$-category structure on `TwoCellSigma B` for a small
bicategory `B`, with boundaries `TwoCellSigma.idOne α.dom₁` and `TwoCellSigma.idOne α.cod₁` and
functional-order vertical composition in the hom-categories of `B`. -/
@[expose] public def ofStrictBicatHigh (B : Type u) [Bicategory.{u, u} B] :
    StreetOneCat (TwoCellSigma B) where
  src α := TwoCellSigma.idOne α.dom₁
  tgt α := TwoCellSigma.idOne α.cod₁
  comp
    | ⟨x₁, y₁, g₁, h₁, θ⟩, ⟨x₂, y₂, f₂, g₂, η⟩, h =>
      have hx : x₁ = x₂ := congrArg TwoCellSigma.dom₀ h
      have hy : y₁ = y₂ := congrArg TwoCellSigma.cod₀ h
      by
        subst hx hy
        cases TwoCellSigma.idOne_inj h
        exact ⟨x₁, y₁, f₂, h₁, η ≫ θ⟩
  src_src _ := rfl
  tgt_src _ := rfl
  tgt_tgt _ := rfl
  src_tgt _ := rfl
  src_comp {a b} h := by
    rcases a with ⟨x₁, y₁, g₁, h₁, θ⟩; rcases b with ⟨x₂, y₂, f₂, g₂, η⟩
    have hx : x₁ = x₂ := congrArg TwoCellSigma.dom₀ h
    have hy : y₁ = y₂ := congrArg TwoCellSigma.cod₀ h
    subst hx hy; cases TwoCellSigma.idOne_inj h; rfl
  tgt_comp_eq {a b} h := by
    rcases a with ⟨x₁, y₁, g₁, h₁, θ⟩; rcases b with ⟨x₂, y₂, f₂, g₂, η⟩
    have hx : x₁ = x₂ := congrArg TwoCellSigma.dom₀ h
    have hy : y₁ = y₂ := congrArg TwoCellSigma.cod₀ h
    subst hx hy; cases TwoCellSigma.idOne_inj h; rfl
  comp_right_id {a v} hv h := by
    obtain ⟨vx, vy, vf, rfl⟩ : ∃ (vx vy : B) (vf : vx ⟶ vy), v = ⟨vx, vy, vf, vf, 𝟙 vf⟩ :=
      ⟨v.dom₀, v.cod₀, v.cod₁, hv.symm.trans (TwoCellSigma.idOne_def v.cod₁)⟩
    rcases a with ⟨x, y, f, g, η⟩
    have hx : x = vx := congrArg TwoCellSigma.dom₀ h
    have hy : y = vy := congrArg TwoCellSigma.cod₀ h
    subst hx hy; cases TwoCellSigma.idOne_inj h
    simp only [Category.id_comp]
  comp_left_id {u a} hu h := by
    obtain ⟨ux, uy, uf, rfl⟩ : ∃ (ux uy : B) (uf : ux ⟶ uy), u = ⟨ux, uy, uf, uf, 𝟙 uf⟩ :=
      ⟨u.dom₀, u.cod₀, u.dom₁, hu.symm.trans (TwoCellSigma.idOne_def u.dom₁)⟩
    rcases a with ⟨x, y, f, g, η⟩
    have hx : ux = x := congrArg TwoCellSigma.dom₀ h
    have hy : uy = y := congrArg TwoCellSigma.cod₀ h
    subst hx hy; cases TwoCellSigma.idOne_inj h
    simp only [Category.comp_id]
  comp_assoc' {a b c} hab hbc _ _ := by
    rcases a with ⟨x₁, y₁, f₃, f₄, κ⟩
    rcases b with ⟨x₂, y₂, f₂, g₃, θ⟩
    rcases c with ⟨x₃, y₃, f₁, g₂, η⟩
    have hx₁ : x₁ = x₂ := congrArg TwoCellSigma.dom₀ hab
    have hy₁ : y₁ = y₂ := congrArg TwoCellSigma.cod₀ hab
    have hx₂ : x₂ = x₃ := congrArg TwoCellSigma.dom₀ hbc
    have hy₂ : y₂ = y₃ := congrArg TwoCellSigma.cod₀ hbc
    subst hx₁ hy₁ hx₂ hy₂
    cases TwoCellSigma.idOne_inj hab
    cases TwoCellSigma.idOne_inj hbc
    simp only [Category.assoc]

/-- Eta-expansion of `StreetOneCat.ofStrictBicatHigh` exposing its `src` and `tgt` fields. -/
public lemma ofStrictBicatHigh_def (B : Type u) [Bicategory.{u, u} B] :
    ofStrictBicatHigh B =
      { src := fun α ↦ TwoCellSigma.idOne α.dom₁,
        tgt := fun α ↦ TwoCellSigma.idOne α.cod₁,
        comp := (ofStrictBicatHigh B).comp,
        src_src := (ofStrictBicatHigh B).src_src, tgt_src := (ofStrictBicatHigh B).tgt_src,
        tgt_tgt := (ofStrictBicatHigh B).tgt_tgt, src_tgt := (ofStrictBicatHigh B).src_tgt,
        src_comp := (ofStrictBicatHigh B).src_comp,
        tgt_comp_eq := (ofStrictBicatHigh B).tgt_comp_eq,
        comp_right_id := (ofStrictBicatHigh B).comp_right_id,
        comp_left_id := (ofStrictBicatHigh B).comp_left_id,
        comp_assoc' := (ofStrictBicatHigh B).comp_assoc' } := rfl

/-- Source map of `StreetOneCat.ofStrictBicatHigh B`. -/
@[simp, grind =]
public lemma ofStrictBicatHigh_src {B : Type u} [Bicategory.{u, u} B] (α : TwoCellSigma B) :
    (ofStrictBicatHigh B).src α = TwoCellSigma.idOne α.dom₁ := rfl

/-- Target map of `StreetOneCat.ofStrictBicatHigh B`. -/
@[simp, grind =]
public lemma ofStrictBicatHigh_tgt {B : Type u} [Bicategory.{u, u} B] (α : TwoCellSigma B) :
    (ofStrictBicatHigh B).tgt α = TwoCellSigma.idOne α.cod₁ := rfl

/-- Vertical composition in `StreetOneCat.ofStrictBicatHigh B` on $2$-cells with matching
$0$-cells and intermediate $1$-cell `g`. -/
@[simp]
public lemma ofStrictBicatHigh_comp_same {B : Type u} [Bicategory.{u, u} B]
    {x y : B} {f g k : x ⟶ y} (η : f ⟶ g) (θ : g ⟶ k)
    (h : (ofStrictBicatHigh B).src ⟨x, y, g, k, θ⟩ =
      (ofStrictBicatHigh B).tgt ⟨x, y, f, g, η⟩) :
    (ofStrictBicatHigh B).comp ⟨x, y, g, k, θ⟩ ⟨x, y, f, g, η⟩ h =
      ⟨x, y, f, k, η ≫ θ⟩ := rfl

/-- A total $2$-cell in `TwoCellSigma B` is a $0$-cell of `StreetOneCat.ofStrictBicatHigh B`
(that is, a $1$-cell in the single-sorted $2$-category presentation) if and only if it has the form
`TwoCellSigma.idOne f` for a $1$-morphism `f : X ⟶ Y` in `B`. -/
public lemma isZeroCell_ofStrictBicatHigh_iff {B : Type u} [Bicategory.{u, u} B]
    (α : TwoCellSigma B) :
    (ofStrictBicatHigh B).IsZeroCell α ↔
      ∃ (X Y : B) (f : X ⟶ Y), α = TwoCellSigma.idOne f := by
  rw [isZeroCell_iff, ofStrictBicatHigh_src]
  refine ⟨fun h ↦ ⟨α.dom₀, α.cod₀, α.dom₁, h.symm⟩, ?_⟩
  rintro ⟨_, _, _, rfl⟩
  rfl

end StreetOneCat

/-- For any small strict bicategory `B`, the horizontal and vertical single-sorted $1$-category
structures `(StreetOneCat.ofStrictBicatLow B, StreetOneCat.ofStrictBicatHigh B)` on
`TwoCellSigma B` form a single-sorted strict $2$-category in Street's sense. -/
public theorem isStreetTwoCat_ofStrictBicat (B : Type u) [Bicategory.{u, u} B]
    [Bicategory.Strict B] :
    IsStreetTwoCat (StreetOneCat.ofStrictBicatLow B) (StreetOneCat.ofStrictBicatHigh B) := by
  rw [isStreetTwoCat_iff_minimal]
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · rintro ⟨y', z, g₁, g₂, θ⟩ ⟨x, y, f₁, f₂, η⟩ h
    cases TwoCellSigma.idZero_inj h
    have h' : (StreetOneCat.ofStrictBicatLow B).src
        ((StreetOneCat.ofStrictBicatHigh B).src ⟨y', z, g₁, g₂, θ⟩) =
      (StreetOneCat.ofStrictBicatLow B).tgt
        ((StreetOneCat.ofStrictBicatHigh B).src ⟨x, y', f₁, f₂, η⟩) := by
      simp only [StreetOneCat.ofStrictBicatHigh_src, StreetOneCat.ofStrictBicatLow_src,
        StreetOneCat.ofStrictBicatLow_tgt, TwoCellSigma.idOne_dom₀, TwoCellSigma.idOne_cod₀]
    refine ⟨h', ?_⟩
    simp only [StreetOneCat.ofStrictBicatLow_comp_same, StreetOneCat.ofStrictBicatHigh_src,
      StreetOneCat.ofStrictBicatLow_comp_idOne]
  · rintro ⟨y', z, g₁, g₂, θ⟩ ⟨x, y, f₁, f₂, η⟩ h
    cases TwoCellSigma.idZero_inj h
    have h' : (StreetOneCat.ofStrictBicatLow B).src
        ((StreetOneCat.ofStrictBicatHigh B).tgt ⟨y', z, g₁, g₂, θ⟩) =
      (StreetOneCat.ofStrictBicatLow B).tgt
        ((StreetOneCat.ofStrictBicatHigh B).tgt ⟨x, y', f₁, f₂, η⟩) := by
      simp only [StreetOneCat.ofStrictBicatHigh_tgt, StreetOneCat.ofStrictBicatLow_src,
        StreetOneCat.ofStrictBicatLow_tgt, TwoCellSigma.idOne_dom₀, TwoCellSigma.idOne_cod₀]
    refine ⟨h', ?_⟩
    simp only [StreetOneCat.ofStrictBicatLow_comp_same, StreetOneCat.ofStrictBicatHigh_tgt,
      StreetOneCat.ofStrictBicatLow_comp_idOne]
  · rintro ⟨y₁, z₁, g₂, g₃, θ₂⟩ ⟨y₂, z₂, g₁, g₂', θ₁⟩ ⟨x₁, y₃, f₂, f₃, η₂⟩
      ⟨x₂, y₄, f₁, f₂', η₁⟩ hab hcd hac
    have hy₁ : y₁ = y₂ := congrArg TwoCellSigma.dom₀ hab
    have hz₁ : z₁ = z₂ := congrArg TwoCellSigma.cod₀ hab
    have hx₁ : x₁ = x₂ := congrArg TwoCellSigma.dom₀ hcd
    have hy₃ : y₃ = y₄ := congrArg TwoCellSigma.cod₀ hcd
    have hyc : y₁ = y₃ := TwoCellSigma.idZero_inj hac
    subst hy₁ hz₁ hx₁ hy₃ hyc
    cases TwoCellSigma.idOne_inj hab
    cases TwoCellSigma.idOne_inj hcd
    have hbd : (StreetOneCat.ofStrictBicatLow B).src ⟨y₁, z₁, g₁, g₂, θ₁⟩ =
        (StreetOneCat.ofStrictBicatLow B).tgt ⟨x₁, y₁, f₁, f₂, η₁⟩ := by
      simp only [StreetOneCat.ofStrictBicatLow_src, StreetOneCat.ofStrictBicatLow_tgt]
    have ho₀ : (StreetOneCat.ofStrictBicatLow B).src
        ((StreetOneCat.ofStrictBicatHigh B).comp ⟨y₁, z₁, g₂, g₃, θ₂⟩ ⟨y₁, z₁, g₁, g₂, θ₁⟩ hab) =
      (StreetOneCat.ofStrictBicatLow B).tgt
        ((StreetOneCat.ofStrictBicatHigh B).comp ⟨x₁, y₁, f₂, f₃, η₂⟩ ⟨x₁, y₁, f₁, f₂, η₁⟩ hcd) :=
      by simp only [StreetOneCat.ofStrictBicatHigh_comp_same, StreetOneCat.ofStrictBicatLow_src,
        StreetOneCat.ofStrictBicatLow_tgt]
    have ho₁ : (StreetOneCat.ofStrictBicatHigh B).src
        ((StreetOneCat.ofStrictBicatLow B).comp ⟨y₁, z₁, g₂, g₃, θ₂⟩ ⟨x₁, y₁, f₂, f₃, η₂⟩ hac) =
      (StreetOneCat.ofStrictBicatHigh B).tgt
        ((StreetOneCat.ofStrictBicatLow B).comp ⟨y₁, z₁, g₁, g₂, θ₁⟩ ⟨x₁, y₁, f₁, f₂, η₁⟩ hbd) :=
      by simp only [StreetOneCat.ofStrictBicatLow_comp_same, StreetOneCat.ofStrictBicatHigh_src,
        StreetOneCat.ofStrictBicatHigh_tgt]
    refine ⟨hbd, ho₀, ho₁, ?_⟩
    simp only [StreetOneCat.ofStrictBicatHigh_comp_same, StreetOneCat.ofStrictBicatLow_comp_same,
      TwoCellSigma.hComp₂_comp]

private lemma mapPseudofunctor_hComp₂_heq {B C : Type u} [Bicategory.{u, u} B]
    [Bicategory.{u, u} C] (F : StrictPseudofunctor B C)
    {x y z : B} {f₁ f₂ : x ⟶ y} {g₁ g₂ : y ⟶ z} (η : f₁ ⟶ f₂) (θ : g₁ ⟶ g₂) :
    HEq (F.map₂ (TwoCellSigma.hComp₂ η θ))
      (TwoCellSigma.hComp₂ (F.map₂ η) (F.map₂ θ)) := by
  simp only [TwoCellSigma.hComp₂_def, F.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right,
    StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  set m := Bicategory.whiskerLeft (F.map f₁) (F.map₂ θ) ≫
    Bicategory.whiskerRight (F.map₂ η) (F.map g₂)
  have hl :
      eqToHom (F.map_comp f₁ g₁) ≫
        Bicategory.whiskerLeft (F.map f₁) (F.map₂ θ) ≫
        Bicategory.whiskerRight (F.map₂ η) (F.map g₂) ≫
        eqToHom (F.map_comp f₂ g₂).symm =
      eqToHom (F.map_comp f₁ g₁) ≫ m ≫ eqToHom (F.map_comp f₂ g₂).symm := by
    simp only [m, Category.assoc]
  rw [hl]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- Every strict pseudofunctor `F : StrictPseudofunctor B C` between bundled small strict
bicategories induces a single-sorted $1$-functor at the horizontal level $0$ via
`TwoCellSigma.mapPseudofunctor F`. -/
public theorem isStreetOneFunctor_ofStrictBicatLow {B C : StrictBicat.{u}}
    (F : StrictPseudofunctor B C) :
    IsStreetOneFunctor (StreetOneCat.ofStrictBicatLow B)
      (StreetOneCat.ofStrictBicatLow C) (TwoCellSigma.mapPseudofunctor F) := by
  rw [isStreetOneFunctor_iff]
  refine ⟨fun α ↦ ?_, fun α ↦ ?_, ?_⟩
  · simp only [StreetOneCat.ofStrictBicatLow_src, TwoCellSigma.mapPseudofunctor_idZero,
      TwoCellSigma.mapPseudofunctor_dom₀]
  · simp only [StreetOneCat.ofStrictBicatLow_tgt, TwoCellSigma.mapPseudofunctor_idZero,
      TwoCellSigma.mapPseudofunctor_cod₀]
  · rintro ⟨y', z, g₁, g₂, θ⟩ ⟨x, y, f₁, f₂, η⟩ h
    cases TwoCellSigma.idZero_inj h
    have h' : (StreetOneCat.ofStrictBicatLow C).src
        (TwoCellSigma.mapPseudofunctor F ⟨y', z, g₁, g₂, θ⟩) =
      (StreetOneCat.ofStrictBicatLow C).tgt
        (TwoCellSigma.mapPseudofunctor F ⟨x, y', f₁, f₂, η⟩) := by
      simp only [StreetOneCat.ofStrictBicatLow_src, StreetOneCat.ofStrictBicatLow_tgt,
        TwoCellSigma.mapPseudofunctor_dom₀, TwoCellSigma.mapPseudofunctor_cod₀]
    refine ⟨h', ?_⟩
    simp only [StreetOneCat.ofStrictBicatLow_comp_same, TwoCellSigma.mapPseudofunctor_def,
      TwoCellSigma.mk_dom₀, TwoCellSigma.mk_cod₀, TwoCellSigma.mk_dom₁, TwoCellSigma.mk_cod₁]
    exact TwoCellSigma.ext_heq rfl rfl (heq_of_eq (F.map_comp f₁ g₁))
      (heq_of_eq (F.map_comp f₂ g₂)) (mapPseudofunctor_hComp₂_heq F η θ)

/-- Every strict pseudofunctor `F : StrictPseudofunctor B C` between bundled small strict
bicategories induces a single-sorted $1$-functor at the vertical level $1$ via
`TwoCellSigma.mapPseudofunctor F`. -/
public theorem isStreetOneFunctor_ofStrictBicatHigh {B C : StrictBicat.{u}}
    (F : StrictPseudofunctor B C) :
    IsStreetOneFunctor (StreetOneCat.ofStrictBicatHigh B)
      (StreetOneCat.ofStrictBicatHigh C) (TwoCellSigma.mapPseudofunctor F) := by
  rw [isStreetOneFunctor_iff]
  refine ⟨fun α ↦ ?_, fun α ↦ ?_, ?_⟩
  · rw [StreetOneCat.ofStrictBicatHigh_src, StreetOneCat.ofStrictBicatHigh_src,
      TwoCellSigma.mapPseudofunctor_idOne, TwoCellSigma.mapPseudofunctor_dom₁]
    rfl
  · rw [StreetOneCat.ofStrictBicatHigh_tgt, StreetOneCat.ofStrictBicatHigh_tgt,
      TwoCellSigma.mapPseudofunctor_idOne, TwoCellSigma.mapPseudofunctor_cod₁]
    rfl
  · rintro ⟨x₁, y₁, g₁, h₁, θ⟩ ⟨x₂, y₂, f₂, g₂, η⟩ h
    have hx : x₁ = x₂ := congrArg TwoCellSigma.dom₀ h
    have hy : y₁ = y₂ := congrArg TwoCellSigma.cod₀ h
    subst hx hy
    cases TwoCellSigma.idOne_inj h
    have h₀ : (StreetOneCat.ofStrictBicatHigh C).src
        ⟨F.obj x₁, F.obj y₁, F.map g₁, F.map h₁, F.map₂ θ⟩ =
      (StreetOneCat.ofStrictBicatHigh C).tgt
        ⟨F.obj x₁, F.obj y₁, F.map f₂, F.map g₁, F.map₂ η⟩ := by
      rw [StreetOneCat.ofStrictBicatHigh_src, StreetOneCat.ofStrictBicatHigh_tgt]
    have h' : (StreetOneCat.ofStrictBicatHigh C).src
        (TwoCellSigma.mapPseudofunctor F ⟨x₁, y₁, g₁, h₁, θ⟩) =
      (StreetOneCat.ofStrictBicatHigh C).tgt
        (TwoCellSigma.mapPseudofunctor F ⟨x₁, y₁, f₂, g₁, η⟩) := by
      rw [TwoCellSigma.mapPseudofunctor_def, TwoCellSigma.mapPseudofunctor_def]
      exact h₀
    refine ⟨h', ?_⟩
    rw [StreetOneCat.ofStrictBicatHigh_comp_same, TwoCellSigma.mapPseudofunctor_def,
      (StreetOneCat.ofStrictBicatHigh C).comp_congr_cells
        (TwoCellSigma.mapPseudofunctor_def F _) (TwoCellSigma.mapPseudofunctor_def F _) h' h₀,
      StreetOneCat.ofStrictBicatHigh_comp_same]
    simp only [TwoCellSigma.mk_dom₀, TwoCellSigma.mk_cod₀, TwoCellSigma.mk_dom₁,
      TwoCellSigma.mk_cod₁, F.map₂_comp]

section WalkingTwoGlobeExample

private inductive WalkingTwoGlobe : Type u | zero | one

private inductive GlobeHom₁ : WalkingTwoGlobe.{u} → WalkingTwoGlobe.{u} → Type u
  | idZero : GlobeHom₁ .zero .zero
  | idOne : GlobeHom₁ .one .one
  | bot : GlobeHom₁ .zero .one
  | top : GlobeHom₁ .zero .one

private inductive GlobeHom₂ :
    ∀ {a b : WalkingTwoGlobe.{u}}, GlobeHom₁ a b → GlobeHom₁ a b → Type u
  | refl {a b : WalkingTwoGlobe.{u}} (f : GlobeHom₁ a b) : GlobeHom₂ f f
  | step : GlobeHom₂ .bot .top

private lemma globeHom₂_eq {a b : WalkingTwoGlobe.{u}} {f g : GlobeHom₁ a b}
    (η θ : GlobeHom₂ f g) : η = θ := by
  rcases η with _ | _ <;> rcases θ with _ | _ <;> rfl

private def globeHom₁Id : (a : WalkingTwoGlobe.{u}) → GlobeHom₁ a a
  | .zero => .idZero
  | .one => .idOne

private def globeHom₁Comp :
    ∀ {a b c : WalkingTwoGlobe.{u}}, GlobeHom₁ a b → GlobeHom₁ b c → GlobeHom₁ a c
  | _, _, _, .idZero, g => g
  | _, _, _, .idOne, g => g
  | _, _, _, .bot, .idOne => .bot
  | _, _, _, .top, .idOne => .top

private lemma globeHom₁_id_comp {a b : WalkingTwoGlobe.{u}} (f : GlobeHom₁ a b) :
    globeHom₁Comp (globeHom₁Id a) f = f := by cases f <;> rfl

private lemma globeHom₁_comp_id {a b : WalkingTwoGlobe.{u}} (f : GlobeHom₁ a b) :
    globeHom₁Comp f (globeHom₁Id b) = f := by cases f <;> rfl

private lemma globeHom₁_assoc {a b c d : WalkingTwoGlobe.{u}}
    (f : GlobeHom₁ a b) (g : GlobeHom₁ b c) (h : GlobeHom₁ c d) :
    globeHom₁Comp (globeHom₁Comp f g) h = globeHom₁Comp f (globeHom₁Comp g h) := by
  cases f <;> cases g <;> cases h <;> rfl

private instance instCategoryGlobeHom₁ (a b : WalkingTwoGlobe.{u}) :
    Category.{u} (GlobeHom₁ a b) where
  Hom f g := GlobeHom₂ f g
  id f := .refl f
  comp
    | .refl _, η => η
    | η, .refl _ => η
  id_comp := by intros; exact globeHom₂_eq _ _
  comp_id := by intros; exact globeHom₂_eq _ _
  assoc := by intros; exact globeHom₂_eq _ _

private def globeWhiskerLeft {a b c : WalkingTwoGlobe.{u}} (f : GlobeHom₁ a b)
    {g₁ g₂ : GlobeHom₁ b c} (η : GlobeHom₂ g₁ g₂) :
    GlobeHom₂ (globeHom₁Comp f g₁) (globeHom₁Comp f g₂) :=
  match f, g₁, g₂, η with
  | .idZero, _, _, η => η
  | .idOne, _, _, η => η
  | .bot, _, _, .refl .idOne => .refl .bot
  | .top, _, _, .refl .idOne => .refl .top

private def globeWhiskerRight {a b c : WalkingTwoGlobe.{u}} {f₁ f₂ : GlobeHom₁ a b}
    (η : GlobeHom₂ f₁ f₂) (g : GlobeHom₁ b c) :
    GlobeHom₂ (globeHom₁Comp f₁ g) (globeHom₁Comp f₂ g) :=
  match f₁, f₂, η, g with
  | _, _, .refl _, _ => .refl _
  | _, _, .step, .idOne => .step

private instance instBicategoryWalkingTwoGlobe : Bicategory.{u, u} WalkingTwoGlobe.{u} where
  Hom x y := GlobeHom₁ x y
  id x := globeHom₁Id x
  comp f g := globeHom₁Comp f g
  homCategory x y := instCategoryGlobeHom₁ x y
  whiskerLeft f _ _ η := globeWhiskerLeft f η
  whiskerRight η g := globeWhiskerRight η g
  associator f g h := eqToIso (globeHom₁_assoc f g h)
  leftUnitor f := eqToIso (globeHom₁_id_comp f)
  rightUnitor f := eqToIso (globeHom₁_comp_id f)
  whiskerLeft_id := by intros; exact globeHom₂_eq _ _
  whiskerLeft_comp := by intros; exact globeHom₂_eq _ _
  id_whiskerLeft := by intros; exact globeHom₂_eq _ _
  comp_whiskerLeft := by intros; exact globeHom₂_eq _ _
  id_whiskerRight := by intros; exact globeHom₂_eq _ _
  comp_whiskerRight := by intros; exact globeHom₂_eq _ _
  whiskerRight_id := by intros; exact globeHom₂_eq _ _
  whiskerRight_comp := by intros; exact globeHom₂_eq _ _
  whisker_assoc := by intros; exact globeHom₂_eq _ _
  whisker_exchange := by intros; exact globeHom₂_eq _ _
  pentagon := by intros; exact globeHom₂_eq _ _
  triangle := by intros; exact globeHom₂_eq _ _

private instance instStrictWalkingTwoGlobe : Bicategory.Strict WalkingTwoGlobe.{u} where
  id_comp {a b} f := globeHom₁_id_comp (a := a) (b := b) f
  comp_id {a b} f := globeHom₁_comp_id (a := a) (b := b) f
  assoc {a b c d} f g h := globeHom₁_assoc (a := a) (b := b) (c := c) (d := d) f g h
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

private def collapseGlobeMap₁ : ∀ {a b : WalkingTwoGlobe.{u}}, GlobeHom₁ a b → GlobeHom₁ a b
  | _, _, .idZero => .idZero
  | _, _, .idOne => .idOne
  | _, _, .bot => .top
  | _, _, .top => .top

private def collapseGlobeMap₂ :
    ∀ {a b : WalkingTwoGlobe.{u}} {f g : GlobeHom₁ a b},
      GlobeHom₂ f g → GlobeHom₂ (collapseGlobeMap₁ f) (collapseGlobeMap₁ g)
  | _, _, _, _, .refl f => .refl (collapseGlobeMap₁ f)
  | _, _, _, _, .step => .refl .top

private noncomputable def collapseGlobePseudofunctor :
    StrictPseudofunctor WalkingTwoGlobe.{u} WalkingTwoGlobe.{u} :=
  StrictPseudofunctor.mk''
    { obj x := x
      map {a b} f := collapseGlobeMap₁ (a := a) (b := b) f
      map₂ {a b} {f g} η := collapseGlobeMap₂ (a := a) (b := b) (f := f) (g := g) η
      map₂_id := by intros; exact globeHom₂_eq _ _
      map₂_comp := by intros; exact globeHom₂_eq _ _
      map_id := by rintro (_ | _) <;> rfl
      map_comp {a b c} f g := by
        change collapseGlobeMap₁ (globeHom₁Comp f g) =
          globeHom₁Comp (collapseGlobeMap₁ f) (collapseGlobeMap₁ g)
        cases f <;> cases g <;> rfl
      map₂_whisker_left := by intros; exact globeHom₂_eq _ _
      map₂_whisker_right := by intros; exact globeHom₂_eq _ _ }

private lemma globeHom₁_bot_ne_top :
    (GlobeHom₁.bot : WalkingTwoGlobe.zero ⟶ WalkingTwoGlobe.one) ≠ GlobeHom₁.top :=
  fun h ↦ by cases h

/-- Existence of a small strict bicategory `B` with nontrivial $0$-cell and total $2$-cell
carriers whose horizontal and vertical single-sorted $1$-category structures
`(StreetOneCat.ofStrictBicatLow B, StreetOneCat.ofStrictBicatHigh B)` strictly separate
$0$-cells, non-$0$-cell $1$-cells, and non-$1$-cell $2$-cells while satisfying `IsStreetTwoCat`,
together with a non-identity, non-constant `StrictPseudofunctor B B` inducing $1$-functors at
both levels. -/
public lemma exists_nontrivial_strictBicatLevels :
    ∃ (B : StrictBicat.{u}) (_ : Nontrivial B) (_ : Nontrivial (TwoCellSigma B))
      (α₀ α₁ α₂ β₀ : TwoCellSigma B) (F : StrictPseudofunctor B B),
      (StreetOneCat.ofStrictBicatLow B).IsZeroCell α₀ ∧
      ¬ (StreetOneCat.ofStrictBicatLow B).IsZeroCell α₁ ∧
      (StreetOneCat.ofStrictBicatHigh B).IsZeroCell α₁ ∧
      ¬ (StreetOneCat.ofStrictBicatHigh B).IsZeroCell α₂ ∧
      IsStreetTwoCat (StreetOneCat.ofStrictBicatLow B) (StreetOneCat.ofStrictBicatHigh B) ∧
      TwoCellSigma.mapPseudofunctor F ≠ _root_.id ∧
      TwoCellSigma.mapPseudofunctor F α₀ ≠ TwoCellSigma.mapPseudofunctor F β₀ ∧
      IsStreetOneFunctor (StreetOneCat.ofStrictBicatLow B)
        (StreetOneCat.ofStrictBicatLow B) (TwoCellSigma.mapPseudofunctor F) ∧
      IsStreetOneFunctor (StreetOneCat.ofStrictBicatHigh B)
        (StreetOneCat.ofStrictBicatHigh B) (TwoCellSigma.mapPseudofunctor F) := by
  let B₀ : StrictBicat.{u} := ⟨WalkingTwoGlobe.{u}⟩
  have hNB : Nontrivial B₀ := ⟨.zero, .one, fun h ↦ by cases h⟩
  let bot₁ : (WalkingTwoGlobe.zero : B₀) ⟶ WalkingTwoGlobe.one := GlobeHom₁.bot
  let top₁ : (WalkingTwoGlobe.zero : B₀) ⟶ WalkingTwoGlobe.one := GlobeHom₁.top
  let step₂ : bot₁ ⟶ top₁ := GlobeHom₂.step
  refine ⟨B₀, hNB, @TwoCellSigma.instNontrivial _ _ hNB,
    TwoCellSigma.idZero (WalkingTwoGlobe.zero : B₀),
    TwoCellSigma.idOne bot₁,
    ⟨(WalkingTwoGlobe.zero : B₀), WalkingTwoGlobe.one, bot₁, top₁, step₂⟩,
    TwoCellSigma.idZero (WalkingTwoGlobe.one : B₀),
    collapseGlobePseudofunctor,
    ?_, ?_, ?_, ?_,
    isStreetTwoCat_ofStrictBicat B₀,
    ?_, ?_,
    isStreetOneFunctor_ofStrictBicatLow (B := B₀) (C := B₀) collapseGlobePseudofunctor,
    isStreetOneFunctor_ofStrictBicatHigh (B := B₀) (C := B₀) collapseGlobePseudofunctor⟩
  · rw [StreetOneCat.isZeroCell_ofStrictBicatLow_iff]
    exact ⟨WalkingTwoGlobe.zero, rfl⟩
  · rw [StreetOneCat.isZeroCell_iff, StreetOneCat.ofStrictBicatLow_src]
    intro h
    have hcod : WalkingTwoGlobe.zero = WalkingTwoGlobe.one := congrArg TwoCellSigma.cod₀ h
    cases hcod
  · rw [StreetOneCat.isZeroCell_ofStrictBicatHigh_iff]
    exact ⟨WalkingTwoGlobe.zero, WalkingTwoGlobe.one, bot₁, rfl⟩
  · rw [StreetOneCat.isZeroCell_iff, StreetOneCat.ofStrictBicatHigh_src]
    intro h
    have hcod₁ : bot₁ = top₁ :=
      eq_of_heq (TwoCellSigma.mk.inj ((TwoCellSigma.idOne_def bot₁).symm.trans h)).2.2.2.1
    exact globeHom₁_bot_ne_top hcod₁
  · intro h
    have hα₁ := congrFun h (TwoCellSigma.idOne bot₁)
    rw [TwoCellSigma.mapPseudofunctor_idOne] at hα₁
    change TwoCellSigma.idOne top₁ = TwoCellSigma.idOne bot₁ at hα₁
    exact globeHom₁_bot_ne_top (TwoCellSigma.idOne_inj hα₁).symm
  · rw [TwoCellSigma.mapPseudofunctor_idZero, TwoCellSigma.mapPseudofunctor_idZero]
    intro h
    have h01 : WalkingTwoGlobe.zero = WalkingTwoGlobe.one := TwoCellSigma.idZero_inj h
    cases h01

end WalkingTwoGlobeExample

end CategoryTheory

