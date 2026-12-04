module

public import PaperLib.AlgebraicTopology.SegalGammaSet.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Distributive.Monoidal
public import TauCeti.CategoryTheory.Category.Pointed.Closed
public import TauCeti.CategoryTheory.Category.Pointed.Limits
public import TauCeti.CategoryTheory.Category.Pointed.Smash.Iterated

import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases

/-!
# Pointed Wedge Sums, Smash-Power Splitting, and Distributivity Bridges

This module builds an explicit bridge between the `Sum`-quotient pointed wedge sum, categorical
binary coproducts in `Pointed`, left-adjoint smash distributivity, smash-power decomposition
along disjoint unions and `Fin` recursion, symmetric-group coordinate actions, diagonal maps
compatible with Segal's skeletal category $\Gamma^{\mathrm{op}}$, and concrete two- and
three-point witnesses.

## Main declarations

* `CategoryTheory.PointedSegalSmashInterop.pointedWedge`, `pointedWedgeIsColimit`,
  and `pointedWedgeIsoCoprod`: explicit `Sum`-quotient wedge sum of pointed types, its
  universal property, and identification with `Limits.coprod`.
* `CategoryTheory.PointedSegalSmashInterop.pointedWedgeSmashLeftIso`,
  `pointedWedgeSmashRightIso`, `pointedWedge_smashLeft_distributive`, and
  `pointedWedge_smashRight_distributive`: wedge-sum distributivity over the smash product via
  `Pointed.tensorHomEquiv` and exact compatibility with `CategoryTheory.leftDistrib` and
  `CategoryTheory.rightDistrib`.
* `CategoryTheory.PointedSegalSmashInterop.smashPowSumIso`, `smashPowEmptyIso`,
  `smashPowFinOneIso`, `smashPowSuccIso`, `smashPow_succ_smashEquiv_simp`, `smashPowPermIso`,
  and `smashPowPermHom`: splitting of smash powers along `Sum` and `Fin`, the covariant
  symmetric-group action on `Pointed.smashPow`, and block-permutation compatibility with
  `Pointed.smashPow.prodIso`.
* `CategoryTheory.PointedSegalSmashInterop.smashPowDiag` and
  `smashPow_segalGamma_diagonal_natural`: diagonal morphism into nonempty smash powers and its
  naturality with respect to `SegalGammaOp.toPointedFunctor` and
  `SegalGammaOp.isoOfNonzeroEquiv`.
* `CategoryTheory.PointedSegalSmashInterop.pointedBoolIsoUnit`, `pointedBoolSmashSelfIso`,
  `pointedBoolSmashPowIso`, `pointedBool_smashSquare_witness`, and
  `pointedFin3_smashSquare_perm_witness`: `S⁰` identifications and non-vacuity / sharpness
  witnesses for fat-wedge collapse, wedge separation, and non-trivial `Equiv.swap` actions.

All results are established using standard Lean axioms.
-/

public section

universe u v

namespace CategoryTheory.PointedSegalSmashInterop

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

section PointedWedge

private def pointedWedgeSetoid (X Y : Pointed.{u}) : Setoid (X ⊕ Y) where
  r p q :=
    p = q ∨ (p = .inl X.point ∨ p = .inr Y.point) ∧ (q = .inl X.point ∨ q = .inr Y.point)
  iseqv :=
    { refl _ := .inl rfl
      symm := by
        rintro p q (rfl | ⟨hp, hq⟩)
        exacts [.inl rfl, .inr ⟨hq, hp⟩]
      trans := by
        rintro p q r (rfl | ⟨hp, hq⟩) hqr
        · exact hqr
        rcases hqr with rfl | ⟨-, hr⟩
        exacts [.inr ⟨hp, hq⟩, .inr ⟨hp, hr⟩] }

/-- The pointed wedge sum $X \vee Y$ realized as the quotient of `X ⊕ Y` identifying the two
basepoints `.inl X.point` and `.inr Y.point`. -/
def pointedWedge (X Y : Pointed.{u}) : Pointed.{u} :=
  Pointed.of (Quotient.mk (pointedWedgeSetoid X Y) (.inl X.point))

namespace pointedWedge

variable {X Y Z W X' Y' : Pointed.{u}}

/-- Left summand inclusion $X \longrightarrow X \vee Y$ into the pointed wedge sum. -/
def inl : X ⟶ pointedWedge X Y where
  toFun x := Quotient.mk (pointedWedgeSetoid X Y) (.inl x)
  map_point := rfl

/-- Right summand inclusion $Y \longrightarrow X \vee Y$ into the pointed wedge sum. -/
def inr : Y ⟶ pointedWedge X Y where
  toFun y := Quotient.mk (pointedWedgeSetoid X Y) (.inr y)
  map_point := Quotient.sound (.inr ⟨.inr rfl, .inl rfl⟩)

private lemma point_def (X Y : Pointed.{u}) :
    (pointedWedge X Y).point = Quotient.mk (pointedWedgeSetoid X Y) (.inl X.point) :=
  rfl

@[simp]
theorem inl_point : (inl (X := X) (Y := Y)).toFun X.point = (pointedWedge X Y).point :=
  inl.map_point

@[simp]
theorem inr_point : (inr (X := X) (Y := Y)).toFun Y.point = (pointedWedge X Y).point :=
  inr.map_point

private lemma inl_eq_inl_iff {x x' : X} :
    (inl (X := X) (Y := Y)).toFun x = inl.toFun x' ↔ x = x' := by
  refine ⟨fun h ↦ ?_, congrArg inl.toFun⟩
  rcases Quotient.exact h with heq | ⟨hp, hq⟩
  · exact Sum.inl.inj heq
  · have hx : x = X.point := by rcases hp with hp | hp <;> cases hp; rfl
    have hx' : x' = X.point := by rcases hq with hq | hq <;> cases hq; rfl
    exact hx.trans hx'.symm

private lemma inr_eq_inr_iff {y y' : Y} :
    (inr (X := X) (Y := Y)).toFun y = inr.toFun y' ↔ y = y' := by
  refine ⟨fun h ↦ ?_, congrArg inr.toFun⟩
  rcases Quotient.exact h with heq | ⟨hp, hq⟩
  · exact Sum.inr.inj heq
  · have hy : y = Y.point := by rcases hp with hp | hp <;> cases hp; rfl
    have hy' : y' = Y.point := by rcases hq with hq | hq <;> cases hq; rfl
    exact hy.trans hy'.symm

/-- The left wedge inclusion is injective on underlying types. -/
theorem inl_injective : Function.Injective (inl (X := X) (Y := Y)).toFun :=
  fun _ _ h ↦ inl_eq_inl_iff.1 h

/-- The right wedge inclusion is injective on underlying types. -/
theorem inr_injective : Function.Injective (inr (X := X) (Y := Y)).toFun :=
  fun _ _ h ↦ inr_eq_inr_iff.1 h

@[simp]
theorem inl_eq_point_iff (x : X) :
    (inl (X := X) (Y := Y)).toFun x = (pointedWedge X Y).point ↔ x = X.point := by
  rw [← inl_point (X := X) (Y := Y), inl_eq_inl_iff]

@[simp]
theorem inr_eq_point_iff (y : Y) :
    (inr (X := X) (Y := Y)).toFun y = (pointedWedge X Y).point ↔ y = Y.point := by
  rw [← inr_point (X := X) (Y := Y), inr_eq_inr_iff]

/-- Away from the basepoints, the images of the left and right inclusions are disjoint. -/
@[simp]
theorem inl_ne_inr {x : X} {y : Y} (hx : x ≠ X.point) (hy : y ≠ Y.point) :
    (inl (X := X) (Y := Y)).toFun x ≠ inr.toFun y := by
  intro h
  rcases Quotient.exact h with heq | ⟨hp, hq⟩
  · cases heq
  · rcases hp with hp | hp
    · exact hx (Sum.inl.inj hp)
    · rcases hq with hq | hq
      · cases hq
      · exact hy (Sum.inr.inj hq)

/-- Induction principle for the pointed wedge sum: it suffices to check `inl` and `inr`. -/
theorem ind {motive : pointedWedge X Y → Prop}
    (hl : ∀ x : X, motive (inl.toFun x)) (hr : ∀ y : Y, motive (inr.toFun y))
    (w : pointedWedge X Y) : motive w := by
  refine Quotient.ind (fun p ↦ ?_) w
  rcases p with x | y
  · exact hl x
  · exact hr y

/-- Universal map out of `pointedWedge X Y` induced by pointed maps `f : X ⟶ Z` and
`g : Y ⟶ Z`. -/
def desc (f : X ⟶ Z) (g : Y ⟶ Z) : pointedWedge X Y ⟶ Z where
  toFun := Quotient.lift (Sum.elim f.toFun g.toFun) <| by
    have hb : ∀ p : X ⊕ Y, p = .inl X.point ∨ p = .inr Y.point →
        Sum.elim f.toFun g.toFun p = Z.point := by
      rintro (x | y) (h | h)
      · rw [Sum.inl.inj h]; exact f.map_point
      · cases h
      · cases h
      · rw [Sum.inr.inj h]; exact g.map_point
    rintro p q (rfl | ⟨hp, hq⟩)
    · rfl
    · exact (hb p hp).trans (hb q hq).symm
  map_point := f.map_point

@[reassoc (attr := simp)]
theorem desc_inl (f : X ⟶ Z) (g : Y ⟶ Z) : inl ≫ desc f g = f := by
  apply Pointed.Hom.ext
  funext x
  simp only [Pointed.Hom.comp_toFun', Function.comp_apply]
  dsimp [desc, inl]

@[reassoc (attr := simp)]
theorem desc_inr (f : X ⟶ Z) (g : Y ⟶ Z) : inr ≫ desc f g = g := by
  apply Pointed.Hom.ext
  funext y
  simp only [Pointed.Hom.comp_toFun', Function.comp_apply]
  dsimp [desc, inr]

@[simp]
theorem desc_inl_apply (f : X ⟶ Z) (g : Y ⟶ Z) (x : X) :
    (desc f g).toFun (inl.toFun x) = f.toFun x := by
  dsimp [desc, inl]

@[simp]
theorem desc_inr_apply (f : X ⟶ Z) (g : Y ⟶ Z) (y : Y) :
    (desc f g).toFun (inr.toFun y) = g.toFun y := by
  dsimp [desc, inr]

/-- Extensionality for morphisms out of the pointed wedge sum. -/
@[ext]
theorem hom_ext {f g : pointedWedge X Y ⟶ Z}
    (hl : inl ≫ f = inl ≫ g) (hr : inr ≫ f = inr ≫ g) : f = g := by
  refine Pointed.Hom.ext (funext (ind ?_ ?_))
  · exact fun x ↦ congrFun (congrArg Pointed.Hom.toFun hl) x
  · exact fun y ↦ congrFun (congrArg Pointed.Hom.toFun hr) y

/-- Pointwise extensionality for morphisms out of the pointed wedge sum. -/
theorem hom_ext_apply {f g : pointedWedge X Y ⟶ Z}
    (hl : ∀ x : X, f.toFun (inl.toFun x) = g.toFun (inl.toFun x))
    (hr : ∀ y : Y, f.toFun (inr.toFun y) = g.toFun (inr.toFun y)) : f = g :=
  hom_ext (Pointed.Hom.ext (funext hl)) (Pointed.Hom.ext (funext hr))

/-- Functorial action of `pointedWedge` on pairs of pointed morphisms. -/
def map (f : X ⟶ X') (g : Y ⟶ Y') : pointedWedge X Y ⟶ pointedWedge X' Y' :=
  desc (f ≫ inl) (g ≫ inr)

@[simp]
theorem map_inl_apply (f : X ⟶ X') (g : Y ⟶ Y') (x : X) :
    (map f g).toFun (inl.toFun x) = inl.toFun (f.toFun x) := by
  dsimp [map]
  rw [desc_inl_apply]
  rfl

@[simp]
theorem map_inr_apply (f : X ⟶ X') (g : Y ⟶ Y') (y : Y) :
    (map f g).toFun (inr.toFun y) = inr.toFun (g.toFun y) := by
  dsimp [map]
  rw [desc_inr_apply]
  rfl

@[simp]
theorem map_id (X Y : Pointed.{u}) : map (𝟙 X) (𝟙 Y) = 𝟙 (pointedWedge X Y) := by
  ext <;> simp [map]

/-- Functoriality of `pointedWedge.map` with respect to composition. -/
theorem map_comp (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ Z) (g' : Y' ⟶ W) :
    map (f ≫ f') (g ≫ g') = map f g ≫ map f' g' := by
  ext <;> simp [map]

end pointedWedge

/-- The `BinaryCofan` formed by `pointedWedge.inl` and `pointedWedge.inr` is a colimit cocone
in `Pointed`. -/
def pointedWedgeIsColimit (X Y : Pointed.{u}) :
    IsColimit (BinaryCofan.mk (pointedWedge.inl (X := X) (Y := Y)) pointedWedge.inr) :=
  BinaryCofan.IsColimit.mk _ (fun f g ↦ pointedWedge.desc f g)
    (fun _ _ ↦ pointedWedge.desc_inl _ _)
    (fun _ _ ↦ pointedWedge.desc_inr _ _)
    (fun _ _ _ hl hr ↦ pointedWedge.hom_ext (by simpa using hl) (by simpa using hr))

/-- Canonical isomorphism between the explicit `Sum`-quotient wedge sum `pointedWedge X Y` and
the categorical binary coproduct `X ⨿ Y` in `Pointed`. -/
noncomputable def pointedWedgeIsoCoprod (X Y : Pointed.{u}) : pointedWedge X Y ≅ X ⨿ Y :=
  IsColimit.coconePointUniqueUpToIso (t := BinaryCofan.mk coprod.inl coprod.inr)
    (pointedWedgeIsColimit X Y) (coprodIsCoprod X Y)

@[reassoc (attr := simp)]
theorem pointedWedgeIsoCoprod_inl_hom (X Y : Pointed.{u}) :
    pointedWedge.inl ≫ (pointedWedgeIsoCoprod X Y).hom = coprod.inl :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (pointedWedgeIsColimit X Y) (coprodIsCoprod X Y) ⟨WalkingPair.left⟩

@[reassoc (attr := simp)]
theorem pointedWedgeIsoCoprod_inr_hom (X Y : Pointed.{u}) :
    pointedWedge.inr ≫ (pointedWedgeIsoCoprod X Y).hom = coprod.inr :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (pointedWedgeIsColimit X Y) (coprodIsCoprod X Y) ⟨WalkingPair.right⟩

@[reassoc (attr := simp)]
theorem pointedWedgeIsoCoprod_inl_inv (X Y : Pointed.{u}) :
    coprod.inl ≫ (pointedWedgeIsoCoprod X Y).inv = pointedWedge.inl := by
  rw [Iso.comp_inv_eq, pointedWedgeIsoCoprod_inl_hom]

@[reassoc (attr := simp)]
theorem pointedWedgeIsoCoprod_inr_inv (X Y : Pointed.{u}) :
    coprod.inr ≫ (pointedWedgeIsoCoprod X Y).inv = pointedWedge.inr := by
  rw [Iso.comp_inv_eq, pointedWedgeIsoCoprod_inr_hom]

@[reassoc, simp]
theorem pointedWedgeIsoCoprod_hom_desc {X Y Z : Pointed.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (pointedWedgeIsoCoprod X Y).hom ≫ coprod.desc f g = pointedWedge.desc f g := by
  ext <;> simp

@[reassoc (attr := simp)]
theorem pointedWedgeIsoCoprod_inv_desc {X Y Z : Pointed.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (pointedWedgeIsoCoprod X Y).inv ≫ pointedWedge.desc f g = coprod.desc f g := by
  ext <;> simp

/-- Naturality of `pointedWedgeIsoCoprod` with respect to pairs of pointed maps. -/
theorem pointedWedgeIsoCoprod_naturality {X X' Y Y' : Pointed.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    pointedWedge.map f g ≫ (pointedWedgeIsoCoprod X' Y').hom =
      (pointedWedgeIsoCoprod X Y).hom ≫ coprod.map f g := by
  ext <;> simp [pointedWedge.map]

end PointedWedge

section Distributivity

variable {X Y Z W : Pointed.{u}}

private noncomputable def pointedWedgeSmashLeftInv (X Y Z : Pointed.{u}) :
    X ⊗ pointedWedge Y Z ⟶ pointedWedge (X ⊗ Y) (X ⊗ Z) :=
  (Pointed.tensorHomEquiv X (pointedWedge Y Z) (pointedWedge (X ⊗ Y) (X ⊗ Z))).symm
    (pointedWedge.desc
      (Z := (Pointed.ihom X).obj (pointedWedge (X ⊗ Y) (X ⊗ Z)))
      { toFun y :=
          { toFun x := pointedWedge.inl.toFun (Pointed.smash.mk x y)
            map_point :=
              (congrArg pointedWedge.inl.toFun (Pointed.smash.mk_point_left y)).trans
                pointedWedge.inl.map_point }
        map_point := Pointed.Hom.ext <| funext fun x ↦
          (congrArg pointedWedge.inl.toFun (Pointed.smash.mk_point_right x)).trans
            pointedWedge.inl.map_point }
      { toFun z :=
          { toFun x := pointedWedge.inr.toFun (Pointed.smash.mk x z)
            map_point :=
              (congrArg pointedWedge.inr.toFun (Pointed.smash.mk_point_left z)).trans
                pointedWedge.inr.map_point }
        map_point := Pointed.Hom.ext <| funext fun x ↦
          (congrArg pointedWedge.inr.toFun (Pointed.smash.mk_point_right x)).trans
            pointedWedge.inr.map_point })

private lemma pointedWedgeSmashLeftInv_mk_inl (X Y Z : Pointed.{u}) (x : X) (y : Y) :
    (pointedWedgeSmashLeftInv X Y Z).toFun (Pointed.smash.mk x (pointedWedge.inl.toFun y)) =
      pointedWedge.inl.toFun (Pointed.smash.mk x y) := by
  simp [pointedWedgeSmashLeftInv]

private lemma pointedWedgeSmashLeftInv_mk_inr (X Y Z : Pointed.{u}) (x : X) (z : Z) :
    (pointedWedgeSmashLeftInv X Y Z).toFun (Pointed.smash.mk x (pointedWedge.inr.toFun z)) =
      pointedWedge.inr.toFun (Pointed.smash.mk x z) := by
  simp [pointedWedgeSmashLeftInv]

/-- Explicit left distributivity isomorphism
$(X \wedge Y) \vee (X \wedge Z) \cong X \wedge (Y \vee Z)$
constructed via `pointedWedge.desc` and the closed adjunction `Pointed.tensorHomEquiv`. -/
noncomputable def pointedWedgeSmashLeftIso (X Y Z : Pointed.{u}) :
    pointedWedge (X ⊗ Y) (X ⊗ Z) ≅ X ⊗ pointedWedge Y Z where
  hom := pointedWedge.desc (X ◁ pointedWedge.inl) (X ◁ pointedWedge.inr)
  inv := pointedWedgeSmashLeftInv X Y Z
  hom_inv_id := by
    apply pointedWedge.hom_ext
    · ext x y
      simp [pointedWedgeSmashLeftInv_mk_inl]
    · ext x z
      simp [pointedWedgeSmashLeftInv_mk_inr]
  inv_hom_id := by
    ext x w
    induction w using pointedWedge.ind with
    | hl y => simp [pointedWedgeSmashLeftInv_mk_inl]
    | hr z => simp [pointedWedgeSmashLeftInv_mk_inr]

@[simp]
theorem pointedWedgeSmashLeftIso_hom_inl_mk (X Y Z : Pointed.{u}) (x : X) (y : Y) :
    (pointedWedgeSmashLeftIso X Y Z).hom.toFun (pointedWedge.inl.toFun (Pointed.smash.mk x y)) =
      Pointed.smash.mk x (pointedWedge.inl.toFun y) := by
  simp [pointedWedgeSmashLeftIso]

@[simp]
theorem pointedWedgeSmashLeftIso_hom_inr_mk (X Y Z : Pointed.{u}) (x : X) (z : Z) :
    (pointedWedgeSmashLeftIso X Y Z).hom.toFun (pointedWedge.inr.toFun (Pointed.smash.mk x z)) =
      Pointed.smash.mk x (pointedWedge.inr.toFun z) := by
  simp [pointedWedgeSmashLeftIso]

@[simp]
theorem pointedWedgeSmashLeftIso_inv_mk_inl (X Y Z : Pointed.{u}) (x : X) (y : Y) :
    (pointedWedgeSmashLeftIso X Y Z).inv.toFun (Pointed.smash.mk x (pointedWedge.inl.toFun y)) =
      pointedWedge.inl.toFun (Pointed.smash.mk x y) :=
  pointedWedgeSmashLeftInv_mk_inl X Y Z x y

@[simp]
theorem pointedWedgeSmashLeftIso_inv_mk_inr (X Y Z : Pointed.{u}) (x : X) (z : Z) :
    (pointedWedgeSmashLeftIso X Y Z).inv.toFun (Pointed.smash.mk x (pointedWedge.inr.toFun z)) =
      pointedWedge.inr.toFun (Pointed.smash.mk x z) :=
  pointedWedgeSmashLeftInv_mk_inr X Y Z x z

/-- Explicit right distributivity isomorphism
$(Y \wedge X) \vee (Z \wedge X) \cong (Y \vee Z) \wedge X$ obtained from
`pointedWedgeSmashLeftIso` and the symmetric braiding of `Pointed`. -/
noncomputable def pointedWedgeSmashRightIso (X Y Z : Pointed.{u}) :
    pointedWedge (Y ⊗ X) (Z ⊗ X) ≅ pointedWedge Y Z ⊗ X where
  hom := pointedWedge.desc (pointedWedge.inl ▷ X) (pointedWedge.inr ▷ X)
  inv := (β_ (pointedWedge Y Z) X).hom ≫
    (pointedWedgeSmashLeftIso X Y Z).inv ≫
    pointedWedge.map (β_ X Y).hom (β_ X Z).hom
  hom_inv_id := by
    apply pointedWedge.hom_ext
    · ext y x
      simp
    · ext z x
      simp
  inv_hom_id := by
    ext w x
    induction w using pointedWedge.ind with
    | hl y => simp
    | hr z => simp

@[simp]
theorem pointedWedgeSmashRightIso_hom_inl_mk (X Y Z : Pointed.{u}) (y : Y) (x : X) :
    (pointedWedgeSmashRightIso X Y Z).hom.toFun (pointedWedge.inl.toFun (Pointed.smash.mk y x)) =
      Pointed.smash.mk (pointedWedge.inl.toFun y) x := by
  simp [pointedWedgeSmashRightIso]

@[simp]
theorem pointedWedgeSmashRightIso_hom_inr_mk (X Y Z : Pointed.{u}) (z : Z) (x : X) :
    (pointedWedgeSmashRightIso X Y Z).hom.toFun (pointedWedge.inr.toFun (Pointed.smash.mk z x)) =
      Pointed.smash.mk (pointedWedge.inr.toFun z) x := by
  simp [pointedWedgeSmashRightIso]

@[simp]
theorem pointedWedgeSmashRightIso_inv_mk_inl (X Y Z : Pointed.{u}) (y : Y) (x : X) :
    (pointedWedgeSmashRightIso X Y Z).inv.toFun (Pointed.smash.mk (pointedWedge.inl.toFun y) x) =
      pointedWedge.inl.toFun (Pointed.smash.mk y x) := by
  simp [pointedWedgeSmashRightIso]

@[simp]
theorem pointedWedgeSmashRightIso_inv_mk_inr (X Y Z : Pointed.{u}) (z : Z) (x : X) :
    (pointedWedgeSmashRightIso X Y Z).inv.toFun (Pointed.smash.mk (pointedWedge.inr.toFun z) x) =
      pointedWedge.inr.toFun (Pointed.smash.mk z x) := by
  simp [pointedWedgeSmashRightIso]

/-- Left distributivity of categorical coproducts over the smash product in `Pointed`, derived from
`Pointed.monoidalClosed`, and its exact agreement with `pointedWedgeSmashLeftIso` across
`pointedWedgeIsoCoprod`, intertwining `coprod.inl`/`coprod.inr` and natural in all three
arguments. -/
theorem pointedWedge_smashLeft_distributive (X Y Z : Pointed.{u}) :
    (pointedWedgeSmashLeftIso X Y Z ≪≫ (tensorLeft X).mapIso (pointedWedgeIsoCoprod Y Z) =
      pointedWedgeIsoCoprod (X ⊗ Y) (X ⊗ Z) ≪≫ CategoryTheory.leftDistrib X Y Z) ∧
    (coprod.inl ≫ (CategoryTheory.leftDistrib X Y Z).hom = X ◁ coprod.inl ∧
      coprod.inr ≫ (CategoryTheory.leftDistrib X Y Z).hom = X ◁ coprod.inr) ∧
    (∀ {X' Y' Z' : Pointed.{u}} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z'),
      coprod.map (f ⊗ₘ g) (f ⊗ₘ h) ≫ (CategoryTheory.leftDistrib X' Y' Z').hom =
        (CategoryTheory.leftDistrib X Y Z).hom ≫ (f ⊗ₘ coprod.map g h)) := by
  refine ⟨?_, ⟨coprod_inl_leftDistrib_hom, coprod_inr_leftDistrib_hom⟩, ?_⟩
  · apply Iso.ext
    apply pointedWedge.hom_ext
    · simp [pointedWedgeSmashLeftIso, CategoryTheory.leftDistrib_hom,
        ← MonoidalCategory.whiskerLeft_comp]
    · simp [pointedWedgeSmashLeftIso, CategoryTheory.leftDistrib_hom,
        ← MonoidalCategory.whiskerLeft_comp]
  · intro X' Y' Z' f g h
    apply coprod.hom_ext
    · rw [coprod.inl_map_assoc, coprod_inl_leftDistrib_hom, coprod_inl_leftDistrib_hom_assoc,
        ← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
        MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.comp_id, Category.id_comp, coprod.inl_map]
    · rw [coprod.inr_map_assoc, coprod_inr_leftDistrib_hom, coprod_inr_leftDistrib_hom_assoc,
        ← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
        MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.comp_id, Category.id_comp, coprod.inr_map]

/-- Right distributivity of categorical coproducts over the smash product in `Pointed` (using
`CategoryTheory.rightDistrib` from `IsMonoidalDistrib Pointed.{u}` induced by
`Pointed.monoidalClosed` and `Pointed.symmetricCategory`), exact compatibility with
`pointedWedgeSmashRightIso` across `pointedWedgeIsoCoprod`, intertwining of
`coprod.inl`/`coprod.inr`, and naturality in all three arguments. -/
theorem pointedWedge_smashRight_distributive (X Y Z : Pointed.{u}) :
    (pointedWedgeSmashRightIso X Y Z ≪≫ (tensorRight X).mapIso (pointedWedgeIsoCoprod Y Z) =
      pointedWedgeIsoCoprod (Y ⊗ X) (Z ⊗ X) ≪≫ CategoryTheory.rightDistrib X Y Z) ∧
    (coprod.inl ≫ (CategoryTheory.rightDistrib X Y Z).hom = coprod.inl ▷ X ∧
      coprod.inr ≫ (CategoryTheory.rightDistrib X Y Z).hom = coprod.inr ▷ X) ∧
    (∀ {X' Y' Z' : Pointed.{u}} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z'),
      coprod.map (g ⊗ₘ f) (h ⊗ₘ f) ≫ (CategoryTheory.rightDistrib X' Y' Z').hom =
        (CategoryTheory.rightDistrib X Y Z).hom ≫ (coprod.map g h ⊗ₘ f)) := by
  refine ⟨?_, ⟨coprod_inl_rightDistrib_hom, coprod_inr_rightDistrib_hom⟩, ?_⟩
  · apply Iso.ext
    apply pointedWedge.hom_ext
    · simp [pointedWedgeSmashRightIso, ← MonoidalCategory.comp_whiskerRight]
    · simp [pointedWedgeSmashRightIso, ← MonoidalCategory.comp_whiskerRight]
  · intro X' Y' Z' f g h
    apply coprod.hom_ext
    · rw [coprod.inl_map_assoc, coprod_inl_rightDistrib_hom, coprod_inl_rightDistrib_hom_assoc,
        ← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id,
        MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.comp_id, Category.id_comp, coprod.inl_map]
    · rw [coprod.inr_map_assoc, coprod_inr_rightDistrib_hom, coprod_inr_rightDistrib_hom_assoc,
        ← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id,
        MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.comp_id, Category.id_comp, coprod.inr_map]

private lemma pointed_tensorLeft_preservesColimits (X : Pointed.{u}) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  (ihom.adjunction X).leftAdjoint_preservesColimits

/-- Left smashing `X ⊗ -` preserves the explicit pointed-wedge colimit cocone. -/
noncomputable def pointedWedgeTensorLeftIsColimit (X Y Z : Pointed.{u}) :
    IsColimit ((tensorLeft X).mapCocone
      (BinaryCofan.mk (pointedWedge.inl (X := Y) (Y := Z)) pointedWedge.inr)) :=
  have : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    pointed_tensorLeft_preservesColimits X
  isColimitOfPreserves (tensorLeft X) (pointedWedgeIsColimit Y Z)

/-- The categorical coproduct comparison morphism `coprodComparison (tensorRight X) Y Z` agrees
with `(pointedWedgeSmashRightIso X Y Z).hom` conjugated by `pointedWedgeIsoCoprod`. -/
theorem pointedWedge_coprodComparison_eq (X Y Z : Pointed.{u}) :
    coprodComparison (tensorRight X) Y Z =
      (pointedWedgeIsoCoprod (Y ⊗ X) (Z ⊗ X)).inv ≫
        (pointedWedgeSmashRightIso X Y Z).hom ≫
        ((pointedWedgeIsoCoprod Y Z).hom ▷ X) := by
  apply coprod.hom_ext
  · rw [inl_coprodComparison]
    simp [pointedWedgeSmashRightIso, ← MonoidalCategory.comp_whiskerRight]
  · rw [inr_coprodComparison]
    simp [pointedWedgeSmashRightIso, ← MonoidalCategory.comp_whiskerRight]

end Distributivity

section SmashPowerSplitting

variable {X Y : Pointed.{u}}

/-- Splitting isomorphism
$X^{\wedge \iota} \wedge X^{\wedge \kappa} \cong X^{\wedge (\iota \oplus \kappa)}$
between the smash product of smash powers and the smash power of a disjoint union. -/
noncomputable def smashPowSumIso (X : Pointed.{u}) (ι κ : Type v) :
    X.smashPow ι ⊗ X.smashPow κ ≅ X.smashPow (ι ⊕ κ) where
  hom := Pointed.smash.lift (Pointed.smashPow.append (X := X) (ι := ι) (κ := κ))
    Pointed.smashPow.append_point_left Pointed.smashPow.append_point_right
  inv := Pointed.smashPow.lift
    (fun h ↦ Pointed.smash.mk (Pointed.smashPow.mk (h ∘ Sum.inl))
      (Pointed.smashPow.mk (h ∘ Sum.inr)))
    (fun _ i hi ↦ by
      rcases i with i | i
      · exact Pointed.smash.mk_eq_point_iff.2 (.inl (Pointed.smashPow.mk_eq_point i hi))
      · exact Pointed.smash.mk_eq_point_iff.2 (.inr (Pointed.smashPow.mk_eq_point i hi)))
  hom_inv_id := by
    ext a b
    induction a using Pointed.smashPow.ind with
    | point =>
      rw [Pointed.smash.mk_point_left]
      exact (Pointed.Hom.map_point _).trans (Pointed.Hom.map_point _).symm
    | mk f =>
      induction b using Pointed.smashPow.ind with
      | point =>
        rw [Pointed.smash.mk_point_right]
        exact (Pointed.Hom.map_point _).trans (Pointed.Hom.map_point _).symm
      | mk g => simp [Function.comp_def]
  inv_hom_id := by
    ext h
    simp only [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.Hom.id_toFun', id_eq]
    rw [Pointed.smashPow.lift_mk, Pointed.smash.lift_mk, Pointed.smashPow.append_mk_mk]
    congr 1
    funext x
    rcases x with i | j <;> rfl

@[simp]
theorem smashPowSumIso_hom_mk (X : Pointed.{u}) {ι κ : Type v} (f : ι → X) (g : κ → X) :
    (smashPowSumIso X ι κ).hom.toFun
      (Pointed.smash.mk (Pointed.smashPow.mk f) (Pointed.smashPow.mk g)) =
      Pointed.smashPow.mk (Sum.elim f g) := by
  simp [smashPowSumIso]

@[simp]
theorem smashPowSumIso_inv_mk (X : Pointed.{u}) {ι κ : Type v} (h : ι ⊕ κ → X) :
    (smashPowSumIso X ι κ).inv.toFun (Pointed.smashPow.mk h) =
      Pointed.smash.mk (Pointed.smashPow.mk (h ∘ Sum.inl))
        (Pointed.smashPow.mk (h ∘ Sum.inr)) := by
  simp [smashPowSumIso]

/-- Naturality of `smashPowSumIso` in the pointed space `X`. -/
theorem smashPowSumIso_naturality {X Y : Pointed.{u}} (φ : X ⟶ Y) (ι κ : Type v) :
    (Pointed.smashPow.map ι φ ⊗ₘ Pointed.smashPow.map κ φ) ≫ (smashPowSumIso Y ι κ).hom =
      (smashPowSumIso X ι κ).hom ≫ Pointed.smashPow.map (ι ⊕ κ) φ := by
  ext a b
  induction a using Pointed.smashPow.ind with
  | point =>
    simp only [Pointed.Hom.comp_toFun', Function.comp_apply]
    rw [Pointed.smash.mk_point_left]
    exact (congrArg (smashPowSumIso Y ι κ).hom.toFun (Pointed.Hom.map_point _)).trans
      ((Pointed.Hom.map_point _).trans
        ((congrArg (Pointed.smashPow.map (ι ⊕ κ) φ).toFun (Pointed.Hom.map_point _)).trans
          (Pointed.Hom.map_point _)).symm)
  | mk f =>
    induction b using Pointed.smashPow.ind with
    | point =>
      simp only [Pointed.Hom.comp_toFun', Function.comp_apply]
      rw [Pointed.smash.mk_point_right]
      exact (congrArg (smashPowSumIso Y ι κ).hom.toFun (Pointed.Hom.map_point _)).trans
        ((Pointed.Hom.map_point _).trans
          ((congrArg (Pointed.smashPow.map (ι ⊕ κ) φ).toFun (Pointed.Hom.map_point _)).trans
            (Pointed.Hom.map_point _)).symm)
    | mk g => simp [Sum.comp_elim]

/-- Empty-index smash power isomorphism $X^{\wedge \iota} \cong S^0$ for `[IsEmpty ι]`. -/
noncomputable def smashPowEmptyIso (X : Pointed.{u}) (ι : Type v) [IsEmpty ι] :
    X.smashPow ι ≅ 𝟙_ Pointed.{max u v} where
  hom := Pointed.smashPow.lift (fun _ ↦ some PUnit.unit) (fun _ i _ ↦ isEmptyElim i)
  inv :=
    { toFun := fun o ↦ o.elim (X.smashPow ι).point fun _ ↦ Pointed.smashPow.mk isEmptyElim
      map_point := rfl }
  hom_inv_id := by
    ext f
    simp [Subsingleton.elim isEmptyElim f]
  inv_hom_id := by
    apply Pointed.Hom.ext
    funext o
    cases o with
    | none => exact Pointed.Hom.map_point _
    | some u₀ => simp

@[simp]
theorem smashPowEmptyIso_hom_mk (X : Pointed.{u}) (ι : Type v) [IsEmpty ι] (f : ι → X) :
    (smashPowEmptyIso X ι).hom.toFun (Pointed.smashPow.mk f) = some PUnit.unit :=
  Pointed.smashPow.lift_mk _ _ f

@[simp]
theorem smashPowEmptyIso_inv_some (X : Pointed.{u}) (ι : Type v) [IsEmpty ι]
    (u₀ : PUnit.{max u v + 1}) :
    (smashPowEmptyIso X ι).inv.toFun (some u₀) = Pointed.smashPow.mk isEmptyElim := by
  dsimp [smashPowEmptyIso]

/-- Unary smash power isomorphism $X^{\wedge \mathrm{Fin}\;1} \cong X$. -/
noncomputable def smashPowFinOneIso (X : Pointed.{u}) : X.smashPow (Fin 1) ≅ X where
  hom := Pointed.smashPow.lift (fun f ↦ f 0)
    (fun _ i hi ↦ by rw [Subsingleton.elim i 0] at hi; exact hi)
  inv :=
    { toFun := fun x ↦ Pointed.smashPow.mk (fun _ ↦ x)
      map_point := Pointed.smashPow.mk_eq_point 0 rfl }
  hom_inv_id := by
    ext f
    simp only [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.Hom.id_toFun', id_eq]
    rw [Pointed.smashPow.lift_mk]
    congr 1
    funext i
    rw [Subsingleton.elim i 0]
  inv_hom_id := by
    apply Pointed.Hom.ext
    funext x
    simp

@[simp]
theorem smashPowFinOneIso_hom_mk (X : Pointed.{u}) (f : Fin 1 → X) :
    (smashPowFinOneIso X).hom.toFun (Pointed.smashPow.mk f) = f 0 :=
  Pointed.smashPow.lift_mk _ _ f

@[simp]
theorem smashPowFinOneIso_inv_apply (X : Pointed.{u}) (x : X) :
    (smashPowFinOneIso X).inv.toFun x = Pointed.smashPow.mk (fun _ : Fin 1 ↦ x) := by
  dsimp [smashPowFinOneIso]

/-- Inductive splitting isomorphism
$X^{\wedge \mathrm{Fin}(n+1)} \cong X^{\wedge \mathrm{Fin}\;n} \wedge X$
separating the first `n` coordinates via `Fin.init` from the last coordinate `Fin.last n`. -/
noncomputable def smashPowSuccIso (X : Pointed.{u}) (n : ℕ) :
    X.smashPow (Fin (n + 1)) ≅ X.smashPow (Fin n) ⊗ X where
  hom := Pointed.smashPow.lift
    (fun f ↦ Pointed.smash.mk (Pointed.smashPow.mk (Fin.init f)) (f (Fin.last n)))
    (fun f i hi ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i hi
      · intro hlast
        exact Pointed.smash.mk_eq_point_iff.2 (.inr hlast)
      · intro hcast
        exact Pointed.smash.mk_eq_point_iff.2
          (.inl (Pointed.smashPow.mk_eq_point j (by simpa [Fin.init] using hcast))))
  inv := Pointed.smash.lift
    (fun a x ↦ (Pointed.smashPow.lift (fun g ↦ Pointed.smashPow.mk (Fin.snoc g x))
      (fun g i hi ↦ Pointed.smashPow.mk_eq_point i.castSucc
        (by simpa [Fin.snoc_castSucc] using hi))).toFun a)
    (fun _ ↦ Pointed.Hom.map_point _)
    (fun a ↦ by
      induction a using Pointed.smashPow.ind with
      | point => exact Pointed.Hom.map_point _
      | mk g =>
        rw [Pointed.smashPow.lift_mk]
        exact Pointed.smashPow.mk_eq_point (Fin.last n) (by simp))
  hom_inv_id := by
    ext f
    simp [Fin.snoc_init_self]
  inv_hom_id := by
    ext a x
    induction a using Pointed.smashPow.ind with
    | point =>
      rw [Pointed.smash.mk_point_left]
      exact (Pointed.Hom.map_point _).trans (Pointed.Hom.map_point _).symm
    | mk g => simp

@[simp]
theorem smashPow_succ_smashEquiv_simp (X : Pointed.{u}) (n : ℕ) (f : Fin (n + 1) → X) :
    (smashPowSuccIso X n).hom.toFun (Pointed.smashPow.mk f) =
      Pointed.smash.mk (Pointed.smashPow.mk (Fin.init f)) (f (Fin.last n)) :=
  Pointed.smashPow.lift_mk _ _ f

@[simp]
theorem smashPowSuccIso_inv_mk (X : Pointed.{u}) (n : ℕ) (g : Fin n → X) (x : X) :
    (smashPowSuccIso X n).inv.toFun (Pointed.smash.mk (Pointed.smashPow.mk g) x) =
      Pointed.smashPow.mk (Fin.snoc g x) := by
  simp [smashPowSuccIso]

/-- Coordinate-permutation automorphism of `X.smashPow ι` induced by `σ : Equiv.Perm ι`. -/
noncomputable def smashPowPermIso (X : Pointed.{u}) {ι : Type v} (σ : Equiv.Perm ι) :
    X.smashPow ι ≅ X.smashPow ι where
  hom := Pointed.smashPow.reindex X σ
  inv := Pointed.smashPow.reindex X σ.symm
  hom_inv_id := by
    rw [← Pointed.smashPow.reindex_trans, Equiv.self_trans_symm, Pointed.smashPow.reindex_refl]
  inv_hom_id := by
    rw [← Pointed.smashPow.reindex_trans, Equiv.symm_trans_self, Pointed.smashPow.reindex_refl]

@[simp]
theorem smashPowPermIso_hom (X : Pointed.{u}) {ι : Type v} (σ : Equiv.Perm ι) :
    (smashPowPermIso X σ).hom = Pointed.smashPow.reindex X σ := by
  dsimp [smashPowPermIso]

@[simp]
theorem smashPowPermIso_inv (X : Pointed.{u}) {ι : Type v} (σ : Equiv.Perm ι) :
    (smashPowPermIso X σ).inv = Pointed.smashPow.reindex X σ.symm := by
  dsimp [smashPowPermIso]

/-- Group homomorphism from `Equiv.Perm ι` to `CategoryTheory.Aut (X.smashPow ι)`.
Because `CategoryTheory.Aut` multiplies in `Function.comp` order
(`(x * y).asIso = y.asIso ≪≫ x.asIso`), the left permutation action `mk f ↦ mk (f ∘ σ.symm)` is
directly covariant. -/
noncomputable def smashPowPermHom (X : Pointed.{u}) (ι : Type v) :
    Equiv.Perm ι →* CategoryTheory.Aut (X.smashPow ι) where
  toFun σ := CategoryTheory.Aut.of (smashPowPermIso X (ι := ι) σ)
  map_one' := by
    ext f
    simp [Equiv.Perm.one_def]
  map_mul' σ τ := by
    ext f
    simp [Equiv.Perm.mul_def, Function.comp_assoc]

/-- Contravariant opposite variant into `(CategoryTheory.Aut (X.smashPow ι))ᵐᵒᵖ` using
right-action inversion `σ ↦ op (Aut.of (smashPowPermIso X σ⁻¹))`. -/
noncomputable def smashPowPermOpHom (X : Pointed.{u}) (ι : Type v) :
    Equiv.Perm ι →* (CategoryTheory.Aut (X.smashPow ι))ᵐᵒᵖ where
  toFun σ := MulOpposite.op (smashPowPermHom X ι σ⁻¹)
  map_one' := by simp
  map_mul' σ τ := by
    simp only [mul_inv_rev, map_mul, MulOpposite.op_mul]

/-- Naturality of `smashPowPermIso` with respect to pointed maps `φ : X ⟶ Y`. -/
theorem smashPowPermIso_naturality {X Y : Pointed.{u}} (φ : X ⟶ Y) {ι : Type v}
    (σ : Equiv.Perm ι) :
    Pointed.smashPow.map ι φ ≫ (smashPowPermIso Y σ).hom =
      (smashPowPermIso X σ).hom ≫ Pointed.smashPow.map ι φ :=
  Pointed.smashPow.map_reindex φ σ

/-- Block-permutation compatibility: permuting the outer index `ι` of `(X.smashPow κ).smashPow ι`
via `σ : Equiv.Perm ι` corresponds under `Pointed.smashPow.prodIso` to permuting `ι × κ` via
`Equiv.prodCongr σ (Equiv.refl κ)`. -/
theorem smashPowPermIso_prodIso_left (X : Pointed.{u}) {ι κ : Type v} (σ : Equiv.Perm ι) :
    (smashPowPermIso (X.smashPow κ) σ).hom ≫ (Pointed.smashPow.prodIso X ι κ).hom =
      (Pointed.smashPow.prodIso X ι κ).hom ≫
        (smashPowPermIso X (Equiv.prodCongr σ (Equiv.refl κ))).hom := by
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq]
  ext f
  simp only [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.smashPow.prodIso_inv_toFun,
    Pointed.smashPow.curry_mk, smashPowPermIso_hom, Pointed.smashPow.reindex_mk]
  rfl

/-- Within-block permutation compatibility: applying `smashPowPermIso X τ` coordinatewise on
`(X.smashPow κ).smashPow ι` corresponds under `Pointed.smashPow.prodIso` to permuting `ι × κ`
via `Equiv.prodCongr (Equiv.refl ι) τ`. -/
theorem smashPowPermIso_prodIso_right (X : Pointed.{u}) {ι κ : Type v} (τ : Equiv.Perm κ) :
    Pointed.smashPow.map ι (smashPowPermIso X τ).hom ≫ (Pointed.smashPow.prodIso X ι κ).hom =
      (Pointed.smashPow.prodIso X ι κ).hom ≫
        (smashPowPermIso X (Equiv.prodCongr (Equiv.refl ι) τ)).hom := by
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq]
  ext f
  simp only [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.smashPow.prodIso_inv_toFun,
    Pointed.smashPow.curry_mk, smashPowPermIso_hom, Pointed.smashPow.reindex_mk,
    Pointed.smashPow.map_mk]
  congr 1
  funext i
  simp [Function.comp_def]

/-- Commutativity of `smashPowSumIso` with respect to `Equiv.sumComm` and the symmetric
braiding on `Pointed`. -/
theorem smashPowSumIso_comm (X : Pointed.{u}) (ι κ : Type v) :
    (smashPowSumIso X ι κ).hom ≫ Pointed.smashPow.reindex X (Equiv.sumComm ι κ) =
      (β_ (X.smashPow ι) (X.smashPow κ)).hom ≫ (smashPowSumIso X κ ι).hom := by
  ext a b
  induction a using Pointed.smashPow.ind with
  | point =>
    rw [Pointed.smash.mk_point_left]
    exact (congrArg (Pointed.smashPow.reindex X (Equiv.sumComm ι κ)).toFun
      (Pointed.Hom.map_point _)).trans
      ((Pointed.Hom.map_point _).trans
        ((congrArg (smashPowSumIso X κ ι).hom.toFun (Pointed.Hom.map_point _)).trans
          (Pointed.Hom.map_point _)).symm)
  | mk f =>
    induction b using Pointed.smashPow.ind with
    | point =>
      rw [Pointed.smash.mk_point_right]
      exact (congrArg (Pointed.smashPow.reindex X (Equiv.sumComm ι κ)).toFun
        (Pointed.Hom.map_point _)).trans
        ((Pointed.Hom.map_point _).trans
          ((congrArg (smashPowSumIso X κ ι).hom.toFun (Pointed.Hom.map_point _)).trans
            (Pointed.Hom.map_point _)).symm)
    | mk g =>
      simp only [Pointed.Hom.comp_toFun', Function.comp_apply, smashPowSumIso_hom_mk,
        Pointed.smashPow.reindex_mk, Pointed.braiding_hom_mk]
      congr 1
      funext x
      rcases x with i | j <;> rfl

/-- Associativity of `smashPowSumIso` with respect to `Equiv.sumAssoc` and the monoidal
associator on `Pointed`. -/
theorem smashPowSumIso_assoc (X : Pointed.{u}) (ι κ μ : Type v) :
    (smashPowSumIso X ι κ ⊗ᵢ Iso.refl (X.smashPow μ)).hom ≫
        (smashPowSumIso X (ι ⊕ κ) μ).hom ≫
        Pointed.smashPow.reindex X (Equiv.sumAssoc ι κ μ) =
      (α_ (X.smashPow ι) (X.smashPow κ) (X.smashPow μ)).hom ≫
        (Iso.refl (X.smashPow ι) ⊗ᵢ smashPowSumIso X κ μ).hom ≫
        (smashPowSumIso X ι (κ ⊕ μ)).hom := by
  apply Pointed.tensor_ext₃'
  intro a b c
  induction a using Pointed.smashPow.ind with
  | point =>
    simp only [Pointed.Hom.comp_toFun', Function.comp_apply, MonoidalCategory.tensorIso_hom,
      Iso.refl_hom, Pointed.tensorHom_mk, Pointed.Hom.id_toFun', id_eq, Pointed.associator_hom_mk]
    have hl : Pointed.smash.mk
        ((smashPowSumIso X ι κ).hom.toFun (Pointed.smash.mk (X.smashPow ι).point b)) c =
        ((X.smashPow (ι ⊕ κ)).smash (X.smashPow μ)).point := by
      rw [Pointed.smash.mk_point_left, ← Pointed.tensorObj_point, Pointed.Hom.map_point,
        Pointed.smash.mk_point_left]
    have hr : Pointed.smash.mk (X.smashPow ι).point
        ((smashPowSumIso X κ μ).hom.toFun (Pointed.smash.mk b c)) =
        ((X.smashPow ι).smash (X.smashPow (κ ⊕ μ))).point := by
      rw [Pointed.smash.mk_point_left]
    rw [hl, hr]
    exact (congrArg (Pointed.smashPow.reindex X (Equiv.sumAssoc ι κ μ)).toFun
      (Pointed.Hom.map_point _)).trans
      ((Pointed.Hom.map_point _).trans (Pointed.Hom.map_point _).symm)
  | mk f =>
    induction b using Pointed.smashPow.ind with
    | point =>
      simp only [Pointed.Hom.comp_toFun', Function.comp_apply, MonoidalCategory.tensorIso_hom,
        Iso.refl_hom, Pointed.tensorHom_mk, Pointed.Hom.id_toFun', id_eq,
        Pointed.associator_hom_mk]
      have hl : Pointed.smash.mk
          ((smashPowSumIso X ι κ).hom.toFun
            (Pointed.smash.mk (Pointed.smashPow.mk f) (X.smashPow κ).point)) c =
          ((X.smashPow (ι ⊕ κ)).smash (X.smashPow μ)).point := by
        rw [Pointed.smash.mk_point_right, ← Pointed.tensorObj_point, Pointed.Hom.map_point,
          Pointed.smash.mk_point_left]
      have hr : Pointed.smash.mk (Pointed.smashPow.mk f)
          ((smashPowSumIso X κ μ).hom.toFun (Pointed.smash.mk (X.smashPow κ).point c)) =
          ((X.smashPow ι).smash (X.smashPow (κ ⊕ μ))).point := by
        rw [Pointed.smash.mk_point_left, ← Pointed.tensorObj_point, Pointed.Hom.map_point,
          Pointed.smash.mk_point_right]
      rw [hl, hr]
      exact (congrArg (Pointed.smashPow.reindex X (Equiv.sumAssoc ι κ μ)).toFun
        (Pointed.Hom.map_point _)).trans
        ((Pointed.Hom.map_point _).trans (Pointed.Hom.map_point _).symm)
    | mk g =>
      induction c using Pointed.smashPow.ind with
      | point =>
        simp only [Pointed.Hom.comp_toFun', Function.comp_apply, MonoidalCategory.tensorIso_hom,
          Iso.refl_hom, Pointed.tensorHom_mk, Pointed.Hom.id_toFun', id_eq,
          Pointed.associator_hom_mk]
        have hl : Pointed.smash.mk
            ((smashPowSumIso X ι κ).hom.toFun
              (Pointed.smash.mk (Pointed.smashPow.mk f) (Pointed.smashPow.mk g)))
            (X.smashPow μ).point =
            ((X.smashPow (ι ⊕ κ)).smash (X.smashPow μ)).point := by
          rw [Pointed.smash.mk_point_right]
        have hr : Pointed.smash.mk (Pointed.smashPow.mk f)
            ((smashPowSumIso X κ μ).hom.toFun
              (Pointed.smash.mk (Pointed.smashPow.mk g) (X.smashPow μ).point)) =
            ((X.smashPow ι).smash (X.smashPow (κ ⊕ μ))).point := by
          rw [Pointed.smash.mk_point_right, ← Pointed.tensorObj_point, Pointed.Hom.map_point,
            Pointed.smash.mk_point_right]
        rw [hl, hr]
        exact (congrArg (Pointed.smashPow.reindex X (Equiv.sumAssoc ι κ μ)).toFun
          (Pointed.Hom.map_point _)).trans
          ((Pointed.Hom.map_point _).trans (Pointed.Hom.map_point _).symm)
      | mk h =>
        simp only [Pointed.Hom.comp_toFun', Function.comp_apply, MonoidalCategory.tensorIso_hom,
          Iso.refl_hom, Pointed.tensorHom_mk, Pointed.Hom.id_toFun', id_eq,
          smashPowSumIso_hom_mk, Pointed.smashPow.reindex_mk, Pointed.associator_hom_mk]
        congr 1
        funext x
        rcases x with i | (j | k) <;> rfl

/-- Transposition compatibility between `Pointed.smashPow.prodIso` and `Equiv.prodComm`. -/
theorem smashPow_prodComm_reindex (X : Pointed.{u}) {ι κ : Type v} (f : ι → κ → X) :
    ((Pointed.smashPow.prodIso X ι κ).hom ≫ Pointed.smashPow.reindex X (Equiv.prodComm ι κ)).toFun
        (Pointed.smashPow.mk fun i ↦ Pointed.smashPow.mk (f i)) =
      (Pointed.smashPow.prodIso X κ ι).hom.toFun
        (Pointed.smashPow.mk fun j ↦ Pointed.smashPow.mk (fun i ↦ f i j)) := by
  simp only [Pointed.Hom.comp_toFun', Function.comp_apply,
    Pointed.smashPow.prodIso_hom_mk_mk, Pointed.smashPow.reindex_mk]
  rfl

end SmashPowerSplitting

section DiagonalAndSegal

/-- Pointed diagonal map $\Delta_\iota : X \longrightarrow X^{\wedge \iota}$ sending $x$ to the
constant family `fun _ ↦ x`. Requires `[Nonempty ι]` so that the constant basepoint family lies
in the fat wedge. -/
noncomputable def smashPowDiag (X : Pointed.{u}) (ι : Type u) [Nonempty ι] :
    X ⟶ X.smashPow ι where
  toFun x := Pointed.smashPow.mk (fun _ ↦ x)
  map_point := Pointed.smashPow.mk_eq_point (Classical.arbitrary ι) rfl

@[simp]
theorem smashPowDiag_apply (X : Pointed.{u}) (ι : Type u) [Nonempty ι] (x : X) :
    (smashPowDiag X ι).toFun x = Pointed.smashPow.mk (fun _ ↦ x) := by
  dsimp [smashPowDiag]

/-- Naturality of the smash-power diagonal map with respect to pointed morphisms. -/
theorem smashPowDiag_natural {X Y : Pointed.{u}} (φ : X ⟶ Y) (ι : Type u) [Nonempty ι] :
    φ ≫ smashPowDiag Y ι = smashPowDiag X ι ≫ Pointed.smashPow.map ι φ := by
  apply Pointed.Hom.ext
  funext x
  simp [Function.comp_def]

@[simp]
theorem smashPowDiag_comp_reindex (X : Pointed.{u}) {ι κ : Type u}
    [Nonempty ι] [Nonempty κ] (e : ι ≃ κ) :
    smashPowDiag X ι ≫ Pointed.smashPow.reindex X e = smashPowDiag X κ := by
  apply Pointed.Hom.ext
  funext x
  simp [Function.comp_def]

/-- Compatibility of `smashPowDiag` with coordinate permutations. -/
theorem smashPowDiag_comp_perm (X : Pointed.{u}) {ι : Type u} [Nonempty ι] (σ : Equiv.Perm ι) :
    smashPowDiag X ι ≫ (smashPowPermIso X σ).hom = smashPowDiag X ι := by
  simp

/-- Compatibility of the smash-power diagonal with `Pointed.smashPow.prodIso`. -/
theorem smashPowDiag_prodIso (X : Pointed.{u}) (ι κ : Type u) [Nonempty ι] [Nonempty κ] :
    smashPowDiag X κ ≫ smashPowDiag (X.smashPow κ) ι ≫ (Pointed.smashPow.prodIso X ι κ).hom =
      smashPowDiag X (ι × κ) := by
  apply Pointed.Hom.ext
  funext x
  simp [Function.uncurry_def]

/-- Naturality of the smash-power diagonal along morphisms `φ : A ⟶ B` in Segal's category
`SegalGammaOp` and coordinate reindexing `e : Fin k ≃ Fin ℓ`, together with the specialized
naturality square for `SegalGammaOp.isoOfNonzeroEquiv e`. -/
theorem smashPow_segalGamma_diagonal_natural {A B : SegalGammaOp} (φ : A ⟶ B)
    {k ℓ : ℕ} [NeZero k] [NeZero ℓ] (e : Fin k ≃ Fin ℓ) :
    (smashPowDiag A.toPointed (Fin k) ≫
        Pointed.smashPow.map (Fin k) (SegalGammaOp.toPointedFunctor.map φ) ≫
          Pointed.smashPow.reindex B.toPointed e =
      SegalGammaOp.toPointedFunctor.map φ ≫ smashPowDiag B.toPointed (Fin ℓ)) ∧
    (smashPowDiag (SegalGammaOp.mk k).toPointed (Fin k) ≫
        Pointed.smashPow.map (Fin k)
          (SegalGammaOp.toPointedFunctor.map
            (SegalGammaOp.isoOfNonzeroEquiv (X := SegalGammaOp.mk k)
              (Y := SegalGammaOp.mk ℓ) e).hom) ≫
          Pointed.smashPow.reindex (SegalGammaOp.mk ℓ).toPointed e =
      SegalGammaOp.toPointedFunctor.map
        (SegalGammaOp.isoOfNonzeroEquiv (X := SegalGammaOp.mk k)
          (Y := SegalGammaOp.mk ℓ) e).hom ≫
        smashPowDiag (SegalGammaOp.mk ℓ).toPointed (Fin ℓ)) := by
  constructor
  · let φ' : A.toPointed ⟶ B.toPointed := SegalGammaOp.toPointedFunctor.map φ
    change smashPowDiag A.toPointed (Fin k) ≫ Pointed.smashPow.map (Fin k) φ' ≫
        Pointed.smashPow.reindex B.toPointed e =
      φ' ≫ smashPowDiag B.toPointed (Fin ℓ)
    rw [← Category.assoc, ← smashPowDiag_natural, Category.assoc, smashPowDiag_comp_reindex]
  · let ψ : (SegalGammaOp.mk k).toPointed ⟶ (SegalGammaOp.mk ℓ).toPointed :=
      SegalGammaOp.toPointedFunctor.map
        (SegalGammaOp.isoOfNonzeroEquiv (X := SegalGammaOp.mk k)
          (Y := SegalGammaOp.mk ℓ) e).hom
    change smashPowDiag (SegalGammaOp.mk k).toPointed (Fin k) ≫
        Pointed.smashPow.map (Fin k) ψ ≫
          Pointed.smashPow.reindex (SegalGammaOp.mk ℓ).toPointed e =
      ψ ≫ smashPowDiag (SegalGammaOp.mk ℓ).toPointed (Fin ℓ)
    rw [← Category.assoc, ← smashPowDiag_natural, Category.assoc, smashPowDiag_comp_reindex]

end DiagonalAndSegal

section Witnesses

/-- Canonical isomorphism between the two-point pointed type `Pointed.of false` ($S^0$) and the
monoidal unit `𝟙_ Pointed.{0}`. -/
def pointedBoolIsoUnit : Pointed.of false ≅ 𝟙_ Pointed.{0} :=
  Pointed.Iso.mk
    { toFun := fun b ↦ if b then some PUnit.unit else none
      invFun := fun o ↦ o.elim false fun _ ↦ true
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun o ↦ by cases o <;> rfl }
    rfl

@[simp]
theorem pointedBoolIsoUnit_hom_false : pointedBoolIsoUnit.hom.toFun false = none := by
  simp [pointedBoolIsoUnit]

@[simp]
theorem pointedBoolIsoUnit_hom_true : pointedBoolIsoUnit.hom.toFun true = some PUnit.unit := by
  simp [pointedBoolIsoUnit]

@[simp]
theorem pointedBoolIsoUnit_inv_none : pointedBoolIsoUnit.inv.toFun none = false := by
  simp [pointedBoolIsoUnit]

@[simp]
theorem pointedBoolIsoUnit_inv_some (u₀ : PUnit.{1}) :
    pointedBoolIsoUnit.inv.toFun (some u₀) = true := by
  simp [pointedBoolIsoUnit]

/-- Canonical isomorphism $S^0 \wedge S^0 \cong S^0$ for `Pointed.of false`. -/
def pointedBoolSmashSelfIso : Pointed.of false ⊗ Pointed.of false ≅ Pointed.of false :=
  (pointedBoolIsoUnit ⊗ᵢ pointedBoolIsoUnit) ≪≫
    λ_ (𝟙_ Pointed.{0}) ≪≫
    pointedBoolIsoUnit.symm

@[simp]
theorem pointedBoolSmashSelfIso_hom_mk_true_true :
    pointedBoolSmashSelfIso.hom.toFun (Pointed.smash.mk (true : Bool) true) = true := by
  simp [pointedBoolSmashSelfIso]

@[simp]
theorem pointedBoolSmashSelfIso_hom_mk_false_left (b : Bool) :
    pointedBoolSmashSelfIso.hom.toFun (Pointed.smash.mk false b) = false := by
  rw [Pointed.smash.mk_point_left]
  exact pointedBoolSmashSelfIso.hom.map_point

@[simp]
theorem pointedBoolSmashSelfIso_hom_mk_false_right (b : Bool) :
    pointedBoolSmashSelfIso.hom.toFun (Pointed.smash.mk b false) = false := by
  rw [Pointed.smash.mk_point_right]
  exact pointedBoolSmashSelfIso.hom.map_point

@[simp]
theorem pointedBoolSmashSelfIso_inv_true :
    pointedBoolSmashSelfIso.inv.toFun true = Pointed.smash.mk (true : Bool) true := by
  simp [pointedBoolSmashSelfIso]

@[simp]
theorem pointedBoolSmashSelfIso_inv_false :
    pointedBoolSmashSelfIso.inv.toFun false =
      (Pointed.of false ⊗ Pointed.of false).point :=
  pointedBoolSmashSelfIso.inv.map_point

/-- Uniform isomorphism `(Pointed.of false).smashPow ι ≅ Pointed.of false` for any index type
`ι : Type`, collapsing every family containing `false` and sending `fun _ ↦ true` to `true`. -/
noncomputable def pointedBoolSmashPowIso (ι : Type) :
    (Pointed.of false).smashPow ι ≅ Pointed.of false where
  hom := Pointed.smashPow.lift
    (fun f ↦ by classical exact if ∃ i, f i = false then false else true)
    (fun f i hi ↦ by
      classical
      simp [show ∃ j, f j = false from ⟨i, hi⟩])
  inv :=
    { toFun := fun b ↦
        if b then Pointed.smashPow.mk (fun _ ↦ true) else ((Pointed.of false).smashPow ι).point
      map_point := rfl }
  hom_inv_id := by
    ext f
    classical
    simp only [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.Hom.id_toFun', id_eq,
      Pointed.smashPow.lift_mk]
    by_cases h : ∃ i, f i = false
    · rw [ite_eq_left_iff.mpr (fun hneg ↦ False.elim (hneg h))]
      obtain ⟨i, hi⟩ := h
      exact (Pointed.smashPow.mk_eq_point i hi).symm
    · rw [ite_eq_right_iff.mpr (fun hpos ↦ False.elim (h hpos))]
      have hf : f = fun _ ↦ true := by
        funext i
        cases hfi : f i with
        | false => exact False.elim (h ⟨i, hfi⟩)
        | true => rfl
      rw [hf]
      rfl
  inv_hom_id := by
    apply Pointed.Hom.ext
    funext b
    classical
    cases b
    · exact Pointed.Hom.map_point _
    · simp only [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.Hom.id_toFun', id_eq,
        ↓reduceIte, Pointed.smashPow.lift_mk]
      exact ite_eq_right_iff.mpr (fun ⟨_, hi⟩ ↦ Bool.noConfusion hi)

@[simp]
theorem pointedBoolSmashPowIso_hom_mk_true (ι : Type) :
    (pointedBoolSmashPowIso ι).hom.toFun (Pointed.smashPow.mk (fun _ : ι ↦ true)) = true := by
  classical
  dsimp [pointedBoolSmashPowIso]
  rw [Pointed.smashPow.lift_mk]
  exact ite_eq_right_iff.mpr (fun ⟨_, hi⟩ ↦ Bool.noConfusion hi)

@[simp]
theorem pointedBoolSmashPowIso_inv_true (ι : Type) :
    (pointedBoolSmashPowIso ι).inv.toFun true = Pointed.smashPow.mk (fun _ : ι ↦ true) := by
  dsimp [pointedBoolSmashPowIso]

/-- Non-vacuity and sharpness witness on $S^0 = \mathrm{Pointed.of}\;\mathrm{false}$:
1. `(Pointed.of false).smashPow (Fin 2)` splits via `smashPowSuccIso` and `smashPowFinOneIso` into
   `Pointed.of false ⊗ Pointed.of false ≅ Pointed.of false`, carrying `fun _ ↦ true` to `true`.
2. The fat-wedge family `Fin.cases false fun _ ↦ true` collapses to the basepoint.
3. The non-basepoint family `fun _ ↦ true` is distinct from the basepoint.
4. In `(Pointed.of false ⨿ Pointed.of false) ⊗ Pointed.of false`, right distributivity separates
   the two wedge summands away from the basepoint. -/
theorem pointedBool_smashSquare_witness :
    ((smashPowSuccIso (Pointed.of false) 1 ≪≫
        ((smashPowFinOneIso (Pointed.of false) ⊗ᵢ Iso.refl (Pointed.of false)) ≪≫
          pointedBoolSmashSelfIso)).hom.toFun
        (Pointed.smashPow.mk (fun _ : Fin 2 ↦ true)) = true) ∧
    (Pointed.smashPow.mk (X := Pointed.of false) (Fin.cases false fun _ : Fin 1 ↦ true) =
      ((Pointed.of false).smashPow (Fin 2)).point) ∧
    (Pointed.smashPow.mk (X := Pointed.of false) (fun _ : Fin 2 ↦ true) ≠
      ((Pointed.of false).smashPow (Fin 2)).point) ∧
    ((coprod.inl ▷ Pointed.of false).toFun
        (Pointed.smash.mk (X := Pointed.of false) (Y := Pointed.of false) true true) ≠
      (coprod.inr ▷ Pointed.of false).toFun
        (Pointed.smash.mk (X := Pointed.of false) (Y := Pointed.of false) true true) ∧
      (coprod.inl ▷ Pointed.of false).toFun
        (Pointed.smash.mk (X := Pointed.of false) (Y := Pointed.of false) true true) ≠
        ((Pointed.of false ⨿ Pointed.of false) ⊗ Pointed.of false).point ∧
      (coprod.inr ▷ Pointed.of false).toFun
        (Pointed.smash.mk (X := Pointed.of false) (Y := Pointed.of false) true true) ≠
        ((Pointed.of false ⨿ Pointed.of false) ⊗ Pointed.of false).point) := by
  have hinl_ne : (coprod.inl (X := Pointed.of false) (Y := Pointed.of false)).toFun true ≠
      (Pointed.of false ⨿ Pointed.of false).point := by
    intro h
    have h' := congrArg (pointedWedgeIsoCoprod (Pointed.of false) (Pointed.of false)).inv.toFun h
    have hw : (pointedWedge.inl (X := Pointed.of false) (Y := Pointed.of false)).toFun true =
        (pointedWedge (Pointed.of false) (Pointed.of false)).point := by
      have h1 : (coprod.inl ≫
          (pointedWedgeIsoCoprod (Pointed.of false) (Pointed.of false)).inv).toFun true =
          (pointedWedge.inl (X := Pointed.of false) (Y := Pointed.of false)).toFun true :=
        congrFun (congrArg Pointed.Hom.toFun
          (pointedWedgeIsoCoprod_inl_inv (Pointed.of false) (Pointed.of false))) true
      exact h1.symm.trans (h'.trans (Pointed.Hom.map_point _))
    have hpt : true = (Pointed.of false).point :=
      (pointedWedge.inl_eq_point_iff (X := Pointed.of false) (Y := Pointed.of false) true).1 hw
    exact Bool.false_ne_true hpt.symm
  have hinr_ne : (coprod.inr (X := Pointed.of false) (Y := Pointed.of false)).toFun true ≠
      (Pointed.of false ⨿ Pointed.of false).point := by
    intro h
    have h' := congrArg (pointedWedgeIsoCoprod (Pointed.of false) (Pointed.of false)).inv.toFun h
    have hw : (pointedWedge.inr (X := Pointed.of false) (Y := Pointed.of false)).toFun true =
        (pointedWedge (Pointed.of false) (Pointed.of false)).point := by
      have h1 : (coprod.inr ≫
          (pointedWedgeIsoCoprod (Pointed.of false) (Pointed.of false)).inv).toFun true =
          (pointedWedge.inr (X := Pointed.of false) (Y := Pointed.of false)).toFun true :=
        congrFun (congrArg Pointed.Hom.toFun
          (pointedWedgeIsoCoprod_inr_inv (Pointed.of false) (Pointed.of false))) true
      exact h1.symm.trans (h'.trans (Pointed.Hom.map_point _))
    have hpt : true = (Pointed.of false).point :=
      (pointedWedge.inr_eq_point_iff (X := Pointed.of false) (Y := Pointed.of false) true).1 hw
    exact Bool.false_ne_true hpt.symm
  have hsep : (coprod.inl (X := Pointed.of false) (Y := Pointed.of false)).toFun true ≠
      (coprod.inr (X := Pointed.of false) (Y := Pointed.of false)).toFun true := by
    intro h
    have h' := congrArg (pointedWedgeIsoCoprod (Pointed.of false) (Pointed.of false)).inv.toFun h
    have h1 : (coprod.inl ≫
        (pointedWedgeIsoCoprod (Pointed.of false) (Pointed.of false)).inv).toFun true =
        (pointedWedge.inl (X := Pointed.of false) (Y := Pointed.of false)).toFun true :=
      congrFun (congrArg Pointed.Hom.toFun
        (pointedWedgeIsoCoprod_inl_inv (Pointed.of false) (Pointed.of false))) true
    have h2 : (coprod.inr ≫
        (pointedWedgeIsoCoprod (Pointed.of false) (Pointed.of false)).inv).toFun true =
        (pointedWedge.inr (X := Pointed.of false) (Y := Pointed.of false)).toFun true :=
      congrFun (congrArg Pointed.Hom.toFun
        (pointedWedgeIsoCoprod_inr_inv (Pointed.of false) (Pointed.of false))) true
    exact pointedWedge.inl_ne_inr (by decide) (by decide) (h1.symm.trans (h'.trans h2))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Fin.init]
  · exact Pointed.smashPow.mk_eq_point 0 rfl
  · simp [Pointed.smashPow.mk_eq_point_iff]
  · simp only [Pointed.whiskerRight_mk]
    intro h
    rcases Pointed.smash.mk_eq_mk_iff.1 h with ⟨hl, _⟩ | ⟨hl, _⟩
    · exact hsep hl
    · rcases hl with h1 | h2
      · exact hinl_ne h1
      · exact Bool.false_ne_true h2.symm
  · intro h
    rw [Pointed.whiskerRight_mk, Pointed.tensorObj_point, Pointed.smash.mk_eq_point_iff] at h
    rcases h with h1 | h2
    · exact hinl_ne h1
    · exact Bool.false_ne_true h2.symm
  · intro h
    rw [Pointed.whiskerRight_mk, Pointed.tensorObj_point, Pointed.smash.mk_eq_point_iff] at h
    rcases h with h1 | h2
    · exact hinr_ne h1
    · exact Bool.false_ne_true h2.symm

/-- Non-trivial permutation action witness: `Equiv.swap (0 : Fin 2) 1` acts non-trivially on
`(Pointed.of (0 : Fin 3)).smashPow (Fin 2)` by exchanging `mk ![1, 2]` and `mk ![2, 1]`. -/
theorem pointedFin3_smashSquare_perm_witness :
    (smashPowPermIso (Pointed.of (0 : Fin 3)) (Equiv.swap (0 : Fin 2) 1)).hom.toFun
        (Pointed.smashPow.mk (X := Pointed.of (0 : Fin 3)) ![1, 2]) =
      Pointed.smashPow.mk (X := Pointed.of (0 : Fin 3)) ![2, 1] ∧
    Pointed.smashPow.mk (X := Pointed.of (0 : Fin 3)) ![1, 2] ≠
      Pointed.smashPow.mk (X := Pointed.of (0 : Fin 3)) ![2, 1] ∧
    smashPowPermHom (Pointed.of (0 : Fin 3)) (Fin 2) (Equiv.swap 0 1) ≠ 1 := by
  have hact : (smashPowPermIso (Pointed.of (0 : Fin 3)) (Equiv.swap (0 : Fin 2) 1)).hom.toFun
      (Pointed.smashPow.mk (X := Pointed.of (0 : Fin 3)) ![1, 2]) =
      Pointed.smashPow.mk (X := Pointed.of (0 : Fin 3)) ![2, 1] := by
    simp only [smashPowPermIso_hom, Pointed.smashPow.reindex_mk]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hne : Pointed.smashPow.mk (X := Pointed.of (0 : Fin 3)) ![1, 2] ≠
      Pointed.smashPow.mk (X := Pointed.of (0 : Fin 3)) ![2, 1] := by
    intro h
    rcases Pointed.smashPow.mk_eq_mk_iff.1 h with heq | ⟨⟨i, hi⟩, -⟩
    · have h0 := congrFun heq 0
      revert h0
      decide
    · fin_cases i <;> revert hi <;> decide
  refine ⟨hact, hne, ?_⟩
  intro h1
  have hhom : (smashPowPermIso (Pointed.of (0 : Fin 3)) (Equiv.swap (0 : Fin 2) 1)).hom =
      𝟙 ((Pointed.of (0 : Fin 3)).smashPow (Fin 2)) :=
    congrArg (fun a ↦ a.asIso.hom) h1
  have hpt := congrFun (congrArg Pointed.Hom.toFun hhom)
    (Pointed.smashPow.mk (X := Pointed.of (0 : Fin 3)) ![1, 2])
  rw [hact] at hpt
  exact hne hpt.symm

/-- Unitor coherence on `𝟙_ Pointed.{0}`: `λ_` and `ρ_` induce the same identification
`Pointed.of false ⊗ Pointed.of false ≅ Pointed.of false`. -/
theorem pointedBoolIsoUnit_left_eq_right :
    (pointedBoolIsoUnit ⊗ᵢ pointedBoolIsoUnit) ≪≫ λ_ (𝟙_ Pointed.{0}) ≪≫
        pointedBoolIsoUnit.symm =
      (pointedBoolIsoUnit ⊗ᵢ pointedBoolIsoUnit) ≪≫ ρ_ (𝟙_ Pointed.{0}) ≪≫
        pointedBoolIsoUnit.symm := by
  apply Iso.ext
  simp [MonoidalCategory.unitors_equal]

/-- Cyclic permutation witness: there exists a 3-cycle `σ : Equiv.Perm (Fin 3)` (realized by
`finRotate 3`) acting non-trivially of order 3 on `(Pointed.of (0 : Fin 4)).smashPow (Fin 3)`
by shifting `![1, 2, 3]` to `![3, 1, 2]`. -/
theorem pointedFin4_cycle_perm_witness :
    ∃ σ : Equiv.Perm (Fin 3),
      (smashPowPermIso (Pointed.of (0 : Fin 4)) σ).hom.toFun
          (Pointed.smashPow.mk (X := Pointed.of (0 : Fin 4)) ![1, 2, 3]) =
        Pointed.smashPow.mk (X := Pointed.of (0 : Fin 4)) ![3, 1, 2] ∧
      smashPowPermHom (Pointed.of (0 : Fin 4)) (Fin 3) σ ≠ 1 ∧
      (smashPowPermHom (Pointed.of (0 : Fin 4)) (Fin 3) σ) ^ 3 = 1 := by
  refine ⟨finRotate 3, ?_, ?_, ?_⟩
  · simp only [smashPowPermIso_hom, Pointed.smashPow.reindex_mk]
    congr 1
    funext i
    fin_cases i <;> rfl
  · intro h1
    have hhom : (smashPowPermIso (Pointed.of (0 : Fin 4)) (finRotate 3)).hom =
        𝟙 ((Pointed.of (0 : Fin 4)).smashPow (Fin 3)) :=
      congrArg (fun a ↦ a.asIso.hom) h1
    have hpt := congrFun (congrArg Pointed.Hom.toFun hhom)
      (Pointed.smashPow.mk (X := Pointed.of (0 : Fin 4)) ![1, 2, 3])
    have hact : (smashPowPermIso (Pointed.of (0 : Fin 4)) (finRotate 3)).hom.toFun
        (Pointed.smashPow.mk (X := Pointed.of (0 : Fin 4)) ![1, 2, 3]) =
        Pointed.smashPow.mk (X := Pointed.of (0 : Fin 4)) ![3, 1, 2] := by
      simp only [smashPowPermIso_hom, Pointed.smashPow.reindex_mk]
      congr 1
      funext i
      fin_cases i <;> rfl
    rw [hact] at hpt
    rcases Pointed.smashPow.mk_eq_mk_iff.1 hpt with heq | ⟨⟨i, hi⟩, -⟩
    · have h0 := congrFun heq 0
      revert h0
      decide
    · fin_cases i <;> revert hi <;> decide
  · rw [← map_pow]
    have hr3 : (finRotate 3 : Equiv.Perm (Fin 3)) ^ 3 = 1 := by
      ext i
      fin_cases i <;> rfl
    rw [hr3, map_one]

end Witnesses

end CategoryTheory.PointedSegalSmashInterop
