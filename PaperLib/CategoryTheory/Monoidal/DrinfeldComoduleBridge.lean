module

public import PaperLib.CategoryTheory.Monoidal.BraidedBialgebra
public import TauCeti.CategoryTheory.Monoidal.Center.Limits
public import TauCeti.CategoryTheory.Monoidal.Center.OfHom
public import TauCeti.CategoryTheory.Monoidal.Center.Rigid

/-!
# Drinfeld Center Limits, Rigidity, Comodules, Yetter–Drinfeld Modules, and Hopf Bimodules

Canonical bridges between TauCeti's Drinfeld center limit and rigidity infrastructure
(`Center.Limits`, `Center.Rigid`, `Center.OfHom`) and PaperLib's internal braided bialgebra,
comodule, Yetter–Drinfeld, and Hopf bimodule theory (`BraidedBialgebra`, `Hopf.Comodule`), all
under standard Lean axioms without strictness or antipode assumptions.

## Main declarations

* `halfBraiding_limitCone_forgetCreates`, `centerColimit_coconeOfIsColimit_forgetCreates`:
  characterizations of created limits and colimits in `Center C`.
* `halfBraiding_rightDual_coeval_compat`, `halfBraiding_rightDual_eval_compat`,
  `centerRightDualObj_braiding_nat`, `centerRightDual_drinfeldIso_braiding_compat`: right-dual
  coevaluation/evaluation compatibility, braiding naturality, mates, and Drinfeld isomorphism.
* `comodOfIsLimit`, `comodForgetCreatesLimit`, `comodForget_preserves_halfBraidingLimits`:
  genuine limits in `Comod B` created by `Comod.forget B` and compatibility with
  `HalfBraiding.ofIsLimit`.
* `yetterDrinfeldToCenterObj`, `yetterDrinfeldToCenterOfLeftRigid`,
  `schauenburgYetterDrinfeldToHopfBimod`, `hopfBimod_yetterDrinfeld_toCenter`: Yetter–Drinfeld
  lifting into `Center (Mod C B)`, Schauenburg's free braided Hopf bimodule `X.V ⊗ B` without
  antipode, braided Hopf bimodule bridge, and non-trivial witnesses (`𝟙_ C`, `Equiv.Perm (Fin 3)`).
-/

public section

universe w' w v₁ u₁ u

namespace PaperLib.CategoryTheory.DrinfeldCenterComodInterop

open _root_.CategoryTheory Category MonoidalCategory Limits MonObj ComonObj BraidedCategory

/-! ### 1. Drinfeld Center Limits and Colimits -/

section CenterLimits

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {J : Type w} [Category.{w'} J]

private lemma halfBraiding_ext {X : C} {b₁ b₂ : HalfBraiding X}
    (h : ∀ U : C, (b₁.β U).hom = (b₂.β U).hom) : b₁ = b₂ := by
  cases b₁; cases b₂
  have hβ : _ = _ := funext fun U ↦ Iso.ext (h U)
  subst hβ; rfl

/-- On a limit cone `c` preserved by left and right tensoring, `HalfBraiding.ofIsLimit` is
uniquely determined by intertwining the projections `c.π.app j` with `b j`. -/
theorem halfBraiding_ofIsLimit_unique {F : J ⥤ C} (b : ∀ j, HalfBraiding (F.obj j))
    (hb : ∀ ⦃i j : J⦄ (f : i ⟶ j) (U : C),
      F.map f ▷ U ≫ ((b j).β U).hom = ((b i).β U).hom ≫ U ◁ F.map f)
    {c : Cone F} (hc : IsLimit c)
    [∀ U : C, PreservesLimit F (tensorLeft U)] [∀ U : C, PreservesLimit F (tensorRight U)]
    (b' : HalfBraiding c.pt)
    (hb' : ∀ j U, (b'.β U).hom ≫ U ◁ c.π.app j = c.π.app j ▷ U ≫ ((b j).β U).hom) :
    b' = HalfBraiding.ofIsLimit b hb hc :=
  halfBraiding_ext fun U ↦ hc.hom_ext_whiskerLeft fun j ↦ by
    rw [hb' j U, HalfBraiding.ofIsLimit_β_hom_whiskerLeft_π]

/-- Dually, on a colimit cocone `c` preserved by left and right tensoring,
`HalfBraiding.ofIsColimit` is uniquely determined by intertwining `b j` with `c.ι.app j`. -/
theorem halfBraiding_ofIsColimit_unique {F : J ⥤ C} (b : ∀ j, HalfBraiding (F.obj j))
    (hb : ∀ ⦃i j : J⦄ (f : i ⟶ j) (U : C),
      F.map f ▷ U ≫ ((b j).β U).hom = ((b i).β U).hom ≫ U ◁ F.map f)
    {c : Cocone F} (hc : IsColimit c)
    [∀ U : C, PreservesColimit F (tensorLeft U)] [∀ U : C, PreservesColimit F (tensorRight U)]
    (b' : HalfBraiding c.pt)
    (hb' : ∀ j U, c.ι.app j ▷ U ≫ (b'.β U).hom = ((b j).β U).hom ≫ U ◁ c.ι.app j) :
    b' = HalfBraiding.ofIsColimit b hb hc :=
  halfBraiding_ext fun U ↦ hc.hom_ext_whiskerRight fun j ↦ by
    rw [hb' j U, HalfBraiding.ι_whiskerRight_ofIsColimit_β_hom]

/-- The cone isomorphism `Center.forgetMapConeOfIsLimitIso hc` acts as the identity on `c.pt`. -/
@[scoped simp]
theorem centerLimit_forgetMapConeIso_hom_hom {K : J ⥤ Center C}
    {c : Cone (K ⋙ Center.forget C)} (hc : IsLimit c)
    [∀ U : C, PreservesLimit (K ⋙ Center.forget C) (tensorLeft U)]
    [∀ U : C, PreservesLimit (K ⋙ Center.forget C) (tensorRight U)] :
    (Center.forgetMapConeOfIsLimitIso hc).hom.hom = 𝟙 c.pt :=
  hc.hom_ext fun j ↦ by
    change (Center.forgetMapConeOfIsLimitIso hc).hom.hom ≫ c.π.app j = 𝟙 c.pt ≫ c.π.app j
    rw [Category.id_comp]; exact (Center.forgetMapConeOfIsLimitIso hc).hom.w j

/-- The universal lift of `Center.isLimitConeOfIsLimit hc` agrees on underlying morphisms with
`hc.lift`. -/
@[scoped simp]
theorem centerLimit_isLimit_lift_f {K : J ⥤ Center C}
    {c : Cone (K ⋙ Center.forget C)} (hc : IsLimit c)
    [∀ U : C, PreservesLimit (K ⋙ Center.forget C) (tensorLeft U)]
    [∀ U : C, PreservesLimit (K ⋙ Center.forget C) (tensorRight U)] (s : Cone K) :
    ((Center.isLimitConeOfIsLimit hc).lift s).f = hc.lift ((Center.forget C).mapCone s) :=
  hc.uniq ((Center.forget C).mapCone s) ((Center.isLimitConeOfIsLimit hc).lift s).f fun j ↦
    congrArg Center.Hom.f ((Center.isLimitConeOfIsLimit hc).fac s j)

/-- Complete characterization bridging `HalfBraiding.ofIsLimit`, `Center.coneOfIsLimit`,
`Center.isLimitConeOfIsLimit`, `Center.forgetMapConeOfIsLimitIso`,
  and `Center.forgetCreatesLimit`. -/
theorem halfBraiding_limitCone_forgetCreates {K : J ⥤ Center C}
    {c : Cone (K ⋙ Center.forget C)} (hc : IsLimit c)
    [∀ U : C, PreservesLimit (K ⋙ Center.forget C) (tensorLeft U)]
    [∀ U : C, PreservesLimit (K ⋙ Center.forget C) (tensorRight U)] :
    Nonempty (CreatesLimit K (Center.forget C)) ∧
    Nonempty (IsLimit (Center.coneOfIsLimit hc)) ∧
    Nonempty ((Center.forget C).mapCone (Center.coneOfIsLimit hc) ≅ c) ∧
    (Center.coneOfIsLimit hc).pt.2 =
      HalfBraiding.ofIsLimit (F := K ⋙ Center.forget C) (fun j ↦ (K.obj j).2)
        (fun _ _ f U ↦ (K.map f).comm U) hc ∧
    (∀ j U, ((Center.coneOfIsLimit hc).pt.2.β U).hom ≫ U ◁ c.π.app j =
      c.π.app j ▷ U ≫ ((K.obj j).2.β U).hom) ∧
    (∀ b' : HalfBraiding c.pt,
      (∀ j U, (b'.β U).hom ≫ U ◁ c.π.app j = c.π.app j ▷ U ≫ ((K.obj j).2.β U).hom) →
      b' = (Center.coneOfIsLimit hc).pt.2) := by
  refine ⟨⟨Center.forgetCreatesLimit⟩, ⟨Center.isLimitConeOfIsLimit hc⟩,
    ⟨Center.forgetMapConeOfIsLimitIso hc⟩, Center.coneOfIsLimit_pt_snd hc, fun j U ↦ ?_,
    fun b' hb' ↦ ?_⟩
  · rw [Center.coneOfIsLimit_pt_snd]
    exact HalfBraiding.ofIsLimit_β_hom_whiskerLeft_π (F := K ⋙ Center.forget C)
      (fun j ↦ (K.obj j).2) (fun _ _ f U ↦ (K.map f).comm U) hc U j
  · rw [Center.coneOfIsLimit_pt_snd]
    exact halfBraiding_ofIsLimit_unique (F := K ⋙ Center.forget C)
      (fun j ↦ (K.obj j).2) (fun _ _ f U ↦ (K.map f).comm U) hc b' hb'

/-- Dual characterization for colimits in `Center C`, bridging `HalfBraiding.ofIsColimit`,
`Center.coconeOfIsColimit`, `Center.isColimitCoconeOfIsColimit`,
`Center.forgetMapCoconeOfIsColimitIso`, and `Center.forgetCreatesColimit`. -/
theorem centerColimit_coconeOfIsColimit_forgetCreates {K : J ⥤ Center C}
    {c : Cocone (K ⋙ Center.forget C)} (hc : IsColimit c)
    [∀ U : C, PreservesColimit (K ⋙ Center.forget C) (tensorLeft U)]
    [∀ U : C, PreservesColimit (K ⋙ Center.forget C) (tensorRight U)] :
    Nonempty (CreatesColimit K (Center.forget C)) ∧
    Nonempty (IsColimit (Center.coconeOfIsColimit hc)) ∧
    Nonempty ((Center.forget C).mapCocone (Center.coconeOfIsColimit hc) ≅ c) ∧
    (Center.coconeOfIsColimit hc).pt.2 =
      HalfBraiding.ofIsColimit (F := K ⋙ Center.forget C) (fun j ↦ (K.obj j).2)
        (fun _ _ f U ↦ (K.map f).comm U) hc ∧
    (∀ j U, c.ι.app j ▷ U ≫ ((Center.coconeOfIsColimit hc).pt.2.β U).hom =
      ((K.obj j).2.β U).hom ≫ U ◁ c.ι.app j) ∧
    (∀ b' : HalfBraiding c.pt,
      (∀ j U, c.ι.app j ▷ U ≫ (b'.β U).hom = ((K.obj j).2.β U).hom ≫ U ◁ c.ι.app j) →
      b' = (Center.coconeOfIsColimit hc).pt.2) := by
  refine ⟨⟨Center.forgetCreatesColimit⟩, ⟨Center.isColimitCoconeOfIsColimit hc⟩,
    ⟨Center.forgetMapCoconeOfIsColimitIso hc⟩, Center.coconeOfIsColimit_pt_snd hc, fun j U ↦ ?_,
    fun b' hb' ↦ ?_⟩
  · rw [Center.coconeOfIsColimit_pt_snd]
    exact HalfBraiding.ι_whiskerRight_ofIsColimit_β_hom (F := K ⋙ Center.forget C)
      (fun j ↦ (K.obj j).2) (fun _ _ f U ↦ (K.map f).comm U) hc U j
  · rw [Center.coconeOfIsColimit_pt_snd]
    exact halfBraiding_ofIsColimit_unique (F := K ⋙ Center.forget C)
      (fun j ↦ (K.obj j).2) (fun _ _ f U ↦ (K.map f).comm U) hc b' hb'

end CenterLimits

/-! ### 2. Rigid Drinfeld Center: Right Dual Compatibility and Braiding Naturality -/

section CenterRigid

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [LeftRigidCategory C]

/-- Coevaluation compatibility for `HalfBraiding.rightDual` and `Center.rightDualObj`: `η_ X.1 X'`
intertwines `(𝟙_ (Center C)).2.β U` with `(X ⊗ Center.rightDualObj X X').2.β U`. -/
@[reassoc]
theorem halfBraiding_rightDual_coeval_compat (X : Center C) (X' : C) [ExactPairing X.1 X']
    (U : C) :
    η_ X.1 X' ▷ U ≫ ((X ⊗ Center.rightDualObj X X').2.β U).hom =
      ((𝟙_ (Center C)).2.β U).hom ≫ U ◁ η_ X.1 X' := by
  have h := (Center.rightDualCoevaluation X X').comm U
  rw [Center.rightDualCoevaluation_f] at h; exact h

/-- Evaluation compatibility for `HalfBraiding.rightDual` and `Center.rightDualObj`: `ε_ X.1 X'`
intertwines `(Center.rightDualObj X X' ⊗ X).2.β U` with `(𝟙_ (Center C)).2.β U`. -/
@[reassoc]
theorem halfBraiding_rightDual_eval_compat (X : Center C) (X' : C) [ExactPairing X.1 X']
    (U : C) :
    ε_ X.1 X' ▷ U ≫ ((𝟙_ (Center C)).2.β U).hom =
      ((Center.rightDualObj X X' ⊗ X).2.β U).hom ≫ U ◁ ε_ X.1 X' := by
  have h := (Center.rightDualEvaluation X X').comm U
  rw [Center.rightDualEvaluation_f] at h; exact h

/-- Explicit expanded form of `halfBraiding_rightDual_coeval_compat`. -/
theorem halfBraiding_rightDual_coeval_beta_eq (X : Center C) (X' : C) [ExactPairing X.1 X']
    (U : C) :
    η_ X.1 X' ▷ U ≫ (α_ X.1 X' U).hom ≫ X.1 ◁ X.2.rightDualβHom X' U ≫
        (α_ X.1 U X').inv ≫ (X.2.β U).hom ▷ X' ≫ (α_ U X.1 X').hom =
      (λ_ U).hom ≫ (ρ_ U).inv ≫ U ◁ η_ X.1 X' := by
  have h := halfBraiding_rightDual_coeval_compat X X' U
  simp only [Center.tensor_β, Center.tensorUnit_β, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Center.rightDualObj_fst, Center.rightDualObj_snd,
    HalfBraiding.rightDual_β, HalfBraiding.rightDualβ_hom] at h
  change η_ X.1 X' ▷ U ≫ (α_ X.1 X' U).hom ≫ X.1 ◁ X.2.rightDualβHom X' U ≫
      (α_ X.1 U X').inv ≫ (X.2.β U).hom ▷ X' ≫ (α_ U X.1 X').hom =
    ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ η_ X.1 X' at h
  rw [Category.assoc] at h; exact h

/-- Explicit expanded form of `halfBraiding_rightDual_eval_compat`. -/
theorem halfBraiding_rightDual_eval_beta_eq (X : Center C) (X' : C) [ExactPairing X.1 X']
    (U : C) :
    ε_ X.1 X' ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv =
      (α_ X' X.1 U).hom ≫ X' ◁ (X.2.β U).hom ≫ (α_ X' U X.1).inv ≫
        X.2.rightDualβHom X' U ▷ X.1 ≫ (α_ U X' X.1).hom ≫ U ◁ ε_ X.1 X' := by
  have h := halfBraiding_rightDual_eval_compat X X' U
  simp only [Center.tensor_β, Center.tensorUnit_β, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Center.rightDualObj_fst, Center.rightDualObj_snd,
    HalfBraiding.rightDual_β, HalfBraiding.rightDualβ_hom] at h
  change ε_ X.1 X' ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv =
    ((α_ X' X.1 U).hom ≫ X' ◁ (X.2.β U).hom ≫ (α_ X' U X.1).inv ≫
      X.2.rightDualβHom X' U ▷ X.1 ≫ (α_ U X' X.1).hom) ≫ U ◁ ε_ X.1 X' at h
  simp only [Category.assoc] at h; exact h

/-- The underlying `C`-morphism of `β_ (Center.rightDualObj X X') Y` is
`X.2.rightDualβHom X' Y.1`. -/
theorem centerRightDualObj_braiding_hom_f (X : Center C) (X' : C) [ExactPairing X.1 X']
    (Y : Center C) :
    (β_ (Center.rightDualObj X X') Y).hom.f = X.2.rightDualβHom X' Y.1 := by
  rw [Center.braiding_hom_f', Center.rightDualObj_snd, HalfBraiding.rightDual_β,
    HalfBraiding.rightDualβ_hom]

/-- Naturality and underlying-morphism identification for the Drinfeld center braiding on
`Center.rightDualObj X X'`. -/
theorem centerRightDualObj_braiding_nat (X : Center C) (X' : C) [ExactPairing X.1 X']
    {Y Z : Center C} (g : Y ⟶ Z) :
    (Center.rightDualObj X X' ◁ g ≫ (β_ (Center.rightDualObj X X') Z).hom =
      (β_ (Center.rightDualObj X X') Y).hom ≫ g ▷ Center.rightDualObj X X') ∧
    (X' ◁ g.f ≫ X.2.rightDualβHom X' Z.1 = X.2.rightDualβHom X' Y.1 ≫ g.f ▷ X') ∧
    ((β_ (Center.rightDualObj X X') Y).hom.f = X.2.rightDualβHom X' Y.1) :=
  ⟨BraidedCategory.braiding_naturality_right (Center.rightDualObj X X') g,
    X.2.rightDualβHom_naturality X' g.f, centerRightDualObj_braiding_hom_f X X' Y⟩

/-- The canonical right dual `Xᘁ` in `Center C` coincides with `Center.rightDualObj X X.1ᘁ`. -/
theorem centerRightDual_eq_rightDualObj (X : Center C) [HasRightDual X.1] (Y : Center C) :
    Xᘁ = Center.rightDualObj X X.1ᘁ ∧ (β_ Xᘁ Y).hom.f = X.2.rightDualβHom X.1ᘁ Y.1 :=
  ⟨rfl, centerRightDualObj_braiding_hom_f X X.1ᘁ Y⟩

/-- The right adjoint mate `(f.f)ᘁ` of `f : X ⟶ Y` intertwines `HalfBraiding.rightDualβHom`. -/
@[reassoc]
theorem centerRightDual_mate_braiding_compat {X Y : Center C}
    [HasRightDual X.1] [HasRightDual Y.1] (f : X ⟶ Y) (U : C) :
    (f.f)ᘁ ▷ U ≫ X.2.rightDualβHom X.1ᘁ U = Y.2.rightDualβHom Y.1ᘁ U ≫ U ◁ (f.f)ᘁ := by
  simpa [Center.rightAdjointMate_f, Center.rightDual_snd, HalfBraiding.rightDual_β,
    HalfBraiding.rightDualβ_hom] using (fᘁ).comm U

end CenterRigid

section CenterRigidFull

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RigidCategory C]

/-- In a rigid monoidal category `C`, `TauCeti.drinfeldIso X` computes via
`Center.drinfeldIso_hom_f` and intertwines `X.2.β` with the double right dual half-braiding. -/
theorem centerRightDual_drinfeldIso_braiding_compat (X : Center C) (U : C) :
    (TauCeti.drinfeldIso X).hom.f =
      (ρ_ X.1).inv ≫ X.1 ◁ (η_ (Xᘁ : Center C) ((Xᘁ : Center C)ᘁ : Center C)).f ≫
        (α_ X.1 X.1ᘁ ((X.1ᘁ : C)ᘁ : C)).inv ≫
        (β_ X (Xᘁ : Center C)).hom.f ▷ ((X.1ᘁ : C)ᘁ : C) ≫
        (ε_ X (Xᘁ : Center C)).f ▷ ((X.1ᘁ : C)ᘁ : C) ≫
        (λ_ ((X.1ᘁ : C)ᘁ : C)).hom ∧
    (TauCeti.drinfeldIso X).hom.f ▷ U ≫ (((Xᘁ : Center C)ᘁ : Center C).2.β U).hom =
      (X.2.β U).hom ≫ U ◁ (TauCeti.drinfeldIso X).hom.f :=
  ⟨by rw [Center.drinfeldIso_hom_f, Center.braiding_hom_f', Center.coevaluation_f,
        Center.evaluation_f]; rfl,
   (TauCeti.drinfeldIso X).hom.comm U⟩

end CenterRigidFull

/-! ### 3. Limits in `Comod B` and Compatibility with `HalfBraiding.ofIsLimit` -/

section ComodLimits

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {J : Type w} [Category.{w'} J]

section ComodObjLimit

variable {B : C} [ComonObj B] {F : J ⥤ C}
  (cm : ∀ j, ComodObj B (F.obj j))
  (hcm : ∀ ⦃i j : J⦄ (f : i ⟶ j), (cm i).coact ≫ B ◁ F.map f = F.map f ≫ (cm j).coact)
  {c : Cone F} (hc : IsLimit c)
  [PreservesLimit F (tensorLeft B)] [PreservesLimit F (tensorLeft (B ⊗ B))]

private def comodLimitCone : Cone (F ⋙ tensorLeft B) where
  pt := c.pt
  π :=
    { app j := c.π.app j ≫ (cm j).coact
      naturality _ _ f := by dsimp; rw [Category.id_comp, Category.assoc, hcm f, c.w_assoc f] }

/-- Induced left `B`-comodule structure on a limit `c.pt` of objects `F.obj j` carrying compatible
left `B`-comodule structures `cm j`,
  whenever `tensorLeft B` and `tensorLeft (B ⊗ B)` preserve `c`. -/
@[instance_reducible]
noncomputable def comodOfIsLimit : ComodObj B c.pt where
  coact := (isLimitOfPreserves (tensorLeft B) hc).lift (comodLimitCone cm hcm)
  counit_coact := by
    let δ : c.pt ⟶ B ⊗ c.pt := (isLimitOfPreserves (tensorLeft B) hc).lift (comodLimitCone cm hcm)
    have hδ : ∀ j, δ ≫ B ◁ c.π.app j = c.π.app j ≫ (cm j).coact := fun j ↦
      (isLimitOfPreserves (tensorLeft B) hc).fac (comodLimitCone cm hcm) j
    rw [← cancel_mono (λ_ c.pt).hom]
    refine hc.hom_ext fun j ↦ ?_
    calc ((δ ≫ ε[B] ▷ c.pt) ≫ (λ_ c.pt).hom) ≫ c.π.app j
      _ = δ ≫ B ◁ c.π.app j ≫ ε[B] ▷ F.obj j ≫ (λ_ (F.obj j)).hom := by
          rw [Category.assoc, Category.assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc]
      _ = c.π.app j := by
          rw [← Category.assoc, hδ j, Category.assoc, ComodObj.counit_coact_assoc,
            Iso.inv_hom_id, Category.comp_id]
      _ = ((λ_ c.pt).inv ≫ (λ_ c.pt).hom) ≫ c.π.app j := by rw [Iso.inv_hom_id, Category.id_comp]
  coact_coact := by
    let δ : c.pt ⟶ B ⊗ c.pt := (isLimitOfPreserves (tensorLeft B) hc).lift (comodLimitCone cm hcm)
    have hδ : ∀ j, δ ≫ B ◁ c.π.app j = c.π.app j ≫ (cm j).coact := fun j ↦
      (isLimitOfPreserves (tensorLeft B) hc).fac (comodLimitCone cm hcm) j
    refine hc.hom_ext_whiskerLeft (U := B ⊗ B) fun j ↦ ?_
    calc (δ ≫ Δ[B] ▷ c.pt) ≫ (B ⊗ B) ◁ c.π.app j
      _ = c.π.app j ≫ (cm j).coact ≫ Δ[B] ▷ F.obj j := by
          rw [Category.assoc, ← whisker_exchange, ← Category.assoc, hδ j, Category.assoc]
      _ = δ ≫ B ◁ (δ ≫ B ◁ c.π.app j) ≫ (α_ B B (F.obj j)).inv := by
          rw [ComodObj.coact_coact, ← Category.assoc, ← hδ j, Category.assoc,
            ← whiskerLeft_comp_assoc, hδ j]
      _ = (δ ≫ B ◁ δ ≫ (α_ B B c.pt).inv) ≫ (B ⊗ B) ◁ c.π.app j := by
          rw [whiskerLeft_comp_assoc, Category.assoc, Category.assoc,
            ← associator_inv_naturality_right]

/-- Each cone projection `c.π.app j` intertwines `(comodOfIsLimit cm hcm hc).coact` with
`(cm j).coact`. -/
@[simp, reassoc]
theorem comodOfIsLimit_coact_whiskerLeft_π (j : J) :
    (comodOfIsLimit cm hcm hc).coact ≫ B ◁ c.π.app j = c.π.app j ≫ (cm j).coact :=
  (isLimitOfPreserves (tensorLeft B) hc).fac (comodLimitCone cm hcm) j

/-- Uniqueness of `comodOfIsLimit`: any `ComodObj B c.pt` making every `c.π.app j` left
`B`-colinear coincides with `comodOfIsLimit cm hcm hc`. -/
theorem comodOfIsLimit_unique (cm' : ComodObj B c.pt)
    (hcm' : ∀ j, cm'.coact ≫ B ◁ c.π.app j = c.π.app j ≫ (cm j).coact) :
    cm' = comodOfIsLimit cm hcm hc :=
  ComodObj.ext (hc.hom_ext_whiskerLeft (U := B) fun j ↦ by
    rw [hcm' j, comodOfIsLimit_coact_whiskerLeft_π])

end ComodObjLimit

section BundledComodLimits

variable {B : C} [ComonObj B] {K : J ⥤ Comod B} {c : Cone (K ⋙ Comod.forget B)}
  (hc : IsLimit c) [∀ U : C, PreservesLimit (K ⋙ Comod.forget B) (tensorLeft U)]

/-- The lifted cone in `Comod B` over a limit cone `c` of `K ⋙ Comod.forget B`. -/
@[expose]
noncomputable def comodConeOfIsLimit : Cone K where
  pt :=
    let _ : ComodObj B c.pt := comodOfIsLimit (F := K ⋙ Comod.forget B) (fun j ↦ (K.obj j).comod)
      (fun _ _ f ↦ IsComodHom.coact_hom (B := B) (f := (K.map f).hom)) hc
    ⟨c.pt⟩
  π :=
    { app j :=
        let _ : ComodObj B c.pt := comodOfIsLimit (F := K ⋙ Comod.forget B)
          (fun j ↦ (K.obj j).comod)
          (fun _ _ f ↦ IsComodHom.coact_hom (B := B) (f := (K.map f).hom)) hc
        Comod.Hom.mk' (c.π.app j) (comodOfIsLimit_coact_whiskerLeft_π (F := K ⋙ Comod.forget B)
          (fun j ↦ (K.obj j).comod)
          (fun _ _ f ↦ IsComodHom.coact_hom (B := B) (f := (K.map f).hom)) hc j)
      naturality _ _ f := Comod.hom_ext ((Category.id_comp _).trans (c.w f).symm) }

/-- The underlying object of the point of `comodConeOfIsLimit hc` is `c.pt`. -/
@[simp] theorem comodConeOfIsLimit_pt_X : (comodConeOfIsLimit hc).pt.X = c.pt := rfl

/-- The comodule structure on `(comodConeOfIsLimit hc).pt` is `comodOfIsLimit`. -/
@[simp] theorem comodConeOfIsLimit_pt_comod :
    (comodConeOfIsLimit hc).pt.comod =
      comodOfIsLimit (F := K ⋙ Comod.forget B) (fun j ↦ (K.obj j).comod)
        (fun _ _ f ↦ IsComodHom.coact_hom (B := B) (f := (K.map f).hom)) hc := rfl

/-- The underlying legs of `comodConeOfIsLimit hc` are those of `c`. -/
@[simp] theorem comodConeOfIsLimit_π_app_hom (j : J) :
    ((comodConeOfIsLimit hc).π.app j).hom = c.π.app j := rfl

/-- Forgetting the left `B`-comodule structure from `comodConeOfIsLimit hc` recovers `c`. -/
noncomputable def comodForgetMapConeOfIsLimitIso :
    (Comod.forget B).mapCone (comodConeOfIsLimit hc) ≅ c :=
  Cone.ext (Iso.refl c.pt) fun _ ↦ (Category.id_comp _).symm

/-- The cone isomorphism `comodForgetMapConeOfIsLimitIso hc` acts as `𝟙 c.pt`. -/
@[simp] theorem comodForgetMapConeOfIsLimitIso_hom_hom :
    (comodForgetMapConeOfIsLimitIso hc).hom.hom = 𝟙 c.pt := (rfl)

/-- `comodConeOfIsLimit hc` is a limit cone in `Comod B`. -/
noncomputable def comodIsLimitConeOfIsLimit : IsLimit (comodConeOfIsLimit hc) where
  lift s :=
    Comod.Hom.mk' (hc.lift ((Comod.forget B).mapCone s)) (by
      refine hc.hom_ext_whiskerLeft (U := B) fun j ↦ ?_
      let f : s.pt.X ⟶ c.pt := hc.lift ((Comod.forget B).mapCone s)
      let πj : c.pt ⟶ (K.obj j).X := c.π.app j
      have hfac : f ≫ πj = (s.π.app j).hom := hc.fac ((Comod.forget B).mapCone s) j
      have hleg : s.pt.comod.coact ≫ B ◁ (s.π.app j).hom =
          (s.π.app j).hom ≫ (K.obj j).comod.coact :=
        IsComodHom.coact_hom (B := B) (f := (s.π.app j).hom)
      let coact : c.pt ⟶ B ⊗ c.pt := (comodOfIsLimit (F := K ⋙ Comod.forget B)
        (fun j ↦ (K.obj j).comod)
        (fun _ _ f ↦ IsComodHom.coact_hom (B := B) (f := (K.map f).hom)) hc).coact
      have hlim : coact ≫ B ◁ πj = πj ≫ (K.obj j).comod.coact :=
        comodOfIsLimit_coact_whiskerLeft_π (F := K ⋙ Comod.forget B) (fun j ↦ (K.obj j).comod)
          (fun _ _ f ↦ IsComodHom.coact_hom (B := B) (f := (K.map f).hom)) hc j
      change (s.pt.comod.coact ≫ B ◁ f) ≫ B ◁ πj = (f ≫ coact) ≫ B ◁ πj
      rw [Category.assoc, ← whiskerLeft_comp, hfac, hleg, ← hfac, Category.assoc, ← hlim,
        ← Category.assoc])
  fac s j := Comod.hom_ext (hc.fac ((Comod.forget B).mapCone s) j)
  uniq s m hm :=
    Comod.hom_ext (hc.uniq ((Comod.forget B).mapCone s) m.hom fun j ↦
      congrArg Comod.Hom.hom (hm j))

/-- The universal lift in `Comod B` computes on underlying morphisms via `hc.lift`. -/
@[simp] theorem comodIsLimitConeOfIsLimit_lift_hom (s : Cone K) :
    ((comodIsLimitConeOfIsLimit hc).lift s).hom = hc.lift ((Comod.forget B).mapCone s) := (rfl)

/-- `Comod.forget B` creates every limit of `K : J ⥤ Comod B` preserved by left tensoring with all
objects `U : C`. Exposed as a `def` rather than a global instance. -/
@[instance_reducible]
noncomputable def comodForgetCreatesLimit : CreatesLimit K (Comod.forget B) :=
  createsLimitOfReflectsIso fun _ hc ↦
    { liftedCone := comodConeOfIsLimit hc
      validLift := comodForgetMapConeOfIsLimitIso hc
      makesLimit := comodIsLimitConeOfIsLimit hc }

/-- Bridge between `Comod B` limits and `HalfBraiding.ofIsLimit`: `Comod.forget B` maps
`comodConeOfIsLimit hc` isomorphically to `c`, `c.pt` carries both `comodOfIsLimit` and
`HalfBraiding.ofIsLimit`, every projection `c.π.app j` is both `IsComodHom B` and intertwines
`HalfBraiding.ofIsLimit` with `b j`, and both structures on `c.pt` are uniquely determined. -/
theorem comodForget_preserves_halfBraidingLimits
    (b : ∀ j, HalfBraiding ((K.obj j).X))
    (hb : ∀ ⦃i j : J⦄ (f : i ⟶ j) (U : C),
      (K.map f).hom ▷ U ≫ ((b j).β U).hom = ((b i).β U).hom ≫ U ◁ (K.map f).hom)
    [∀ U : C, PreservesLimit (K ⋙ Comod.forget B) (tensorRight U)] :
    let cB := comodConeOfIsLimit hc
    let bLim := HalfBraiding.ofIsLimit (F := K ⋙ Comod.forget B) b hb hc
    Nonempty (CreatesLimit K (Comod.forget B)) ∧
    Nonempty (IsLimit cB) ∧
    (comodForgetMapConeOfIsLimitIso hc).hom.hom = 𝟙 c.pt ∧
    (∀ j, @IsComodHom C _ _ B _ c.pt (K.obj j).X cB.pt.comod (K.obj j).comod (c.π.app j)) ∧
    (∀ j U, (bLim.β U).hom ≫ U ◁ c.π.app j = c.π.app j ▷ U ≫ ((b j).β U).hom) ∧
    (∀ (cm' : ComodObj B c.pt),
      (∀ j, cm'.coact ≫ B ◁ c.π.app j = c.π.app j ≫ (K.obj j).comod.coact) →
      cm' = cB.pt.comod) ∧
    (∀ (b' : HalfBraiding c.pt),
      (∀ j U, (b'.β U).hom ≫ U ◁ c.π.app j = c.π.app j ▷ U ≫ ((b j).β U).hom) →
      b' = bLim) :=
  ⟨⟨comodForgetCreatesLimit (K := K)⟩, ⟨comodIsLimitConeOfIsLimit hc⟩,
    comodForgetMapConeOfIsLimitIso_hom_hom hc,
    fun j ↦ ((comodConeOfIsLimit hc).π.app j).isComodHom,
    fun j U ↦ HalfBraiding.ofIsLimit_β_hom_whiskerLeft_π (F := K ⋙ Comod.forget B) b hb hc U j,
    fun cm' hcm' ↦ comodOfIsLimit_unique (F := K ⋙ Comod.forget B) (fun j ↦ (K.obj j).comod)
      (fun _ _ f ↦ IsComodHom.coact_hom (B := B) (f := (K.map f).hom)) hc cm' hcm',
    fun b' hb' ↦ halfBraiding_ofIsLimit_unique (F := K ⋙ Comod.forget B) b hb hc b' hb'⟩

end BundledComodLimits

end ComodLimits

/-! ### 4. Yetter–Drinfeld Modules, `Center (Mod C B)`, and Schauenburg's Braided Hopf Bimodules -/

section YetterDrinfeldAndHopfBimod

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

section PrebraidingToCenter

variable {B : C} [BimonObj B]

attribute [local instance] Mod.instMonoidalCategory

/-- For `X : YetterDrinfeld B` and `U : Mod C B`, `YetterDrinfeldObj.prebraiding B X.V U.X` is a
morphism in `Mod C B`. -/
@[expose] def yetterDrinfeldPrebraidingMod (X : YetterDrinfeld B) (U : Mod C B) :
    (YetterDrinfeld.toMod B).obj X ⊗ U ⟶ U ⊗ (YetterDrinfeld.toMod B).obj X :=
  @Mod.Hom.mk C _ _ C _ _ B _ ((YetterDrinfeld.toMod B).obj X ⊗ U)
    (U ⊗ (YetterDrinfeld.toMod B).obj X) (YetterDrinfeldObj.prebraiding B X.V U.X)
    (YetterDrinfeldObj.isModHom_prebraiding X.V U.X)

/-- The underlying `C`-morphism of `yetterDrinfeldPrebraidingMod X U`. -/
@[simp] theorem yetterDrinfeldPrebraidingMod_hom (X : YetterDrinfeld B) (U : Mod C B) :
    (yetterDrinfeldPrebraidingMod X U).hom = YetterDrinfeldObj.prebraiding B X.V U.X := rfl

/-- Unitality of `yetterDrinfeldPrebraidingMod` at `U = 𝟙_ (Mod C B)`. -/
theorem yetterDrinfeld_prebraiding_unit (X : YetterDrinfeld B) :
    yetterDrinfeldPrebraidingMod X (𝟙_ (Mod C B)) =
      (ρ_ ((YetterDrinfeld.toMod B).obj X)).hom ≫ (λ_ ((YetterDrinfeld.toMod B).obj X)).inv := by
  ext
  change @YetterDrinfeldObj.prebraiding C _ _ _ B _ X.V (𝟙_ C) _ (ModObj.tensorUnit B) =
    (ρ_ X.V).hom ≫ (λ_ X.V).inv
  rw [YetterDrinfeldObj.prebraiding_def, braiding_tensorUnit_right, ModObj.tensorUnit_smul]
  calc ComodObj.coact (B := B) (X := X.V) ▷ 𝟙_ C ≫ (α_ B X.V (𝟙_ C)).hom ≫
        B ◁ ((ρ_ X.V).hom ≫ (λ_ X.V).inv) ≫ (α_ B (𝟙_ C) X.V).inv ≫
        (ε[B] ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) ▷ X.V
    _ = (ρ_ X.V).hom ≫ ComodObj.coact (B := B) (X := X.V) ≫ ε[B] ▷ X.V := by monoidal
    _ = (ρ_ X.V).hom ≫ (λ_ X.V).inv := by rw [ComodObj.counit_coact]

/-- Monoidality (right hexagon law) of `yetterDrinfeldPrebraidingMod` in `Mod C B`. -/
theorem yetterDrinfeld_prebraiding_monoidal (X : YetterDrinfeld B) (U U' : Mod C B) :
    yetterDrinfeldPrebraidingMod X (U ⊗ U') =
      (α_ _ _ _).inv ≫ yetterDrinfeldPrebraidingMod X U ▷ U' ≫ (α_ _ _ _).hom ≫
        U ◁ yetterDrinfeldPrebraidingMod X U' ≫ (α_ _ _ _).inv := by
  ext
  change @YetterDrinfeldObj.prebraiding C _ _ _ B _ X.V (U.X ⊗ U'.X) _
      (ModObj.tensorObj B U.X U'.X) =
    (α_ X.V U.X U'.X).inv ≫ YetterDrinfeldObj.prebraiding B X.V U.X ▷ U'.X ≫
      (α_ U.X X.V U'.X).hom ≫ U.X ◁ YetterDrinfeldObj.prebraiding B X.V U'.X ≫
      (α_ U.X U'.X X.V).inv
  have h := YetterDrinfeldObj.prebraiding_tensor_right (B := B) X.V U.X U'.X
  rw [← Iso.inv_comp_eq] at h; exact h.symm

/-- Naturality of `yetterDrinfeldPrebraidingMod` in `U : Mod C B`. -/
theorem yetterDrinfeld_prebraiding_naturality (X : YetterDrinfeld B) {U U' : Mod C B}
    (f : U ⟶ U') :
    (YetterDrinfeld.toMod B).obj X ◁ f ≫ yetterDrinfeldPrebraidingMod X U' =
      yetterDrinfeldPrebraidingMod X U ≫ f ▷ (YetterDrinfeld.toMod B).obj X := by
  ext; have _ : IsModHom B f.hom := f.isModHom
  exact YetterDrinfeldObj.prebraiding_naturality_right (B := B) X.V f.hom

private lemma isModHom_inv {M N : C} [ModObj B M] [ModObj B N] (f : M ⟶ N)
    [IsModHom B f] [IsIso f] : IsModHom B (inv f) where
  smul_hom := by
    have hsmul : γ[B,M] ≫ f = B ◁ f ≫ γ[B,N] := IsModHom.smul_hom (A := B) (f := f)
    change γ[B,N] ≫ inv f = B ◁ inv f ≫ γ[B,M]
    rw [← cancel_mono f, Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.assoc,
      hsmul, ← whiskerLeft_comp_assoc, IsIso.inv_hom_id, whiskerLeft_id, Category.id_comp]

private lemma isIso_yetterDrinfeldPrebraidingMod (X : YetterDrinfeld B) (U : Mod C B)
    [hIso : IsIso (YetterDrinfeldObj.prebraiding B X.V U.X)] :
    IsIso (yetterDrinfeldPrebraidingMod X U) := by
  let _ : ModObj B (X.V ⊗ U.X) := ModObj.tensorObj B X.V U.X
  let _ : ModObj B (U.X ⊗ X.V) := ModObj.tensorObj B U.X X.V
  have hmod : IsModHom B (YetterDrinfeldObj.prebraiding B X.V U.X) :=
    YetterDrinfeldObj.isModHom_prebraiding X.V U.X
  have hinv : IsModHom B (@inv _ _ _ _ (YetterDrinfeldObj.prebraiding B X.V U.X) hIso) :=
    @isModHom_inv C _ _ _ B _ _ _ _ _ (YetterDrinfeldObj.prebraiding B X.V U.X) hmod hIso
  refine ⟨⟨@Mod.Hom.mk C _ _ C _ _ B _ (U ⊗ (YetterDrinfeld.toMod B).obj X)
      ((YetterDrinfeld.toMod B).obj X ⊗ U)
      (@inv _ _ _ _ (YetterDrinfeldObj.prebraiding B X.V U.X) hIso) hinv, ?_, ?_⟩⟩
  · ext; exact @IsIso.hom_inv_id _ _ _ _ _ hIso
  · ext; exact @IsIso.inv_hom_id _ _ _ _ _ hIso

/-- Canonical `HalfBraiding` in `Mod C B` attached to `X : YetterDrinfeld B` whose pre-braiding
with every left `B`-module is invertible. -/
noncomputable def yetterDrinfeldHalfBraiding (X : YetterDrinfeld B)
    (hIso : ∀ U : Mod C B, IsIso (YetterDrinfeldObj.prebraiding B X.V U.X)) :
    HalfBraiding ((YetterDrinfeld.toMod B).obj X) where
  β U :=
    let _ := hIso U; let _ := isIso_yetterDrinfeldPrebraidingMod X U
    asIso (yetterDrinfeldPrebraidingMod X U)
  monoidal U U' := yetterDrinfeld_prebraiding_monoidal X U U'
  naturality f := yetterDrinfeld_prebraiding_naturality X f

/-- Forward component of `yetterDrinfeldHalfBraiding X hIso`. -/
@[simp] theorem yetterDrinfeldHalfBraiding_β_hom (X : YetterDrinfeld B)
    (hIso : ∀ U : Mod C B, IsIso (YetterDrinfeldObj.prebraiding B X.V U.X)) (U : Mod C B) :
    ((yetterDrinfeldHalfBraiding X hIso).β U).hom = yetterDrinfeldPrebraidingMod X U := (rfl)

/-- Canonical object in `Center (Mod C B)` attached to `X : YetterDrinfeld B` with invertible
pre-braiding on `Mod C B`. -/
@[expose] noncomputable def yetterDrinfeldToCenterObj (X : YetterDrinfeld B)
    (hIso : ∀ U : Mod C B, IsIso (YetterDrinfeldObj.prebraiding B X.V U.X)) :
    Center (Mod C B) :=
  ⟨(YetterDrinfeld.toMod B).obj X, yetterDrinfeldHalfBraiding X hIso⟩

/-- The underlying `Mod C B` object of `yetterDrinfeldToCenterObj X hIso`. -/
@[simp] theorem yetterDrinfeldToCenterObj_fst (X : YetterDrinfeld B)
    (hIso : ∀ U : Mod C B, IsIso (YetterDrinfeldObj.prebraiding B X.V U.X)) :
    (yetterDrinfeldToCenterObj X hIso).1 = (YetterDrinfeld.toMod B).obj X := rfl

/-- The half-braiding of `yetterDrinfeldToCenterObj X hIso` has underlying `C`-morphism
`YetterDrinfeldObj.prebraiding B X.V U.X`. -/
@[simp] theorem yetterDrinfeldToCenterObj_β_hom_hom (X : YetterDrinfeld B)
    (hIso : ∀ U : Mod C B, IsIso (YetterDrinfeldObj.prebraiding B X.V U.X)) (U : Mod C B) :
    (((yetterDrinfeldToCenterObj X hIso).2.β U).hom).hom =
      YetterDrinfeldObj.prebraiding B X.V U.X := by
  change (((yetterDrinfeldHalfBraiding X hIso).β U).hom).hom = _
  rw [yetterDrinfeldHalfBraiding_β_hom]; rfl

/-- Functorial action of `yetterDrinfeldToCenterObj` on morphisms in `YetterDrinfeld B`. -/
def yetterDrinfeldToCenterMap {X Y : YetterDrinfeld B}
    (hX : ∀ U : Mod C B, IsIso (YetterDrinfeldObj.prebraiding B X.V U.X))
    (hY : ∀ U : Mod C B, IsIso (YetterDrinfeldObj.prebraiding B Y.V U.X)) (f : X ⟶ Y) :
    yetterDrinfeldToCenterObj X hX ⟶ yetterDrinfeldToCenterObj Y hY where
  f := (YetterDrinfeld.toMod B).map f
  comm U := by
    ext
    change f.hom ▷ U.X ≫ (((yetterDrinfeldHalfBraiding Y hY).β U).hom).hom =
      (((yetterDrinfeldHalfBraiding X hX).β U).hom).hom ≫ U.X ◁ f.hom
    rw [yetterDrinfeldHalfBraiding_β_hom, yetterDrinfeldHalfBraiding_β_hom,
      yetterDrinfeldPrebraidingMod_hom, yetterDrinfeldPrebraidingMod_hom]
    exact YetterDrinfeldObj.prebraiding_naturality_left (B := B) f.hom U.X

/-- Underlying `Mod C B`-morphism of `yetterDrinfeldToCenterMap`. -/
@[simp] theorem yetterDrinfeldToCenterMap_f {X Y : YetterDrinfeld B}
    (hX : ∀ U : Mod C B, IsIso (YetterDrinfeldObj.prebraiding B X.V U.X))
    (hY : ∀ U : Mod C B, IsIso (YetterDrinfeldObj.prebraiding B Y.V U.X)) (f : X ⟶ Y) :
    (yetterDrinfeldToCenterMap hX hY f).f = (YetterDrinfeld.toMod B).map f := (rfl)

/-- `yetterDrinfeldToCenterMap` preserves identities. -/
theorem yetterDrinfeldToCenterMap_id (X : YetterDrinfeld B)
    (hX : ∀ U : Mod C B, IsIso (YetterDrinfeldObj.prebraiding B X.V U.X)) :
    yetterDrinfeldToCenterMap hX hX (𝟙 X) = 𝟙 (yetterDrinfeldToCenterObj X hX) := by
  ext; simp [yetterDrinfeldToCenterMap_f]

/-- `yetterDrinfeldToCenterMap` preserves compositions. -/
theorem yetterDrinfeldToCenterMap_comp {X Y Z : YetterDrinfeld B}
    (hX : ∀ U : Mod C B, IsIso (YetterDrinfeldObj.prebraiding B X.V U.X))
    (hY : ∀ U : Mod C B, IsIso (YetterDrinfeldObj.prebraiding B Y.V U.X))
    (hZ : ∀ U : Mod C B, IsIso (YetterDrinfeldObj.prebraiding B Z.V U.X))
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    yetterDrinfeldToCenterMap hX hZ (f ≫ g) =
      yetterDrinfeldToCenterMap hX hY f ≫ yetterDrinfeldToCenterMap hY hZ g := by
  ext; simp [yetterDrinfeldToCenterMap_f]

/-- When `Mod C B` is left rigid, every `X : YetterDrinfeld B` yields a `HalfBraiding` via
`HalfBraiding.ofHom` without assuming invertibility of the pre-braiding. -/
def yetterDrinfeldHalfBraidingOfLeftRigid [LeftRigidCategory (Mod C B)]
    (X : YetterDrinfeld B) : HalfBraiding ((YetterDrinfeld.toMod B).obj X) :=
  HalfBraiding.ofHom (yetterDrinfeld_prebraiding_unit X)
    (yetterDrinfeld_prebraiding_monoidal X) (yetterDrinfeld_prebraiding_naturality X)

/-- Forward component of `yetterDrinfeldHalfBraidingOfLeftRigid X`. -/
@[simp] theorem yetterDrinfeldHalfBraidingOfLeftRigid_β_hom [LeftRigidCategory (Mod C B)]
    (X : YetterDrinfeld B) (U : Mod C B) :
    ((yetterDrinfeldHalfBraidingOfLeftRigid X).β U).hom = yetterDrinfeldPrebraidingMod X U :=
  HalfBraiding.ofHom_β_hom (yetterDrinfeld_prebraiding_unit X)
    (yetterDrinfeld_prebraiding_monoidal X) (yetterDrinfeld_prebraiding_naturality X) U

/-- Canonical functor `YetterDrinfeld B ⥤ Center (Mod C B)` when `Mod C B` is left rigid. -/
def yetterDrinfeldToCenterOfLeftRigid [LeftRigidCategory (Mod C B)] :
    YetterDrinfeld B ⥤ Center (Mod C B) where
  obj X := ⟨(YetterDrinfeld.toMod B).obj X, yetterDrinfeldHalfBraidingOfLeftRigid X⟩
  map f :=
    { f := (YetterDrinfeld.toMod B).map f
      comm U := by
        ext
        change f.hom ▷ U.X ≫ (((yetterDrinfeldHalfBraidingOfLeftRigid _).β U).hom).hom =
          (((yetterDrinfeldHalfBraidingOfLeftRigid _).β U).hom).hom ≫ U.X ◁ f.hom
        rw [yetterDrinfeldHalfBraidingOfLeftRigid_β_hom,
          yetterDrinfeldHalfBraidingOfLeftRigid_β_hom,
          yetterDrinfeldPrebraidingMod_hom, yetterDrinfeldPrebraidingMod_hom]
        exact YetterDrinfeldObj.prebraiding_naturality_left (B := B) f.hom U.X }
  map_id X := by ext; rfl
  map_comp f g := by ext; rfl

/-- `yetterDrinfeldToCenterOfLeftRigid` agrees on objects with `yetterDrinfeldToCenterObj`. -/
theorem yetterDrinfeldToCenterOfLeftRigid_obj_eq [LeftRigidCategory (Mod C B)]
    (X : YetterDrinfeld B)
    (hIso : ∀ U : Mod C B, IsIso (YetterDrinfeldObj.prebraiding B X.V U.X)) :
    (yetterDrinfeldToCenterOfLeftRigid (B := B)).obj X = yetterDrinfeldToCenterObj X hIso := by
  have heq : yetterDrinfeldHalfBraidingOfLeftRigid X = yetterDrinfeldHalfBraiding X hIso :=
    halfBraiding_ext fun U ↦ by
      rw [yetterDrinfeldHalfBraidingOfLeftRigid_β_hom, yetterDrinfeldHalfBraiding_β_hom]
  change (⟨(YetterDrinfeld.toMod B).obj X, yetterDrinfeldHalfBraidingOfLeftRigid X⟩ :
      Center (Mod C B)) = ⟨(YetterDrinfeld.toMod B).obj X, yetterDrinfeldHalfBraiding X hIso⟩
  rw [heq]

end PrebraidingToCenter

/-! ### 5. Tensor Product of Left Comodules and Schauenburg's Free Braided Hopf Bimodule -/

section Schauenburg

variable {B : C} [BimonObj B]

private lemma comodTensor_counit_coact (X Y : C) [ComodObj B X] [ComodObj B Y] :
    ((ComodObj.coact (B := B) (X := X) ⊗ₘ ComodObj.coact (B := B) (X := Y)) ≫
        tensorμ B X B Y ≫ μ[B] ▷ (X ⊗ Y)) ≫ ε[B] ▷ (X ⊗ Y) = (λ_ (X ⊗ Y)).inv := by
  simp only [Category.assoc]
  rw [← comp_whiskerRight, Bimon.mul_counit, comp_whiskerRight]
  have hnat : tensorμ B X B Y ≫ ((ε[B] ⊗ₘ ε[B]) ▷ (X ⊗ Y)) =
      ((ε[B] ▷ X) ⊗ₘ (ε[B] ▷ Y)) ≫ tensorμ (𝟙_ C) X (𝟙_ C) Y := by
    rw [← tensorHom_id, ← tensorHom_id, ← tensorHom_id, tensorμ_natural, id_tensorHom_id]
  have hleft : ((λ_ X).hom ⊗ₘ (λ_ Y).hom) ≫ (λ_ (X ⊗ Y)).inv =
      tensorμ (𝟙_ C) X (𝟙_ C) Y ≫ ((λ_ (𝟙_ C)).hom ▷ (X ⊗ Y)) := by
    rw [leftUnitor_monoidal, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [reassoc_of% hnat, tensorHom_comp_tensorHom_assoc, ComodObj.counit_coact,
    ComodObj.counit_coact, ← hleft, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id,
    Iso.inv_hom_id, id_tensorHom_id, Category.id_comp]

private lemma comodTensor_coact_coact (X Y : C) [ComodObj B X] [ComodObj B Y] :
    ((ComodObj.coact (B := B) (X := X) ⊗ₘ ComodObj.coact (B := B) (X := Y)) ≫
        tensorμ B X B Y ≫ μ[B] ▷ (X ⊗ Y)) ≫ Δ[B] ▷ (X ⊗ Y) =
      ((ComodObj.coact (B := B) (X := X) ⊗ₘ ComodObj.coact (B := B) (X := Y)) ≫
        tensorμ B X B Y ≫ μ[B] ▷ (X ⊗ Y)) ≫
      B ◁ ((ComodObj.coact (B := B) (X := X) ⊗ₘ ComodObj.coact (B := B) (X := Y)) ≫
        tensorμ B X B Y ≫ μ[B] ▷ (X ⊗ Y)) ≫ (α_ B B (X ⊗ Y)).inv := by
  let δX : X ⟶ B ⊗ X := ComodObj.coact (B := B) (X := X)
  let δY : Y ⟶ B ⊗ Y := ComodObj.coact (B := B) (X := Y)
  simp only [Category.assoc]
  rw [← comp_whiskerRight, BimonObj.mul_comul, comp_whiskerRight, comp_whiskerRight]
  have hnat₁ : tensorμ B X B Y ≫ ((Δ[B] ⊗ₘ Δ[B]) ▷ (X ⊗ Y)) =
      ((Δ[B] ▷ X) ⊗ₘ (Δ[B] ▷ Y)) ≫ tensorμ (B ⊗ B) X (B ⊗ B) Y := by
    rw [← tensorHom_id, ← tensorHom_id, ← tensorHom_id, tensorμ_natural, id_tensorHom_id]
  have hassoc : ((α_ B B X).inv ⊗ₘ (α_ B B Y).inv) ≫ tensorμ (B ⊗ B) X (B ⊗ B) Y ≫
      tensorμ B B B B ▷ (X ⊗ Y) = tensorμ B (B ⊗ X) B (B ⊗ Y) ≫
      (B ⊗ B) ◁ tensorμ B X B Y ≫ (α_ (B ⊗ B) (B ⊗ B) (X ⊗ Y)).inv := by
    rw [← Category.assoc (tensorμ B (B ⊗ X) B (B ⊗ Y))]
    refine (Iso.eq_comp_inv _).mpr ?_
    simp only [Category.assoc, associator_monoidal]
    rw [tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Iso.inv_hom_id,
      id_tensorHom_id, Category.id_comp]
  have hnat₂ : ((B ◁ δX) ⊗ₘ (B ◁ δY)) ≫ tensorμ B (B ⊗ X) B (B ⊗ Y) =
      tensorμ B X B Y ≫ (B ⊗ B) ◁ (δX ⊗ₘ δY) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorμ_natural, id_tensorHom_id, id_tensorHom]
  have htail : (α_ (B ⊗ B) (B ⊗ B) (X ⊗ Y)).inv ≫ (μ[B] ⊗ₘ μ[B]) ▷ (X ⊗ Y) =
      ((B ⊗ B) ◁ (μ[B] ▷ (X ⊗ Y))) ≫ (μ[B] ▷ (B ⊗ (X ⊗ Y))) ≫ (α_ B B (X ⊗ Y)).inv := by
    rw [← tensorHom_id, ← associator_inv_naturality, tensorHom_def', tensorHom_id, Category.assoc]
  have hswap : ((B ⊗ B) ◁ (((δX ⊗ₘ δY) ≫ tensorμ B X B Y) ≫ μ[B] ▷ (X ⊗ Y))) ≫
      μ[B] ▷ (B ⊗ (X ⊗ Y)) =
      μ[B] ▷ (X ⊗ Y) ≫ B ◁ (((δX ⊗ₘ δY) ≫ tensorμ B X B Y) ≫ μ[B] ▷ (X ⊗ Y)) := by
    rw [← whisker_exchange]
  rw [reassoc_of% hnat₁, tensorHom_comp_tensorHom_assoc, ComodObj.coact_coact,
    ComodObj.coact_coact, ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom,
    Category.assoc, Category.assoc, reassoc_of% hassoc, reassoc_of% hnat₂,
    ← whiskerLeft_comp_assoc, htail,
    ← Category.assoc ((B ⊗ B) ◁ ((δX ⊗ₘ δY) ≫ tensorμ B X B Y)), ← whiskerLeft_comp,
    ← Category.assoc _ (μ[B] ▷ (B ⊗ (X ⊗ Y))), hswap, Category.assoc, Category.assoc]

variable (B) in
/-- Tensor product of two left `B`-comodules over a braided bimonoid `B`, with diagonal coaction
`(coact ⊗ₘ coact) ≫ tensorμ B X B Y ≫ μ[B] ▷ (X ⊗ Y)`. -/
@[instance_reducible]
def comodTensorObj (X Y : C) [ComodObj B X] [ComodObj B Y] : ComodObj B (X ⊗ Y) where
  coact := (ComodObj.coact (B := B) (X := X) ⊗ₘ ComodObj.coact (B := B) (X := Y)) ≫
    tensorμ B X B Y ≫ μ[B] ▷ (X ⊗ Y)
  counit_coact := comodTensor_counit_coact X Y
  coact_coact := comodTensor_coact_coact X Y

variable (B) in
/-- Explicit formula for `(comodTensorObj B X Y).coact`. -/
@[simp] theorem comodTensorObj_coact (X Y : C) [ComodObj B X] [ComodObj B Y] :
    (comodTensorObj B X Y).coact =
      (ComodObj.coact (B := B) (X := X) ⊗ₘ ComodObj.coact (B := B) (X := Y)) ≫
        tensorμ B X B Y ≫ μ[B] ▷ (X ⊗ Y) := (rfl)

@[instance_reducible]
private def freeRightModObj (X : C) : RightModObj B (X ⊗ B) where
  rsmul := (α_ X B B).hom ≫ X ◁ μ[B]
  rsmul_one := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, MonObj.mul_one]; monoidal
  rsmul_mul := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, MonObj.mul_assoc_flip]; monoidal

@[instance_reducible]
private def cofreeRightComodObj (X : C) : RightComodObj B (X ⊗ B) where
  coaction := X ◁ Δ[B] ≫ (α_ X B B).inv
  coaction_counit := by
    rw [Category.assoc, ← associator_inv_naturality_right, ← whiskerLeft_comp_assoc,
      ComonObj.comul_counit]; monoidal
  coaction_comul := by
    rw [Category.assoc, ← associator_inv_naturality_right, ← whiskerLeft_comp_assoc,
      ComonObj.comul_assoc]; monoidal

attribute [local instance] ModObj.regular ComodObj.regular

private lemma schauenburg_middle_assoc (X : C) [ModObj B X] :
    (ModObj.tensorObj B X B).smul ▷ B ≫ (freeRightModObj (B := B) X).rsmul =
      (α_ B (X ⊗ B) B).hom ≫ B ◁ (freeRightModObj (B := B) X).rsmul ≫
        (ModObj.tensorObj B X B).smul := by
  let γX : B ⊗ X ⟶ X := γ[B,X]
  change (Δ[B] ▷ (X ⊗ B) ≫ tensorμ B B X B ≫ (γX ⊗ₘ μ[B])) ▷ B ≫ ((α_ X B B).hom ≫ X ◁ μ[B]) =
    (α_ B (X ⊗ B) B).hom ≫ B ◁ ((α_ X B B).hom ≫ X ◁ μ[B]) ≫
      (Δ[B] ▷ (X ⊗ B) ≫ tensorμ B B X B ≫ (γX ⊗ₘ μ[B]))
  dsimp [tensorμ]; rw [tensorHom_def γX μ[B]]
  calc _ = 𝟙 _ ⊗≫ Δ[B] ▷ (X ⊗ B) ▷ B ⊗≫ B ◁ (β_ B X).hom ▷ B ▷ B ⊗≫ γX ▷ (B ⊗ B) ▷ B ⊗≫
          X ◁ (μ[B] ▷ B ≫ μ[B]) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ Δ[B] ▷ (X ⊗ B) ▷ B ⊗≫ B ◁ (β_ B X).hom ▷ B ▷ B ⊗≫
          (γX ▷ (B ⊗ B ⊗ B) ≫ X ◁ (B ◁ μ[B])) ⊗≫ X ◁ μ[B] ⊗≫ 𝟙 _ := by
        rw [MonObj.mul_assoc]; monoidal
    _ = 𝟙 _ ⊗≫ Δ[B] ▷ (X ⊗ B) ▷ B ⊗≫ B ◁ ((β_ B X).hom ▷ (B ⊗ B) ≫ (X ⊗ B) ◁ μ[B]) ⊗≫
          γX ▷ (B ⊗ B) ⊗≫ X ◁ μ[B] ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange γX (B ◁ μ[B])]; monoidal
    _ = 𝟙 _ ⊗≫ (Δ[B] ▷ (X ⊗ B ⊗ B) ≫ (B ⊗ B) ◁ (X ◁ μ[B])) ⊗≫
          B ◁ (β_ B X).hom ▷ B ⊗≫ γX ▷ (B ⊗ B) ⊗≫ X ◁ μ[B] ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (β_ B X).hom μ[B]]; monoidal
    _ = _ := by rw [← whisker_exchange Δ[B] (X ◁ μ[B])]; monoidal

private lemma schauenburg_middle_coassoc (X : C) [ComodObj B X] :
    (comodTensorObj B X B).coact ≫ B ◁ (cofreeRightComodObj (B := B) X).coaction =
      (cofreeRightComodObj (B := B) X).coaction ≫ (comodTensorObj B X B).coact ▷ B ≫
        (α_ B (X ⊗ B) B).hom := by
  let δX : X ⟶ B ⊗ X := ComodObj.coact (B := B) (X := X)
  change ((δX ⊗ₘ Δ[B]) ≫ tensorμ B X B B ≫ μ[B] ▷ (X ⊗ B)) ≫ B ◁ (X ◁ Δ[B] ≫ (α_ X B B).inv) =
    (X ◁ Δ[B] ≫ (α_ X B B).inv) ≫ ((δX ⊗ₘ Δ[B]) ≫ tensorμ B X B B ≫ μ[B] ▷ (X ⊗ B)) ▷ B ≫
      (α_ B (X ⊗ B) B).hom
  dsimp [tensorμ]; rw [tensorHom_def δX Δ[B]]
  calc _ = 𝟙 _ ⊗≫ δX ▷ B ⊗≫ (B ⊗ X) ◁ Δ[B] ⊗≫ B ◁ (β_ X B).hom ▷ B ⊗≫
          (μ[B] ▷ (X ⊗ B) ≫ B ◁ (X ◁ Δ[B])) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ δX ▷ B ⊗≫ (B ⊗ X) ◁ Δ[B] ⊗≫ B ◁ ((β_ X B).hom ▷ B ≫ (B ⊗ X) ◁ Δ[B]) ⊗≫
          μ[B] ▷ (X ⊗ B ⊗ B) ⊗≫ 𝟙 _ := by rw [← whisker_exchange μ[B] (X ◁ Δ[B])]; monoidal
    _ = 𝟙 _ ⊗≫ δX ▷ B ⊗≫ (B ⊗ X) ◁ (Δ[B] ≫ B ◁ Δ[B]) ⊗≫ B ◁ (β_ X B).hom ▷ (B ⊗ B) ⊗≫
          μ[B] ▷ (X ⊗ B ⊗ B) ⊗≫ 𝟙 _ := by rw [← whisker_exchange (β_ X B).hom Δ[B]]; monoidal
    _ = 𝟙 _ ⊗≫ (δX ▷ B ≫ (B ⊗ X) ◁ Δ[B]) ⊗≫ (B ⊗ X) ◁ Δ[B] ▷ B ⊗≫
          B ◁ (β_ X B).hom ▷ (B ⊗ B) ⊗≫ μ[B] ▷ (X ⊗ B ⊗ B) ⊗≫ 𝟙 _ := by
        rw [ComonObj.comul_assoc]; monoidal
    _ = _ := by
        conv_lhs => rw [← whisker_exchange δX Δ[B]]
        monoidal

private lemma schauenburg_rsmul_coact (X : C) [ComodObj B X] :
    (freeRightModObj (B := B) X).rsmul ≫ (comodTensorObj B X B).coact =
      ((comodTensorObj B X B).coact ⊗ₘ Δ[B]) ≫ tensorμ B (X ⊗ B) B B ≫
        (μ[B] ⊗ₘ (freeRightModObj (B := B) X).rsmul) := by
  let δX : X ⟶ B ⊗ X := ComodObj.coact (B := B) (X := X)
  have hΔ : μ[B] ≫ Δ[B] = (Δ[B] ⊗ₘ Δ[B]) ≫ tensorμ B B B B ≫ (μ[B] ⊗ₘ μ[B]) :=
    BimonObj.mul_comul B
  change ((α_ X B B).hom ≫ X ◁ μ[B]) ≫ ((δX ⊗ₘ Δ[B]) ≫ tensorμ B X B B ≫ μ[B] ▷ (X ⊗ B)) =
    (((δX ⊗ₘ Δ[B]) ≫ tensorμ B X B B ≫ μ[B] ▷ (X ⊗ B)) ⊗ₘ Δ[B]) ≫ tensorμ B (X ⊗ B) B B ≫
      (μ[B] ⊗ₘ ((α_ X B B).hom ≫ X ◁ μ[B]))
  dsimp [tensorμ] at hΔ ⊢
  calc _ = 𝟙 _ ⊗≫ (X ◁ μ[B] ≫ δX ▷ B) ⊗≫ (B ⊗ X) ◁ Δ[B] ⊗≫ B ◁ (β_ X B).hom ▷ B ⊗≫
          μ[B] ▷ (X ⊗ B) ⊗≫ 𝟙 _ := by rw [tensorHom_def δX Δ[B]]; monoidal
    _ = 𝟙 _ ⊗≫ δX ▷ (B ⊗ B) ⊗≫ (B ⊗ X) ◁ (μ[B] ≫ Δ[B]) ⊗≫ B ◁ (β_ X B).hom ▷ B ⊗≫
          μ[B] ▷ (X ⊗ B) ⊗≫ 𝟙 _ := by rw [whisker_exchange δX μ[B]]; monoidal
    _ = 𝟙 _ ⊗≫ δX ▷ (B ⊗ B) ⊗≫ (B ⊗ X) ◁ (Δ[B] ⊗ₘ Δ[B]) ⊗≫ (B ⊗ X) ◁ B ◁ (β_ B B).hom ▷ B ⊗≫
          (B ⊗ X) ◁ (μ[B] ▷ (B ⊗ B)) ⊗≫ B ◁ ((X ⊗ B) ◁ μ[B] ≫ (β_ X B).hom ▷ B) ⊗≫
          μ[B] ▷ (X ⊗ B) ⊗≫ 𝟙 _ := by rw [hΔ, tensorHom_def μ[B] μ[B]]; monoidal
    _ = 𝟙 _ ⊗≫ δX ▷ (B ⊗ B) ⊗≫ (B ⊗ X) ◁ (Δ[B] ⊗ₘ Δ[B]) ⊗≫ (B ⊗ X) ◁ B ◁ (β_ B B).hom ▷ B ⊗≫
          B ◁ (X ◁ μ[B] ≫ (β_ X B).hom) ▷ (B ⊗ B) ⊗≫
          ((B ⊗ B) ◁ (X ◁ μ[B]) ≫ μ[B] ▷ (X ⊗ B)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (β_ X B).hom μ[B]]; monoidal
    _ = 𝟙 _ ⊗≫ δX ▷ (B ⊗ B) ⊗≫ (B ⊗ X) ◁ (Δ[B] ⊗ₘ Δ[B]) ⊗≫
          B ◁ ((X ⊗ B) ◁ (β_ B B).hom ≫ (β_ X B).hom ▷ (B ⊗ B)) ▷ B ⊗≫
          B ◁ B ◁ (β_ X B).hom ▷ (B ⊗ B) ⊗≫ (B ◁ μ[B] ≫ μ[B]) ▷ (X ⊗ B ⊗ B) ⊗≫
          B ◁ (X ◁ μ[B]) ⊗≫ 𝟙 _ := by
        rw [braiding_naturality_right X μ[B], braiding_tensor_right_hom X B B,
          whisker_exchange μ[B] (X ◁ μ[B])]; monoidal
    _ = 𝟙 _ ⊗≫ δX ▷ (B ⊗ B) ⊗≫ (B ⊗ X) ◁ (Δ[B] ▷ B) ⊗≫
          B ◁ ((X ⊗ B) ◁ (B ◁ Δ[B]) ≫ (β_ X B).hom ▷ (B ⊗ B ⊗ B)) ⊗≫
          B ◁ B ◁ ((α_ X B B).hom ≫ X ◁ (β_ B B).hom ≫ (α_ X B B).inv ≫
            (β_ X B).hom ▷ B ≫ (α_ B X B).hom) ▷ B ⊗≫
          (μ[B] ▷ B ≫ μ[B]) ▷ (X ⊗ B ⊗ B) ⊗≫ B ◁ (X ◁ μ[B]) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (β_ X B).hom (β_ B B).hom, MonObj.mul_assoc_flip,
          tensorHom_def Δ[B] Δ[B]]; monoidal
    _ = 𝟙 _ ⊗≫ δX ▷ (B ⊗ B) ⊗≫ (B ⊗ X) ◁ (Δ[B] ▷ B) ⊗≫ B ◁ (β_ X B).hom ▷ (B ⊗ B) ⊗≫
          ((B ⊗ B) ◁ ((X ⊗ B) ◁ Δ[B] ≫ (α_ (X ⊗ B) B B).inv ≫ (β_ (X ⊗ B) B).hom ▷ B) ≫
            μ[B] ▷ ((B ⊗ (X ⊗ B)) ⊗ B)) ⊗≫ μ[B] ▷ (X ⊗ B ⊗ B) ⊗≫ B ◁ (X ◁ μ[B]) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (β_ X B).hom (B ◁ Δ[B]), ← braiding_tensor_left_hom X B B]; monoidal
    _ = _ := by
        rw [whisker_exchange μ[B]
            ((X ⊗ B) ◁ Δ[B] ≫ (α_ (X ⊗ B) B B).inv ≫ (β_ (X ⊗ B) B).hom ▷ B),
          tensorHom_def ((δX ⊗ₘ Δ[B]) ≫ _) Δ[B], tensorHom_def δX Δ[B],
          tensorHom_def μ[B] ((α_ X B B).hom ≫ X ◁ μ[B])]; monoidal

private lemma schauenburg_rsmul_rcoact (X : C) :
    (freeRightModObj (B := B) X).rsmul ≫ (cofreeRightComodObj (B := B) X).coaction =
      ((cofreeRightComodObj (B := B) X).coaction ⊗ₘ Δ[B]) ≫ tensorμ (X ⊗ B) B B B ≫
        ((freeRightModObj (B := B) X).rsmul ⊗ₘ μ[B]) := by
  have hΔ : μ[B] ≫ Δ[B] = (Δ[B] ⊗ₘ Δ[B]) ≫ tensorμ B B B B ≫ (μ[B] ⊗ₘ μ[B]) :=
    BimonObj.mul_comul B
  change ((α_ X B B).hom ≫ X ◁ μ[B]) ≫ (X ◁ Δ[B] ≫ (α_ X B B).inv) =
    ((X ◁ Δ[B] ≫ (α_ X B B).inv) ⊗ₘ Δ[B]) ≫ tensorμ (X ⊗ B) B B B ≫
      (((α_ X B B).hom ≫ X ◁ μ[B]) ⊗ₘ μ[B])
  dsimp [tensorμ] at hΔ ⊢
  rw [Category.assoc, ← whiskerLeft_comp_assoc, hΔ,
    tensorHom_def (X ◁ Δ[B] ≫ (α_ X B B).inv) Δ[B],
    tensorHom_def ((α_ X B B).hom ≫ X ◁ μ[B]) μ[B],
    tensorHom_def Δ[B] Δ[B], tensorHom_def μ[B] μ[B]]; monoidal

private lemma schauenburg_smul_rcoact (X : C) [ModObj B X] :
    (ModObj.tensorObj B X B).smul ≫ (cofreeRightComodObj (B := B) X).coaction =
      (Δ[B] ⊗ₘ (cofreeRightComodObj (B := B) X).coaction) ≫ tensorμ B B (X ⊗ B) B ≫
        ((ModObj.tensorObj B X B).smul ⊗ₘ μ[B]) := by
  let γX : B ⊗ X ⟶ X := γ[B,X]
  have hΔ : μ[B] ≫ Δ[B] = (Δ[B] ⊗ₘ Δ[B]) ≫ tensorμ B B B B ≫ (μ[B] ⊗ₘ μ[B]) :=
    BimonObj.mul_comul B
  change (Δ[B] ▷ (X ⊗ B) ≫ tensorμ B B X B ≫ (γX ⊗ₘ μ[B])) ≫ (X ◁ Δ[B] ≫ (α_ X B B).inv) =
    (Δ[B] ⊗ₘ (X ◁ Δ[B] ≫ (α_ X B B).inv)) ≫ tensorμ B B (X ⊗ B) B ≫
      ((Δ[B] ▷ (X ⊗ B) ≫ tensorμ B B X B ≫ (γX ⊗ₘ μ[B])) ⊗ₘ μ[B])
  dsimp [tensorμ] at hΔ ⊢
  calc _ = 𝟙 _ ⊗≫ Δ[B] ▷ (X ⊗ B) ⊗≫ B ◁ (β_ B X).hom ▷ B ⊗≫ γX ▷ (B ⊗ B) ⊗≫
          X ◁ (μ[B] ≫ Δ[B]) ⊗≫ 𝟙 _ := by rw [tensorHom_def γX μ[B]]; monoidal
    _ = 𝟙 _ ⊗≫ Δ[B] ▷ (X ⊗ B) ⊗≫ B ◁ (β_ B X).hom ▷ B ⊗≫ (γX ▷ (B ⊗ B) ≫ X ◁ (Δ[B] ▷ B)) ⊗≫
          X ◁ ((B ⊗ B) ◁ Δ[B]) ⊗≫ X ◁ B ◁ (β_ B B).hom ▷ B ⊗≫ X ◁ (μ[B] ⊗ₘ μ[B]) ⊗≫ 𝟙 _ := by
        rw [hΔ, tensorHom_def Δ[B] Δ[B]]; monoidal
    _ = 𝟙 _ ⊗≫ Δ[B] ▷ (X ⊗ B) ⊗≫ B ◁ ((β_ B X).hom ≫ X ◁ Δ[B]) ▷ B ⊗≫
          (γX ▷ ((B ⊗ B) ⊗ B) ≫ X ◁ ((B ⊗ B) ◁ Δ[B])) ⊗≫ X ◁ B ◁ (β_ B B).hom ▷ B ⊗≫
          X ◁ (μ[B] ⊗ₘ μ[B]) ⊗≫ 𝟙 _ := by rw [← whisker_exchange γX (Δ[B] ▷ B)]; monoidal
    _ = 𝟙 _ ⊗≫ (Δ[B] ≫ B ◁ Δ[B]) ▷ (X ⊗ B) ⊗≫ B ◁ (β_ (B ⊗ B) X).hom ▷ B ⊗≫
          (B ⊗ X) ◁ ((B ⊗ B) ◁ Δ[B]) ⊗≫
          (γX ▷ (B ⊗ ((B ⊗ B) ⊗ B)) ≫ X ◁ (B ◁ ((β_ B B).hom ▷ B))) ⊗≫
          X ◁ (μ[B] ⊗ₘ μ[B]) ⊗≫ 𝟙 _ := by
        rw [← braiding_naturality_left Δ[B] X, ← whisker_exchange γX ((B ⊗ B) ◁ Δ[B])]; monoidal
    _ = 𝟙 _ ⊗≫ (Δ[B] ≫ Δ[B] ▷ B) ▷ (X ⊗ B) ⊗≫ B ◁ B ◁ (β_ B X).hom ▷ B ⊗≫
          B ◁ ((β_ B X).hom ▷ (B ⊗ B) ≫ (X ⊗ B) ◁ (B ◁ Δ[B])) ⊗≫
          (B ⊗ X) ◁ B ◁ ((β_ B B).hom ▷ B) ⊗≫ γX ▷ (B ⊗ B ⊗ B ⊗ B) ⊗≫
          X ◁ (μ[B] ⊗ₘ μ[B]) ⊗≫ 𝟙 _ := by
        rw [ComonObj.comul_assoc, braiding_tensor_left_hom B B X,
          ← whisker_exchange γX (B ◁ ((β_ B B).hom ▷ B))]; monoidal
    _ = 𝟙 _ ⊗≫ (Δ[B] ≫ Δ[B] ▷ B) ▷ (X ⊗ B) ⊗≫ B ◁ B ◁ ((β_ B X).hom ▷ B ≫ (X ⊗ B) ◁ Δ[B]) ⊗≫
          B ◁ ((β_ B X).hom ▷ ((B ⊗ B) ⊗ B) ≫ (X ⊗ B) ◁ ((β_ B B).hom ▷ B)) ⊗≫
          γX ▷ (B ⊗ B ⊗ B ⊗ B) ⊗≫ X ◁ (μ[B] ⊗ₘ μ[B]) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (β_ B X).hom (B ◁ Δ[B])]; monoidal
    _ = 𝟙 _ ⊗≫ Δ[B] ▷ (X ⊗ B) ⊗≫ ((Δ[B] ▷ B) ▷ (X ⊗ B) ≫ ((B ⊗ B) ⊗ B) ◁ (X ◁ Δ[B])) ⊗≫
          (B ⊗ B) ◁ (((α_ B X B).inv ≫ (β_ B X).hom ▷ B ≫ (α_ X B B).hom ≫
            X ◁ (β_ B B).hom ≫ (α_ X B B).inv) ▷ B) ⊗≫ B ◁ (β_ B X).hom ▷ (B ⊗ B ⊗ B) ⊗≫
          γX ▷ (B ⊗ B ⊗ B ⊗ B) ⊗≫ X ◁ (μ[B] ⊗ₘ μ[B]) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (β_ B X).hom Δ[B],
          ← whisker_exchange (β_ B X).hom ((β_ B B).hom ▷ B)]; monoidal
    _ = 𝟙 _ ⊗≫ Δ[B] ▷ (X ⊗ B) ⊗≫ (B ⊗ B) ◁ (X ◁ Δ[B]) ⊗≫
          (Δ[B] ▷ ((B ⊗ (X ⊗ B)) ⊗ B) ≫ (B ⊗ B) ◁ ((β_ B (X ⊗ B)).hom ▷ B)) ⊗≫
          B ◁ (β_ B X).hom ▷ (B ⊗ B ⊗ B) ⊗≫ γX ▷ (B ⊗ B ⊗ B ⊗ B) ⊗≫
          X ◁ (μ[B] ⊗ₘ μ[B]) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (Δ[B] ▷ B) (X ◁ Δ[B]), ← braiding_tensor_right_hom B X B]; monoidal
    _ = _ := by
        rw [← whisker_exchange Δ[B] ((β_ B (X ⊗ B)).hom ▷ B),
          tensorHom_def Δ[B] (X ◁ Δ[B] ≫ (α_ X B B).inv),
          tensorHom_def (Δ[B] ▷ (X ⊗ B) ≫ _ ≫ (γX ⊗ₘ μ[B])) μ[B],
          tensorHom_def γX μ[B], tensorHom_def μ[B] μ[B]]; monoidal

private lemma schauenburg_smul_coact_part1 (X : C) [YetterDrinfeldObj B X] :
    let γX : B ⊗ X ⟶ X := γ[B,X]
    let δX : X ⟶ B ⊗ X := ComodObj.coact (B := B) (X := X)
    (ModObj.tensorObj B X B).smul ≫ (comodTensorObj B X B).coact =
      𝟙 _ ⊗≫ Δ[B] ▷ (X ⊗ B) ⊗≫ B ◁ (β_ B X).hom ▷ B ⊗≫
        (Δ[B] ▷ X ≫ (α_ B B X).hom ≫ B ◁ (β_ B X).hom ≫ (α_ B X B).inv ≫
          γX ▷ B ≫ δX ▷ B ≫ (α_ B X B).hom ≫ B ◁ (β_ X B).hom ≫
          (α_ B B X).inv ≫ μ[B] ▷ X) ▷ (B ⊗ B) ⊗≫ (B ⊗ X) ◁ (B ◁ Δ[B]) ⊗≫
        (B ⊗ X) ◁ ((β_ B B).hom ▷ B) ⊗≫ B ◁ (β_ X B).hom ▷ (B ⊗ B) ⊗≫
        μ[B] ▷ (X ⊗ B ⊗ B) ⊗≫ B ◁ (X ◁ μ[B]) ⊗≫ 𝟙 _ := by
  intro γX δX
  have hΔ : μ[B] ≫ Δ[B] = (Δ[B] ⊗ₘ Δ[B]) ≫ tensorμ B B B B ≫ (μ[B] ⊗ₘ μ[B]) :=
    BimonObj.mul_comul B
  change (Δ[B] ▷ (X ⊗ B) ≫ tensorμ B B X B ≫ (γX ⊗ₘ μ[B])) ≫
      ((δX ⊗ₘ Δ[B]) ≫ tensorμ B X B B ≫ μ[B] ▷ (X ⊗ B)) = _
  dsimp [tensorμ] at hΔ ⊢
  calc _ = 𝟙 _ ⊗≫ Δ[B] ▷ (X ⊗ B) ⊗≫ B ◁ (β_ B X).hom ▷ B ⊗≫ γX ▷ (B ⊗ B) ⊗≫
          (X ◁ μ[B] ≫ δX ▷ B) ⊗≫ (B ⊗ X) ◁ Δ[B] ⊗≫ B ◁ (β_ X B).hom ▷ B ⊗≫
          μ[B] ▷ (X ⊗ B) ⊗≫ 𝟙 _ := by
        rw [tensorHom_def γX μ[B], tensorHom_def δX Δ[B]]; monoidal
    _ = 𝟙 _ ⊗≫ Δ[B] ▷ (X ⊗ B) ⊗≫ B ◁ (β_ B X).hom ▷ B ⊗≫ (γX ≫ δX) ▷ (B ⊗ B) ⊗≫
          (B ⊗ X) ◁ (μ[B] ≫ Δ[B]) ⊗≫ B ◁ (β_ X B).hom ▷ B ⊗≫ μ[B] ▷ (X ⊗ B) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange δX μ[B]]; monoidal
    _ = 𝟙 _ ⊗≫ Δ[B] ▷ (X ⊗ B) ⊗≫ B ◁ (β_ B X).hom ▷ B ⊗≫
          ((γX ≫ δX) ▷ (B ⊗ B) ≫ (B ⊗ X) ◁ (Δ[B] ▷ B)) ⊗≫ (B ⊗ X) ◁ ((B ⊗ B) ◁ Δ[B]) ⊗≫
          (B ⊗ X) ◁ B ◁ (β_ B B).hom ▷ B ⊗≫ (B ⊗ X) ◁ (μ[B] ▷ (B ⊗ B)) ⊗≫
          B ◁ ((X ⊗ B) ◁ μ[B] ≫ (β_ X B).hom ▷ B) ⊗≫ μ[B] ▷ (X ⊗ B) ⊗≫ 𝟙 _ := by
        rw [hΔ, tensorHom_def Δ[B] Δ[B], tensorHom_def μ[B] μ[B]]; monoidal
    _ = 𝟙 _ ⊗≫ Δ[B] ▷ (X ⊗ B) ⊗≫ B ◁ ((β_ B X).hom ≫ X ◁ Δ[B]) ▷ B ⊗≫
          (γX ≫ δX) ▷ ((B ⊗ B) ⊗ B) ⊗≫ (B ⊗ X) ◁ ((B ⊗ B) ◁ Δ[B]) ⊗≫
          (B ⊗ X) ◁ B ◁ (β_ B B).hom ▷ B ⊗≫ B ◁ (X ◁ μ[B] ≫ (β_ X B).hom) ▷ (B ⊗ B) ⊗≫
          ((B ⊗ B) ◁ (X ◁ μ[B]) ≫ μ[B] ▷ (X ⊗ B)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (γX ≫ δX) (Δ[B] ▷ B), whisker_exchange (β_ X B).hom μ[B]]; monoidal
    _ = 𝟙 _ ⊗≫ (Δ[B] ≫ B ◁ Δ[B]) ▷ (X ⊗ B) ⊗≫ B ◁ (β_ (B ⊗ B) X).hom ▷ B ⊗≫
          (γX ≫ δX) ▷ ((B ⊗ B) ⊗ B) ⊗≫ (B ⊗ X) ◁ ((B ⊗ B) ◁ Δ[B]) ⊗≫
          B ◁ ((X ⊗ B) ◁ (β_ B B).hom ≫ (β_ X B).hom ▷ (B ⊗ B)) ▷ B ⊗≫
          B ◁ B ◁ (β_ X B).hom ▷ (B ⊗ B) ⊗≫ (B ◁ μ[B] ≫ μ[B]) ▷ (X ⊗ B ⊗ B) ⊗≫
          B ◁ (X ◁ μ[B]) ⊗≫ 𝟙 _ := by
        rw [← braiding_naturality_left Δ[B] X, braiding_naturality_right X μ[B],
          braiding_tensor_right_hom X B B, whisker_exchange μ[B] (X ◁ μ[B])]; monoidal
    _ = 𝟙 _ ⊗≫ Δ[B] ▷ (X ⊗ B) ⊗≫ (Δ[B] ▷ ((B ⊗ X) ⊗ B) ≫ (B ⊗ B) ◁ ((β_ B X).hom ▷ B)) ⊗≫
          B ◁ (β_ B X).hom ▷ B ▷ B ⊗≫ (γX ≫ δX) ▷ ((B ⊗ B) ⊗ B) ⊗≫
          B ◁ ((X ⊗ B) ◁ (B ◁ Δ[B]) ≫ (β_ X B).hom ▷ (B ⊗ (B ⊗ B))) ⊗≫
          (B ⊗ B) ◁ (X ◁ ((β_ B B).hom ▷ B) ≫ (α_ X (B ⊗ B) B).inv ≫
            (α_ X B B).inv ▷ B ≫ ((β_ X B).hom ▷ B) ▷ B) ⊗≫
          μ[B] ▷ (B ⊗ X ⊗ B ⊗ B) ⊗≫ μ[B] ▷ (X ⊗ B ⊗ B) ⊗≫ B ◁ (X ◁ μ[B]) ⊗≫ 𝟙 _ := by
        rw [ComonObj.comul_assoc, braiding_tensor_left_hom B B X,
          whisker_exchange (β_ X B).hom (β_ B B).hom, MonObj.mul_assoc_flip]; monoidal
    _ = 𝟙 _ ⊗≫ Δ[B] ▷ (X ⊗ B) ⊗≫ B ◁ (β_ B X).hom ▷ B ⊗≫ Δ[B] ▷ (X ⊗ B ⊗ B) ⊗≫
          B ◁ (β_ B X).hom ▷ B ▷ B ⊗≫ (γX ≫ δX) ▷ ((B ⊗ B) ⊗ B) ⊗≫
          B ◁ (β_ X B).hom ▷ (B ⊗ B) ⊗≫ ((B ⊗ B) ◁ (X ◁ (B ◁ Δ[B]) ≫ X ◁ (α_ B B B).inv ≫
            X ◁ ((β_ B B).hom ▷ B) ≫ (α_ X (B ⊗ B) B).inv ≫ (α_ X B B).inv ▷ B ≫
            ((β_ X B).hom ▷ B) ▷ B) ≫ μ[B] ▷ (((B ⊗ X) ⊗ B) ⊗ B)) ⊗≫
          μ[B] ▷ (X ⊗ B ⊗ B) ⊗≫ B ◁ (X ◁ μ[B]) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange Δ[B] ((β_ B X).hom ▷ B),
          whisker_exchange (β_ X B).hom (B ◁ Δ[B])]; monoidal
    _ = _ := by
        rw [whisker_exchange μ[B] (X ◁ (B ◁ Δ[B]) ≫ X ◁ (α_ B B B).inv ≫
          X ◁ ((β_ B B).hom ▷ B) ≫ (α_ X (B ⊗ B) B).inv ≫ (α_ X B B).inv ▷ B ≫
          ((β_ X B).hom ▷ B) ▷ B)]; monoidal

private lemma schauenburg_smul_coact_part2 (X : C) [YetterDrinfeldObj B X] :
    let γX : B ⊗ X ⟶ X := γ[B,X]
    let δX : X ⟶ B ⊗ X := ComodObj.coact (B := B) (X := X)
    (ModObj.tensorObj B X B).smul ≫ (comodTensorObj B X B).coact =
      𝟙 _ ⊗≫ (Δ[B] ≫ Δ[B] ▷ B) ▷ (X ⊗ B) ⊗≫ (B ⊗ B ⊗ B) ◁ (δX ⊗ₘ Δ[B]) ⊗≫
        (B ⊗ B) ◁ (β_ B B).hom ▷ (X ⊗ B ⊗ B) ⊗≫ B ◁ (β_ B B).hom ▷ (B ⊗ X ⊗ B ⊗ B) ⊗≫
        (B ⊗ B) ◁ B ◁ B ◁ (β_ X B).hom ▷ B ⊗≫ (B ⊗ B) ◁ B ◁ (β_ B B).hom ▷ (X ⊗ B) ⊗≫
        (B ⊗ B) ◁ B ◁ B ◁ (β_ B X).hom ▷ B ⊗≫ (B ⊗ B) ◁ (β_ B B).hom ▷ (X ⊗ B ⊗ B) ⊗≫
        (μ[B] ▷ B ≫ μ[B]) ▷ (B ⊗ X ⊗ B ⊗ B) ⊗≫ B ◁ γX ▷ (B ⊗ B) ⊗≫ B ◁ (X ◁ μ[B]) ⊗≫ 𝟙 _ := by
  intro γX δX
  have hyd : Δ[B] ▷ X ≫ (α_ B B X).hom ≫ B ◁ (β_ B X).hom ≫ (α_ B X B).inv ≫
      γX ▷ B ≫ δX ▷ B ≫ (α_ B X B).hom ≫ B ◁ (β_ X B).hom ≫ (α_ B B X).inv ≫ μ[B] ▷ X =
      (Δ[B] ⊗ₘ δX) ≫ tensorμ B B B X ≫ (μ[B] ⊗ₘ γX) :=
    YetterDrinfeldObj.yd_comm (B := B) (X := X)
  dsimp [tensorμ] at hyd
  let k₁ : (B ⊗ X) ⊗ (B ⊗ B) ⟶ ((B ⊗ (B ⊗ X)) ⊗ B) ⊗ B :=
    (B ⊗ X) ◁ (B ◁ Δ[B]) ≫ (B ⊗ X) ◁ (α_ B B B).inv ≫ (B ⊗ X) ◁ ((β_ B B).hom ▷ B) ≫
      (α_ (B ⊗ X) (B ⊗ B) B).inv ≫ (α_ (B ⊗ X) B B).inv ▷ B ≫ ((β_ (B ⊗ X) B).hom ▷ B) ▷ B
  calc (ModObj.tensorObj B X B).smul ≫ (comodTensorObj B X B).coact
    _ = 𝟙 _ ⊗≫ Δ[B] ▷ (X ⊗ B) ⊗≫ (B ◁ ((β_ B X).hom ▷ B) ≫ Δ[B] ▷ ((X ⊗ B) ⊗ B)) ⊗≫
          (B ⊗ B) ◁ (δX ▷ (B ⊗ B)) ⊗≫ B ◁ (β_ B B).hom ▷ (X ⊗ B ⊗ B) ⊗≫
          μ[B] ▷ ((B ⊗ X) ⊗ (B ⊗ B)) ⊗≫ B ◁ (γX ▷ (B ⊗ B) ≫ X ◁ (B ◁ Δ[B])) ⊗≫
          (B ⊗ X) ◁ ((β_ B B).hom ▷ B) ⊗≫ B ◁ (β_ X B).hom ▷ (B ⊗ B) ⊗≫
          μ[B] ▷ (X ⊗ B ⊗ B) ⊗≫ B ◁ (X ◁ μ[B]) ⊗≫ 𝟙 _ := by
        rw [schauenburg_smul_coact_part1, hyd, tensorHom_def Δ[B] δX, tensorHom_def μ[B] γX]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[B] ≫ Δ[B] ▷ B) ▷ (X ⊗ B) ⊗≫ (B ⊗ B) ◁ ((β_ B X).hom ≫ δX ▷ B) ▷ B ⊗≫
          B ◁ (β_ B B).hom ▷ (X ⊗ B ⊗ B) ⊗≫ μ[B] ▷ ((B ⊗ X) ⊗ (B ⊗ B)) ⊗≫
          B ◁ ((B ⊗ X) ◁ (B ◁ Δ[B])) ⊗≫
          B ◁ (γX ▷ (B ⊗ (B ⊗ B)) ≫ X ◁ ((α_ B B B).inv ≫ (β_ B B).hom ▷ B)) ⊗≫
          B ◁ (β_ X B).hom ▷ (B ⊗ B) ⊗≫ μ[B] ▷ (X ⊗ B ⊗ B) ⊗≫ B ◁ (X ◁ μ[B]) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange Δ[B] ((β_ B X).hom ▷ B), ← whisker_exchange γX (B ◁ Δ[B])]; monoidal
    _ = 𝟙 _ ⊗≫ (Δ[B] ≫ Δ[B] ▷ B) ▷ (X ⊗ B) ⊗≫ (B ⊗ B) ◁ (B ◁ δX) ▷ B ⊗≫
          (B ⊗ B) ◁ (β_ B B).hom ▷ (X ⊗ B) ⊗≫ (B ⊗ B) ◁ (B ◁ ((β_ B X).hom ▷ B)) ⊗≫
          B ◁ (β_ B B).hom ▷ (X ⊗ B ⊗ B) ⊗≫ μ[B] ▷ ((B ⊗ X) ⊗ (B ⊗ B)) ⊗≫
          B ◁ ((B ⊗ X) ◁ (B ◁ Δ[B])) ⊗≫ B ◁ ((B ⊗ X) ◁ ((α_ B B B).inv ≫ (β_ B B).hom ▷ B)) ⊗≫
          B ◁ (((γX ▷ B ≫ (β_ X B).hom) ▷ B) ▷ B) ⊗≫ μ[B] ▷ (X ⊗ B ⊗ B) ⊗≫
          B ◁ (X ◁ μ[B]) ⊗≫ 𝟙 _ := by
        rw [← braiding_naturality_right B δX, braiding_tensor_right_hom B B X,
          ← whisker_exchange γX ((α_ B B B).inv ≫ (β_ B B).hom ▷ B)]; monoidal
    _ = 𝟙 _ ⊗≫ (Δ[B] ≫ Δ[B] ▷ B) ▷ (X ⊗ B) ⊗≫ (B ⊗ B) ◁ (B ◁ δX) ▷ B ⊗≫
          (B ⊗ B) ◁ (β_ B B).hom ▷ (X ⊗ B) ⊗≫ (B ⊗ B) ◁ (B ◁ ((β_ B X).hom ▷ B)) ⊗≫
          B ◁ (β_ B B).hom ▷ (X ⊗ B ⊗ B) ⊗≫ (μ[B] ▷ ((B ⊗ X) ⊗ (B ⊗ B)) ≫ B ◁ k₁) ⊗≫
          ((B ⊗ B) ◁ (γX ▷ (B ⊗ B)) ≫ μ[B] ▷ (X ⊗ (B ⊗ B))) ⊗≫ B ◁ (X ◁ μ[B]) ⊗≫ 𝟙 _ := by
        rw [braiding_naturality_left γX B]; dsimp [k₁]; monoidal
    _ = 𝟙 _ ⊗≫ (Δ[B] ≫ Δ[B] ▷ B) ▷ (X ⊗ B) ⊗≫ (B ⊗ B) ◁ (B ◁ δX) ▷ B ⊗≫
          (B ⊗ B) ◁ (β_ B B).hom ▷ (X ⊗ B) ⊗≫
          B ◁ ((B ⊗ B) ◁ ((β_ B X).hom ▷ B) ≫ (β_ B B).hom ▷ ((X ⊗ B) ⊗ B)) ⊗≫ (B ⊗ B) ◁ k₁ ⊗≫
          (μ[B] ▷ B ≫ μ[B]) ▷ (B ⊗ X ⊗ B ⊗ B) ⊗≫ B ◁ γX ▷ (B ⊗ B) ⊗≫ B ◁ (X ◁ μ[B]) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange μ[B] k₁, whisker_exchange μ[B] (γX ▷ (B ⊗ B))]; monoidal
    _ = 𝟙 _ ⊗≫ (Δ[B] ≫ Δ[B] ▷ B) ▷ (X ⊗ B) ⊗≫ (B ⊗ B) ◁ (B ◁ δX) ▷ B ⊗≫
          (B ⊗ B) ◁ (β_ B B).hom ▷ (X ⊗ B) ⊗≫ B ◁ (β_ B B).hom ▷ (B ⊗ X ⊗ B) ⊗≫
          (B ⊗ B) ◁ B ◁ ((β_ B X).hom ▷ B ≫ (X ⊗ B) ◁ Δ[B]) ⊗≫
          (B ⊗ B) ◁ ((B ⊗ X) ◁ ((β_ B B).hom ▷ B)) ⊗≫ (B ⊗ B) ◁ (B ◁ (((β_ X B).hom ▷ B) ▷ B)) ⊗≫
          (B ⊗ B) ◁ ((β_ B B).hom ▷ (X ⊗ B ⊗ B)) ⊗≫ (μ[B] ▷ B ≫ μ[B]) ▷ (B ⊗ X ⊗ B ⊗ B) ⊗≫
          B ◁ γX ▷ (B ⊗ B) ⊗≫ B ◁ (X ◁ μ[B]) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (β_ B B).hom ((β_ B X).hom ▷ B)]; dsimp [k₁]
        rw [braiding_tensor_left_hom B X B]; monoidal
    _ = 𝟙 _ ⊗≫ (Δ[B] ≫ Δ[B] ▷ B) ▷ (X ⊗ B) ⊗≫ (B ⊗ B) ◁ (B ◁ δX) ▷ B ⊗≫
          (B ⊗ B) ◁ (β_ B B).hom ▷ (X ⊗ B) ⊗≫
          B ◁ ((β_ B B).hom ▷ ((B ⊗ X) ⊗ B) ≫ (B ⊗ B) ◁ ((B ⊗ X) ◁ Δ[B])) ⊗≫
          (B ⊗ B) ◁ B ◁ (((α_ B X B).inv ≫ (β_ B X).hom ▷ B ≫ (α_ X B B).hom ≫
            X ◁ (β_ B B).hom ≫ (α_ X B B).inv ≫ (β_ X B).hom ▷ B ≫ (α_ B X B).hom) ▷ B) ⊗≫
          (B ⊗ B) ◁ ((β_ B B).hom ▷ (X ⊗ B ⊗ B)) ⊗≫ (μ[B] ▷ B ≫ μ[B]) ▷ (B ⊗ X ⊗ B ⊗ B) ⊗≫
          B ◁ γX ▷ (B ⊗ B) ⊗≫ B ◁ (X ◁ μ[B]) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (β_ B X).hom Δ[B]]; monoidal
    _ = 𝟙 _ ⊗≫ (Δ[B] ≫ Δ[B] ▷ B) ▷ (X ⊗ B) ⊗≫ (B ⊗ B) ◁ (B ◁ δX) ▷ B ⊗≫
          (B ⊗ B) ◁ ((β_ B B).hom ▷ (X ⊗ B) ≫ (B ⊗ B) ◁ (X ◁ Δ[B])) ⊗≫
          B ◁ (β_ B B).hom ▷ (B ⊗ X ⊗ B ⊗ B) ⊗≫ (B ⊗ B) ◁ B ◁ B ◁ (β_ X B).hom ▷ B ⊗≫
          (B ⊗ B) ◁ B ◁ (β_ B B).hom ▷ (X ⊗ B) ⊗≫ (B ⊗ B) ◁ B ◁ B ◁ (β_ B X).hom ▷ B ⊗≫
          (B ⊗ B) ◁ ((β_ B B).hom ▷ (X ⊗ B ⊗ B)) ⊗≫ (μ[B] ▷ B ≫ μ[B]) ▷ (B ⊗ X ⊗ B ⊗ B) ⊗≫
          B ◁ γX ▷ (B ⊗ B) ⊗≫ B ◁ (X ◁ μ[B]) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (β_ B B).hom ((B ⊗ X) ◁ Δ[B]), BraidedCategory.yang_baxter B X B]
        monoidal
    _ = _ := by rw [← whisker_exchange (β_ B B).hom (X ◁ Δ[B]), tensorHom_def δX Δ[B]]; monoidal

private lemma schauenburg_smul_coact (X : C) [YetterDrinfeldObj B X] :
    (ModObj.tensorObj B X B).smul ≫ (comodTensorObj B X B).coact =
      (Δ[B] ⊗ₘ (comodTensorObj B X B).coact) ≫ tensorμ B B B (X ⊗ B) ≫
        (μ[B] ⊗ₘ (ModObj.tensorObj B X B).smul) := by
  let γX : B ⊗ X ⟶ X := γ[B,X]
  let δX : X ⟶ B ⊗ X := ComodObj.coact (B := B) (X := X)
  let c₀ : X ⊗ B ⟶ (B ⊗ B) ⊗ (X ⊗ B) := (δX ⊗ₘ Δ[B]) ≫ tensorμ B X B B
  have hc₀ : (comodTensorObj B X B).coact = c₀ ≫ μ[B] ▷ (X ⊗ B) := (Category.assoc _ _ _).symm
  have hsmul : (ModObj.tensorObj B X B).smul =
      Δ[B] ▷ (X ⊗ B) ≫ tensorμ B B X B ≫ (γX ⊗ₘ μ[B]) := rfl
  conv_rhs => rw [hc₀, hsmul]
  calc (ModObj.tensorObj B X B).smul ≫ (comodTensorObj B X B).coact
    _ = 𝟙 _ ⊗≫ (Δ[B] ≫ B ◁ Δ[B]) ▷ (X ⊗ B) ⊗≫ (B ⊗ B ⊗ B) ◁ (δX ⊗ₘ Δ[B]) ⊗≫
          (B ⊗ B) ◁ (β_ B B).hom ▷ (X ⊗ B ⊗ B) ⊗≫ B ◁ ((β_ B B).hom ▷ (B ⊗ ((X ⊗ B) ⊗ B)) ≫
            (B ⊗ B) ◁ (B ◁ ((β_ X B).hom ▷ B))) ⊗≫ (B ⊗ B) ◁ B ◁ (β_ B B).hom ▷ (X ⊗ B) ⊗≫
          (B ⊗ B) ◁ ((B ⊗ B) ◁ ((β_ B X).hom ▷ B) ≫ (β_ B B).hom ▷ ((X ⊗ B) ⊗ B)) ⊗≫
          B ◁ μ[B] ▷ (B ⊗ X ⊗ B ⊗ B) ⊗≫ μ[B] ▷ (B ⊗ X ⊗ B ⊗ B) ⊗≫ B ◁ γX ▷ (B ⊗ B) ⊗≫
          B ◁ (X ◁ μ[B]) ⊗≫ 𝟙 _ := by
        rw [schauenburg_smul_coact_part2, ComonObj.comul_assoc, MonObj.mul_assoc]; monoidal
    _ = 𝟙 _ ⊗≫ (Δ[B] ≫ B ◁ Δ[B]) ▷ (X ⊗ B) ⊗≫ (B ⊗ B ⊗ B) ◁ (δX ⊗ₘ Δ[B]) ⊗≫
          (B ⊗ B) ◁ ((β_ B B).hom ▷ ((X ⊗ B) ⊗ B) ≫ (B ⊗ B) ◁ ((β_ X B).hom ▷ B)) ⊗≫
          B ◁ (β_ B B).hom ▷ (B ⊗ B ⊗ X ⊗ B) ⊗≫ (B ⊗ B) ◁ B ◁ (β_ B B).hom ▷ (X ⊗ B) ⊗≫
          (B ⊗ B) ◁ (β_ B B).hom ▷ (B ⊗ X ⊗ B) ⊗≫
          B ◁ ((B ⊗ B) ◁ (B ◁ ((β_ B X).hom ▷ B)) ≫ μ[B] ▷ (B ⊗ ((X ⊗ B) ⊗ B))) ⊗≫
          μ[B] ▷ (B ⊗ X ⊗ B ⊗ B) ⊗≫ B ◁ γX ▷ (B ⊗ B) ⊗≫ B ◁ (X ◁ μ[B]) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (β_ B B).hom (B ◁ ((β_ X B).hom ▷ B)),
          whisker_exchange (β_ B B).hom ((β_ B X).hom ▷ B)]; monoidal
    _ = 𝟙 _ ⊗≫ (Δ[B] ≫ B ◁ Δ[B]) ▷ (X ⊗ B) ⊗≫ (B ⊗ B ⊗ B) ◁ (δX ⊗ₘ Δ[B]) ⊗≫
          (B ⊗ B ⊗ B) ◁ B ◁ (β_ X B).hom ▷ B ⊗≫
          B ◁ ((α_ (B ⊗ B) B B).inv ≫ ((α_ B B B).hom ≫ B ◁ (β_ B B).hom ≫ (α_ B B B).inv ≫
              (β_ B B).hom ▷ B ≫ (α_ B B B).hom) ▷ B ≫ (α_ B (B ⊗ B) B).hom ≫
            B ◁ ((α_ B B B).hom ≫ B ◁ (β_ B B).hom ≫ (α_ B B B).inv ≫ (β_ B B).hom ▷ B ≫
              (α_ B B B).hom) ≫ (α_ B B (B ⊗ B)).inv) ▷ (X ⊗ B) ⊗≫
          B ◁ μ[B] ▷ (B ⊗ B ⊗ X ⊗ B) ⊗≫ (B ⊗ B) ◁ B ◁ (β_ B X).hom ▷ B ⊗≫
          μ[B] ▷ (B ⊗ X ⊗ B ⊗ B) ⊗≫ B ◁ γX ▷ (B ⊗ B) ⊗≫ B ◁ (X ◁ μ[B]) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (β_ B B).hom ((β_ X B).hom ▷ B),
          whisker_exchange μ[B] (B ◁ ((β_ B X).hom ▷ B))]; monoidal
    _ = 𝟙 _ ⊗≫ Δ[B] ▷ (X ⊗ B) ⊗≫ ((B ◁ Δ[B]) ▷ (X ⊗ B) ≫ (B ⊗ (B ⊗ B)) ◁ c₀) ⊗≫
          B ◁ ((β_ (B ⊗ B) (B ⊗ B)).hom ≫ μ[B] ▷ (B ⊗ B)) ▷ (X ⊗ B) ⊗≫
          (B ⊗ B) ◁ B ◁ (β_ B X).hom ▷ B ⊗≫ μ[B] ▷ (B ⊗ X ⊗ B ⊗ B) ⊗≫
          B ◁ γX ▷ (B ⊗ B) ⊗≫ B ◁ (X ◁ μ[B]) ⊗≫ 𝟙 _ := by
        rw [← braiding_tensor_left_hom B B B, ← braiding_tensor_right_hom (B ⊗ B) B B]
        dsimp [c₀, tensorμ]; monoidal
    _ = 𝟙 _ ⊗≫ Δ[B] ▷ (X ⊗ B) ⊗≫ (B ⊗ B) ◁ c₀ ⊗≫
          B ◁ (Δ[B] ▷ ((B ⊗ B) ⊗ (X ⊗ B)) ≫ (B ⊗ B) ◁ (μ[B] ▷ (X ⊗ B))) ⊗≫
          B ◁ (β_ (B ⊗ B) B).hom ▷ (X ⊗ B) ⊗≫ (B ⊗ B) ◁ B ◁ (β_ B X).hom ▷ B ⊗≫
          μ[B] ▷ (B ⊗ X ⊗ B ⊗ B) ⊗≫ B ◁ γX ▷ (B ⊗ B) ⊗≫ B ◁ (X ◁ μ[B]) ⊗≫ 𝟙 _ := by
        rw [← braiding_naturality_right (B ⊗ B) μ[B], ← whisker_exchange (B ◁ Δ[B]) c₀]; monoidal
    _ = 𝟙 _ ⊗≫ Δ[B] ▷ (X ⊗ B) ⊗≫ (B ⊗ B) ◁ (c₀ ≫ μ[B] ▷ (X ⊗ B)) ⊗≫
          B ◁ (Δ[B] ▷ B ≫ (β_ (B ⊗ B) B).hom) ▷ (X ⊗ B) ⊗≫ (B ⊗ B) ◁ B ◁ (β_ B X).hom ▷ B ⊗≫
          μ[B] ▷ (B ⊗ X ⊗ B ⊗ B) ⊗≫ B ◁ γX ▷ (B ⊗ B) ⊗≫ B ◁ (X ◁ μ[B]) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange Δ[B] (μ[B] ▷ (X ⊗ B))]; monoidal
    _ = 𝟙 _ ⊗≫ Δ[B] ▷ (X ⊗ B) ⊗≫ (B ⊗ B) ◁ (c₀ ≫ μ[B] ▷ (X ⊗ B)) ⊗≫ B ◁ (β_ B B).hom ▷ (X ⊗ B) ⊗≫
          ((B ⊗ B) ◁ (Δ[B] ▷ (X ⊗ B) ≫ tensorμ B B X B) ≫ μ[B] ▷ ((B ⊗ X) ⊗ (B ⊗ B))) ⊗≫
          B ◁ γX ▷ (B ⊗ B) ⊗≫ B ◁ (X ◁ μ[B]) ⊗≫ 𝟙 _ := by
        rw [braiding_naturality_left Δ[B] B]; dsimp [tensorμ]; monoidal
    _ = _ := by
        rw [whisker_exchange μ[B] (Δ[B] ▷ (X ⊗ B) ≫ tensorμ B B X B),
          tensorHom_def Δ[B] (c₀ ≫ μ[B] ▷ (X ⊗ B)),
          tensorHom_def μ[B] (Δ[B] ▷ (X ⊗ B) ≫ tensorμ B B X B ≫ (γX ⊗ₘ μ[B])),
          tensorHom_def γX μ[B]]; dsimp [tensorμ]; monoidal

/-- Schauenburg's free braided Hopf bimodule structure on `X ⊗ B` for any Yetter–Drinfeld module
object `X` over a braided bimonoid `B` (without requiring an antipode on `B`). -/
@[instance_reducible]
def schauenburgYetterDrinfeldToHopfBimodObj (X : C) [YetterDrinfeldObj B X] :
    HopfBimodObj B (X ⊗ B) where
  toModObj := ModObj.tensorObj B X B
  toRightModObj := freeRightModObj X
  toComodObj := comodTensorObj B X B
  toRightComodObj := cofreeRightComodObj X
  middle_assoc := schauenburg_middle_assoc X
  middle_coassoc := schauenburg_middle_coassoc X
  smul_coact := schauenburg_smul_coact X
  rsmul_coact := schauenburg_rsmul_coact X
  rsmul_rcoact := schauenburg_rsmul_rcoact X
  smul_rcoact := schauenburg_smul_rcoact X

/-- The left `B`-module action of `schauenburgYetterDrinfeldToHopfBimodObj X` is
`ModObj.tensorObj B X B`. -/
theorem schauenburgYetterDrinfeldToHopfBimodObj_smul (X : C) [YetterDrinfeldObj B X] :
    (schauenburgYetterDrinfeldToHopfBimodObj (B := B) X).smul =
      (ModObj.tensorObj B X B).smul := (rfl)

variable (B)

/-- Schauenburg's functor `YetterDrinfeld B ⥤ HopfBimod B` sending a Yetter–Drinfeld module `X` to
the free braided Hopf bimodule `X.V ⊗ B` and a morphism `f` to `f.hom ▷ B`. -/
@[expose]
def schauenburgYetterDrinfeldToHopfBimod : YetterDrinfeld B ⥤ HopfBimod B where
  obj X :=
    let _ : HopfBimodObj B (X.V ⊗ B) := schauenburgYetterDrinfeldToHopfBimodObj X.V
    ⟨X.V ⊗ B⟩
  map {X Y} f :=
    let _ : HopfBimodObj B (X.V ⊗ B) := schauenburgYetterDrinfeldToHopfBimodObj X.V
    let _ : HopfBimodObj B (Y.V ⊗ B) := schauenburgYetterDrinfeldToHopfBimodObj Y.V
    HopfBimod.Hom.mk' (f.hom ▷ B)
      (by exact (isModHom_tensor_whiskerRight (B := B) f.hom B).smul_hom)
      (by
        change ((α_ X.V B B).hom ≫ X.V ◁ μ[B]) ≫ f.hom ▷ B =
          (f.hom ▷ B) ▷ B ≫ ((α_ Y.V B B).hom ≫ Y.V ◁ μ[B])
        rw [Category.assoc, whisker_exchange, associator_naturality_left_assoc])
      (by
        change ((ComodObj.coact (B := B) (X := X.V) ⊗ₘ Δ[B]) ≫ tensorμ B X.V B B ≫
            μ[B] ▷ (X.V ⊗ B)) ≫ B ◁ (f.hom ▷ B) =
          f.hom ▷ B ≫ ((ComodObj.coact (B := B) (X := Y.V) ⊗ₘ Δ[B]) ≫ tensorμ B Y.V B B ≫
            μ[B] ▷ (Y.V ⊗ B))
        dsimp [tensorμ]
        have hnat : (β_ X.V B).hom ≫ B ◁ f.hom = f.hom ▷ B ≫ (β_ Y.V B).hom :=
          (braiding_naturality_left f.hom B).symm
        calc _ = 𝟙 _ ⊗≫ ComodObj.coact (B := B) (X := X.V) ▷ B ⊗≫ (B ⊗ X.V) ◁ Δ[B] ⊗≫
                B ◁ (β_ X.V B).hom ▷ B ⊗≫ (μ[B] ▷ (X.V ⊗ B) ≫ B ◁ (f.hom ▷ B)) ⊗≫ 𝟙 _ := by
              rw [tensorHom_def _ Δ[B]]; monoidal
          _ = 𝟙 _ ⊗≫ ComodObj.coact (B := B) (X := X.V) ▷ B ⊗≫ (B ⊗ X.V) ◁ Δ[B] ⊗≫
                B ◁ ((β_ X.V B).hom ≫ B ◁ f.hom) ▷ B ⊗≫ μ[B] ▷ (Y.V ⊗ B) ⊗≫ 𝟙 _ := by
              rw [← whisker_exchange μ[B] (f.hom ▷ B)]; monoidal
          _ = 𝟙 _ ⊗≫ ComodObj.coact (B := B) (X := X.V) ▷ B ⊗≫
                ((B ⊗ X.V) ◁ Δ[B] ≫ (B ◁ f.hom) ▷ (B ⊗ B)) ⊗≫
                B ◁ (β_ Y.V B).hom ▷ B ⊗≫ μ[B] ▷ (Y.V ⊗ B) ⊗≫ 𝟙 _ := by rw [hnat]; monoidal
          _ = 𝟙 _ ⊗≫ (ComodObj.coact (B := B) (X := X.V) ≫ B ◁ f.hom) ▷ B ⊗≫
                (B ⊗ Y.V) ◁ Δ[B] ⊗≫ B ◁ (β_ Y.V B).hom ▷ B ⊗≫ μ[B] ▷ (Y.V ⊗ B) ⊗≫ 𝟙 _ := by
              rw [whisker_exchange (B ◁ f.hom) Δ[B]]; monoidal
          _ = _ := by
              rw [IsComodHom.coact_hom (B := B) (f := f.hom), tensorHom_def _ Δ[B]]; monoidal)
      (by
        change f.hom ▷ B ≫ (Y.V ◁ Δ[B] ≫ (α_ Y.V B B).inv) =
          (X.V ◁ Δ[B] ≫ (α_ X.V B B).inv) ≫ (f.hom ▷ B) ▷ B
        rw [← whisker_exchange_assoc, Category.assoc, associator_inv_naturality_left])
  map_id X := by ext; exact id_whiskerRight X.V B
  map_comp f g := by ext; exact comp_whiskerRight f.hom g.hom B

/-- The underlying object of `(schauenburgYetterDrinfeldToHopfBimod B).obj X` is `X.V ⊗ B`. -/
@[simp] theorem schauenburgYetterDrinfeldToHopfBimod_obj_V (X : YetterDrinfeld B) :
    ((schauenburgYetterDrinfeldToHopfBimod B).obj X).V = X.V ⊗ B := rfl

/-- The underlying morphism of `(schauenburgYetterDrinfeldToHopfBimod B).map f` is `f.hom ▷ B`. -/
@[simp] theorem schauenburgYetterDrinfeldToHopfBimod_map_hom {X Y : YetterDrinfeld B} (f : X ⟶ Y) :
    ((schauenburgYetterDrinfeldToHopfBimod B).map f).hom = f.hom ▷ B := rfl

end Schauenburg

/-! ### 6. Braided Hopf Bimodules to `Center (Mod C B)` and Concrete Witnesses -/

section HopfBimodToCenter

variable {B : C} [BimonObj B]

attribute [local instance] Mod.instMonoidalCategory

variable (B) in
/-- Forgetful functor `HopfBimod B ⥤ Mod C B` retaining the left `B`-module structure. -/
@[expose] def hopfBimodToMod : HopfBimod B ⥤ Mod C B where
  obj M := ⟨M.V⟩
  map f := ⟨f.hom⟩

variable (B) in
/-- Forgetful functor `HopfBimod B ⥤ Comod B` retaining the left `B`-comodule structure. -/
@[expose] def hopfBimodToComod : HopfBimod B ⥤ Comod B where
  obj M := ⟨M.V⟩
  map f := ⟨f.hom⟩

/-- `hopfBimodToMod` commutes with the forgetful functors to `C`. -/
@[simp] theorem hopfBimodToMod_forget :
    hopfBimodToMod B ⋙ Mod.forget B = HopfBimod.forget B := rfl

/-- `hopfBimodToComod` commutes with the forgetful functors to `C`. -/
@[simp] theorem hopfBimodToComod_forget :
    hopfBimodToComod B ⋙ Comod.forget B = HopfBimod.forget B := rfl

/-- Left Yetter–Drinfeld compatibility equation for the underlying left `B`-(co)module of a
braided Hopf bimodule `M : HopfBimod B`. -/
abbrev hopfBimodYdComm (M : HopfBimod B) : Prop :=
  Δ[B] ▷ M.V ≫ (α_ B B M.V).hom ≫ B ◁ (β_ B M.V).hom ≫ (α_ B M.V B).inv ≫
    γ[B,M.V] ▷ B ≫ ComodObj.coact (B := B) ▷ B ≫ (α_ B M.V B).hom ≫
    B ◁ (β_ M.V B).hom ≫ (α_ B B M.V).inv ≫ μ[B] ▷ M.V =
  (Δ[B] ⊗ₘ ComodObj.coact (B := B)) ≫ tensorμ B B B M.V ≫ (μ[B] ⊗ₘ γ[B,M.V])

/-- Upgrade a braided Hopf bimodule `M : HopfBimod B` satisfying `hopfBimodYdComm M` to a
bundled `YetterDrinfeld B` object. -/
@[expose] def hopfBimodToYetterDrinfeld (M : HopfBimod B) (hyd : hopfBimodYdComm M) :
    YetterDrinfeld B :=
  let _ : YetterDrinfeldObj B M.V := { yd_comm := hyd }
  ⟨M.V⟩

/-- The canonical object in `Center (Mod C B)` attached to a braided Hopf bimodule `M` satisfying
`hopfBimodYdComm M` with invertible pre-braiding on `Mod C B`. -/
@[expose] noncomputable def hopfBimodToCenterObj (M : HopfBimod B) (hyd : hopfBimodYdComm M)
    (hIso : ∀ U : Mod C B, IsIso (YetterDrinfeldObj.prebraiding B M.V U.X)) :
    Center (Mod C B) :=
  yetterDrinfeldToCenterObj (hopfBimodToYetterDrinfeld M hyd) hIso

/-- Bridge theorem `hopfBimod_yetterDrinfeld_toCenter`: for any braided Hopf bimodule `M` whose
underlying left `B`-(co)module satisfies `YetterDrinfeldObj.yd_comm` and has invertible
pre-braiding on `Mod C B`, `hopfBimodToCenterObj M hyd hIso` agrees with
`yetterDrinfeldToCenterObj (hopfBimodToYetterDrinfeld M hyd) hIso`, commutes with the forgetful
functors to `Mod C B` and `Comod B`, and has underlying half-braiding given by
`YetterDrinfeldObj.prebraiding B M.V U.X`. -/
theorem hopfBimod_yetterDrinfeld_toCenter (M : HopfBimod B) (hyd : hopfBimodYdComm M)
    (hIso : ∀ U : Mod C B, IsIso (YetterDrinfeldObj.prebraiding B M.V U.X)) :
    let Y := hopfBimodToYetterDrinfeld M hyd
    let Z := hopfBimodToCenterObj M hyd hIso
    Z = yetterDrinfeldToCenterObj Y hIso ∧
    (Center.forget (Mod C B)).obj Z = (hopfBimodToMod B).obj M ∧
    (YetterDrinfeld.toComod B).obj Y = (hopfBimodToComod B).obj M ∧
    (∀ U : Mod C B, ((Z.2.β U).hom).hom = YetterDrinfeldObj.prebraiding B M.V U.X) :=
  ⟨rfl, rfl, rfl, fun U ↦ yetterDrinfeldToCenterObj_β_hom_hom _ hIso U⟩

/-- Left-rigid variant of `hopfBimod_yetterDrinfeld_toCenter` via `HalfBraiding.ofHom`. -/
def hopfBimodToCenterObjOfLeftRigid [LeftRigidCategory (Mod C B)] (M : HopfBimod B)
    (hyd : hopfBimodYdComm M) : Center (Mod C B) :=
  (yetterDrinfeldToCenterOfLeftRigid (B := B)).obj (hopfBimodToYetterDrinfeld M hyd)

end HopfBimodToCenter

section UnitWitness

attribute [local instance] BimonObj.instTensorUnit Mod.instMonoidalCategory

/-- Over `𝟙_ C`, the pre-braiding of any Yetter–Drinfeld module `X` with any left `𝟙_ C`-module
`U` coincides with the ambient braiding `(β_ X.V U.X).hom`. -/
theorem yetterDrinfeld_prebraiding_tensorUnit (X : YetterDrinfeld (𝟙_ C)) (U : Mod C (𝟙_ C)) :
    @YetterDrinfeldObj.prebraiding C _ _ _ (𝟙_ C) _ X.V U.X X.yd.toComodObj U.mod =
      (β_ X.V U.X).hom := by
  rw [YetterDrinfeldObj.prebraiding_def,
    @YetterDrinfeld.unit_coact_eq C _ _ _ X.V X.yd.toComodObj,
    @YetterDrinfeld.unit_smul_eq C _ _ U.X U.mod]
  calc (λ_ X.V).inv ▷ U.X ≫ (α_ (𝟙_ C) X.V U.X).hom ≫ 𝟙_ C ◁ (β_ X.V U.X).hom ≫
        (α_ (𝟙_ C) U.X X.V).inv ≫ (λ_ U.X).hom ▷ X.V
    _ = (λ_ (X.V ⊗ U.X)).inv ≫ 𝟙_ C ◁ (β_ X.V U.X).hom ≫ (λ_ (U.X ⊗ X.V)).hom := by monoidal
    _ = (β_ X.V U.X).hom := by rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- Over `𝟙_ C`, every Yetter–Drinfeld pre-braiding on `Mod C (𝟙_ C)` is automatically an
isomorphism. -/
theorem yetterDrinfeld_isIso_prebraiding_tensorUnit (X : YetterDrinfeld (𝟙_ C))
    (U : Mod C (𝟙_ C)) :
    IsIso (@YetterDrinfeldObj.prebraiding C _ _ _ (𝟙_ C) _ X.V U.X X.yd.toComodObj U.mod) := by
  rw [yetterDrinfeld_prebraiding_tensorUnit]; infer_instance

/-- Witness over `B = 𝟙_ C`: `HopfBimod.regular (𝟙_ C)` satisfies `hopfBimodYdComm` and lifts
canonically into `Center (Mod C (𝟙_ C))` with ambient braiding `(β_ (𝟙_ C) U.X).hom`. -/
theorem hopfBimod_regular_tensorUnit_toCenter :
    let M := HopfBimod.regular (𝟙_ C)
    ∃ (hyd : hopfBimodYdComm M)
      (hIso : ∀ U : Mod C (𝟙_ C),
        IsIso (@YetterDrinfeldObj.prebraiding C _ _ _ (𝟙_ C) _ M.V U.X
          M.hopfBimod.toComodObj U.mod)),
      ∀ U : Mod C (𝟙_ C),
        (((hopfBimodToCenterObj M hyd hIso).2.β U).hom).hom = (β_ (𝟙_ C) U.X).hom := by
  intro M
  have hsmul : @ModObj.smul C _ _ C _ _ (𝟙_ C) _ M.V M.hopfBimod.toModObj = (λ_ (𝟙_ C)).hom :=
    @YetterDrinfeld.unit_smul_eq C _ _ M.V M.hopfBimod.toModObj
  have hcoact : @ComodObj.coact C _ _ (𝟙_ C) _ M.V M.hopfBimod.toComodObj = (λ_ (𝟙_ C)).inv :=
    @YetterDrinfeld.unit_coact_eq C _ _ _ M.V M.hopfBimod.toComodObj
  have hyd : hopfBimodYdComm M := by
    unfold hopfBimodYdComm; rw [hsmul, hcoact]; exact YetterDrinfeldObj.yd_comm (B := 𝟙_ C)
  refine ⟨hyd, fun U ↦ yetterDrinfeld_isIso_prebraiding_tensorUnit
      (hopfBimodToYetterDrinfeld M hyd) U, fun U ↦ ?_⟩
  rw [(hopfBimod_yetterDrinfeld_toCenter M hyd (fun U ↦
    yetterDrinfeld_isIso_prebraiding_tensorUnit (hopfBimodToYetterDrinfeld M hyd) U)).2.2.2 U]
  exact yetterDrinfeld_prebraiding_tensorUnit (hopfBimodToYetterDrinfeld M hyd) U

end UnitWitness

end YetterDrinfeldAndHopfBimod

section TypeGroupWitnesses

attribute [local instance] BimonObj.ofTypeMonoid Mod.instMonoidalCategory

/-- For any group `G` in `Type u`, the pre-braiding of the conjugation Yetter–Drinfeld module
`YetterDrinfeld.conjGroup G` with any left `G`-module `U : Mod (Type u) G` is invertible. -/
theorem yetterDrinfeld_conjGroup_isIso_prebraiding (G : Type u) [Group G]
    (U : Mod (Type u) G) :
    IsIso (YetterDrinfeldObj.prebraiding G (YetterDrinfeld.conjGroup G).V U.X) := by
  have hone : ∀ u : U.X, γ[G,U.X] ((1 : G), u) = u := fun u ↦
    congrArg (fun f : 𝟙_ (Type u) ⊗ U.X ⟶ U.X ↦ f (PUnit.unit, u)) (ModObj.one_smul_self G U.X)
  have hmul : ∀ (g h : G) (u : U.X),
      γ[G,U.X] (g, γ[G,U.X] (h, u)) = γ[G,U.X] (g * h, u) := fun g h u ↦
    (congrArg (fun f : (G ⊗ G) ⊗ U.X ⟶ U.X ↦ f ((g, h), u)) (ModObj.mul_smul_self G U.X)).symm
  let invMap : U.X ⊗ (YetterDrinfeld.conjGroup G).V ⟶ (YetterDrinfeld.conjGroup G).V ⊗ U.X :=
    ↾fun (p : U.X × G) ↦ (p.2, γ[G,U.X] (p.2⁻¹, p.1))
  refine ⟨⟨invMap, ?_, ?_⟩⟩
  · apply ConcreteCategory.hom_ext; rintro ⟨(x : G), (u : U.X)⟩
    change (x, γ[G,U.X] (x⁻¹, γ[G,U.X] (x, u))) = (x, u)
    rw [hmul, _root_.inv_mul_cancel, hone]
  · apply ConcreteCategory.hom_ext; rintro ⟨(v : U.X), (x : G)⟩
    change (γ[G,U.X] (x, γ[G,U.X] (x⁻¹, v)), x) = (v, x)
    rw [hmul, _root_.mul_inv_cancel, hone]

/-- Canonical non-trivial object of `Center (Mod (Type u) G)` obtained from the conjugation
Yetter–Drinfeld module `YetterDrinfeld.conjGroup G` for any group `G`. -/
@[expose]
noncomputable def yetterDrinfeldConjGroupToCenterObj (G : Type u) [Group G] :
    Center (Mod (Type u) G) :=
  yetterDrinfeldToCenterObj (YetterDrinfeld.conjGroup G)
    (yetterDrinfeld_conjGroup_isIso_prebraiding G)

/-- Non-triviality witness on `Equiv.Perm (Fin 3)`: the Drinfeld center braiding of
`yetterDrinfeldConjGroupToCenterObj (Equiv.Perm (Fin 3))` differs from the symmetric swap. -/
theorem yetterDrinfeld_conjGroup_perm_fin3_center_nontrivial :
    let G := Equiv.Perm (Fin 3)
    let Z := yetterDrinfeldConjGroupToCenterObj G
    ∃ (x y : G), (((Z.2.β Z.1).hom).hom (x, y) : G × G) ≠ (y, x) := by
  refine ⟨Equiv.swap 0 1, Equiv.swap 1 2, fun h ↦ ?_⟩
  let G := Equiv.Perm (Fin 3)
  let X := YetterDrinfeld.conjGroup G
  have hβ : (((yetterDrinfeldConjGroupToCenterObj G).2.β
      (yetterDrinfeldConjGroupToCenterObj G).1).hom).hom = YetterDrinfeld.prebraiding X X :=
    yetterDrinfeldToCenterObj_β_hom_hom X (yetterDrinfeld_conjGroup_isIso_prebraiding G)
      ((YetterDrinfeld.toMod G).obj X)
  have h' : YetterDrinfeld.prebraiding X X (Equiv.swap 0 1, Equiv.swap 1 2) =
      (Equiv.swap 1 2, Equiv.swap 0 1) := by rw [← hβ]; exact h
  rw [YetterDrinfeld.prebraiding_conjGroup_apply] at h'
  have h0 := Equiv.Perm.ext_iff.mp (congrArg (·.1) h') 0
  revert h0; decide

/-- Non-triviality witness for Schauenburg's functor on `Equiv.Perm (Fin 3)`: the free braided
Hopf bimodule on `YetterDrinfeld.conjGroup (Equiv.Perm (Fin 3))` has non-trivial left action. -/
theorem schauenburg_conjGroup_perm_fin3_nontrivial :
    let G := Equiv.Perm (Fin 3)
    let M := (schauenburgYetterDrinfeldToHopfBimod G).obj (YetterDrinfeld.conjGroup G)
    ∃ (g x h : G), (γ[G,M.V] (g, (x, h)) : G × G) ≠ (x, g * h) := by
  refine ⟨Equiv.swap 0 1, Equiv.swap 1 2, 1, fun H ↦ ?_⟩
  let G := Equiv.Perm (Fin 3)
  let _ : ModObj G G := ModObj.regular G
  have hsmul := schauenburgYetterDrinfeldToHopfBimodObj_smul (B := G)
    (YetterDrinfeld.conjGroup G).V
  have H' : (ModObj.tensorObj G (YetterDrinfeld.conjGroup G).V G).smul
      (Equiv.swap 0 1, (Equiv.swap 1 2, 1)) = (Equiv.swap 1 2, Equiv.swap 0 1 * 1) := by
    rw [← hsmul]; exact H
  have h0 := Equiv.Perm.ext_iff.mp (congrArg (·.1) H') 0
  revert h0; decide

end TypeGroupWitnesses

end PaperLib.CategoryTheory.DrinfeldCenterComodInterop
