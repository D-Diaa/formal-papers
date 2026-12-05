module

public import TauCeti.CategoryTheory.Monad.SimplicialResolution.Augmented

/-!
# Monad–Comonad Duality, Augmented Simplicial Resolutions, and Cosimplicial Resolutions

Develops opposite-category monad–comonad duality (`(Monad C)ᵒᵖ ≌ Comonad Cᵒᵖ` and
`(Comonad C)ᵒᵖ ≌ Monad Cᵒᵖ`), the counit-augmented comonad simplicial resolution
`G^{\bullet + 1}(Y) ⟶ Y` (`D ⥤ SimplicialObject.Augmented D`) and its covariant functoriality in
`Comonad D` extending the comonad simplicial resolution construction, and the dual monad
cosimplicial resolution `T^{\bullet + 1}(X)` (`C ⥤ CosimplicialObject C`) together with its unit
coaugmentation (`X ⟶ T^{\bullet + 1}(X)`) and covariant functoriality in `Monad C`.

## Main declarations

- `CategoryTheory.Monad.opComonad`, `CategoryTheory.Monad.unopComonad`,
  `CategoryTheory.Comonad.opMonad`, `CategoryTheory.Comonad.unopMonad`,
  `CategoryTheory.Monad.opComonadEquiv`, `CategoryTheory.Comonad.opMonadEquiv`.
- `CategoryTheory.Comonad.augmentedSimplicialResolutionSimplicialResolution`,
  `CategoryTheory.ComonadHom.resolutionStageNatTrans`,
  `CategoryTheory.ComonadHom.simplicialResolutionNatTrans`,
  `CategoryTheory.ComonadHom.augmentedSimplicialResolutionNatTrans`,
  `CategoryTheory.Comonad.simplicialResolutionFunctor`,
  `CategoryTheory.Comonad.augmentedSimplicialResolutionFunctor`.
- `CategoryTheory.Monad.cosimplicialStage`, `CategoryTheory.Monad.cosimplicialCoface`,
  `CategoryTheory.Monad.cosimplicialCodegeneracy`, `CategoryTheory.Monad.cosimplicialResolution`,
  `CategoryTheory.Monad.augmentedCosimplicialResolution`,
  `CategoryTheory.MonadHom.cosimplicialStageNatTrans`,
  `CategoryTheory.MonadHom.cosimplicialResolutionNatTrans`,
  `CategoryTheory.MonadHom.augmentedCosimplicialResolutionNatTrans`,
  `CategoryTheory.Monad.cosimplicialResolutionFunctor`,
  `CategoryTheory.Monad.augmentedCosimplicialResolutionFunctor`.
-/

public section

open CategoryTheory Opposite Functor Simplicial

namespace CategoryTheory
universe v₁ v₂ u₁ u₂

section OppositeDuality
variable {C : Type u₁} [Category.{v₁} C]

/-- Opposite comonad on `Cᵒᵖ` induced by a monad `T` on `C`. -/
@[expose] def Monad.opComonad (T : Monad C) : Comonad Cᵒᵖ where
  toFunctor := (T : C ⥤ C).op; ε := NatTrans.op T.η; δ := NatTrans.op T.μ
  coassoc X := Quiver.Hom.unop_inj (T.assoc (unop X))
  left_counit X := Quiver.Hom.unop_inj (T.left_unit (unop X))
  right_counit X := Quiver.Hom.unop_inj (T.right_unit (unop X))

/-- Definitional characterization of `T.opComonad`. -/
lemma Monad.opComonad_def (T : Monad C) : T.opComonad.toFunctor = (T : C ⥤ C).op ∧
    T.opComonad.ε = NatTrans.op T.η ∧ T.opComonad.δ = NatTrans.op T.μ := ⟨rfl, rfl, rfl⟩

/-- Object action of `T.opComonad` at `X : Cᵒᵖ`. -/
@[simp, grind =] lemma Monad.opComonad_obj (T : Monad C) (X : Cᵒᵖ) :
    T.opComonad.obj X = op (T.obj (unop X)) := rfl

/-- Morphism action of `T.opComonad` on `f : X ⟶ Y`. -/
@[simp, grind =] lemma Monad.opComonad_map (T : Monad C) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    T.opComonad.map f = (T.map f.unop).op := rfl

/-- Counit component of `T.opComonad` at `X : Cᵒᵖ`. -/
@[simp, grind =] lemma Monad.opComonad_ε_app (T : Monad C) (X : Cᵒᵖ) :
    T.opComonad.ε.app X = (T.η.app (unop X)).op := rfl

/-- Comultiplication component of `T.opComonad` at `X : Cᵒᵖ`. -/
@[simp, grind =] lemma Monad.opComonad_δ_app (T : Monad C) (X : Cᵒᵖ) :
    T.opComonad.δ.app X = (T.μ.app (unop X)).op := rfl

/-- Comonad on `C` recovered from a monad `T` on `Cᵒᵖ`. -/
@[expose] def Monad.unopComonad (T : Monad Cᵒᵖ) : Comonad C where
  toFunctor := (T : Cᵒᵖ ⥤ Cᵒᵖ).unop; ε := NatTrans.unop T.η; δ := NatTrans.unop T.μ
  coassoc X := Quiver.Hom.op_inj (T.assoc (op X))
  left_counit X := Quiver.Hom.op_inj (T.left_unit (op X))
  right_counit X := Quiver.Hom.op_inj (T.right_unit (op X))

/-- Definitional characterization of `T.unopComonad`. -/
lemma Monad.unopComonad_def (T : Monad Cᵒᵖ) : T.unopComonad.toFunctor = (T : Cᵒᵖ ⥤ Cᵒᵖ).unop ∧
    T.unopComonad.ε = NatTrans.unop T.η ∧ T.unopComonad.δ = NatTrans.unop T.μ := ⟨rfl, rfl, rfl⟩

/-- Object action of `T.unopComonad` at `X : C`. -/
@[simp, grind =] lemma Monad.unopComonad_obj (T : Monad Cᵒᵖ) (X : C) :
    T.unopComonad.obj X = unop (T.obj (op X)) := rfl

/-- Morphism action of `T.unopComonad` on `f : X ⟶ Y`. -/
@[simp, grind =] lemma Monad.unopComonad_map (T : Monad Cᵒᵖ) {X Y : C} (f : X ⟶ Y) :
    T.unopComonad.map f = (T.map f.op).unop := rfl

/-- Counit component of `T.unopComonad` at `X : C`. -/
@[simp, grind =] lemma Monad.unopComonad_ε_app (T : Monad Cᵒᵖ) (X : C) :
    T.unopComonad.ε.app X = (T.η.app (op X)).unop := rfl

/-- Comultiplication component of `T.unopComonad` at `X : C`. -/
@[simp, grind =] lemma Monad.unopComonad_δ_app (T : Monad Cᵒᵖ) (X : C) :
    T.unopComonad.δ.app X = (T.μ.app (op X)).unop := rfl

/-- Opposite monad on `Cᵒᵖ` induced by a comonad `G` on `C`. -/
@[expose] def Comonad.opMonad (G : Comonad C) : Monad Cᵒᵖ where
  toFunctor := (G : C ⥤ C).op; η := NatTrans.op G.ε; μ := NatTrans.op G.δ
  assoc X := Quiver.Hom.unop_inj (G.coassoc (unop X))
  left_unit X := Quiver.Hom.unop_inj (G.left_counit (unop X))
  right_unit X := Quiver.Hom.unop_inj (G.right_counit (unop X))

/-- Definitional characterization of `G.opMonad`. -/
lemma Comonad.opMonad_def (G : Comonad C) : G.opMonad.toFunctor = (G : C ⥤ C).op ∧
    G.opMonad.η = NatTrans.op G.ε ∧ G.opMonad.μ = NatTrans.op G.δ := ⟨rfl, rfl, rfl⟩

/-- Object action of `G.opMonad` at `X : Cᵒᵖ`. -/
@[simp, grind =] lemma Comonad.opMonad_obj (G : Comonad C) (X : Cᵒᵖ) :
    G.opMonad.obj X = op (G.obj (unop X)) := rfl

/-- Morphism action of `G.opMonad` on `f : X ⟶ Y`. -/
@[simp, grind =] lemma Comonad.opMonad_map (G : Comonad C) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    G.opMonad.map f = (G.map f.unop).op := rfl

/-- Unit component of `G.opMonad` at `X : Cᵒᵖ`. -/
@[simp, grind =] lemma Comonad.opMonad_η_app (G : Comonad C) (X : Cᵒᵖ) :
    G.opMonad.η.app X = (G.ε.app (unop X)).op := rfl

/-- Multiplication component of `G.opMonad` at `X : Cᵒᵖ`. -/
@[simp, grind =] lemma Comonad.opMonad_μ_app (G : Comonad C) (X : Cᵒᵖ) :
    G.opMonad.μ.app X = (G.δ.app (unop X)).op := rfl

/-- Monad on `C` recovered from a comonad `G` on `Cᵒᵖ`. -/
@[expose] def Comonad.unopMonad (G : Comonad Cᵒᵖ) : Monad C where
  toFunctor := (G : Cᵒᵖ ⥤ Cᵒᵖ).unop; η := NatTrans.unop G.ε; μ := NatTrans.unop G.δ
  assoc X := Quiver.Hom.op_inj (G.coassoc (op X))
  left_unit X := Quiver.Hom.op_inj (G.left_counit (op X))
  right_unit X := Quiver.Hom.op_inj (G.right_counit (op X))

/-- Definitional characterization of `G.unopMonad`. -/
lemma Comonad.unopMonad_def (G : Comonad Cᵒᵖ) : G.unopMonad.toFunctor = (G : Cᵒᵖ ⥤ Cᵒᵖ).unop ∧
    G.unopMonad.η = NatTrans.unop G.ε ∧ G.unopMonad.μ = NatTrans.unop G.δ := ⟨rfl, rfl, rfl⟩

/-- Object action of `G.unopMonad` at `X : C`. -/
@[simp, grind =] lemma Comonad.unopMonad_obj (G : Comonad Cᵒᵖ) (X : C) :
    G.unopMonad.obj X = unop (G.obj (op X)) := rfl

/-- Morphism action of `G.unopMonad` on `f : X ⟶ Y`. -/
@[simp, grind =] lemma Comonad.unopMonad_map (G : Comonad Cᵒᵖ) {X Y : C} (f : X ⟶ Y) :
    G.unopMonad.map f = (G.map f.op).unop := rfl

/-- Unit component of `G.unopMonad` at `X : C`. -/
@[simp, grind =] lemma Comonad.unopMonad_η_app (G : Comonad Cᵒᵖ) (X : C) :
    G.unopMonad.η.app X = (G.ε.app (op X)).unop := rfl

/-- Multiplication component of `G.unopMonad` at `X : C`. -/
@[simp, grind =] lemma Comonad.unopMonad_μ_app (G : Comonad Cᵒᵖ) (X : C) :
    G.unopMonad.μ.app X = (G.δ.app (op X)).unop := rfl

/-- Contravariant action of `θ : T₁ ⟶ T₂` on opposite comonads. -/
@[expose] def MonadHom.opComonadHom {T₁ T₂ : Monad C} (θ : T₁ ⟶ T₂) :
    T₂.opComonad ⟶ T₁.opComonad :=
  ⟨NatTrans.op θ.toNatTrans, fun X ↦ Quiver.Hom.unop_inj (θ.app_η (unop X)),
    fun X ↦ Quiver.Hom.unop_inj (θ.app_μ (unop X))⟩

/-- Component of `θ.opComonadHom` at `X : Cᵒᵖ`. -/
@[simp, grind =] lemma MonadHom.opComonadHom_app {T₁ T₂ : Monad C} (θ : T₁ ⟶ T₂) (X : Cᵒᵖ) :
    θ.opComonadHom.app X = (θ.app (unop X)).op := rfl

/-- Contravariant action of `θ : T₁ ⟶ T₂` on `Cᵒᵖ` to comonads on `C`. -/
@[expose] def MonadHom.unopComonadHom {T₁ T₂ : Monad Cᵒᵖ} (θ : T₁ ⟶ T₂) :
    T₂.unopComonad ⟶ T₁.unopComonad :=
  ⟨NatTrans.unop θ.toNatTrans, fun X ↦ Quiver.Hom.op_inj (θ.app_η (op X)),
    fun X ↦ Quiver.Hom.op_inj (θ.app_μ (op X))⟩

/-- Component of `θ.unopComonadHom` at `X : C`. -/
@[simp, grind =] lemma MonadHom.unopComonadHom_app {T₁ T₂ : Monad Cᵒᵖ} (θ : T₁ ⟶ T₂) (X : C) :
    θ.unopComonadHom.app X = (θ.app (op X)).unop := rfl

/-- Contravariant action of `ϑ : G₁ ⟶ G₂` on opposite monads. -/
@[expose] def ComonadHom.opMonadHom {G₁ G₂ : Comonad C} (ϑ : G₁ ⟶ G₂) :
    G₂.opMonad ⟶ G₁.opMonad :=
  ⟨NatTrans.op ϑ.toNatTrans, fun X ↦ Quiver.Hom.unop_inj (ϑ.app_ε (unop X)),
    fun X ↦ Quiver.Hom.unop_inj (ϑ.app_δ (unop X))⟩

/-- Component of `ϑ.opMonadHom` at `X : Cᵒᵖ`. -/
@[simp, grind =] lemma ComonadHom.opMonadHom_app {G₁ G₂ : Comonad C} (ϑ : G₁ ⟶ G₂) (X : Cᵒᵖ) :
    ϑ.opMonadHom.app X = (ϑ.app (unop X)).op := rfl

/-- Contravariant action of `ϑ : G₁ ⟶ G₂` on `Cᵒᵖ` to monads on `C`. -/
@[expose] def ComonadHom.unopMonadHom {G₁ G₂ : Comonad Cᵒᵖ} (ϑ : G₁ ⟶ G₂) :
    G₂.unopMonad ⟶ G₁.unopMonad :=
  ⟨NatTrans.unop ϑ.toNatTrans, fun X ↦ Quiver.Hom.op_inj (ϑ.app_ε (op X)),
    fun X ↦ Quiver.Hom.op_inj (ϑ.app_δ (op X))⟩

/-- Component of `ϑ.unopMonadHom` at `X : C`. -/
@[simp, grind =] lemma ComonadHom.unopMonadHom_app {G₁ G₂ : Comonad Cᵒᵖ} (ϑ : G₁ ⟶ G₂) (X : C) :
    ϑ.unopMonadHom.app X = (ϑ.app (op X)).unop := rfl

private lemma idNatTrans_monad_μ {D₀ : Type*} [Category* D₀] (M : Monad D₀) (X : D₀) :
    M.μ.app X ≫ 𝟙 (M.obj X) = (M.map (𝟙 (M.obj X)) ≫ 𝟙 (M.obj (M.obj X))) ≫ M.μ.app X := by
  rw [Category.comp_id, M.map_id, Category.id_comp, Category.id_comp]

private lemma idNatTrans_comonad_δ {D₀ : Type*} [Category* D₀] (N : Comonad D₀) (X : D₀) :
    𝟙 (N.obj X) ≫ N.δ.app X = N.δ.app X ≫ 𝟙 (N.obj (N.obj X)) ≫ N.map (𝟙 (N.obj X)) := by
  rw [N.map_id, Category.id_comp, Category.comp_id]; exact (Category.comp_id (N.δ.app X)).symm

/-- Canonical monad isomorphism `T.opComonad.unopMonad ≅ T`. -/
def Monad.opComonadUnopMonadIso (T : Monad C) : T.opComonad.unopMonad ≅ T where
  hom := ⟨⟨fun X ↦ 𝟙 (T.obj X), fun _ _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm⟩,
    fun _ ↦ Category.comp_id _, idNatTrans_monad_μ T⟩
  inv := ⟨⟨fun X ↦ 𝟙 (T.obj X), fun _ _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm⟩,
    fun _ ↦ Category.comp_id _, idNatTrans_monad_μ T⟩
  hom_inv_id := MonadHom.ext (funext fun X ↦ Category.comp_id (𝟙 (T.obj X)))
  inv_hom_id := MonadHom.ext (funext fun X ↦ Category.comp_id (𝟙 (T.obj X)))

/-- Canonical comonad isomorphism `G.unopMonad.opComonad ≅ G` on `Cᵒᵖ`. -/
def Comonad.unopMonadOpComonadIso (G : Comonad Cᵒᵖ) : G.unopMonad.opComonad ≅ G where
  hom := ⟨⟨fun X ↦ 𝟙 (G.obj X), fun _ _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm⟩,
    fun _ ↦ Category.id_comp _, idNatTrans_comonad_δ G⟩
  inv := ⟨⟨fun X ↦ 𝟙 (G.obj X), fun _ _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm⟩,
    fun _ ↦ Category.id_comp _, idNatTrans_comonad_δ G⟩
  hom_inv_id := ComonadHom.ext (funext fun X ↦ Category.comp_id (𝟙 (G.obj X)))
  inv_hom_id := ComonadHom.ext (funext fun X ↦ Category.comp_id (𝟙 (G.obj X)))

/-- Canonical comonad isomorphism `G.opMonad.unopComonad ≅ G`. -/
def Comonad.opMonadUnopComonadIso (G : Comonad C) : G.opMonad.unopComonad ≅ G where
  hom := ⟨⟨fun X ↦ 𝟙 (G.obj X), fun _ _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm⟩,
    fun _ ↦ Category.id_comp _, idNatTrans_comonad_δ G⟩
  inv := ⟨⟨fun X ↦ 𝟙 (G.obj X), fun _ _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm⟩,
    fun _ ↦ Category.id_comp _, idNatTrans_comonad_δ G⟩
  hom_inv_id := ComonadHom.ext (funext fun X ↦ Category.comp_id (𝟙 (G.obj X)))
  inv_hom_id := ComonadHom.ext (funext fun X ↦ Category.comp_id (𝟙 (G.obj X)))

/-- Canonical monad isomorphism `T.unopComonad.opMonad ≅ T` on `Cᵒᵖ`. -/
def Monad.unopComonadOpMonadIso (T : Monad Cᵒᵖ) : T.unopComonad.opMonad ≅ T where
  hom := ⟨⟨fun X ↦ 𝟙 (T.obj X), fun _ _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm⟩,
    fun _ ↦ Category.comp_id _, idNatTrans_monad_μ T⟩
  inv := ⟨⟨fun X ↦ 𝟙 (T.obj X), fun _ _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm⟩,
    fun _ ↦ Category.comp_id _, idNatTrans_monad_μ T⟩
  hom_inv_id := MonadHom.ext (funext fun X ↦ Category.comp_id (𝟙 (T.obj X)))
  inv_hom_id := MonadHom.ext (funext fun X ↦ Category.comp_id (𝟙 (T.obj X)))

variable (C)

/-- Functorial assignment `(Monad C)ᵒᵖ ⥤ Comonad Cᵒᵖ` sending `T` to `T.opComonad`. -/
@[expose] def Monad.opComonadFunctor : (Monad C)ᵒᵖ ⥤ Comonad Cᵒᵖ where
  obj T := (unop T).opComonad; map θ := θ.unop.opComonadHom

/-- Object action of `Monad.opComonadFunctor C`. -/
@[simp, grind =] lemma Monad.opComonadFunctor_obj (T : (Monad C)ᵒᵖ) :
    (Monad.opComonadFunctor C).obj T = (unop T).opComonad := rfl

/-- Morphism action of `Monad.opComonadFunctor C`. -/
@[simp, grind =] lemma Monad.opComonadFunctor_map {T₁ T₂ : (Monad C)ᵒᵖ} (θ : T₁ ⟶ T₂) :
    (Monad.opComonadFunctor C).map θ = θ.unop.opComonadHom := rfl

/-- Inverse functor `Comonad Cᵒᵖ ⥤ (Monad C)ᵒᵖ` sending `G` to `op G.unopMonad`. -/
@[expose] def Comonad.unopMonadOpFunctor : Comonad Cᵒᵖ ⥤ (Monad C)ᵒᵖ where
  obj G := op G.unopMonad; map ϑ := op ϑ.unopMonadHom

/-- Object action of `Comonad.unopMonadOpFunctor C`. -/
@[simp, grind =] lemma Comonad.unopMonadOpFunctor_obj (G : Comonad Cᵒᵖ) :
    (Comonad.unopMonadOpFunctor C).obj G = op G.unopMonad := rfl

/-- Morphism action of `Comonad.unopMonadOpFunctor C`. -/
@[simp, grind =] lemma Comonad.unopMonadOpFunctor_map {G₁ G₂ : Comonad Cᵒᵖ} (ϑ : G₁ ⟶ G₂) :
    (Comonad.unopMonadOpFunctor C).map ϑ = op ϑ.unopMonadHom := rfl

/-- Categorical equivalence `(Monad C)ᵒᵖ ≌ Comonad Cᵒᵖ` for opposite monad–comonad duality. -/
def Monad.opComonadEquiv : (Monad C)ᵒᵖ ≌ Comonad Cᵒᵖ where
  functor := Monad.opComonadFunctor C; inverse := Comonad.unopMonadOpFunctor C
  unitIso := NatIso.ofComponents (fun T ↦ Iso.op (Monad.opComonadUnopMonadIso (unop T)))
    (fun f ↦ Quiver.Hom.unop_inj (MonadHom.ext (funext fun X ↦
      (Category.id_comp (f.unop.app X)).trans (Category.comp_id (f.unop.app X)).symm)))
  counitIso := NatIso.ofComponents Comonad.unopMonadOpComonadIso (fun f ↦
    ComonadHom.ext (funext fun X ↦
      (Category.comp_id (f.app X)).trans (Category.id_comp (f.app X)).symm))
  functor_unitIso_comp T := ComonadHom.ext (funext fun X ↦
    Category.comp_id (𝟙 (op ((unop T).obj (unop X)))))

/-- Functorial assignment `(Comonad C)ᵒᵖ ⥤ Monad Cᵒᵖ` sending `G` to `G.opMonad`. -/
@[expose] def Comonad.opMonadFunctor : (Comonad C)ᵒᵖ ⥤ Monad Cᵒᵖ where
  obj G := (unop G).opMonad; map ϑ := ϑ.unop.opMonadHom

/-- Object action of `Comonad.opMonadFunctor C`. -/
@[simp, grind =] lemma Comonad.opMonadFunctor_obj (G : (Comonad C)ᵒᵖ) :
    (Comonad.opMonadFunctor C).obj G = (unop G).opMonad := rfl

/-- Morphism action of `Comonad.opMonadFunctor C`. -/
@[simp, grind =] lemma Comonad.opMonadFunctor_map {G₁ G₂ : (Comonad C)ᵒᵖ} (ϑ : G₁ ⟶ G₂) :
    (Comonad.opMonadFunctor C).map ϑ = ϑ.unop.opMonadHom := rfl

/-- Inverse functor `Monad Cᵒᵖ ⥤ (Comonad C)ᵒᵖ` sending `T` to `op T.unopComonad`. -/
@[expose] def Monad.unopComonadOpFunctor : Monad Cᵒᵖ ⥤ (Comonad C)ᵒᵖ where
  obj T := op T.unopComonad; map θ := op θ.unopComonadHom

/-- Object action of `Monad.unopComonadOpFunctor C`. -/
@[simp, grind =] lemma Monad.unopComonadOpFunctor_obj (T : Monad Cᵒᵖ) :
    (Monad.unopComonadOpFunctor C).obj T = op T.unopComonad := rfl

/-- Morphism action of `Monad.unopComonadOpFunctor C`. -/
@[simp, grind =] lemma Monad.unopComonadOpFunctor_map {T₁ T₂ : Monad Cᵒᵖ} (θ : T₁ ⟶ T₂) :
    (Monad.unopComonadOpFunctor C).map θ = op θ.unopComonadHom := rfl

/-- Categorical equivalence `(Comonad C)ᵒᵖ ≌ Monad Cᵒᵖ` dual to `Monad.opComonadEquiv`. -/
def Comonad.opMonadEquiv : (Comonad C)ᵒᵖ ≌ Monad Cᵒᵖ where
  functor := Comonad.opMonadFunctor C; inverse := Monad.unopComonadOpFunctor C
  unitIso := NatIso.ofComponents (fun G ↦ Iso.op (Comonad.opMonadUnopComonadIso (unop G)))
    (fun f ↦ Quiver.Hom.unop_inj (ComonadHom.ext (funext fun X ↦
      (Category.id_comp (f.unop.app X)).trans (Category.comp_id (f.unop.app X)).symm)))
  counitIso := NatIso.ofComponents Monad.unopComonadOpMonadIso (fun f ↦
    MonadHom.ext (funext fun X ↦
      (Category.comp_id (f.app X)).trans (Category.id_comp (f.app X)).symm))
  functor_unitIso_comp G := MonadHom.ext (funext fun X ↦
    Category.comp_id (𝟙 (op ((unop G).obj (unop X)))))

end OppositeDuality

/-! ### Augmented Comonad Simplicial Resolution and Functoriality -/

namespace Comonad
variable {D : Type u₂} [Category.{v₂} D]

/-- The counit `G.ε.app Y` coequalizes `d^0_1` and `d^0_0` on `G.simplicialResolution.obj Y`. -/
@[reassoc] lemma simplicialResolution_δ_one_comp_ε (G : Comonad D) (Y : D) :
    (G.simplicialResolution.obj Y).δ (1 : Fin 2) ≫ G.ε.app Y =
      (G.simplicialResolution.obj Y).δ (0 : Fin 2) ≫ G.ε.app Y := by
  have h := G.resolutionFace_comp_resolutionFace_app 0 0 0 le_rfl Y
  rw [Fin.succ_zero_eq_one, Fin.castSucc_zero, ← G.simplicialResolution_δ Y 1,
    ← G.simplicialResolution_δ Y 0, G.resolutionFace_zero_app 0 Y] at h; exact h

/-- Every pair of vertex maps `g₁, g₂ : ⦋0⦌ ⟶ i` is coequalized by `G.ε.app Y`. -/
@[reassoc] lemma simplicialResolution_vertex_comp_ε (G : Comonad D) (Y : D)
    (i : SimplexCategory) (g₁ g₂ : ⦋0⦌ ⟶ i) :
    (G.simplicialResolution.obj Y).map g₁.op ≫ G.ε.app Y =
      (G.simplicialResolution.obj Y).map g₂.op ≫ G.ε.app Y := by
  let X := G.simplicialResolution.obj Y; let εY : X.obj (op ⦋0⦌) ⟶ Y := G.ε.app Y
  change X.map g₁.op ≫ εY = X.map g₂.op ≫ εY
  have haux : ∀ {n : ℕ} {a b : Fin (n + 1)} (hab : a ≤ b),
      X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ a).op ≫ εY =
        X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ b).op ≫ εY := fun {n a b} hab ↦ by
    let e : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.mkOfLe a b hab
    have he1 : SimplexCategory.δ 1 ≫ e = SimplexCategory.const ⦋0⦌ ⦋n⦌ a := by
      ext x; fin_cases x; rfl
    have he0 : SimplexCategory.δ 0 ≫ e = SimplexCategory.const ⦋0⦌ ⦋n⦌ b := by
      ext x; fin_cases x; rfl
    rw [← he1, ← he0, op_comp, op_comp, X.map_comp_assoc, X.map_comp_assoc]
    exact congrArg (X.map e.op ≫ ·) (G.simplicialResolution_δ_one_comp_ε Y)
  cases i using SimplexCategory.rec with
  | mk n =>
    have hg1 : g₁ = SimplexCategory.const ⦋0⦌ ⦋n⦌ (g₁.toOrderHom 0) := by ext x; fin_cases x; rfl
    have hg2 : g₂ = SimplexCategory.const ⦋0⦌ ⦋n⦌ (g₂.toOrderHom 0) := by ext x; fin_cases x; rfl
    rw [hg1, hg2]
    exact (le_total (g₁.toOrderHom 0) (g₂.toOrderHom 0)).elim haux fun hge ↦ (haux hge).symm

/-- Augmented simplicial resolution functor `D ⥤ SimplicialObject.Augmented D` of `G`. -/
@[expose] noncomputable def augmentedSimplicialResolutionSimplicialResolution (G : Comonad D) :
    D ⥤ SimplicialObject.Augmented D where
  obj Y := (G.simplicialResolution.obj Y).augment Y (G.ε.app Y)
    (G.simplicialResolution_vertex_comp_ε Y)
  map {Y₁ Y₂} f :=
    { left := G.simplicialResolution.map f, right := f
      w := by
        ext ⟨k⟩; let X₁ := G.simplicialResolution.obj Y₁; let X₂ := G.simplicialResolution.obj Y₂
        let φ : X₁ ⟶ X₂ := G.simplicialResolution.map f
        let ε₁ : X₁.obj (op ⦋0⦌) ⟶ Y₁ := G.ε.app Y₁; let ε₂ : X₂.obj (op ⦋0⦌) ⟶ Y₂ := G.ε.app Y₂
        change φ.app (op k) ≫ (X₂.map (SimplexCategory.const ⦋0⦌ k 0).op ≫ ε₂) =
          (X₁.map (SimplexCategory.const ⦋0⦌ k 0).op ≫ ε₁) ≫ f
        rw [← Category.assoc, ← φ.naturality, Category.assoc, Category.assoc]
        exact congrArg (X₁.map (SimplexCategory.const ⦋0⦌ k 0).op ≫ ·) (G.ε.naturality f) }
  map_id Y := SimplicialObject.Augmented.hom_ext _ _ (G.simplicialResolution.map_id Y) rfl
  map_comp f g := SimplicialObject.Augmented.hom_ext _ _ (G.simplicialResolution.map_comp f g) rfl

/-- Definitional unfolding of `G.augmentedSimplicialResolutionSimplicialResolution.obj Y`. -/
lemma augmentedSimplicialResolution_obj_def (G : Comonad D) (Y : D) :
    G.augmentedSimplicialResolutionSimplicialResolution.obj Y =
      (G.simplicialResolution.obj Y).augment Y (G.ε.app Y)
      (G.simplicialResolution_vertex_comp_ε Y) := rfl

/-- Underlying simplicial object of `G.augmentedSimplicialResolutionSimplicialResolution.obj Y`. -/
@[simp, grind =]
lemma augmentedSimplicialResolution_obj_left_simplicial_resolution (G : Comonad D) (Y : D) :
    (G.augmentedSimplicialResolutionSimplicialResolution.obj Y).left =
      G.simplicialResolution.obj Y := rfl

/-- Augmentation target object of `G.augmentedSimplicialResolutionSimplicialResolution.obj Y`. -/
@[simp, grind =]
lemma augmentedSimplicialResolution_obj_right_simplicial_resolution (G : Comonad D) (Y : D) :
    (G.augmentedSimplicialResolutionSimplicialResolution.obj Y).right = Y := rfl

/-- Degree-`0` augmentation morphism of
`G.augmentedSimplicialResolutionSimplicialResolution.obj Y`. -/
@[simp, grind =]
lemma augmentedSimplicialResolution_obj_hom_app_zero (G : Comonad D) (Y : D) :
    (G.augmentedSimplicialResolutionSimplicialResolution.obj Y).hom.app (op ⦋0⦌) = G.ε.app Y :=
  SimplicialObject.augment_hom_zero _ _ _ (G.simplicialResolution_vertex_comp_ε Y)

/-- Simplicial component of `G.augmentedSimplicialResolutionSimplicialResolution.map f`. -/
@[simp, grind =]
lemma augmentedSimplicialResolution_map_left_simplicial_resolution (G : Comonad D) {Y₁ Y₂ : D}
    (f : Y₁ ⟶ Y₂) :
    (G.augmentedSimplicialResolutionSimplicialResolution.map f).left =
      G.simplicialResolution.map f := rfl

/-- Augmentation target component of
`G.augmentedSimplicialResolutionSimplicialResolution.map f`. -/
@[simp, grind =]
lemma augmentedSimplicialResolution_map_right_simplicial_resolution (G : Comonad D) {Y₁ Y₂ : D}
    (f : Y₁ ⟶ Y₂) :
    (G.augmentedSimplicialResolutionSimplicialResolution.map f).right = f := rfl

/-- Dropping the augmentation of `G.augmentedSimplicialResolutionSimplicialResolution` recovers
`G.simplicialResolution`. -/
@[simp, grind =]
lemma augmentedSimplicialResolution_comp_drop (G : Comonad D) :
    G.augmentedSimplicialResolutionSimplicialResolution ⋙ SimplicialObject.Augmented.drop =
      G.simplicialResolution := rfl

/-- Taking the augmentation point of `G.augmentedSimplicialResolutionSimplicialResolution` recovers
`𝟭 D`. -/
@[simp, grind =]
lemma augmentedSimplicialResolution_comp_point (G : Comonad D) :
    G.augmentedSimplicialResolutionSimplicialResolution ⋙ SimplicialObject.Augmented.point = 𝟭 D :=
  rfl

end Comonad

namespace ComonadHom
variable {D : Type u₂} [Category.{v₂} D]

/-- Stage natural transformations `ϑ^{(n)} : G₁^{(n)} ⟶ G₂^{(n)}` induced by `ϑ : G₁ ⟶ G₂`. -/
@[expose] def resolutionStageNatTrans {G₁ G₂ : Comonad D} (ϑ : G₁ ⟶ G₂) :
    ∀ n : ℕ, G₁.resolutionStage n ⟶ G₂.resolutionStage n
  | 0 => 𝟙 (𝟭 D)
  | n + 1 => whiskerRight (resolutionStageNatTrans ϑ n) (G₁ : D ⥤ D) ≫
      whiskerLeft (G₂.resolutionStage n) ϑ.toNatTrans

/-- Stage `0` of `ϑ.resolutionStageNatTrans` is `𝟙 (𝟭 D)`. -/
@[simp, grind =] lemma resolutionStageNatTrans_zero {G₁ G₂ : Comonad D} (ϑ : G₁ ⟶ G₂) :
    ϑ.resolutionStageNatTrans 0 = 𝟙 (𝟭 D) := rfl

/-- Recursive formula for `ϑ.resolutionStageNatTrans (n + 1)`. -/
lemma resolutionStageNatTrans_succ {G₁ G₂ : Comonad D} (ϑ : G₁ ⟶ G₂) (n : ℕ) :
    ϑ.resolutionStageNatTrans (n + 1) = whiskerRight (ϑ.resolutionStageNatTrans n) (G₁ : D ⥤ D) ≫
      whiskerLeft (G₂.resolutionStage n) ϑ.toNatTrans := rfl

/-- Component of `ϑ.resolutionStageNatTrans 0` at `Y`. -/
@[simp, grind =] lemma resolutionStageNatTrans_zero_app {G₁ G₂ : Comonad D} (ϑ : G₁ ⟶ G₂) (Y : D) :
    (ϑ.resolutionStageNatTrans 0).app Y = 𝟙 Y := rfl

/-- Component of `ϑ.resolutionStageNatTrans (n + 1)` at `Y`. -/
@[simp, grind =] lemma resolutionStageNatTrans_succ_app {G₁ G₂ : Comonad D} (ϑ : G₁ ⟶ G₂)
    (n : ℕ) (Y : D) : (ϑ.resolutionStageNatTrans (n + 1)).app Y =
      G₁.map ((ϑ.resolutionStageNatTrans n).app Y) ≫ ϑ.app ((G₂.resolutionStage n).obj Y) := rfl

/-- Naturality-swapped component formula for `ϑ.resolutionStageNatTrans (n + 1)` at `Y`. -/
lemma resolutionStageNatTrans_succ_app' {G₁ G₂ : Comonad D} (ϑ : G₁ ⟶ G₂) (n : ℕ) (Y : D) :
    (ϑ.resolutionStageNatTrans (n + 1)).app Y =
      ϑ.app ((G₁.resolutionStage n).obj Y) ≫ G₂.map ((ϑ.resolutionStageNatTrans n).app Y) :=
  ϑ.toNatTrans.naturality ((ϑ.resolutionStageNatTrans n).app Y)

/-- Stage natural transformation of the identity comonad morphism `𝟙 G`. -/
@[simp, grind =] lemma resolutionStageNatTrans_id (G : Comonad D) (n : ℕ) :
    (𝟙 G : G ⟶ G).resolutionStageNatTrans n = 𝟙 (G.resolutionStage n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext Y; rw [resolutionStageNatTrans_succ_app, ih]
    simp only [NatTrans.id_app, ComonadHom.id_toNatTrans, Functor.map_id, Category.id_comp]; rfl

/-- Stage natural transformations preserve composition of comonad morphisms. -/
@[simp, grind =] lemma resolutionStageNatTrans_comp {G₁ G₂ G₃ : Comonad D}
    (ϑ₁ : G₁ ⟶ G₂) (ϑ₂ : G₂ ⟶ G₃) (n : ℕ) :
    (ϑ₁ ≫ ϑ₂).resolutionStageNatTrans n =
      ϑ₁.resolutionStageNatTrans n ≫ ϑ₂.resolutionStageNatTrans n := by
  induction n with
  | zero => ext Y; exact (Category.id_comp (𝟙 Y)).symm
  | succ n ih =>
    ext Y; rw [resolutionStageNatTrans_succ_app, ih]
    simp only [NatTrans.comp_app, ComonadHom.comp_toNatTrans, resolutionStageNatTrans_succ_app]
    let f₁ : (G₁.resolutionStage n).obj Y ⟶ (G₂.resolutionStage n).obj Y :=
      (ϑ₁.resolutionStageNatTrans n).app Y
    let f₂ : (G₂.resolutionStage n).obj Y ⟶ (G₃.resolutionStage n).obj Y :=
      (ϑ₂.resolutionStageNatTrans n).app Y
    change G₁.map (f₁ ≫ f₂) ≫ (ϑ₁.app _ ≫ ϑ₂.app _) =
      (G₁.map f₁ ≫ ϑ₁.app _) ≫ (G₂.map f₂ ≫ ϑ₂.app _)
    rw [G₁.map_comp, Category.assoc, Category.assoc, ← Category.assoc (ϑ₁.app _),
      ← ϑ₁.toNatTrans.naturality f₂, Category.assoc]

private lemma stage_nat_succ_step {G₁ G₂ : Comonad D} (ϑ : G₁ ⟶ G₂) {A₁ B₁ A₂ B₂ : D}
    (f₁ : A₁ ⟶ A₂) (g₂ : A₂ ⟶ B₂) (g₁ : A₁ ⟶ B₁) (f₀ : B₁ ⟶ B₂) (h : f₁ ≫ g₂ = g₁ ≫ f₀) :
    (G₁.map f₁ ≫ ϑ.app A₂) ≫ G₂.map g₂ = G₁.map g₁ ≫ (G₁.map f₀ ≫ ϑ.app B₂) := by
  rw [Category.assoc, ← ϑ.toNatTrans.naturality g₂, ← Category.assoc, ← G₁.map_comp, h,
    G₁.map_comp, Category.assoc]

/-- Stage natural transformations of a comonad morphism commute with all resolution faces. -/
@[reassoc (attr := simp)]
lemma resolutionStageNatTrans_comp_resolutionFace {G₁ G₂ : Comonad D} (ϑ : G₁ ⟶ G₂)
    (n : ℕ) (i : Fin (n + 1)) :
    ϑ.resolutionStageNatTrans (n + 1) ≫ G₂.resolutionFace n i =
      G₁.resolutionFace n i ≫ ϑ.resolutionStageNatTrans n := by
  induction n with
  | zero =>
    induction i using Fin.cases with
    | zero =>
      ext Y; simp only [NatTrans.comp_app, Comonad.resolutionFace_zero_app,
        resolutionStageNatTrans_succ_app, resolutionStageNatTrans_zero_app]
      change (G₁.map (𝟙 Y) ≫ ϑ.app Y) ≫ G₂.ε.app Y = G₁.ε.app Y ≫ 𝟙 Y
      rw [G₁.map_id, Category.id_comp, ϑ.app_ε Y]; exact (Category.comp_id _).symm
    | succ j => exact Fin.elim0 j
  | succ n ih =>
    ext Y; induction i using Fin.cases with
    | zero =>
      simp only [NatTrans.comp_app, Comonad.resolutionFace_zero_app,
        resolutionStageNatTrans_succ_app' ϑ (n + 1) Y]
      let f₁ : (G₁.resolutionStage (n + 1)).obj Y ⟶ (G₂.resolutionStage (n + 1)).obj Y :=
        (ϑ.resolutionStageNatTrans (n + 1)).app Y
      change (ϑ.app _ ≫ G₂.map f₁) ≫ G₂.ε.app _ = G₁.ε.app _ ≫ f₁
      rw [Category.assoc, G₂.ε.naturality f₁, ← Category.assoc, ϑ.app_ε]; rfl
    | succ i =>
      simp only [NatTrans.comp_app, Comonad.resolutionFace_succ_app,
        resolutionStageNatTrans_succ_app]
      exact stage_nat_succ_step ϑ ((ϑ.resolutionStageNatTrans (n + 1)).app Y)
        ((G₂.resolutionFace n i).app Y) ((G₁.resolutionFace n i).app Y)
        ((ϑ.resolutionStageNatTrans n).app Y) (congr_app (ih i) Y)

/-- Stage natural transformations of a comonad morphism commute with all resolution degeneracies. -/
@[reassoc (attr := simp)]
lemma resolutionStageNatTrans_comp_resolutionDegeneracy {G₁ G₂ : Comonad D} (ϑ : G₁ ⟶ G₂)
    (n : ℕ) (i : Fin (n + 1)) :
    ϑ.resolutionStageNatTrans (n + 1) ≫ G₂.resolutionDegeneracy n i =
      G₁.resolutionDegeneracy n i ≫ ϑ.resolutionStageNatTrans (n + 2) := by
  induction n with
  | zero =>
    induction i using Fin.cases with
    | zero =>
      ext Y; simp only [NatTrans.comp_app, Comonad.resolutionDegeneracy_zero_app,
        resolutionStageNatTrans_succ_app, resolutionStageNatTrans_zero_app]
      change (G₁.map (𝟙 Y) ≫ ϑ.app Y) ≫ G₂.δ.app Y =
        G₁.δ.app Y ≫ (G₁.map (G₁.map (𝟙 Y) ≫ ϑ.app Y) ≫ ϑ.app (G₂.obj Y))
      rw [G₁.map_id, Category.id_comp, ϑ.app_δ Y, ← ϑ.toNatTrans.naturality (ϑ.app Y)]
    | succ j => exact Fin.elim0 j
  | succ n ih =>
    ext Y; induction i using Fin.cases with
    | zero =>
      simp only [NatTrans.comp_app, Comonad.resolutionDegeneracy_zero_app]
      let f₁ : (G₁.resolutionStage (n + 1)).obj Y ⟶ (G₂.resolutionStage (n + 1)).obj Y :=
        (ϑ.resolutionStageNatTrans (n + 1)).app Y
      rw [resolutionStageNatTrans_succ_app' ϑ (n + 1) Y,
        resolutionStageNatTrans_succ_app' ϑ (n + 2) Y,
        resolutionStageNatTrans_succ_app' ϑ (n + 1) Y]
      change (ϑ.app _ ≫ G₂.map f₁) ≫ G₂.δ.app _ =
        G₁.δ.app _ ≫ (ϑ.app _ ≫ G₂.map (ϑ.app _ ≫ G₂.map f₁))
      rw [Category.assoc, G₂.δ.naturality f₁, ← Category.assoc, ϑ.app_δ]
      simp only [Category.assoc, Functor.map_comp]; rfl
    | succ i =>
      simp only [NatTrans.comp_app, Comonad.resolutionDegeneracy_succ_app,
        resolutionStageNatTrans_succ_app]
      exact stage_nat_succ_step ϑ ((ϑ.resolutionStageNatTrans (n + 1)).app Y)
        ((G₂.resolutionDegeneracy n i).app Y) ((G₁.resolutionDegeneracy n i).app Y)
        ((ϑ.resolutionStageNatTrans (n + 2)).app Y) (congr_app (ih i) Y)

/-- Natural transformation `G₁.simplicialResolution ⟶ G₂.simplicialResolution` induced by `ϑ`. -/
@[expose] noncomputable def simplicialResolutionNatTrans {G₁ G₂ : Comonad D} (ϑ : G₁ ⟶ G₂) :
    G₁.simplicialResolution ⟶ G₂.simplicialResolution where
  app Y :=
    { app Δ := (ϑ.resolutionStageNatTrans ((unop Δ).len + 1)).app Y
      naturality {_ _} g := by
        let X₁ := G₁.simplicialResolution.obj Y; let X₂ := G₂.simplicialResolution.obj Y
        let α (a : SimplexCategory) : X₁.obj (op a) ⟶ X₂.obj (op a) :=
          (ϑ.resolutionStageNatTrans (a.len + 1)).app Y
        let P : MorphismProperty SimplexCategory := fun a b f ↦
          X₁.map f.op ≫ α a = α b ≫ X₂.map f.op
        have _ : P.IsMultiplicative :=
          { id_mem a := by
              change X₁.map (𝟙 (op a)) ≫ α a = α a ≫ X₂.map (𝟙 (op a))
              rw [X₁.map_id, X₂.map_id, Category.id_comp, Category.comp_id]
            comp_mem f₁ f₂ hf₁ hf₂ := by
              dsimp only [P] at hf₁ hf₂ ⊢
              rw [op_comp, X₁.map_comp, X₂.map_comp, Category.assoc, hf₁,
                ← Category.assoc, hf₂, Category.assoc] }
        have htop := SimplexCategory.morphismProperty_eq_top P
          (fun {n} i ↦ by
            change X₁.δ i ≫ (ϑ.resolutionStageNatTrans (n + 1)).app Y =
              (ϑ.resolutionStageNatTrans (n + 2)).app Y ≫ X₂.δ i
            rw [G₁.simplicialResolution_δ Y i, G₂.simplicialResolution_δ Y i]
            exact (congr_app (ϑ.resolutionStageNatTrans_comp_resolutionFace (n + 1) i) Y).symm)
          (fun {n} i ↦ by
            change X₁.σ i ≫ (ϑ.resolutionStageNatTrans (n + 2)).app Y =
              (ϑ.resolutionStageNatTrans (n + 1)).app Y ≫ X₂.σ i
            rw [G₁.simplicialResolution_σ Y i, G₂.simplicialResolution_σ Y i]
            exact (congr_app (ϑ.resolutionStageNatTrans_comp_resolutionDegeneracy n i) Y).symm)
        exact (htop ▸ trivial : P g.unop) }
  naturality _ _ f := by ext ⟨k⟩; exact (ϑ.resolutionStageNatTrans (k.len + 1)).naturality f

/-- Degree-`n` component of `ϑ.simplicialResolutionNatTrans.app Y`. -/
@[simp, grind =] lemma simplicialResolutionNatTrans_app_app {G₁ G₂ : Comonad D} (ϑ : G₁ ⟶ G₂)
    (Y : D) (n : ℕ) : (ϑ.simplicialResolutionNatTrans.app Y).app (op ⦋n⦌) =
      (ϑ.resolutionStageNatTrans (n + 1)).app Y := rfl

/-- Simplicial resolution natural transformation induced by `𝟙 G`. -/
@[simp, grind =] lemma simplicialResolutionNatTrans_id (G : Comonad D) :
    (𝟙 G : G ⟶ G).simplicialResolutionNatTrans = 𝟙 G.simplicialResolution := by
  ext Y ⟨k⟩; exact congr_app (resolutionStageNatTrans_id G (k.len + 1)) Y

/-- Simplicial resolution natural transformations preserve composition of comonad morphisms. -/
@[simp, grind =] lemma simplicialResolutionNatTrans_comp {G₁ G₂ G₃ : Comonad D}
    (ϑ₁ : G₁ ⟶ G₂) (ϑ₂ : G₂ ⟶ G₃) : (ϑ₁ ≫ ϑ₂).simplicialResolutionNatTrans =
      ϑ₁.simplicialResolutionNatTrans ≫ ϑ₂.simplicialResolutionNatTrans := by
  ext Y ⟨k⟩; exact congr_app (resolutionStageNatTrans_comp ϑ₁ ϑ₂ (k.len + 1)) Y

/-- Natural transformation
`G₁.augmentedSimplicialResolutionSimplicialResolution ⟶
G₂.augmentedSimplicialResolutionSimplicialResolution`
induced by a comonad morphism `ϑ : G₁ ⟶ G₂`. -/
@[expose] noncomputable def augmentedSimplicialResolutionNatTrans {G₁ G₂ : Comonad D}
    (ϑ : G₁ ⟶ G₂) :
    G₁.augmentedSimplicialResolutionSimplicialResolution ⟶
      G₂.augmentedSimplicialResolutionSimplicialResolution where
  app Y :=
    { left := ϑ.simplicialResolutionNatTrans.app Y, right := 𝟙 Y
      w := by
        ext ⟨k⟩; let X₁ := G₁.simplicialResolution.obj Y; let X₂ := G₂.simplicialResolution.obj Y
        let ε₁ : X₁.obj (op ⦋0⦌) ⟶ Y := G₁.ε.app Y; let ε₂ : X₂.obj (op ⦋0⦌) ⟶ Y := G₂.ε.app Y
        let ψ : X₁ ⟶ X₂ := ϑ.simplicialResolutionNatTrans.app Y
        change ψ.app (op k) ≫ (X₂.map (SimplexCategory.const ⦋0⦌ k 0).op ≫ ε₂) =
          (X₁.map (SimplexCategory.const ⦋0⦌ k 0).op ≫ ε₁) ≫ 𝟙 Y
        rw [Category.comp_id, ← Category.assoc, ← ψ.naturality, Category.assoc]; congr 1
        change (G₁.map (𝟙 Y) ≫ ϑ.app Y) ≫ G₂.ε.app Y = G₁.ε.app Y
        rw [G₁.map_id, Category.id_comp, ϑ.app_ε Y] }
  naturality _ _ f := SimplicialObject.Augmented.hom_ext _ _
    (ϑ.simplicialResolutionNatTrans.naturality f)
    ((Category.comp_id f).trans (Category.id_comp f).symm)

/-- Simplicial component of `ϑ.augmentedSimplicialResolutionNatTrans.app Y`. -/
@[simp, grind =] lemma augmentedSimplicialResolutionNatTrans_app_left {G₁ G₂ : Comonad D}
    (ϑ : G₁ ⟶ G₂) (Y : D) :
    (ϑ.augmentedSimplicialResolutionNatTrans.app Y).left = ϑ.simplicialResolutionNatTrans.app Y :=
  rfl

/-- Augmentation target component of `ϑ.augmentedSimplicialResolutionNatTrans.app Y`. -/
@[simp, grind =] lemma augmentedSimplicialResolutionNatTrans_app_right {G₁ G₂ : Comonad D}
    (ϑ : G₁ ⟶ G₂) (Y : D) : (ϑ.augmentedSimplicialResolutionNatTrans.app Y).right = 𝟙 Y := rfl

/-- Augmented simplicial resolution natural transformation induced by `𝟙 G`. -/
@[simp, grind =] lemma augmentedSimplicialResolutionNatTrans_id (G : Comonad D) :
    (𝟙 G : G ⟶ G).augmentedSimplicialResolutionNatTrans =
      𝟙 G.augmentedSimplicialResolutionSimplicialResolution := by
  ext Y : 2; exact SimplicialObject.Augmented.hom_ext _ _
    (congr_app (simplicialResolutionNatTrans_id G) Y) rfl

/-- Augmented simplicial resolution natural transformations preserve composition. -/
@[simp, grind =] lemma augmentedSimplicialResolutionNatTrans_comp {G₁ G₂ G₃ : Comonad D}
    (ϑ₁ : G₁ ⟶ G₂) (ϑ₂ : G₂ ⟶ G₃) :
    (ϑ₁ ≫ ϑ₂).augmentedSimplicialResolutionNatTrans =
      ϑ₁.augmentedSimplicialResolutionNatTrans ≫ ϑ₂.augmentedSimplicialResolutionNatTrans := by
  ext Y : 2; exact SimplicialObject.Augmented.hom_ext _ _
    (congr_app (simplicialResolutionNatTrans_comp ϑ₁ ϑ₂) Y) (Category.id_comp (𝟙 Y)).symm

end ComonadHom

namespace Comonad
variable (D : Type u₂) [Category.{v₂} D]

/-- Functor `Comonad D ⥤ (D ⥤ SimplicialObject D)` assembling comonad simplicial resolutions. -/
@[expose] noncomputable def simplicialResolutionFunctor : Comonad D ⥤ (D ⥤ SimplicialObject D) where
  obj G := G.simplicialResolution; map ϑ := ϑ.simplicialResolutionNatTrans
  map_id := ComonadHom.simplicialResolutionNatTrans_id
  map_comp := ComonadHom.simplicialResolutionNatTrans_comp

/-- Functor `Comonad D ⥤ (D ⥤ SimplicialObject.Augmented D)` assembling augmented resolutions. -/
@[expose] noncomputable def augmentedSimplicialResolutionFunctor :
    Comonad D ⥤ (D ⥤ SimplicialObject.Augmented D) where
  obj G := G.augmentedSimplicialResolutionSimplicialResolution
  map ϑ := ϑ.augmentedSimplicialResolutionNatTrans
  map_id := ComonadHom.augmentedSimplicialResolutionNatTrans_id
  map_comp := ComonadHom.augmentedSimplicialResolutionNatTrans_comp

end Comonad

/-! ### Monad Cosimplicial Resolution, Coaugmentation, and Functoriality (via Opposite Duality) -/

namespace Monad
variable {C : Type u₁} [Category.{v₁} C]

/-- The `n`-fold iterate `T^{(n)}` of a monad `T`, dual to `T.opComonad.resolutionStage n`. -/
@[expose] def cosimplicialStage (T : Monad C) (n : ℕ) : C ⥤ C :=
  (T.opComonad.resolutionStage n).unop

/-- Stage `0` of `T.cosimplicialStage` is `𝟭 C`. -/
@[simp, grind =] lemma cosimplicialStage_zero (T : Monad C) : T.cosimplicialStage 0 = 𝟭 C := rfl

/-- Recursive formula for `T.cosimplicialStage (n + 1)`. -/
@[simp, grind =] lemma cosimplicialStage_succ (T : Monad C) (n : ℕ) :
    T.cosimplicialStage (n + 1) = T.cosimplicialStage n ⋙ (T : C ⥤ C) := rfl

/-- Coface natural transformations `d_n^i : T^{(n)} ⟶ T^{(n+1)}` inserting `T.η` at `i`. -/
@[expose] def cosimplicialCoface (T : Monad C) (n : ℕ) (i : Fin (n + 1)) :
    T.cosimplicialStage n ⟶ T.cosimplicialStage (n + 1) :=
  NatTrans.unop (T.opComonad.resolutionFace n i)

/-- Codegeneracy natural transformations `s_n^i : T^{(n+2)} ⟶ T^{(n+1)}` applying `T.μ` at `i`. -/
@[expose] def cosimplicialCodegeneracy (T : Monad C) (n : ℕ) (i : Fin (n + 1)) :
    T.cosimplicialStage (n + 2) ⟶ T.cosimplicialStage (n + 1) :=
  NatTrans.unop (T.opComonad.resolutionDegeneracy n i)

/-- Component of the `0`-th cosimplicial coface `T.cosimplicialCoface n 0` at `X`. -/
@[simp, grind =] lemma cosimplicialCoface_zero_app (T : Monad C) (n : ℕ) (X : C) :
    (T.cosimplicialCoface n 0).app X = T.η.app ((T.cosimplicialStage n).obj X) :=
  congrArg Quiver.Hom.unop (T.opComonad.resolutionFace_zero_app n (op X))

/-- Component of the `(i + 1)`-st cosimplicial coface `T.cosimplicialCoface (n + 1) i.succ`. -/
@[simp, grind =] lemma cosimplicialCoface_succ_app (T : Monad C) (n : ℕ) (i : Fin (n + 1)) (X : C) :
    (T.cosimplicialCoface (n + 1) i.succ).app X = T.map ((T.cosimplicialCoface n i).app X) :=
  congrArg Quiver.Hom.unop (T.opComonad.resolutionFace_succ_app n i (op X))

/-- Component of the `0`-th cosimplicial codegeneracy `T.cosimplicialCodegeneracy n 0` at `X`. -/
@[simp, grind =] lemma cosimplicialCodegeneracy_zero_app (T : Monad C) (n : ℕ) (X : C) :
    (T.cosimplicialCodegeneracy n 0).app X = T.μ.app ((T.cosimplicialStage n).obj X) :=
  congrArg Quiver.Hom.unop (T.opComonad.resolutionDegeneracy_zero_app n (op X))

/-- Component of the `(i + 1)`-st cosimplicial codegeneracy at `X`. -/
@[simp, grind =] lemma cosimplicialCodegeneracy_succ_app (T : Monad C) (n : ℕ) (i : Fin (n + 1))
    (X : C) : (T.cosimplicialCodegeneracy (n + 1) i.succ).app X =
      T.map ((T.cosimplicialCodegeneracy n i).app X) :=
  congrArg Quiver.Hom.unop (T.opComonad.resolutionDegeneracy_succ_app n i (op X))

/-- First cosimplicial identity for `Monad.cosimplicialCoface`. -/
@[reassoc] lemma cosimplicialCoface_comp_cosimplicialCoface (T : Monad C) (n : ℕ)
    (i j : Fin (n + 1)) (h : i ≤ j) :
    T.cosimplicialCoface n i ≫ T.cosimplicialCoface (n + 1) j.succ =
      T.cosimplicialCoface n j ≫ T.cosimplicialCoface (n + 1) i.castSucc :=
  congrArg NatTrans.unop (T.opComonad.resolutionFace_comp_resolutionFace n i j h)

/-- Second cosimplicial identity for `cosimplicialCoface` and `cosimplicialCodegeneracy`. -/
@[reassoc] lemma cosimplicialCoface_comp_cosimplicialCodegeneracy_of_le (T : Monad C) (n : ℕ)
    (i : Fin (n + 2)) (j : Fin (n + 1)) (h : i ≤ j.castSucc) :
    T.cosimplicialCoface (n + 2) i.castSucc ≫ T.cosimplicialCodegeneracy (n + 1) j.succ =
      T.cosimplicialCodegeneracy n j ≫ T.cosimplicialCoface (n + 1) i :=
  congrArg NatTrans.unop (T.opComonad.resolutionDegeneracy_comp_resolutionFace_of_le n i j h)

/-- Left unit cosimplicial cancellation `d^i ≫ s^i = 𝟙`. -/
@[simp, reassoc (attr := simp)]
lemma cosimplicialCoface_comp_cosimplicialCodegeneracy_self (T : Monad C) (n : ℕ)
    (i : Fin (n + 1)) :
    T.cosimplicialCoface (n + 1) i.castSucc ≫ T.cosimplicialCodegeneracy n i = 𝟙 _ :=
  congrArg NatTrans.unop (T.opComonad.resolutionDegeneracy_comp_resolutionFace_self n i)

/-- Right unit cosimplicial cancellation `d^{i+1} ≫ s^i = 𝟙`. -/
@[simp, reassoc (attr := simp)]
lemma cosimplicialCoface_comp_cosimplicialCodegeneracy_succ (T : Monad C) (n : ℕ)
    (i : Fin (n + 1)) :
    T.cosimplicialCoface (n + 1) i.succ ≫ T.cosimplicialCodegeneracy n i = 𝟙 _ :=
  congrArg NatTrans.unop (T.opComonad.resolutionDegeneracy_comp_resolutionFace_succ n i)

/-- Fourth cosimplicial identity for `cosimplicialCoface` and `cosimplicialCodegeneracy`. -/
@[reassoc] lemma cosimplicialCoface_comp_cosimplicialCodegeneracy_of_gt (T : Monad C) (n : ℕ)
    (i : Fin (n + 2)) (j : Fin (n + 1)) (h : j.castSucc < i) :
    T.cosimplicialCoface (n + 2) i.succ ≫ T.cosimplicialCodegeneracy (n + 1) j.castSucc =
      T.cosimplicialCodegeneracy n j ≫ T.cosimplicialCoface (n + 1) i :=
  congrArg NatTrans.unop (T.opComonad.resolutionDegeneracy_comp_resolutionFace_of_gt n i j h)

/-- Fifth cosimplicial identity (associativity) for `cosimplicialCodegeneracy`. -/
@[reassoc] lemma cosimplicialCodegeneracy_comp_cosimplicialCodegeneracy (T : Monad C) (n : ℕ)
    (i j : Fin (n + 1)) (h : i ≤ j) :
    T.cosimplicialCodegeneracy (n + 1) i.castSucc ≫ T.cosimplicialCodegeneracy n j =
      T.cosimplicialCodegeneracy (n + 1) j.succ ≫ T.cosimplicialCodegeneracy n i :=
  congrArg NatTrans.unop (T.opComonad.resolutionDegeneracy_comp_resolutionDegeneracy n i j h)

/-- Cosimplicial resolution functor `C ⥤ CosimplicialObject C` of `T` (`n ↦ T^{(n+1)}(X)`). -/
@[expose] noncomputable def cosimplicialResolution (T : Monad C) : C ⥤ CosimplicialObject C where
  obj X := (T.opComonad.simplicialResolution.obj (op X)).unop
  map f := NatTrans.unop (T.opComonad.simplicialResolution.map f.op)
  map_id X := by
    ext Δ; change ((T.opComonad.simplicialResolution.map (𝟙 (op X))).app (op Δ)).unop = 𝟙 _
    rw [T.opComonad.simplicialResolution.map_id]; rfl
  map_comp f g := by
    ext Δ; change ((T.opComonad.simplicialResolution.map (g.op ≫ f.op)).app (op Δ)).unop = _
    rw [T.opComonad.simplicialResolution.map_comp]; rfl

/-- Degree-`n` object of `T.cosimplicialResolution.obj X`. -/
@[simp, grind =] lemma cosimplicialResolution_obj_obj (T : Monad C) (X : C) (n : ℕ) :
    (T.cosimplicialResolution.obj X).obj ⦋n⦌ = (T.cosimplicialStage (n + 1)).obj X := (rfl)

/-- Coface map `δ i` of `T.cosimplicialResolution.obj X`. -/
@[simp, grind =] lemma cosimplicialResolution_δ (T : Monad C) (X : C) {n : ℕ} (i : Fin (n + 2)) :
    (T.cosimplicialResolution.obj X).δ i = (T.cosimplicialCoface (n + 1) i).app X := by
  change ((T.opComonad.simplicialResolution.obj (op X)).δ i).unop = _
  rw [T.opComonad.simplicialResolution_δ]; rfl

/-- Codegeneracy map `σ i` of `T.cosimplicialResolution.obj X`. -/
@[simp, grind =] lemma cosimplicialResolution_σ (T : Monad C) (X : C) {n : ℕ} (i : Fin (n + 1)) :
    (T.cosimplicialResolution.obj X).σ i = (T.cosimplicialCodegeneracy n i).app X := by
  change ((T.opComonad.simplicialResolution.obj (op X)).σ i).unop = _
  rw [T.opComonad.simplicialResolution_σ]; rfl

/-- Degree-`n` component of `T.cosimplicialResolution.map f`. -/
@[simp, grind =] lemma cosimplicialResolution_map_app (T : Monad C) {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    (T.cosimplicialResolution.map f).app ⦋n⦌ = (T.cosimplicialStage (n + 1)).map f := (rfl)

/-- Every pair of vertex maps `g₁, g₂ : ⦋0⦌ ⟶ i` is equalized by `T.η.app X`. -/
@[reassoc] lemma η_comp_cosimplicialResolution_vertex (T : Monad C) (X : C)
    (i : SimplexCategory) (g₁ g₂ : ⦋0⦌ ⟶ i) :
    T.η.app X ≫ (T.cosimplicialResolution.obj X).map g₁ =
      T.η.app X ≫ (T.cosimplicialResolution.obj X).map g₂ :=
  congrArg Quiver.Hom.unop (T.opComonad.simplicialResolution_vertex_comp_ε (op X) i g₁ g₂)

/-- Coaugmented cosimplicial resolution functor `C ⥤ CosimplicialObject.Augmented C` of `T`. -/
@[expose] noncomputable def augmentedCosimplicialResolution (T : Monad C) :
    C ⥤ CosimplicialObject.Augmented C where
  obj X := (T.cosimplicialResolution.obj X).augment X (T.η.app X)
    (T.η_comp_cosimplicialResolution_vertex X)
  map {X₁ X₂} f :=
    { left := f, right := T.cosimplicialResolution.map f
      w := by
        ext k; let Y₁ := T.cosimplicialResolution.obj X₁; let Y₂ := T.cosimplicialResolution.obj X₂
        let φ : Y₁ ⟶ Y₂ := T.cosimplicialResolution.map f
        let η₁ : X₁ ⟶ Y₁.obj ⦋0⦌ := T.η.app X₁; let η₂ : X₂ ⟶ Y₂.obj ⦋0⦌ := T.η.app X₂
        change f ≫ (η₂ ≫ Y₂.map (SimplexCategory.const ⦋0⦌ k 0)) =
          (η₁ ≫ Y₁.map (SimplexCategory.const ⦋0⦌ k 0)) ≫ φ.app k
        rw [Category.assoc, φ.naturality, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ Y₂.map (SimplexCategory.const ⦋0⦌ k 0)) (T.η.naturality f) }
  map_id X := CosimplicialObject.Augmented.hom_ext _ _ rfl (T.cosimplicialResolution.map_id X)
  map_comp f g := CosimplicialObject.Augmented.hom_ext _ _ rfl
    (T.cosimplicialResolution.map_comp f g)

/-- Definitional unfolding of `T.augmentedCosimplicialResolution.obj X`. -/
lemma augmentedCosimplicialResolution_obj_def (T : Monad C) (X : C) :
    T.augmentedCosimplicialResolution.obj X = (T.cosimplicialResolution.obj X).augment X (T.η.app X)
      (T.η_comp_cosimplicialResolution_vertex X) := rfl

/-- Coaugmentation source object of `T.augmentedCosimplicialResolution.obj X`. -/
@[simp, grind =] lemma augmentedCosimplicialResolution_obj_left (T : Monad C) (X : C) :
    (T.augmentedCosimplicialResolution.obj X).left = X := rfl

/-- Underlying cosimplicial object of `T.augmentedCosimplicialResolution.obj X`. -/
@[simp, grind =] lemma augmentedCosimplicialResolution_obj_right (T : Monad C) (X : C) :
    (T.augmentedCosimplicialResolution.obj X).right = T.cosimplicialResolution.obj X := rfl

/-- Degree-`0` coaugmentation morphism of `T.augmentedCosimplicialResolution.obj X`. -/
@[simp, grind =] lemma augmentedCosimplicialResolution_obj_hom_app_zero (T : Monad C) (X : C) :
    (T.augmentedCosimplicialResolution.obj X).hom.app ⦋0⦌ = T.η.app X :=
  CosimplicialObject.augment_hom_zero _ _ _ (T.η_comp_cosimplicialResolution_vertex X)

/-- Coaugmentation source component of `T.augmentedCosimplicialResolution.map f`. -/
@[simp, grind =] lemma augmentedCosimplicialResolution_map_left (T : Monad C) {X₁ X₂ : C}
    (f : X₁ ⟶ X₂) : (T.augmentedCosimplicialResolution.map f).left = f := rfl

/-- Cosimplicial component of `T.augmentedCosimplicialResolution.map f`. -/
@[simp, grind =] lemma augmentedCosimplicialResolution_map_right (T : Monad C) {X₁ X₂ : C}
    (f : X₁ ⟶ X₂) : (T.augmentedCosimplicialResolution.map f).right =
      T.cosimplicialResolution.map f := rfl

/-- Dropping the coaugmentation of `T.augmentedCosimplicialResolution` recovers
`T.cosimplicialResolution`. -/
@[simp, grind =] lemma augmentedCosimplicialResolution_comp_drop (T : Monad C) :
    T.augmentedCosimplicialResolution ⋙ CosimplicialObject.Augmented.drop =
      T.cosimplicialResolution := rfl

/-- Taking the coaugmentation point of `T.augmentedCosimplicialResolution` recovers `𝟭 C`. -/
@[simp, grind =] lemma augmentedCosimplicialResolution_comp_point (T : Monad C) :
    T.augmentedCosimplicialResolution ⋙ CosimplicialObject.Augmented.point = 𝟭 C := rfl

end Monad

namespace MonadHom
variable {C : Type u₁} [Category.{v₁} C]

/-- Stage natural transformations `θ^{(n)} : T₁^{(n)} ⟶ T₂^{(n)}` induced by `θ : T₁ ⟶ T₂`. -/
@[expose] def cosimplicialStageNatTrans {T₁ T₂ : Monad C} (θ : T₁ ⟶ T₂) (n : ℕ) :
    T₁.cosimplicialStage n ⟶ T₂.cosimplicialStage n :=
  NatTrans.unop (θ.opComonadHom.resolutionStageNatTrans n)

/-- Stage `0` of `θ.cosimplicialStageNatTrans` is `𝟙 (𝟭 C)`. -/
@[simp, grind =] lemma cosimplicialStageNatTrans_zero {T₁ T₂ : Monad C} (θ : T₁ ⟶ T₂) :
    θ.cosimplicialStageNatTrans 0 = 𝟙 (𝟭 C) := rfl

/-- Component of `θ.cosimplicialStageNatTrans 0` at `X`. -/
@[simp, grind =] lemma cosimplicialStageNatTrans_zero_app {T₁ T₂ : Monad C} (θ : T₁ ⟶ T₂) (X : C) :
    (θ.cosimplicialStageNatTrans 0).app X = 𝟙 X := rfl

/-- Component of `θ.cosimplicialStageNatTrans (n + 1)` at `X`. -/
@[simp, grind =] lemma cosimplicialStageNatTrans_succ_app {T₁ T₂ : Monad C} (θ : T₁ ⟶ T₂)
    (n : ℕ) (X : C) : (θ.cosimplicialStageNatTrans (n + 1)).app X =
      θ.app ((T₁.cosimplicialStage n).obj X) ≫ T₂.map ((θ.cosimplicialStageNatTrans n).app X) :=
  rfl

/-- Stage natural transformation of the identity monad morphism `𝟙 T`. -/
@[simp, grind =] lemma cosimplicialStageNatTrans_id (T : Monad C) (n : ℕ) :
    (𝟙 T : T ⟶ T).cosimplicialStageNatTrans n = 𝟙 (T.cosimplicialStage n) :=
  congrArg NatTrans.unop (ComonadHom.resolutionStageNatTrans_id T.opComonad n)

/-- Stage natural transformations preserve composition of monad morphisms. -/
@[simp, grind =] lemma cosimplicialStageNatTrans_comp {T₁ T₂ T₃ : Monad C}
    (θ₁ : T₁ ⟶ T₂) (θ₂ : T₂ ⟶ T₃) (n : ℕ) :
    (θ₁ ≫ θ₂).cosimplicialStageNatTrans n =
      θ₁.cosimplicialStageNatTrans n ≫ θ₂.cosimplicialStageNatTrans n :=
  congrArg NatTrans.unop (ComonadHom.resolutionStageNatTrans_comp θ₂.opComonadHom θ₁.opComonadHom n)

/-- Stage natural transformations of a monad morphism commute with all cosimplicial cofaces. -/
@[reassoc (attr := simp)]
lemma cosimplicialCoface_comp_cosimplicialStageNatTrans {T₁ T₂ : Monad C} (θ : T₁ ⟶ T₂)
    (n : ℕ) (i : Fin (n + 1)) :
    T₁.cosimplicialCoface n i ≫ θ.cosimplicialStageNatTrans (n + 1) =
      θ.cosimplicialStageNatTrans n ≫ T₂.cosimplicialCoface n i :=
  congrArg NatTrans.unop (θ.opComonadHom.resolutionStageNatTrans_comp_resolutionFace n i)

/-- Stage natural transformations of a monad morphism commute with all codegeneracies. -/
@[reassoc (attr := simp)]
lemma cosimplicialCodegeneracy_comp_cosimplicialStageNatTrans {T₁ T₂ : Monad C} (θ : T₁ ⟶ T₂)
    (n : ℕ) (i : Fin (n + 1)) :
    T₁.cosimplicialCodegeneracy n i ≫ θ.cosimplicialStageNatTrans (n + 1) =
      θ.cosimplicialStageNatTrans (n + 2) ≫ T₂.cosimplicialCodegeneracy n i :=
  congrArg NatTrans.unop (θ.opComonadHom.resolutionStageNatTrans_comp_resolutionDegeneracy n i)

/-- Natural transformation `T₁.cosimplicialResolution ⟶ T₂.cosimplicialResolution` from `θ`. -/
@[expose] noncomputable def cosimplicialResolutionNatTrans {T₁ T₂ : Monad C} (θ : T₁ ⟶ T₂) :
    T₁.cosimplicialResolution ⟶ T₂.cosimplicialResolution where
  app X := NatTrans.unop (θ.opComonadHom.simplicialResolutionNatTrans.app (op X))
  naturality _ _ f := (congrArg NatTrans.unop
    (θ.opComonadHom.simplicialResolutionNatTrans.naturality f.op)).symm

/-- Degree-`n` component of `θ.cosimplicialResolutionNatTrans.app X`. -/
@[simp, grind =] lemma cosimplicialResolutionNatTrans_app_app {T₁ T₂ : Monad C} (θ : T₁ ⟶ T₂)
    (X : C) (n : ℕ) : (θ.cosimplicialResolutionNatTrans.app X).app ⦋n⦌ =
      (θ.cosimplicialStageNatTrans (n + 1)).app X := rfl

/-- Cosimplicial resolution natural transformation induced by `𝟙 T`. -/
@[simp, grind =] lemma cosimplicialResolutionNatTrans_id (T : Monad C) :
    (𝟙 T : T ⟶ T).cosimplicialResolutionNatTrans = 𝟙 T.cosimplicialResolution := by
  ext X k; exact congr_app (cosimplicialStageNatTrans_id T (k.len + 1)) X

/-- Cosimplicial resolution natural transformations preserve composition of monad morphisms. -/
@[simp, grind =] lemma cosimplicialResolutionNatTrans_comp {T₁ T₂ T₃ : Monad C}
    (θ₁ : T₁ ⟶ T₂) (θ₂ : T₂ ⟶ T₃) : (θ₁ ≫ θ₂).cosimplicialResolutionNatTrans =
      θ₁.cosimplicialResolutionNatTrans ≫ θ₂.cosimplicialResolutionNatTrans := by
  ext X k; exact congr_app (cosimplicialStageNatTrans_comp θ₁ θ₂ (k.len + 1)) X

/-- Natural transformation `T₁.augmentedCosimplicialResolution ⟶ T₂.augmentedCosimplicialResolution`
induced by a monad morphism `θ : T₁ ⟶ T₂`. -/
@[expose] noncomputable def augmentedCosimplicialResolutionNatTrans {T₁ T₂ : Monad C}
    (θ : T₁ ⟶ T₂) : T₁.augmentedCosimplicialResolution ⟶ T₂.augmentedCosimplicialResolution where
  app X :=
    { left := 𝟙 X, right := θ.cosimplicialResolutionNatTrans.app X
      w := by
        ext k; let Y₁ := T₁.cosimplicialResolution.obj X; let Y₂ := T₂.cosimplicialResolution.obj X
        let η₁ : X ⟶ Y₁.obj ⦋0⦌ := T₁.η.app X; let η₂ : X ⟶ Y₂.obj ⦋0⦌ := T₂.η.app X
        let ψ : Y₁ ⟶ Y₂ := θ.cosimplicialResolutionNatTrans.app X
        change 𝟙 X ≫ (η₂ ≫ Y₂.map (SimplexCategory.const ⦋0⦌ k 0)) =
          (η₁ ≫ Y₁.map (SimplexCategory.const ⦋0⦌ k 0)) ≫ ψ.app k
        rw [Category.id_comp, Category.assoc, ψ.naturality, ← Category.assoc]; congr 1
        change T₂.η.app X = T₁.η.app X ≫ (θ.app X ≫ T₂.map (𝟙 X))
        rw [T₂.map_id, Category.comp_id, θ.app_η X] }
  naturality _ _ f := CosimplicialObject.Augmented.hom_ext _ _
    ((Category.comp_id f).trans (Category.id_comp f).symm)
    (θ.cosimplicialResolutionNatTrans.naturality f)

/-- Coaugmentation source component of `θ.augmentedCosimplicialResolutionNatTrans.app X`. -/
@[simp, grind =] lemma augmentedCosimplicialResolutionNatTrans_app_left {T₁ T₂ : Monad C}
    (θ : T₁ ⟶ T₂) (X : C) : (θ.augmentedCosimplicialResolutionNatTrans.app X).left = 𝟙 X := rfl

/-- Cosimplicial component of `θ.augmentedCosimplicialResolutionNatTrans.app X`. -/
@[simp, grind =] lemma augmentedCosimplicialResolutionNatTrans_app_right {T₁ T₂ : Monad C}
    (θ : T₁ ⟶ T₂) (X : C) : (θ.augmentedCosimplicialResolutionNatTrans.app X).right =
      θ.cosimplicialResolutionNatTrans.app X := rfl

/-- Coaugmented cosimplicial resolution natural transformation induced by `𝟙 T`. -/
@[simp, grind =] lemma augmentedCosimplicialResolutionNatTrans_id (T : Monad C) :
    (𝟙 T : T ⟶ T).augmentedCosimplicialResolutionNatTrans =
      𝟙 T.augmentedCosimplicialResolution := by
  ext X : 2; exact CosimplicialObject.Augmented.hom_ext _ _ rfl
    (congr_app (cosimplicialResolutionNatTrans_id T) X)

/-- Coaugmented cosimplicial resolution natural transformations preserve composition. -/
@[simp, grind =] lemma augmentedCosimplicialResolutionNatTrans_comp {T₁ T₂ T₃ : Monad C}
    (θ₁ : T₁ ⟶ T₂) (θ₂ : T₂ ⟶ T₃) :
    (θ₁ ≫ θ₂).augmentedCosimplicialResolutionNatTrans =
      θ₁.augmentedCosimplicialResolutionNatTrans ≫ θ₂.augmentedCosimplicialResolutionNatTrans := by
  ext X : 2; exact CosimplicialObject.Augmented.hom_ext _ _ (Category.id_comp (𝟙 X)).symm
    (congr_app (cosimplicialResolutionNatTrans_comp θ₁ θ₂) X)

end MonadHom

namespace Monad
variable (C : Type u₁) [Category.{v₁} C]

/-- Functor `Monad C ⥤ (C ⥤ CosimplicialObject C)` assembling monad cosimplicial resolutions. -/
@[expose] noncomputable def cosimplicialResolutionFunctor :
    Monad C ⥤ (C ⥤ CosimplicialObject C) where
  obj T := T.cosimplicialResolution; map θ := θ.cosimplicialResolutionNatTrans
  map_id := MonadHom.cosimplicialResolutionNatTrans_id
  map_comp := MonadHom.cosimplicialResolutionNatTrans_comp

/-- Functor `Monad C ⥤ (C ⥤ CosimplicialObject.Augmented C)` assembling coaugmented resolutions. -/
@[expose] noncomputable def augmentedCosimplicialResolutionFunctor :
    Monad C ⥤ (C ⥤ CosimplicialObject.Augmented C) where
  obj T := T.augmentedCosimplicialResolution; map θ := θ.augmentedCosimplicialResolutionNatTrans
  map_id := MonadHom.augmentedCosimplicialResolutionNatTrans_id
  map_comp := MonadHom.augmentedCosimplicialResolutionNatTrans_comp

end Monad
end CategoryTheory
