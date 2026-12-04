module

public import PaperLib.CategoryTheory.Monad.ComonadicComparison
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
public import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
public import Mathlib.CategoryTheory.Monad.Limits

/-!
# Density Comonads, Coalgebra Triangles, and Adjunction Composition

Develops the general 2-categorical theory of density comonads, Street's correspondence between
comonad morphisms and coalgebra functors over the base category, Mac Lane's uniqueness of the
Eilenberg–Moore comonad comparison functor, Dubuc's universal property of the canonical coalgebra
lift of a diagram into its density comonad coalgebras, dense functors without fullness assumptions,
and composition of left Kan extensions and density comonads with adjunctions (together with a
finite-poset sharpness counterexample).

## Main declarations

- `Comonad.coalgebraFunctorOfComonadHom_faithful`, `Comonad.coalgebraFunctorOfComonadHom_full`,
  `Comonad.comonadHomOfCoalgebraFunctorOver`, `Comonad.comonadHomEquivCoalgebraFunctorOver`,
  `Comonad.comparison_forget_eq`, `Comonad.comparison_unique`: faithfulness and monic fullness of
  coalgebra pushforwards, Street's bijection over the base, and uniqueness of `Comonad.comparison`.
- `Functor.densityCounit`, `Functor.densityComul`, `Functor.densityComonad`,
  `Functor.densityComonadCongrIso`: the density comonad `Lan_P P` and its isomorphism invariance.
- `Functor.instIsDenseId`, `Functor.isDense_of_fullyFaithful_restrictedYoneda`,
  `Functor.isDense_iff_fullyFaithful_restrictedYoneda_general`,
  `Functor.isDense_iff_pointwise_densityComonad_iso_id`: Mac Lane's nerve and density-comonad
  characterizations of dense functors without fullness assumptions.
- `Functor.isLeftKanExtension_comp_adjunctions`, `Functor.hasLeftKanExtension_comp_adjunctions`,
  `Functor.leftKanExtensionCompAdjunctionsIso`, `Functor.sandwichComonad`,
  `Functor.densityComonadCompLeftAdjointIso`, `Functor.densityComonadCompOfIsDenseIso`,
  `Adjunction.hasLeftKanExtension_left`, `Adjunction.densityComonadIsoToComonad`,
  `Functor.hasLeftKanExtension_of_restrictedShrinkYoneda`,
  `Functor.densityComonadIsoRestrictedShrinkYoneda`, `Functor.FiveElemNonJoinPoset`,
  `Functor.not_hasLeftKanExtension_of_comp_adjunctions`: left Kan extensions and density comonads
  composed with adjunctions and presheaf nerves, plus a 5-element poset converse counterexample.
- `Functor.densityLift`, `Functor.densityComonadHomOfLift`, `Functor.comonadHomEquivDensityLift`,
  `Functor.coalgebraFunctorEquivDensityLift`, `Functor.hasTerminal_densityCoalgebra_iff_hasColimit`,
  `Functor.densityTerminalCoalgebraIsoColimit`: Dubuc's universal coalgebra lift and terminal
  coalgebra / colimit correspondence.
-/

@[expose] public section

namespace CategoryTheory

open Category Limits Opposite ConcreteCategory

/-! ### 1. Coalgebra triangles and uniqueness of the comonad comparison functor -/

namespace Comonad
section CoalgebraTriangles
universe v₁ v₂ u₁ u₂
variable {S : Type u₁} [Category.{v₁} S]

private lemma coalgebra_eq_of_A_eq {G : Comonad S} {M₁ M₂ : G.Coalgebra}
    (hA : M₁.A = M₂.A) (ha : eqToHom hA ≫ M₂.a = M₁.a ≫ G.map (eqToHom hA)) : M₁ = M₂ := by
  cases M₁; cases M₂; dsimp at hA ha; subst hA
  simp only [eqToHom_refl, G.map_id, id_comp, comp_id] at ha; subst ha; rfl

private lemma coalgebra_eqToHom_f {G : Comonad S} {M₁ M₂ : G.Coalgebra} (hM : M₁ = M₂) :
    (eqToHom hM).f = eqToHom (congrArg Coalgebra.A hM) := by
  subst hM; rfl

private lemma eqToHom_comp_mid {X Y Z W : S} (p₁ : X = Y) (p₂ : Y = X) (f : X ⟶ Z)
    (q₂ : Z = W) (q₁ : W = Z) :
    eqToHom p₁ ≫ (eqToHom p₂ ≫ f ≫ eqToHom q₂) ≫ eqToHom q₁ = f := by
  subst p₁ q₂; simp

/-- For any comonad morphism `φ : G₁ ⟶ G₂`, the induced pushforward functor
`coalgebraFunctorOfComonadHom φ : G₁.Coalgebra ⥤ G₂.Coalgebra` is faithful. -/
instance coalgebraFunctorOfComonadHom_faithful {G₁ G₂ : Comonad S} (φ : G₁ ⟶ G₂) :
    (coalgebraFunctorOfComonadHom φ).Faithful where
  map_injective h := Coalgebra.Hom.ext congr($(h).f)

/-- If a comonad morphism `φ : G₁ ⟶ G₂` is componentwise monic, then the induced pushforward
functor `coalgebraFunctorOfComonadHom φ : G₁.Coalgebra ⥤ G₂.Coalgebra` is full. -/
theorem coalgebraFunctorOfComonadHom_full {G₁ G₂ : Comonad S} (φ : G₁ ⟶ G₂)
    (hmono : ∀ X : S, Mono (φ.app X)) :
    (coalgebraFunctorOfComonadHom φ).Full where
  map_surjective {E E'} k :=
    let f₀ : E.A ⟶ E'.A := k.f
    have hk : (E.a ≫ φ.app E.A) ≫ G₂.map f₀ = f₀ ≫ E'.a ≫ φ.app E'.A := k.h
    have hnat : G₁.map f₀ ≫ φ.app E'.A = φ.app E.A ≫ G₂.map f₀ := φ.toNatTrans.naturality f₀
    have hEq : (E.a ≫ G₁.map f₀) ≫ φ.app E'.A = (f₀ ≫ E'.a) ≫ φ.app E'.A := by
      rw [assoc, hnat, ← assoc, hk, assoc]
    ⟨{ f := f₀, h := (cancel_mono (φ.app E'.A)).1 hEq }, Coalgebra.Hom.ext rfl⟩

/-- Reconstruct a comonad morphism `G₁ ⟶ G₂` from a coalgebra functor
`F : G₁.Coalgebra ⥤ G₂.Coalgebra` equipped with an isomorphism `e : F ⋙ G₂.forget ≅ G₁.forget`
(in particular from strict equality `F ⋙ G₂.forget = G₁.forget` via `eqToIso`). -/
def comonadHomOfCoalgebraFunctorIso {G₁ G₂ : Comonad S}
    (F : G₁.Coalgebra ⥤ G₂.Coalgebra) (e : F ⋙ G₂.forget ≅ G₁.forget) : G₁ ⟶ G₂ :=
  let str (X : S) : G₁.obj X ⟶ G₂.obj (G₁.obj X) :=
    e.inv.app (G₁.cofree.obj X) ≫ (F.obj (G₁.cofree.obj X)).a ≫
      G₂.map (e.hom.app (G₁.cofree.obj X))
  have hmap {E E' : G₁.Coalgebra} (u : E ⟶ E') :
      (F.map u).f = e.hom.app E ≫ u.f ≫ e.inv.app E' := by
    have h : (F.map u).f ≫ e.hom.app E' = e.hom.app E ≫ u.f := e.hom.naturality u
    have hid : e.hom.app E' ≫ e.inv.app E' = 𝟙 (F.obj E').A := e.hom_inv_id_app E'
    rw [← comp_id (F.map u).f, ← hid, ← assoc, h, assoc]
  have hcoalg_law (E : G₁.Coalgebra) :
      e.inv.app E ≫ (F.obj E).a ≫ G₂.map (e.hom.app E) ≫ G₂.map E.a = E.a ≫ str E.A := by
    let u : E ⟶ G₁.cofree.obj E.A := { f := E.a, h := E.coassoc.symm }
    have hu := (F.map u).h
    rw [hmap u] at hu
    have hu' := congrArg (fun m ↦ e.inv.app E ≫ m ≫ G₂.map (e.hom.app (G₁.cofree.obj E.A))) hu
    dsimp [u, str] at hu' ⊢
    rw [G₂.map_comp, G₂.map_comp] at hu'
    simp only [assoc, e.inv_hom_id_app_assoc, ← G₂.map_comp (e.inv.app _), e.inv_hom_id_app,
      G₂.map_id] at hu'
    dsimp at hu'
    rwa [comp_id] at hu'
  have hstr_nat {X Y : S} (f : X ⟶ Y) :
      G₁.map f ≫ str Y = str X ≫ G₂.map (G₁.map f) := by
    let u : G₁.cofree.obj X ⟶ G₁.cofree.obj Y := G₁.cofree.map f
    have hu := (F.map u).h
    rw [hmap u] at hu
    have hu' := congrArg (fun m ↦ e.inv.app (G₁.cofree.obj X) ≫ m ≫
      G₂.map (e.hom.app (G₁.cofree.obj Y))) hu
    dsimp [u, str] at hu' ⊢
    rw [G₂.map_comp, G₂.map_comp] at hu'
    simp only [assoc, e.inv_hom_id_app_assoc, ← G₂.map_comp (e.inv.app _), e.inv_hom_id_app,
      G₂.map_id] at hu'
    dsimp at hu'
    rw [comp_id] at hu'
    simpa only [assoc] using hu'.symm
  { toNatTrans :=
      { app := fun X ↦ str X ≫ G₂.map (G₁.ε.app X)
        naturality := fun X Y f ↦ by
          change G₁.map f ≫ str Y ≫ G₂.map (G₁.ε.app Y) =
            (str X ≫ G₂.map (G₁.ε.app X)) ≫ G₂.map f
          rw [← assoc (G₁.map f), hstr_nat f, assoc, ← G₂.map_comp, G₁.ε.naturality f,
            G₂.map_comp]
          simp only [str, Functor.id_map, assoc] }
    app_ε := fun X ↦ by
      dsimp [str]
      have hεn : G₂.map (e.hom.app (G₁.cofree.obj X) ≫ G₁.ε.app X) ≫ G₂.ε.app X =
          G₂.ε.app (F.obj (G₁.cofree.obj X)).A ≫ e.hom.app (G₁.cofree.obj X) ≫ G₁.ε.app X :=
        G₂.ε.naturality (e.hom.app (G₁.cofree.obj X) ≫ G₁.ε.app X)
      have hid : e.inv.app (G₁.cofree.obj X) ≫ e.hom.app (G₁.cofree.obj X) = 𝟙 (G₁.obj X) :=
        e.inv_hom_id_app (G₁.cofree.obj X)
      simp only [assoc]
      rw [← G₂.map_comp_assoc, hεn, ← assoc (F.obj (G₁.cofree.obj X)).a,
        (F.obj (G₁.cofree.obj X)).counit, id_comp, ← assoc, hid, id_comp]
    app_δ := fun X ↦ by
      have hc : str X ≫ G₂.δ.app (G₁.obj X) = str X ≫ G₂.map (str X) := by
        dsimp [str]
        have hδn : G₂.map (e.hom.app (G₁.cofree.obj X)) ≫ G₂.δ.app (G₁.obj X) =
            G₂.δ.app (F.obj (G₁.cofree.obj X)).A ≫
              G₂.map (G₂.map (e.hom.app (G₁.cofree.obj X))) :=
          G₂.δ.naturality (e.hom.app (G₁.cofree.obj X))
        rw [assoc, assoc, hδn, ← assoc (F.obj (G₁.cofree.obj X)).a,
          (F.obj (G₁.cofree.obj X)).coassoc]
        simp only [G₂.map_comp, assoc, ← G₂.map_comp_assoc (e.hom.app _), e.hom_inv_id_app,
          G₂.map_id, id_comp]
      have hδ : str X ≫ G₂.map (G₁.δ.app X) = G₁.δ.app X ≫ str (G₁.obj X) := by
        dsimp [str]
        simpa only [Comonad.cofree_obj_A, Comonad.cofree_obj_a, assoc] using
          hcoalg_law (G₁.cofree.obj X)
      have hδn2 : G₂.map (G₁.ε.app X) ≫ G₂.δ.app X =
          G₂.δ.app (G₁.obj X) ≫ G₂.map (G₂.map (G₁.ε.app X)) :=
        G₂.δ.naturality (G₁.ε.app X)
      change (str X ≫ G₂.map (G₁.ε.app X)) ≫ G₂.δ.app X =
        G₁.δ.app X ≫ (str (G₁.obj X) ≫ G₂.map (G₁.ε.app (G₁.obj X))) ≫
          G₂.map (str X ≫ G₂.map (G₁.ε.app X))
      calc
        (str X ≫ G₂.map (G₁.ε.app X)) ≫ G₂.δ.app X
          = str X ≫ G₂.δ.app (G₁.obj X) ≫ G₂.map (G₂.map (G₁.ε.app X)) := by
              rw [assoc, hδn2]
        _ = str X ≫ G₂.map (str X ≫ G₂.map (G₁.ε.app X)) := by
              rw [← assoc, hc, assoc, ← G₂.map_comp]
        _ = (str X ≫ G₂.map (G₁.δ.app X ≫ G₁.ε.app (G₁.obj X))) ≫
              G₂.map (str X ≫ G₂.map (G₁.ε.app X)) := by
              rw [G₁.left_counit X, G₂.map_id, comp_id]
        _ = G₁.δ.app X ≫ (str (G₁.obj X) ≫ G₂.map (G₁.ε.app (G₁.obj X))) ≫
              G₂.map (str X ≫ G₂.map (G₁.ε.app X)) := by
              rw [G₂.map_comp, ← assoc (str X), hδ]
              simp only [assoc] }

/-- Reconstruct a comonad morphism `G₁ ⟶ G₂` from a coalgebra functor
`F : G₁.Coalgebra ⥤ G₂.Coalgebra` commuting strictly with the forgetful functors to `S`. -/
def comonadHomOfCoalgebraFunctorOver {G₁ G₂ : Comonad S}
    (F : G₁.Coalgebra ⥤ G₂.Coalgebra) (hF : F ⋙ G₂.forget = G₁.forget) : G₁ ⟶ G₂ :=
  comonadHomOfCoalgebraFunctorIso F (eqToIso hF)

/-- Street's bijection between comonad morphisms `G₁ ⟶ G₂` and coalgebra functors
`F : G₁.Coalgebra ⥤ G₂.Coalgebra` satisfying `F ⋙ G₂.forget = G₁.forget`. -/
def comonadHomEquivCoalgebraFunctorOver (G₁ G₂ : Comonad S) :
    (G₁ ⟶ G₂) ≃ { F : G₁.Coalgebra ⥤ G₂.Coalgebra // F ⋙ G₂.forget = G₁.forget } where
  toFun φ := ⟨coalgebraFunctorOfComonadHom φ, coalgebraFunctorOfComonadHom_comp_forget φ⟩
  invFun F := comonadHomOfCoalgebraFunctorOver F.1 F.2
  left_inv φ := by
    ext X
    change (𝟙 (G₁.obj X) ≫ (G₁.δ.app X ≫ φ.app (G₁.obj X)) ≫ G₂.map (𝟙 (G₁.obj X))) ≫
      G₂.map (G₁.ε.app X) = φ.app X
    rw [id_comp, G₂.map_id, comp_id, assoc, ← φ.toNatTrans.naturality (G₁.ε.app X), ← assoc,
      G₁.right_counit, id_comp]
    rfl
  right_inv := fun ⟨F, hF⟩ ↦ by
    apply Subtype.ext
    let e : F ⋙ G₂.forget ≅ G₁.forget := eqToIso hF
    have hA (E : G₁.Coalgebra) : (F.obj E).A = E.A := Functor.congr_obj hF E
    have he_hom (E : G₁.Coalgebra) : e.hom.app E = eqToHom (hA E) := by simp [e]
    have he_inv (E : G₁.Coalgebra) : e.inv.app E = eqToHom (hA E).symm := by simp [e]
    have hobj (E : G₁.Coalgebra) :
        (coalgebraFunctorOfComonadHom (comonadHomOfCoalgebraFunctorOver F hF)).obj E =
          F.obj E := by
      refine coalgebra_eq_of_A_eq (hA E).symm ?_
      change eqToHom (hA E).symm ≫ (F.obj E).a =
        (E.a ≫ (e.inv.app (G₁.cofree.obj E.A) ≫ (F.obj (G₁.cofree.obj E.A)).a ≫
          G₂.map (e.hom.app (G₁.cofree.obj E.A))) ≫ G₂.map (G₁.ε.app E.A)) ≫
          G₂.map (eqToHom (hA E).symm)
      rw [← he_inv E]
      let u : E ⟶ G₁.cofree.obj E.A := { f := E.a, h := E.coassoc.symm }
      have hmap_u : (F.map u).f = e.hom.app E ≫ E.a ≫ e.inv.app (G₁.cofree.obj E.A) := by
        have h : (F.map u).f ≫ e.hom.app (G₁.cofree.obj E.A) = e.hom.app E ≫ E.a :=
          e.hom.naturality u
        have hid : e.hom.app (G₁.cofree.obj E.A) ≫ e.inv.app (G₁.cofree.obj E.A) =
            𝟙 (F.obj (G₁.cofree.obj E.A)).A :=
          e.hom_inv_id_app (G₁.cofree.obj E.A)
        rw [← comp_id (F.map u).f, ← hid, ← assoc, h, assoc]
      have hu := (F.map u).h
      rw [hmap_u] at hu
      have hu' := congrArg (fun m ↦ m ≫
        G₂.map (e.hom.app (G₁.cofree.obj E.A) ≫ G₁.ε.app E.A)) hu
      have hmidE : (e.hom.app E ≫ E.a ≫ e.inv.app (G₁.cofree.obj E.A)) ≫
          e.hom.app (G₁.cofree.obj E.A) ≫ G₁.ε.app E.A = e.hom.app E := by
        simp only [assoc]
        rw [← assoc (e.inv.app _), e.inv_hom_id_app]
        have hc : 𝟙 (G₁.forget.obj (G₁.cofree.obj E.A)) ≫ G₁.ε.app E.A = G₁.ε.app E.A := id_comp _
        rw [hc, E.counit]
        exact comp_id _
      rw [assoc ((F.obj E).a), ← G₂.map_comp, hmidE] at hu'
      have hu'' := congrArg (fun m ↦ e.inv.app E ≫ m ≫ G₂.map (e.inv.app E)) hu'
      have hlhs : e.inv.app E ≫ ((F.obj E).a ≫ G₂.map (e.hom.app E)) ≫ G₂.map (e.inv.app E) =
          e.inv.app E ≫ (F.obj E).a := by
        rw [assoc ((F.obj E).a), ← G₂.map_comp, e.hom_inv_id_app,
          show G₂.map (𝟙 ((F ⋙ G₂.forget).obj E)) = 𝟙 _ from G₂.map_id _]
        exact congrArg (e.inv.app E ≫ ·) (comp_id _)
      have hrhs : e.inv.app E ≫
          (((e.hom.app E ≫ E.a ≫ e.inv.app (G₁.cofree.obj E.A)) ≫
              (F.obj (G₁.cofree.obj E.A)).a) ≫
            G₂.map (e.hom.app (G₁.cofree.obj E.A) ≫ G₁.ε.app E.A)) ≫
          G₂.map (e.inv.app E) =
          (E.a ≫ (e.inv.app (G₁.cofree.obj E.A) ≫ (F.obj (G₁.cofree.obj E.A)).a ≫
            G₂.map (e.hom.app (G₁.cofree.obj E.A))) ≫ G₂.map (G₁.ε.app E.A)) ≫
            G₂.map (e.inv.app E) := by
        rw [G₂.map_comp]
        simp only [assoc]
        rw [← assoc (e.inv.app E) (e.hom.app E), e.inv_hom_id_app, id_comp]
      exact hlhs.symm.trans (hu''.trans hrhs)
    refine Functor.ext hobj fun E E' k ↦ Coalgebra.Hom.ext ?_
    have hk : (F.map k).f = eqToHom (hA E) ≫ k.f ≫ eqToHom (hA E').symm :=
      Functor.congr_hom hF k
    have hcomp : (eqToHom (hobj E) ≫ F.map k ≫ eqToHom (hobj E').symm).f =
        (eqToHom (hobj E)).f ≫ (F.map k).f ≫ (eqToHom (hobj E').symm).f := rfl
    rw [coalgebraFunctorOfComonadHom_map_f, hcomp, coalgebra_eqToHom_f (hobj E),
      coalgebra_eqToHom_f (hobj E').symm, hk]
    exact (eqToHom_comp_mid (congrArg Coalgebra.A (hobj E)) (hA E) k.f
      (hA E').symm (congrArg Coalgebra.A (hobj E').symm)).symm

/-- Strict equality `(Comonad.comparison adj) ⋙ adj.toComonad.forget = L`. -/
@[simp]
theorem comparison_forget_eq {B : Type u₂} [Category.{v₂} B] {L : B ⥤ S} {R : S ⥤ B}
    (adj : L ⊣ R) : Comonad.comparison adj ⋙ adj.toComonad.forget = L :=
  rfl

/-- Mac Lane's uniqueness of the Eilenberg–Moore comonad comparison functor: if
`K : B ⥤ adj.toComonad.Coalgebra` satisfies `K ⋙ adj.toComonad.forget = L` and
`R ⋙ K = adj.toComonad.cofree`, then `K = Comonad.comparison adj`. -/
theorem comparison_unique {B : Type u₂} [Category.{v₂} B] {L : B ⥤ S} {R : S ⥤ B}
    (adj : L ⊣ R) (K : B ⥤ adj.toComonad.Coalgebra)
    (hL : K ⋙ adj.toComonad.forget = L) (hR : R ⋙ K = adj.toComonad.cofree) :
    K = Comonad.comparison adj := by
  let eL : K ⋙ adj.toComonad.forget ≅ L := eqToIso hL
  let eR : R ⋙ K ≅ adj.toComonad.cofree := eqToIso hR
  have hA (X : B) : (K.obj X).A = L.obj X := Functor.congr_obj hL X
  have heL_hom (X : B) : eL.hom.app X = eqToHom (hA X) := by simp [eL]
  have hobj (X : B) : K.obj X = (Comonad.comparison adj).obj X := by
    refine coalgebra_eq_of_A_eq (hA X) ?_
    change eqToHom (hA X) ≫ L.map (adj.unit.app X) =
      (K.obj X).a ≫ adj.toComonad.map (eqToHom (hA X))
    rw [← heL_hom X]
    have hmap_η : (K.map (adj.unit.app X)).f =
        eL.hom.app X ≫ L.map (adj.unit.app X) ≫ eL.inv.app (R.obj (L.obj X)) := by
      have h : (K.map (adj.unit.app X)).f ≫ eL.hom.app (R.obj (L.obj X)) =
          eL.hom.app X ≫ L.map (adj.unit.app X) :=
        eL.hom.naturality (adj.unit.app X)
      have hid : eL.hom.app (R.obj (L.obj X)) ≫ eL.inv.app (R.obj (L.obj X)) =
          𝟙 (K.obj ((L ⋙ R).obj X)).A :=
        eL.hom_inv_id_app (R.obj (L.obj X))
      rw [← comp_id (K.map (adj.unit.app X)).f, ← hid, ← assoc, h, assoc]
    have hη_law := (K.map (adj.unit.app X)).h
    rw [hmap_η] at hη_law
    have heR_f : (eR.hom.app (L.obj X)).f = eL.hom.app (R.obj (L.obj X)) := by
      rw [heL_hom]
      dsimp [eR]
      rw [eqToHom_app]
      exact coalgebra_eqToHom_f (Functor.congr_obj hR (L.obj X))
    let cX : L.obj (R.obj (L.obj X)) ⟶ L.obj X := adj.counit.app (L.obj X)
    let ehX : (K.obj (R.obj (L.obj X))).A ⟶ L.obj (R.obj (L.obj X)) :=
      eL.hom.app (R.obj (L.obj X))
    let eiX : L.obj (R.obj (L.obj X)) ⟶ (K.obj (R.obj (L.obj X))).A :=
      eL.inv.app (R.obj (L.obj X))
    let rHom := eR.hom.app (L.obj X)
    have hRK_c : (K.obj (R.obj (L.obj X))).a ≫ adj.toComonad.map (ehX ≫ cX) = rHom.f := by
      have hh := congrArg (fun m ↦ m ≫ adj.toComonad.map (adj.toComonad.ε.app (L.obj X))) rHom.h
      change (_ ≫ _) ≫ _ = (_ ≫ _) ≫ _ at hh
      rw [assoc, ← adj.toComonad.map_comp, assoc rHom.f,
        show (adj.toComonad.cofree.obj (L.obj X)).a ≫
            adj.toComonad.map (adj.toComonad.ε.app (L.obj X)) =
            𝟙 (adj.toComonad.cofree.obj (L.obj X)).A from
          adj.toComonad.right_counit (L.obj X),
        comp_id] at hh
      change (K.obj (R.obj (L.obj X))).a ≫ adj.toComonad.map (rHom.f ≫ cX) = rHom.f at hh
      exact (congrArg (fun m ↦ (K.obj (R.obj (L.obj X))).a ≫ adj.toComonad.map (m ≫ cX))
        heR_f.symm).trans hh
    have hlt : L.map (adj.unit.app X) ≫ cX = 𝟙 (L.obj X) := adj.left_triangle_components X
    have hid2 : eiX ≫ ehX = 𝟙 (L.obj (R.obj (L.obj X))) :=
      eL.inv_hom_id_app (R.obj (L.obj X))
    have hcan : L.map (adj.unit.app X) ≫ (eiX ≫ rHom.f) = L.map (adj.unit.app X) := by
      have hc : eiX ≫ rHom.f = 𝟙 (L.obj (R.obj (L.obj X))) := by
        change eiX ≫ (eR.hom.app (L.obj X)).f = _; rwa [heR_f]
      rw [hc]
      exact comp_id _
    have hmid : (eL.hom.app X ≫ L.map (adj.unit.app X) ≫ eiX) ≫ (ehX ≫ cX) = eL.hom.app X := by
      rw [assoc, assoc, ← assoc eiX, hid2, id_comp, hlt, comp_id]
    have h1 := congrArg (fun m ↦ m ≫ adj.toComonad.map (ehX ≫ cX)) hη_law
    change ((K.obj X).a ≫ adj.toComonad.map _) ≫ adj.toComonad.map (ehX ≫ cX) =
      ((eL.hom.app X ≫ L.map (adj.unit.app X) ≫ eiX) ≫ (K.obj (R.obj (L.obj X))).a) ≫
        adj.toComonad.map (ehX ≫ cX) at h1
    rw [assoc, ← adj.toComonad.map_comp, hmid, assoc, hRK_c, assoc, assoc, hcan] at h1
    exact h1.symm
  refine Functor.ext hobj fun X Y f ↦ Coalgebra.Hom.ext ?_
  have hf : (K.map f).f = eqToHom (hA X) ≫ L.map f ≫ eqToHom (hA Y).symm :=
    Functor.congr_hom hL f
  have hcomp : (eqToHom (hobj X) ≫ (Comonad.comparison adj).map f ≫ eqToHom (hobj Y).symm).f =
      (eqToHom (hobj X)).f ≫ ((Comonad.comparison adj).map f).f ≫ (eqToHom (hobj Y).symm).f := rfl
  rw [hf, hcomp, coalgebra_eqToHom_f (hobj X), coalgebra_eqToHom_f (hobj Y).symm]
  dsimp [Comonad.comparison]

end CoalgebraTriangles

end Comonad

/-! ### 2. Density comonads and functorial invariance -/

namespace Functor

section DensityComonad

universe v₁ v₂ u₁ u₂

variable {B : Type u₁} [Category.{v₁} B] {S : Type u₂} [Category.{v₂} S]

/-- Canonical counit `P.leftKanExtension P ⟶ 𝟭 S` of the density comonad of `P : B ⥤ S`. -/
noncomputable def densityCounit (P : B ⥤ S) [P.HasLeftKanExtension P] :
    P.leftKanExtension P ⟶ 𝟭 S :=
  descOfIsLeftKanExtension (P.leftKanExtension P) (P.leftKanExtensionUnit P) (𝟭 S)
    P.rightUnitor.inv

/-- Defining factorization of `densityCounit P` against `P.leftKanExtensionUnit P`. -/
@[reassoc (attr := simp)]
theorem leftKanExtensionUnit_whiskerLeft_densityCounit (P : B ⥤ S) [P.HasLeftKanExtension P] :
    P.leftKanExtensionUnit P ≫ whiskerLeft P P.densityCounit = P.rightUnitor.inv :=
  descOfIsLeftKanExtension_fac (P.leftKanExtension P) (P.leftKanExtensionUnit P) (𝟭 S)
    P.rightUnitor.inv

/-- Componentwise factorization of `densityCounit P` against `P.leftKanExtensionUnit P`. -/
@[reassoc (attr := simp)]
theorem leftKanExtensionUnit_app_densityCounit_app (P : B ⥤ S) [P.HasLeftKanExtension P] (U : B) :
    (P.leftKanExtensionUnit P).app U ≫ P.densityCounit.app (P.obj U) = 𝟙 (P.obj U) :=
  descOfIsLeftKanExtension_fac_app (P.leftKanExtension P) (P.leftKanExtensionUnit P) (𝟭 S)
    P.rightUnitor.inv U

/-- Canonical comultiplication `P.leftKanExtension P ⟶ P.leftKanExtension P ⋙ P.leftKanExtension P`
of the density comonad of `P : B ⥤ S`. -/
noncomputable def densityComul (P : B ⥤ S) [P.HasLeftKanExtension P] :
    P.leftKanExtension P ⟶ P.leftKanExtension P ⋙ P.leftKanExtension P :=
  descOfIsLeftKanExtension (P.leftKanExtension P) (P.leftKanExtensionUnit P)
    (P.leftKanExtension P ⋙ P.leftKanExtension P)
    (P.leftKanExtensionUnit P ≫
      whiskerRight (P.leftKanExtensionUnit P) (P.leftKanExtension P) ≫
      (Functor.associator P (P.leftKanExtension P) (P.leftKanExtension P)).hom)

/-- Defining factorization of `densityComul P` against `P.leftKanExtensionUnit P`. -/
@[reassoc (attr := simp)]
theorem leftKanExtensionUnit_whiskerLeft_densityComul (P : B ⥤ S) [P.HasLeftKanExtension P] :
    P.leftKanExtensionUnit P ≫ whiskerLeft P P.densityComul =
      P.leftKanExtensionUnit P ≫
        whiskerRight (P.leftKanExtensionUnit P) (P.leftKanExtension P) ≫
        (Functor.associator P (P.leftKanExtension P) (P.leftKanExtension P)).hom :=
  descOfIsLeftKanExtension_fac _ _ _ _

/-- Componentwise factorization of `densityComul P` against `P.leftKanExtensionUnit P`. -/
@[reassoc (attr := simp)]
theorem leftKanExtensionUnit_app_densityComul_app (P : B ⥤ S) [P.HasLeftKanExtension P] (U : B) :
    (P.leftKanExtensionUnit P).app U ≫ P.densityComul.app (P.obj U) =
      (P.leftKanExtensionUnit P).app U ≫
        (P.leftKanExtension P).map ((P.leftKanExtensionUnit P).app U) := by
  have h := congrArg (fun α ↦ α.app U) P.leftKanExtensionUnit_whiskerLeft_densityComul
  dsimp at h
  rwa [comp_id] at h

/-- The **density comonad** `⟨P⟩ := Lan_P P` of a functor `P : B ⥤ S` admitting a left Kan
extension along itself. -/
noncomputable def densityComonad (P : B ⥤ S) [P.HasLeftKanExtension P] : Comonad S where
  toFunctor := P.leftKanExtension P
  ε := P.densityCounit
  δ := P.densityComul
  coassoc X := by
    let K := P.leftKanExtension P
    have hEq : P.densityComul ≫ whiskerLeft K P.densityComul =
        P.densityComul ≫ whiskerRight P.densityComul K ≫ (Functor.associator K K K).hom := by
      refine P.leftKanExtension_hom_ext P _ _ ?_
      ext U
      have hnat : K.map ((P.leftKanExtensionUnit P).app U) ≫
          P.densityComul.app (K.obj (P.obj U)) =
          P.densityComul.app (P.obj U) ≫ K.map (K.map ((P.leftKanExtensionUnit P).app U)) :=
        P.densityComul.naturality ((P.leftKanExtensionUnit P).app U)
      dsimp [K] at hnat ⊢
      rw [comp_id, ← assoc, leftKanExtensionUnit_app_densityComul_app, assoc, hnat,
        leftKanExtensionUnit_app_densityComul_app_assoc]
      symm
      rw [← assoc, leftKanExtensionUnit_app_densityComul_app, assoc,
        ← (P.leftKanExtension P).map_comp, leftKanExtensionUnit_app_densityComul_app,
        (P.leftKanExtension P).map_comp]
    simpa [K] using (congrArg (fun τ ↦ τ.app X) hEq).symm
  left_counit X := by
    let K := P.leftKanExtension P
    have hEq : P.densityComul ≫ whiskerLeft K P.densityCounit ≫ K.rightUnitor.hom = 𝟙 K := by
      refine P.leftKanExtension_hom_ext P _ _ ?_
      ext U
      have hnat : K.map ((P.leftKanExtensionUnit P).app U) ≫
          P.densityCounit.app (K.obj (P.obj U)) =
          P.densityCounit.app (P.obj U) ≫ (P.leftKanExtensionUnit P).app U :=
        P.densityCounit.naturality ((P.leftKanExtensionUnit P).app U)
      dsimp [K] at hnat ⊢
      rw [comp_id, comp_id, ← assoc, leftKanExtensionUnit_app_densityComul_app, assoc, hnat,
        leftKanExtensionUnit_app_densityCounit_app_assoc]
    simpa [K] using congrArg (fun τ ↦ τ.app X) hEq
  right_counit X := by
    let K := P.leftKanExtension P
    have hEq : P.densityComul ≫ whiskerRight P.densityCounit K ≫ K.leftUnitor.hom = 𝟙 K := by
      refine P.leftKanExtension_hom_ext P _ _ ?_
      ext U
      dsimp [K]
      rw [comp_id, comp_id, ← assoc, leftKanExtensionUnit_app_densityComul_app, assoc,
        ← (P.leftKanExtension P).map_comp, leftKanExtensionUnit_app_densityCounit_app,
        (P.leftKanExtension P).map_id]
      exact comp_id ((P.leftKanExtensionUnit P).app U)
    simpa [K] using congrArg (fun τ ↦ τ.app X) hEq

/-- Underlying endofunctor of `P.densityComonad`. -/
@[simp]
theorem densityComonad_toFunctor (P : B ⥤ S) [P.HasLeftKanExtension P] :
    (P.densityComonad : S ⥤ S) = P.leftKanExtension P := rfl

/-- Counit of `P.densityComonad`. -/
@[simp]
theorem densityComonad_ε (P : B ⥤ S) [P.HasLeftKanExtension P] :
    P.densityComonad.ε = P.densityCounit := rfl

/-- Comultiplication of `P.densityComonad`. -/
@[simp]
theorem densityComonad_δ (P : B ⥤ S) [P.HasLeftKanExtension P] :
    P.densityComonad.δ = P.densityComul := rfl

/-- Construct a comonad isomorphism `P.densityComonad ≅ G` from any `(G : Comonad S)` and unit
`α : P ⟶ P ⋙ G` exhibiting `(G : S ⥤ S)` as a left Kan extension of `P` along `P` whose unit `α`
satisfies the counit and comultiplication identities. -/
noncomputable def densityComonadIsoOfIsLeftKanExtension (P : B ⥤ S) [P.HasLeftKanExtension P]
    (G : Comonad S) (α : P ⟶ P ⋙ (G : S ⥤ S)) [(G : S ⥤ S).IsLeftKanExtension α]
    (hε : ∀ U : B, α.app U ≫ G.ε.app (P.obj U) = 𝟙 (P.obj U))
    (hδ : ∀ U : B, α.app U ≫ G.δ.app (P.obj U) = α.app U ≫ G.map (α.app U)) :
    P.densityComonad ≅ G := by
  let K := P.leftKanExtension P
  let e : K ≅ (G : S ⥤ S) :=
    leftKanExtensionUnique K (P.leftKanExtensionUnit P) (G : S ⥤ S) α
  have he_hom (U : B) :
      (P.leftKanExtensionUnit P).app U ≫ e.hom.app (P.obj U) = α.app U := by
    simp [e, K]
  refine ComonadIso.mk e ?_ ?_
  · intro X
    have hEq : e.hom ≫ G.ε = P.densityCounit := by
      refine P.leftKanExtension_hom_ext P _ _ ?_
      ext U
      dsimp [K]
      rw [← assoc, he_hom U, hε U, leftKanExtensionUnit_app_densityCounit_app]
    exact congrArg (fun τ ↦ τ.app X) hEq
  · intro X
    have hEq : e.hom ≫ G.δ =
        P.densityComul ≫ whiskerLeft K e.hom ≫ whiskerRight e.hom (G : S ⥤ S) := by
      refine P.leftKanExtension_hom_ext P _ _ ?_
      ext U
      have hnat : K.map ((P.leftKanExtensionUnit P).app U) ≫ e.hom.app (K.obj (P.obj U)) =
          e.hom.app (P.obj U) ≫ G.map ((P.leftKanExtensionUnit P).app U) :=
        e.hom.naturality ((P.leftKanExtensionUnit P).app U)
      dsimp [K] at hnat ⊢
      rw [← assoc, he_hom U, hδ U, ← assoc, leftKanExtensionUnit_app_densityComul_app, assoc,
        reassoc_of% hnat, ← assoc ((P.leftKanExtensionUnit P).app U), he_hom U,
        ← G.map_comp, he_hom U]
    simpa [densityComonad, K] using congrArg (fun τ ↦ τ.app X) hEq

/-- Naturally isomorphic functors `e : P₁ ≅ P₂` have canonically isomorphic density comonads. -/
noncomputable def densityComonadCongrIso {P₁ P₂ : B ⥤ S} (e : P₁ ≅ P₂)
    [P₁.HasLeftKanExtension P₁] [P₂.HasLeftKanExtension P₂] :
    P₁.densityComonad ≅ P₂.densityComonad := by
  let α : P₁ ⟶ P₁ ⋙ P₂.leftKanExtension P₂ :=
    (e.hom ≫ P₂.leftKanExtensionUnit P₂) ≫ whiskerRight e.inv (P₂.leftKanExtension P₂)
  have : (P₂.densityComonad : S ⥤ S).IsLeftKanExtension α :=
    inferInstanceAs ((P₂.leftKanExtension P₂).IsLeftKanExtension α)
  exact densityComonadIsoOfIsLeftKanExtension P₁ P₂.densityComonad α
    (fun U ↦ by
      dsimp [α]
      simp only [assoc]
      rw [P₂.densityCounit.naturality (e.inv.app U)]
      dsimp
      rw [← assoc ((P₂.leftKanExtensionUnit P₂).app U),
        leftKanExtensionUnit_app_densityCounit_app, id_comp, e.hom_inv_id_app])
    (fun U ↦ by
      dsimp [α]
      simp only [assoc]
      rw [P₂.densityComul.naturality (e.inv.app U)]
      dsimp
      rw [← assoc ((P₂.leftKanExtensionUnit P₂).app U),
        leftKanExtensionUnit_app_densityComul_app, assoc,
        ← (P₂.leftKanExtension P₂).map_comp, ← (P₂.leftKanExtension P₂).map_comp]
      congr 2
      rw [← assoc (e.inv.app U), e.inv_hom_id_app, id_comp])

end DensityComonad

/-! ### 3. Dense functors without fullness assumptions -/

section DenseGeneral

universe v₁ v₂ u₁ u₂

variable {B : Type u₁} [Category.{v₁} B] {S : Type u₂} [Category.{v₂} S]

/-- The identity functor `𝟭 B` on any category `B` is dense. -/
instance instIsDenseId : (𝟭 B).IsDense where
  isDenseAt Y := ⟨{
    desc := fun s ↦ s.ι.app (CostructuredArrow.mk (𝟙 Y))
    fac := fun s j ↦ by
      have hw := s.w (CostructuredArrow.homMk j.hom (by simp) :
        j ⟶ CostructuredArrow.mk (𝟙 Y))
      simpa [LeftExtension.coconeAt] using hw
    uniq := fun s m hm ↦ by
      simpa [LeftExtension.coconeAt] using hm (CostructuredArrow.mk (𝟙 Y)) }⟩

/-- Mac Lane's density criterion without fullness assumptions on `P`: if the restricted Yoneda
nerve `Presheaf.restrictedYoneda P : S ⥤ Bᵒᵖ ⥤ Type v₂` is fully faithful, then `P` is dense. -/
theorem isDense_of_fullyFaithful_restrictedYoneda {P : B ⥤ S}
    (h : (Presheaf.restrictedYoneda P).FullyFaithful) : P.IsDense where
  isDenseAt Y := by
    let φ (s : Cocone (CostructuredArrow.proj P Y ⋙ P)) :
        (Presheaf.restrictedYoneda P).obj Y ⟶ (Presheaf.restrictedYoneda P).obj s.pt :=
      { app := fun X ↦ TypeCat.ofHom fun u ↦ s.ι.app (CostructuredArrow.mk u)
        naturality := fun X₁ X₂ f ↦ by
          ext u
          let α : CostructuredArrow.mk (P.map f.unop ≫ u) ⟶ CostructuredArrow.mk u :=
            CostructuredArrow.homMk f.unop rfl
          exact (s.w α).symm }
    refine ⟨{
      desc := fun s ↦ h.preimage (φ s)
      fac := fun s j ↦ by
        have hpre := ConcreteCategory.congr_hom
          (NatTrans.congr_app (h.map_preimage (φ s)) (op j.left)) j.hom
        dsimp [φ, Presheaf.restrictedYoneda] at hpre
        let e : CostructuredArrow.mk j.hom ⟶ j :=
          CostructuredArrow.homMk (𝟙 j.left) (by simp)
        have he := s.w e
        dsimp [e] at he
        rw [P.map_id, id_comp] at he
        dsimp [LeftExtension.coconeAt]
        rw [id_comp]
        exact hpre.trans he
      uniq := fun s m hm ↦ h.map_injective (by
        rw [h.map_preimage]
        ext X u
        have hu := hm (CostructuredArrow.mk u)
        simpa [LeftExtension.coconeAt, φ, Presheaf.restrictedYoneda] using hu) }⟩

/-- General Mac Lane equivalence (`[CWM, Prop. X.6.2]`): a functor `P : B ⥤ S` (not assumed full)
is dense if and only if its nerve functor `Presheaf.restrictedYoneda P : S ⥤ Bᵒᵖ ⥤ Type v₂` is
fully faithful. -/
theorem isDense_iff_fullyFaithful_restrictedYoneda_general (P : B ⥤ S) :
    P.IsDense ↔ Nonempty (Presheaf.restrictedYoneda P).FullyFaithful :=
  ⟨fun _ ↦ ⟨FullyFaithful.ofFullyFaithful _⟩,
   fun ⟨h⟩ ↦ isDense_of_fullyFaithful_restrictedYoneda h⟩

/-- A functor `P : B ⥤ S` is dense if and only if it admits a pointwise density comonad that is
isomorphic to the identity comonad `Comonad.id S`. -/
theorem isDense_iff_pointwise_densityComonad_iso_id (P : B ⥤ S) :
    P.IsDense ↔
      ∃ (_ : P.HasPointwiseLeftKanExtension P), Nonempty (P.densityComonad ≅ Comonad.id S) := by
  constructor
  · intro _
    refine ⟨inferInstance, ⟨ComonadIso.mk (IsDense.leftKanExtensionIso P) ?_ ?_⟩⟩
    · intro X
      have hEq : (IsDense.leftKanExtensionIso P).hom ≫ (Comonad.id S).ε = P.densityCounit := by
        refine P.leftKanExtension_hom_ext P _ _ ?_
        ext U
        dsimp [Comonad.id]
        rw [comp_id, IsDense.leftKanExtensionUnit_leftKanExtensionIso_hom_app,
          leftKanExtensionUnit_app_densityCounit_app]
        rfl
      exact congrArg (fun τ ↦ τ.app X) hEq
    · intro X
      let K := P.leftKanExtension P
      have hEq : (IsDense.leftKanExtensionIso P).hom ≫ (Comonad.id S).δ =
          P.densityComul ≫
            whiskerLeft K (IsDense.leftKanExtensionIso P).hom ≫
            whiskerRight (IsDense.leftKanExtensionIso P).hom (𝟭 S) := by
        refine P.leftKanExtension_hom_ext P _ _ ?_
        ext U
        have hnat : K.map ((P.leftKanExtensionUnit P).app U) ≫
            (IsDense.leftKanExtensionIso P).hom.app (K.obj (P.obj U)) =
            (IsDense.leftKanExtensionIso P).hom.app (P.obj U) ≫
              (P.leftKanExtensionUnit P).app U :=
          (IsDense.leftKanExtensionIso P).hom.naturality ((P.leftKanExtensionUnit P).app U)
        dsimp [Comonad.id, K] at hnat ⊢
        rw [comp_id, ← assoc, leftKanExtensionUnit_app_densityComul_app, assoc,
          reassoc_of% hnat, ← assoc ((P.leftKanExtensionUnit P).app U),
          IsDense.leftKanExtensionUnit_leftKanExtensionIso_hom_app]
        dsimp
        rw [id_comp]
      simpa [densityComonad, Comonad.id, K] using congrArg (fun τ ↦ τ.app X) hEq
  · rintro ⟨hpt, ⟨e⟩⟩
    rw [isDense_iff_nonempty_isPointwiseLeftKanExtension]
    have hunit : P.leftKanExtensionUnit P ≫ whiskerLeft P e.hom.toNatTrans = P.rightUnitor.inv := by
      ext U
      have hε := congrArg (fun m ↦ (P.leftKanExtensionUnit P).app U ≫ m) (e.hom.app_ε (P.obj U))
      dsimp [Comonad.id] at hε ⊢
      rw [comp_id, leftKanExtensionUnit_app_densityCounit_app] at hε
      exact hε
    let hpt0 : (LeftExtension.mk (P.leftKanExtension P)
        (P.leftKanExtensionUnit P)).IsPointwiseLeftKanExtension :=
      isPointwiseLeftKanExtensionLeftKanExtensionUnit P P
    let isoExt : LeftExtension.mk (P.leftKanExtension P) (P.leftKanExtensionUnit P) ≅
        LeftExtension.mk (𝟭 S) P.rightUnitor.inv :=
      StructuredArrow.isoMk (ComonadIso.toNatIso e) hunit
    exact ⟨fun Y ↦ IsColimit.ofIsoColimit (hpt0 Y)
      ((LeftExtension.coconeAtFunctor P P Y).mapIso isoExt)⟩

end DenseGeneral

/-! ### 4. Composition of left Kan extensions and density comonads with adjunctions -/

section AdjunctionComposition

universe w v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

/-- Given adjunctions `adj₁ : L₁ ⊣ R₁` (`C₁ ⇄ S₁`) and `adj₂ : L₂ ⊣ R₂` (`C₂ ⇄ S₂`), if
`K : C₂ ⥤ C₁` is a left Kan extension of `F₁ : B ⥤ C₁` along `F₂ : B ⥤ C₂` via `α : F₁ ⟶ F₂ ⋙ K`,
then `R₂ ⋙ K ⋙ L₁ : S₂ ⥤ S₁` is a left Kan extension of `F₁ ⋙ L₁` along `F₂ ⋙ L₂` via the
canonical mate transformation. -/
theorem isLeftKanExtension_comp_adjunctions
    {B : Type u₁} [Category.{v₁} B]
    {C₁ : Type u₂} [Category.{v₂} C₁] {S₁ : Type u₃} [Category.{v₃} S₁]
    {C₂ : Type u₄} [Category.{v₄} C₂] {S₂ : Type u₅} [Category.{v₅} S₂]
    {F₁ : B ⥤ C₁} {F₂ : B ⥤ C₂} {L₁ : C₁ ⥤ S₁} {R₁ : S₁ ⥤ C₁} {L₂ : C₂ ⥤ S₂} {R₂ : S₂ ⥤ C₂}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    {K : C₂ ⥤ C₁} (α : F₁ ⟶ F₂ ⋙ K) [K.IsLeftKanExtension α] :
    (R₂ ⋙ K ⋙ L₁).IsLeftKanExtension
      (whiskerRight α L₁ ≫ whiskerLeft F₂ (whiskerRight adj₂.unit (K ⋙ L₁)) ≫
        (Functor.associator F₂ L₂ (R₂ ⋙ K ⋙ L₁)).inv) := by
  let α' : F₁ ⋙ L₁ ⟶ (F₂ ⋙ L₂) ⋙ (R₂ ⋙ K ⋙ L₁) :=
    whiskerRight α L₁ ≫ whiskerLeft F₂ (whiskerRight adj₂.unit (K ⋙ L₁)) ≫
      (Functor.associator F₂ L₂ (R₂ ⋙ K ⋙ L₁)).inv
  have hexists : ∀ (G : S₂ ⥤ S₁) (β : F₁ ⋙ L₁ ⟶ (F₂ ⋙ L₂) ⋙ G),
      ∃! (γ : R₂ ⋙ K ⋙ L₁ ⟶ G), α' ≫ whiskerLeft (F₂ ⋙ L₂) γ = β := fun G β ↦ by
    let βtilde : F₁ ⟶ F₂ ⋙ (L₂ ⋙ G ⋙ R₁) :=
      { app := fun U ↦ adj₁.homEquiv (F₁.obj U) (G.obj (L₂.obj (F₂.obj U))) (β.app U)
        naturality := fun U V f ↦ by
          dsimp
          rw [← adj₁.homEquiv_naturality_left, ← adj₁.homEquiv_naturality_right]
          exact congrArg (adj₁.homEquiv _ _) (β.naturality f) }
    let δ : K ⟶ L₂ ⋙ G ⋙ R₁ := descOfIsLeftKanExtension K α (L₂ ⋙ G ⋙ R₁) βtilde
    have hδ_fac (U : B) : α.app U ≫ δ.app (F₂.obj U) = βtilde.app U :=
      descOfIsLeftKanExtension_fac_app K α _ βtilde U
    let γ : R₂ ⋙ K ⋙ L₁ ⟶ G :=
      { app := fun Y ↦
          (adj₁.homEquiv (K.obj (R₂.obj Y)) (G.obj (L₂.obj (R₂.obj Y)))).symm (δ.app (R₂.obj Y)) ≫
            G.map (adj₂.counit.app Y)
        naturality := fun Y₁ Y₂ g ↦ by
          have hδ_nat : K.map (R₂.map g) ≫ δ.app (R₂.obj Y₂) =
              δ.app (R₂.obj Y₁) ≫ R₁.map (G.map (L₂.map (R₂.map g))) :=
            δ.naturality (R₂.map g)
          have hcounit : L₂.map (R₂.map g) ≫ adj₂.counit.app Y₂ =
              adj₂.counit.app Y₁ ≫ g :=
            adj₂.counit.naturality g
          dsimp
          rw [← assoc, ← adj₁.homEquiv_naturality_left_symm, hδ_nat,
            adj₁.homEquiv_naturality_right_symm, assoc, ← G.map_comp, hcounit,
            G.map_comp, assoc] }
    refine ⟨γ, ?_, fun γ' hγ' ↦ ?_⟩
    · ext U
      have hδ_u : K.map (adj₂.unit.app (F₂.obj U)) ≫ δ.app (R₂.obj (L₂.obj (F₂.obj U))) =
          δ.app (F₂.obj U) ≫ R₁.map (G.map (L₂.map (adj₂.unit.app (F₂.obj U)))) :=
        δ.naturality (adj₂.unit.app (F₂.obj U))
      dsimp [α', γ]
      rw [comp_id]
      simp only [assoc]
      rw [← L₁.map_comp_assoc, ← assoc (L₁.map _), ← adj₁.homEquiv_naturality_left_symm,
        assoc (α.app U), hδ_u, ← assoc (α.app U), hδ_fac U,
        adj₁.homEquiv_naturality_right_symm, assoc, ← G.map_comp,
        adj₂.left_triangle_components (F₂.obj U), G.map_id, comp_id]
      exact (adj₁.homEquiv _ _).symm_apply_apply (β.app U)
    · let δ' : K ⟶ L₂ ⋙ G ⋙ R₁ :=
        { app := fun X ↦
            adj₁.homEquiv (K.obj X) (G.obj (L₂.obj X))
              (L₁.map (K.map (adj₂.unit.app X)) ≫ γ'.app (L₂.obj X))
          naturality := fun X₁ X₂ g ↦ by
            have hη : g ≫ adj₂.unit.app X₂ = adj₂.unit.app X₁ ≫ R₂.map (L₂.map g) :=
              adj₂.unit.naturality g
            have hγ'_nat : L₁.map (K.map (R₂.map (L₂.map g))) ≫ γ'.app (L₂.obj X₂) =
                γ'.app (L₂.obj X₁) ≫ G.map (L₂.map g) :=
              γ'.naturality (L₂.map g)
            dsimp
            rw [← adj₁.homEquiv_naturality_left, ← adj₁.homEquiv_naturality_right,
              ← L₁.map_comp_assoc, ← K.map_comp, hη, K.map_comp, L₁.map_comp_assoc, hγ'_nat,
              assoc] }
      have hδ'_eq : δ' = δ := by
        refine hom_ext_of_isLeftKanExtension K α δ' δ ?_
        ext U
        dsimp
        rw [hδ_fac U]
        dsimp [δ', βtilde]
        rw [← adj₁.homEquiv_naturality_left]
        apply congrArg (adj₁.homEquiv (F₁.obj U) (G.obj (L₂.obj (F₂.obj U))))
        have hU := congrArg (fun m ↦ m.app U) hγ'
        dsimp [α'] at hU
        simpa only [comp_id, assoc] using hU
      ext Y
      have hY := congrArg (fun m ↦ (adj₁.homEquiv _ _).symm (m.app (R₂.obj Y)) ≫
        G.map (adj₂.counit.app Y)) hδ'_eq
      dsimp [δ', γ] at hY
      have hγ'_counit :
          L₁.map (K.map (R₂.map (adj₂.counit.app Y))) ≫ γ'.app Y =
            γ'.app (L₂.obj (R₂.obj Y)) ≫ G.map (adj₂.counit.app Y) :=
        γ'.naturality (adj₂.counit.app Y)
      rw [Equiv.symm_apply_apply, assoc, ← hγ'_counit, ← L₁.map_comp_assoc, ← K.map_comp,
        adj₂.right_triangle_components Y, K.map_id, L₁.map_id, id_comp] at hY
      exact hY
  exact
    { nonempty_isUniversal := ⟨IsInitial.ofUniqueHom
        (fun E ↦ StructuredArrow.homMk (hexists E.right E.hom).choose
          (hexists E.right E.hom).choose_spec.1)
        (fun E m ↦ StructuredArrow.hom_ext _ _
          ((hexists E.right E.hom).choose_spec.2 m.right (StructuredArrow.w m)))⟩ }

/-- Existence of `Lan_{F₂} F₁` transfers along adjunctions `L₁ ⊣ R₁` and `L₂ ⊣ R₂` to existence of
`Lan_{F₂ ⋙ L₂} (F₁ ⋙ L₁)`. -/
theorem hasLeftKanExtension_comp_adjunctions
    {B : Type u₁} [Category.{v₁} B]
    {C₁ : Type u₂} [Category.{v₂} C₁] {S₁ : Type u₃} [Category.{v₃} S₁]
    {C₂ : Type u₄} [Category.{v₄} C₂] {S₂ : Type u₅} [Category.{v₅} S₂]
    (F₁ : B ⥤ C₁) (F₂ : B ⥤ C₂) {L₁ : C₁ ⥤ S₁} {R₁ : S₁ ⥤ C₁} {L₂ : C₂ ⥤ S₂} {R₂ : S₂ ⥤ C₂}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) [F₂.HasLeftKanExtension F₁] :
    (F₂ ⋙ L₂).HasLeftKanExtension (F₁ ⋙ L₁) := by
  let K := F₂.leftKanExtension F₁
  let α' : F₁ ⋙ L₁ ⟶ (F₂ ⋙ L₂) ⋙ (R₂ ⋙ K ⋙ L₁) :=
    whiskerRight (F₂.leftKanExtensionUnit F₁) L₁ ≫
      whiskerLeft F₂ (whiskerRight adj₂.unit (K ⋙ L₁)) ≫
      (Functor.associator F₂ L₂ (R₂ ⋙ K ⋙ L₁)).inv
  have : (R₂ ⋙ K ⋙ L₁).IsLeftKanExtension α' :=
    isLeftKanExtension_comp_adjunctions adj₁ adj₂ (F₂.leftKanExtensionUnit F₁)
  exact HasLeftKanExtension.mk (R₂ ⋙ K ⋙ L₁) α'

/-- Canonical natural isomorphism
`(F₂ ⋙ L₂).leftKanExtension (F₁ ⋙ L₁) ≅ R₂ ⋙ F₂.leftKanExtension F₁ ⋙ L₁` induced by adjunctions
`L₁ ⊣ R₁` and `L₂ ⊣ R₂`. -/
noncomputable def leftKanExtensionCompAdjunctionsIso
    {B : Type u₁} [Category.{v₁} B]
    {C₁ : Type u₂} [Category.{v₂} C₁] {S₁ : Type u₃} [Category.{v₃} S₁]
    {C₂ : Type u₄} [Category.{v₄} C₂] {S₂ : Type u₅} [Category.{v₅} S₂]
    (F₁ : B ⥤ C₁) (F₂ : B ⥤ C₂) {L₁ : C₁ ⥤ S₁} {R₁ : S₁ ⥤ C₁} {L₂ : C₂ ⥤ S₂} {R₂ : S₂ ⥤ C₂}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) [F₂.HasLeftKanExtension F₁] :
    have := hasLeftKanExtension_comp_adjunctions F₁ F₂ adj₁ adj₂
    (F₂ ⋙ L₂).leftKanExtension (F₁ ⋙ L₁) ≅ R₂ ⋙ F₂.leftKanExtension F₁ ⋙ L₁ := by
  let K := F₂.leftKanExtension F₁
  let α' : F₁ ⋙ L₁ ⟶ (F₂ ⋙ L₂) ⋙ (R₂ ⋙ K ⋙ L₁) :=
    whiskerRight (F₂.leftKanExtensionUnit F₁) L₁ ≫
      whiskerLeft F₂ (whiskerRight adj₂.unit (K ⋙ L₁)) ≫
      (Functor.associator F₂ L₂ (R₂ ⋙ K ⋙ L₁)).inv
  have : (R₂ ⋙ K ⋙ L₁).IsLeftKanExtension α' :=
    isLeftKanExtension_comp_adjunctions adj₁ adj₂ (F₂.leftKanExtensionUnit F₁)
  have := hasLeftKanExtension_comp_adjunctions F₁ F₂ adj₁ adj₂
  exact leftKanExtensionUnique ((F₂ ⋙ L₂).leftKanExtension (F₁ ⋙ L₁))
    ((F₂ ⋙ L₂).leftKanExtensionUnit (F₁ ⋙ L₁)) (R₂ ⋙ K ⋙ L₁) α'

/-- Sandwich comonad `R ⋙ G ⋙ L` on `S` obtained by conjugating a comonad `G` on `C` by an
adjunction `adj : L ⊣ R` (`L : C ⥤ S`). -/
def sandwichComonad {C : Type u₂} [Category.{v₂} C] {S : Type u₃} [Category.{v₃} S]
    (G : Comonad C) {L : C ⥤ S} {R : S ⥤ C} (adj : L ⊣ R) : Comonad S where
  toFunctor := R ⋙ (G : C ⥤ C) ⋙ L
  ε :=
    { app := fun X ↦ L.map (G.ε.app (R.obj X)) ≫ adj.counit.app X
      naturality := fun X Y f ↦ by
        have hε : G.map (R.map f) ≫ G.ε.app (R.obj Y) = G.ε.app (R.obj X) ≫ R.map f :=
          G.ε.naturality (R.map f)
        have hc : L.map (R.map f) ≫ adj.counit.app Y = adj.counit.app X ≫ f :=
          adj.counit.naturality f
        dsimp
        rw [← assoc, ← L.map_comp, hε, L.map_comp, assoc, hc, assoc] }
  δ :=
    { app := fun X ↦
        L.map (G.δ.app (R.obj X)) ≫ L.map (G.map (adj.unit.app (G.obj (R.obj X))))
      naturality := fun X Y f ↦ by
        have hδ : G.map (R.map f) ≫ G.δ.app (R.obj Y) =
            G.δ.app (R.obj X) ≫ G.map (G.map (R.map f)) :=
          G.δ.naturality (R.map f)
        have hη : G.map (R.map f) ≫ adj.unit.app (G.obj (R.obj Y)) =
            adj.unit.app (G.obj (R.obj X)) ≫ R.map (L.map (G.map (R.map f))) :=
          adj.unit.naturality (G.map (R.map f))
        dsimp
        rw [← assoc, ← L.map_comp, hδ, L.map_comp, assoc, ← L.map_comp, ← G.map_comp, hη,
          G.map_comp, L.map_comp, assoc] }
  coassoc X := by
    let u := G.δ.app (R.obj X) ≫ G.map (adj.unit.app (G.obj (R.obj X)))
    have hu : adj.unit.app (G.obj (R.obj X)) ≫ R.map (L.map u) =
        u ≫ adj.unit.app (G.obj (R.obj (L.obj (G.obj (R.obj X))))) :=
      (adj.unit.naturality u).symm
    have hc : G.δ.app (R.obj X) ≫ G.map (G.δ.app (R.obj X)) =
        G.δ.app (R.obj X) ≫ G.δ.app (G.obj (R.obj X)) :=
      G.coassoc (R.obj X)
    have hδu : G.map (adj.unit.app (G.obj (R.obj X))) ≫ G.δ.app (R.obj (L.obj (G.obj (R.obj X)))) =
        G.δ.app (G.obj (R.obj X)) ≫ G.map (G.map (adj.unit.app (G.obj (R.obj X)))) :=
      G.δ.naturality (adj.unit.app (G.obj (R.obj X)))
    dsimp
    simp only [← L.map_comp, assoc]
    congr 1
    rw [← G.map_comp (adj.unit.app _), hu]
    dsimp [u]
    simp only [G.map_comp, assoc]
    rw [← assoc (G.δ.app (R.obj X)) (G.map (G.δ.app (R.obj X))), hc, assoc,
      ← assoc (G.δ.app (G.obj (R.obj X))), ← hδu, assoc]
  left_counit X := by
    have hεu : G.map (adj.unit.app (G.obj (R.obj X))) ≫
        G.ε.app (R.obj (L.obj (G.obj (R.obj X)))) =
        G.ε.app (G.obj (R.obj X)) ≫ adj.unit.app (G.obj (R.obj X)) :=
      G.ε.naturality (adj.unit.app (G.obj (R.obj X)))
    dsimp
    simp only [assoc]
    rw [← L.map_comp_assoc (G.map _), hεu, L.map_comp_assoc,
      ← assoc (L.map (G.δ.app _)), ← L.map_comp, G.left_counit (R.obj X), L.map_id, id_comp]
    exact adj.left_triangle_components (G.obj (R.obj X))
  right_counit X := by
    have hηε : adj.unit.app (G.obj (R.obj X)) ≫ R.map (L.map (G.ε.app (R.obj X))) =
        (G.ε.app (R.obj X) : G.obj (R.obj X) ⟶ R.obj X) ≫ adj.unit.app (R.obj X) :=
      (adj.unit.naturality (G.ε.app (R.obj X))).symm
    have hrt : adj.unit.app (R.obj X) ≫ R.map (adj.counit.app X) = 𝟙 (R.obj X) :=
      adj.right_triangle_components X
    have hc : G.ε.app (R.obj X) ≫ 𝟙 (R.obj X) = G.ε.app (R.obj X) := comp_id _
    dsimp
    rw [← L.map_comp, ← L.map_comp, R.map_comp, assoc, ← G.map_comp,
      ← assoc (adj.unit.app _), hηε, assoc, hrt, hc, G.right_counit (R.obj X), L.map_id]

/-- Underlying endofunctor of `sandwichComonad G adj`. -/
@[simp]
theorem sandwichComonad_toFunctor {C : Type u₂} [Category.{v₂} C] {S : Type u₃} [Category.{v₃} S]
    (G : Comonad C) {L : C ⥤ S} {R : S ⥤ C} (adj : L ⊣ R) :
    (sandwichComonad G adj : S ⥤ S) = R ⋙ (G : C ⥤ C) ⋙ L := rfl

/-- Composing a functor `F : B ⥤ C` admitting a density comonad with a left adjoint `L : C ⥤ S`
(`adj : L ⊣ R`) yields a density comonad on `S` isomorphic to `sandwichComonad F.densityComonad adj`
(whose underlying endofunctor is `R ⋙ F.densityComonad ⋙ L`). -/
noncomputable def densityComonadCompLeftAdjointIso
    {B : Type u₁} [Category.{v₁} B] {C : Type u₂} [Category.{v₂} C]
    {S : Type u₃} [Category.{v₃} S]
    (F : B ⥤ C) [F.HasLeftKanExtension F] {L : C ⥤ S} {R : S ⥤ C} (adj : L ⊣ R) :
    have := hasLeftKanExtension_comp_adjunctions F F adj adj
    (F ⋙ L).densityComonad ≅ sandwichComonad F.densityComonad adj := by
  let K := F.leftKanExtension F
  let α₀ : F ⋙ L ⟶ (F ⋙ L) ⋙ (sandwichComonad F.densityComonad adj : S ⥤ S) :=
    whiskerRight (F.leftKanExtensionUnit F) L ≫
      whiskerLeft F (whiskerRight adj.unit (K ⋙ L)) ≫
      (Functor.associator F L (R ⋙ K ⋙ L)).inv
  have : (sandwichComonad F.densityComonad adj : S ⥤ S).IsLeftKanExtension α₀ :=
    isLeftKanExtension_comp_adjunctions adj adj (F.leftKanExtensionUnit F)
  have := hasLeftKanExtension_comp_adjunctions F F adj adj
  refine densityComonadIsoOfIsLeftKanExtension (F ⋙ L) (sandwichComonad F.densityComonad adj)
    α₀ (fun U ↦ ?_) (fun U ↦ ?_)
  · have hε : K.map (adj.unit.app (F.obj U)) ≫ F.densityCounit.app (R.obj (L.obj (F.obj U))) =
        F.densityCounit.app (F.obj U) ≫ adj.unit.app (F.obj U) :=
      F.densityCounit.naturality (adj.unit.app (F.obj U))
    have hc : F.densityCounit.app (F.obj U) ≫ adj.unit.app (F.obj U) =
        (F.densityCounit.app (F.obj U) : K.obj (F.obj U) ⟶ F.obj U) ≫ adj.unit.app (F.obj U) := rfl
    rw [hc] at hε
    change (L.map ((F.leftKanExtensionUnit F).app U) ≫
        (L.map (K.map (adj.unit.app (F.obj U))) ≫ 𝟙 _)) ≫
        (L.map (F.densityCounit.app (R.obj (L.obj (F.obj U)))) ≫ adj.counit.app (L.obj (F.obj U))) =
      𝟙 (L.obj (F.obj U))
    rw [comp_id, assoc, ← L.map_comp_assoc (K.map _), hε, L.map_comp_assoc,
      ← assoc (L.map ((F.leftKanExtensionUnit F).app U)), ← L.map_comp]
    have huε : (F.leftKanExtensionUnit F).app U ≫
        (F.densityCounit.app (F.obj U) : K.obj (F.obj U) ⟶ F.obj U) = 𝟙 (F.obj U) :=
      leftKanExtensionUnit_app_densityCounit_app F U
    rw [huε, L.map_id, id_comp]
    exact adj.left_triangle_components (F.obj U)
  · have hδ : K.map (adj.unit.app (F.obj U)) ≫ F.densityComul.app (R.obj (L.obj (F.obj U))) =
        F.densityComul.app (F.obj U) ≫ K.map (K.map (adj.unit.app (F.obj U))) :=
      F.densityComul.naturality (adj.unit.app (F.obj U))
    have hη : (F.leftKanExtensionUnit F).app U ≫ adj.unit.app (K.obj (F.obj U)) =
        adj.unit.app (F.obj U) ≫ R.map (L.map ((F.leftKanExtensionUnit F).app U)) :=
      adj.unit.naturality ((F.leftKanExtensionUnit F).app U)
    have huδ : (F.leftKanExtensionUnit F).app U ≫ F.densityComul.app (F.obj U) =
        (F.leftKanExtensionUnit F).app U ≫ K.map ((F.leftKanExtensionUnit F).app U) :=
      leftKanExtensionUnit_app_densityComul_app F U
    change (L.map ((F.leftKanExtensionUnit F).app U) ≫
        (L.map (K.map (adj.unit.app (F.obj U))) ≫ 𝟙 _)) ≫
        (L.map (F.densityComul.app (R.obj (L.obj (F.obj U)))) ≫
          L.map (K.map (adj.unit.app (K.obj (R.obj (L.obj (F.obj U))))))) =
      (L.map ((F.leftKanExtensionUnit F).app U) ≫
        (L.map (K.map (adj.unit.app (F.obj U))) ≫ 𝟙 _)) ≫
        L.map (K.map (R.map (L.map ((F.leftKanExtensionUnit F).app U) ≫
          (L.map (K.map (adj.unit.app (F.obj U))) ≫ 𝟙 _))))
    rw [comp_id, assoc, ← L.map_comp_assoc (K.map _), hδ, L.map_comp_assoc,
      ← assoc (L.map ((F.leftKanExtensionUnit F).app U)), ← L.map_comp, huδ, L.map_comp]
    simp only [assoc]
    congr 1
    rw [← L.map_comp, ← L.map_comp, ← L.map_comp, ← K.map_comp, ← K.map_comp, ← K.map_comp]
    congr 2
    have hη2 : K.map (adj.unit.app (F.obj U)) ≫ adj.unit.app (K.obj (R.obj (L.obj (F.obj U)))) =
        adj.unit.app (K.obj (F.obj U)) ≫ R.map (L.map (K.map (adj.unit.app (F.obj U)))) :=
      adj.unit.naturality (K.map (adj.unit.app (F.obj U)))
    rw [R.map_comp, hη2, ← assoc, hη, assoc]

/-- If `F : B ⥤ C` is dense and `adj : L ⊣ R` is an adjunction (`L : C ⥤ S`), then `F ⋙ L` admits
a density comonad canonically isomorphic to `adj.toComonad`. -/
noncomputable def densityComonadCompOfIsDenseIso
    {B : Type u₁} [Category.{v₁} B] {C : Type u₂} [Category.{v₂} C]
    {S : Type u₃} [Category.{v₃} S]
    (F : B ⥤ C) [F.IsDense] {L : C ⥤ S} {R : S ⥤ C} (adj : L ⊣ R) :
    have := hasLeftKanExtension_comp_adjunctions F F adj adj
    (F ⋙ L).densityComonad ≅ adj.toComonad := by
  let α₀ : F ⋙ L ⟶ (F ⋙ L) ⋙ (R ⋙ 𝟭 C ⋙ L) :=
    whiskerRight (Functor.rightUnitor F).inv L ≫
      whiskerLeft F (whiskerRight adj.unit (𝟭 C ⋙ L)) ≫
      (Functor.associator F L (R ⋙ 𝟭 C ⋙ L)).inv
  have : (R ⋙ 𝟭 C ⋙ L).IsLeftKanExtension α₀ :=
    isLeftKanExtension_comp_adjunctions adj adj (Functor.rightUnitor F).inv
  let eId : R ⋙ 𝟭 C ⋙ L ≅ (adj.toComonad : S ⥤ S) :=
    isoWhiskerLeft R (Functor.leftUnitor L)
  have : (adj.toComonad : S ⥤ S).IsLeftKanExtension (α₀ ≫ whiskerLeft (F ⋙ L) eId.hom) :=
    isLeftKanExtension_of_iso eId α₀ _ rfl
  have := hasLeftKanExtension_comp_adjunctions F F adj adj
  refine densityComonadIsoOfIsLeftKanExtension (F ⋙ L) adj.toComonad
    (α₀ ≫ whiskerLeft (F ⋙ L) eId.hom) (fun U ↦ ?_) (fun U ↦ ?_)
  · dsimp [α₀, eId, Adjunction.toComonad]
    simp [adj.left_triangle_components]
  · have hη : adj.unit.app (F.obj U) ≫ adj.unit.app (R.obj (L.obj (F.obj U))) =
        adj.unit.app (F.obj U) ≫ R.map (L.map (adj.unit.app (F.obj U))) :=
      adj.unit.naturality (adj.unit.app (F.obj U))
    dsimp [α₀, eId, Adjunction.toComonad]
    rw [L.map_id, id_comp, comp_id, comp_id, ← L.map_comp, hη, L.map_comp]

end AdjunctionComposition
end Functor

namespace Adjunction
section DensityAdjunction
universe v₁ v₂ u₁ u₂

/-- Every left adjoint functor `L : B ⥤ S` (`adj : L ⊣ R`) admits a left Kan extension along
itself. -/
theorem hasLeftKanExtension_left {B : Type u₁} [Category.{v₁} B] {S : Type u₂} [Category.{v₂} S]
    {L : B ⥤ S} {R : S ⥤ B} (adj : L ⊣ R) : L.HasLeftKanExtension L :=
  have hId : ((𝟭 B) ⋙ L).HasLeftKanExtension ((𝟭 B) ⋙ L) :=
    Functor.hasLeftKanExtension_comp_adjunctions (𝟭 B) (𝟭 B) adj adj
  (Functor.hasLeftExtension_iff_of_iso₁ L.leftUnitor _).1
    ((Functor.hasLeftExtension_iff_of_iso₂ _ L.leftUnitor).1 hId)

/-- Every left adjoint functor `L : B ⥤ S` (`adj : L ⊣ R`) admits a density comonad canonically
isomorphic to its induced comonad `adj.toComonad`. -/
noncomputable def densityComonadIsoToComonad
    {B : Type u₁} [Category.{v₁} B] {S : Type u₂} [Category.{v₂} S]
    {L : B ⥤ S} {R : S ⥤ B} (adj : L ⊣ R) :
    have := adj.hasLeftKanExtension_left
    L.densityComonad ≅ adj.toComonad :=
  have := adj.hasLeftKanExtension_left
  have : ((𝟭 B) ⋙ L).HasLeftKanExtension ((𝟭 B) ⋙ L) :=
    Functor.hasLeftKanExtension_comp_adjunctions (𝟭 B) (𝟭 B) adj adj
  (Functor.densityComonadCongrIso L.leftUnitor).symm ≪≫
    Functor.densityComonadCompOfIsDenseIso (𝟭 B) adj

end DensityAdjunction
end Adjunction

namespace Functor
section AdjunctionCompositionMore
universe w v₁ v₂ u₁ u₂

/-- When `B` and `S` are locally `w`-small and `P : B ⥤ S` admits a pointwise left Kan extension
along `shrinkYoneda.{w}`, `P` admits a left Kan extension along itself. -/
theorem hasLeftKanExtension_of_restrictedShrinkYoneda
    {B : Type u₁} [Category.{v₁} B] {S : Type u₂} [Category.{v₂} S]
    [LocallySmall.{w} B] [LocallySmall.{w} S]
    (P : B ⥤ S) [shrinkYoneda.{w}.HasPointwiseLeftKanExtension P] :
    P.HasLeftKanExtension P :=
  let adj := Presheaf.restrictedShrinkYonedaAdjunction.{w}
    (shrinkYoneda.{w}.leftKanExtensionUnit P)
  let eP : shrinkYoneda.{w} ⋙ shrinkYoneda.{w}.leftKanExtension P ≅ P :=
    (asIso (shrinkYoneda.{w}.leftKanExtensionUnit P)).symm
  have h1 : (shrinkYoneda.{w} ⋙ shrinkYoneda.{w}.leftKanExtension P).HasLeftKanExtension
      (shrinkYoneda.{w} ⋙ shrinkYoneda.{w}.leftKanExtension P) :=
    hasLeftKanExtension_comp_adjunctions shrinkYoneda.{w} shrinkYoneda.{w} adj adj
  (hasLeftExtension_iff_of_iso₁ eP _).1 ((hasLeftExtension_iff_of_iso₂ _ eP).1 h1)

/-- Di Liberti / presheaf nerve adjunction presentation: when `B` and `S` are locally `w`-small and
`P : B ⥤ S` admits a pointwise left Kan extension along `shrinkYoneda.{w}`, `P` admits a density
comonad canonically isomorphic to the comonad of `Presheaf.restrictedShrinkYonedaAdjunction`. -/
noncomputable def densityComonadIsoRestrictedShrinkYoneda
    {B : Type u₁} [Category.{v₁} B] {S : Type u₂} [Category.{v₂} S]
    [LocallySmall.{w} B] [LocallySmall.{w} S]
    (P : B ⥤ S) [shrinkYoneda.{w}.HasPointwiseLeftKanExtension P] :
    have := hasLeftKanExtension_of_restrictedShrinkYoneda.{w} P
    P.densityComonad ≅
      (Presheaf.restrictedShrinkYonedaAdjunction.{w}
        (shrinkYoneda.{w}.leftKanExtensionUnit P)).toComonad := by
  let adj := Presheaf.restrictedShrinkYonedaAdjunction.{w}
    (shrinkYoneda.{w}.leftKanExtensionUnit P)
  let eP : shrinkYoneda.{w} ⋙ shrinkYoneda.{w}.leftKanExtension P ≅ P :=
    (asIso (shrinkYoneda.{w}.leftKanExtensionUnit P)).symm
  have : (shrinkYoneda.{w} ⋙ shrinkYoneda.{w}.leftKanExtension P).HasLeftKanExtension
      (shrinkYoneda.{w} ⋙ shrinkYoneda.{w}.leftKanExtension P) :=
    hasLeftKanExtension_comp_adjunctions shrinkYoneda.{w} shrinkYoneda.{w} adj adj
  have := hasLeftKanExtension_of_restrictedShrinkYoneda.{w} P
  exact (densityComonadCongrIso eP).symm ≪≫ densityComonadCompOfIsDenseIso shrinkYoneda.{w} adj

/-- Five-element poset `{a, b < u₁, u₂ < top}` with terminal element `top` in which `{a, b}` has
two incomparable minimal upper bounds `u₁, u₂` and therefore no binary join. -/
inductive FiveElemNonJoinPoset : Type
  | a | b | u₁ | u₂ | top
  deriving DecidableEq

namespace FiveElemNonJoinPoset

/-- Partial-order relation on `FiveElemNonJoinPoset`: `a, b ≤ u₁, u₂ ≤ top`. -/
def Le (x y : FiveElemNonJoinPoset) : Prop :=
  x = y ∨ y = .top ∨ ((x = .a ∨ x = .b) ∧ (y = .u₁ ∨ y = .u₂))

/-- `PartialOrder` structure on `FiveElemNonJoinPoset`. -/
instance instPartialOrder : PartialOrder FiveElemNonJoinPoset where
  le := Le
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp [Le] at hxy hyz ⊢
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp [Le] at hxy hyx ⊢

/-- Unique functor `FiveElemNonJoinPoset ⥤ Discrete PUnit.{1}` into the terminal category. -/
@[simps!]
def toTerminal : FiveElemNonJoinPoset ⥤ Discrete PUnit.{1} :=
  (Functor.const FiveElemNonJoinPoset).obj ⟨PUnit.unit⟩

/-- Right adjoint `Discrete PUnit.{1} ⥤ FiveElemNonJoinPoset` picking out `top`. -/
@[simps!]
def topRightAdjoint : Discrete PUnit.{1} ⥤ FiveElemNonJoinPoset :=
  (Functor.const (Discrete PUnit.{1})).obj .top

/-- Adjunction `toTerminal ⊣ topRightAdjoint` witnessing that `top` is terminal. -/
def toTerminalAdj : toTerminal ⊣ topRightAdjoint where
  unit := { app := fun x ↦ homOfLE (by cases x <;> simp [(· ≤ ·), Le]) }
  counit := { app := fun ⟨⟨⟩⟩ ↦ 𝟙 _ }

/-- Two-element diagram `Discrete Bool ⥤ FiveElemNonJoinPoset` picking out `a` and `b`. -/
@[simps!]
def pairDiagram : Discrete Bool ⥤ FiveElemNonJoinPoset :=
  Discrete.functor fun | false => .a | true => .b

end FiveElemNonJoinPoset

/-- Sharpness witness for `isLeftKanExtension_comp_adjunctions`: there exist small categories,
adjunctions `adj₁ : L₁ ⊣ R₁` and `adj₂ : L₂ ⊣ R₂`, and functors `F₁, F₂` such that
`(F₂ ⋙ L₂).HasLeftKanExtension (F₁ ⋙ L₁)` holds, yet `¬ F₂.HasLeftKanExtension F₁`. -/
theorem not_hasLeftKanExtension_of_comp_adjunctions :
    let F₁ := FiveElemNonJoinPoset.pairDiagram
    let F₂ : Discrete Bool ⥤ Discrete PUnit.{1} :=
      (Functor.const (Discrete Bool)).obj ⟨PUnit.unit⟩
    let L₁ := FiveElemNonJoinPoset.toTerminal
    let _ := FiveElemNonJoinPoset.toTerminalAdj
    (F₂ ⋙ 𝟭 (Discrete PUnit.{1})).HasLeftKanExtension (F₁ ⋙ L₁) ∧
      ¬ F₂.HasLeftKanExtension F₁ := by
  let F₁ := FiveElemNonJoinPoset.pairDiagram
  let F₂ : Discrete Bool ⥤ Discrete PUnit.{1} :=
    (Functor.const (Discrete Bool)).obj ⟨PUnit.unit⟩
  let L₁ := FiveElemNonJoinPoset.toTerminal
  refine ⟨?_, ?_⟩
  · let η₀ : F₁ ⋙ L₁ ⟶ (F₂ ⋙ 𝟭 (Discrete PUnit.{1})) ⋙ 𝟭 (Discrete PUnit.{1}) :=
      { app := fun _ ↦ eqToHom (Subsingleton.elim _ _)
        naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
    have : (𝟭 (Discrete PUnit.{1})).IsLeftKanExtension η₀ :=
      { nonempty_isUniversal := ⟨IsInitial.ofUniqueHom
          (fun E ↦ StructuredArrow.homMk
            { app := fun _ ↦ eqToHom (Subsingleton.elim _ _)
              naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
            (by ext ⟨b⟩; exact Subsingleton.elim _ _))
          (fun E m ↦ StructuredArrow.hom_ext _ _
            (by ext ⟨⟨⟩⟩; exact Subsingleton.elim _ _))⟩ }
    exact HasLeftKanExtension.mk (𝟭 (Discrete PUnit.{1})) η₀
  · intro hKan
    let K := F₂.leftKanExtension F₁
    let η := F₂.leftKanExtensionUnit F₁
    have ha : FiveElemNonJoinPoset.a ≤ K.obj ⟨PUnit.unit⟩ := leOfHom (η.app ⟨false⟩)
    have hb : FiveElemNonJoinPoset.b ≤ K.obj ⟨PUnit.unit⟩ := leOfHom (η.app ⟨true⟩)
    have hle_u₁ : K.obj ⟨PUnit.unit⟩ ≤ FiveElemNonJoinPoset.u₁ := by
      let G : Discrete PUnit.{1} ⥤ FiveElemNonJoinPoset := (Functor.const _).obj .u₁
      let β : F₁ ⟶ F₂ ⋙ G :=
        { app := fun ⟨b⟩ ↦ homOfLE (by
            cases b <;>
              simp [F₁, G, FiveElemNonJoinPoset.pairDiagram, (· ≤ ·), FiveElemNonJoinPoset.Le]) }
      exact leOfHom ((descOfIsLeftKanExtension K η G β).app ⟨PUnit.unit⟩)
    have hle_u₂ : K.obj ⟨PUnit.unit⟩ ≤ FiveElemNonJoinPoset.u₂ := by
      let G : Discrete PUnit.{1} ⥤ FiveElemNonJoinPoset := (Functor.const _).obj .u₂
      let β : F₁ ⟶ F₂ ⋙ G :=
        { app := fun ⟨b⟩ ↦ homOfLE (by
            cases b <;>
              simp [F₁, G, FiveElemNonJoinPoset.pairDiagram, (· ≤ ·), FiveElemNonJoinPoset.Le]) }
      exact leOfHom ((descOfIsLeftKanExtension K η G β).app ⟨PUnit.unit⟩)
    generalize K.obj ⟨PUnit.unit⟩ = q at ha hb hle_u₁ hle_u₂
    cases q <;> simp [(· ≤ ·), FiveElemNonJoinPoset.Le] at ha hb hle_u₁ hle_u₂

end AdjunctionCompositionMore

/-! ### 5. Dubuc's universal coalgebra lift and terminal coalgebras of density comonads -/

section DubucUniversalLift

universe v₁ v₂ u₁ u₂

variable {B : Type u₁} [Category.{v₁} B] {S : Type u₂} [Category.{v₂} S]

/-- Dubuc's canonical lift `P̌ : B ⥤ P.densityComonad.Coalgebra` equipping each `P.obj U` with the
coalgebra structure `(P.leftKanExtensionUnit P).app U : P.obj U ⟶ P.densityComonad.obj (P.obj U)`.
-/
@[simps]
noncomputable def densityLift (P : B ⥤ S) [P.HasLeftKanExtension P] :
    B ⥤ P.densityComonad.Coalgebra where
  obj U :=
    { A := P.obj U
      a := (P.leftKanExtensionUnit P).app U
      counit := leftKanExtensionUnit_app_densityCounit_app P U
      coassoc := leftKanExtensionUnit_app_densityComul_app P U }
  map {U V} i :=
    { f := P.map i
      h := ((P.leftKanExtensionUnit P).naturality i).symm }

/-- Strict factorization `P.densityLift ⋙ P.densityComonad.forget = P`. -/
@[simp]
theorem densityLift_comp_forget (P : B ⥤ S) [P.HasLeftKanExtension P] :
    P.densityLift ⋙ P.densityComonad.forget = P := rfl

/-- Construct the unique comonad morphism `P.densityComonad ⟶ G` corresponding to a coalgebra lift
`H : B ⥤ G.Coalgebra` satisfying `H ⋙ G.forget = P`. -/
noncomputable def densityComonadHomOfLift (P : B ⥤ S) [P.HasLeftKanExtension P]
    {G : Comonad S} (H : B ⥤ G.Coalgebra) (hH : H ⋙ G.forget = P) : P.densityComonad ⟶ G :=
  let e : H ⋙ G.forget ≅ P := eqToIso hH
  let α : P ⟶ P ⋙ (G : S ⥤ S) :=
    { app := fun U ↦ e.inv.app U ≫ (H.obj U).a ≫ G.map (e.hom.app U)
      naturality := fun U V i ↦ by
        have hi : (H.map i).f = e.hom.app U ≫ P.map i ≫ e.inv.app V := by
          have h : (H.map i).f ≫ e.hom.app V = e.hom.app U ≫ P.map i := e.hom.naturality i
          have hid : e.hom.app V ≫ e.inv.app V = 𝟙 (H.obj V).A := e.hom_inv_id_app V
          rw [← comp_id (H.map i).f, ← hid, ← assoc, h, assoc]
        have hh := (H.map i).h
        rw [hi] at hh
        have hh' := congrArg (fun m ↦ e.inv.app U ≫ m ≫ G.map (e.hom.app V)) hh
        dsimp at hh' ⊢
        rw [G.map_comp, G.map_comp] at hh'
        simp only [assoc, e.inv_hom_id_app_assoc, ← G.map_comp (e.inv.app V),
          e.inv_hom_id_app, G.map_id] at hh'
        rw [comp_id] at hh'
        simpa only [assoc] using hh'.symm }
  let φnat : (P.leftKanExtension P) ⟶ (G : S ⥤ S) :=
    descOfIsLeftKanExtension (P.leftKanExtension P) (P.leftKanExtensionUnit P) (G : S ⥤ S) α
  have hφ_fac (U : B) : (P.leftKanExtensionUnit P).app U ≫ φnat.app (P.obj U) = α.app U :=
    descOfIsLeftKanExtension_fac_app (P.leftKanExtension P) (P.leftKanExtensionUnit P)
      (G : S ⥤ S) α U
  { toNatTrans := φnat
    app_ε := fun X ↦ by
      have hEq : φnat ≫ G.ε = P.densityCounit := by
        refine P.leftKanExtension_hom_ext P _ _ ?_
        ext U
        dsimp
        rw [← assoc, hφ_fac U, leftKanExtensionUnit_app_densityCounit_app]
        dsimp [α]
        rw [assoc, assoc, G.ε.naturality, Functor.id_map,
          ← assoc (H.obj U).a, (H.obj U).counit, id_comp, e.inv_hom_id_app]
      exact congrArg (fun τ ↦ τ.app X) hEq
    app_δ := fun X ↦ by
      let K := P.leftKanExtension P
      have hEq : φnat ≫ G.δ =
          P.densityComul ≫ whiskerLeft K φnat ≫ whiskerRight φnat (G : S ⥤ S) := by
        refine P.leftKanExtension_hom_ext P _ _ ?_
        ext U
        have hnat : K.map ((P.leftKanExtensionUnit P).app U) ≫ φnat.app (K.obj (P.obj U)) =
            φnat.app (P.obj U) ≫ G.map ((P.leftKanExtensionUnit P).app U) :=
          φnat.naturality ((P.leftKanExtensionUnit P).app U)
        dsimp [K] at hnat ⊢
        rw [← assoc, hφ_fac U, leftKanExtensionUnit_app_densityComul_app_assoc, reassoc_of% hnat,
          ← assoc ((P.leftKanExtensionUnit P).app U), hφ_fac U,
          ← G.map_comp, hφ_fac U]
        dsimp [α]
        have hδn : G.map (e.hom.app U) ≫ G.δ.app (P.obj U) =
            G.δ.app (H.obj U).A ≫ G.map (G.map (e.hom.app U)) :=
          G.δ.naturality (e.hom.app U)
        rw [assoc, assoc, hδn, ← assoc (H.obj U).a, (H.obj U).coassoc]
        simp only [G.map_comp, assoc]
        rw [← G.map_comp_assoc (e.hom.app U), e.hom_inv_id_app, G.map_id, id_comp]
      simpa [densityComonad, K] using congrArg (fun τ ↦ τ.app X) hEq }

/-- Dubuc's universal property of `P.densityComonad`: precomposing with `P.densityLift` gives a
bijection between comonad morphisms `P.densityComonad ⟶ G` and functors `H : B ⥤ G.Coalgebra` with
`H ⋙ G.forget = P`. -/
noncomputable def comonadHomEquivDensityLift (P : B ⥤ S) [P.HasLeftKanExtension P]
    (G : Comonad S) :
    (P.densityComonad ⟶ G) ≃ { H : B ⥤ G.Coalgebra // H ⋙ G.forget = P } where
  toFun φ :=
    ⟨P.densityLift ⋙ Comonad.coalgebraFunctorOfComonadHom φ, by
      rw [Functor.assoc, Comonad.coalgebraFunctorOfComonadHom_comp_forget,
        densityLift_comp_forget]⟩
  invFun H := P.densityComonadHomOfLift H.1 H.2
  left_inv φ := by
    ext X
    refine NatTrans.congr_app (P.leftKanExtension_hom_ext P _ _ ?_) X
    ext U
    dsimp only [densityComonadHomOfLift, NatTrans.comp_app, whiskerLeft_app]
    change (P.leftKanExtensionUnit P).app U ≫
        (descOfIsLeftKanExtension (P.leftKanExtension P) (P.leftKanExtensionUnit P)
          (G : S ⥤ S) _).app (P.obj U) =
      (P.leftKanExtensionUnit P).app U ≫ φ.app (P.obj U)
    rw [descOfIsLeftKanExtension_fac_app]
    change 𝟙 (P.obj U) ≫ ((P.leftKanExtensionUnit P).app U ≫ φ.app (P.obj U)) ≫
      G.map (𝟙 (P.obj U)) = (P.leftKanExtensionUnit P).app U ≫ φ.app (P.obj U)
    rw [G.map_id, comp_id, id_comp]
  right_inv := fun ⟨H, hH⟩ ↦ by
    apply Subtype.ext
    let φ := P.densityComonadHomOfLift H hH
    let e : H ⋙ G.forget ≅ P := eqToIso hH
    have hA (U : B) : (H.obj U).A = P.obj U := Functor.congr_obj hH U
    have he_hom (U : B) : e.hom.app U = eqToHom (hA U) := by simp [e]
    have he_inv (U : B) : e.inv.app U = eqToHom (hA U).symm := by simp [e]
    have hobj (U : B) :
        (P.densityLift ⋙ Comonad.coalgebraFunctorOfComonadHom φ).obj U = H.obj U := by
      refine Comonad.coalgebra_eq_of_A_eq (hA U).symm ?_
      change eqToHom (hA U).symm ≫ (H.obj U).a =
        ((P.leftKanExtensionUnit P).app U ≫ φ.app (P.obj U)) ≫ G.map (eqToHom (hA U).symm)
      dsimp only [φ, densityComonadHomOfLift]
      change _ = ((P.leftKanExtensionUnit P).app U ≫
        (descOfIsLeftKanExtension (P.leftKanExtension P) (P.leftKanExtensionUnit P)
          (G : S ⥤ S) _).app (P.obj U)) ≫ _
      rw [descOfIsLeftKanExtension_fac_app]
      dsimp only
      rw [he_inv U, he_hom U, assoc, assoc, ← G.map_comp, eqToHom_trans, eqToHom_refl, G.map_id,
        comp_id]
    refine Functor.ext hobj fun U V i ↦ Comonad.Coalgebra.Hom.ext ?_
    have hi : (H.map i).f = eqToHom (hA U) ≫ P.map i ≫ eqToHom (hA V).symm :=
      Functor.congr_hom hH i
    have hcomp : (eqToHom (hobj U) ≫ H.map i ≫ eqToHom (hobj V).symm).f =
        (eqToHom (hobj U)).f ≫ (H.map i).f ≫ (eqToHom (hobj V).symm).f := rfl
    rw [hcomp, Comonad.coalgebra_eqToHom_f (hobj U), Comonad.coalgebra_eqToHom_f (hobj V).symm, hi]
    exact (Comonad.eqToHom_comp_mid (congrArg Comonad.Coalgebra.A (hobj U)) (hA U) (P.map i)
      (hA V).symm (congrArg Comonad.Coalgebra.A (hobj V).symm)).symm

/-- Dubuc's triangle bijection: coalgebra functors `F : P.densityComonad.Coalgebra ⥤ G.Coalgebra`
over `S` are in bijection with functors `H : B ⥤ G.Coalgebra` extending `P` over `S`. -/
noncomputable def coalgebraFunctorEquivDensityLift (P : B ⥤ S) [P.HasLeftKanExtension P]
    (G : Comonad S) :
    { F : P.densityComonad.Coalgebra ⥤ G.Coalgebra // F ⋙ G.forget = P.densityComonad.forget } ≃
      { H : B ⥤ G.Coalgebra // H ⋙ G.forget = P } :=
  (Comonad.comonadHomEquivCoalgebraFunctorOver P.densityComonad G).symm.trans
    (P.comonadHomEquivDensityLift G)

/-- Bijection between cocones over the identity functor `𝟭 P.densityComonad.Coalgebra` with vertex
`E` and cocones over `P.densityLift` with vertex `E`, given by precomposition with `P.densityLift`.
-/
noncomputable def identityCoconeEquivDensityLiftCocone (P : B ⥤ S) [P.HasLeftKanExtension P]
    (E : P.densityComonad.Coalgebra) :
    ((𝟭 P.densityComonad.Coalgebra) ⟶
      (Functor.const P.densityComonad.Coalgebra).obj E) ≃
      (P.densityLift ⟶ (Functor.const B).obj E) where
  toFun γ := whiskerLeft P.densityLift γ
  invFun α :=
    let K := P.leftKanExtension P
    let ea : E.A ⟶ K.obj E.A := E.a
    let a (U : B) : P.obj U ⟶ E.A := (α.app U).f
    let αS : P ⟶ P ⋙ (Functor.const S).obj E.A :=
      { app := fun U ↦ a U
        naturality := fun U V i ↦ congr($(α.naturality i).f) }
    let β : K ⟶ (Functor.const S).obj E.A :=
      descOfIsLeftKanExtension K (P.leftKanExtensionUnit P) ((Functor.const S).obj E.A) αS
    let b (X : S) : K.obj X ⟶ E.A := β.app X
    let bC (X : S) : P.densityComonad.obj X ⟶ E.A := β.app X
    have hb_nat {X Y : S} (g : X ⟶ Y) : K.map g ≫ b Y = b X :=
      (β.naturality g).trans (comp_id _)
    have hbC_nat {X Y : S} (g : X ⟶ Y) : P.densityComonad.map g ≫ bC Y = bC X := hb_nat g
    have hb_fac (U : B) : (P.leftKanExtensionUnit P).app U ≫ b (P.obj U) = a U :=
      descOfIsLeftKanExtension_fac_app K (P.leftKanExtensionUnit P)
        ((Functor.const S).obj E.A) αS U
    let lhsNat : K ⟶ (Functor.const S).obj (K.obj E.A) :=
      { app := fun X ↦ b X ≫ ea
        naturality := fun X Y g ↦ by
          change K.map g ≫ b Y ≫ ea = (b X ≫ ea) ≫ 𝟙 (K.obj E.A)
          rw [comp_id, ← assoc, hb_nat g] }
    let rhsNat : K ⟶ (Functor.const S).obj (K.obj E.A) :=
      { app := fun X ↦ P.densityComul.app X ≫ K.map (b X)
        naturality := fun X Y g ↦ by
          have hδ : K.map g ≫ P.densityComul.app Y =
              P.densityComul.app X ≫ K.map (K.map g) := P.densityComul.naturality g
          change K.map g ≫ P.densityComul.app Y ≫ K.map (b Y) =
            (P.densityComul.app X ≫ K.map (b X)) ≫ 𝟙 (K.obj E.A)
          rw [comp_id, ← assoc, hδ, assoc, ← K.map_comp, hb_nat g] }
    have hβ_coalg : lhsNat = rhsNat := by
      refine P.leftKanExtension_hom_ext P _ _ ?_
      ext U
      change (P.leftKanExtensionUnit P).app U ≫ b (P.obj U) ≫ ea =
        (P.leftKanExtensionUnit P).app U ≫ P.densityComul.app (P.obj U) ≫ K.map (b (P.obj U))
      have hαh : (P.leftKanExtensionUnit P).app U ≫ K.map (a U) = a U ≫ ea := (α.app U).h
      rw [← assoc, hb_fac U, ← hαh, ← hb_fac U, K.map_comp,
        ← leftKanExtensionUnit_app_densityComul_app_assoc]
    { app := fun M ↦
        { f := M.a ≫ bC M.A
          h := by
            have hX : bC M.A ≫ E.a = P.densityComonad.δ.app M.A ≫ P.densityComonad.map (bC M.A) :=
              NatTrans.congr_app hβ_coalg M.A
            change M.a ≫ P.densityComonad.map (M.a ≫ bC M.A) = (M.a ≫ bC M.A) ≫ E.a
            rw [assoc, hX, ← assoc M.a, M.coassoc, assoc, ← P.densityComonad.map_comp] }
      naturality := fun M₁ M₂ k ↦ Comonad.Coalgebra.Hom.ext (by
        change k.f ≫ M₂.a ≫ bC M₂.A = (M₁.a ≫ bC M₁.A) ≫ 𝟙 E.A
        rw [comp_id, ← assoc, ← k.h, assoc, hbC_nat k.f]) }
  left_inv γ := by
    ext M
    dsimp only
    let β' : P.leftKanExtension P ⟶ (Functor.const S).obj E.A :=
      { app := fun X ↦ (γ.app (P.densityComonad.cofree.obj X)).f
        naturality := fun X Y g ↦ congr($(γ.naturality (P.densityComonad.cofree.map g)).f) }
    let uM : M ⟶ P.densityComonad.cofree.obj M.A := { f := M.a, h := M.coassoc.symm }
    have huM : M.a ≫ (γ.app (P.densityComonad.cofree.obj M.A)).f = (γ.app M).f :=
      congr($((γ.naturality uM).trans (comp_id _)).f)
    refine (congrArg (fun τ : P.leftKanExtension P ⟶ (Functor.const S).obj E.A ↦
      M.a ≫ (τ.app M.A : P.densityComonad.obj M.A ⟶ E.A))
      (P.leftKanExtension_hom_ext P _ β' ?_)).trans huM
    ext U
    dsimp only [NatTrans.comp_app, whiskerLeft_app]
    rw [descOfIsLeftKanExtension_fac_app]
    let u : P.densityLift.obj U ⟶ P.densityComonad.cofree.obj (P.obj U) :=
      { f := (P.leftKanExtensionUnit P).app U
        h := (leftKanExtensionUnit_app_densityComul_app P U).symm }
    have hu : (P.leftKanExtensionUnit P).app U ≫ (γ.app (P.densityComonad.cofree.obj (P.obj U))).f =
        (γ.app (P.densityLift.obj U)).f :=
      congr($((γ.naturality u).trans (comp_id _)).f)
    exact hu.symm
  right_inv α := by
    ext U
    dsimp [densityLift]
    exact descOfIsLeftKanExtension_fac_app (P.leftKanExtension P) (P.leftKanExtensionUnit P)
      ((Functor.const S).obj E.A) _ U

/-- Component evaluation of `identityCoconeEquivDensityLiftCocone`. -/
theorem identityCoconeEquivDensityLiftCocone_apply_app (P : B ⥤ S) [P.HasLeftKanExtension P]
    (E : P.densityComonad.Coalgebra)
    (γ : 𝟭 P.densityComonad.Coalgebra ⟶ (Functor.const P.densityComonad.Coalgebra).obj E)
    (U : B) :
    (P.identityCoconeEquivDensityLiftCocone E γ).app U = γ.app (P.densityLift.obj U) := by
  simp [identityCoconeEquivDensityLiftCocone]

/-- Canonical cocone on `P.densityLift` with vertex `⊤_ P.densityComonad.Coalgebra`. -/
@[simps]
noncomputable def densityLiftTerminalCocone (P : B ⥤ S) [P.HasLeftKanExtension P]
    [HasTerminal P.densityComonad.Coalgebra] : Cocone P.densityLift where
  pt := ⊤_ P.densityComonad.Coalgebra
  ι :=
    { app := fun U ↦ terminal.from (P.densityLift.obj U)
      naturality := fun _ _ _ ↦ terminal.hom_ext _ _ }

/-- `densityLiftTerminalCocone P` is a colimit cocone in `P.densityComonad.Coalgebra`. -/
noncomputable def isColimitDensityLiftTerminalCocone (P : B ⥤ S) [P.HasLeftKanExtension P]
    [HasTerminal P.densityComonad.Coalgebra] :
    IsColimit (densityLiftTerminalCocone P) where
  desc s := ((P.identityCoconeEquivDensityLiftCocone s.pt).symm s.ι).app
    (⊤_ P.densityComonad.Coalgebra)
  fac s U := by
    let γ := (P.identityCoconeEquivDensityLiftCocone s.pt).symm s.ι
    have hnat := γ.naturality (terminal.from (P.densityLift.obj U))
    dsimp [densityLiftTerminalCocone] at hnat ⊢
    rw [comp_id] at hnat
    have happ := NatTrans.congr_app
      ((P.identityCoconeEquivDensityLiftCocone s.pt).apply_symm_apply s.ι) U
    rw [identityCoconeEquivDensityLiftCocone_apply_app] at happ
    exact hnat.trans happ
  uniq s m hm := by
    dsimp [densityLiftTerminalCocone] at m hm ⊢
    let γm : 𝟭 P.densityComonad.Coalgebra ⟶ (Functor.const _).obj s.pt :=
      { app := fun M ↦ terminal.from M ≫ m
        naturality := fun M₁ M₂ k ↦ by
          dsimp
          rw [comp_id, ← assoc, terminal.hom_ext (k ≫ terminal.from M₂) (terminal.from M₁)] }
    have hγm : P.identityCoconeEquivDensityLiftCocone s.pt γm = s.ι :=
      NatTrans.ext (funext fun U ↦
        (P.identityCoconeEquivDensityLiftCocone_apply_app s.pt γm U).trans (hm U))
    have heq := NatTrans.congr_app
      ((P.identityCoconeEquivDensityLiftCocone s.pt).injective
        (hγm.trans ((P.identityCoconeEquivDensityLiftCocone s.pt).apply_symm_apply s.ι).symm))
      (⊤_ P.densityComonad.Coalgebra)
    dsimp [γm] at heq
    rwa [terminal.hom_ext (terminal.from (⊤_ P.densityComonad.Coalgebra)) (𝟙 _), id_comp] at heq

/-- Let `P : B ⥤ S` have density comonad `P.densityComonad`. Then `P.densityComonad.Coalgebra` has
a terminal object if and only if `P` has a colimit in `S` (requiring neither pointwiseness of the
density comonad nor existence of a terminal object in `S`). -/
theorem hasTerminal_densityCoalgebra_iff_hasColimit (P : B ⥤ S) [P.HasLeftKanExtension P] :
    HasTerminal P.densityComonad.Coalgebra ↔ HasColimit P := by
  constructor
  · intro _
    exact ⟨⟨P.densityComonad.forget.mapCocone (densityLiftTerminalCocone P),
      isColimitOfPreserves P.densityComonad.forget (isColimitDensityLiftTerminalCocone P)⟩⟩
  · intro _
    have : HasColimit (P.densityLift ⋙ P.densityComonad.forget) :=
      inferInstanceAs (HasColimit P)
    have hLift : HasColimit P.densityLift :=
      Comonad.hasColimit_of_comp_forget_hasColimit P.densityLift
    let T : P.densityComonad.Coalgebra := colimit P.densityLift
    let ιLift : P.densityLift ⟶ (Functor.const B).obj T := (colimit.cocone P.densityLift).ι
    let γT := (P.identityCoconeEquivDensityLiftCocone T).symm ιLift
    have hT : IsTerminal T := IsTerminal.ofUniqueHom (fun M ↦ γT.app M) fun M m ↦ by
      have hid : γT.app T = 𝟙 T := by
        apply colimit.hom_ext
        intro U
        have happ := NatTrans.congr_app
          ((P.identityCoconeEquivDensityLiftCocone T).apply_symm_apply ιLift) U
        rw [identityCoconeEquivDensityLiftCocone_apply_app] at happ
        dsimp [ιLift] at happ
        have hnat := γT.naturality (colimit.ι P.densityLift U)
        dsimp at hnat
        rw [comp_id, happ] at hnat
        exact hnat.trans (comp_id _).symm
      have hnat := γT.naturality m
      dsimp at hnat
      rwa [comp_id, hid, comp_id] at hnat
    exact hT.hasTerminal

/-- When `P : B ⥤ S` has a density comonad and a colimit, the carrier of the terminal
`P.densityComonad`-coalgebra is canonically isomorphic to `colimit P`. -/
noncomputable def densityTerminalCoalgebraIsoColimit (P : B ⥤ S) [P.HasLeftKanExtension P]
    [HasColimit P] :
    have : HasTerminal P.densityComonad.Coalgebra :=
      P.hasTerminal_densityCoalgebra_iff_hasColimit.2 inferInstance
    (⊤_ P.densityComonad.Coalgebra).A ≅ colimit P := by
  have : HasTerminal P.densityComonad.Coalgebra :=
    P.hasTerminal_densityCoalgebra_iff_hasColimit.2 inferInstance
  exact (isColimitOfPreserves P.densityComonad.forget
    (isColimitDensityLiftTerminalCocone P)).coconePointUniqueUpToIso (colimit.isColimit P)

end DubucUniversalLift

end Functor

end CategoryTheory
