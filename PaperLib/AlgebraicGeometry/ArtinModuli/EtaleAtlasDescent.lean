module

public import PaperLib.AlgebraicGeometry.ArtinModuli.SliceAlgebra
public import PaperLib.AlgebraicGeometry.ArtinModuli.UnramifiedInertia

import TauCeti.AlgebraicGeometry.Morphisms.StalkMap

/-!
# Étale-Atlas Descent and Groupoid Saturation for Algebraic Stacks

This module supplies the stack-theoretic and algebraic-space plumbing for Artin's Deligne–Mumford
characterization theorem:

1. **Functoriality of 2-fiber product presheaves**: swap isomorphism (`twoFiberSwapIso`), diagonal
   section (`twoFiberDiag`), isomorphism on the second factor (`twoFiberMapSndIso`), projection
   compatibility with `twoFiberPresheafIsoTotalHom`, and base change of étale atlases on the first
   or second factor (`pullbackTwoFiberAtlas`, `pullbackTwoFiberAtlasSnd`).
2. **Symmetric smooth unramified atlas (`exists_symmetric_smooth_unramified_atlas`)**: given a
   smooth stack atlas `u : U ⟶ 𝒳` of a groupoid stack with unramified diagonal, constructs an étale
   atlas `a₁ : h_{W₁} ⟶ U ×_𝒳 U` with both projections `s₁, t₁ : W₁ ⟶ U` smooth surjective,
   `prod.lift s₁ t₁ : W₁ ⟶ U ⨯ U` locally of finite type and formally unramified, and every point
   `u₀ ∈ U` lifted to a diagonal point `w₀ ∈ W₁` with `s₁ w₀ = u₀ = t₁ w₀`.
3. **Groupoid-symmetry saturation (`etale_snd_of_open_etale_cover`)**: given an étale atlas
   `a₁ : h_{W₁} ⟶ U ×_𝒳 U` with smooth second projection `t₁ : W₁ ⟶ U` and a locally finitely
   presented morphism `i_V : V ⟶ U`, if an open subscheme `W_et ⊆ V ×_U W₁` surjects onto `V` and
   has étale projection `W_et ⟶ U`, then `V ×_U W₁ ⟶ U` is globally étale everywhere.

## Main declarations

- `TauCeti.AlgebraicGeometry.twoFiberPresheafIsoTotalHom_hom_comp_totalHomProj_fst`,
  `TauCeti.AlgebraicGeometry.twoFiberPresheafIsoTotalHom_hom_comp_totalHomProj_snd`,
  `TauCeti.AlgebraicGeometry.preimage_comp_twoFiberPresheafIsoTotalHom_hom_totalHomProj`:
  projection compatibility of `twoFiberPresheafIsoTotalHom` with `U ⨯ V`.
- `TauCeti.AlgebraicGeometry.twoFiberSwapIso`: symmetry isomorphism `U ×_𝒳 V ≅ V ×_𝒳 U` swapping
  the two projections and inverting the coherence isomorphism.
- `TauCeti.AlgebraicGeometry.twoFiberDiag`: diagonal section `h_U ⟶ U ×_𝒳 U` splitting both
  projections.
- `TauCeti.AlgebraicGeometry.twoFiberMapSndIso`: isomorphism `U ×_𝒳 V₁ ≅ U ×_𝒳 V₂` induced by an
  isomorphism `e : v₁ ≅ v₂` in `𝒳(V)`.
- `TauCeti.AlgebraicGeometry.twoFiberPullbackFst`,
  `TauCeti.AlgebraicGeometry.isPullback_twoFiberPullbackFst`: canonical morphism
  `S ×_𝒳 V ⟶ U ×_𝒳 V` induced by `i : S ⟶ U` and its Cartesian square over `yoneda.map i`.
- `TauCeti.AlgebraicGeometry.pullbackTwoFiberAtlas`,
  `TauCeti.AlgebraicGeometry.isPullback_pullbackTwoFiberAtlas`,
  `TauCeti.AlgebraicGeometry.etaleAtlas_pullbackTwoFiberAtlas`: base change of a scheme morphism
  (and étale atlas) `a : h_W ⟶ U ×_𝒳 V` along `i : S ⟶ U` on the first factor.
- `TauCeti.AlgebraicGeometry.pullbackTwoFiberAtlasSnd`,
  `TauCeti.AlgebraicGeometry.etaleAtlas_pullbackTwoFiberAtlasSnd`: base change of a scheme morphism
  (and étale atlas) `a : h_W ⟶ U ×_𝒳 V` along `j : T ⟶ V` on the second factor.
- `TauCeti.AlgebraicGeometry.exists_symmetric_smooth_unramified_atlas`: existence of a symmetric
  smooth surjective étale atlas on `U ×_𝒳 U` with unramified product map and diagonal lifts.
- `TauCeti.AlgebraicGeometry.etale_snd_of_open_etale_cover`: groupoid-symmetry saturation of
  étaleness from an open cover of `V` inside `V ×_U W₁` to all of `V ×_U W₁`.
-/

@[expose] public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open PaperLib.AlgebraicGeometry.Stack
open PaperLib.CategoryTheory.Pseudofunctor (IsInGroupoids)
open scoped PaperLib.CategoryTheory.Pseudofunctor

universe u

attribute [local instance] uliftCategory

/-! ### 1. Coherence and Functoriality of `twoFiberPresheaf` -/

private lemma pullHom_eqToHom_eq {𝒳 : SchPseudofunctor.{u}} {A B C : Scheme.{u}}
    {M : 𝒳.obj (.mk (op C))} {g₁ g₂ : B ⟶ C} (h : g₁ = g₂) (f : A ⟶ B) :
    eqToHom (by rw [h]) =
      pullHom (eqToHom (by rw [h]) :
        (𝒳.map g₁.op.toLoc).toFunctor.obj M ⟶ (𝒳.map g₂.op.toLoc).toFunctor.obj M)
        f (f ≫ g₁) (f ≫ g₂) := by
  subst h
  rw [eqToHom_refl, eqToHom_refl]
  exact (pullHom_id_hom (𝒳 := 𝒳) (M := M) f (f ≫ g₁) rfl).symm

private lemma mapComp'_hom_eq_of_eq' {𝒳 : SchPseudofunctor.{u}} {X Y Z : Scheme.{u}}
    (M : 𝒳.obj (.mk (op X))) (f : Y ⟶ X) (g : Z ⟶ Y) {gf gf' : Z ⟶ X}
    (h : gf = gf') (hgf : g ≫ f = gf) :
    (𝒳.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc (by rw [← hgf]; rfl)).hom.toNatTrans.app M =
      eqToHom (by rw [h]) ≫
        (𝒳.mapComp' f.op.toLoc g.op.toLoc gf'.op.toLoc
          (by rw [← h, ← hgf]; rfl)).hom.toNatTrans.app M := by
  subst h; simp

private lemma mapComp'_inv_eq_of_eq' {𝒳 : SchPseudofunctor.{u}} {X Y Z : Scheme.{u}}
    (M : 𝒳.obj (.mk (op X))) (f : Y ⟶ X) (g : Z ⟶ Y) {gf gf' : Z ⟶ X}
    (h : gf = gf') (hgf : g ≫ f = gf) :
    (𝒳.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc (by rw [← hgf]; rfl)).inv.toNatTrans.app M =
      (𝒳.mapComp' f.op.toLoc g.op.toLoc gf'.op.toLoc
        (by rw [← h, ← hgf]; rfl)).inv.toNatTrans.app M ≫ eqToHom (by rw [h]) := by
  subst h; simp

/-- Compatibility of `twoFiberPresheafIsoTotalHom` with the first projection `U ⨯ V ⟶ U`. -/
theorem twoFiberPresheafIsoTotalHom_hom_comp_totalHomProj_fst (𝒳 : SchPseudofunctor.{u})
    [IsInGroupoids 𝒳] {U V : Scheme.{u}}
    (u : 𝒳.obj (.mk (op U))) (v : 𝒳.obj (.mk (op V))) :
    (twoFiberPresheafIsoTotalHom 𝒳 u v).hom ≫
        totalHomProj 𝒳
          ((𝒳.map Limits.prod.fst.op.toLoc).toFunctor.obj u)
          ((𝒳.map Limits.prod.snd.op.toLoc).toFunctor.obj v) ≫
        yoneda.map Limits.prod.fst =
      twoFiberFst 𝒳 u v := by
  ext T x
  exact prod.lift_fst x.fst x.snd

/-- Compatibility of `twoFiberPresheafIsoTotalHom` with the second projection `U ⨯ V ⟶ V`. -/
theorem twoFiberPresheafIsoTotalHom_hom_comp_totalHomProj_snd (𝒳 : SchPseudofunctor.{u})
    [IsInGroupoids 𝒳] {U V : Scheme.{u}}
    (u : 𝒳.obj (.mk (op U))) (v : 𝒳.obj (.mk (op V))) :
    (twoFiberPresheafIsoTotalHom 𝒳 u v).hom ≫
        totalHomProj 𝒳
          ((𝒳.map Limits.prod.fst.op.toLoc).toFunctor.obj u)
          ((𝒳.map Limits.prod.snd.op.toLoc).toFunctor.obj v) ≫
        yoneda.map Limits.prod.snd =
      twoFiberSnd 𝒳 u v := by
  ext T x
  exact prod.lift_snd x.fst x.snd

/-- For `a : h_W ⟶ U ×_𝒳 V`, the induced scheme morphism `W ⟶ U ⨯ V` via
`twoFiberPresheafIsoTotalHom` is `prod.lift s t` of its two projections. -/
theorem preimage_comp_twoFiberPresheafIsoTotalHom_hom_totalHomProj (𝒳 : SchPseudofunctor.{u})
    [IsInGroupoids 𝒳] {U V W : Scheme.{u}}
    {u : 𝒳.obj (.mk (op U))} {v : 𝒳.obj (.mk (op V))}
    (a : yoneda.obj W ⟶ twoFiberPresheaf 𝒳 u v) :
    yoneda.preimage (a ≫ (twoFiberPresheafIsoTotalHom 𝒳 u v).hom ≫
        totalHomProj 𝒳
          ((𝒳.map Limits.prod.fst.op.toLoc).toFunctor.obj u)
          ((𝒳.map Limits.prod.snd.op.toLoc).toFunctor.obj v)) =
      prod.lift (yoneda.preimage (a ≫ twoFiberFst 𝒳 u v))
        (yoneda.preimage (a ≫ twoFiberSnd 𝒳 u v)) := by
  apply prod.hom_ext
  · rw [prod.lift_fst]
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_preimage, yoneda.map_preimage, Category.assoc, Category.assoc,
      twoFiberPresheafIsoTotalHom_hom_comp_totalHomProj_fst]
  · rw [prod.lift_snd]
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_preimage, yoneda.map_preimage, Category.assoc, Category.assoc,
      twoFiberPresheafIsoTotalHom_hom_comp_totalHomProj_snd]

/-- Symmetry isomorphism `U ×_𝒳 V ≅ V ×_𝒳 U` swapping the two projections and inverting the
coherence isomorphism. -/
def twoFiberSwapIso (𝒳 : SchPseudofunctor.{u}) {U V : Scheme.{u}}
    (u : 𝒳.obj (.mk (op U))) (v : 𝒳.obj (.mk (op V))) :
    twoFiberPresheaf 𝒳 u v ≅ twoFiberPresheaf 𝒳 v u where
  hom :=
    { app _ := ↾fun x ↦ ⟨x.snd, x.fst, x.iso.symm⟩
      naturality {_ _} f := by
        ext x
        change TwoFiberPoint 𝒳 u v _ at x
        refine TwoFiberPoint.ext rfl rfl ?_
        change pullHom x.iso.inv f.unop (f.unop ≫ x.snd) (f.unop ≫ x.fst) =
          eqToHom rfl ≫ pullHom x.iso.inv f.unop (f.unop ≫ x.snd) (f.unop ≫ x.fst) ≫ eqToHom rfl
        rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] }
  inv :=
    { app _ := ↾fun x ↦ ⟨x.snd, x.fst, x.iso.symm⟩
      naturality {_ _} f := by
        ext x
        change TwoFiberPoint 𝒳 v u _ at x
        refine TwoFiberPoint.ext rfl rfl ?_
        change pullHom x.iso.inv f.unop (f.unop ≫ x.snd) (f.unop ≫ x.fst) =
          eqToHom rfl ≫ pullHom x.iso.inv f.unop (f.unop ≫ x.snd) (f.unop ≫ x.fst) ≫ eqToHom rfl
        rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] }
  hom_inv_id := by ext T x; rfl
  inv_hom_id := by ext T x; rfl

/-- The symmetry isomorphism `twoFiberSwapIso` intertwines the first projection on `V ×_𝒳 U` with
the second projection on `U ×_𝒳 V`. -/
@[reassoc (attr := simp, grind =)]
theorem twoFiberSwapIso_hom_comp_twoFiberFst (𝒳 : SchPseudofunctor.{u}) {U V : Scheme.{u}}
    (u : 𝒳.obj (.mk (op U))) (v : 𝒳.obj (.mk (op V))) :
    (twoFiberSwapIso 𝒳 u v).hom ≫ twoFiberFst 𝒳 v u = twoFiberSnd 𝒳 u v := by
  ext T x; rfl

/-- The symmetry isomorphism `twoFiberSwapIso` intertwines the second projection on `V ×_𝒳 U` with
the first projection on `U ×_𝒳 V`. -/
@[reassoc (attr := simp, grind =)]
theorem twoFiberSwapIso_hom_comp_twoFiberSnd (𝒳 : SchPseudofunctor.{u}) {U V : Scheme.{u}}
    (u : 𝒳.obj (.mk (op U))) (v : 𝒳.obj (.mk (op V))) :
    (twoFiberSwapIso 𝒳 u v).hom ≫ twoFiberSnd 𝒳 v u = twoFiberFst 𝒳 u v := by
  ext T x; rfl

/-- Diagonal section `h_U ⟶ U ×_𝒳 U` sending `f : T ⟶ U` to `(f, f, Iso.refl _)`. -/
def twoFiberDiag (𝒳 : SchPseudofunctor.{u}) {U : Scheme.{u}}
    (u : 𝒳.obj (.mk (op U))) : yoneda.obj U ⟶ twoFiberPresheaf 𝒳 u u where
  app T := ↾fun (f : unop T ⟶ U) ↦
    (⟨f, f, Iso.refl ((𝒳.map f.op.toLoc).toFunctor.obj u)⟩ : (twoFiberPresheaf 𝒳 u u).obj T)
  naturality {_ _} f := by
    ext g
    refine TwoFiberPoint.ext rfl rfl ?_
    change 𝟙 _ = 𝟙 _ ≫ pullHom (𝟙 _) f.unop (f.unop ≫ g) (f.unop ≫ g) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact (pullHom_id_hom f.unop (f.unop ≫ g) rfl).symm

/-- Composing the diagonal section `twoFiberDiag` with the first projection yields the identity on
`yoneda.obj U`. -/
@[reassoc (attr := simp, grind =)]
theorem twoFiberDiag_comp_twoFiberFst (𝒳 : SchPseudofunctor.{u}) {U : Scheme.{u}}
    (u : 𝒳.obj (.mk (op U))) :
    twoFiberDiag 𝒳 u ≫ twoFiberFst 𝒳 u u = 𝟙 (yoneda.obj U) := by
  ext T f; rfl

/-- Composing the diagonal section `twoFiberDiag` with the second projection yields the identity on
`yoneda.obj U`. -/
@[reassoc (attr := simp, grind =)]
theorem twoFiberDiag_comp_twoFiberSnd (𝒳 : SchPseudofunctor.{u}) {U : Scheme.{u}}
    (u : 𝒳.obj (.mk (op U))) :
    twoFiberDiag 𝒳 u ≫ twoFiberSnd 𝒳 u u = 𝟙 (yoneda.obj U) := by
  ext T f; rfl

/-- An isomorphism `e : v₁ ≅ v₂` in `𝒳(V)` induces an isomorphism
`twoFiberPresheaf 𝒳 u v₁ ≅ twoFiberPresheaf 𝒳 u v₂` compatible with both projections. -/
def twoFiberMapSndIso (𝒳 : SchPseudofunctor.{u}) {U V : Scheme.{u}}
    (u : 𝒳.obj (.mk (op U))) {v₁ v₂ : 𝒳.obj (.mk (op V))} (e : v₁ ≅ v₂) :
    twoFiberPresheaf 𝒳 u v₁ ≅ twoFiberPresheaf 𝒳 u v₂ where
  hom :=
    { app _ := ↾fun x ↦ ⟨x.fst, x.snd, x.iso ≪≫ (𝒳.map x.snd.op.toLoc).toFunctor.mapIso e⟩
      naturality {_ _} f := by
        ext x
        change TwoFiberPoint 𝒳 u v₁ _ at x
        refine TwoFiberPoint.ext rfl rfl ?_
        change pullHom x.iso.hom f.unop (f.unop ≫ x.fst) (f.unop ≫ x.snd) ≫
            (𝒳.map (f.unop ≫ x.snd).op.toLoc).toFunctor.map e.hom =
          eqToHom rfl ≫
            pullHom (x.iso.hom ≫ (𝒳.map x.snd.op.toLoc).toFunctor.map e.hom) f.unop
              (f.unop ≫ x.fst) (f.unop ≫ x.snd) ≫ eqToHom rfl
        rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id,
          pullHom_comp x.iso.hom ((𝒳.map x.snd.op.toLoc).toFunctor.map e.hom)
            f.unop (f.unop ≫ x.fst) (f.unop ≫ x.snd) (f.unop ≫ x.snd)]
        congr 1
        dsimp only [pullHom]
        have hnat := (𝒳.mapComp' x.snd.op.toLoc f.unop.op.toLoc
          (f.unop ≫ x.snd).op.toLoc rfl).inv.toNatTrans.naturality e.hom
        change _ = (𝒳.mapComp' x.snd.op.toLoc f.unop.op.toLoc
            (f.unop ≫ x.snd).op.toLoc rfl).hom.toNatTrans.app v₁ ≫
          ((𝒳.map x.snd.op.toLoc ≫ 𝒳.map f.unop.op.toLoc).toFunctor.map e.hom ≫ _)
        rw [hnat, ← Category.assoc]
        simp }
  inv :=
    { app _ := ↾fun x ↦ ⟨x.fst, x.snd, x.iso ≪≫ (𝒳.map x.snd.op.toLoc).toFunctor.mapIso e.symm⟩
      naturality {_ _} f := by
        ext x
        change TwoFiberPoint 𝒳 u v₂ _ at x
        refine TwoFiberPoint.ext rfl rfl ?_
        change pullHom x.iso.hom f.unop (f.unop ≫ x.fst) (f.unop ≫ x.snd) ≫
            (𝒳.map (f.unop ≫ x.snd).op.toLoc).toFunctor.map e.inv =
          eqToHom rfl ≫
            pullHom (x.iso.hom ≫ (𝒳.map x.snd.op.toLoc).toFunctor.map e.inv) f.unop
              (f.unop ≫ x.fst) (f.unop ≫ x.snd) ≫ eqToHom rfl
        rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id,
          pullHom_comp x.iso.hom ((𝒳.map x.snd.op.toLoc).toFunctor.map e.inv)
            f.unop (f.unop ≫ x.fst) (f.unop ≫ x.snd) (f.unop ≫ x.snd)]
        congr 1
        dsimp only [pullHom]
        have hnat := (𝒳.mapComp' x.snd.op.toLoc f.unop.op.toLoc
          (f.unop ≫ x.snd).op.toLoc rfl).inv.toNatTrans.naturality e.inv
        change _ = (𝒳.mapComp' x.snd.op.toLoc f.unop.op.toLoc
            (f.unop ≫ x.snd).op.toLoc rfl).hom.toNatTrans.app v₂ ≫
          ((𝒳.map x.snd.op.toLoc ≫ 𝒳.map f.unop.op.toLoc).toFunctor.map e.inv ≫ _)
        rw [hnat, ← Category.assoc]
        simp }
  hom_inv_id := by
    ext T x
    change TwoFiberPoint 𝒳 u v₁ _ at x
    refine TwoFiberPoint.ext rfl rfl ?_
    change (x.iso.hom ≫ (𝒳.map x.snd.op.toLoc).toFunctor.map e.hom) ≫
      (𝒳.map x.snd.op.toLoc).toFunctor.map e.inv = eqToHom rfl ≫ x.iso.hom ≫ eqToHom rfl
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    simp [← Functor.map_comp]
  inv_hom_id := by
    ext T x
    change TwoFiberPoint 𝒳 u v₂ _ at x
    refine TwoFiberPoint.ext rfl rfl ?_
    change (x.iso.hom ≫ (𝒳.map x.snd.op.toLoc).toFunctor.map e.inv) ≫
      (𝒳.map x.snd.op.toLoc).toFunctor.map e.hom = eqToHom rfl ≫ x.iso.hom ≫ eqToHom rfl
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    simp [← Functor.map_comp]

/-- The isomorphism `twoFiberMapSndIso` commutes with the first projection to `yoneda.obj U`. -/
@[reassoc (attr := simp, grind =)]
theorem twoFiberMapSndIso_hom_comp_twoFiberFst (𝒳 : SchPseudofunctor.{u}) {U V : Scheme.{u}}
    (u : 𝒳.obj (.mk (op U))) {v₁ v₂ : 𝒳.obj (.mk (op V))} (e : v₁ ≅ v₂) :
    (twoFiberMapSndIso 𝒳 u e).hom ≫ twoFiberFst 𝒳 u v₂ = twoFiberFst 𝒳 u v₁ := by
  ext T x; rfl

/-- The isomorphism `twoFiberMapSndIso` commutes with the second projection to `yoneda.obj V`. -/
@[reassoc (attr := simp, grind =)]
theorem twoFiberMapSndIso_hom_comp_twoFiberSnd (𝒳 : SchPseudofunctor.{u}) {U V : Scheme.{u}}
    (u : 𝒳.obj (.mk (op U))) {v₁ v₂ : 𝒳.obj (.mk (op V))} (e : v₁ ≅ v₂) :
    (twoFiberMapSndIso 𝒳 u e).hom ≫ twoFiberSnd 𝒳 u v₂ = twoFiberSnd 𝒳 u v₁ := by
  ext T x; rfl

/-- Canonical morphism `S ×_𝒳 V ⟶ U ×_𝒳 V` induced by `i : S ⟶ U` on the first factor. -/
noncomputable def twoFiberPullbackFst (𝒳 : SchPseudofunctor.{u}) {S U V : Scheme.{u}}
    (i : S ⟶ U) (u : 𝒳.obj (.mk (op U))) (v : 𝒳.obj (.mk (op V))) :
    twoFiberPresheaf 𝒳 ((𝒳.map i.op.toLoc).toFunctor.obj u) v ⟶ twoFiberPresheaf 𝒳 u v where
  app _ := ↾fun x ↦
    let e := (Cat.Hom.toNatIso (𝒳.mapComp' i.op.toLoc x.fst.op.toLoc
      (x.fst ≫ i).op.toLoc rfl)).app u
    ⟨x.fst ≫ i, x.snd, e ≪≫ x.iso⟩
  naturality {_ _} f := by
    ext x
    change TwoFiberPoint 𝒳 ((𝒳.map i.op.toLoc).toFunctor.obj u) v _ at x
    refine TwoFiberPoint.ext (Category.assoc f.unop x.fst i) rfl ?_
    change (𝒳.mapComp' i.op.toLoc (f.unop ≫ x.fst).op.toLoc
          ((f.unop ≫ x.fst) ≫ i).op.toLoc rfl).hom.toNatTrans.app u ≫
        pullHom x.iso.hom f.unop (f.unop ≫ x.fst) (f.unop ≫ x.snd) =
      eqToHom _ ≫
        pullHom ((𝒳.mapComp' i.op.toLoc x.fst.op.toLoc
            (x.fst ≫ i).op.toLoc rfl).hom.toNatTrans.app u ≫ x.iso.hom)
          f.unop (f.unop ≫ x.fst ≫ i) (f.unop ≫ x.snd) ≫ eqToHom rfl
    rw [mapComp'_hom_eq_of_eq' u i (f.unop ≫ x.fst) (Category.assoc f.unop x.fst i) rfl]
    dsimp only [pullHom]
    simp only [Category.assoc, Functor.map_comp, eqToHom_refl, Category.comp_id]
    rw [𝒳.mapComp'₀₂₃_hom_comp_mapComp'_hom_whiskerRight_app_assoc
      i.op.toLoc x.fst.op.toLoc f.unop.op.toLoc (x.fst ≫ i).op.toLoc
      (f.unop ≫ x.fst).op.toLoc (f.unop ≫ x.fst ≫ i).op.toLoc rfl rfl
      (by simp only [← Quiver.Hom.comp_toLoc, ← op_comp])]

/-- Composing `twoFiberPullbackFst 𝒳 i u v` with the first projection agrees with `yoneda.map i` on
the first projection of `S ×_𝒳 V`. -/
@[reassoc (attr := simp, grind =)]
theorem twoFiberPullbackFst_comp_twoFiberFst (𝒳 : SchPseudofunctor.{u}) {S U V : Scheme.{u}}
    (i : S ⟶ U) (u : 𝒳.obj (.mk (op U))) (v : 𝒳.obj (.mk (op V))) :
    twoFiberPullbackFst 𝒳 i u v ≫ twoFiberFst 𝒳 u v =
      twoFiberFst 𝒳 ((𝒳.map i.op.toLoc).toFunctor.obj u) v ≫ yoneda.map i := by
  ext T x; rfl

/-- Composing `twoFiberPullbackFst 𝒳 i u v` with the second projection recovers the second
projection of `S ×_𝒳 V`. -/
@[reassoc (attr := simp, grind =)]
theorem twoFiberPullbackFst_comp_twoFiberSnd (𝒳 : SchPseudofunctor.{u}) {S U V : Scheme.{u}}
    (i : S ⟶ U) (u : 𝒳.obj (.mk (op U))) (v : 𝒳.obj (.mk (op V))) :
    twoFiberPullbackFst 𝒳 i u v ≫ twoFiberSnd 𝒳 u v =
      twoFiberSnd 𝒳 ((𝒳.map i.op.toLoc).toFunctor.obj u) v := by
  ext T x; rfl

private noncomputable def twoFiberPullbackFstLift (𝒳 : SchPseudofunctor.{u}) {S U V : Scheme.{u}}
    (i : S ⟶ U) (u : 𝒳.obj (.mk (op U))) (v : 𝒳.obj (.mk (op V)))
    (s : PullbackCone (twoFiberFst 𝒳 u v) (yoneda.map i)) :
    s.pt ⟶ twoFiberPresheaf 𝒳 ((𝒳.map i.op.toLoc).toFunctor.obj u) v where
  app T := ↾fun y ↦
    let x : TwoFiberPoint 𝒳 u v T.unop := s.fst.app T y
    let fS : T.unop ⟶ S := s.snd.app T y
    have hfst : x.fst = fS ≫ i :=
      congrArg (fun η : s.pt ⟶ yoneda.obj U ↦ η.app T y) s.condition
    let e := (Cat.Hom.toNatIso (𝒳.mapComp' i.op.toLoc fS.op.toLoc x.fst.op.toLoc
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hfst]))).app u
    ⟨fS, x.snd, e.symm ≪≫ x.iso⟩
  naturality {T₁ T₂} g := by
    ext y
    let x : TwoFiberPoint 𝒳 u v T₁.unop := s.fst.app T₁ y
    let fS : T₁.unop ⟶ S := s.snd.app T₁ y
    let x' : TwoFiberPoint 𝒳 u v T₂.unop := s.fst.app T₂ (s.pt.map g y)
    let fS' : T₂.unop ⟶ S := s.snd.app T₂ (s.pt.map g y)
    have hfx : x' = (twoFiberPresheaf 𝒳 u v).map g x :=
      congrArg (fun h ↦ h y) (s.fst.naturality g)
    have hff : fS' = g.unop ≫ fS :=
      congrArg (fun h ↦ h y) (s.snd.naturality g)
    have hx_fst : x'.fst = g.unop ≫ x.fst := by rw [hfx]; rfl
    have hx_snd : x'.snd = g.unop ≫ x.snd := by rw [hfx]; rfl
    refine TwoFiberPoint.ext hff hx_snd ?_
    have hcond₁ : x.fst = fS ≫ i :=
      congrArg (fun η : s.pt ⟶ yoneda.obj U ↦ η.app T₁ y) s.condition
    have hcond₂ : x'.fst = fS' ≫ i :=
      congrArg (fun η : s.pt ⟶ yoneda.obj U ↦ η.app T₂ (s.pt.map g y)) s.condition
    have hx_iso : x'.iso.hom =
        eqToHom (by rw [hx_fst]) ≫
          pullHom x.iso.hom g.unop (g.unop ≫ x.fst) (g.unop ≫ x.snd) ≫
          eqToHom (by rw [hx_snd]) := by
      have aux : ∀ (p : TwoFiberPoint 𝒳 u v T₂.unop)
          (hp : p = (twoFiberPresheaf 𝒳 u v).map g x),
          p.iso.hom =
            eqToHom (by rw [hp]; rfl) ≫
              pullHom x.iso.hom g.unop (g.unop ≫ x.fst) (g.unop ≫ x.snd) ≫
              eqToHom (by rw [hp]; rfl) := by
        rintro _ rfl
        change pullHom x.iso.hom g.unop (g.unop ≫ x.fst) (g.unop ≫ x.snd) =
          eqToHom rfl ≫ pullHom x.iso.hom g.unop (g.unop ≫ x.fst) (g.unop ≫ x.snd) ≫
            eqToHom rfl
        rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      exact aux x' hfx
    change (𝒳.mapComp' i.op.toLoc fS'.op.toLoc x'.fst.op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hcond₂])).inv.toNatTrans.app u ≫
        x'.iso.hom =
      eqToHom (by rw [hff]; rfl) ≫
        pullHom ((𝒳.mapComp' i.op.toLoc fS.op.toLoc x.fst.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hcond₁])).inv.toNatTrans.app u ≫
          x.iso.hom) g.unop (g.unop ≫ fS) (g.unop ≫ x.snd) ≫ eqToHom (by rw [hx_snd])
    rw [hx_iso]
    have hLHS :
        (𝒳.mapComp' i.op.toLoc fS'.op.toLoc x'.fst.op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hcond₂])).inv.toNatTrans.app u ≫
          eqToHom (by rw [hx_fst]) =
        eqToHom (by rw [hff]) ≫
          (𝒳.mapComp' i.op.toLoc (g.unop ≫ fS).op.toLoc (g.unop ≫ x.fst).op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, Category.assoc,
              ← hcond₁])).inv.toNatTrans.app u := by
      have aux2 : ∀ (f₁ : unop T₂ ⟶ S) (f₂ : unop T₂ ⟶ U)
          (hf₁ : f₁ = g.unop ≫ fS) (hf₂ : f₂ = g.unop ≫ x.fst)
          (hc : i.op.toLoc ≫ f₁.op.toLoc = f₂.op.toLoc),
          (𝒳.mapComp' i.op.toLoc f₁.op.toLoc f₂.op.toLoc hc).inv.toNatTrans.app u ≫
            eqToHom (by rw [hf₂]) =
          eqToHom (by rw [hf₁]) ≫
            (𝒳.mapComp' i.op.toLoc (g.unop ≫ fS).op.toLoc (g.unop ≫ x.fst).op.toLoc
              (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, Category.assoc,
                ← hcond₁])).inv.toNatTrans.app u := by
        rintro _ _ rfl rfl hc
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact aux2 fS' x'.fst hff hx_fst _
    rw [← Category.assoc, hLHS, Category.assoc]
    dsimp only [pullHom]
    simp only [Category.assoc, Functor.map_comp]
    have hcoh := 𝒳.mapComp'₀₂₃_hom_comp_mapComp'_hom_whiskerRight_app
      i.op.toLoc fS.op.toLoc g.unop.op.toLoc x.fst.op.toLoc (g.unop ≫ fS).op.toLoc
      (g.unop ≫ x.fst).op.toLoc
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hcond₁]) rfl
      (by simp only [← Quiver.Hom.comp_toLoc, ← op_comp])
    have hmid :
        (𝒳.mapComp' i.op.toLoc (g.unop ≫ fS).op.toLoc (g.unop ≫ x.fst).op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, Category.assoc,
              ← hcond₁])).inv.toNatTrans.app u ≫
          (𝒳.mapComp' x.fst.op.toLoc g.unop.op.toLoc (g.unop ≫ x.fst).op.toLoc
            (by simp only [← Quiver.Hom.comp_toLoc, ← op_comp])).hom.toNatTrans.app u =
        (𝒳.mapComp' fS.op.toLoc g.unop.op.toLoc (g.unop ≫ fS).op.toLoc
            (by simp only [← Quiver.Hom.comp_toLoc, ← op_comp])).hom.toNatTrans.app
            ((𝒳.map i.op.toLoc).toFunctor.obj u) ≫
          (𝒳.map g.unop.op.toLoc).toFunctor.map
            ((𝒳.mapComp' i.op.toLoc fS.op.toLoc x.fst.op.toLoc
              (by rw [← Quiver.Hom.comp_toLoc, ← op_comp,
                hcond₁])).inv.toNatTrans.app u) := by
      rw [← cancel_epi ((𝒳.mapComp' i.op.toLoc (g.unop ≫ fS).op.toLoc
          (g.unop ≫ x.fst).op.toLoc (by rw [← Quiver.Hom.comp_toLoc, ← op_comp,
            Category.assoc, ← hcond₁])).hom.toNatTrans.app u),
        ← cancel_mono ((𝒳.map g.unop.op.toLoc).toFunctor.map
          ((𝒳.mapComp' i.op.toLoc fS.op.toLoc x.fst.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp,
              hcond₁])).hom.toNatTrans.app u))]
      simp only [Category.assoc]
      rw [← Cat.Hom₂.comp_app_assoc, Iso.hom_inv_id, Cat.Hom₂.id_app, Category.id_comp]
      have hmap1 :
          (𝒳.map g.unop.op.toLoc).toFunctor.map
            ((𝒳.mapComp' i.op.toLoc fS.op.toLoc x.fst.op.toLoc
              (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hcond₁])).inv.toNatTrans.app u) ≫
          (𝒳.map g.unop.op.toLoc).toFunctor.map
            ((𝒳.mapComp' i.op.toLoc fS.op.toLoc x.fst.op.toLoc
              (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hcond₁])).hom.toNatTrans.app u) =
          𝟙 _ := by
        rw [← Functor.map_comp, ← Cat.Hom₂.comp_app, Iso.inv_hom_id, Cat.Hom₂.id_app,
          CategoryTheory.Functor.map_id]
      refine (hcoh u).trans (congrArg (_ ≫ ·) ?_)
      exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) hmap1.symm)
    rw [reassoc_of% hmid]

/-- The square relating `twoFiberPullbackFst 𝒳 i u v` and `yoneda.map i` is Cartesian. -/
theorem isPullback_twoFiberPullbackFst (𝒳 : SchPseudofunctor.{u}) {S U V : Scheme.{u}}
    (i : S ⟶ U) (u : 𝒳.obj (.mk (op U))) (v : 𝒳.obj (.mk (op V))) :
    IsPullback (twoFiberPullbackFst 𝒳 i u v)
      (twoFiberFst 𝒳 ((𝒳.map i.op.toLoc).toFunctor.obj u) v)
      (twoFiberFst 𝒳 u v) (yoneda.map i) := by
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk
    (twoFiberPullbackFst_comp_twoFiberFst 𝒳 i u v)
    (twoFiberPullbackFstLift 𝒳 i u v)
    (fun s ↦ by
      ext T y
      have hcond : (s.fst.app T y).fst = (s.snd.app T y) ≫ i :=
        congrArg (fun η : s.pt ⟶ yoneda.obj U ↦ η.app T y) s.condition
      refine TwoFiberPoint.ext hcond.symm rfl ?_
      change (𝒳.mapComp' i.op.toLoc (s.snd.app T y).op.toLoc ((s.snd.app T y) ≫ i).op.toLoc
            rfl).hom.toNatTrans.app u ≫
          (𝒳.mapComp' i.op.toLoc (s.snd.app T y).op.toLoc (s.fst.app T y).fst.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hcond])).inv.toNatTrans.app u ≫
          (s.fst.app T y).iso.hom =
        eqToHom _ ≫ (s.fst.app T y).iso.hom ≫ eqToHom _
      rw [mapComp'_hom_eq_of_eq' u i (s.snd.app T y) hcond.symm rfl]
      simp [Category.assoc, ← Cat.Hom₂.comp_app_assoc])
    (fun s ↦ by ext T y; rfl)
    (fun s m hm₁ hm₂ ↦ by
      ext T y
      have hfst : (m.app T y).fst = s.snd.app T y :=
        congrArg (fun η : s.pt ⟶ yoneda.obj S ↦ η.app T y) hm₂
      have hsnd : (m.app T y).snd = (s.fst.app T y).snd :=
        congrArg (fun η : s.pt ⟶ twoFiberPresheaf 𝒳 u v ↦ (η.app T y).snd) hm₁
      have hiso_raw := congrArg (fun η : s.pt ⟶ twoFiberPresheaf 𝒳 u v ↦ η.app T y) hm₁
      refine TwoFiberPoint.ext hfst hsnd ?_
      have h1 : (twoFiberPullbackFst 𝒳 i u v).app T (m.app T y) = s.fst.app T y := hiso_raw
      have hcond : (s.fst.app T y).fst = (s.snd.app T y) ≫ i :=
        congrArg (fun η : s.pt ⟶ yoneda.obj U ↦ η.app T y) s.condition
      have hfst_eq : (m.app T y).fst ≫ i = (s.fst.app T y).fst := by rw [hfst, ← hcond]
      have h2 : (𝒳.mapComp' i.op.toLoc (m.app T y).fst.op.toLoc
            ((m.app T y).fst ≫ i).op.toLoc rfl).hom.toNatTrans.app u ≫
          (m.app T y).iso.hom =
          eqToHom (by rw [hfst_eq]) ≫ (s.fst.app T y).iso.hom ≫ eqToHom (by rw [hsnd]) := by
        have aux : ∀ (p : TwoFiberPoint 𝒳 u v T.unop)
            (hp : (twoFiberPullbackFst 𝒳 i u v).app T (m.app T y) = p),
            (𝒳.mapComp' i.op.toLoc (m.app T y).fst.op.toLoc
                ((m.app T y).fst ≫ i).op.toLoc rfl).hom.toNatTrans.app u ≫
              (m.app T y).iso.hom =
            eqToHom (by rw [← hp]; rfl) ≫ p.iso.hom ≫ eqToHom (by rw [← hp]; rfl) := by
          rintro _ rfl
          change (𝒳.mapComp' i.op.toLoc (m.app T y).fst.op.toLoc
                ((m.app T y).fst ≫ i).op.toLoc rfl).hom.toNatTrans.app u ≫
              (m.app T y).iso.hom =
            eqToHom rfl ≫
              ((𝒳.mapComp' i.op.toLoc (m.app T y).fst.op.toLoc
                  ((m.app T y).fst ≫ i).op.toLoc rfl).hom.toNatTrans.app u ≫
                (m.app T y).iso.hom) ≫ eqToHom rfl
          rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
        exact aux (s.fst.app T y) h1
      have h3 := congrArg
        ((𝒳.mapComp' i.op.toLoc (m.app T y).fst.op.toLoc
          ((m.app T y).fst ≫ i).op.toLoc rfl).inv.toNatTrans.app u ≫ ·) h2
      simp only [← Category.assoc, ← Cat.Hom₂.comp_app, Iso.inv_hom_id, Cat.Hom₂.id_app,
        Category.id_comp] at h3
      change (m.app T y).iso.hom = eqToHom (by rw [hfst]; rfl) ≫
        ((𝒳.mapComp' i.op.toLoc (s.snd.app T y).op.toLoc (s.fst.app T y).fst.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hcond])).inv.toNatTrans.app u ≫
          (s.fst.app T y).iso.hom) ≫ eqToHom (by rw [hsnd])
      rw [h3]
      have hcomp_inv : (𝒳.mapComp' i.op.toLoc (m.app T y).fst.op.toLoc
            ((m.app T y).fst ≫ i).op.toLoc rfl).inv.toNatTrans.app u ≫
          eqToHom (by rw [hfst_eq]) =
          eqToHom (by rw [hfst]) ≫
            (𝒳.mapComp' i.op.toLoc (s.snd.app T y).op.toLoc (s.fst.app T y).fst.op.toLoc
              (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hcond])).inv.toNatTrans.app u := by
        have aux2 : ∀ (f₁ : unop T ⟶ S) (hf₁ : f₁ = s.snd.app T y),
            (𝒳.mapComp' i.op.toLoc f₁.op.toLoc (f₁ ≫ i).op.toLoc rfl).inv.toNatTrans.app u ≫
              eqToHom (by rw [hf₁, ← hcond]) =
            eqToHom (by rw [hf₁]) ≫
              (𝒳.mapComp' i.op.toLoc (s.snd.app T y).op.toLoc (s.fst.app T y).fst.op.toLoc
                (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hcond])).inv.toNatTrans.app u := by
          rintro _ rfl
          rw [mapComp'_inv_eq_of_eq' u i (s.snd.app T y) hcond.symm rfl]
          simp only [eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans,
            Category.comp_id]
        exact aux2 (m.app T y).fst hfst
      rw [hcomp_inv]
      simp only [Category.assoc]))

/-- Pulling back a scheme morphism `a : h_W ⟶ U ×_𝒳 V` along `i : S ⟶ U` yields a morphism
`h_{S ×_U W} ⟶ S ×_𝒳 V` fitting into a Cartesian square with `twoFiberPullbackFst`. -/
noncomputable def pullbackTwoFiberAtlas {𝒳 : SchPseudofunctor.{u}} {S U V W : Scheme.{u}}
    {u : 𝒳.obj (.mk (op U))} {v : 𝒳.obj (.mk (op V))}
    (a : yoneda.obj W ⟶ twoFiberPresheaf 𝒳 u v) (i : S ⟶ U) :
    yoneda.obj (pullback i (yoneda.preimage (a ≫ twoFiberFst 𝒳 u v))) ⟶
      twoFiberPresheaf 𝒳 ((𝒳.map i.op.toLoc).toFunctor.obj u) v :=
  (isPullback_twoFiberPullbackFst 𝒳 i u v).lift
    (yoneda.map (pullback.snd i (yoneda.preimage (a ≫ twoFiberFst 𝒳 u v))) ≫ a)
    (yoneda.map (pullback.fst i (yoneda.preimage (a ≫ twoFiberFst 𝒳 u v))))
    (by
      let s := yoneda.preimage (a ≫ twoFiberFst 𝒳 u v)
      have hs : a ≫ twoFiberFst 𝒳 u v = yoneda.map s := (yoneda.map_preimage _).symm
      rw [Category.assoc]
      change yoneda.map (pullback.snd i s) ≫ a ≫ twoFiberFst 𝒳 u v =
        yoneda.map (pullback.fst i s) ≫ yoneda.map i
      rw [hs, ← yoneda.map_comp, ← yoneda.map_comp, pullback.condition])

/-- Composing `pullbackTwoFiberAtlas a i` with `twoFiberPullbackFst 𝒳 i u v` agrees with
precomposing `a` by the second pullback projection `S ×_U W ⟶ W`. -/
@[reassoc (attr := simp, grind =)]
theorem pullbackTwoFiberAtlas_comp_pullbackFst {𝒳 : SchPseudofunctor.{u}} {S U V W : Scheme.{u}}
    {u : 𝒳.obj (.mk (op U))} {v : 𝒳.obj (.mk (op V))}
    (a : yoneda.obj W ⟶ twoFiberPresheaf 𝒳 u v) (i : S ⟶ U) :
    pullbackTwoFiberAtlas a i ≫ twoFiberPullbackFst 𝒳 i u v =
      yoneda.map (pullback.snd i (yoneda.preimage (a ≫ twoFiberFst 𝒳 u v))) ≫ a :=
  (isPullback_twoFiberPullbackFst 𝒳 i u v).lift_fst _ _ _

/-- The first projection of `pullbackTwoFiberAtlas a i` is the Yoneda image of the first pullback
projection `S ×_U W ⟶ S`. -/
@[reassoc (attr := simp, grind =)]
theorem pullbackTwoFiberAtlas_comp_twoFiberFst {𝒳 : SchPseudofunctor.{u}} {S U V W : Scheme.{u}}
    {u : 𝒳.obj (.mk (op U))} {v : 𝒳.obj (.mk (op V))}
    (a : yoneda.obj W ⟶ twoFiberPresheaf 𝒳 u v) (i : S ⟶ U) :
    pullbackTwoFiberAtlas a i ≫ twoFiberFst 𝒳 ((𝒳.map i.op.toLoc).toFunctor.obj u) v =
      yoneda.map (pullback.fst i (yoneda.preimage (a ≫ twoFiberFst 𝒳 u v))) :=
  (isPullback_twoFiberPullbackFst 𝒳 i u v).lift_snd _ _ _

/-- The second projection of `pullbackTwoFiberAtlas a i` is the Yoneda image of the composite
`S ×_U W ⟶ W ⟶ V`. -/
@[reassoc (attr := simp, grind =)]
theorem pullbackTwoFiberAtlas_comp_twoFiberSnd {𝒳 : SchPseudofunctor.{u}} {S U V W : Scheme.{u}}
    {u : 𝒳.obj (.mk (op U))} {v : 𝒳.obj (.mk (op V))}
    (a : yoneda.obj W ⟶ twoFiberPresheaf 𝒳 u v) (i : S ⟶ U) :
    pullbackTwoFiberAtlas a i ≫ twoFiberSnd 𝒳 ((𝒳.map i.op.toLoc).toFunctor.obj u) v =
      yoneda.map (pullback.snd i (yoneda.preimage (a ≫ twoFiberFst 𝒳 u v)) ≫
        yoneda.preimage (a ≫ twoFiberSnd 𝒳 u v)) := by
  rw [← twoFiberPullbackFst_comp_twoFiberSnd 𝒳 i u v, pullbackTwoFiberAtlas_comp_pullbackFst_assoc,
    yoneda.map_comp, yoneda.map_preimage]

/-- The square defining `pullbackTwoFiberAtlas a i` is Cartesian. -/
theorem isPullback_pullbackTwoFiberAtlas {𝒳 : SchPseudofunctor.{u}} {S U V W : Scheme.{u}}
    {u : 𝒳.obj (.mk (op U))} {v : 𝒳.obj (.mk (op V))}
    (a : yoneda.obj W ⟶ twoFiberPresheaf 𝒳 u v) (i : S ⟶ U) :
    IsPullback (yoneda.map (pullback.snd i (yoneda.preimage (a ≫ twoFiberFst 𝒳 u v))))
      (pullbackTwoFiberAtlas a i) a (twoFiberPullbackFst 𝒳 i u v) := by
  let s := yoneda.preimage (a ≫ twoFiberFst 𝒳 u v)
  have hs : a ≫ twoFiberFst 𝒳 u v = yoneda.map s := (yoneda.map_preimage _).symm
  have hbot := isPullback_twoFiberPullbackFst 𝒳 i u v
  have hcomp : IsPullback (yoneda.map (pullback.snd i s))
      (pullbackTwoFiberAtlas a i ≫ twoFiberFst 𝒳 ((𝒳.map i.op.toLoc).toFunctor.obj u) v)
      (a ≫ twoFiberFst 𝒳 u v) (yoneda.map i) := by
    rw [pullbackTwoFiberAtlas_comp_twoFiberFst]
    change IsPullback (yoneda.map (pullback.snd i s)) (yoneda.map (pullback.fst i s))
      (a ≫ twoFiberFst 𝒳 u v) (yoneda.map i)
    rw [hs]
    exact (IsPullback.of_hasPullback i s).flip.map yoneda
  exact IsPullback.of_bot hcomp (pullbackTwoFiberAtlas_comp_pullbackFst a i).symm hbot

/-- Base change of an étale atlas `a : h_W ⟶ U ×_𝒳 V` along `i : S ⟶ U` is an étale atlas of
`S ×_𝒳 V`. -/
theorem etaleAtlas_pullbackTwoFiberAtlas {𝒳 : SchPseudofunctor.{u}} {S U V W : Scheme.{u}}
    {u : 𝒳.obj (.mk (op U))} {v : 𝒳.obj (.mk (op V))}
    {a : yoneda.obj W ⟶ twoFiberPresheaf 𝒳 u v} (ha : Spaces.EtaleAtlas a) (i : S ⟶ U) :
    Spaces.EtaleAtlas (pullbackTwoFiberAtlas a i) := by
  have hpb := isPullback_pullbackTwoFiberAtlas a i
  have : MorphismProperty.IsStableUnderBaseChange (MorphismProperty.presheaf @Etale.{u}) :=
    MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) @Etale.{u}
  have : MorphismProperty.IsStableUnderBaseChange (MorphismProperty.presheaf @Surjective.{u}) :=
    MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) @Surjective.{u}
  exact ⟨MorphismProperty.of_isPullback hpb ha.etale,
    MorphismProperty.of_isPullback hpb ha.surjective⟩

/-- Pulling back a morphism `a : h_W ⟶ U ×_𝒳 V` along `j : T ⟶ V` on the second factor yields a
morphism `h_{T ×_V W} ⟶ U ×_𝒳 T` whose second projection is `yoneda.map (pullback.fst j t)`. -/
noncomputable def pullbackTwoFiberAtlasSnd {𝒳 : SchPseudofunctor.{u}} {U V T W : Scheme.{u}}
    {u : 𝒳.obj (.mk (op U))} {v : 𝒳.obj (.mk (op V))}
    (a : yoneda.obj W ⟶ twoFiberPresheaf 𝒳 u v) (j : T ⟶ V) :
    yoneda.obj (pullback j (yoneda.preimage (a ≫ twoFiberSnd 𝒳 u v))) ⟶
      twoFiberPresheaf 𝒳 u ((𝒳.map j.op.toLoc).toFunctor.obj v) :=
  let a' : yoneda.obj W ⟶ twoFiberPresheaf 𝒳 v u := a ≫ (twoFiberSwapIso 𝒳 u v).hom
  have hs : yoneda.preimage (a' ≫ twoFiberFst 𝒳 v u) = yoneda.preimage (a ≫ twoFiberSnd 𝒳 u v) := by
    simp [a']
  yoneda.map (pullback.congrHom rfl hs.symm).hom ≫
    pullbackTwoFiberAtlas a' j ≫ (twoFiberSwapIso 𝒳 ((𝒳.map j.op.toLoc).toFunctor.obj v) u).hom

/-- The second projection of `pullbackTwoFiberAtlasSnd a j` is the Yoneda image of the first
pullback projection `T ×_V W ⟶ T`. -/
@[reassoc (attr := simp, grind =)]
theorem pullbackTwoFiberAtlasSnd_comp_twoFiberSnd {𝒳 : SchPseudofunctor.{u}} {U V T W : Scheme.{u}}
    {u : 𝒳.obj (.mk (op U))} {v : 𝒳.obj (.mk (op V))}
    (a : yoneda.obj W ⟶ twoFiberPresheaf 𝒳 u v) (j : T ⟶ V) :
    pullbackTwoFiberAtlasSnd a j ≫ twoFiberSnd 𝒳 u ((𝒳.map j.op.toLoc).toFunctor.obj v) =
      yoneda.map (pullback.fst j (yoneda.preimage (a ≫ twoFiberSnd 𝒳 u v))) := by
  let a' : yoneda.obj W ⟶ twoFiberPresheaf 𝒳 v u := a ≫ (twoFiberSwapIso 𝒳 u v).hom
  have hs : yoneda.preimage (a' ≫ twoFiberFst 𝒳 v u) = yoneda.preimage (a ≫ twoFiberSnd 𝒳 u v) := by
    simp [a']
  calc pullbackTwoFiberAtlasSnd a j ≫ twoFiberSnd 𝒳 u ((𝒳.map j.op.toLoc).toFunctor.obj v)
      = yoneda.map (pullback.congrHom rfl hs.symm).hom ≫
          pullbackTwoFiberAtlas a' j ≫
          ((twoFiberSwapIso 𝒳 ((𝒳.map j.op.toLoc).toFunctor.obj v) u).hom ≫
            twoFiberSnd 𝒳 u ((𝒳.map j.op.toLoc).toFunctor.obj v)) := by
        simp only [pullbackTwoFiberAtlasSnd, a', Category.assoc]
    _ = yoneda.map (pullback.congrHom rfl hs.symm).hom ≫
          (pullbackTwoFiberAtlas a' j ≫
            twoFiberFst 𝒳 ((𝒳.map j.op.toLoc).toFunctor.obj v) u) := by
        rw [twoFiberSwapIso_hom_comp_twoFiberSnd]
    _ = yoneda.map ((pullback.congrHom rfl hs.symm).hom ≫
          pullback.fst j (yoneda.preimage (a' ≫ twoFiberFst 𝒳 v u))) := by
        rw [pullbackTwoFiberAtlas_comp_twoFiberFst, ← yoneda.map_comp]
    _ = yoneda.map (pullback.fst j (yoneda.preimage (a ≫ twoFiberSnd 𝒳 u v))) := by
        simp

/-- Base change of an étale atlas `a : h_W ⟶ U ×_𝒳 V` along `j : T ⟶ V` on the second factor is
an étale atlas of `U ×_𝒳 T`. -/
theorem etaleAtlas_pullbackTwoFiberAtlasSnd {𝒳 : SchPseudofunctor.{u}} {U V T W : Scheme.{u}}
    {u : 𝒳.obj (.mk (op U))} {v : 𝒳.obj (.mk (op V))}
    {a : yoneda.obj W ⟶ twoFiberPresheaf 𝒳 u v} (ha : Spaces.EtaleAtlas a) (j : T ⟶ V) :
    Spaces.EtaleAtlas (pullbackTwoFiberAtlasSnd a j) := by
  dsimp only [pullbackTwoFiberAtlasSnd]
  have ha' : Spaces.EtaleAtlas (a ≫ (twoFiberSwapIso 𝒳 u v).hom) := ha.comp_iso _
  have h1 : Spaces.EtaleAtlas (pullbackTwoFiberAtlas (a ≫ (twoFiberSwapIso 𝒳 u v).hom) j) :=
    etaleAtlas_pullbackTwoFiberAtlas ha' j
  have h2 : Spaces.EtaleAtlas
      (pullbackTwoFiberAtlas (a ≫ (twoFiberSwapIso 𝒳 u v).hom) j ≫
        (twoFiberSwapIso 𝒳 ((𝒳.map j.op.toLoc).toFunctor.obj v) u).hom) :=
    h1.comp_iso _
  exact h2.yoneda_map_comp _

/-! ### 2. Symmetric Smooth Unramified Atlas on `U ×_𝒳 U` -/

/-- From a smooth stack atlas `u : U ⟶ 𝒳` of a groupoid stack with unramified diagonal,
construct an étale atlas `a₁ : h_{W₁} ⟶ U ×_𝒳 U` whose projections `s₁, t₁ : W₁ ⟶ U` are both
smooth and surjective, whose product `(s₁, t₁) : W₁ ⟶ U ⨯ U` is locally of finite type and
formally unramified, and such that every point `u₀ ∈ U` lifts to `w₀ ∈ W₁` with
`s₁ w₀ = u₀ = t₁ w₀`. -/
theorem exists_symmetric_smooth_unramified_atlas (𝒳 : SchPseudofunctor.{u})
    [IsInGroupoids 𝒳] [HasUnramifiedDiagonal 𝒳]
    {U : Scheme.{u}} (u : 𝒳.obj (.mk (op U))) (hu : StackSmoothAtlas 𝒳 u) :
    ∃ (W₁ : Scheme.{u}) (a₁ : yoneda.obj W₁ ⟶ twoFiberPresheaf 𝒳 u u),
      Spaces.EtaleAtlas a₁ ∧
      Smooth (yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u)) ∧
      Surjective (yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u)) ∧
      Smooth (yoneda.preimage (a₁ ≫ twoFiberSnd 𝒳 u u)) ∧
      Surjective (yoneda.preimage (a₁ ≫ twoFiberSnd 𝒳 u u)) ∧
      LocallyOfFiniteType (prod.lift
        (yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u))
        (yoneda.preimage (a₁ ≫ twoFiberSnd 𝒳 u u))) ∧
      FormallyUnramified (prod.lift
        (yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u))
        (yoneda.preimage (a₁ ≫ twoFiberSnd 𝒳 u u))) ∧
      (∀ u₀ : U, ∃ w₀ : W₁,
        yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u) w₀ = u₀ ∧
        yoneda.preimage (a₁ ≫ twoFiberSnd 𝒳 u u) w₀ = u₀) := by
  obtain ⟨W, a, ha, ht_sm, ht_surj⟩ := hu.exists_etaleAtlas_smooth_surjective u
  obtain ⟨W', a'_tot, ha'_tot, hlft', hunram'⟩ :=
    HasUnramifiedDiagonal.exists_unramified_etaleAtlas_totalHom (𝒳 := 𝒳)
      ((𝒳.map (Limits.prod.fst (X := U) (Y := U)).op.toLoc).toFunctor.obj u)
      ((𝒳.map (Limits.prod.snd (X := U) (Y := U)).op.toLoc).toFunctor.obj u)
  let e_tot := twoFiberPresheafIsoTotalHom 𝒳 u u
  let a' : yoneda.obj W' ⟶ twoFiberPresheaf 𝒳 u u := a'_tot ≫ e_tot.inv
  have ha' : Spaces.EtaleAtlas a' := ha'_tot.comp_iso e_tot.symm
  -- Pull back `a` and `a'` over `U ×_𝒳 U` to get `W₀` with `t₀` smooth surj and `(s₀, t₀)` unram
  let W₀ := ha.relativelyRepresentable.pullback a'
  let pW : W₀ ⟶ W := ha.relativelyRepresentable.fst' a'
  let pW' : W₀ ⟶ W' := ha.relativelyRepresentable.snd a'
  have hpW'_et : Etale pW' := ha.etale_snd a'
  have hpW'_surj : Surjective pW' := ha.surjective_snd a'
  have hpW_et : Etale pW :=
    ha'.etale.property a _ _ (ha.relativelyRepresentable.isPullback' a').flip
  have hpW_surj : Surjective pW :=
    ha'.surjective.property a _ _ (ha.relativelyRepresentable.isPullback' a').flip
  let a₀ : yoneda.obj W₀ ⟶ twoFiberPresheaf 𝒳 u u := yoneda.map pW ≫ a
  have ha₀_eq : a₀ = yoneda.map pW' ≫ a' := (ha.relativelyRepresentable.isPullback' a').w
  have ha₀ : Spaces.EtaleAtlas a₀ := ha.yoneda_map_comp pW
  have ht₀_eq : yoneda.preimage (a₀ ≫ twoFiberSnd 𝒳 u u) =
      pW ≫ yoneda.preimage (a ≫ twoFiberSnd 𝒳 u u) := by
    apply yoneda.map_injective
    simp [a₀]
  have ht₀_sm : Smooth (yoneda.preimage (a₀ ≫ twoFiberSnd 𝒳 u u)) := by
    rw [ht₀_eq]; infer_instance
  have ht₀_surj : Surjective (yoneda.preimage (a₀ ≫ twoFiberSnd 𝒳 u u)) := by
    rw [ht₀_eq]; infer_instance
  have hdiag₀_eq : prod.lift (yoneda.preimage (a₀ ≫ twoFiberFst 𝒳 u u))
        (yoneda.preimage (a₀ ≫ twoFiberSnd 𝒳 u u)) =
      pW' ≫ yoneda.preimage (a'_tot ≫ totalHomProj 𝒳 _ _) := by
    rw [← preimage_comp_twoFiberPresheafIsoTotalHom_hom_totalHomProj 𝒳 a₀]
    apply yoneda.map_injective
    rw [yoneda.map_preimage, yoneda.map_comp, yoneda.map_preimage, ha₀_eq, Category.assoc,
      Category.assoc]
    simp
  have hlft₀ : LocallyOfFiniteType (prod.lift (yoneda.preimage (a₀ ≫ twoFiberFst 𝒳 u u))
      (yoneda.preimage (a₀ ≫ twoFiberSnd 𝒳 u u))) := by
    rw [hdiag₀_eq]; infer_instance
  have hunram₀ : FormallyUnramified (prod.lift (yoneda.preimage (a₀ ≫ twoFiberFst 𝒳 u u))
      (yoneda.preimage (a₀ ≫ twoFiberSnd 𝒳 u u))) := by
    rw [hdiag₀_eq]
    exact MorphismProperty.comp_mem @FormallyUnramified _ _ inferInstance hunram'
  -- Symmetrize via `twoFiberSwapIso`
  let a₀_sw : yoneda.obj W₀ ⟶ twoFiberPresheaf 𝒳 u u := a₀ ≫ (twoFiberSwapIso 𝒳 u u).hom
  have ha₀_sw : Spaces.EtaleAtlas a₀_sw := ha₀.comp_iso _
  let W₁ := ha₀.relativelyRepresentable.pullback a₀_sw
  let q₁ : W₁ ⟶ W₀ := ha₀.relativelyRepresentable.fst' a₀_sw
  let q₂ : W₁ ⟶ W₀ := ha₀.relativelyRepresentable.snd a₀_sw
  have hq₂_et : Etale q₂ := ha₀.etale_snd a₀_sw
  have hq₂_surj : Surjective q₂ := ha₀.surjective_snd a₀_sw
  have hq₁_et : Etale q₁ :=
    ha₀_sw.etale.property a₀ _ _ (ha₀.relativelyRepresentable.isPullback' a₀_sw).flip
  have hq₁_surj : Surjective q₁ :=
    ha₀_sw.surjective.property a₀ _ _ (ha₀.relativelyRepresentable.isPullback' a₀_sw).flip
  let a₁ : yoneda.obj W₁ ⟶ twoFiberPresheaf 𝒳 u u := yoneda.map q₁ ≫ a₀
  have ha₁_eq : a₁ = yoneda.map q₂ ≫ a₀_sw := (ha₀.relativelyRepresentable.isPullback' a₀_sw).w
  have ha₁ : Spaces.EtaleAtlas a₁ := ha₀.yoneda_map_comp q₁
  have hs₁_eq : yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u) =
      q₂ ≫ yoneda.preimage (a₀ ≫ twoFiberSnd 𝒳 u u) := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage, yoneda.map_comp, yoneda.map_preimage, ha₁_eq, Category.assoc]
    simp [a₀_sw]
  have ht₁_eq : yoneda.preimage (a₁ ≫ twoFiberSnd 𝒳 u u) =
      q₁ ≫ yoneda.preimage (a₀ ≫ twoFiberSnd 𝒳 u u) := by
    apply yoneda.map_injective
    simp [a₁]
  have hs₁_eq' : yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u) =
      q₁ ≫ yoneda.preimage (a₀ ≫ twoFiberFst 𝒳 u u) := by
    apply yoneda.map_injective
    simp [a₁]
  have hdiag₁_eq : prod.lift (yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u))
        (yoneda.preimage (a₁ ≫ twoFiberSnd 𝒳 u u)) =
      q₁ ≫ prod.lift (yoneda.preimage (a₀ ≫ twoFiberFst 𝒳 u u))
        (yoneda.preimage (a₀ ≫ twoFiberSnd 𝒳 u u)) := by
    apply prod.hom_ext <;> simp [hs₁_eq', ht₁_eq]
  refine ⟨W₁, a₁, ha₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs₁_eq]; infer_instance
  · rw [hs₁_eq]; infer_instance
  · rw [ht₁_eq]; infer_instance
  · rw [ht₁_eq]; infer_instance
  · rw [hdiag₁_eq]; infer_instance
  · rw [hdiag₁_eq]
    exact MorphismProperty.comp_mem @FormallyUnramified _ _ inferInstance hunram₀
  · -- Pull back `a₁` along `twoFiberDiag 𝒳 u` to lift every point `u₀ ∈ U` to the diagonal
    let E := ha₁.relativelyRepresentable.pullback (twoFiberDiag 𝒳 u)
    let iE : E ⟶ W₁ := ha₁.relativelyRepresentable.fst' (twoFiberDiag 𝒳 u)
    let qE : E ⟶ U := ha₁.relativelyRepresentable.snd (twoFiberDiag 𝒳 u)
    have hqE_surj : Surjective qE := ha₁.surjective_snd (twoFiberDiag 𝒳 u)
    have hiE_s : iE ≫ yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u) = qE := by
      apply yoneda.map_injective
      rw [yoneda.map_comp]
      conv_lhs => arg 2; rw [yoneda.map_preimage]
      rw [← Category.assoc, (ha₁.relativelyRepresentable.isPullback' (twoFiberDiag 𝒳 u)).w,
        Category.assoc, twoFiberDiag_comp_twoFiberFst, Category.comp_id]
    have hiE_t : iE ≫ yoneda.preimage (a₁ ≫ twoFiberSnd 𝒳 u u) = qE := by
      apply yoneda.map_injective
      rw [yoneda.map_comp]
      conv_lhs => arg 2; rw [yoneda.map_preimage]
      rw [← Category.assoc, (ha₁.relativelyRepresentable.isPullback' (twoFiberDiag 𝒳 u)).w,
        Category.assoc, twoFiberDiag_comp_twoFiberSnd, Category.comp_id]
    intro u₀
    obtain ⟨e₀, he₀⟩ := hqE_surj.surj u₀
    refine ⟨iE e₀, ?_, ?_⟩
    · simpa [Scheme.Hom.comp_apply, he₀] using
        congrArg (fun k : E ⟶ U ↦ k e₀) hiE_s
    · simpa [Scheme.Hom.comp_apply, he₀] using
        congrArg (fun k : E ⟶ U ↦ k e₀) hiE_t

/-! ### 3. Groupoid-Symmetry Saturation of Étaleness -/

/-- Groupoid-symmetry saturation of étaleness: let `a₁ : h_{W₁} ⟶ U ×_𝒳 U` be an étale atlas with
projections `s₁, t₁ : W₁ ⟶ U` such that `t₁` is smooth, and let `i_V : V ⟶ U` be locally of finite
presentation, with `W_V := pullback i_V s₁`, `q_V := pullback.fst i_V s₁`, and
`p_V := pullback.snd i_V s₁ ≫ t₁`. If `W_et ⊆ W_V` is an open subset such that
`W_et.ι ≫ q_V : W_et ⟶ V` is surjective and `W_et.ι ≫ p_V : W_et ⟶ U` is étale, then
`p_V : W_V ⟶ U` is étale everywhere. -/
theorem etale_snd_of_open_etale_cover {𝒳 : SchPseudofunctor.{u}}
    {U W₁ V : Scheme.{u}} {u : 𝒳.obj (.mk (op U))}
    (a₁ : yoneda.obj W₁ ⟶ twoFiberPresheaf 𝒳 u u) (ha₁ : Spaces.EtaleAtlas a₁)
    [Smooth (yoneda.preimage (a₁ ≫ twoFiberSnd 𝒳 u u))]
    (i_V : V ⟶ U) [LocallyOfFinitePresentation i_V]
    (W_et : (pullback i_V (yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u))).Opens)
    [Surjective (W_et.ι ≫ pullback.fst i_V (yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u)))]
    [Etale (W_et.ι ≫ pullback.snd i_V (yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u)) ≫
      yoneda.preimage (a₁ ≫ twoFiberSnd 𝒳 u u))] :
    Etale (pullback.snd i_V (yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u)) ≫
      yoneda.preimage (a₁ ≫ twoFiberSnd 𝒳 u u)) := by
  let s₁ : W₁ ⟶ U := yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u)
  let t₁ : W₁ ⟶ U := yoneda.preimage (a₁ ≫ twoFiberSnd 𝒳 u u)
  let v : 𝒳.obj (.mk (op V)) := (𝒳.map i_V.op.toLoc).toFunctor.obj u
  let W_V := pullback i_V s₁
  let q_V : W_V ⟶ V := pullback.fst i_V s₁
  let r_V : W_V ⟶ W₁ := pullback.snd i_V s₁
  let p_V : W_V ⟶ U := r_V ≫ t₁
  let q_et : W_et.toScheme ⟶ V := W_et.ι ≫ q_V
  let p_et : W_et.toScheme ⟶ U := W_et.ι ≫ p_V
  have : LocallyOfFinitePresentation r_V :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback i_V s₁) ‹_›
  have : LocallyOfFinitePresentation p_V := inferInstance
  let a_V : yoneda.obj W_V ⟶ twoFiberPresheaf 𝒳 v u := pullbackTwoFiberAtlas a₁ i_V
  have ha_V : Spaces.EtaleAtlas a_V := etaleAtlas_pullbackTwoFiberAtlas ha₁ i_V
  let a_et : yoneda.obj W_et.toScheme ⟶ twoFiberPresheaf 𝒳 v u := yoneda.map W_et.ι ≫ a_V
  have ha_et : MorphismProperty.presheaf @Etale.{u} a_et := by
    have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
    exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.relative_map (P := @Etale.{u})
      (inferInstance : Etale W_et.ι)) ha_V.etale
  -- Build `P := W_V ×_V W_et` and `δ : h_P ⟶ U ×_𝒳 U`, then `O := W₁ ×_{U ×_𝒳 U} P`
  let P := pullback q_V q_et
  let pV_P : P ⟶ W_V := pullback.fst q_V q_et
  let pet_P : P ⟶ W_et.toScheme := pullback.snd q_V q_et
  have : Surjective pV_P :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback q_V q_et).flip ‹_›
  -- Helper lemmas evaluating `a₁`, `a_V`, `a_et` projections on any `T`-point
  have ha₁_fst : ∀ {T : Scheme.{u}} (k : T ⟶ W₁), (a₁.app (op T) k).fst = k ≫ s₁ := fun {T} k ↦ by
    have h := congrArg (fun η : yoneda.obj W₁ ⟶ yoneda.obj U ↦ η.app (op T) k)
      (yoneda.map_preimage (a₁ ≫ twoFiberFst 𝒳 u u))
    exact h.symm
  have ha₁_snd : ∀ {T : Scheme.{u}} (k : T ⟶ W₁), (a₁.app (op T) k).snd = k ≫ t₁ := fun {T} k ↦ by
    have h := congrArg (fun η : yoneda.obj W₁ ⟶ yoneda.obj U ↦ η.app (op T) k)
      (yoneda.map_preimage (a₁ ≫ twoFiberSnd 𝒳 u u))
    exact h.symm
  have haV_fst : ∀ {T : Scheme.{u}} (k : T ⟶ W_V),
      (a_V.app (op T) k).fst = k ≫ q_V := fun {T} k ↦ by
    have h := congrArg (fun η : yoneda.obj W_V ⟶ yoneda.obj V ↦ η.app (op T) k)
      (pullbackTwoFiberAtlas_comp_twoFiberFst a₁ i_V)
    exact h
  have haV_snd : ∀ {T : Scheme.{u}} (k : T ⟶ W_V),
      (a_V.app (op T) k).snd = k ≫ p_V := fun {T} k ↦ by
    have h := congrArg (fun η : yoneda.obj W_V ⟶ yoneda.obj U ↦ η.app (op T) k)
      (pullbackTwoFiberAtlas_comp_twoFiberSnd a₁ i_V)
    exact h
  have haet_fst : ∀ {T : Scheme.{u}} (k : T ⟶ W_et.toScheme),
      (a_et.app (op T) k).fst = k ≫ q_et := fun {T} k ↦ by
    change (a_V.app (op T) (k ≫ W_et.ι)).fst = k ≫ W_et.ι ≫ q_V
    rw [haV_fst, Category.assoc]
  have haet_snd : ∀ {T : Scheme.{u}} (k : T ⟶ W_et.toScheme),
      (a_et.app (op T) k).snd = k ≫ p_et := fun {T} k ↦ by
    change (a_V.app (op T) (k ≫ W_et.ι)).snd = k ≫ W_et.ι ≫ p_V
    rw [haV_snd, Category.assoc]
  -- Define `δ : h_P ⟶ U ×_𝒳 U` sending `(x, y)` to `(y ≫ p_et, x ≫ p_V, α_y⁻¹ ≫ α_x)`
  let δ : yoneda.obj P ⟶ twoFiberPresheaf 𝒳 u u :=
    { app T := ↾fun k ↦
        let ax := a_V.app T (k ≫ pV_P)
        let ay := a_et.app T (k ≫ pet_P)
        have hf : ay.fst = ax.fst := by
          rw [haet_fst, haV_fst, Category.assoc, Category.assoc, ← pullback.condition]
        ⟨ay.snd, ax.snd, ay.iso.symm ≪≫ eqToIso (by rw [hf]) ≪≫ ax.iso⟩
      naturality {T₁ T₂} f := by
        ext k
        let ax : TwoFiberPoint 𝒳 v u (unop T₁) := a_V.app T₁ (k ≫ pV_P)
        let ay : TwoFiberPoint 𝒳 v u (unop T₁) := a_et.app T₁ (k ≫ pet_P)
        have hax : a_V.app T₂ (f.unop ≫ k ≫ pV_P) = (twoFiberPresheaf 𝒳 v u).map f ax :=
          congrArg (fun h ↦ h (k ≫ pV_P)) (a_V.naturality f)
        have hay : a_et.app T₂ (f.unop ≫ k ≫ pet_P) = (twoFiberPresheaf 𝒳 v u).map f ay :=
          congrArg (fun h ↦ h (k ≫ pet_P)) (a_et.naturality f)
        have hf₁ : ay.fst = ax.fst := by
          rw [haet_fst, haV_fst, Category.assoc, Category.assoc, ← pullback.condition]
        refine TwoFiberPoint.ext ?_ ?_ ?_
        · change (a_et.app T₂ ((f.unop ≫ k) ≫ pet_P)).snd = f.unop ≫ ay.snd
          rw [Category.assoc, hay]; rfl
        · change (a_V.app T₂ ((f.unop ≫ k) ≫ pV_P)).snd = f.unop ≫ ax.snd
          rw [Category.assoc, hax]; rfl
        · have hf₂ : (a_et.app T₂ ((f.unop ≫ k) ≫ pet_P)).fst =
              (a_V.app T₂ ((f.unop ≫ k) ≫ pV_P)).fst := by
            rw [haet_fst, haV_fst]
            dsimp only [pV_P, pet_P]
            simp only [Category.assoc, pullback.condition]
          have hax_eq : a_V.app T₂ ((f.unop ≫ k) ≫ pV_P) = (twoFiberPresheaf 𝒳 v u).map f ax := by
            rw [Category.assoc]; exact hax
          have hay_eq : a_et.app T₂ ((f.unop ≫ k) ≫ pet_P) = (twoFiberPresheaf 𝒳 v u).map f ay := by
            rw [Category.assoc]; exact hay
          have aux : ∀ (ax' ay' : TwoFiberPoint 𝒳 v u (unop T₂))
              (hax' : ax' = (twoFiberPresheaf 𝒳 v u).map f ax)
              (hay' : ay' = (twoFiberPresheaf 𝒳 v u).map f ay) (hf' : ay'.fst = ax'.fst),
              ay'.iso.inv ≫ eqToHom (by rw [hf']) ≫ ax'.iso.hom =
                eqToHom (by rw [hay']; rfl) ≫
                  pullHom (ay.iso.inv ≫ eqToHom (by rw [hf₁]) ≫ ax.iso.hom)
                    f.unop (f.unop ≫ ay.snd) (f.unop ≫ ax.snd) ≫
                  eqToHom (by rw [hax']; rfl) := by
            rintro _ _ rfl rfl hf'
            change pullHom ay.iso.inv f.unop (f.unop ≫ ay.snd) (f.unop ≫ ay.fst) ≫
                eqToHom (by rw [hf₁]) ≫
                pullHom ax.iso.hom f.unop (f.unop ≫ ax.fst) (f.unop ≫ ax.snd) =
              eqToHom rfl ≫ pullHom (ay.iso.inv ≫ eqToHom (by rw [hf₁]) ≫ ax.iso.hom)
                f.unop (f.unop ≫ ay.snd) (f.unop ≫ ax.snd) ≫ eqToHom rfl
            rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id,
              pullHom_comp ay.iso.inv (eqToHom (by rw [hf₁]) ≫ ax.iso.hom)
                f.unop (f.unop ≫ ay.snd) (f.unop ≫ ay.fst) (f.unop ≫ ax.snd),
              pullHom_comp (eqToHom (by rw [hf₁])) ax.iso.hom
                f.unop (f.unop ≫ ay.fst) (f.unop ≫ ax.fst) (f.unop ≫ ax.snd),
              ← pullHom_eqToHom_eq hf₁ f.unop]
          exact aux _ _ hax_eq hay_eq hf₂ }
  -- Pull back `a₁` along `δ` to obtain `O`
  let O := ha₁.relativelyRepresentable.pullback δ
  let o_W : O ⟶ W₁ := ha₁.relativelyRepresentable.fst' δ
  let o_P : O ⟶ P := ha₁.relativelyRepresentable.snd δ
  have hoP_et : Etale o_P := ha₁.etale_snd δ
  have hoP_surj : Surjective o_P := ha₁.surjective_snd δ
  let o_V : O ⟶ W_V := o_P ≫ pV_P
  let o_et : O ⟶ W_et.toScheme := o_P ≫ pet_P
  have hoV_surj : Surjective o_V := inferInstance
  have ho_q : o_V ≫ q_V = o_et ≫ q_et := by
    simp only [o_V, o_et, Category.assoc, pV_P, pet_P, pullback.condition]
  have ho_w : yoneda.map o_W ≫ a₁ = yoneda.map o_P ≫ δ :=
    (ha₁.relativelyRepresentable.isPullback' δ).w
  have ho_s : o_W ≫ s₁ = o_et ≫ p_et := by
    have h : (a₁.app (op O) (𝟙 O ≫ o_W)).fst = (a_et.app (op O) ((𝟙 O ≫ o_P) ≫ pet_P)).snd :=
      congrArg (fun η : yoneda.obj O ⟶ twoFiberPresheaf 𝒳 u u ↦ (η.app (op O) (𝟙 O)).fst) ho_w
    rw [Category.id_comp, Category.id_comp, ha₁_fst, haet_snd] at h
    exact h
  have ho_t : o_W ≫ t₁ = o_V ≫ p_V := by
    have h : (a₁.app (op O) (𝟙 O ≫ o_W)).snd = (a_V.app (op O) ((𝟙 O ≫ o_P) ≫ pV_P)).snd :=
      congrArg (fun η : yoneda.obj O ⟶ twoFiberPresheaf 𝒳 u u ↦ (η.app (op O) (𝟙 O)).snd) ho_w
    rw [Category.id_comp, Category.id_comp, ha₁_snd, haV_snd] at h
    exact h
  -- Define `X₁ := pullback p_V t₁` and `φ : h_{X₁} ⟶ V ×_𝒳 U`
  let X₁ := pullback p_V t₁
  let π_V : X₁ ⟶ W_V := pullback.fst p_V t₁
  let π_W : X₁ ⟶ W₁ := pullback.snd p_V t₁
  have : LocallyOfFinitePresentation π_W :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback p_V t₁) ‹_›
  let φ : yoneda.obj X₁ ⟶ twoFiberPresheaf 𝒳 v u :=
    { app T := ↾fun k ↦
        let ax := a_V.app T (k ≫ π_V)
        let aw := a₁.app T (k ≫ π_W)
        have hg : ax.snd = aw.snd := by
          rw [haV_snd, ha₁_snd, Category.assoc, Category.assoc, pullback.condition]
        ⟨ax.fst, aw.fst, ax.iso ≪≫ eqToIso (by rw [hg]) ≪≫ aw.iso.symm⟩
      naturality {T₁ T₂} f := by
        ext k
        let ax : TwoFiberPoint 𝒳 v u (unop T₁) := a_V.app T₁ (k ≫ π_V)
        let aw : TwoFiberPoint 𝒳 u u (unop T₁) := a₁.app T₁ (k ≫ π_W)
        have hax : a_V.app T₂ ((f.unop ≫ k) ≫ π_V) = (twoFiberPresheaf 𝒳 v u).map f ax := by
          rw [Category.assoc]
          exact congrArg (fun h ↦ h (k ≫ π_V)) (a_V.naturality f)
        have haw : a₁.app T₂ ((f.unop ≫ k) ≫ π_W) = (twoFiberPresheaf 𝒳 u u).map f aw := by
          rw [Category.assoc]
          exact congrArg (fun h ↦ h (k ≫ π_W)) (a₁.naturality f)
        have hg₁ : ax.snd = aw.snd := by
          rw [haV_snd, ha₁_snd, Category.assoc, Category.assoc, pullback.condition]
        refine TwoFiberPoint.ext
          (by change (a_V.app T₂ ((f.unop ≫ k) ≫ π_V)).fst = f.unop ≫ ax.fst; rw [hax]; rfl)
          (by change (a₁.app T₂ ((f.unop ≫ k) ≫ π_W)).fst = f.unop ≫ aw.fst; rw [haw]; rfl) ?_
        have hg₂ : (a_V.app T₂ ((f.unop ≫ k) ≫ π_V)).snd =
            (a₁.app T₂ ((f.unop ≫ k) ≫ π_W)).snd := by
          rw [haV_snd, ha₁_snd]
          dsimp only [π_V, π_W]
          simp only [Category.assoc, pullback.condition]
        have aux : ∀ (ax' : TwoFiberPoint 𝒳 v u (unop T₂)) (aw' : TwoFiberPoint 𝒳 u u (unop T₂))
            (hax' : ax' = (twoFiberPresheaf 𝒳 v u).map f ax)
            (haw' : aw' = (twoFiberPresheaf 𝒳 u u).map f aw) (hg' : ax'.snd = aw'.snd),
            ax'.iso.hom ≫ eqToHom (by rw [hg']) ≫ aw'.iso.inv =
              eqToHom (by rw [hax']; rfl) ≫
                pullHom (ax.iso.hom ≫ eqToHom (by rw [hg₁]) ≫ aw.iso.inv)
                  f.unop (f.unop ≫ ax.fst) (f.unop ≫ aw.fst) ≫
                eqToHom (by rw [haw']; rfl) := by
          rintro _ _ rfl rfl hg'
          change pullHom ax.iso.hom f.unop (f.unop ≫ ax.fst) (f.unop ≫ ax.snd) ≫
              eqToHom (by rw [hg₁]) ≫
              pullHom aw.iso.inv f.unop (f.unop ≫ aw.snd) (f.unop ≫ aw.fst) =
            eqToHom rfl ≫ pullHom (ax.iso.hom ≫ eqToHom (by rw [hg₁]) ≫ aw.iso.inv)
              f.unop (f.unop ≫ ax.fst) (f.unop ≫ aw.fst) ≫ eqToHom rfl
          rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id,
            pullHom_comp ax.iso.hom (eqToHom (by rw [hg₁]) ≫ aw.iso.inv)
              f.unop (f.unop ≫ ax.fst) (f.unop ≫ ax.snd) (f.unop ≫ aw.fst),
            pullHom_comp (eqToHom (by rw [hg₁])) aw.iso.inv
              f.unop (f.unop ≫ ax.snd) (f.unop ≫ aw.snd) (f.unop ≫ aw.fst),
            ← pullHom_eqToHom_eq hg₁ f.unop]
        exact aux _ _ hax haw hg₂ }
  -- Define `X₂ := pullback p_et s₁` and `ψ : h_{X₂} ⟶ V ×_𝒳 U`
  let X₂ := pullback p_et s₁
  let ρ_et : X₂ ⟶ W_et.toScheme := pullback.fst p_et s₁
  let ρ_W : X₂ ⟶ W₁ := pullback.snd p_et s₁
  have : Etale ρ_W :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback p_et s₁) ‹_›
  let ψ : yoneda.obj X₂ ⟶ twoFiberPresheaf 𝒳 v u :=
    { app T := ↾fun k ↦
        let ay := a_et.app T (k ≫ ρ_et)
        let aw := a₁.app T (k ≫ ρ_W)
        have hg : ay.snd = aw.fst := by
          rw [haet_snd, ha₁_fst, Category.assoc, Category.assoc, pullback.condition]
        ⟨ay.fst, aw.snd, ay.iso ≪≫ eqToIso (by rw [hg]) ≪≫ aw.iso⟩
      naturality {T₁ T₂} f := by
        ext k
        let ay : TwoFiberPoint 𝒳 v u (unop T₁) := a_et.app T₁ (k ≫ ρ_et)
        let aw : TwoFiberPoint 𝒳 u u (unop T₁) := a₁.app T₁ (k ≫ ρ_W)
        have hay : a_et.app T₂ ((f.unop ≫ k) ≫ ρ_et) = (twoFiberPresheaf 𝒳 v u).map f ay := by
          rw [Category.assoc]
          exact congrArg (fun h ↦ h (k ≫ ρ_et)) (a_et.naturality f)
        have haw : a₁.app T₂ ((f.unop ≫ k) ≫ ρ_W) = (twoFiberPresheaf 𝒳 u u).map f aw := by
          rw [Category.assoc]
          exact congrArg (fun h ↦ h (k ≫ ρ_W)) (a₁.naturality f)
        have hg₁ : ay.snd = aw.fst := by
          rw [haet_snd, ha₁_fst, Category.assoc, Category.assoc, pullback.condition]
        refine TwoFiberPoint.ext
          (by change (a_et.app T₂ ((f.unop ≫ k) ≫ ρ_et)).fst = f.unop ≫ ay.fst; rw [hay]; rfl)
          (by change (a₁.app T₂ ((f.unop ≫ k) ≫ ρ_W)).snd = f.unop ≫ aw.snd; rw [haw]; rfl) ?_
        have hg₂ : (a_et.app T₂ ((f.unop ≫ k) ≫ ρ_et)).snd =
            (a₁.app T₂ ((f.unop ≫ k) ≫ ρ_W)).fst := by
          rw [haet_snd, ha₁_fst]
          dsimp only [ρ_et, ρ_W]
          simp only [Category.assoc, pullback.condition]
        have aux : ∀ (ay' : TwoFiberPoint 𝒳 v u (unop T₂)) (aw' : TwoFiberPoint 𝒳 u u (unop T₂))
            (hay' : ay' = (twoFiberPresheaf 𝒳 v u).map f ay)
            (haw' : aw' = (twoFiberPresheaf 𝒳 u u).map f aw) (hg' : ay'.snd = aw'.fst),
            ay'.iso.hom ≫ eqToHom (by rw [hg']) ≫ aw'.iso.hom =
              eqToHom (by rw [hay']; rfl) ≫
                pullHom (ay.iso.hom ≫ eqToHom (by rw [hg₁]) ≫ aw.iso.hom)
                  f.unop (f.unop ≫ ay.fst) (f.unop ≫ aw.snd) ≫
                eqToHom (by rw [haw']; rfl) := by
          rintro _ _ rfl rfl hg'
          change pullHom ay.iso.hom f.unop (f.unop ≫ ay.fst) (f.unop ≫ ay.snd) ≫
              eqToHom (by rw [hg₁]) ≫
              pullHom aw.iso.hom f.unop (f.unop ≫ aw.fst) (f.unop ≫ aw.snd) =
            eqToHom rfl ≫ pullHom (ay.iso.hom ≫ eqToHom (by rw [hg₁]) ≫ aw.iso.hom)
              f.unop (f.unop ≫ ay.fst) (f.unop ≫ aw.snd) ≫ eqToHom rfl
          rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id,
            pullHom_comp ay.iso.hom (eqToHom (by rw [hg₁]) ≫ aw.iso.hom)
              f.unop (f.unop ≫ ay.fst) (f.unop ≫ ay.snd) (f.unop ≫ aw.snd),
            pullHom_comp (eqToHom (by rw [hg₁])) aw.iso.hom
              f.unop (f.unop ≫ ay.snd) (f.unop ≫ aw.fst) (f.unop ≫ aw.snd),
            ← pullHom_eqToHom_eq hg₁ f.unop]
        exact aux _ _ hay haw hg₂ }
  -- Point-wise formulas for `δ`, `φ`, `ψ` on `pullback.lift`
  have hδ_lift : ∀ {T : Scheme.{u}} (x : T ⟶ W_V) (y : T ⟶ W_et.toScheme)
      (hq : x ≫ q_V = y ≫ q_et),
      δ.app (op T) (pullback.lift x y hq) =
        ⟨(a_et.app (op T) y).snd, (a_V.app (op T) x).snd,
          (a_et.app (op T) y).iso.symm ≪≫ eqToIso (by rw [haet_fst, haV_fst, hq]) ≪≫
            (a_V.app (op T) x).iso⟩ := fun {T} x y hq ↦ by
    have aux : ∀ (ax ay : TwoFiberPoint 𝒳 v u T)
        (_ : ax = a_V.app (op T) x) (_ : ay = a_et.app (op T) y)
        (h1 : (𝒳.map ay.fst.op.toLoc).toFunctor.obj v =
          (𝒳.map ax.fst.op.toLoc).toFunctor.obj v)
        (h2 : (𝒳.map (a_et.app (op T) y).fst.op.toLoc).toFunctor.obj v =
          (𝒳.map (a_V.app (op T) x).fst.op.toLoc).toFunctor.obj v),
        (⟨ay.snd, ax.snd, ay.iso.symm ≪≫ eqToIso h1 ≪≫ ax.iso⟩ : TwoFiberPoint 𝒳 u u T) =
        ⟨(a_et.app (op T) y).snd, (a_V.app (op T) x).snd,
          (a_et.app (op T) y).iso.symm ≪≫ eqToIso h2 ≪≫ (a_V.app (op T) x).iso⟩ := by
      rintro _ _ rfl rfl _ _; rfl
    exact aux (a_V.app (op T) (pullback.lift x y hq ≫ pV_P))
      (a_et.app (op T) (pullback.lift x y hq ≫ pet_P))
      (by rw [pullback.lift_fst]) (by rw [pullback.lift_snd]) _ _
  have hφ_lift : ∀ {T : Scheme.{u}} (x : T ⟶ W_V) (w : T ⟶ W₁) (ht : x ≫ p_V = w ≫ t₁),
      φ.app (op T) (pullback.lift x w ht) =
        ⟨(a_V.app (op T) x).fst, (a₁.app (op T) w).fst,
          (a_V.app (op T) x).iso ≪≫ eqToIso (by rw [haV_snd, ha₁_snd, ht]) ≪≫
            (a₁.app (op T) w).iso.symm⟩ := fun {T} x w ht ↦ by
    have aux : ∀ (ax : TwoFiberPoint 𝒳 v u T) (aw : TwoFiberPoint 𝒳 u u T)
        (_ : ax = a_V.app (op T) x) (_ : aw = a₁.app (op T) w)
        (h1 : (𝒳.map ax.snd.op.toLoc).toFunctor.obj u =
          (𝒳.map aw.snd.op.toLoc).toFunctor.obj u)
        (h2 : (𝒳.map (a_V.app (op T) x).snd.op.toLoc).toFunctor.obj u =
          (𝒳.map (a₁.app (op T) w).snd.op.toLoc).toFunctor.obj u),
        (⟨ax.fst, aw.fst, ax.iso ≪≫ eqToIso h1 ≪≫ aw.iso.symm⟩ : TwoFiberPoint 𝒳 v u T) =
        ⟨(a_V.app (op T) x).fst, (a₁.app (op T) w).fst,
          (a_V.app (op T) x).iso ≪≫ eqToIso h2 ≪≫ (a₁.app (op T) w).iso.symm⟩ := by
      rintro _ _ rfl rfl _ _; rfl
    exact aux (a_V.app (op T) (pullback.lift x w ht ≫ π_V))
      (a₁.app (op T) (pullback.lift x w ht ≫ π_W))
      (by rw [pullback.lift_fst]) (by rw [pullback.lift_snd]) _ _
  have hψ_lift : ∀ {T : Scheme.{u}} (y : T ⟶ W_et.toScheme) (w : T ⟶ W₁)
      (hs : y ≫ p_et = w ≫ s₁),
      ψ.app (op T) (pullback.lift y w hs) =
        ⟨(a_et.app (op T) y).fst, (a₁.app (op T) w).snd,
          (a_et.app (op T) y).iso ≪≫ eqToIso (by rw [haet_snd, ha₁_fst, hs]) ≪≫
            (a₁.app (op T) w).iso⟩ := fun {T} y w hs ↦ by
    have aux : ∀ (ay : TwoFiberPoint 𝒳 v u T) (aw : TwoFiberPoint 𝒳 u u T)
        (_ : ay = a_et.app (op T) y) (_ : aw = a₁.app (op T) w)
        (h1 : (𝒳.map ay.snd.op.toLoc).toFunctor.obj u =
          (𝒳.map aw.fst.op.toLoc).toFunctor.obj u)
        (h2 : (𝒳.map (a_et.app (op T) y).snd.op.toLoc).toFunctor.obj u =
          (𝒳.map (a₁.app (op T) w).fst.op.toLoc).toFunctor.obj u),
        (⟨ay.fst, aw.snd, ay.iso ≪≫ eqToIso h1 ≪≫ aw.iso⟩ : TwoFiberPoint 𝒳 v u T) =
        ⟨(a_et.app (op T) y).fst, (a₁.app (op T) w).snd,
          (a_et.app (op T) y).iso ≪≫ eqToIso h2 ≪≫ (a₁.app (op T) w).iso⟩ := by
      rintro _ _ rfl rfl _ _; rfl
    exact aux (a_et.app (op T) (pullback.lift y w hs ≫ ρ_et))
      (a₁.app (op T) (pullback.lift y w hs ≫ ρ_W))
      (by rw [pullback.lift_fst]) (by rw [pullback.lift_snd]) _ _
  -- Equivalence of the 3 point-wise equations for any test scheme `T`
  have hpoint_iff : ∀ {T : Scheme.{u}} (x : T ⟶ W_V) (y : T ⟶ W_et.toScheme) (w : T ⟶ W₁),
      (∃ (hq : x ≫ q_V = y ≫ q_et),
        a₁.app (op T) w = δ.app (op T) (pullback.lift x y hq)) ↔
      (∃ (ht : x ≫ p_V = w ≫ t₁),
        a_et.app (op T) y = φ.app (op T) (pullback.lift x w ht)) := fun {T} x y w ↦ by
    constructor
    · rintro ⟨hq, hw⟩
      rw [hδ_lift] at hw
      have hs : y ≫ p_et = w ≫ s₁ := by
        have h := congrArg TwoFiberPoint.fst hw
        change (a₁.app (op T) w).fst = (a_et.app (op T) y).snd at h
        rw [ha₁_fst, haet_snd] at h
        exact h.symm
      have ht : x ≫ p_V = w ≫ t₁ := by
        have h := congrArg TwoFiberPoint.snd hw
        change (a₁.app (op T) w).snd = (a_V.app (op T) x).snd at h
        rw [ha₁_snd, haV_snd] at h
        exact h.symm
      refine ⟨ht, ?_⟩
      rw [hφ_lift]
      refine TwoFiberPoint.ext (by dsimp only; rw [haet_fst, haV_fst, hq])
        (by dsimp only; rw [haet_snd, ha₁_fst, hs]) ?_
      have aux : ∀ (aw : TwoFiberPoint 𝒳 u u T)
          (haw : aw = ⟨(a_et.app (op T) y).snd, (a_V.app (op T) x).snd,
            (a_et.app (op T) y).iso.symm ≪≫ eqToIso (by rw [haet_fst, haV_fst, hq]) ≪≫
              (a_V.app (op T) x).iso⟩)
          (h1 : (𝒳.map (a_et.app (op T) y).fst.op.toLoc).toFunctor.obj v =
            (𝒳.map (a_V.app (op T) x).fst.op.toLoc).toFunctor.obj v)
          (h2 : (𝒳.map (a_V.app (op T) x).snd.op.toLoc).toFunctor.obj u =
            (𝒳.map aw.snd.op.toLoc).toFunctor.obj u)
          (h3 : (𝒳.map aw.fst.op.toLoc).toFunctor.obj u =
            (𝒳.map (a_et.app (op T) y).snd.op.toLoc).toFunctor.obj u),
          (a_et.app (op T) y).iso.hom = eqToHom h1 ≫
            ((a_V.app (op T) x).iso.hom ≫ eqToHom h2 ≫ aw.iso.inv) ≫ eqToHom h3 := by
        rintro _ rfl h1 h2 h3
        simp [Category.assoc]
      exact aux (a₁.app (op T) w) hw _ (by rw [haV_snd, ha₁_snd, ht]) _
    · rintro ⟨ht, hy⟩
      rw [hφ_lift] at hy
      have hq : x ≫ q_V = y ≫ q_et := by
        have h := congrArg TwoFiberPoint.fst hy
        change (a_et.app (op T) y).fst = (a_V.app (op T) x).fst at h
        rw [haet_fst, haV_fst] at h
        exact h.symm
      have hs : w ≫ s₁ = y ≫ p_et := by
        have h := congrArg TwoFiberPoint.snd hy
        change (a_et.app (op T) y).snd = (a₁.app (op T) w).fst at h
        rw [haet_snd, ha₁_fst] at h
        exact h.symm
      refine ⟨hq, ?_⟩
      rw [hδ_lift]
      refine TwoFiberPoint.ext (by dsimp only; rw [ha₁_fst, haet_snd, hs])
        (by dsimp only; rw [ha₁_snd, haV_snd, ht]) ?_
      have aux : ∀ (ay : TwoFiberPoint 𝒳 v u T)
          (hay : ay = ⟨(a_V.app (op T) x).fst, (a₁.app (op T) w).fst,
            (a_V.app (op T) x).iso ≪≫ eqToIso (by rw [haV_snd, ha₁_snd, ht]) ≪≫
              (a₁.app (op T) w).iso.symm⟩)
          (h1 : (𝒳.map (a₁.app (op T) w).fst.op.toLoc).toFunctor.obj u =
            (𝒳.map ay.snd.op.toLoc).toFunctor.obj u)
          (h2 : (𝒳.map ay.fst.op.toLoc).toFunctor.obj v =
            (𝒳.map (a_V.app (op T) x).fst.op.toLoc).toFunctor.obj v)
          (h3 : (𝒳.map (a_V.app (op T) x).snd.op.toLoc).toFunctor.obj u =
            (𝒳.map (a₁.app (op T) w).snd.op.toLoc).toFunctor.obj u),
          (a₁.app (op T) w).iso.hom = eqToHom h1 ≫
            (ay.iso.inv ≫ eqToHom h2 ≫ (a_V.app (op T) x).iso.hom) ≫ eqToHom h3 := by
        rintro _ rfl h1 h2 h3
        simp [Category.assoc]
      exact aux (a_et.app (op T) y) hy _ (by rw [haet_fst, haV_fst, hq]) _
  have hpoint_iff₂ : ∀ {T : Scheme.{u}} (x : T ⟶ W_V) (y : T ⟶ W_et.toScheme) (w : T ⟶ W₁),
      (∃ (hq : x ≫ q_V = y ≫ q_et),
        a₁.app (op T) w = δ.app (op T) (pullback.lift x y hq)) ↔
      (∃ (hs : y ≫ p_et = w ≫ s₁),
        a_V.app (op T) x = ψ.app (op T) (pullback.lift y w hs)) := fun {T} x y w ↦ by
    constructor
    · rintro ⟨hq, hw⟩
      rw [hδ_lift] at hw
      have hs : y ≫ p_et = w ≫ s₁ := by
        have h := congrArg TwoFiberPoint.fst hw
        change (a₁.app (op T) w).fst = (a_et.app (op T) y).snd at h
        rw [ha₁_fst, haet_snd] at h
        exact h.symm
      have ht : x ≫ p_V = w ≫ t₁ := by
        have h := congrArg TwoFiberPoint.snd hw
        change (a₁.app (op T) w).snd = (a_V.app (op T) x).snd at h
        rw [ha₁_snd, haV_snd] at h
        exact h.symm
      refine ⟨hs, ?_⟩
      rw [hψ_lift]
      refine TwoFiberPoint.ext (by dsimp only; rw [haV_fst, haet_fst, hq])
        (by dsimp only; rw [haV_snd, ha₁_snd, ht]) ?_
      have aux : ∀ (aw : TwoFiberPoint 𝒳 u u T)
          (haw : aw = ⟨(a_et.app (op T) y).snd, (a_V.app (op T) x).snd,
            (a_et.app (op T) y).iso.symm ≪≫ eqToIso (by rw [haet_fst, haV_fst, hq]) ≪≫
              (a_V.app (op T) x).iso⟩)
          (h1 : (𝒳.map (a_V.app (op T) x).fst.op.toLoc).toFunctor.obj v =
            (𝒳.map (a_et.app (op T) y).fst.op.toLoc).toFunctor.obj v)
          (h2 : (𝒳.map (a_et.app (op T) y).snd.op.toLoc).toFunctor.obj u =
            (𝒳.map aw.fst.op.toLoc).toFunctor.obj u)
          (h3 : (𝒳.map aw.snd.op.toLoc).toFunctor.obj u =
            (𝒳.map (a_V.app (op T) x).snd.op.toLoc).toFunctor.obj u),
          (a_V.app (op T) x).iso.hom = eqToHom h1 ≫
            ((a_et.app (op T) y).iso.hom ≫ eqToHom h2 ≫ aw.iso.hom) ≫ eqToHom h3 := by
        rintro _ rfl h1 h2 h3
        simp
      exact aux (a₁.app (op T) w) hw _ (by rw [haet_snd, ha₁_fst, hs]) _
    · rintro ⟨hs, hx⟩
      rw [hψ_lift] at hx
      have hq : x ≫ q_V = y ≫ q_et := by
        have h := congrArg TwoFiberPoint.fst hx
        change (a_V.app (op T) x).fst = (a_et.app (op T) y).fst at h
        rw [haV_fst, haet_fst] at h
        exact h
      have ht : w ≫ t₁ = x ≫ p_V := by
        have h := congrArg TwoFiberPoint.snd hx
        change (a_V.app (op T) x).snd = (a₁.app (op T) w).snd at h
        rw [haV_snd, ha₁_snd] at h
        exact h.symm
      refine ⟨hq, ?_⟩
      rw [hδ_lift]
      refine TwoFiberPoint.ext (by dsimp only; rw [ha₁_fst, haet_snd, hs])
        (by dsimp only; rw [ha₁_snd, haV_snd, ht]) ?_
      have aux : ∀ (ax : TwoFiberPoint 𝒳 v u T)
          (hax : ax = ⟨(a_et.app (op T) y).fst, (a₁.app (op T) w).snd,
            (a_et.app (op T) y).iso ≪≫ eqToIso (by rw [haet_snd, ha₁_fst, hs]) ≪≫
              (a₁.app (op T) w).iso⟩)
          (h1 : (𝒳.map (a₁.app (op T) w).fst.op.toLoc).toFunctor.obj u =
            (𝒳.map (a_et.app (op T) y).snd.op.toLoc).toFunctor.obj u)
          (h2 : (𝒳.map (a_et.app (op T) y).fst.op.toLoc).toFunctor.obj v =
            (𝒳.map ax.fst.op.toLoc).toFunctor.obj v)
          (h3 : (𝒳.map ax.snd.op.toLoc).toFunctor.obj u =
            (𝒳.map (a₁.app (op T) w).snd.op.toLoc).toFunctor.obj u),
          (a₁.app (op T) w).iso.hom = eqToHom h1 ≫
            ((a_et.app (op T) y).iso.inv ≫ eqToHom h2 ≫ ax.iso.hom) ≫ eqToHom h3 := by
        rintro _ rfl h1 h2 h3
        simp
      exact aux (a_V.app (op T) x) hx _ (by rw [haet_fst, haV_fst, hq]) _
  -- Square 2: `O` is the pullback of `a_et` along `φ`, so `e₂ : O ⟶ X₁` is étale
  let e₂ : O ⟶ X₁ := pullback.lift o_V o_W ho_t.symm
  have he₂_comm : yoneda.map o_et ≫ a_et = yoneda.map e₂ ≫ φ := by
    apply yonedaEquiv.injective
    have hO : a₁.app (op O) o_W = δ.app (op O) (pullback.lift o_V o_et ho_q) := by
      have hP : pullback.lift o_V o_et ho_q = o_P := by
        apply pullback.hom_ext <;> simp [o_V, o_et, pV_P, pet_P]
      rw [hP]
      exact congrArg (fun η : yoneda.obj O ⟶ twoFiberPresheaf 𝒳 u u ↦ η.app (op O) (𝟙 O)) ho_w
    obtain ⟨ht, hy⟩ := (hpoint_iff o_V o_et o_W).mp ⟨ho_q, hO⟩
    exact hy
  let O_φ := ha_et.rep.pullback φ
  let m₂ : O ⟶ O_φ := ha_et.rep.lift' o_et e₂ he₂_comm
  have hm₂_iso : IsIso m₂ := by
    let inv₂_P : O_φ ⟶ P :=
      pullback.lift (ha_et.rep.snd φ ≫ π_V) (ha_et.rep.fst' φ) (by
        have h : (a_et.app (op O_φ) (𝟙 O_φ ≫ ha_et.rep.fst' φ)).fst =
            (a_V.app (op O_φ) ((𝟙 O_φ ≫ ha_et.rep.snd φ) ≫ π_V)).fst :=
          congrArg (fun η : yoneda.obj O_φ ⟶ twoFiberPresheaf 𝒳 v u ↦
            (η.app (op O_φ) (𝟙 O_φ)).fst) (ha_et.rep.isPullback' φ).w
        rw [Category.id_comp, Category.id_comp, haet_fst, haV_fst] at h
        exact h.symm)
    have hinv₂_w : yoneda.map (ha_et.rep.snd φ ≫ π_W) ≫ a₁ = yoneda.map inv₂_P ≫ δ := by
      apply yonedaEquiv.injective
      have hO : a_et.app (op O_φ) (ha_et.rep.fst' φ) = φ.app (op O_φ) (ha_et.rep.snd φ) :=
        congrArg (fun η : yoneda.obj O_φ ⟶ twoFiberPresheaf 𝒳 v u ↦ η.app (op O_φ) (𝟙 O_φ))
          (ha_et.rep.isPullback' φ).w
      have hlift : pullback.lift (ha_et.rep.snd φ ≫ π_V) (ha_et.rep.snd φ ≫ π_W)
            (by rw [Category.assoc, Category.assoc, pullback.condition]) = ha_et.rep.snd φ := by
        apply pullback.hom_ext <;> simp [π_V, π_W]
      obtain ⟨hq, hw⟩ := (hpoint_iff (ha_et.rep.snd φ ≫ π_V) (ha_et.rep.fst' φ)
        (ha_et.rep.snd φ ≫ π_W)).mpr ⟨by rw [Category.assoc, Category.assoc, pullback.condition],
          by rwa [hlift]⟩
      exact hw
    let inv₂ : O_φ ⟶ O := ha₁.relativelyRepresentable.lift' (ha_et.rep.snd φ ≫ π_W) inv₂_P hinv₂_w
    refine ⟨⟨inv₂, ?_, ?_⟩⟩
    · apply ha₁.relativelyRepresentable.hom_ext'
      · simp [inv₂, m₂, e₂, π_W, o_W]
      · apply pullback.hom_ext
        · simp [inv₂, inv₂_P, m₂, e₂, π_V, o_V, o_P, pV_P]
        · simp [inv₂, inv₂_P, m₂, o_et, o_P, pet_P]
    · apply ha_et.rep.hom_ext'
      · simp [inv₂, inv₂_P, m₂, o_et, o_P, pet_P]
      · apply pullback.hom_ext
        · simp [inv₂, inv₂_P, m₂, e₂, π_V, o_V, o_P, pV_P]
        · simp [inv₂, m₂, e₂, π_W, o_W]
  have he₂_et : Etale e₂ := by
    have hfac : m₂ ≫ ha_et.rep.snd φ = e₂ := ha_et.rep.lift'_snd _ _ _
    have : Etale (ha_et.rep.snd φ) := ha_et.property_snd φ
    rw [← hfac]; infer_instance
  -- Square 3: `O` is the pullback of `a_V` along `ψ`, so `e₃ : O ⟶ X₂` and `o_W` are étale
  let e₃ : O ⟶ X₂ := pullback.lift o_et o_W ho_s.symm
  have he₃_comm : yoneda.map o_V ≫ a_V = yoneda.map e₃ ≫ ψ := by
    apply yonedaEquiv.injective
    have hO : a₁.app (op O) o_W = δ.app (op O) (pullback.lift o_V o_et ho_q) := by
      have hP : pullback.lift o_V o_et ho_q = o_P := by
        apply pullback.hom_ext <;> simp [o_V, o_et, pV_P, pet_P]
      rw [hP]
      exact congrArg (fun η : yoneda.obj O ⟶ twoFiberPresheaf 𝒳 u u ↦ η.app (op O) (𝟙 O)) ho_w
    obtain ⟨hs, hx⟩ := (hpoint_iff₂ o_V o_et o_W).mp ⟨ho_q, hO⟩
    exact hx
  let O_ψ := ha_V.relativelyRepresentable.pullback ψ
  let m₃ : O ⟶ O_ψ := ha_V.relativelyRepresentable.lift' o_V e₃ he₃_comm
  have hm₃_iso : IsIso m₃ := by
    let inv₃_P : O_ψ ⟶ P :=
      pullback.lift (ha_V.relativelyRepresentable.fst' ψ)
        (ha_V.relativelyRepresentable.snd ψ ≫ ρ_et)
        (by
          have h : (a_V.app (op O_ψ) (𝟙 O_ψ ≫ ha_V.relativelyRepresentable.fst' ψ)).fst =
              (a_et.app (op O_ψ) ((𝟙 O_ψ ≫ ha_V.relativelyRepresentable.snd ψ) ≫ ρ_et)).fst :=
            congrArg (fun η : yoneda.obj O_ψ ⟶ twoFiberPresheaf 𝒳 v u ↦
              (η.app (op O_ψ) (𝟙 O_ψ)).fst) (ha_V.relativelyRepresentable.isPullback' ψ).w
          rw [Category.id_comp, Category.id_comp, haV_fst, haet_fst] at h
          exact h)
    have hinv₃_w : yoneda.map (ha_V.relativelyRepresentable.snd ψ ≫ ρ_W) ≫ a₁ =
        yoneda.map inv₃_P ≫ δ := by
      apply yonedaEquiv.injective
      have hO : a_V.app (op O_ψ) (ha_V.relativelyRepresentable.fst' ψ) =
          ψ.app (op O_ψ) (ha_V.relativelyRepresentable.snd ψ) :=
        congrArg (fun η : yoneda.obj O_ψ ⟶ twoFiberPresheaf 𝒳 v u ↦ η.app (op O_ψ) (𝟙 O_ψ))
          (ha_V.relativelyRepresentable.isPullback' ψ).w
      have hlift : pullback.lift (ha_V.relativelyRepresentable.snd ψ ≫ ρ_et)
            (ha_V.relativelyRepresentable.snd ψ ≫ ρ_W)
            (by rw [Category.assoc, Category.assoc, pullback.condition]) =
            ha_V.relativelyRepresentable.snd ψ := by
        apply pullback.hom_ext <;> simp [ρ_et, ρ_W]
      obtain ⟨hq, hw⟩ := (hpoint_iff₂ (ha_V.relativelyRepresentable.fst' ψ)
        (ha_V.relativelyRepresentable.snd ψ ≫ ρ_et)
        (ha_V.relativelyRepresentable.snd ψ ≫ ρ_W)).mpr
        ⟨by rw [Category.assoc, Category.assoc, pullback.condition], by rwa [hlift]⟩
      exact hw
    let inv₃ : O_ψ ⟶ O :=
      ha₁.relativelyRepresentable.lift' (ha_V.relativelyRepresentable.snd ψ ≫ ρ_W) inv₃_P hinv₃_w
    refine ⟨⟨inv₃, ?_, ?_⟩⟩
    · apply ha₁.relativelyRepresentable.hom_ext'
      · simp [inv₃, m₃, e₃, ρ_W, o_W]
      · apply pullback.hom_ext
        · simp [inv₃, inv₃_P, m₃, o_V, o_P, pV_P]
        · simp [inv₃, inv₃_P, m₃, e₃, ρ_et, o_et, o_P, pet_P]
    · apply ha_V.relativelyRepresentable.hom_ext'
      · simp [inv₃, inv₃_P, m₃, o_V, o_P, pV_P]
      · apply pullback.hom_ext
        · simp [inv₃, inv₃_P, m₃, e₃, ρ_et, o_et, o_P, pet_P]
        · simp [inv₃, m₃, e₃, ρ_W, o_W]
  have he₃_et : Etale e₃ := by
    have hfac : m₃ ≫ ha_V.relativelyRepresentable.snd ψ = e₃ :=
      ha_V.relativelyRepresentable.lift'_snd _ _ _
    have : Etale (ha_V.relativelyRepresentable.snd ψ) := ha_V.etale_snd ψ
    rw [← hfac]; infer_instance
  have hoW_et : Etale o_W := by
    have hfac : e₃ ≫ ρ_W = o_W := pullback.lift_snd _ _ _
    rw [← hfac]; infer_instance
  -- Descend étaleness at every point `x : W_V` via stalks
  have H : ∀ x : W_V, ∃ U_x : W_V.Opens, x ∈ U_x ∧ Etale (U_x.ι ≫ p_V) := fun x ↦ by
    obtain ⟨z, rfl⟩ := hoV_surj.surj x
    let x₁ : X₁ := e₂ z
    have hπV_x₁ : π_V x₁ = o_V z := by
      change (e₂ ≫ π_V) z = o_V z
      rw [pullback.lift_fst]
    have he₂_πW : e₂ ≫ π_W = o_W := pullback.lift_snd o_V o_W ho_t.symm
    have : Etale (e₂ ≫ π_W) := he₂_πW ▸ hoW_et
    obtain ⟨U₁, hx₁U₁, hU₁_et⟩ := e₂.exists_etale_of_etale_comp π_W z (Flat.stalkMap e₂ z)
    have hπW_stalk : (π_W.stalkMap x₁).hom.Flat ∧ (π_W.stalkMap x₁).hom.FormallyUnramified :=
      (π_W.etaleAt_iff_stalkMap x₁).mp ⟨U₁, hx₁U₁, hU₁_et⟩
    have : Flat t₁ := inferInstance
    have : Flat π_V := MorphismProperty.of_isPullback (IsPullback.of_hasPullback p_V t₁).flip ‹_›
    have hpV_flat : (p_V.stalkMap (o_V z)).hom.Flat := by
      rw [← hπV_x₁]
      refine Scheme.Hom.flat_stalkMap_of_comp π_V p_V x₁ (Flat.stalkMap π_V x₁) ?_
      rw [pullback.condition]
      have hcomp_st : ((π_W ≫ t₁).stalkMap x₁).hom =
          (π_W.stalkMap x₁).hom.comp (t₁.stalkMap (π_W x₁)).hom := by
        rw [← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp]; rfl
      rw [hcomp_st]
      exact RingHom.Flat.comp (Flat.stalkMap t₁ (π_W x₁)) hπW_stalk.1
    have hpV_unram : (p_V.stalkMap (o_V z)).hom.FormallyUnramified := by
      rw [← hπV_x₁]
      exact formallyUnramified_stalkMap_of_isPullback_flat
        (IsPullback.of_hasPullback p_V t₁) x₁ hπW_stalk.2
    exact (p_V.etaleAt_iff_stalkMap (o_V z)).mpr ⟨hpV_flat, hpV_unram⟩
  choose U_x hxU hU_et using H
  have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  exact IsZariskiLocalAtSource.of_iSup_eq_top U_x
    (eq_top_iff.mpr fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxU x⟩) hU_et

end TauCeti.AlgebraicGeometry
