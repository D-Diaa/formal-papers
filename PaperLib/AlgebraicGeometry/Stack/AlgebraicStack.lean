module

public import PaperLib.AlgebraicGeometry.Stack.SmoothAtlas
public import PaperLib.AlgebraicGeometry.Moduli.CoarseSpace

/-!
# Algebraic Stacks, Deligne–Mumford Stacks, Finite Inertia, and Coarse Moduli Spaces

This module formalizes algebraic (Artin) stacks, Deligne–Mumford stacks, finite inertia and finite
diagonal conditions, separated algebraic spaces, and coarse moduli algebraic spaces over
`Scheme.{u}`, building directly on `PaperLib.AlgebraicGeometry.Stack.SmoothAtlas`,
`PaperLib.AlgebraicGeometry.Moduli.CoarseSpace`,
`TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic`, and Mathlib's scheme morphism classes.

## Main definitions

- `PaperLib.AlgebraicGeometry.Stack.TwoFiberPoint`,
  `PaperLib.AlgebraicGeometry.Stack.twoFiberPresheaf`,
  `PaperLib.AlgebraicGeometry.Stack.twoFiberFst`,
  `PaperLib.AlgebraicGeometry.Stack.twoFiberSnd`: 2-fiber product presheaves `U ×_𝒳 V` and
  their canonical projections.
- `PaperLib.AlgebraicGeometry.Stack.StackSmoothAtlas`,
  `PaperLib.AlgebraicGeometry.Stack.StackEtaleAtlas`,
  `PaperLib.AlgebraicGeometry.Stack.IsAlgebraicStack`,
  `PaperLib.AlgebraicGeometry.Stack.IsDeligneMumfordStack`: smooth and étale atlases for
  algebraic and Deligne–Mumford stacks.
- `PaperLib.AlgebraicGeometry.Stack.totalHomProj`,
  `PaperLib.AlgebraicGeometry.Stack.HasFiniteInertia`,
  `PaperLib.AlgebraicGeometry.Stack.HasFiniteDiagonal`: finite inertia and finite diagonal
  representability conditions.
- `PaperLib.AlgebraicGeometry.Stack.IsSeparatedAlgSpace`,
  `PaperLib.AlgebraicGeometry.Stack.isoClassPresheafDiscreteSchIso`,
  `PaperLib.AlgebraicGeometry.Stack.IsCoarseModuliAlgSpace`,
  `PaperLib.AlgebraicGeometry.Stack.IsCoarseModuliAlgSpace.desc`,
  `PaperLib.AlgebraicGeometry.Stack.IsCoarseModuliAlgSpace.isoOfIsCoarseModuliAlgSpace`:
  separated algebraic spaces and coarse moduli algebraic spaces of scheme stacks.

## Main results

- `PaperLib.AlgebraicGeometry.Stack.twoFiberPresheafIsoTotalHom`,
  `PaperLib.AlgebraicGeometry.Stack.HasAlgSpaceDiagonal.isAlgebraicSpace_twoFiberPresheaf`,
  `PaperLib.AlgebraicGeometry.Stack.twoFiberPresheafDiscreteIso`: comparison of `U ×_𝒳 V` with
  `totalHomPresheaf` over `U × V` and comparison for discrete pseudofunctors.
- `PaperLib.AlgebraicGeometry.Stack.HasSchemeRepresentableDiagonal.isRepresentable_twoFiberPresheaf`
  (and the algebraic-space variant): scheme/algebraic-space diagonal representability of `U ×_𝒳 V`.
- `PaperLib.AlgebraicGeometry.Stack.StackEtaleAtlas.toStackSmoothAtlas`,
  `PaperLib.AlgebraicGeometry.Stack.IsDeligneMumfordStack.toIsAlgebraicStack`,
  `PaperLib.AlgebraicGeometry.Stack.SmoothAtlas.toStackSmoothAtlas_discrete`,
  `PaperLib.AlgebraicGeometry.Stack.stackEtaleAtlas_discrete_of_etaleAtlas`,
  `PaperLib.AlgebraicGeometry.Stack.isDeligneMumfordStack_discrete_of_isAlgebraicSpace`,
  `PaperLib.AlgebraicGeometry.Stack.isAlgebraicStack_discrete_of_isAlgebraicSpace`,
  `PaperLib.AlgebraicGeometry.Stack.isDeligneMumfordStack_discrete_yoneda`,
  `PaperLib.AlgebraicGeometry.Stack.isAlgebraicStack_discrete_yoneda`: smooth/étale stack
  hierarchy and the discrete-stack dictionary for algebraic spaces and schemes.
- `PaperLib.AlgebraicGeometry.Stack.HasFiniteDiagonal.toHasFiniteInertia`,
  `PaperLib.AlgebraicGeometry.Stack.HasFiniteDiagonal.toHasSchemeRepresentableDiagonal`,
  `PaperLib.AlgebraicGeometry.Stack.hasFiniteInertia_discrete_of_isAlgebraicSpace`,
  `PaperLib.AlgebraicGeometry.Stack.hasFiniteInertia_discrete_yoneda`,
  `PaperLib.AlgebraicGeometry.Stack.isSeparatedAlgSpace_yoneda_iff`,
  `PaperLib.AlgebraicGeometry.Stack.hasFiniteDiagonal_discrete_yoneda_of_isSeparated`,
  `PaperLib.AlgebraicGeometry.Stack.HasFiniteInertia.finite_aut_spec_field`: finite inertia and
  finite diagonal implications, separated-scheme equivalences, and finiteness of field-valued
  automorphism groups `Finite (Aut x)`.
- `PaperLib.AlgebraicGeometry.Stack.IsCoarseModuliAlgSpace.comp_isoOfIsCoarseModuliAlgSpace_hom`,
  `PaperLib.AlgebraicGeometry.Stack.IsCoarseModuliAlgSpace.isoOfIsCoarseModuliAlgSpace_unique`,
  `PaperLib.AlgebraicGeometry.Stack.IsCoarseModuliAlgSpace.of_iso`,
  `PaperLib.AlgebraicGeometry.Stack.IsCoarseModuliAlgSpace.bijective_isSpecAlgClosedField`,
  `PaperLib.AlgebraicGeometry.Stack.IsCoarseModuliAlgSpace.existsUnique_scheme_factor`,
  `PaperLib.AlgebraicGeometry.Stack.isCoarseModuliAlgSpace_discrete_of_isAlgebraicSpace`,
  `PaperLib.AlgebraicGeometry.Stack.isCoarseModuliAlgSpace_discrete_yoneda`: uniqueness up to
  unique isomorphism, geometric-point bijectivity, scheme factorization, and discrete base cases.

## References

- M. Artin, *Versal deformations and algebraic stacks*, *Invent. Math.* **27** (1974), 165–189,
  `doi:10.1007/bf01390174`.
- P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*,
  *Publ. Math. IHÉS* **36** (1969), 75–109, `doi:10.1007/bf02684599`.
- S. Keel and S. Mori, *Quotients by groupoids*, *Ann. of Math.* (2) **145** (1997), 193–213,
  `doi:10.2307/2951828`.
- G. Laumon and L. Moret-Bailly, *Champs algébriques*, Ergeb. Math. Grenzgeb. (3) **39**,
  Springer-Verlag, Berlin, 2000, ISBN `9783540657613`, `doi:10.1007/978-3-540-24899-6`.
- M. Olsson, *Algebraic Spaces and Stacks*, Amer. Math. Soc. Colloq. Publ. **62**, Amer. Math.
  Soc., Providence, RI, 2016, ISBN `9781470427986`, `doi:10.1090/coll/062`.
- A. Vistoli, *Intersection theory on algebraic stacks and on their moduli spaces*,
  *Invent. Math.* **97** (1989), 613–670, `doi:10.1007/bf01388892`.
-/

public section

/-! ### 1. 2-Fiber Product Presheaves (`TwoFiberPoint`, `twoFiberPresheaf`) -/

open CategoryTheory Limits Opposite

namespace PaperLib.AlgebraicGeometry.Stack

open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open _root_.CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open PaperLib.CategoryTheory (IsCoarseModuli)
open PaperLib.CategoryTheory.Pseudofunctor (IsInGroupoids isoClassPresheaf IsoClass)
open PaperLib.AlgebraicGeometry (isSpecAlgClosedField)
open scoped PaperLib.CategoryTheory.Pseudofunctor

universe u

attribute [local instance] uliftCategory

private lemma pullHom_eq_of_eq {𝒳 : SchPseudofunctor.{u}} {X₁ X₂ Y Y' : Scheme.{u}}
    {M₁ : 𝒳.obj (.mk (op X₁))} {M₂ : 𝒳.obj (.mk (op X₂))}
    {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (φ : (𝒳.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (𝒳.map f₂.op.toLoc).toFunctor.obj M₂)
    (g : Y' ⟶ Y) {gf₁ gf₁' : Y' ⟶ X₁} {gf₂ gf₂' : Y' ⟶ X₂}
    (h₁ : gf₁ = gf₁') (h₂ : gf₂ = gf₂')
    (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    pullHom φ g gf₁ gf₂ hgf₁ hgf₂ =
      eqToHom (by rw [h₁]) ≫ pullHom φ g gf₁' gf₂' (hgf₁.trans h₁) (hgf₂.trans h₂) ≫
        eqToHom (by rw [h₂]) := by
  subst h₁; subst h₂; simp

private lemma mapComp'_hom_eq_of_eq {𝒳 : SchPseudofunctor.{u}} {X Y Z : Scheme.{u}}
    (M : 𝒳.obj (.mk (op X))) (f : Y ⟶ X) (g : Z ⟶ Y) {gf gf' : Z ⟶ X}
    (h : gf = gf') (hgf : g ≫ f = gf) :
    (𝒳.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc (by rw [← hgf]; rfl)).hom.toNatTrans.app M =
      eqToHom (by rw [h]) ≫
        (𝒳.mapComp' f.op.toLoc g.op.toLoc gf'.op.toLoc
          (by rw [← h, ← hgf]; rfl)).hom.toNatTrans.app M := by
  subst h; simp

private lemma mapComp'_inv_eq_of_eq {𝒳 : SchPseudofunctor.{u}} {X Y Z : Scheme.{u}}
    (M : 𝒳.obj (.mk (op X))) (f : Y ⟶ X) (g : Z ⟶ Y) {gf gf' : Z ⟶ X}
    (h : gf = gf') (hgf : g ≫ f = gf) :
    (𝒳.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc (by rw [← hgf]; rfl)).inv.toNatTrans.app M =
      (𝒳.mapComp' f.op.toLoc g.op.toLoc gf'.op.toLoc
        (by rw [← h, ← hgf]; rfl)).inv.toNatTrans.app M ≫ eqToHom (by rw [h]) := by
  subst h; simp

private lemma mapComp'_inv_comp_hom_of_eq {𝒳 : SchPseudofunctor.{u}} {X Y Z : Scheme.{u}}
    (M : 𝒳.obj (.mk (op X))) (f : Y ⟶ X) {g g' : Z ⟶ Y} (h : g = g') (gf : Z ⟶ X)
    (hgf : g ≫ f = gf) (hgf' : g' ≫ f = gf) :
    (𝒳.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc (by rw [← hgf]; rfl)).inv.toNatTrans.app M ≫
      (𝒳.mapComp' f.op.toLoc g'.op.toLoc gf.op.toLoc (by rw [← hgf']; rfl)).hom.toNatTrans.app M =
      eqToHom (by rw [h]) := by
  subst h; simp [← Cat.Hom₂.comp_app]

private lemma totalHomPresheaf_ext {𝒳 : SchPseudofunctor.{u}} {S T : Scheme.{u}}
    {u v : 𝒳.obj (.mk (op S))} {p q : (totalHomPresheaf 𝒳 u v).obj (op T)}
    (h₁ : p.1 = q.1)
    (h₂ : p.2 = eqToHom (by rw [h₁]) ≫ q.2 ≫ eqToHom (by rw [h₁])) :
    p = q := by
  rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩; dsimp only at h₁ h₂; subst h₁
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h₂
  exact congrArg (Sigma.mk p₁) h₂

/-- A `T`-point of the 2-fiber product `U ×_𝒳 V` of `u ∈ 𝒳(U)` and `v ∈ 𝒳(V)`: morphisms
`fst : T ⟶ U`, `snd : T ⟶ V`, and a coherence isomorphism `fst^* u ≅ snd^* v` in `𝒳(T)`. -/
structure TwoFiberPoint (𝒳 : SchPseudofunctor.{u}) {U V : Scheme.{u}}
    (u : 𝒳.obj (.mk (op U))) (v : 𝒳.obj (.mk (op V))) (T : Scheme.{u}) : Type u where
  /-- First projection morphism `T ⟶ U`. -/
  fst : T ⟶ U
  /-- Second projection morphism `T ⟶ V`. -/
  snd : T ⟶ V
  /-- Coherence isomorphism `fst^* u ≅ snd^* v` in the fiber category `𝒳(T)`. -/
  iso : (𝒳.map fst.op.toLoc).toFunctor.obj u ≅ (𝒳.map snd.op.toLoc).toFunctor.obj v

/-- Extensionality for `TwoFiberPoint`. -/
theorem TwoFiberPoint.ext {𝒳 : SchPseudofunctor.{u}} {U V T : Scheme.{u}}
    {u : 𝒳.obj (.mk (op U))} {v : 𝒳.obj (.mk (op V))}
    {x y : TwoFiberPoint 𝒳 u v T} (hfst : x.fst = y.fst) (hsnd : x.snd = y.snd)
    (hiso : x.iso.hom = eqToHom (by rw [hfst]) ≫ y.iso.hom ≫ eqToHom (by rw [hsnd])) :
    x = y := by
  rcases x with ⟨xf, xs, xi⟩; rcases y with ⟨yf, ys, yi⟩
  dsimp only at hfst hsnd hiso; subst hfst; subst hsnd
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hiso
  exact congrArg (TwoFiberPoint.mk xf xs) (Iso.ext hiso)

/-- The **2-fiber product presheaf** `U ×_𝒳 V : SchemePresheaf.{u}` sending `T` to
`TwoFiberPoint 𝒳 u v T`, with pullback along morphisms of schemes defined via `pullHom`. -/
@[expose] def twoFiberPresheaf (𝒳 : SchPseudofunctor.{u}) {U V : Scheme.{u}}
    (u : 𝒳.obj (.mk (op U))) (v : 𝒳.obj (.mk (op V))) : SchemePresheaf.{u} where
  obj T := TwoFiberPoint 𝒳 u v T.unop
  map {_ _} f := ↾fun x ↦
    { fst := f.unop ≫ x.fst
      snd := f.unop ≫ x.snd
      iso :=
        { hom := pullHom x.iso.hom f.unop (f.unop ≫ x.fst) (f.unop ≫ x.snd)
          inv := pullHom x.iso.inv f.unop (f.unop ≫ x.snd) (f.unop ≫ x.fst)
          hom_inv_id := by
            rw [← pullHom_comp x.iso.hom x.iso.inv f.unop
              (f.unop ≫ x.fst) (f.unop ≫ x.snd) (f.unop ≫ x.fst),
              x.iso.hom_inv_id, pullHom_id_hom f.unop (f.unop ≫ x.fst)]
          inv_hom_id := by
            rw [← pullHom_comp x.iso.inv x.iso.hom f.unop
              (f.unop ≫ x.snd) (f.unop ≫ x.fst) (f.unop ≫ x.snd),
              x.iso.inv_hom_id, pullHom_id_hom f.unop (f.unop ≫ x.snd)] } }
  map_id _ := by
    ext x
    refine TwoFiberPoint.ext (Category.id_comp x.fst) (Category.id_comp x.snd) ?_
    change pullHom x.iso.hom (𝟙 _) (𝟙 _ ≫ x.fst) (𝟙 _ ≫ x.snd) =
      eqToHom _ ≫ x.iso.hom ≫ eqToHom _
    rw [pullHom_eq_of_eq x.iso.hom (𝟙 _) (Category.id_comp x.fst) (Category.id_comp x.snd) rfl rfl]
    simp
  map_comp f g := by
    ext x
    refine TwoFiberPoint.ext (Category.assoc g.unop f.unop x.fst)
      (Category.assoc g.unop f.unop x.snd) ?_
    change pullHom x.iso.hom (g.unop ≫ f.unop) ((g.unop ≫ f.unop) ≫ x.fst)
      ((g.unop ≫ f.unop) ≫ x.snd) = eqToHom _ ≫
      pullHom (pullHom x.iso.hom f.unop (f.unop ≫ x.fst) (f.unop ≫ x.snd)) g.unop
        (g.unop ≫ f.unop ≫ x.fst) (g.unop ≫ f.unop ≫ x.snd) ≫ eqToHom _
    rw [pullHom_eq_of_eq x.iso.hom (g.unop ≫ f.unop)
      (Category.assoc g.unop f.unop x.fst) (Category.assoc g.unop f.unop x.snd) rfl rfl]
    simp [pullHom_pullHom]

/-- Defining equation for `twoFiberPresheaf`. -/
theorem twoFiberPresheaf_def (𝒳 : SchPseudofunctor.{u}) {U V : Scheme.{u}}
    (u : 𝒳.obj (.mk (op U))) (v : 𝒳.obj (.mk (op V))) :
    twoFiberPresheaf 𝒳 u v =
      { obj := fun T ↦ TwoFiberPoint 𝒳 u v T.unop
        map := (twoFiberPresheaf 𝒳 u v).map
        map_id := (twoFiberPresheaf 𝒳 u v).map_id
        map_comp := (twoFiberPresheaf 𝒳 u v).map_comp } := rfl

/-- Object evaluation of `twoFiberPresheaf 𝒳 u v`. -/
@[simp, grind =] theorem twoFiberPresheaf_obj (𝒳 : SchPseudofunctor.{u}) {U V : Scheme.{u}}
    (u : 𝒳.obj (.mk (op U))) (v : 𝒳.obj (.mk (op V))) (T : Scheme.{u}ᵒᵖ) :
    (twoFiberPresheaf 𝒳 u v).obj T = TwoFiberPoint 𝒳 u v T.unop := rfl

/-- Action of `twoFiberPresheaf 𝒳 u v` on the `fst` coordinate of a `TwoFiberPoint`. -/
@[simp, grind =] theorem twoFiberPresheaf_map_fst (𝒳 : SchPseudofunctor.{u}) {U V : Scheme.{u}}
    (u : 𝒳.obj (.mk (op U))) (v : 𝒳.obj (.mk (op V))) {T₁ T₂ : Scheme.{u}ᵒᵖ} (f : T₁ ⟶ T₂)
    (x : TwoFiberPoint 𝒳 u v T₁.unop) :
    (dsimp% (twoFiberPresheaf 𝒳 u v).map f x).fst = f.unop ≫ x.fst := rfl

/-- Action of `twoFiberPresheaf 𝒳 u v` on the `snd` coordinate of a `TwoFiberPoint`. -/
@[simp, grind =] theorem twoFiberPresheaf_map_snd (𝒳 : SchPseudofunctor.{u}) {U V : Scheme.{u}}
    (u : 𝒳.obj (.mk (op U))) (v : 𝒳.obj (.mk (op V))) {T₁ T₂ : Scheme.{u}ᵒᵖ} (f : T₁ ⟶ T₂)
    (x : TwoFiberPoint 𝒳 u v T₁.unop) :
    (dsimp% (twoFiberPresheaf 𝒳 u v).map f x).snd = f.unop ≫ x.snd := rfl

/-- First projection `U ×_𝒳 V ⟶ h_U` from the 2-fiber product presheaf. -/
@[expose] def twoFiberFst (𝒳 : SchPseudofunctor.{u}) {U V : Scheme.{u}}
    (u : 𝒳.obj (.mk (op U))) (v : 𝒳.obj (.mk (op V))) :
    twoFiberPresheaf 𝒳 u v ⟶ yoneda.obj U where
  app _ := ↾fun x ↦ x.fst
  naturality {_ _} _ := by ext x; rfl

/-- Component evaluation of `twoFiberFst`. -/
@[simp, grind =] theorem twoFiberFst_app_apply (𝒳 : SchPseudofunctor.{u}) {U V : Scheme.{u}}
    (u : 𝒳.obj (.mk (op U))) (v : 𝒳.obj (.mk (op V))) (T : Scheme.{u}ᵒᵖ)
    (x : TwoFiberPoint 𝒳 u v T.unop) : dsimp% (twoFiberFst 𝒳 u v).app T x = x.fst := rfl

/-- Second projection `U ×_𝒳 V ⟶ h_V` from the 2-fiber product presheaf. -/
@[expose] def twoFiberSnd (𝒳 : SchPseudofunctor.{u}) {U V : Scheme.{u}}
    (u : 𝒳.obj (.mk (op U))) (v : 𝒳.obj (.mk (op V))) :
    twoFiberPresheaf 𝒳 u v ⟶ yoneda.obj V where
  app _ := ↾fun x ↦ x.snd
  naturality {_ _} _ := by ext x; rfl

/-- Component evaluation of `twoFiberSnd`. -/
@[simp, grind =] theorem twoFiberSnd_app_apply (𝒳 : SchPseudofunctor.{u}) {U V : Scheme.{u}}
    (u : 𝒳.obj (.mk (op U))) (v : 𝒳.obj (.mk (op V))) (T : Scheme.{u}ᵒᵖ)
    (x : TwoFiberPoint 𝒳 u v T.unop) : dsimp% (twoFiberSnd 𝒳 u v).app T x = x.snd := rfl

/-- When `𝒳` is fibered in groupoids, the 2-fiber product presheaf `twoFiberPresheaf 𝒳 u v` is
canonically isomorphic to `totalHomPresheaf 𝒳 (p₁^* u) (p₂^* v)` over `U ⨯ V`. -/
@[expose] noncomputable def twoFiberPresheafIsoTotalHom (𝒳 : SchPseudofunctor.{u})
    [IsInGroupoids 𝒳] {U V : Scheme.{u}}
    (u : 𝒳.obj (.mk (op U))) (v : 𝒳.obj (.mk (op V))) :
    twoFiberPresheaf 𝒳 u v ≅
      totalHomPresheaf 𝒳
        ((𝒳.map Limits.prod.fst.op.toLoc).toFunctor.obj u)
        ((𝒳.map Limits.prod.snd.op.toLoc).toFunctor.obj v) :=
  (NatIso.ofComponents
    (F := totalHomPresheaf 𝒳
      ((𝒳.map (Limits.prod.fst (X := U) (Y := V)).op.toLoc).toFunctor.obj u)
      ((𝒳.map (Limits.prod.snd (X := U) (Y := V)).op.toLoc).toFunctor.obj v))
    (G := twoFiberPresheaf 𝒳 u v)
    (fun T ↦ Equiv.toIso
      { toFun := fun (y : Σ p : T.unop ⟶ U ⨯ V, _) ↦
          let e₁ := (Cat.Hom.toNatIso (𝒳.mapComp' (Limits.prod.fst (X := U) (Y := V)).op.toLoc
            y.1.op.toLoc (y.1 ≫ Limits.prod.fst).op.toLoc rfl)).app u
          let e₂ := (Cat.Hom.toNatIso (𝒳.mapComp' (Limits.prod.snd (X := U) (Y := V)).op.toLoc
            y.1.op.toLoc (y.1 ≫ Limits.prod.snd).op.toLoc rfl)).app v
          { fst := y.1 ≫ Limits.prod.fst
            snd := y.1 ≫ Limits.prod.snd
            iso := e₁ ≪≫ @asIso _ _ _ _ y.2 (IsGroupoid.all_isIso y.2) ≪≫ e₂.symm }
        invFun := fun (x : TwoFiberPoint 𝒳 u v T.unop) ↦
          let q : T.unop ⟶ U ⨯ V := prod.lift x.fst x.snd
          let e₁ := (Cat.Hom.toNatIso (𝒳.mapComp' (Limits.prod.fst (X := U) (Y := V)).op.toLoc
            q.op.toLoc x.fst.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, prod.lift_fst]))).app u
          let e₂ := (Cat.Hom.toNatIso (𝒳.mapComp' (Limits.prod.snd (X := U) (Y := V)).op.toLoc
            q.op.toLoc x.snd.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, prod.lift_snd]))).app v
          ⟨q, e₁.inv ≫ x.iso.hom ≫ e₂.hom⟩
        left_inv := fun (y : Σ p : T.unop ⟶ U ⨯ V, _) ↦ by
          have hq : prod.lift (y.1 ≫ Limits.prod.fst) (y.1 ≫ Limits.prod.snd) = y.1 := by
            apply prod.hom_ext <;> simp
          refine totalHomPresheaf_ext hq ?_
          dsimp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, Iso.app_hom, Iso.app_inv,
            Cat.Hom.toNatIso]
          simp only [← Category.assoc]
          rw [mapComp'_inv_comp_hom_of_eq u Limits.prod.fst hq (y.1 ≫ Limits.prod.fst)
            (prod.lift_fst _ _) rfl]
          simp only [Category.assoc]
          rw [mapComp'_inv_comp_hom_of_eq v Limits.prod.snd hq.symm (y.1 ≫ Limits.prod.snd)
            rfl (prod.lift_snd _ _)]
        right_inv := fun (x : TwoFiberPoint 𝒳 u v T.unop) ↦ by
          refine TwoFiberPoint.ext (prod.lift_fst x.fst x.snd) (prod.lift_snd x.fst x.snd) ?_
          dsimp only [Iso.trans_hom, Iso.symm_hom, asIso, Iso.app_hom, Iso.app_inv,
            Cat.Hom.toNatIso]
          rw [mapComp'_hom_eq_of_eq u Limits.prod.fst (prod.lift x.fst x.snd)
              (prod.lift_fst x.fst x.snd) rfl,
            mapComp'_inv_eq_of_eq v Limits.prod.snd (prod.lift x.fst x.snd)
              (prod.lift_snd x.fst x.snd) rfl]
          simp only [Category.assoc, ← Cat.Hom₂.comp_app_assoc, Iso.hom_inv_id,
            Cat.Hom₂.id_app, Category.id_comp] })
    (fun {T₁ T₂} f ↦ by
      ext (y : Σ p : T₁.unop ⟶ U ⨯ V, _)
      refine TwoFiberPoint.ext (Category.assoc f.unop y.1 Limits.prod.fst)
        (Category.assoc f.unop y.1 Limits.prod.snd) ?_
      change (𝒳.mapComp' (Limits.prod.fst (X := U) (Y := V)).op.toLoc (f.unop ≫ y.1).op.toLoc
            ((f.unop ≫ y.1) ≫ Limits.prod.fst).op.toLoc rfl).hom.toNatTrans.app u ≫
          pullHom y.2 f.unop (f.unop ≫ y.1) (f.unop ≫ y.1) ≫
          (𝒳.mapComp' (Limits.prod.snd (X := U) (Y := V)).op.toLoc (f.unop ≫ y.1).op.toLoc
            ((f.unop ≫ y.1) ≫ Limits.prod.snd).op.toLoc rfl).inv.toNatTrans.app v =
        eqToHom _ ≫
          pullHom ((𝒳.mapComp' (Limits.prod.fst (X := U) (Y := V)).op.toLoc y.1.op.toLoc
              (y.1 ≫ Limits.prod.fst).op.toLoc rfl).hom.toNatTrans.app u ≫
            y.2 ≫ (𝒳.mapComp' (Limits.prod.snd (X := U) (Y := V)).op.toLoc y.1.op.toLoc
              (y.1 ≫ Limits.prod.snd).op.toLoc rfl).inv.toNatTrans.app v)
            f.unop (f.unop ≫ y.1 ≫ Limits.prod.fst) (f.unop ≫ y.1 ≫ Limits.prod.snd) ≫ eqToHom _
      rw [mapComp'_hom_eq_of_eq u Limits.prod.fst (f.unop ≫ y.1)
          (Category.assoc f.unop y.1 Limits.prod.fst) rfl,
        mapComp'_inv_eq_of_eq v Limits.prod.snd (f.unop ≫ y.1)
          (Category.assoc f.unop y.1 Limits.prod.snd) rfl]
      dsimp only [pullHom]
      simp only [Category.assoc, Functor.map_comp]
      rw [𝒳.mapComp'₀₂₃_hom_comp_mapComp'_hom_whiskerRight_app_assoc
        (Limits.prod.fst (X := U) (Y := V)).op.toLoc y.1.op.toLoc f.unop.op.toLoc
        (y.1 ≫ Limits.prod.fst).op.toLoc (f.unop ≫ y.1).op.toLoc
        (f.unop ≫ y.1 ≫ Limits.prod.fst).op.toLoc rfl rfl
        (by simp only [← Quiver.Hom.comp_toLoc, ← op_comp]),
        𝒳.mapComp'_inv_whiskerRight_mapComp'₀₂₃_inv_app_assoc
        (Limits.prod.snd (X := U) (Y := V)).op.toLoc y.1.op.toLoc f.unop.op.toLoc
        (y.1 ≫ Limits.prod.snd).op.toLoc (f.unop ≫ y.1).op.toLoc
        (f.unop ≫ y.1 ≫ Limits.prod.snd).op.toLoc rfl rfl
        (by simp only [← Quiver.Hom.comp_toLoc, ← op_comp])]
      rfl)).symm

/-- If `𝒳` is fibered in groupoids with algebraic-space-representable diagonal, then every
2-fiber product presheaf `twoFiberPresheaf 𝒳 u v` is an algebraic space. -/
theorem HasAlgSpaceDiagonal.isAlgebraicSpace_twoFiberPresheaf {𝒳 : SchPseudofunctor.{u}}
    [IsInGroupoids 𝒳] (h : HasAlgSpaceDiagonal 𝒳) {U V : Scheme.{u}}
    (u : 𝒳.obj (.mk (op U))) (v : 𝒳.obj (.mk (op V))) :
    IsAlgebraicSpace (twoFiberPresheaf 𝒳 u v) :=
  IsAlgebraicSpace.of_iso (twoFiberPresheafIsoTotalHom 𝒳 u v).symm
    (h.isAlgebraicSpace_totalHomPresheaf _ _)

/-- If `𝒳` is fibered in groupoids with scheme-representable diagonal, then every 2-fiber product
presheaf `twoFiberPresheaf 𝒳 u v` is representable by a scheme. -/
theorem HasSchemeRepresentableDiagonal.isRepresentable_twoFiberPresheaf {𝒳 : SchPseudofunctor.{u}}
    [IsInGroupoids 𝒳] (h : HasSchemeRepresentableDiagonal 𝒳) {U V : Scheme.{u}}
    (u : 𝒳.obj (.mk (op U))) (v : 𝒳.obj (.mk (op V))) :
    (twoFiberPresheaf 𝒳 u v).IsRepresentable :=
  have := h.isRepresentable_totalHomPresheaf
    ((𝒳.map Limits.prod.fst.op.toLoc).toFunctor.obj u)
    ((𝒳.map Limits.prod.snd.op.toLoc).toFunctor.obj v)
  Functor.IsRepresentable.mk'
    ((totalHomPresheaf 𝒳 _ _).reprW ≪≫ (twoFiberPresheafIsoTotalHom 𝒳 u v).symm)

/-- For `discreteSchPseudofunctor F`, whenever `u` is relatively representable, the 2-fiber product
`twoFiberPresheaf (discreteSchPseudofunctor F) u v` is isomorphic to the representable fiber
product `yoneda.obj (hrep.pullback (yonedaEquiv.symm v.down.as))`. -/
@[expose] noncomputable def twoFiberPresheafDiscreteIso (F : SchemePresheaf.{u}) {U V : Scheme.{u}}
    (u : (discreteSchPseudofunctor F).obj (.mk (op U)))
    (v : (discreteSchPseudofunctor F).obj (.mk (op V)))
    (hrep : yoneda.relativelyRepresentable (yonedaEquiv.symm u.down.as)) :
    twoFiberPresheaf (discreteSchPseudofunctor F) u v ≅
      yoneda.obj (hrep.pullback (yonedaEquiv.symm v.down.as)) :=
  let gu : yoneda.obj U ⟶ F := yonedaEquiv.symm u.down.as
  let gv : yoneda.obj V ⟶ F := yonedaEquiv.symm v.down.as
  NatIso.ofComponents (F := twoFiberPresheaf (discreteSchPseudofunctor F) u v)
    (G := yoneda.obj (hrep.pullback (yonedaEquiv.symm v.down.as)))
    (fun T ↦ Equiv.toIso
      { toFun := fun (x : TwoFiberPoint (discreteSchPseudofunctor F) u v T.unop) ↦
          hrep.lift' x.fst x.snd (by
            apply yonedaEquiv.injective
            rw [← yonedaEquiv_naturality, ← yonedaEquiv_naturality]
            have h := Discrete.eq_of_hom (x.iso.hom : Discrete.mk (F.map x.fst.op u.down.as) ⟶
              Discrete.mk (F.map x.snd.op v.down.as))
            simpa only [gu, gv, Equiv.apply_symm_apply, discreteSchPseudofunctor_map_obj_down_as]
              using h)
        invFun := fun k ↦
          { fst := k ≫ hrep.fst' gv, snd := k ≫ hrep.snd gv
            iso :=
              have heq : F.map (k ≫ hrep.fst' gv).op u.down.as =
                  F.map (k ≫ hrep.snd gv).op v.down.as := by
                have hmap : yoneda.map (k ≫ hrep.fst' gv) ≫ gu =
                    yoneda.map (k ≫ hrep.snd gv) ≫ gv := by
                  rw [Functor.map_comp, Category.assoc, hrep.map_fst' gv, hrep.w gv,
                    ← Functor.map_comp_assoc]
                have h1 := congrArg yonedaEquiv hmap
                rw [← yonedaEquiv_naturality, ← yonedaEquiv_naturality] at h1
                simpa only [gu, gv, Equiv.apply_symm_apply] using h1
              eqToIso (congrArg (fun x ↦ ULift.up (Discrete.mk x)) heq) }
        left_inv := fun (x : TwoFiberPoint (discreteSchPseudofunctor F) u v T.unop) ↦
          TwoFiberPoint.ext (hrep.lift'_fst _ _ _) (hrep.lift'_snd _ _ _)
            (@Subsingleton.elim (Discrete.mk _ ⟶ Discrete.mk _) inferInstance _ _)
        right_inv := fun k ↦ hrep.hom_ext' (hrep.lift'_fst _ _ _) (hrep.lift'_snd _ _ _) })
    (fun {_ _} f ↦ by
      ext (x : TwoFiberPoint (discreteSchPseudofunctor F) u v _)
      refine hrep.hom_ext' ?_ ?_
      · exact (hrep.lift'_fst (f.unop ≫ x.fst) (f.unop ≫ x.snd) _).trans
          ((Category.assoc f.unop _ _).trans
            (congrArg (f.unop ≫ ·) (hrep.lift'_fst x.fst x.snd _))).symm
      · exact (hrep.lift'_snd (f.unop ≫ x.fst) (f.unop ≫ x.snd) _).trans
          ((Category.assoc f.unop _ _).trans
            (congrArg (f.unop ≫ ·) (hrep.lift'_snd x.fst x.snd _))).symm)

/-- Compatibility of `twoFiberPresheafDiscreteIso` with the first projection `twoFiberFst`. -/
@[reassoc (attr := simp, grind =)]
theorem twoFiberPresheafDiscreteIso_inv_comp_twoFiberFst (F : SchemePresheaf.{u})
    {U V : Scheme.{u}} (u : (discreteSchPseudofunctor F).obj (.mk (op U)))
    (v : (discreteSchPseudofunctor F).obj (.mk (op V)))
    (hrep : yoneda.relativelyRepresentable (yonedaEquiv.symm u.down.as)) :
    (twoFiberPresheafDiscreteIso F u v hrep).inv ≫
        twoFiberFst (discreteSchPseudofunctor F) u v =
      yoneda.map (hrep.fst' (yonedaEquiv.symm v.down.as)) := by ext T k; rfl

/-- Compatibility of `twoFiberPresheafDiscreteIso` with the second projection `twoFiberSnd`. -/
@[reassoc (attr := simp, grind =)]
theorem twoFiberPresheafDiscreteIso_inv_comp_twoFiberSnd (F : SchemePresheaf.{u})
    {U V : Scheme.{u}} (u : (discreteSchPseudofunctor F).obj (.mk (op U)))
    (v : (discreteSchPseudofunctor F).obj (.mk (op V)))
    (hrep : yoneda.relativelyRepresentable (yonedaEquiv.symm u.down.as)) :
    (twoFiberPresheafDiscreteIso F u v hrep).inv ≫
        twoFiberSnd (discreteSchPseudofunctor F) u v =
      yoneda.map (hrep.snd (yonedaEquiv.symm v.down.as)) := by ext T k; rfl

/-! ### 2. Algebraic Stacks and Deligne–Mumford Stacks -/

/-- A scheme chart `u ∈ 𝒳(U)` is a **smooth atlas** of `𝒳` if every `U ×_𝒳 T` is an algebraic
space admitting an étale atlas `W ⟶ U ×_𝒳 T` with smooth surjective projection `W ⟶ T`. -/
@[mk_iff]
structure StackSmoothAtlas (𝒳 : SchPseudofunctor.{u}) {U : Scheme.{u}}
    (u : 𝒳.obj (.mk (op U))) : Prop where
  /-- Every 2-fiber product `U ×_𝒳 T` is an algebraic space. -/
  isAlgebraicSpace_twoFiber :
    ∀ ⦃T : Scheme.{u}⦄ (t : 𝒳.obj (.mk (op T))), IsAlgebraicSpace (twoFiberPresheaf 𝒳 u t)
  /-- Every `U ×_𝒳 T` admits an étale atlas with smooth surjective projection to `T`. -/
  exists_etaleAtlas_smooth_surjective :
    ∀ ⦃T : Scheme.{u}⦄ (t : 𝒳.obj (.mk (op T))),
      ∃ (W : Scheme.{u}) (a : yoneda.obj W ⟶ twoFiberPresheaf 𝒳 u t),
        EtaleAtlas a ∧
          Smooth (yoneda.preimage (a ≫ twoFiberSnd 𝒳 u t)) ∧
          Surjective (yoneda.preimage (a ≫ twoFiberSnd 𝒳 u t))

attribute [grind =] stackSmoothAtlas_iff

/-- A scheme chart `u ∈ 𝒳(U)` is an **étale atlas** of `𝒳` if every `U ×_𝒳 T` is an algebraic
space admitting an étale atlas `W ⟶ U ×_𝒳 T` with étale surjective projection `W ⟶ T`. -/
@[mk_iff]
structure StackEtaleAtlas (𝒳 : SchPseudofunctor.{u}) {U : Scheme.{u}}
    (u : 𝒳.obj (.mk (op U))) : Prop where
  /-- Every 2-fiber product `U ×_𝒳 T` is an algebraic space. -/
  isAlgebraicSpace_twoFiber :
    ∀ ⦃T : Scheme.{u}⦄ (t : 𝒳.obj (.mk (op T))), IsAlgebraicSpace (twoFiberPresheaf 𝒳 u t)
  /-- Every `U ×_𝒳 T` admits an étale atlas with étale surjective projection to `T`. -/
  exists_etaleAtlas_etale_surjective :
    ∀ ⦃T : Scheme.{u}⦄ (t : 𝒳.obj (.mk (op T))),
      ∃ (W : Scheme.{u}) (a : yoneda.obj W ⟶ twoFiberPresheaf 𝒳 u t),
        EtaleAtlas a ∧
          Etale (yoneda.preimage (a ≫ twoFiberSnd 𝒳 u t)) ∧
          Surjective (yoneda.preimage (a ≫ twoFiberSnd 𝒳 u t))

attribute [grind =] stackEtaleAtlas_iff

/-- Every étale atlas of a stack is a smooth atlas, since étale morphisms of schemes are smooth. -/
theorem StackEtaleAtlas.toStackSmoothAtlas {𝒳 : SchPseudofunctor.{u}} {U : Scheme.{u}}
    {u : 𝒳.obj (.mk (op U))} (hu : StackEtaleAtlas 𝒳 u) : StackSmoothAtlas 𝒳 u where
  isAlgebraicSpace_twoFiber := hu.isAlgebraicSpace_twoFiber
  exists_etaleAtlas_smooth_surjective _ t := by
    obtain ⟨W, a, ha, het, hsurj⟩ := hu.exists_etaleAtlas_etale_surjective t
    exact ⟨W, a, ha, inferInstance, hsurj⟩

/-- A scheme pseudofunctor `𝒳` is an **algebraic stack** (Artin stack) if it is an fppf stack in
groupoids with algebraic-space-representable diagonal and a smooth surjective atlas. -/
@[mk_iff]
structure IsAlgebraicStack (𝒳 : SchPseudofunctor.{u}) : Prop where
  /-- `𝒳` satisfies Artin's stack axiom `[0]` (stack in groupoids for `Scheme.fppfTopology`). -/
  artinStackAxiom : SatisfiesArtinStackAxiom 𝒳
  /-- The diagonal of `𝒳` is representable by algebraic spaces. -/
  algSpaceDiagonal : HasAlgSpaceDiagonal 𝒳
  /-- `𝒳` admits a smooth surjective atlas from a scheme. -/
  exists_smoothAtlas : ∃ (U : Scheme.{u}) (u : 𝒳.obj (.mk (op U))), StackSmoothAtlas 𝒳 u

attribute [grind =] isAlgebraicStack_iff

/-- A scheme pseudofunctor `𝒳` is a **Deligne–Mumford stack** if it is an fppf stack in groupoids
with algebraic-space-representable diagonal and an étale surjective atlas. -/
@[mk_iff]
structure IsDeligneMumfordStack (𝒳 : SchPseudofunctor.{u}) : Prop where
  /-- `𝒳` satisfies Artin's stack axiom `[0]` (stack in groupoids for `Scheme.fppfTopology`). -/
  artinStackAxiom : SatisfiesArtinStackAxiom 𝒳
  /-- The diagonal of `𝒳` is representable by algebraic spaces. -/
  algSpaceDiagonal : HasAlgSpaceDiagonal 𝒳
  /-- `𝒳` admits an étale surjective atlas from a scheme. -/
  exists_etaleAtlas : ∃ (U : Scheme.{u}) (u : 𝒳.obj (.mk (op U))), StackEtaleAtlas 𝒳 u

attribute [grind =] isDeligneMumfordStack_iff

/-- Every Deligne–Mumford stack is an algebraic stack. -/
theorem IsDeligneMumfordStack.toIsAlgebraicStack {𝒳 : SchPseudofunctor.{u}}
    (h𝒳 : IsDeligneMumfordStack 𝒳) : IsAlgebraicStack 𝒳 where
  artinStackAxiom := h𝒳.artinStackAxiom
  algSpaceDiagonal := h𝒳.algSpaceDiagonal
  exists_smoothAtlas := by
    obtain ⟨U, u, hu⟩ := h𝒳.exists_etaleAtlas; exact ⟨U, u, hu.toStackSmoothAtlas⟩

private lemma exists_etaleAtlas_discrete_of_presheaf {P : MorphismProperty Scheme.{u}}
    {F : SchemePresheaf.{u}} {U : Scheme.{u}} {a : yoneda.obj U ⟶ F}
    (hP : MorphismProperty.presheaf P a) (hsurj : MorphismProperty.presheaf @Surjective a)
    {T : Scheme.{u}} (t : (discreteSchPseudofunctor F).obj (.mk (op T))) :
    let u : (discreteSchPseudofunctor F).obj (.mk (op U)) := ULift.up (Discrete.mk (yonedaEquiv a))
    IsAlgebraicSpace (twoFiberPresheaf (discreteSchPseudofunctor F) u t) ∧
      ∃ (W : Scheme.{u}) (b : yoneda.obj W ⟶ twoFiberPresheaf (discreteSchPseudofunctor F) u t),
        EtaleAtlas b ∧
          P (yoneda.preimage (b ≫ twoFiberSnd (discreteSchPseudofunctor F) u t)) ∧
          Surjective (yoneda.preimage (b ≫ twoFiberSnd (discreteSchPseudofunctor F) u t)) := by
  intro u
  have hu_eq : yonedaEquiv.symm u.down.as = a := Equiv.symm_apply_apply yonedaEquiv a
  have hrep : yoneda.relativelyRepresentable (yonedaEquiv.symm u.down.as) := hu_eq.symm ▸ hP.rep
  let e := twoFiberPresheafDiscreteIso F u t hrep
  have hpb : IsPullback (hrep.fst (yonedaEquiv.symm t.down.as))
      (yoneda.map (hrep.snd (yonedaEquiv.symm t.down.as))) a (yonedaEquiv.symm t.down.as) := by
    rw [← hu_eq]; exact hrep.isPullback (yonedaEquiv.symm t.down.as)
  refine ⟨IsAlgebraicSpace.of_iso e.symm (IsAlgebraicSpace.yoneda_obj _),
    hrep.pullback (yonedaEquiv.symm t.down.as), e.inv, EtaleAtlas.of_isIso e.inv, ?_, ?_⟩
  · rw [twoFiberPresheafDiscreteIso_inv_comp_twoFiberSnd F u t hrep, yoneda.preimage_map]
    exact hP.property (yonedaEquiv.symm t.down.as) _ _ hpb
  · rw [twoFiberPresheafDiscreteIso_inv_comp_twoFiberSnd F u t hrep, yoneda.preimage_map]
    exact hsurj.property (yonedaEquiv.symm t.down.as) _ _ hpb

/-- A smooth atlas `a : h_U ⟶ F` induces a `StackSmoothAtlas` of `discreteSchPseudofunctor F`. -/
theorem SmoothAtlas.toStackSmoothAtlas_discrete {F : SchemePresheaf.{u}} {U : Scheme.{u}}
    {a : yoneda.obj U ⟶ F} (ha : SmoothAtlas a) :
    StackSmoothAtlas (discreteSchPseudofunctor F) (ULift.up (Discrete.mk (yonedaEquiv a))) :=
  ⟨fun _ t ↦ (exists_etaleAtlas_discrete_of_presheaf ha.smooth ha.surjective t).1,
   fun _ t ↦ (exists_etaleAtlas_discrete_of_presheaf ha.smooth ha.surjective t).2⟩

/-- An étale atlas `a : h_U ⟶ F` induces a `StackEtaleAtlas` of `discreteSchPseudofunctor F`. -/
theorem stackEtaleAtlas_discrete_of_etaleAtlas {F : SchemePresheaf.{u}} {U : Scheme.{u}}
    {a : yoneda.obj U ⟶ F} (ha : EtaleAtlas a) :
    StackEtaleAtlas (discreteSchPseudofunctor F) (ULift.up (Discrete.mk (yonedaEquiv a))) :=
  ⟨fun _ t ↦ (exists_etaleAtlas_discrete_of_presheaf ha.etale ha.surjective t).1,
   fun _ t ↦ (exists_etaleAtlas_discrete_of_presheaf ha.etale ha.surjective t).2⟩

/-- Every algebraic space defines a Deligne–Mumford stack via `discreteSchPseudofunctor`. -/
theorem isDeligneMumfordStack_discrete_of_isAlgebraicSpace {F : SchemePresheaf.{u}}
    (hF : IsAlgebraicSpace F) : IsDeligneMumfordStack (discreteSchPseudofunctor F) where
  artinStackAxiom := satisfiesArtinStackAxiom_discrete_of_isAlgebraicSpace hF
  algSpaceDiagonal :=
    (hasSchemeRepresentableDiagonal_discrete_of_isAlgebraicSpace hF).toHasAlgSpaceDiagonal
  exists_etaleAtlas := by
    obtain ⟨U, a, ha⟩ := hF.exists_etaleAtlas
    exact ⟨U, ULift.up (Discrete.mk (yonedaEquiv a)), stackEtaleAtlas_discrete_of_etaleAtlas ha⟩

/-- Every algebraic space defines an algebraic stack via `discreteSchPseudofunctor`. -/
theorem isAlgebraicStack_discrete_of_isAlgebraicSpace {F : SchemePresheaf.{u}}
    (hF : IsAlgebraicSpace F) : IsAlgebraicStack (discreteSchPseudofunctor F) :=
  (isDeligneMumfordStack_discrete_of_isAlgebraicSpace hF).toIsAlgebraicStack

/-- Every scheme defines a Deligne–Mumford stack via `discreteSchPseudofunctor (yoneda.obj X)`. -/
theorem isDeligneMumfordStack_discrete_yoneda (X : Scheme.{u}) :
    IsDeligneMumfordStack (discreteSchPseudofunctor (yoneda.obj X)) :=
  isDeligneMumfordStack_discrete_of_isAlgebraicSpace (IsAlgebraicSpace.yoneda_obj X)

/-- Every scheme defines an algebraic stack via `discreteSchPseudofunctor (yoneda.obj X)`. -/
theorem isAlgebraicStack_discrete_yoneda (X : Scheme.{u}) :
    IsAlgebraicStack (discreteSchPseudofunctor (yoneda.obj X)) :=
  (isDeligneMumfordStack_discrete_yoneda X).toIsAlgebraicStack

/-! ### 3. Finite Inertia, Finite Diagonal, and Finite Automorphism Groups -/

/-- Canonical structural projection `totalHomPresheaf 𝒳 x y ⟶ yoneda.obj S` sending `⟨p, φ⟩ ↦ p`. -/
@[expose] def totalHomProj (𝒳 : SchPseudofunctor.{u}) {S : Scheme.{u}}
    (x y : 𝒳.obj (.mk (op S))) : totalHomPresheaf 𝒳 x y ⟶ yoneda.obj S where
  app _ := ↾fun p ↦ p.1
  naturality {_ _} _ := by ext p; rfl

/-- Component evaluation of `totalHomProj`. -/
@[simp, grind =] theorem totalHomProj_app_apply (𝒳 : SchPseudofunctor.{u}) {S : Scheme.{u}}
    (x y : 𝒳.obj (.mk (op S))) (T : Scheme.{u}ᵒᵖ) (p : (totalHomPresheaf 𝒳 x y).obj T) :
    dsimp% (totalHomProj 𝒳 x y).app T p = p.1 := rfl

/-- A scheme pseudofunctor `𝒳` has **finite inertia** if every inertia presheaf
`totalHomPresheaf 𝒳 x x` is representable by a scheme finite over `S`. -/
@[mk_iff]
class HasFiniteInertia (𝒳 : SchPseudofunctor.{u}) : Prop where
  /-- Every inertia presheaf `totalHomPresheaf 𝒳 x x` is representable by a finite `S`-scheme. -/
  exists_finite_totalHom :
    ∀ ⦃S : Scheme.{u}⦄ (x : 𝒳.obj (.mk (op S))),
      ∃ (G : Scheme.{u}) (e : yoneda.obj G ≅ totalHomPresheaf 𝒳 x x),
        IsFinite (yoneda.preimage (e.hom ≫ totalHomProj 𝒳 x x))

attribute [grind =] hasFiniteInertia_iff

/-- A scheme pseudofunctor `𝒳` has **finite diagonal** if every total morphism presheaf
`totalHomPresheaf 𝒳 x y` is representable by a scheme finite over `S`. -/
@[mk_iff]
class HasFiniteDiagonal (𝒳 : SchPseudofunctor.{u}) : Prop where
  /-- Every `totalHomPresheaf 𝒳 x y` is representable by a finite `S`-scheme. -/
  exists_finite_totalHom :
    ∀ ⦃S : Scheme.{u}⦄ (x y : 𝒳.obj (.mk (op S))),
      ∃ (G : Scheme.{u}) (e : yoneda.obj G ≅ totalHomPresheaf 𝒳 x y),
        IsFinite (yoneda.preimage (e.hom ≫ totalHomProj 𝒳 x y))

attribute [grind =] hasFiniteDiagonal_iff

/-- Every pseudofunctor with finite diagonal has finite inertia. -/
theorem HasFiniteDiagonal.toHasFiniteInertia {𝒳 : SchPseudofunctor.{u}}
    (h : HasFiniteDiagonal 𝒳) : HasFiniteInertia 𝒳 where
  exists_finite_totalHom _ x := h.exists_finite_totalHom x x

/-- Automatic instance upgrading `HasFiniteDiagonal` to `HasFiniteInertia`. -/
instance (priority := 900) instHasFiniteInertiaOfHasFiniteDiagonal (𝒳 : SchPseudofunctor.{u})
    [h : HasFiniteDiagonal 𝒳] : HasFiniteInertia 𝒳 := h.toHasFiniteInertia

/-- Every pseudofunctor with finite diagonal has scheme-representable diagonal. -/
theorem HasFiniteDiagonal.toHasSchemeRepresentableDiagonal {𝒳 : SchPseudofunctor.{u}}
    (h : HasFiniteDiagonal 𝒳) : HasSchemeRepresentableDiagonal 𝒳 where
  isRepresentable_totalHomPresheaf _ x y := by
    obtain ⟨_, e, -⟩ := h.exists_finite_totalHom x y; exact Functor.IsRepresentable.mk' e

/-- Automatic instance upgrading `HasFiniteDiagonal` to `HasSchemeRepresentableDiagonal`. -/
instance (priority := 900) instHasSchemeRepresentableDiagonalOfHasFiniteDiagonal
    (𝒳 : SchPseudofunctor.{u}) [h : HasFiniteDiagonal 𝒳] :
    HasSchemeRepresentableDiagonal 𝒳 := h.toHasSchemeRepresentableDiagonal

/-- Every algebraic space has finite inertia as a discrete stack. -/
theorem hasFiniteInertia_discrete_of_isAlgebraicSpace {F : SchemePresheaf.{u}}
    (hF : IsAlgebraicSpace F) : HasFiniteInertia (discreteSchPseudofunctor F) where
  exists_finite_totalHom {S} x := by
    have hdiag : yoneda.relativelyRepresentable (diag F) :=
      representableDiagonal_iff_diag.mp hF.representableDiagonal
    let gx : yoneda.obj S ⟶ F := yonedaEquiv.symm x.down.as
    let gxx : yoneda.obj S ⟶ F ⨯ F := prod.lift gx gx
    have hw : gx ≫ diag F = yoneda.map (𝟙 S) ≫ gxx := by
      rw [yoneda.map_id, Category.id_comp]; apply prod.hom_ext <;> simp [gxx]
    have hfst_eq : hdiag.fst gxx = yoneda.map (hdiag.snd gxx) ≫ gx := by
      have h := congrArg (· ≫ prod.fst) (hdiag.w gxx)
      rwa [Category.assoc, prod.lift_fst, Category.comp_id, Category.assoc, prod.lift_fst] at h
    let sec : S ⟶ hdiag.pullback gxx := hdiag.lift gx (𝟙 S) hw
    have hsec_snd : sec ≫ hdiag.snd gxx = 𝟙 S := hdiag.lift_snd gx (𝟙 S) hw
    have hsnd_sec : hdiag.snd gxx ≫ sec = 𝟙 (hdiag.pullback gxx) := by
      refine hdiag.hom_ext ?_ (by rw [Category.assoc, hsec_snd, Category.comp_id, Category.id_comp])
      rw [Functor.map_comp, Category.assoc, hdiag.lift_fst gx (𝟙 S) hw, ← hfst_eq, yoneda.map_id,
        Category.id_comp]
    have : IsIso (hdiag.snd gxx) := ⟨⟨sec, hsnd_sec, hsec_snd⟩⟩
    let e : yoneda.obj (hdiag.pullback gxx) ≅
        totalHomPresheaf (discreteSchPseudofunctor F) x x :=
      NatIso.ofComponents
        (fun T ↦ Equiv.toIso
          { toFun := fun u ↦ ⟨u ≫ hdiag.snd gxx, 𝟙 _⟩
            invFun := fun p ↦ p.1 ≫ sec
            left_inv := fun u ↦ by dsimp only; rw [Category.assoc, hsnd_sec, Category.comp_id]
            right_inv := fun p ↦ totalHomPresheaf_discrete_ext
              (by dsimp only; rw [Category.assoc, hsec_snd, Category.comp_id]) })
        (fun {_ _} f ↦ by
          ext u
          exact totalHomPresheaf_discrete_ext (Category.assoc f.unop u (hdiag.snd gxx)).symm)
    refine ⟨hdiag.pullback gxx, e, ?_⟩
    have hcomp : e.hom ≫ totalHomProj (discreteSchPseudofunctor F) x x =
        yoneda.map (hdiag.snd gxx) := by ext T u; rfl
    rw [hcomp, yoneda.preimage_map]; infer_instance

/-- Every scheme has finite inertia as a discrete stack. -/
theorem hasFiniteInertia_discrete_yoneda (X : Scheme.{u}) :
    HasFiniteInertia (discreteSchPseudofunctor (yoneda.obj X)) :=
  hasFiniteInertia_discrete_of_isAlgebraicSpace (IsAlgebraicSpace.yoneda_obj X)

/-- Every separated scheme has finite diagonal as a discrete stack, since equalizers of morphisms
into a separated scheme are closed immersions and hence finite. -/
theorem hasFiniteDiagonal_discrete_yoneda_of_isSeparated (X : Scheme.{u}) [X.IsSeparated] :
    HasFiniteDiagonal (discreteSchPseudofunctor (yoneda.obj X)) where
  exists_finite_totalHom {S} x y := by
    let fx : S ⟶ X := x.down.as
    let fy : S ⟶ X := y.down.as
    let e : yoneda.obj (equalizer fx fy) ≅
        totalHomPresheaf (discreteSchPseudofunctor (yoneda.obj X)) x y :=
      NatIso.ofComponents
        (fun T ↦ Equiv.toIso
          { toFun := fun u ↦
              ⟨u ≫ equalizer.ι fx fy,
                (Discrete.eqToHom (by
                  change (u ≫ equalizer.ι fx fy) ≫ fx = (u ≫ equalizer.ι fx fy) ≫ fy
                  rw [Category.assoc, equalizer.condition, ← Category.assoc]) :
                  Discrete.mk _ ⟶ Discrete.mk _)⟩
            invFun := fun p ↦ equalizer.lift p.1
              (Discrete.eq_of_hom (p.2 : Discrete.mk (p.1 ≫ fx) ⟶ Discrete.mk (p.1 ≫ fy)))
            left_inv := fun u ↦ equalizer.hom_ext (equalizer.lift_ι _ _)
            right_inv := fun p ↦ totalHomPresheaf_discrete_ext (equalizer.lift_ι _ _) })
        (fun {_ _} f ↦ by
          ext u
          exact totalHomPresheaf_discrete_ext (Category.assoc f.unop u (equalizer.ι fx fy)).symm)
    refine ⟨equalizer fx fy, e, ?_⟩
    have hcomp : e.hom ≫ totalHomProj (discreteSchPseudofunctor (yoneda.obj X)) x y =
        yoneda.map (equalizer.ι fx fy) := by ext T u; rfl
    rw [hcomp, yoneda.preimage_map]; infer_instance

/-- **Finiteness of field-valued automorphism groups**: if `𝒳` has finite inertia, then for every
field `k` and every object `x ∈ 𝒳(Spec k)`, the automorphism group `Aut x` is finite. -/
theorem HasFiniteInertia.finite_aut_spec_field {𝒳 : SchPseudofunctor.{u}} [HasFiniteInertia 𝒳]
    (k : Type u) [Field k] (x : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))) :
    Finite (Aut x) := by
  let S : Scheme.{u} := Spec (CommRingCat.of k)
  obtain ⟨G, e, hf⟩ := HasFiniteInertia.exists_finite_totalHom (𝒳 := 𝒳) x
  let f : G ⟶ S := yoneda.preimage (e.hom ≫ totalHomProj 𝒳 x x)
  have : IsFinite f := hf
  have : IsAffine G := isAffine_of_isAffineHom f
  let g : Spec Γ(G, ⊤) ⟶ S := G.isoSpec.inv ≫ f
  have hg_fin : IsFinite g := inferInstance
  let φ : CommRingCat.of k ⟶ Γ(G, ⊤) := Spec.preimage g
  have hφ_map : Spec.map φ = g := Spec.map_preimage g
  have hφ_fin : φ.hom.Finite := (IsFinite.SpecMap_iff φ).mp (hφ_map.symm ▸ hg_fin)
  let := φ.hom.toAlgebra
  have : Module.Finite k Γ(G, ⊤) := RingHom.finite_algebraMap.mp hφ_fin
  have : IsArtinianRing Γ(G, ⊤) := isArtinian_of_tower k inferInstance
  let toPt (α : Aut x) : (totalHomPresheaf 𝒳 x x).obj (op S) :=
    ⟨𝟙 S, Pseudofunctor.presheafHomObjHomEquiv 𝒳 α.asIso.hom⟩
  let toSec (α : Aut x) : S ⟶ G := e.inv.app (op S) (toPt α)
  have hcancel (α : Aut x) : e.hom.app (op S) (toSec α) = toPt α :=
    congrArg (fun k' : (totalHomPresheaf 𝒳 x x).obj (op S) ⟶ (totalHomPresheaf 𝒳 x x).obj (op S) ↦
      k' (toPt α)) (NatTrans.congr_app e.inv_hom_id (op S))
  have htoSec_comp (α : Aut x) : toSec α ≫ f = 𝟙 S := by
    have hmap : yoneda.map f = e.hom ≫ totalHomProj 𝒳 x x := yoneda.map_preimage _
    have happ := congrArg (fun k' ↦ k'.app (op S) (toSec α)) hmap
    change toSec α ≫ f = (totalHomProj 𝒳 x x).app (op S) (e.hom.app (op S) (toSec α)) at happ
    rw [happ, hcancel α]; rfl
  let toRingHom (α : Aut x) : Γ(G, ⊤) →+* k := (Spec.preimage (toSec α ≫ G.isoSpec.hom)).hom
  have htoRingHom_comp (α : Aut x) (c : k) : toRingHom α (φ.hom c) = c := by
    have hcomp : (toSec α ≫ G.isoSpec.hom) ≫ Spec.map φ = 𝟙 S := by
      rw [hφ_map, Category.assoc, Iso.hom_inv_id_assoc G.isoSpec, htoSec_comp α]
    have hpre := congrArg Spec.preimage hcomp
    rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_id] at hpre
    exact congrArg (fun h : CommRingCat.of k ⟶ CommRingCat.of k ↦ h.hom c) hpre
  let ι : Aut x → PrimeSpectrum Γ(G, ⊤) :=
    fun α ↦ ⟨RingHom.ker (toRingHom α), RingHom.ker_isPrime (toRingHom α)⟩
  refine Finite.of_injective ι fun α₁ α₂ hker ↦ ?_
  have hker_eq : RingHom.ker (toRingHom α₁) = RingHom.ker (toRingHom α₂) :=
    congrArg PrimeSpectrum.asIdeal hker
  have hrh : toRingHom α₁ = toRingHom α₂ := by
    ext a
    have hmem : a - φ.hom (toRingHom α₁ a) ∈ RingHom.ker (toRingHom α₁) := by
      simp only [RingHom.mem_ker, map_sub, htoRingHom_comp α₁, sub_self]
    rw [hker_eq] at hmem
    simp only [RingHom.mem_ker, map_sub, htoRingHom_comp α₂, sub_eq_zero] at hmem
    exact hmem.symm
  have hpre_eq : Spec.preimage (toSec α₁ ≫ G.isoSpec.hom) =
      Spec.preimage (toSec α₂ ≫ G.isoSpec.hom) :=
    ConcreteCategory.hom_ext _ _ (RingHom.congr_fun hrh)
  have hsec_eq : toSec α₁ = toSec α₂ :=
    (cancel_mono G.isoSpec.hom).mp (Spec.preimage_injective hpre_eq)
  have hp_eq : toPt α₁ = toPt α₂ :=
    (hcancel α₁).symm.trans ((congrArg (e.hom.app (op S)) hsec_eq).trans (hcancel α₂))
  have hhom_eq : Pseudofunctor.presheafHomObjHomEquiv 𝒳 α₁.asIso.hom =
      Pseudofunctor.presheafHomObjHomEquiv 𝒳 α₂.asIso.hom :=
    eq_of_heq (Sigma.ext_iff.mp hp_eq).2
  exact Aut.ext (Iso.ext ((Pseudofunctor.presheafHomObjHomEquiv 𝒳).injective hhom_eq))

/-! ### 4. Separated Algebraic Spaces and Coarse Moduli Algebraic Spaces -/

/-- A presheaf `M : SchemePresheaf.{u}` (in particular an algebraic space) is **separated** if its
diagonal `diag M : M ⟶ M ⨯ M` is representable by closed immersions of schemes. -/
@[expose] def IsSeparatedAlgSpace (M : SchemePresheaf.{u}) : Prop :=
  MorphismProperty.presheaf @IsClosedImmersion (Limits.diag M)

/-- Unfolds `IsSeparatedAlgSpace M` to `MorphismProperty.presheaf @IsClosedImmersion (diag M)`. -/
theorem isSeparatedAlgSpace_def (M : SchemePresheaf.{u}) :
    IsSeparatedAlgSpace M = MorphismProperty.presheaf @IsClosedImmersion (Limits.diag M) := rfl

/-- Characterization of `IsSeparatedAlgSpace M` via closed immersion representability of `diag`. -/
@[grind =] theorem isSeparatedAlgSpace_iff (M : SchemePresheaf.{u}) :
    IsSeparatedAlgSpace M ↔ MorphismProperty.presheaf @IsClosedImmersion (Limits.diag M) := Iff.rfl

/-- Separatedness of algebraic spaces is invariant under isomorphism of presheaves. -/
theorem IsSeparatedAlgSpace.of_iso {M N : SchemePresheaf.{u}} (e : M ≅ N)
    (hM : IsSeparatedAlgSpace M) : IsSeparatedAlgSpace N := by
  rw [isSeparatedAlgSpace_iff] at hM ⊢
  have hdiag : Limits.diag N = e.inv ≫ Limits.diag M ≫ prod.map e.hom e.hom := by
    apply prod.hom_ext <;> simp
  rw [hdiag]
  have : IsIso (prod.map e.hom e.hom) := (prod.mapIso e e).isIso_hom
  have : (MorphismProperty.presheaf @IsClosedImmersion).RespectsIso :=
    MorphismProperty.relative_respectsIso _
  exact MorphismProperty.RespectsIso.precomp (MorphismProperty.presheaf @IsClosedImmersion)
    e.inv _ (MorphismProperty.RespectsIso.postcomp (MorphismProperty.presheaf @IsClosedImmersion)
      (prod.map e.hom e.hom) _ hM)

/-- The functor of points `yoneda.obj X` of a scheme `X` is a separated algebraic space if and only
if `X` is a separated scheme (`X.IsSeparated`). -/
@[simp, grind =] theorem isSeparatedAlgSpace_yoneda_iff (X : Scheme.{u}) :
    IsSeparatedAlgSpace (yoneda.obj X) ↔ X.IsSeparated := by
  rw [isSeparatedAlgSpace_iff, Scheme.isSeparated_iff_isClosedImmersion_prod_lift]
  have hcomp : Limits.diag (yoneda.obj X) =
      yoneda.map (prod.lift (𝟙 X) (𝟙 X)) ≫ prodComparison yoneda X X := by
    apply prod.hom_ext <;> simp [← yoneda.map_comp]
  have : (MorphismProperty.presheaf @IsClosedImmersion).RespectsIso :=
    MorphismProperty.relative_respectsIso _
  rw [hcomp, MorphismProperty.cancel_right_of_respectsIso
    (MorphismProperty.presheaf @IsClosedImmersion)]
  exact MorphismProperty.relative_map_iff (F := yoneda) (P := @IsClosedImmersion)

/-- Canonical natural isomorphism `isoClassPresheaf (discreteSchPseudofunctor F) ≅ ulift F`. -/
@[expose] def isoClassPresheafDiscreteSchIso (F : SchemePresheaf.{u}) :
    isoClassPresheaf (discreteSchPseudofunctor F) ≅
      F ⋙ uliftFunctor.{u + 1, u} :=
  NatIso.ofComponents
    (fun T ↦ Equiv.toIso
      { toFun := _root_.Quotient.lift
          (fun s : (discreteSchPseudofunctor F).obj (.mk T) ↦ ULift.up s.down.as)
          fun _ _ ⟨e⟩ ↦ congrArg ULift.up
            (Discrete.eq_of_hom (e.hom : Discrete.mk _ ⟶ Discrete.mk _))
        invFun := fun p ↦ IsoClass.mk (ULift.up (Discrete.mk p.down))
        left_inv := IsoClass.ind fun ⟨⟨_⟩⟩ ↦ rfl
        right_inv := fun ⟨_⟩ ↦ rfl })
    fun {_ _} _ ↦ by
      ext c; induction c using IsoClass.ind with | _ _ => rfl

/-- Evaluation of `(isoClassPresheafDiscreteSchIso F).hom` on an isomorphism class `[s]`. -/
@[simp, grind =] theorem isoClassPresheafDiscreteSchIso_hom_app_mk_down (F : SchemePresheaf.{u})
    (T : Scheme.{u}) (s : (discreteSchPseudofunctor F).obj (.mk (op T))) :
    (dsimp% (isoClassPresheafDiscreteSchIso F).hom.app (op T)
      (IsoClass.mk s)).down = s.down.as := rfl

/-- Evaluation of `(isoClassPresheafDiscreteSchIso F).inv` on a lifted section `p`. -/
@[simp, grind =] theorem isoClassPresheafDiscreteSchIso_inv_app (F : SchemePresheaf.{u})
    (T : Scheme.{u}) (p : ULift.{u + 1} (F.obj (op T))) :
    dsimp% (isoClassPresheafDiscreteSchIso F).inv.app (op T) p =
      IsoClass.mk (ULift.up (Discrete.mk p.down)) := rfl

/-- A morphism `φ : π₀(𝒳) ⟶ M ⋙ uliftFunctor` to an algebraic space `M` is a **coarse moduli
algebraic space** for `𝒳` if `M` is an algebraic space, `φ` is initial among transformations from
`π₀(𝒳)` to algebraic spaces, and `φ` is bijective on `Spec Ω`-points for algebraically closed
fields `Ω`. -/
@[mk_iff]
structure IsCoarseModuliAlgSpace (𝒳 : SchPseudofunctor.{u}) {M : SchemePresheaf.{u}}
    (φ : isoClassPresheaf 𝒳 ⟶ M ⋙ uliftFunctor.{u + 1, u}) : Prop where
  /-- The coarse moduli space `M` is an algebraic space. -/
  isAlgebraicSpace : IsAlgebraicSpace M
  /-- `φ` is initial among natural transformations from `π₀(𝒳)` to algebraic spaces. -/
  universal : ∀ ⦃N : SchemePresheaf.{u}⦄, IsAlgebraicSpace N →
    ∀ (ψ : isoClassPresheaf 𝒳 ⟶ N ⋙ uliftFunctor.{u + 1, u}),
      ∃! g : M ⟶ N, φ ≫ Functor.whiskerRight g uliftFunctor.{u + 1, u} = ψ
  /-- `φ` induces a bijection on `Spec Ω`-points for every algebraically closed field `Ω`. -/
  bijective_algClosed : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω],
    Function.Bijective (φ.app (op (Spec (CommRingCat.of Ω))))

attribute [grind =] isCoarseModuliAlgSpace_iff

namespace IsCoarseModuliAlgSpace

variable {𝒳 : SchPseudofunctor.{u}} {M M' N : SchemePresheaf.{u}}
variable {φ : isoClassPresheaf 𝒳 ⟶ M ⋙ uliftFunctor.{u + 1, u}}
variable {φ' : isoClassPresheaf 𝒳 ⟶ M' ⋙ uliftFunctor.{u + 1, u}}

/-- Universal descended morphism `M ⟶ N` factoring `ψ : π₀(𝒳) ⟶ N ⋙ uliftFunctor` through `φ`. -/
@[expose] noncomputable def desc (hφ : IsCoarseModuliAlgSpace 𝒳 φ) (hN : IsAlgebraicSpace N)
    (ψ : isoClassPresheaf 𝒳 ⟶ N ⋙ uliftFunctor.{u + 1, u}) : M ⟶ N :=
  (hφ.universal hN ψ).choose

/-- Factorization identity for `desc`. -/
@[reassoc (attr := simp, grind =)] theorem comp_desc (hφ : IsCoarseModuliAlgSpace 𝒳 φ)
    (hN : IsAlgebraicSpace N)
    (ψ : isoClassPresheaf 𝒳 ⟶ N ⋙ uliftFunctor.{u + 1, u}) :
    φ ≫ Functor.whiskerRight (hφ.desc hN ψ) uliftFunctor.{u + 1, u} = ψ :=
  (hφ.universal hN ψ).choose_spec.1

/-- Uniqueness of the descended morphism `M ⟶ N` factoring `ψ` through `φ`. -/
theorem desc_unique (hφ : IsCoarseModuliAlgSpace 𝒳 φ) (hN : IsAlgebraicSpace N)
    (ψ : isoClassPresheaf 𝒳 ⟶ N ⋙ uliftFunctor.{u + 1, u}) {g : M ⟶ N}
    (hg : φ ≫ Functor.whiskerRight g uliftFunctor.{u + 1, u} = ψ) : g = hφ.desc hN ψ :=
  (hφ.universal hN ψ).choose_spec.2 g hg

/-- Morphisms out of `M` to an algebraic space `N` are determined by their composites with `φ`. -/
theorem hom_ext (hφ : IsCoarseModuliAlgSpace 𝒳 φ) (hN : IsAlgebraicSpace N)
    {g₁ g₂ : M ⟶ N}
    (h : φ ≫ Functor.whiskerRight g₁ uliftFunctor.{u + 1, u} =
      φ ≫ Functor.whiskerRight g₂ uliftFunctor.{u + 1, u}) : g₁ = g₂ :=
  (hφ.desc_unique hN (φ ≫ Functor.whiskerRight g₂ uliftFunctor.{u + 1, u}) h).trans
    (hφ.desc_unique hN (φ ≫ Functor.whiskerRight g₂ uliftFunctor.{u + 1, u}) rfl).symm

/-- Descending `φ` along itself yields the identity `𝟙 M`. -/
@[simp, grind =] theorem desc_self (hφ : IsCoarseModuliAlgSpace 𝒳 φ) :
    hφ.desc hφ.isAlgebraicSpace φ = 𝟙 M :=
  (hφ.desc_unique hφ.isAlgebraicSpace φ (by rw [Functor.whiskerRight_id', Category.comp_id])).symm

/-- Canonical isomorphism `M ≅ M'` between any two coarse moduli algebraic spaces for `𝒳`. -/
@[expose] noncomputable def isoOfIsCoarseModuliAlgSpace (hφ : IsCoarseModuliAlgSpace 𝒳 φ)
    (hφ' : IsCoarseModuliAlgSpace 𝒳 φ') : M ≅ M' where
  hom := hφ.desc hφ'.isAlgebraicSpace φ'
  inv := hφ'.desc hφ.isAlgebraicSpace φ
  hom_inv_id := hφ.hom_ext hφ.isAlgebraicSpace (by
    rw [Functor.whiskerRight_comp, ← Category.assoc, hφ.comp_desc, hφ'.comp_desc,
      Functor.whiskerRight_id', Category.comp_id])
  inv_hom_id := hφ'.hom_ext hφ'.isAlgebraicSpace (by
    rw [Functor.whiskerRight_comp, ← Category.assoc, hφ'.comp_desc, hφ.comp_desc,
      Functor.whiskerRight_id', Category.comp_id])

/-- The forward morphism of `isoOfIsCoarseModuliAlgSpace` is `desc`. -/
@[simp, grind =] theorem isoOfIsCoarseModuliAlgSpace_hom (hφ : IsCoarseModuliAlgSpace 𝒳 φ)
    (hφ' : IsCoarseModuliAlgSpace 𝒳 φ') :
    (hφ.isoOfIsCoarseModuliAlgSpace hφ').hom = hφ.desc hφ'.isAlgebraicSpace φ' := rfl

/-- The inverse morphism of `isoOfIsCoarseModuliAlgSpace` is `desc`. -/
@[simp, grind =] theorem isoOfIsCoarseModuliAlgSpace_inv (hφ : IsCoarseModuliAlgSpace 𝒳 φ)
    (hφ' : IsCoarseModuliAlgSpace 𝒳 φ') :
    (hφ.isoOfIsCoarseModuliAlgSpace hφ').inv = hφ'.desc hφ.isAlgebraicSpace φ := rfl

/-- Compatibility of `isoOfIsCoarseModuliAlgSpace` with the presentations `φ` and `φ'`. -/
@[reassoc] theorem comp_isoOfIsCoarseModuliAlgSpace_hom (hφ : IsCoarseModuliAlgSpace 𝒳 φ)
    (hφ' : IsCoarseModuliAlgSpace 𝒳 φ') :
    φ ≫ Functor.whiskerRight (hφ.isoOfIsCoarseModuliAlgSpace hφ').hom
      uliftFunctor.{u + 1, u} = φ' := hφ.comp_desc hφ'.isAlgebraicSpace φ'

/-- Uniqueness of the isomorphism `e : M ≅ M'` intertwining two coarse moduli presentations. -/
theorem isoOfIsCoarseModuliAlgSpace_unique (hφ : IsCoarseModuliAlgSpace 𝒳 φ)
    (hφ' : IsCoarseModuliAlgSpace 𝒳 φ') {e : M ≅ M'}
    (he : φ ≫ Functor.whiskerRight e.hom uliftFunctor.{u + 1, u} = φ') :
    e = hφ.isoOfIsCoarseModuliAlgSpace hφ' :=
  Iso.ext (hφ.desc_unique hφ'.isAlgebraicSpace φ' he)

/-- Stability of `IsCoarseModuliAlgSpace` under postcomposition with an isomorphism `e : M ≅ M'`. -/
theorem of_iso (hφ : IsCoarseModuliAlgSpace 𝒳 φ) (e : M ≅ M') :
    IsCoarseModuliAlgSpace 𝒳 (φ ≫ Functor.whiskerRight e.hom uliftFunctor.{u + 1, u}) where
  isAlgebraicSpace := hφ.isAlgebraicSpace.of_iso e
  universal N hN ψ := by
    refine ⟨e.inv ≫ hφ.desc hN ψ, ?_, fun g hg ↦ ?_⟩
    · dsimp only
      rw [Category.assoc, ← Functor.whiskerRight_comp, Iso.hom_inv_id_assoc, hφ.comp_desc]
    · exact (Iso.eq_inv_comp e).mpr (hφ.desc_unique hN ψ (by
        simpa only [Category.assoc, Functor.whiskerRight_comp] using hg))
  bijective_algClosed Ω _ _ := by
    have : IsIso (Functor.whiskerRight e.hom uliftFunctor.{u + 1, u}) :=
      (Functor.isoWhiskerRight e uliftFunctor.{u + 1, u}).isIso_hom
    exact ((isIso_iff_bijective ((Functor.whiskerRight e.hom uliftFunctor.{u + 1, u}).app
      (op (Spec (CommRingCat.of Ω))))).mp inferInstance).comp (hφ.bijective_algClosed Ω)

/-- Pointwise bijectivity of a coarse moduli algebraic space presentation at any geometric point
satisfying `isSpecAlgClosedField`. -/
theorem bijective_isSpecAlgClosedField (hφ : IsCoarseModuliAlgSpace 𝒳 φ) {X : Scheme.{u}}
    (hX : isSpecAlgClosedField X) : Function.Bijective (φ.app (op X)) := by
  rcases hX with ⟨Ω, e⟩
  have heq : φ.app (op X) = (isoClassPresheaf 𝒳).map e.inv.op ≫
      φ.app (op (Spec (CommRingCat.of Ω))) ≫ (M ⋙ uliftFunctor.{u + 1, u}).map e.hom.op := by
    rw [← Category.assoc, φ.naturality e.inv.op, Category.assoc, ← Functor.map_comp, ← op_comp,
      Iso.hom_inv_id, op_id, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [heq]
  exact ((isIso_iff_bijective ((M ⋙ uliftFunctor.{u + 1, u}).map e.hom.op)).mp inferInstance).comp
    ((hφ.bijective_algClosed Ω).comp
      ((isIso_iff_bijective ((isoClassPresheaf 𝒳).map e.inv.op)).mp inferInstance))

/-- Every natural transformation from `π₀(𝒳)` to the lifted functor of points of a scheme `Y`
factors uniquely through a coarse moduli algebraic space `φ`. -/
theorem existsUnique_scheme_factor (hφ : IsCoarseModuliAlgSpace 𝒳 φ) {Y : Scheme.{u}}
    (ψ : isoClassPresheaf 𝒳 ⟶ yoneda.obj Y ⋙ uliftFunctor.{u + 1, u}) :
    ∃! g : M ⟶ yoneda.obj Y, φ ≫ Functor.whiskerRight g uliftFunctor.{u + 1, u} = ψ :=
  hφ.universal (IsAlgebraicSpace.yoneda_obj Y) ψ

end IsCoarseModuliAlgSpace

/-- Every algebraic space `F` is its own coarse moduli algebraic space via
`isoClassPresheafDiscreteSchIso F`. -/
theorem isCoarseModuliAlgSpace_discrete_of_isAlgebraicSpace {F : SchemePresheaf.{u}}
    (hF : IsAlgebraicSpace F) :
    IsCoarseModuliAlgSpace (discreteSchPseudofunctor F)
      (isoClassPresheafDiscreteSchIso F).hom where
  isAlgebraicSpace := hF
  universal N _ ψ := by
    let α := (isoClassPresheafDiscreteSchIso F).inv ≫ ψ
    let g : F ⟶ N :=
      { app := fun T ↦ ↾fun x ↦ (α.app T (ULift.up x)).down
        naturality := fun {_ _} f ↦ by
          ext x; exact congrArg ULift.down
            (NatTrans.naturality_apply α f (ULift.up x : (F ⋙ uliftFunctor.{u + 1, u}).obj _)) }
    have hg : Functor.whiskerRight g uliftFunctor.{u + 1, u} = α := by ext T ⟨x⟩; rfl
    refine ⟨g, by dsimp only; rw [hg, Iso.hom_inv_id_assoc], fun g' hg' ↦ ?_⟩
    have hα : Functor.whiskerRight g' uliftFunctor.{u + 1, u} = α := by
      dsimp only [α] at hg' ⊢; rw [← hg', Iso.inv_hom_id_assoc]
    ext T x; exact congrArg (fun k ↦ (k.app T (ULift.up x)).down) hα
  bijective_algClosed Ω _ _ := (isIso_iff_bijective _).mp inferInstance

/-- Every scheme `X` is its own coarse moduli algebraic space as a discrete stack. -/
theorem isCoarseModuliAlgSpace_discrete_yoneda (X : Scheme.{u}) :
    IsCoarseModuliAlgSpace (discreteSchPseudofunctor (yoneda.obj X))
      (isoClassPresheafDiscreteSchIso (yoneda.obj X)).hom :=
  isCoarseModuliAlgSpace_discrete_of_isAlgebraicSpace (IsAlgebraicSpace.yoneda_obj X)

-- Concrete nontrivial positive witness: the discrete stack of `Spec (ULift ℤ)` is a
-- Deligne–Mumford (hence algebraic) stack with finite diagonal and finite inertia, whose functor
-- of points is a separated algebraic space and its own coarse moduli algebraic space.
example :
    let X : Scheme.{u} := Spec (CommRingCat.of (ULift.{u} ℤ))
    let 𝒳 := discreteSchPseudofunctor (yoneda.obj X)
    Nontrivial (ULift.{u} ℤ) ∧ IsDeligneMumfordStack 𝒳 ∧ IsAlgebraicStack 𝒳 ∧
      HasFiniteDiagonal 𝒳 ∧ HasFiniteInertia 𝒳 ∧ IsSeparatedAlgSpace (yoneda.obj X) ∧
      IsCoarseModuliAlgSpace 𝒳 (isoClassPresheafDiscreteSchIso (yoneda.obj X)).hom :=
  let X : Scheme.{u} := Spec (CommRingCat.of (ULift.{u} ℤ))
  ⟨inferInstance, isDeligneMumfordStack_discrete_yoneda X, isAlgebraicStack_discrete_yoneda X,
    hasFiniteDiagonal_discrete_yoneda_of_isSeparated X, hasFiniteInertia_discrete_yoneda X,
    (isSeparatedAlgSpace_yoneda_iff X).mpr inferInstance,
    isCoarseModuliAlgSpace_discrete_yoneda X⟩

end PaperLib.AlgebraicGeometry.Stack
