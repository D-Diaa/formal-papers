/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.KanExtension.DensityComonad

/-!
# Pointwise Left Kan Extensions via Powers and Germ Comonads in `Type u`

Proves that any existing left Kan extension into a category with small powers indexed by hom-sets of
a locally small target category is automatically pointwise (in particular for `Type u`-valued
diagrams), constructs the explicit germ coend quotient `KanGerm F P c` and its isomorphism with the
category-of-elements colimit `colimit ((Elements.π P).op ⋙ F.op ⋙ yoneda.obj c)`, and establishes
the canonical comonad isomorphism `P.densityComonad ≅ P.germComonad` for small diagrams
`P : B ⥤ Type u`. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `CategoryTheory.Functor.isPointwiseLeftKanExtensionOfHasProducts`,
  `CategoryTheory.Functor.isPointwiseLeftKanExtensionTypes`: automatic pointwiseness of existing
  left Kan extensions into categories admitting powers (in particular `Type u`).
- `CategoryTheory.Functor.KanGermRel`, `CategoryTheory.Functor.KanGerm`,
  `CategoryTheory.Functor.KanGerm.mk`, `CategoryTheory.Functor.KanGerm.map`,
  `CategoryTheory.Functor.kanGermFunctor`, `CategoryTheory.Functor.kanGermUnit`,
  `CategoryTheory.Functor.isPointwiseLeftKanExtensionKanGerm`,
  `CategoryTheory.Functor.kanGermObjIsoElementsColimit`: the explicit germ coend presentation of
  `(Lan_F P)(c)` in `Type u` and its category-of-elements colimit isomorphism.
- `CategoryTheory.Functor.germCounit`, `CategoryTheory.Functor.germComul`,
  `CategoryTheory.Functor.germComonad`, `CategoryTheory.Functor.densityComonadIsoGermComonad`:
  the explicit germ comonad on `Type u` with counit `[f]_x ↦ f(x)` and comultiplication
  `[f]_x ↦ [y ↦ [f]_y]_x`, and its canonical isomorphism with `P.densityComonad`.

## Main results

- `CategoryTheory.Functor.KanGerm.mk_step`, `CategoryTheory.Functor.KanGerm.map_mk`,
  `CategoryTheory.Functor.KanGerm.map_id`, `CategoryTheory.Functor.KanGerm.map_comp`:
  restriction equivalence and functoriality laws for germ representatives.
- `CategoryTheory.Functor.kanGermFunctor_obj`, `CategoryTheory.Functor.kanGermFunctor_map_apply`,
  `CategoryTheory.Functor.kanGermUnit_app_apply`: evaluation lemmas for the germ Kan extension
  functor and its canonical unit.
- `CategoryTheory.Functor.germComonad_ε_app_mk`, `CategoryTheory.Functor.germComonad_δ_app_mk`,
  `CategoryTheory.Functor.hasLeftKanExtension_self_types`: evaluation of the germ comonad counit
  and comultiplication, and existence of the self-extension `Lan_P P` for `P : B ⥤ Type u`.

## References

- S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in Mathematics
  5, Springer-Verlag, New York, 1998, Ch. X (§3–§4, §6–§7), `doi:10.1007/978-1-4757-4721-8`,
  `ISBN 978-0-387-98403-2`, `MR1712872`, `Zbl 0906.18001`.
- E. Riehl, *Category Theory in Context*, Dover Publications, 2017, Ch. 6,
  `ISBN 048680903X`, `Zbl 1348.18001`.
- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos
  Theory*, Springer-Verlag, 1992, Ch. I (§5) and Ch. VII (§2).
- E. J. Dubuc, *Kan Extensions in Enriched Category Theory*, Lecture Notes in Mathematics 145,
  Springer-Verlag, 1970, `doi:10.1007/bfb0060485`, `Zbl 0228.18002`.

## Tags

left Kan extension, pointwise Kan extension, coend, germ comonad, density comonad,
category of elements
-/

public section

namespace CategoryTheory.Functor

open Category Limits Opposite ConcreteCategory

/-! ### 1. Automatic pointwiseness in categories with powers -/

section PointwiseViaPowers

universe w v₁ v₂ v₃ u₁ u₂ u₃

/-- Any existing left Kan extension `F' : C ⥤ S` (`α : P ⟶ F ⋙ F'`) into a category `S` admitting
powers indexed by `Shrink.{w} (x ⟶ c)` for a locally `w`-small category `C` is pointwise. -/
@[expose] noncomputable def isPointwiseLeftKanExtensionOfHasProducts
    {B : Type u₁} [Category.{v₁} B] {C : Type u₂} [Category.{v₂} C]
    {S : Type u₃} [Category.{v₃} S] [LocallySmall.{w} C]
    {P : B ⥤ S} {F : B ⥤ C} (F' : C ⥤ S) (α : P ⟶ F ⋙ F') [F'.IsLeftKanExtension α]
    [∀ (A : S) (x c : C), HasProduct (fun _ : Shrink.{w} (x ⟶ c) ↦ A)] :
    (LeftExtension.mk F' α).IsPointwiseLeftKanExtension := fun c ↦
  let idx (x : C) : Type w := Shrink.{w} (x ⟶ c)
  let powFunctor (A : S) : C ⥤ S :=
    { obj := fun x ↦ ∏ᶜ (fun _ : idx x ↦ A)
      map := fun {x y} g ↦ Pi.lift fun i ↦ Pi.π (fun _ : idx x ↦ A)
        (equivShrink (x ⟶ c) (g ≫ (equivShrink (y ⟶ c)).symm i))
      map_id := fun x ↦ Limits.Pi.hom_ext _ _ fun i ↦ by
        rw [Pi.lift_comp_π, id_comp, id_comp, Equiv.apply_symm_apply]
      map_comp := fun {x y z} g₁ g₂ ↦ Limits.Pi.hom_ext _ _ fun i ↦ by
        rw [Pi.lift_comp_π, assoc, assoc, Pi.lift_comp_π, Pi.lift_comp_π,
          Equiv.symm_apply_apply] }
  let coconeToBeta (s : Cocone (CostructuredArrow.proj F c ⋙ P)) :
      P ⟶ F ⋙ powFunctor s.pt :=
    { app := fun U ↦ Pi.lift fun i : idx (F.obj U) ↦
        s.ι.app (CostructuredArrow.mk ((equivShrink (F.obj U ⟶ c)).symm i))
      naturality := fun U V u ↦ Limits.Pi.hom_ext _ _ fun i ↦ by
        dsimp [powFunctor]
        rw [assoc, assoc, Pi.lift_comp_π, Pi.lift_comp_π, Pi.lift_comp_π, Equiv.symm_apply_apply]
        let φ : CostructuredArrow.mk (F.map u ≫ (equivShrink (F.obj V ⟶ c)).symm i) ⟶
            CostructuredArrow.mk ((equivShrink (F.obj V ⟶ c)).symm i) :=
          CostructuredArrow.homMk u rfl
        simpa [φ] using s.w φ }
  { desc := fun s ↦
      (descOfIsLeftKanExtension F' α (powFunctor s.pt) (coconeToBeta s)).app c ≫
        Pi.π (fun _ : idx c ↦ s.pt) (equivShrink (c ⟶ c) (𝟙 c))
    fac := fun s j ↦ by
      set γ := descOfIsLeftKanExtension F' α (powFunctor s.pt) (coconeToBeta s)
      have hfac := descOfIsLeftKanExtension_fac_app F' α (powFunctor s.pt) (coconeToBeta s) j.left
      have hnat : F'.map j.hom ≫ γ.app c = γ.app (F.obj j.left) ≫ (powFunctor s.pt).map j.hom :=
        γ.naturality j.hom
      dsimp [LeftExtension.coconeAt]
      rw [assoc, reassoc_of% hnat]
      dsimp [powFunctor]
      rw [Pi.lift_comp_π, Equiv.symm_apply_apply, comp_id]
      have hπ := congrArg (fun m ↦ m ≫ Pi.π (fun _ : idx (F.obj j.left) ↦ s.pt)
        (equivShrink (F.obj j.left ⟶ c) j.hom)) hfac
      dsimp [coconeToBeta] at hπ
      rw [assoc, Pi.lift_comp_π, Equiv.symm_apply_apply] at hπ
      let e : CostructuredArrow.mk j.hom ⟶ j :=
        CostructuredArrow.homMk (𝟙 j.left) (by simp)
      have he := s.w e
      dsimp [e] at he
      rw [P.map_id, id_comp] at he
      exact hπ.trans he
    uniq := fun s m hm ↦ by
      let δ : F' ⟶ powFunctor s.pt :=
        { app := fun x ↦ Pi.lift fun i : idx x ↦
            F'.map ((equivShrink (x ⟶ c)).symm i) ≫ m
          naturality := fun x y g ↦ Limits.Pi.hom_ext _ _ fun i ↦ by
            dsimp [powFunctor]
            rw [assoc, assoc, Pi.lift_comp_π, Pi.lift_comp_π, Pi.lift_comp_π,
              Equiv.symm_apply_apply, F'.map_comp, assoc] }
      have hδ_eq : δ = descOfIsLeftKanExtension F' α (powFunctor s.pt) (coconeToBeta s) := by
        refine hom_ext_of_isLeftKanExtension F' α _ _ ?_
        ext U
        dsimp
        rw [descOfIsLeftKanExtension_fac_app]
        refine Limits.Pi.hom_ext _ _ fun i ↦ ?_
        dsimp [δ, coconeToBeta]
        rw [assoc, Pi.lift_comp_π, Pi.lift_comp_π]
        simpa [LeftExtension.coconeAt, assoc] using
          hm (CostructuredArrow.mk ((equivShrink (F.obj U ⟶ c)).symm i))
      have heval := congrArg (fun τ ↦ τ.app c ≫
        Pi.π (fun _ : idx c ↦ s.pt) (equivShrink (c ⟶ c) (𝟙 c))) hδ_eq
      dsimp [δ] at heval
      rw [Pi.lift_comp_π, Equiv.symm_apply_apply, F'.map_id, id_comp] at heval
      exact heval }

/-- Every existing left Kan extension into `Type u` from a functor into a locally `u`-small
category `C` is pointwise. -/
@[expose] noncomputable def isPointwiseLeftKanExtensionTypes
    {B : Type u₁} [Category.{v₁} B] {C : Type u₂} [Category.{v₂} C] [LocallySmall.{u₃} C]
    {P : B ⥤ Type u₃} {F : B ⥤ C} (F' : C ⥤ Type u₃) (α : P ⟶ F ⋙ F')
    [F'.IsLeftKanExtension α] :
    (LeftExtension.mk F' α).IsPointwiseLeftKanExtension :=
  isPointwiseLeftKanExtensionOfHasProducts.{u₃} F' α

end PointwiseViaPowers

/-! ### 2. Explicit germ coend presentation and germ comonads in `Type u` -/

section GermsInType

universe u v

variable {B : Type u} [SmallCategory B] {C : Type v} [Category.{u} C]

/-- Generating relation for the coend / germ presentation `∫^{U : B} P(U) × Hom_C(F(U), c)` of the
left Kan extension of `P : B ⥤ Type u` along `F : B ⥤ C` at `c : C`. -/
inductive KanGermRel (F : B ⥤ C) (P : B ⥤ Type u) (c : C) :
    (Σ U : B, P.obj U × (F.obj U ⟶ c)) → (Σ U : B, P.obj U × (F.obj U ⟶ c)) → Prop
  | step {U V : B} (i : U ⟶ V) (x : P.obj U) (g : F.obj V ⟶ c) :
      KanGermRel F P c ⟨U, (x, F.map i ≫ g)⟩ ⟨V, (P.map i x, g)⟩

/-- Coend / germ type `KanGerm F P c = ∫^{U : B} P(U) × Hom_C(F(U), c)` presenting `(Lan_F P)(c)`
in `Type u`. For `C = Type u` and `F = P`, an element `[U, x, f]` is a `c`-valued germ of `f`
centered at `x ∈ P(U)`. -/
@[expose] def KanGerm (F : B ⥤ C) (P : B ⥤ Type u) (c : C) : Type u :=
  Quot (KanGermRel F P c)

/-- Construct the germ `[f]_x ∈ KanGerm F P c` from `U : B`, `x : P.obj U`,
and `f : F.obj U ⟶ c`. -/
@[expose] def KanGerm.mk {F : B ⥤ C} {P : B ⥤ Type u} {c : C} (U : B) (x : P.obj U)
    (f : F.obj U ⟶ c) : KanGerm F P c :=
  Quot.mk (KanGermRel F P c) ⟨U, (x, f)⟩

/-- Fundamental germ restriction identity `[F(i) ≫ g]_x = [g]_{P(i)(x)}`. -/
lemma KanGerm.mk_step {F : B ⥤ C} {P : B ⥤ Type u} {c : C} {U V : B} (i : U ⟶ V)
    (x : P.obj U) (g : F.obj V ⟶ c) :
    KanGerm.mk U x (F.map i ≫ g) = KanGerm.mk V (P.map i x) g :=
  Quot.sound (KanGermRel.step i x g)

/-- Post-composition action `KanGerm F P c₁ → KanGerm F P c₂` along `h : c₁ ⟶ c₂`. -/
@[expose] def KanGerm.map {F : B ⥤ C} {P : B ⥤ Type u} {c₁ c₂ : C} (h : c₁ ⟶ c₂) :
    KanGerm F P c₁ → KanGerm F P c₂ :=
  Quot.lift (fun p : Σ U : B, P.obj U × (F.obj U ⟶ c₁) ↦ KanGerm.mk p.1 p.2.1 (p.2.2 ≫ h))
    (fun _ _ ⟨i, x, g⟩ ↦ by simpa only [assoc] using KanGerm.mk_step i x (g ≫ h))

/-- Evaluation of `KanGerm.map` on a representative `KanGerm.mk U x f`. -/
@[simp]
lemma KanGerm.map_mk {F : B ⥤ C} {P : B ⥤ Type u} {c₁ c₂ : C} (h : c₁ ⟶ c₂)
    (U : B) (x : P.obj U) (f : F.obj U ⟶ c₁) :
    KanGerm.map h (KanGerm.mk U x f) = KanGerm.mk U x (f ≫ h) := rfl

/-- Identity law for `KanGerm.map`. -/
@[simp]
lemma KanGerm.map_id {F : B ⥤ C} {P : B ⥤ Type u} (c : C) (q : KanGerm F P c) :
    KanGerm.map (𝟙 c) q = q :=
  Quot.inductionOn q fun p ↦ by
    change KanGerm.mk p.1 p.2.1 (p.2.2 ≫ 𝟙 c) = KanGerm.mk p.1 p.2.1 p.2.2
    rw [comp_id]

/-- Composition law for `KanGerm.map`. -/
@[simp]
lemma KanGerm.map_comp {F : B ⥤ C} {P : B ⥤ Type u} {c₁ c₂ c₃ : C} (h₁ : c₁ ⟶ c₂) (h₂ : c₂ ⟶ c₃)
    (q : KanGerm F P c₁) :
    KanGerm.map (h₁ ≫ h₂) q = KanGerm.map h₂ (KanGerm.map h₁ q) :=
  Quot.inductionOn q fun p ↦ by
    change KanGerm.mk p.1 p.2.1 (p.2.2 ≫ h₁ ≫ h₂) = KanGerm.mk p.1 p.2.1 ((p.2.2 ≫ h₁) ≫ h₂)
    rw [assoc]

/-- Functoriality of `KanGerm F P` in `c : C` by post-composing germs. -/
@[expose, implicit_reducible]
def kanGermFunctor (F : B ⥤ C) (P : B ⥤ Type u) : C ⥤ Type u where
  obj c := KanGerm F P c
  map h := TypeCat.ofHom (KanGerm.map h)
  map_id c := by ext q; exact KanGerm.map_id c q
  map_comp h₁ h₂ := by ext q; exact KanGerm.map_comp h₁ h₂ q

/-- Object evaluation of `kanGermFunctor F P`. -/
@[simp]
lemma kanGermFunctor_obj (F : B ⥤ C) (P : B ⥤ Type u) (c : C) :
    (kanGermFunctor F P).obj c = KanGerm F P c := rfl

/-- Morphism evaluation of `kanGermFunctor F P`. -/
lemma kanGermFunctor_map_apply (F : B ⥤ C) (P : B ⥤ Type u) {c₁ c₂ : C} (h : c₁ ⟶ c₂)
    (q : KanGerm F P c₁) :
    (kanGermFunctor F P).map h q = KanGerm.map h q := rfl

/-- Canonical unit `P ⟶ F ⋙ kanGermFunctor F P` sending `x ∈ P(U)` to `[𝟙_{F(U)}]_x`. -/
@[expose] def kanGermUnit (F : B ⥤ C) (P : B ⥤ Type u) : P ⟶ F ⋙ kanGermFunctor F P where
  app U := TypeCat.ofHom fun x ↦ KanGerm.mk U x (𝟙 (F.obj U))
  naturality U V i := by
    ext x
    change KanGerm.mk V (P.map i x) (𝟙 (F.obj V)) = KanGerm.mk U x (𝟙 (F.obj U) ≫ F.map i)
    rw [id_comp, ← KanGerm.mk_step i x (𝟙 (F.obj V)), comp_id]

/-- Pointwise evaluation of `kanGermUnit F P`. -/
lemma kanGermUnit_app_apply (F : B ⥤ C) (P : B ⥤ Type u) (U : B) (x : P.obj U) :
    (kanGermUnit F P).app U x = KanGerm.mk U x (𝟙 (F.obj U)) := rfl

/-- `kanGermFunctor F P` equipped with `kanGermUnit F P` is a pointwise left Kan extension of `P`
along `F`. -/
@[expose] def isPointwiseLeftKanExtensionKanGerm (F : B ⥤ C) (P : B ⥤ Type u) :
    (LeftExtension.mk (kanGermFunctor F P) (kanGermUnit F P)).IsPointwiseLeftKanExtension :=
  fun c ↦
  let descFn (s : Cocone (CostructuredArrow.proj F c ⋙ P)) : KanGerm F P c → s.pt :=
    Quot.lift
      (fun p : Σ U : B, P.obj U × (F.obj U ⟶ c) ↦ s.ι.app (CostructuredArrow.mk p.2.2) p.2.1)
      (fun _ _ ⟨i, x, g⟩ ↦ by
        let φ : CostructuredArrow.mk (F.map i ≫ g) ⟶ CostructuredArrow.mk g :=
          CostructuredArrow.homMk i rfl
        exact ConcreteCategory.congr_hom (s.w φ).symm x)
  { desc := fun s ↦ TypeCat.ofHom (descFn s)
    fac := fun s j ↦ by
      ext x
      change descFn s (KanGerm.mk j.left x (𝟙 (F.obj j.left) ≫ j.hom)) = s.ι.app j x
      rw [id_comp]
      change s.ι.app (CostructuredArrow.mk j.hom) x = s.ι.app j x
      let e : CostructuredArrow.mk j.hom ⟶ j :=
        CostructuredArrow.homMk (𝟙 j.left) (by simp)
      have he := ConcreteCategory.congr_hom (s.w e) x
      dsimp [e] at he
      rwa [P.map_id, types_id_apply] at he
    uniq := fun s m hm ↦ by
      ext (q : KanGerm F P c)
      refine Quot.inductionOn q fun p ↦ ?_
      have hf := ConcreteCategory.congr_hom (hm (CostructuredArrow.mk p.2.2)) p.2.1
      change m (KanGerm.mk p.1 p.2.1 p.2.2) = s.ι.app (CostructuredArrow.mk p.2.2) p.2.1
      have hlhs :
          ((LeftExtension.mk (kanGermFunctor F P) (kanGermUnit F P)).coconeAt c).ι.app
              (CostructuredArrow.mk p.2.2) p.2.1 =
            KanGerm.mk p.1 p.2.1 p.2.2 := by
        change KanGerm.mk p.1 p.2.1 (𝟙 (F.obj p.1) ≫ p.2.2) = KanGerm.mk p.1 p.2.1 p.2.2
        rw [id_comp]
      change m (((LeftExtension.mk (kanGermFunctor F P) (kanGermUnit F P)).coconeAt c).ι.app
          (CostructuredArrow.mk p.2.2) p.2.1) = s.ι.app (CostructuredArrow.mk p.2.2) p.2.1 at hf
      rwa [hlhs] at hf }

/-- `kanGermFunctor F P` is a left Kan extension of `P` along `F`. -/
instance instIsLeftKanExtensionKanGerm (F : B ⥤ C) (P : B ⥤ Type u) :
    (kanGermFunctor F P).IsLeftKanExtension (kanGermUnit F P) :=
  (isPointwiseLeftKanExtensionKanGerm F P).isLeftKanExtension

/-- Equivalence between `KanGerm F P c` and the colimit in `Type u` of the category-of-elements
diagram `(Elements.π P).op ⋙ F.op ⋙ yoneda.obj c`. -/
@[expose] noncomputable def kanGermObjIsoElementsColimit (F : B ⥤ C) (P : B ⥤ Type u) (c : C) :
    KanGerm F P c ≅
      colimit ((Functor.Elements.π P).op ⋙ F.op ⋙ yoneda.obj c) := by
  let D : (P.Elements)ᵒᵖ ⥤ Type u := (Functor.Elements.π P).op ⋙ F.op ⋙ yoneda.obj c
  let toColim : KanGerm F P c ⟶ colimit D :=
    TypeCat.ofHom <| Quot.lift
      (fun p : Σ U : B, P.obj U × (F.obj U ⟶ c) ↦
        colimit.ι D (op (Functor.elementsMk P p.1 p.2.1)) p.2.2)
      (by
        rintro _ _ ⟨i, x, g⟩
        let φ : op (Functor.elementsMk P _ (P.map i x)) ⟶ op (Functor.elementsMk P _ x) :=
          Quiver.Hom.op { hom := i, map_val := rfl }
        exact ConcreteCategory.congr_hom (colimit.w D φ) g)
  let coc : Cocone D :=
    { pt := KanGerm F P c
      ι :=
        { app := fun z ↦ TypeCat.ofHom fun f ↦ KanGerm.mk z.unop.obj z.unop.val f
          naturality := fun z₁ z₂ φ ↦ by
            ext f
            change KanGerm.mk z₂.unop.obj z₂.unop.val (F.map φ.unop.hom ≫ f) =
              KanGerm.mk z₁.unop.obj z₁.unop.val f
            rw [KanGerm.mk_step, φ.unop.map_val] } }
  let fromColim : colimit D ⟶ KanGerm F P c := colimit.desc D coc
  refine
    { hom := toColim
      inv := fromColim
      hom_inv_id := by
        ext q
        refine Quot.inductionOn q fun p ↦ ?_
        exact ConcreteCategory.congr_hom
          (colimit.ι_desc coc (op (Functor.elementsMk P p.1 p.2.1))) p.2.2
      inv_hom_id := colimit.hom_ext fun z ↦ by
        rw [colimit.ι_desc_assoc coc z toColim, comp_id]
        rfl }

/-- Counit `[f]_x ↦ f(x)` of the explicit germ comonad associated to `P : B ⥤ Type u`. -/
@[expose] def germCounit (P : B ⥤ Type u) : kanGermFunctor P P ⟶ 𝟭 (Type u) where
  app A := TypeCat.ofHom <| Quot.lift
    (fun p : Σ U : B, P.obj U × (P.obj U ⟶ A) ↦ p.2.2 p.2.1)
    (by rintro _ _ ⟨_, _, _⟩; rfl)
  naturality _ _ _ := by
    ext q
    exact Quot.inductionOn q fun _ ↦ rfl

/-- Comultiplication `[f]_x ↦ [y ↦ [f]_y]_x` of the explicit germ comonad associated to
`P : B ⥤ Type u`. -/
@[expose] def germComul (P : B ⥤ Type u) :
    kanGermFunctor P P ⟶ kanGermFunctor P P ⋙ kanGermFunctor P P where
  app A := TypeCat.ofHom <| Quot.lift
    (fun p : Σ U : B, P.obj U × (P.obj U ⟶ A) ↦
      KanGerm.mk (F := P) p.1 p.2.1 (TypeCat.ofHom fun y ↦ KanGerm.mk (F := P) p.1 y p.2.2))
    (by
      rintro _ _ ⟨i, x, g⟩
      change KanGerm.mk (F := P) _ x (TypeCat.ofHom fun y ↦ KanGerm.mk (F := P) _ y (P.map i ≫ g)) =
        KanGerm.mk (F := P) _ (P.map i x) (TypeCat.ofHom fun z ↦ KanGerm.mk (F := P) _ z g)
      have hfn : (TypeCat.ofHom fun y ↦ KanGerm.mk (F := P) _ y (P.map i ≫ g)) =
          P.map i ≫ TypeCat.ofHom (fun z ↦ KanGerm.mk (F := P) _ z g) := by
        ext y
        exact KanGerm.mk_step (F := P) i y g
      rw [hfn]
      exact KanGerm.mk_step (F := P) i x _)
  naturality _ _ _ := by
    ext q
    exact Quot.inductionOn q fun _ ↦ rfl

/-- Explicit **germ comonad** on `Type u` associated to a small diagram `P : B ⥤ Type u`, with
carrier `KanGerm P P A`, counit `[f]_x ↦ f(x)`, and comultiplication `[f]_x ↦ [y ↦ [f]_y]_x`. -/
@[expose, implicit_reducible]
def germComonad (P : B ⥤ Type u) : Comonad (Type u) :=
  { toFunctor := kanGermFunctor P P
    ε := germCounit P
    δ := germComul P
    coassoc := fun _ ↦ by
      ext q
      exact Quot.inductionOn q fun _ ↦ rfl
    left_counit := fun _ ↦ by
      ext q
      exact Quot.inductionOn q fun _ ↦ rfl
    right_counit := fun _ ↦ by
      ext q
      refine Quot.inductionOn q fun p ↦ ?_
      change KanGerm.mk (F := P) p.1 p.2.1 (TypeCat.ofHom fun y ↦ p.2.2 y) =
        KanGerm.mk (F := P) p.1 p.2.1 p.2.2
      rfl }

/-- Evaluation of the counit of `germComonad P` on a germ representative `[f]_x`. -/
lemma germComonad_ε_app_mk (P : B ⥤ Type u) {A : Type u} (U : B) (x : P.obj U)
    (f : P.obj U ⟶ A) :
    (germComonad P).ε.app A (KanGerm.mk (F := P) U x f) = f x := rfl

/-- Evaluation of the comultiplication of `germComonad P` on a germ representative `[f]_x`. -/
lemma germComonad_δ_app_mk (P : B ⥤ Type u) {A : Type u} (U : B) (x : P.obj U)
    (f : P.obj U ⟶ A) :
    (germComonad P).δ.app A (KanGerm.mk (F := P) U x f) =
      KanGerm.mk (F := P) U x (TypeCat.ofHom fun y ↦ KanGerm.mk (F := P) U y f) := rfl

/-- Every small diagram `P : B ⥤ Type u` admits a left Kan extension along itself. -/
theorem hasLeftKanExtension_self_types (P : B ⥤ Type u) : P.HasLeftKanExtension P :=
  HasLeftKanExtension.mk (kanGermFunctor P P) (kanGermUnit P P)

/-- Canonical comonad isomorphism `P.densityComonad ≅ germComonad P` for any small diagram
`P : B ⥤ Type u`. -/
@[expose] noncomputable def densityComonadIsoGermComonad (P : B ⥤ Type u) :
    have := hasLeftKanExtension_self_types P
    P.densityComonad ≅ germComonad P :=
  have := hasLeftKanExtension_self_types P
  have : (germComonad P : Type u ⥤ Type u).IsLeftKanExtension (kanGermUnit P P) :=
    instIsLeftKanExtensionKanGerm P P
  densityComonadIsoOfIsLeftKanExtension P (germComonad P) (kanGermUnit P P)
    (fun _ ↦ by ext _; rfl)
    (fun _ ↦ by ext _; rfl)

end GermsInType

end CategoryTheory.Functor
