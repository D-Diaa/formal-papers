module

public import PaperLib.CategoryTheory.Monoidal.MonoidalContextTheory.Optic
public import PaperLib.CategoryTheory.Monoidal.MonoidalContextTheory.Tambara

/-!
# Presheaf Equivalence and Profunctor Representation of Monoidal Optics

Given a monoidal category `M` acting on the left on categories `C` and `D`, this module establishes
the categorical duality between monoidal optics `Optic M S T A B` and Tambara modules
`TambaraModule.{w} M C D`, following Pastro and Street, Boisseau and Gibbons, and Clarke, Elkins,
Gibbons, Loregian, Milewski, Pillmore, and Román:

1. **Pastro–Street Presheaf Equivalence**:
   - Every Tambara module `P : TambaraModule.{w} M C D` evaluates coherently on any monoidal optic
     `p : Optic M S T A B` via `TambaraModule.evalOptic`, sending `Optic.mk m l r` to
     `P.strength m A B ≫ Profunctor.dimap P.toProfunctor l r`, turning sequential optic composition
     into reversed morphism composition (`evalOptic (Optic.comp p q) = evalOptic q ≫ evalOptic p`)
     and recovering `Optic.plug` on `TambaraModule.hom M C`.
   - Assembling `evalOptic` defines `TambaraModule.toPresheafFunctor`, while restricting an optic
     presheaf `F : (OpticCat M C D)ᵒᵖ ⥤ Type w` along `Optic.adapter` and evaluating `F` on
     `Optic.focus` defines `TambaraModule.ofPresheafFunctor`, forming the categorical equivalence
     `TambaraModule.presheafEquivalence`.
2. **Free Yoneda Tambara Module and Profunctor Representation**:
   - Applying `ofPresheaf` to `yoneda.obj ⟨A, B⟩` constructs the free Tambara module
     `TambaraModule.yoneda M A B` with carrier `Optic M S T A B`, assembling into the covariant
     embedding `TambaraModule.yonedaFunctor` via `TambaraModule.yonedaMap` and equipped with the
     Yoneda equivalence `TambaraModule.yonedaHomEquiv` natural in both `(A, B)` and `P`.
   - Polymorphic transformations natural across all Tambara modules form `TambaraEndHom M S T A B`
     (equivalently natural transformations `tambaraEvalFunctor M A B ⟶ tambaraEvalFunctor M S T`).
     Evaluating on optics and specializing to `TambaraModule.yoneda M A B` at `Optic.id M A B`
     yields `opticEquivTambaraEndHom : Optic M S T A B ≃ TambaraEndHom M S T A B` and the limiting
     wedge witness `opticTambaraWedgeIsLimit`, compatible with `id` and `comp`.

## Main declarations

- `PaperLib.CategoryTheory.TambaraModule.evalOptic`,
  `PaperLib.CategoryTheory.TambaraModule.evalOptic_hom_apply`:
  action of Tambara modules on monoidal optics and compatibility with `Optic.plug`.
- `PaperLib.CategoryTheory.TambaraModule.toPresheaf`,
  `PaperLib.CategoryTheory.TambaraModule.toPresheafFunctor`,
  `PaperLib.CategoryTheory.TambaraModule.ofPresheaf`,
  `PaperLib.CategoryTheory.TambaraModule.ofPresheafFunctor`,
  `PaperLib.CategoryTheory.TambaraModule.presheafEquivalence`:
  the Pastro–Street equivalence `TambaraModule.{w} M C D ≌ ((OpticCat M C D)ᵒᵖ ⥤ Type w)`.
- `PaperLib.CategoryTheory.TambaraModule.yoneda`,
  `PaperLib.CategoryTheory.TambaraModule.yonedaMap`,
  `PaperLib.CategoryTheory.TambaraModule.yonedaFunctor`,
  `PaperLib.CategoryTheory.TambaraModule.yonedaHomOfElem`,
  `PaperLib.CategoryTheory.TambaraModule.yonedaHomEquiv`:
  free Yoneda Tambara module on `(A, B)`, covariant Yoneda functor on `OpticCat M C D`, and its
  universal Yoneda equivalence natural in `(A, B)` and `P`.
- `PaperLib.CategoryTheory.TambaraEndHom`,
  `PaperLib.CategoryTheory.opticEquivTambaraEndHom`,
  `PaperLib.CategoryTheory.tambaraEvalFunctor`,
  `PaperLib.CategoryTheory.tambaraEndHomEquivNatTrans`,
  `PaperLib.CategoryTheory.tambaraEndDiagram`,
  `PaperLib.CategoryTheory.opticTambaraWedge`,
  `PaperLib.CategoryTheory.opticTambaraWedgeIsLimit`:
  end of polymorphic Tambara transformations, profunctor optic representation equivalence,
  evaluation-functor natural transformation characterization, and universal wedge limit witness.

## References

- C. Pastro and R. Street, *Doubles for monoidal categories*, Theory Appl. Categ. **21** (2008),
  61–75, DOI `10.70930/tac/87sl7nfs`.
- M. Riley, *Categories of Optics*, 2018, DOI `10.48550/arxiv.1809.00738`.
- B. Clarke, D. Elkins, J. Gibbons, F. Loregian, B. Milewski, E. Pillmore, and M. Román,
  *Profunctor Optics, a Categorical Update*, Compositionality **6** (2024), 1,
  DOI `10.32408/compositionality-6-1`.
- S. Mac Lane, *Categories for the Working Mathematician*, Springer, 1971,
  DOI `10.1007/978-1-4612-9839-7`.
- E. Riehl, *Category Theory in Context*, Dover Publications, 2017, `ISBN 0-486-80903-X`.
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open _root_.CategoryTheory.MonoidalCategory
  _root_.CategoryTheory.MonoidalCategory.MonoidalLeftAction _root_.Opposite

universe w vₘ uₘ v₁ u₁ v₂ u₂

/-! ### Evaluation of Tambara Modules on Monoidal Optics -/

namespace TambaraModule

section EvalOptic

variable {M : Type uₘ} {C : Type u₁} {D : Type u₂}
  [Category.{vₘ} M] [MonoidalCategory M] [Category.{v₁} C] [Category.{v₂} D]
  [MonoidalLeftAction M C] [MonoidalLeftAction M D]

/-- Evaluate a Tambara module `P : TambaraModule.{w} M C D` on a monoidal optic
`p : Optic M S T A B`, sending a concrete representative `Optic.mk m l r` to the composite
`P.strength m A B ≫ Profunctor.dimap P.toProfunctor l r : P(A, B) ⟶ P(S, T)`. -/
@[expose]
def evalOptic (P : TambaraModule.{w} M C D) {S A : C} {T B : D}
    (p : Optic M S T A B) :
    (P.toProfunctor.obj B).obj (op A) ⟶ (P.toProfunctor.obj T).obj (op S) :=
  Optic.lift (fun m l r ↦ P.strength m A B ≫ Profunctor.dimap P.toProfunctor l r)
    (fun {m m'} f l r' ↦ by
      have hl : Profunctor.dimap P.toProfunctor (l ≫ f ⊵ₗ A) r' =
          (P.toProfunctor.obj (m' ⊙ₗ B)).map (f ⊵ₗ A).op ≫
            Profunctor.dimap P.toProfunctor l r' := by
        rw [← Profunctor.dimap_id_right P.toProfunctor (f ⊵ₗ A), Profunctor.dimap_comp,
          Category.id_comp]
      have hr : Profunctor.dimap P.toProfunctor l (f ⊵ₗ B ≫ r') =
          (P.toProfunctor.map (f ⊵ₗ B)).app (op (m ⊙ₗ A)) ≫
            Profunctor.dimap P.toProfunctor l r' := by
        rw [← Profunctor.dimap_id_left P.toProfunctor _ (f ⊵ₗ B), Profunctor.dimap_comp,
          Category.comp_id]
      rw [hl, hr, P.strength_slide_assoc]) p

/-- Definitional unfolding of `TambaraModule.evalOptic` via `Optic.lift`. -/
lemma evalOptic_def (P : TambaraModule.{w} M C D) {S A : C} {T B : D}
    (p : Optic M S T A B) :
    P.evalOptic p =
      Optic.lift (fun m l r ↦ P.strength m A B ≫ Profunctor.dimap P.toProfunctor l r)
        (fun {m m'} f l r' ↦ by
          have hl : Profunctor.dimap P.toProfunctor (l ≫ f ⊵ₗ A) r' =
              (P.toProfunctor.obj (m' ⊙ₗ B)).map (f ⊵ₗ A).op ≫
                Profunctor.dimap P.toProfunctor l r' := by
            rw [← Profunctor.dimap_id_right P.toProfunctor (f ⊵ₗ A), Profunctor.dimap_comp,
              Category.id_comp]
          have hr : Profunctor.dimap P.toProfunctor l (f ⊵ₗ B ≫ r') =
              (P.toProfunctor.map (f ⊵ₗ B)).app (op (m ⊙ₗ A)) ≫
                Profunctor.dimap P.toProfunctor l r' := by
            rw [← Profunctor.dimap_id_left P.toProfunctor _ (f ⊵ₗ B), Profunctor.dimap_comp,
              Category.comp_id]
          rw [hl, hr, P.strength_slide_assoc]) p :=
  rfl

/-- Evaluating a Tambara module on a representative `Optic.mk m l r` applies the Tambara strength
at `m` followed by `Profunctor.dimap P.toProfunctor l r`. -/
@[simp, grind =]
lemma evalOptic_mk (P : TambaraModule.{w} M C D) {S A : C} {T B : D}
    (m : M) (l : S ⟶ m ⊙ₗ A) (r : m ⊙ₗ B ⟶ T) :
    P.evalOptic (Optic.mk m l r) = P.strength m A B ≫ Profunctor.dimap P.toProfunctor l r :=
  rfl

/-- Evaluating a Tambara module on the identity optic yields the identity morphism. -/
@[simp]
lemma evalOptic_id (P : TambaraModule.{w} M C D) (A : C) (B : D) :
    P.evalOptic (Optic.id M A B) = 𝟙 ((P.toProfunctor.obj B).obj (op A)) := by
  rw [Optic.id_def, evalOptic_mk, P.strength_unit]

/-- Evaluating a Tambara module contravariantly maps sequential optic composition `Optic.comp p q`
to `P.evalOptic q ≫ P.evalOptic p`. -/
@[simp, reassoc]
lemma evalOptic_comp (P : TambaraModule.{w} M C D) {S X A : C} {T Y B : D}
    (p : Optic M S T X Y) (q : Optic M X Y A B) :
    P.evalOptic (Optic.comp p q) = P.evalOptic q ≫ P.evalOptic p := by
  induction p, q using Optic.ind₂ with
  | _ m l₁ r₁ n l₂ r₂ =>
    simp only [Optic.comp_mk, evalOptic_mk]
    have hdimap :
        Profunctor.dimap P.toProfunctor (l₁ ≫ m ⊴ₗ l₂ ≫ (αₗ m n A).inv)
            ((αₗ m n B).hom ≫ m ⊴ₗ r₂ ≫ r₁) =
          Profunctor.dimap P.toProfunctor (αₗ m n A).inv (αₗ m n B).hom ≫
            Profunctor.dimap P.toProfunctor (m ⊴ₗ l₂) (m ⊴ₗ r₂) ≫
              Profunctor.dimap P.toProfunctor l₁ r₁ := by
      simp [Profunctor.dimap_comp]
    rw [hdimap, P.strength_tensor_assoc, Category.assoc, P.strength_dimap_assoc]

/-- Evaluating a Tambara module on `Optic.adapter M f g` recovers
`Profunctor.dimap P.toProfunctor f g`. -/
@[simp]
lemma evalOptic_adapter (P : TambaraModule.{w} M C D) {S A : C} {T B : D}
    (f : S ⟶ A) (g : B ⟶ T) :
    P.evalOptic (Optic.adapter M f g) = Profunctor.dimap P.toProfunctor f g := by
  rw [Optic.adapter_def, evalOptic_mk, ← Profunctor.dimap_comp, P.strength_unit_assoc]

/-- Evaluating a Tambara module on `Optic.focus m A B` recovers `P.strength m A B`. -/
@[simp]
lemma evalOptic_focus (P : TambaraModule.{w} M C D) (m : M) (A : C) (B : D) :
    P.evalOptic (Optic.focus m A B) = P.strength m A B := by
  rw [Optic.focus_def, evalOptic_mk, Profunctor.dimap_id, Category.comp_id]

/-- Morphisms of Tambara modules `θ : P ⟶ Q` commute naturally with `evalOptic p` for every
monoidal optic `p : Optic M S T A B`. -/
@[reassoc]
lemma evalOptic_naturality {P Q : TambaraModule.{w} M C D} (θ : P ⟶ Q)
    {S A : C} {T B : D} (p : Optic M S T A B) :
    P.evalOptic p ≫ (θ.toNatTrans.app T).app (op S) =
      (θ.toNatTrans.app B).app (op A) ≫ Q.evalOptic p := by
  induction p using Optic.ind with
  | _ m l r =>
    simp only [evalOptic_mk, Category.assoc]
    have hnat₁ := NatTrans.congr_app (θ.toNatTrans.naturality r) (op S)
    simp only [NatTrans.comp_app] at hnat₁
    have hnat₂ := (θ.toNatTrans.app (m ⊙ₗ B)).naturality l.op
    have hdimap :
        Profunctor.dimap P.toProfunctor l r ≫ (θ.toNatTrans.app T).app (op S) =
          (θ.toNatTrans.app (m ⊙ₗ B)).app (op (m ⊙ₗ A)) ≫
            Profunctor.dimap Q.toProfunctor l r := by
      rw [Profunctor.dimap_def, Profunctor.dimap_def, Category.assoc, hnat₁,
        ← Category.assoc ((P.toProfunctor.obj (m ⊙ₗ B)).map l.op), hnat₂, Category.assoc]
    rw [hdimap, θ.comm_strength_assoc]

end EvalOptic

section HomCompatibility

variable {M : Type uₘ} {C : Type u₁}
  [Category.{vₘ} M] [MonoidalCategory M] [Category.{v₁} C] [MonoidalLeftAction M C]

private lemma profunctor_dimap_heq {P Q : _root_.CategoryTheory.Profunctor.{v₁} C C}
    (hPQ : P = Q) {S A B T : C} (l : S ⟶ A) (r : B ⟶ T)
    (x : (P.obj B).obj (op A)) (y : (Q.obj B).obj (op A)) (hxy : HEq x y) :
    HEq (Profunctor.dimap P l r x) (Profunctor.dimap Q l r y) := by
  subst hPQ
  cases hxy
  rfl

/-- Evaluating the canonical Hom Tambara module `TambaraModule.hom M C` on a monoidal optic
`p : Optic M S T A B` and focus morphism `h : A ⟶ B` recovers context plugging `Optic.plug p h`. -/
@[simp, grind =]
lemma evalOptic_hom_apply {S T A B : C} (p : Optic M S T A B) (h : A ⟶ B) :
    dsimp% (TambaraModule.hom M C).evalOptic p h = Optic.plug p h := by
  induction p using Optic.ind with
  | _ m l r =>
    rw [evalOptic_mk, Optic.plug_mk]
    have hs : (TambaraModule.hom M C).strength m A B h = m ⊴ₗ h :=
      TambaraModule.hom_strength_apply M C m A B h
    have h1 := profunctor_dimap_heq (TambaraModule.hom_toProfunctor M C) l r
      ((TambaraModule.hom M C).strength m A B h) (m ⊴ₗ h) (heq_of_eq hs)
    have h2 :
        Profunctor.dimap (_root_.CategoryTheory.Profunctor.id (C := C)) l r (m ⊴ₗ h) =
          l ≫ (m ⊴ₗ h) ≫ r := by
      rw [Profunctor.id_dimap]
      rfl
    exact eq_of_heq (h1.trans (heq_of_eq h2))

end HomCompatibility

/-! ### Pastro–Street Presheaf Equivalence -/

section PresheafEquivalence

variable {M : Type uₘ} {C : Type u₁} {D : Type u₂}
  [Category.{vₘ} M] [MonoidalCategory M] [Category.{v₁} C] [Category.{v₂} D]
  [MonoidalLeftAction M C] [MonoidalLeftAction M D]

/-- Forward presheaf `(OpticCat M C D)ᵒᵖ ⥤ Type w` associated to a Tambara module
`P : TambaraModule.{w} M C D`, sending `op ⟨A, B⟩` to `(P.toProfunctor.obj B).obj (op A)` and
`p.op` to `P.evalOptic p`. -/
@[expose, simps]
def toPresheaf (P : TambaraModule.{w} M C D) :
    (OpticCat M C D)ᵒᵖ ⥤ Type w where
  obj X := (P.toProfunctor.obj (unop X).snd).obj (op (unop X).fst)
  map f := P.evalOptic (Quiver.Hom.unop f)
  map_id X := P.evalOptic_id (unop X).fst (unop X).snd
  map_comp f g := P.evalOptic_comp (Quiver.Hom.unop g) (Quiver.Hom.unop f)

/-- Definitional unfolding of `TambaraModule.toPresheaf`. -/
lemma toPresheaf_def (P : TambaraModule.{w} M C D) :
    P.toPresheaf =
      { obj X := (P.toProfunctor.obj (unop X).snd).obj (op (unop X).fst)
        map f := P.evalOptic (Quiver.Hom.unop f)
        map_id X := P.evalOptic_id (unop X).fst (unop X).snd
        map_comp f g := P.evalOptic_comp (Quiver.Hom.unop g) (Quiver.Hom.unop f) } :=
  rfl

/-- Natural transformation `P.toPresheaf ⟶ Q.toPresheaf` induced by a morphism of Tambara modules
`θ : P ⟶ Q`. -/
@[expose, simps]
def toPresheafMap {P Q : TambaraModule.{w} M C D} (θ : P ⟶ Q) :
    P.toPresheaf ⟶ Q.toPresheaf where
  app X := (θ.toNatTrans.app (unop X).snd).app (op (unop X).fst)
  naturality _ _ f := evalOptic_naturality θ (Quiver.Hom.unop f)

variable (M C D) in
/-- Forward functor $\Phi$ of the Pastro–Street equivalence, embedding Tambara modules into
presheaves on `OpticCat M C D`. -/
@[expose, simps]
def toPresheafFunctor :
    TambaraModule.{w} M C D ⥤ ((OpticCat M C D)ᵒᵖ ⥤ Type w) where
  obj P := P.toPresheaf
  map θ := toPresheafMap θ
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

variable (M C D) in
/-- Definitional unfolding of `TambaraModule.toPresheafFunctor`. -/
lemma toPresheafFunctor_def :
    (toPresheafFunctor.{w} M C D).obj = toPresheaf ∧
      ∀ {P Q : TambaraModule.{w} M C D} (θ : P ⟶ Q),
        (toPresheafFunctor.{w} M C D).map θ = toPresheafMap θ :=
  ⟨rfl, fun _ ↦ rfl⟩

private lemma focus_comp_adapter_action (m : M) {A' A : C} {B B' : D}
    (f : A' ⟶ A) (g : B ⟶ B') :
    Optic.comp (Optic.adapter M (m ⊴ₗ f) (m ⊴ₗ g)) (Optic.focus m A B) =
      Optic.comp (Optic.focus m A' B') (Optic.adapter M f g) := by
  rw [← Optic.mk_eq_adapter_comp_focus, Optic.focus_def, Optic.adapter_def, Optic.comp_mk,
    Category.id_comp, Category.comp_id]
  rw [Optic.congr_iso (ρ_ m)
    (m ⊴ₗ (f ≫ (λₗ A).inv) ≫ (αₗ m (𝟙_ M) A).inv)
    ((αₗ m (𝟙_ M) B).hom ≫ m ⊴ₗ ((λₗ B).hom ≫ g))]
  congr 1
  · rw [actionHomRight_comp_assoc]
    simp
  · rw [actionHomRight_comp]
    have hinv : (ρ_ m).inv ⊵ₗ B ≫ (αₗ m (𝟙_ M) B).hom ≫ m ⊴ₗ (λₗ B).hom = 𝟙 (m ⊙ₗ B) := by
      rw [← cancel_epi ((ρ_ m).hom ⊵ₗ B), hom_inv_actionHomLeft_assoc,
        rightUnitor_actionHom, Category.comp_id]
    simp [reassoc_of% hinv]

/-- Reconstruction of a Tambara module from a presheaf `F : (OpticCat M C D)ᵒᵖ ⥤ Type w`,
restricting `F` along `Optic.adapter` for the profunctor action and evaluating `F` on `Optic.focus`
for the Tambara strengths. -/
@[expose, simps]
def ofPresheaf (F : (OpticCat M C D)ᵒᵖ ⥤ Type w) :
    TambaraModule.{w} M C D where
  toProfunctor :=
    { obj B :=
        { obj A := F.obj (op ⟨unop A, B⟩)
          map f := F.map (Quiver.Hom.op (Optic.adapter M f.unop (𝟙 B) :
            (⟨unop _, B⟩ : OpticCat M C D) ⟶ ⟨unop _, B⟩))
          map_id A := by
            rw [unop_id, Optic.adapter_id]
            exact F.map_id (op ⟨unop A, B⟩)
          map_comp f g := by
            rw [unop_comp, ← F.map_comp, ← op_comp]
            congr 2
            rw [OpticCat.comp_eq, Optic.adapter_comp, Category.id_comp] }
      map {B₁ B₂} g :=
        { app A := F.map (Quiver.Hom.op (Optic.adapter M (𝟙 (unop A)) g :
            (⟨unop A, B₂⟩ : OpticCat M C D) ⟶ ⟨unop A, B₁⟩))
          naturality _ _ f := by
            dsimp only
            rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp]
            congr 2
            rw [OpticCat.comp_eq, OpticCat.comp_eq, Optic.adapter_comp, Optic.adapter_comp,
              Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id] }
      map_id B := by
        ext A : 2
        dsimp only [NatTrans.id_app]
        rw [Optic.adapter_id]
        exact F.map_id (op ⟨unop A, B⟩)
      map_comp f g := by
        ext A : 2
        dsimp only [NatTrans.comp_app]
        rw [← F.map_comp, ← op_comp]
        congr 2
        rw [OpticCat.comp_eq, Optic.adapter_comp, Category.id_comp] }
  strength m A B :=
    F.map (Quiver.Hom.op (Optic.focus m A B : (⟨m ⊙ₗ A, m ⊙ₗ B⟩ : OpticCat M C D) ⟶ ⟨A, B⟩))
  strength_naturality_left m {A' A} f B := by
    dsimp only [unop_op]
    rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp]
    congr 2
    rw [OpticCat.comp_eq, OpticCat.comp_eq, ← actionHomRight_id m B]
    exact focus_comp_adapter_action m f (𝟙 B)
  strength_naturality_right m A {B B'} g := by
    dsimp only [unop_op]
    rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp]
    congr 2
    rw [OpticCat.comp_eq, OpticCat.comp_eq, ← actionHomRight_id m A]
    exact focus_comp_adapter_action m (𝟙 A) g
  strength_slide {m m'} h A B := by
    dsimp only [unop_op]
    rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp]
    congr 2
    rw [OpticCat.comp_eq, OpticCat.comp_eq, ← Optic.mk_eq_adapter_comp_focus,
      ← Optic.mk_eq_adapter_comp_focus]
    simpa using Optic.slide h (𝟙 (m ⊙ₗ A)) (𝟙 (m' ⊙ₗ B))
  strength_unit A B := by
    rw [Profunctor.dimap_def]
    dsimp only [Quiver.Hom.unop_op, unop_op]
    rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp]
    have hid :
        (((Optic.adapter M (𝟙 A) (λₗ B).hom :
              (⟨A, B⟩ : OpticCat M C D) ⟶ ⟨A, 𝟙_ M ⊙ₗ B⟩) ≫
            (Optic.adapter M (λₗ A).inv (𝟙 (𝟙_ M ⊙ₗ B)) :
              (⟨A, 𝟙_ M ⊙ₗ B⟩ : OpticCat M C D) ⟶ ⟨𝟙_ M ⊙ₗ A, 𝟙_ M ⊙ₗ B⟩)) ≫
          (Optic.focus (𝟙_ M) A B :
            (⟨𝟙_ M ⊙ₗ A, 𝟙_ M ⊙ₗ B⟩ : OpticCat M C D) ⟶ ⟨A, B⟩)) =
        𝟙 (⟨A, B⟩ : OpticCat M C D) := by
      simp only [OpticCat.comp_eq, OpticCat.id_eq]
      rw [Optic.adapter_comp, Category.id_comp, Category.id_comp,
        ← Optic.mk_eq_adapter_comp_focus, Optic.id_def]
    rw [hid, op_id, F.map_id]
  strength_tensor m n A B := by
    rw [Profunctor.dimap_def]
    dsimp only [Quiver.Hom.unop_op, unop_op]
    rw [← F.map_comp, ← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, ← op_comp]
    congr 2
    simp only [OpticCat.comp_eq]
    rw [Optic.adapter_comp, Category.id_comp, Category.id_comp, ← Optic.focus_comp_focus]

/-- Definitional characterization of the carrier and strength of `TambaraModule.ofPresheaf`. -/
lemma ofPresheaf_def (F : (OpticCat M C D)ᵒᵖ ⥤ Type w) :
    (∀ (B : D) (A : Cᵒᵖ),
      (((ofPresheaf F).toProfunctor).obj B).obj A = F.obj (op ⟨unop A, B⟩)) ∧
    (∀ (m : M) (A : C) (B : D),
      (ofPresheaf F).strength m A B =
        F.map (Quiver.Hom.op (Optic.focus m A B :
          (⟨m ⊙ₗ A, m ⊙ₗ B⟩ : OpticCat M C D) ⟶ ⟨A, B⟩))) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- `Profunctor.dimap (ofPresheaf F).toProfunctor f g` coincides with `F.map` on
`Optic.adapter M f g`. -/
@[simp]
lemma ofPresheaf_dimap (F : (OpticCat M C D)ᵒᵖ ⥤ Type w)
    {S A : C} {T B : D} (f : S ⟶ A) (g : B ⟶ T) :
    Profunctor.dimap (ofPresheaf F).toProfunctor f g =
      F.map (Quiver.Hom.op (Optic.adapter M f g : (⟨S, T⟩ : OpticCat M C D) ⟶ ⟨A, B⟩)) := by
  ext x
  dsimp [Profunctor.dimap_def]
  have h :
      (F.map (Quiver.Hom.op (Optic.adapter M f (𝟙 B) :
          (⟨S, B⟩ : OpticCat M C D) ⟶ ⟨A, B⟩)) ≫
        F.map (Quiver.Hom.op (Optic.adapter M (𝟙 S) g :
          (⟨S, T⟩ : OpticCat M C D) ⟶ ⟨S, B⟩))) =
      F.map (Quiver.Hom.op (Optic.adapter M f g : (⟨S, T⟩ : OpticCat M C D) ⟶ ⟨A, B⟩)) := by
    rw [← F.map_comp, ← op_comp]
    congr 2
    rw [OpticCat.comp_eq, Optic.adapter_comp, Category.id_comp, Category.id_comp]
  exact ConcreteCategory.congr_hom h x

/-- Evaluating `TambaraModule.ofPresheaf F` on any optic `p` recovers `F.map p.op` via the
canonical adapter-focus factorization `Optic.mk_eq_adapter_comp_focus`. -/
@[simp]
lemma evalOptic_ofPresheaf (F : (OpticCat M C D)ᵒᵖ ⥤ Type w)
    {S A : C} {T B : D} (p : Optic M S T A B) :
    (ofPresheaf F).evalOptic p =
      F.map (Quiver.Hom.op (p : (⟨S, T⟩ : OpticCat M C D) ⟶ ⟨A, B⟩)) := by
  induction p using Optic.ind with
  | _ m l r =>
    rw [evalOptic_mk, ofPresheaf_dimap]
    ext y
    dsimp [ofPresheaf]
    have hm :
        (F.map (Quiver.Hom.op (Optic.focus m A B :
            (⟨m ⊙ₗ A, m ⊙ₗ B⟩ : OpticCat M C D) ⟶ ⟨A, B⟩)) ≫
          F.map (Quiver.Hom.op (Optic.adapter M l r :
            (⟨S, T⟩ : OpticCat M C D) ⟶ ⟨m ⊙ₗ A, m ⊙ₗ B⟩))) =
        F.map (Quiver.Hom.op (Optic.mk m l r : (⟨S, T⟩ : OpticCat M C D) ⟶ ⟨A, B⟩)) := by
      rw [← F.map_comp, ← op_comp]
      congr 2
      rw [OpticCat.comp_eq, ← Optic.mk_eq_adapter_comp_focus]
    exact ConcreteCategory.congr_hom hm y

/-- Morphism of Tambara modules `ofPresheaf F ⟶ ofPresheaf G` induced by a natural transformation
`η : F ⟶ G` of optic presheaves. -/
@[expose, simps]
def ofPresheafMap {F G : (OpticCat M C D)ᵒᵖ ⥤ Type w} (η : F ⟶ G) :
    ofPresheaf F ⟶ ofPresheaf G where
  toNatTrans :=
    { app B :=
        { app A := η.app (op ⟨unop A, B⟩)
          naturality {A₁ A₂} f := η.naturality
            (Quiver.Hom.op (Optic.adapter M f.unop (𝟙 B) :
              (⟨unop A₂, B⟩ : OpticCat M C D) ⟶ ⟨unop A₁, B⟩)) }
      naturality {B₁ B₂} g := by
        ext A : 2
        exact η.naturality
          (Quiver.Hom.op (Optic.adapter M (𝟙 (unop A)) g :
            (⟨unop A, B₂⟩ : OpticCat M C D) ⟶ ⟨unop A, B₁⟩)) }
  comm_strength m A B := by
    ext x
    let p : (⟨m ⊙ₗ A, m ⊙ₗ B⟩ : OpticCat M C D) ⟶ ⟨A, B⟩ := Optic.focus m A B
    exact ConcreteCategory.congr_hom (η.naturality (Quiver.Hom.op p)) x

variable (M C D) in
/-- Reconstruction functor $\Psi$ of the Pastro–Street equivalence, turning presheaves on
`OpticCat M C D` into Tambara modules. -/
@[expose, simps]
def ofPresheafFunctor :
    ((OpticCat M C D)ᵒᵖ ⥤ Type w) ⥤ TambaraModule.{w} M C D where
  obj F := ofPresheaf F
  map η := ofPresheafMap η
  map_id _ := by apply hom_ext; ext B A x; rfl
  map_comp _ _ := by apply hom_ext; ext B A x; rfl

variable (M C D) in
/-- Definitional unfolding of `TambaraModule.ofPresheafFunctor`. -/
lemma ofPresheafFunctor_def :
    (ofPresheafFunctor.{w} M C D).obj = ofPresheaf ∧
      ∀ {F G : (OpticCat M C D)ᵒᵖ ⥤ Type w} (η : F ⟶ G),
        (ofPresheafFunctor.{w} M C D).map η = ofPresheafMap η :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- Component isomorphism `P ≅ ofPresheaf P.toPresheaf` of the unit of the Pastro–Street
equivalence. -/
@[expose, simps!]
def unitPresheafIso (P : TambaraModule.{w} M C D) :
    P ≅ ofPresheaf P.toPresheaf :=
  isoMk
    (NatIso.ofComponents
      (fun B ↦ NatIso.ofComponents
        (fun A ↦ { hom := 𝟙 ((P.toProfunctor.obj B).obj A),
                   inv := 𝟙 ((P.toProfunctor.obj B).obj A) })
        (fun {A₁ A₂} f ↦ by
          rcases A₁ with ⟨A₁⟩
          rcases A₂ with ⟨A₂⟩
          ext x
          dsimp [ofPresheaf]
          have h := evalOptic_adapter P f.unop (𝟙 B)
          rw [Profunctor.dimap_id_right] at h
          exact (ConcreteCategory.congr_hom h x).symm))
      (fun {B₁ B₂} g ↦ by
        ext ⟨A⟩ x
        dsimp [ofPresheaf]
        have h := evalOptic_adapter P (𝟙 A) g
        rw [Profunctor.dimap_id_left] at h
        exact (ConcreteCategory.congr_hom h x).symm))
    (fun m A B ↦ by
      ext x
      dsimp [ofPresheaf]
      exact (ConcreteCategory.congr_hom (evalOptic_focus P m A B) x).symm)

/-- Component isomorphism `(ofPresheaf F).toPresheaf ≅ F` of the counit of the Pastro–Street
equivalence. -/
@[expose, simps!]
def counitPresheafIso (F : (OpticCat M C D)ᵒᵖ ⥤ Type w) :
    (ofPresheaf F).toPresheaf ≅ F :=
  NatIso.ofComponents
    (fun X ↦
      { hom := TypeCat.ofHom (fun x : F.obj (op ⟨(unop X).fst, (unop X).snd⟩) ↦
          (by rcases X with ⟨⟨_, _⟩⟩; exact x : F.obj X))
        inv := TypeCat.ofHom (fun x : F.obj X ↦
          (by rcases X with ⟨⟨_, _⟩⟩; exact x : F.obj (op ⟨(unop X).fst, (unop X).snd⟩)))
        hom_inv_id := by rcases X with ⟨⟨_, _⟩⟩; rfl
        inv_hom_id := by rcases X with ⟨⟨_, _⟩⟩; rfl })
    (fun {X Y} f ↦ by
      rcases X with ⟨⟨A, B⟩⟩
      rcases Y with ⟨⟨S, T⟩⟩
      ext x
      dsimp [ofPresheaf]
      let p : Optic M S T A B := Quiver.Hom.unop f
      exact ConcreteCategory.congr_hom (evalOptic_ofPresheaf F p) x)

variable (M C D) in
/-- The **Pastro–Street Presheaf Equivalence**: the category of Tambara modules
`TambaraModule.{w} M C D` over left `M`-actions on `C` and `D` is equivalent to the category of
`Type w`-valued presheaves `(OpticCat M C D)ᵒᵖ ⥤ Type w` on monoidal optics. -/
@[expose, simps!]
def presheafEquivalence :
    TambaraModule.{w} M C D ≌ ((OpticCat M C D)ᵒᵖ ⥤ Type w) where
  functor := toPresheafFunctor M C D
  inverse := ofPresheafFunctor M C D
  unitIso := NatIso.ofComponents unitPresheafIso (fun _ ↦ by apply hom_ext; ext B ⟨A⟩ x; rfl)
  counitIso := NatIso.ofComponents counitPresheafIso (fun _ ↦ by ext ⟨⟨A, B⟩⟩ x; rfl)
  functor_unitIso_comp _ := by ext ⟨⟨A, B⟩⟩ x; rfl

variable (M C D) in
/-- Definitional characterization of the functors of `TambaraModule.presheafEquivalence`. -/
lemma presheafEquivalence_def :
    (presheafEquivalence.{w} M C D).functor = toPresheafFunctor M C D ∧
      (presheafEquivalence.{w} M C D).inverse = ofPresheafFunctor M C D :=
  ⟨rfl, rfl⟩

end PresheafEquivalence

/-! ### Free Yoneda Tambara Module -/

section YonedaTambara

variable {M : Type uₘ} {C : Type u₁} {D : Type u₂}
  [Category.{vₘ} M] [MonoidalCategory M] [Category.{v₁} C] [Category.{v₂} D]
  [MonoidalLeftAction M C] [MonoidalLeftAction M D]

variable (M) in
/-- The **free Yoneda Tambara module** $\Upsilon_{(A, B)}$ on `(A, B) ∈ C × D`, constructed as
`TambaraModule.ofPresheaf (yoneda.obj ⟨A, B⟩)`, with heteromorphism sets `Optic M S T A B`,
dimap `p ↦ Optic.comp (Optic.adapter M f g) p`, and Tambara strength
`p ↦ Optic.comp (Optic.focus m S T) p`. -/
@[expose, simps!]
def yoneda (A : C) (B : D) : TambaraModule.{max uₘ v₁ v₂} M C D :=
  ofPresheaf (_root_.CategoryTheory.yoneda.obj (⟨A, B⟩ : OpticCat M C D))

variable (M) in
/-- Definitional unfolding of `TambaraModule.yoneda M A B`. -/
lemma yoneda_def (A : C) (B : D) :
    yoneda M A B = ofPresheaf (_root_.CategoryTheory.yoneda.obj (⟨A, B⟩ : OpticCat M C D)) :=
  rfl

/-- Pointwise action of `Profunctor.dimap (yoneda M A B).toProfunctor f g` by precomposition with
`Optic.adapter M f g`. -/
@[simp, grind =]
lemma yoneda_dimap_apply (A : C) (B : D) {S S' : C} {T T' : D}
    (f : S ⟶ S') (g : T' ⟶ T) (p : Optic M S' T' A B) :
    Profunctor.dimap (yoneda M A B).toProfunctor f g p =
      Optic.comp (Optic.adapter M f g) p := by
  have h := ofPresheaf_dimap (_root_.CategoryTheory.yoneda.obj (⟨A, B⟩ : OpticCat M C D)) f g
  exact ConcreteCategory.congr_hom h p

/-- Pointwise action of `(yoneda M A B).strength m S T` by precomposition with
`Optic.focus m S T`. -/
@[simp, grind =]
lemma yoneda_strength_apply (A : C) (B : D) (m : M) (S : C) (T : D)
    (p : Optic M S T A B) :
    (yoneda M A B).strength m S T p =
      Optic.comp (Optic.focus m S T) p :=
  rfl

/-- Explicit action of `Profunctor.dimap (yoneda M A B).toProfunctor f g` on
`Optic.mk n l r`. -/
lemma yoneda_dimap_mk (A : C) (B : D) {S S' : C} {T T' : D}
    (f : S ⟶ S') (g : T' ⟶ T) (n : M) (l : S' ⟶ n ⊙ₗ A) (r : n ⊙ₗ B ⟶ T') :
    Profunctor.dimap (yoneda M A B).toProfunctor f g (Optic.mk n l r) =
      Optic.mk n (f ≫ l) (r ≫ g) := by
  rw [yoneda_dimap_apply, Optic.mk_eq_adapter_comp_focus,
    ← Optic.comp_assoc, Optic.adapter_comp, ← Optic.mk_eq_adapter_comp_focus]

/-- Explicit action of `(yoneda M A B).strength m S T` on `Optic.mk n l r`. -/
lemma yoneda_strength_mk (A : C) (B : D) (m n : M)
    {S : C} {T : D} (l : S ⟶ n ⊙ₗ A) (r : n ⊙ₗ B ⟶ T) :
    (yoneda M A B).strength m S T (Optic.mk n l r) =
      Optic.mk (m ⊗ n) (m ⊴ₗ l ≫ (αₗ m n A).inv) ((αₗ m n B).hom ≫ m ⊴ₗ r) := by
  rw [yoneda_strength_apply, Optic.focus_def, Optic.comp_mk, Category.id_comp, Category.comp_id]

/-- Evaluating the free Yoneda Tambara module `yoneda M A B` on an optic `p` precomposes `q` with
`p`. -/
@[simp, grind =]
lemma evalOptic_yoneda_apply (A : C) (B : D) {S S' : C} {T T' : D}
    (p : Optic M S T S' T') (q : Optic M S' T' A B) :
    (yoneda M A B).evalOptic p q = Optic.comp p q := by
  have h :=
    evalOptic_ofPresheaf (_root_.CategoryTheory.yoneda.obj (⟨A, B⟩ : OpticCat M C D)) p
  exact ConcreteCategory.congr_hom h q

/-- Covariant functoriality of the free Yoneda Tambara module along a monoidal optic
`q : Optic M A B A' B'`, sending `p : Optic M (unop S) T A B` to `Optic.comp p q`. -/
@[expose]
def yonedaMap {A A' : C} {B B' : D} (q : Optic M A B A' B') :
    yoneda M A B ⟶ yoneda M A' B' :=
  ofPresheafMap (_root_.CategoryTheory.yoneda.map (q : (⟨A, B⟩ : OpticCat M C D) ⟶ ⟨A', B'⟩))

/-- Definitional unfolding of `TambaraModule.yonedaMap`. -/
lemma yonedaMap_def {A A' : C} {B B' : D} (q : Optic M A B A' B') :
    yonedaMap q =
      ofPresheafMap
        (_root_.CategoryTheory.yoneda.map (q : (⟨A, B⟩ : OpticCat M C D) ⟶ ⟨A', B'⟩)) :=
  rfl

/-- Evaluating `TambaraModule.yonedaMap q` on an optic `p` postcomposes `p` with `q`. -/
@[simp, grind =]
lemma yonedaMap_app_apply {A A' : C} {B B' : D} (q : Optic M A B A' B')
    (T : D) (S : Cᵒᵖ) (p : Optic M (unop S) T A B) :
    dsimp% ((yonedaMap q).toNatTrans.app T).app S p = Optic.comp p q :=
  rfl

/-- `TambaraModule.yonedaMap` maps the identity optic `Optic.id M A B` to the identity Tambara
morphism on `yoneda M A B`. -/
@[simp]
lemma yonedaMap_id (A : C) (B : D) :
    yonedaMap (Optic.id M A B) = 𝟙 (yoneda M A B) := by
  apply hom_ext
  ext T ⟨S⟩ (p : Optic M S T A B)
  change ((yonedaMap (Optic.id M A B)).toNatTrans.app T).app (op S) p = p
  rw [yonedaMap_app_apply, Optic.comp_id]

/-- `TambaraModule.yonedaMap` maps sequential optic composition `Optic.comp q₁ q₂` covariantly to
composition of Tambara morphisms `yonedaMap q₁ ≫ yonedaMap q₂`. -/
@[simp, reassoc]
lemma yonedaMap_comp {A A' A'' : C} {B B' B'' : D}
    (q₁ : Optic M A B A' B') (q₂ : Optic M A' B' A'' B'') :
    yonedaMap (Optic.comp q₁ q₂) = yonedaMap q₁ ≫ yonedaMap q₂ := by
  apply hom_ext
  ext T ⟨S⟩ (p : Optic M S T A B)
  change ((yonedaMap (Optic.comp q₁ q₂)).toNatTrans.app T).app (op S) p =
    ((yonedaMap q₂).toNatTrans.app T).app (op S)
      (((yonedaMap q₁).toNatTrans.app T).app (op S) p)
  rw [yonedaMap_app_apply, yonedaMap_app_apply, yonedaMap_app_apply, Optic.comp_assoc]

variable (M C D) in
/-- Covariant Yoneda functor `OpticCat M C D ⥤ TambaraModule.{max uₘ v₁ v₂} M C D`, sending `X` to
the free Tambara module `TambaraModule.yoneda M X.fst X.snd` and a monoidal optic `q` to
`TambaraModule.yonedaMap q`. -/
@[expose, simps]
def yonedaFunctor :
    OpticCat M C D ⥤ TambaraModule.{max uₘ v₁ v₂} M C D where
  obj X := yoneda M X.fst X.snd
  map q := yonedaMap q
  map_id X := yonedaMap_id X.fst X.snd
  map_comp q₁ q₂ := yonedaMap_comp q₁ q₂

variable (M C D) in
/-- Definitional unfolding of `TambaraModule.yonedaFunctor`. -/
lemma yonedaFunctor_def :
    yonedaFunctor M C D =
      { obj X := yoneda M X.fst X.snd
        map q := yonedaMap q
        map_id X := yonedaMap_id X.fst X.snd
        map_comp q₁ q₂ := yonedaMap_comp q₁ q₂ } :=
  rfl

/-- Canonical Tambara module morphism `yoneda M A B ⟶ P` classifying an element
`x : (P.toProfunctor.obj B).obj (op A)`, sending `p : Optic M S T A B` to `P.evalOptic p x`. -/
@[expose, simps!]
def yonedaHomOfElem (P : TambaraModule.{max uₘ v₁ v₂} M C D) (A : C) (B : D)
    (x : (P.toProfunctor.obj B).obj (op A)) :
    yoneda M A B ⟶ P where
  toNatTrans :=
    { app T :=
        { app S := TypeCat.ofHom (fun p : Optic M (unop S) T A B ↦
            (by rcases S with ⟨S⟩; exact P.evalOptic p x : (P.toProfunctor.obj T).obj S))
          naturality {S₁ S₂} f := by
            rcases S₁ with ⟨S₁⟩
            rcases S₂ with ⟨S₂⟩
            ext p
            dsimp [yoneda, ofPresheaf]
            have h := ConcreteCategory.congr_hom
              (P.evalOptic_comp (Optic.adapter M f.unop (𝟙 T)) p) x
            rw [evalOptic_adapter, Profunctor.dimap_id_right] at h
            exact h }
      naturality {T₁ T₂} g := by
        ext ⟨S⟩ p
        dsimp [yoneda, ofPresheaf]
        have h := ConcreteCategory.congr_hom (P.evalOptic_comp (Optic.adapter M (𝟙 S) g) p) x
        rw [evalOptic_adapter, Profunctor.dimap_id_left] at h
        exact h }
  comm_strength m S T := by
    ext p
    dsimp [yoneda, ofPresheaf]
    have h := ConcreteCategory.congr_hom (P.evalOptic_comp (Optic.focus m S T) p) x
    rw [evalOptic_focus] at h
    exact h

/-- **Yoneda Equivalence for Tambara Modules**: morphisms `yoneda M A B ⟶ P` stand in bijection
with `(P.toProfunctor.obj B).obj (op A)` via evaluation at `Optic.id M A B`. -/
@[expose, simps]
def yonedaHomEquiv (P : TambaraModule.{max uₘ v₁ v₂} M C D) (A : C) (B : D) :
    (yoneda M A B ⟶ P) ≃ (P.toProfunctor.obj B).obj (op A) where
  toFun θ := (θ.toNatTrans.app B).app (op A) (Optic.id M A B)
  invFun x := yonedaHomOfElem P A B x
  left_inv θ := by
    apply hom_ext
    ext T ⟨S⟩ (p : Optic M S T A B)
    dsimp [yonedaHomOfElem]
    have hnat := ConcreteCategory.congr_hom (evalOptic_naturality θ p) (Optic.id M A B)
    have hyon : (yoneda M A B).evalOptic p (Optic.id M A B) = p := by
      rw [evalOptic_yoneda_apply, Optic.comp_id]
    change P.evalOptic p ((θ.toNatTrans.app B).app (op A) (Optic.id M A B)) =
      (θ.toNatTrans.app T).app (op S) p
    have hnat' : (θ.toNatTrans.app T).app (op S)
        ((yoneda M A B).evalOptic p (Optic.id M A B)) =
      P.evalOptic p ((θ.toNatTrans.app B).app (op A) (Optic.id M A B)) := hnat
    rw [hyon] at hnat'
    exact hnat'.symm
  right_inv x := by
    dsimp [yonedaHomOfElem]
    exact ConcreteCategory.congr_hom (P.evalOptic_id A B) x

/-- Naturality of `TambaraModule.yonedaHomEquiv` with respect to Tambara module morphisms
`φ : P ⟶ Q`. -/
lemma yonedaHomEquiv_naturality {P Q : TambaraModule.{max uₘ v₁ v₂} M C D}
    (φ : P ⟶ Q) (A : C) (B : D) (θ : yoneda M A B ⟶ P) :
    yonedaHomEquiv Q A B (θ ≫ φ) =
      (φ.toNatTrans.app B).app (op A) (yonedaHomEquiv P A B θ) :=
  rfl

/-- Naturality of `TambaraModule.yonedaHomEquiv` in `(A, B)` along an arbitrary monoidal optic
`q : Optic M A B A' B'`: precomposing `θ : yoneda M A' B' ⟶ P` with `yonedaMap q` corresponds to
evaluating `P.evalOptic q` on `yonedaHomEquiv P A' B' θ`. -/
lemma yonedaHomEquiv_naturality_optic
    (P : TambaraModule.{max uₘ v₁ v₂} M C D) {A A' : C} {B B' : D}
    (q : Optic M A B A' B') (θ : yoneda M A' B' ⟶ P) :
    yonedaHomEquiv P A B (yonedaMap q ≫ θ) =
      P.evalOptic q (yonedaHomEquiv P A' B' θ) := by
  dsimp [yonedaHomEquiv]
  have hnat := ConcreteCategory.congr_hom (evalOptic_naturality θ q) (Optic.id M A' B')
  have hyon : (yoneda M A' B').evalOptic q (Optic.id M A' B') = q := by
    rw [evalOptic_yoneda_apply, Optic.comp_id]
  have hmap : ((yonedaMap q).toNatTrans.app B).app (op A) (Optic.id M A B) = q := by
    rw [yonedaMap_app_apply, Optic.id_comp]
  change (θ.toNatTrans.app B).app (op A)
      (((yonedaMap q).toNatTrans.app B).app (op A) (Optic.id M A B)) =
    P.evalOptic q ((θ.toNatTrans.app B').app (op A') (Optic.id M A' B'))
  have hnat' : (θ.toNatTrans.app B).app (op A)
      ((yoneda M A' B').evalOptic q (Optic.id M A' B')) =
    P.evalOptic q ((θ.toNatTrans.app B').app (op A') (Optic.id M A' B')) := hnat
  rw [hyon] at hnat'
  rw [hmap, hnat']

/-- Inverse naturality of `TambaraModule.yonedaHomEquiv` in `(A, B)` along a monoidal optic
`q : Optic M A B A' B'`: precomposing `(yonedaHomEquiv P A' B').symm x` with `yonedaMap q`
classifies `P.evalOptic q x`. -/
lemma yonedaHomEquiv_symm_naturality_optic
    (P : TambaraModule.{max uₘ v₁ v₂} M C D) {A A' : C} {B B' : D}
    (q : Optic M A B A' B') (x : (P.toProfunctor.obj B').obj (op A')) :
    yonedaMap q ≫ (yonedaHomEquiv P A' B').symm x =
      (yonedaHomEquiv P A B).symm (P.evalOptic q x) := by
  apply (yonedaHomEquiv P A B).injective
  rw [yonedaHomEquiv_naturality_optic, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Naturality of `TambaraModule.yonedaHomEquiv` in `(A, B) ∈ C × Dᵒᵖ` along boundary morphisms
`f : A ⟶ A'` and `g : B' ⟶ B`, intertwining precomposition by `yonedaMap (Optic.adapter M f g)` with
`Profunctor.dimap P.toProfunctor f g`. -/
lemma yonedaHomEquiv_naturality_adapter
    (P : TambaraModule.{max uₘ v₁ v₂} M C D) {A A' : C} {B B' : D}
    (f : A ⟶ A') (g : B' ⟶ B) (θ : yoneda M A' B' ⟶ P) :
    yonedaHomEquiv P A B (yonedaMap (Optic.adapter M f g) ≫ θ) =
      Profunctor.dimap P.toProfunctor f g (yonedaHomEquiv P A' B' θ) := by
  rw [yonedaHomEquiv_naturality_optic, evalOptic_adapter]

/-- Inverse naturality of `TambaraModule.yonedaHomEquiv` in `(A, B) ∈ C × Dᵒᵖ` along boundary
morphisms `f : A ⟶ A'` and `g : B' ⟶ B`. -/
lemma yonedaHomEquiv_symm_naturality_adapter
    (P : TambaraModule.{max uₘ v₁ v₂} M C D) {A A' : C} {B B' : D}
    (f : A ⟶ A') (g : B' ⟶ B) (x : (P.toProfunctor.obj B').obj (op A')) :
    yonedaMap (Optic.adapter M f g) ≫ (yonedaHomEquiv P A' B').symm x =
      (yonedaHomEquiv P A B).symm (Profunctor.dimap P.toProfunctor f g x) := by
  rw [yonedaHomEquiv_symm_naturality_optic, evalOptic_adapter]

end YonedaTambara

end TambaraModule

/-! ### End of Polymorphic Tambara Transformations and Profunctor Optic Representation -/

/-- Element of the end $\int_{P \in \mathbf{Tamb}_{\mathcal{M}}(\mathcal{C}, \mathcal{D})}
\mathbf{Set}(P(A, B), P(S, T))$: a polymorphic family of morphisms
`P(A, B) ⟶ P(S, T)` natural across all Tambara modules `P : TambaraModule.{max uₘ v₁ v₂} M C D`
and Tambara morphisms `θ : P ⟶ Q`. -/
@[pp_with_univ, ext]
structure TambaraEndHom (M : Type uₘ) {C : Type u₁} {D : Type u₂}
    [Category.{vₘ} M] [MonoidalCategory M] [Category.{v₁} C] [Category.{v₂} D]
    [MonoidalLeftAction M C] [MonoidalLeftAction M D]
    (S : C) (T : D) (A : C) (B : D) :
    Type (max uₘ u₁ u₂ v₁ v₂ + 1) where
  /-- Component transformation `P(A, B) ⟶ P(S, T)` at a Tambara module `P`. -/
  app (P : TambaraModule.{max uₘ v₁ v₂} M C D) :
    (P.toProfunctor.obj B).obj (op A) ⟶ (P.toProfunctor.obj T).obj (op S)
  /-- Naturality of `app` across every Tambara module morphism `θ : P ⟶ Q`. -/
  naturality {P Q : TambaraModule.{max uₘ v₁ v₂} M C D} (θ : P ⟶ Q) :
    app P ≫ (θ.toNatTrans.app T).app (op S) =
      (θ.toNatTrans.app B).app (op A) ≫ app Q := by cat_disch

attribute [reassoc (attr := simp)] TambaraEndHom.naturality

section ProfunctorRepresentation

variable {M : Type uₘ} {C : Type u₁} {D : Type u₂}
  [Category.{vₘ} M] [MonoidalCategory M] [Category.{v₁} C] [Category.{v₂} D]
  [MonoidalLeftAction M C] [MonoidalLeftAction M D]

variable (M) in
/-- Identity polymorphic Tambara transformation in `TambaraEndHom M A B A B`, acting as the
identity on every Tambara module `P`. -/
@[expose, simps]
def TambaraEndHom.id (A : C) (B : D) : TambaraEndHom M A B A B where
  app P := 𝟙 ((P.toProfunctor.obj B).obj (op A))

variable (M) in
/-- Definitional unfolding of `TambaraEndHom.id`. -/
lemma TambaraEndHom.id_def (A : C) (B : D) :
    TambaraEndHom.id M A B = { app P := 𝟙 ((P.toProfunctor.obj B).obj (op A)) } :=
  rfl

/-- Sequential composition of polymorphic Tambara transformations `τ₁ : TambaraEndHom M S T X Y`
and `τ₂ : TambaraEndHom M X Y A B`, defined componentwise by `τ₂.app P ≫ τ₁.app P` matching
sequential optic composition. -/
@[expose, simps]
def TambaraEndHom.comp {S X A : C} {T Y B : D}
    (τ₁ : TambaraEndHom M S T X Y) (τ₂ : TambaraEndHom M X Y A B) :
    TambaraEndHom M S T A B where
  app P := τ₂.app P ≫ τ₁.app P
  naturality θ := by
    rw [Category.assoc, τ₁.naturality, ← Category.assoc, τ₂.naturality, Category.assoc]

/-- Definitional unfolding of `TambaraEndHom.comp`. -/
lemma TambaraEndHom.comp_def {S X A : C} {T Y B : D}
    (τ₁ : TambaraEndHom M S T X Y) (τ₂ : TambaraEndHom M X Y A B) :
    (TambaraEndHom.comp τ₁ τ₂).app = fun P ↦ τ₂.app P ≫ τ₁.app P :=
  rfl

variable (M) in
/-- **Fundamental Profunctor Optic Representation**: monoidal optics `Optic M S T A B` stand in
canonical bijection with polymorphic Tambara transformations `TambaraEndHom M S T A B`, sending an
optic `p` to `(fun P ↦ P.evalOptic p)` and a family `τ` to
`τ.app (TambaraModule.yoneda M A B) (Optic.id M A B)`. -/
@[expose, simps apply_app]
def opticEquivTambaraEndHom (S : C) (T : D) (A : C) (B : D) :
    Optic M S T A B ≃ TambaraEndHom M S T A B where
  toFun p :=
    { app P := P.evalOptic p
      naturality θ := TambaraModule.evalOptic_naturality θ p }
  invFun τ := τ.app (TambaraModule.yoneda M A B) (Optic.id M A B)
  left_inv p := by
    dsimp only
    rw [TambaraModule.evalOptic_yoneda_apply, Optic.comp_id]
  right_inv τ := by
    ext P x
    let θ := TambaraModule.yonedaHomOfElem P A B x
    have hnat := ConcreteCategory.congr_hom (τ.naturality θ) (Optic.id M A B)
    have hθ : (θ.toNatTrans.app B).app (op A) (Optic.id M A B) = x := by
      dsimp [θ, TambaraModule.yonedaHomOfElem]
      exact ConcreteCategory.congr_hom (P.evalOptic_id A B) x
    have hnat' : (θ.toNatTrans.app T).app (op S)
        (τ.app (TambaraModule.yoneda M A B) (Optic.id M A B)) =
      τ.app P ((θ.toNatTrans.app B).app (op A) (Optic.id M A B)) := hnat
    rw [hθ] at hnat'
    exact hnat'

/-- Explicit inverse formula for `opticEquivTambaraEndHom`, evaluating a polymorphic family `τ` at
`TambaraModule.yoneda M A B` on `Optic.id M A B`. -/
lemma opticEquivTambaraEndHom_symm_apply (S : C) (T : D) (A : C) (B : D)
    (τ : TambaraEndHom M S T A B) :
    (opticEquivTambaraEndHom M S T A B).symm τ =
      τ.app (TambaraModule.yoneda M A B) (Optic.id M A B) :=
  rfl

/-- Under `opticEquivTambaraEndHom`, `Optic.id M A B` corresponds to `TambaraEndHom.id M A B`. -/
@[simp]
lemma opticEquivTambaraEndHom_id (A : C) (B : D) :
    opticEquivTambaraEndHom M A B A B (Optic.id M A B) = TambaraEndHom.id M A B := by
  ext P x
  exact ConcreteCategory.congr_hom (P.evalOptic_id A B) x

/-- Under `(opticEquivTambaraEndHom M A B A B).symm`, `TambaraEndHom.id M A B` evaluates to
`Optic.id M A B`. -/
@[simp]
lemma opticEquivTambaraEndHom_symm_id (A : C) (B : D) :
    (opticEquivTambaraEndHom M A B A B).symm (TambaraEndHom.id M A B) = Optic.id M A B :=
  rfl

/-- Under `opticEquivTambaraEndHom`, `Optic.comp p q` corresponds to `TambaraEndHom.comp`. -/
@[simp]
lemma opticEquivTambaraEndHom_comp {S X A : C} {T Y B : D}
    (p : Optic M S T X Y) (q : Optic M X Y A B) :
    opticEquivTambaraEndHom M S T A B (Optic.comp p q) =
      TambaraEndHom.comp (opticEquivTambaraEndHom M S T X Y p)
        (opticEquivTambaraEndHom M X Y A B q) := by
  ext P x
  exact ConcreteCategory.congr_hom (P.evalOptic_comp p q) x

/-- Under `(opticEquivTambaraEndHom M S T A B).symm`, `TambaraEndHom.comp τ₁ τ₂` maps to
`Optic.comp`. -/
@[simp]
lemma opticEquivTambaraEndHom_symm_comp {S X A : C} {T Y B : D}
    (τ₁ : TambaraEndHom M S T X Y) (τ₂ : TambaraEndHom M X Y A B) :
    (opticEquivTambaraEndHom M S T A B).symm (TambaraEndHom.comp τ₁ τ₂) =
      Optic.comp ((opticEquivTambaraEndHom M S T X Y).symm τ₁)
        ((opticEquivTambaraEndHom M X Y A B).symm τ₂) := by
  apply (opticEquivTambaraEndHom M S T A B).injective
  rw [Equiv.apply_symm_apply, opticEquivTambaraEndHom_comp, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

variable (M) in
/-- Evaluation functor `TambaraModule.{max uₘ v₁ v₂} M C D ⥤ Type (max uₘ v₁ v₂)` at `(A, B)`,
sending a Tambara module `P` to `(P.toProfunctor.obj B).obj (op A)`. -/
@[expose, simps]
def tambaraEvalFunctor (A : C) (B : D) :
    TambaraModule.{max uₘ v₁ v₂} M C D ⥤ Type (max uₘ v₁ v₂) where
  obj P := (P.toProfunctor.obj B).obj (op A)
  map θ := (θ.toNatTrans.app B).app (op A)

variable (M) in
/-- Definitional unfolding of `tambaraEvalFunctor`. -/
lemma tambaraEvalFunctor_def (A : C) (B : D) :
    tambaraEvalFunctor M A B =
      { obj P := (P.toProfunctor.obj B).obj (op A)
        map θ := (θ.toNatTrans.app B).app (op A) } :=
  rfl

variable (M) in
/-- Equivalence identifying `TambaraEndHom M S T A B` with natural transformations
`tambaraEvalFunctor M A B ⟶ tambaraEvalFunctor M S T`. -/
@[expose, simps!]
def tambaraEndHomEquivNatTrans (S : C) (T : D) (A : C) (B : D) :
    TambaraEndHom M S T A B ≃ (tambaraEvalFunctor M A B ⟶ tambaraEvalFunctor M S T) where
  toFun τ := { app P := τ.app P, naturality _ _ θ := (τ.naturality θ).symm }
  invFun η := { app P := η.app P, naturality θ := (η.naturality θ).symm }
  left_inv _ := rfl
  right_inv _ := rfl

variable (M) in
/-- Hom bifunctor `(TambaraModule M C D)ᵒᵖ ⥤ TambaraModule M C D ⥤ Type (max uₘ v₁ v₂)` sending
`(op P, Q)` to `P(A, B) ⟶ Q(S, T)`, whose categorical end is realized by `Optic M S T A B`. -/
@[expose, simps]
def tambaraEndDiagram (S : C) (T : D) (A : C) (B : D) :
    (TambaraModule.{max uₘ v₁ v₂} M C D)ᵒᵖ ⥤
      TambaraModule.{max uₘ v₁ v₂} M C D ⥤ Type (max uₘ v₁ v₂) where
  obj P :=
    { obj Q := (P.unop.toProfunctor.obj B).obj (op A) ⟶ (Q.toProfunctor.obj T).obj (op S)
      map θ := TypeCat.ofHom (fun φ ↦ φ ≫ (θ.toNatTrans.app T).app (op S)) }
  map θ := { app _ := TypeCat.ofHom (fun φ ↦ (θ.unop.toNatTrans.app B).app (op A) ≫ φ) }

variable (M) in
/-- Definitional unfolding of `tambaraEndDiagram`. -/
lemma tambaraEndDiagram_def (S : C) (T : D) (A : C) (B : D) :
    tambaraEndDiagram M S T A B =
      { obj P :=
          { obj Q := (P.unop.toProfunctor.obj B).obj (op A) ⟶ (Q.toProfunctor.obj T).obj (op S)
            map θ := TypeCat.ofHom (fun φ ↦ φ ≫ (θ.toNatTrans.app T).app (op S)) }
        map θ := { app _ := TypeCat.ofHom (fun φ ↦ (θ.unop.toNatTrans.app B).app (op A) ≫ φ) } } :=
  rfl

variable (M) in
/-- Canonical `Limits.Wedge` on `tambaraEndDiagram M S T A B` with point `Optic M S T A B` and
projections `p ↦ P.evalOptic p`. -/
@[expose]
def opticTambaraWedge (S : C) (T : D) (A : C) (B : D) :
    Limits.Wedge (tambaraEndDiagram M S T A B) :=
  Limits.Wedge.mk (Optic M S T A B)
    (fun P : TambaraModule.{max uₘ v₁ v₂} M C D ↦
      TypeCat.ofHom (fun p : Optic M S T A B ↦
        (P.evalOptic p : ((tambaraEndDiagram M S T A B).obj (op P)).obj P)))
    (fun {_ _} θ ↦ by ext p; exact TambaraModule.evalOptic_naturality θ p)

variable (M) in
/-- Definitional unfolding of `opticTambaraWedge`. -/
lemma opticTambaraWedge_def (S : C) (T : D) (A : C) (B : D) :
    opticTambaraWedge M S T A B =
      Limits.Wedge.mk (Optic M S T A B)
        (fun P : TambaraModule.{max uₘ v₁ v₂} M C D ↦
          TypeCat.ofHom (fun p : Optic M S T A B ↦
            (P.evalOptic p : ((tambaraEndDiagram M S T A B).obj (op P)).obj P)))
        (fun {_ _} θ ↦ by ext p; exact TambaraModule.evalOptic_naturality θ p) :=
  rfl

/-- The point of `opticTambaraWedge M S T A B` is `Optic M S T A B`. -/
@[simp, grind =]
lemma opticTambaraWedge_pt (S : C) (T : D) (A : C) (B : D) :
    (opticTambaraWedge M S T A B).pt = Optic M S T A B :=
  rfl

/-- Evaluating the `P`-component projection of `opticTambaraWedge M S T A B` on an optic `p` yields
`P.evalOptic p`. -/
@[simp, grind =]
lemma opticTambaraWedge_ι_apply (S : C) (T : D) (A : C) (B : D)
    (P : TambaraModule.{max uₘ v₁ v₂} M C D) (p : Optic M S T A B) :
    dsimp% Limits.Multifork.ι (opticTambaraWedge M S T A B) P p = P.evalOptic p :=
  rfl

variable (M) in
/-- `opticTambaraWedge M S T A B` exhibits `Optic M S T A B` in `Type (max uₘ v₁ v₂)` as the
universal limiting wedge (categorical end) of `tambaraEndDiagram M S T A B`. -/
@[expose]
def opticTambaraWedgeIsLimit (S : C) (T : D) (A : C) (B : D) :
    Limits.IsLimit (opticTambaraWedge M S T A B) where
  lift s := TypeCat.ofHom (fun x ↦
    (opticEquivTambaraEndHom M S T A B).symm
      { app P := Limits.Multifork.ι s P x
        naturality θ := ConcreteCategory.congr_hom (Limits.Wedge.condition s θ) x })
  fac s := by
    rintro (P | f)
    · ext x
      have heq := Equiv.apply_symm_apply (opticEquivTambaraEndHom M S T A B)
        { app P := Limits.Multifork.ι s P x
          naturality θ := ConcreteCategory.congr_hom (Limits.Wedge.condition s θ) x }
      exact congrArg (fun τ ↦ τ.app P) heq
    · ext x
      have heq := Equiv.apply_symm_apply (opticEquivTambaraEndHom M S T A B)
        { app P := Limits.Multifork.ι s P x
          naturality θ := ConcreteCategory.congr_hom (Limits.Wedge.condition s θ) x }
      have h1 := ConcreteCategory.congr_hom (s.w (Limits.WalkingMulticospan.Hom.fst f)) x
      have h2 := congrArg (fun τ ↦ τ.app f.left ≫ (f.hom.toNatTrans.app T).app (op S)) heq
      exact h2.trans h1
  uniq s m hm := by
    ext x
    apply (opticEquivTambaraEndHom M S T A B).injective
    have heq := Equiv.apply_symm_apply (opticEquivTambaraEndHom M S T A B)
      { app P := Limits.Multifork.ι s P x
        naturality θ := ConcreteCategory.congr_hom (Limits.Wedge.condition s θ) x }
    refine Eq.trans ?_ heq.symm
    ext P y
    exact ConcreteCategory.congr_hom (ConcreteCategory.congr_hom (hm (.left P)) x) y

end ProfunctorRepresentation

end PaperLib.CategoryTheory
