module

public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.KanColimits
public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.FixedObjCat

/-!
# Change-of-Objects Adjunction and Pushout Bridge for Fixed-Object Simplicial Categories

This module re-exports the Kan–Quillen stability infrastructure (`KanColimits`) and the
fixed-object simplicial category `FixedObjCat O` (`FixedObjCat`), and establishes the
change-of-objects adjunction `changeObjLeft g ⊣ changeObjRight g` along `g : O₁ → O₂`,
together with its explicit isolated-object formula for injective `g` and the pushout bridge
`isPushout_toEnrichedCat_of_changeObjLeft` to `EnrichedCat.{u, u + 1, u} SSet.{u}`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace CategoryTheory.EnrichedCat

namespace FixedObjCat

/-! #### 3e. Change-of-Objects Adjunction and Pushout Bridge to `EnrichedCat SSet` -/

section ChangeObj

variable {O₁ O₂ : Type u} (g : O₁ → O₂)

private lemma id_heq {C : Type u} [Category.{u} C] {X Y : C} (h : X = Y) :
    HEq (𝟙 X) (𝟙 Y) := by
  subst h; rfl

private lemma comp_heq {C : Type u} [Category.{u} C]
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (h₁ : X₁ = Y₁) (h₂ : X₂ = Y₂) (h₃ : X₃ = Y₃)
    {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} {f' : Y₁ ⟶ Y₂} {g' : Y₂ ⟶ Y₃}
    (hf : HEq f f') (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  subst h₁ h₂ h₃; cases hf; cases hg; rfl

private lemma paths_map_heq {V : Type u} [Quiver.{u} V] {C : Type u} [Category.{u} C]
    (F G : Paths V ⥤ C)
    (hobj : ∀ a : Paths V, F.obj a = G.obj a)
    (hgen : ∀ (a b : V) (e : a ⟶ b),
      HEq (F.map ((Paths.of V).map e)) (G.map ((Paths.of V).map e)))
    {a b : V} (p : Quiver.Path a b) :
    HEq (F.map (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b))
      (G.map (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b)) := by
  induction p with
  | nil =>
    change HEq (F.map (𝟙 ((Paths.of V).obj a))) (G.map (𝟙 ((Paths.of V).obj a)))
    rw [F.map_id, G.map_id]
    exact id_heq (hobj _)
  | @cons c d q e ih =>
    let q' : (Paths.of V).obj a ⟶ (Paths.of V).obj c := q
    change HEq (F.map (q' ≫ (Paths.of V).map e)) (G.map (q' ≫ (Paths.of V).map e))
    rw [F.map_comp, G.map_comp]
    exact comp_heq (hobj _) (hobj _) (hobj _) ih (hgen c d e)

private lemma paths_lift_of_map {V : Type u} [Quiver.{u} V] {C : Type u} [Category.{u} C]
    (φ : V ⥤q C) {a b : V} (e : a ⟶ b) :
    (Paths.lift φ).map ((Paths.of V).map e) = φ.map e :=
  Category.id_comp _

private lemma quotient_paths_map_heq {V : Type u} [Quiver.{u} V] {C : Type u} [Category.{u} C]
    {r : HomRel (Paths V)} (F G : Quotient r ⥤ C)
    (hobj : ∀ a : Quotient r, F.obj a = G.obj a)
    (hgen : ∀ (a b : V) (e : a ⟶ b),
      HEq (F.map ((Quotient.functor r).map ((Paths.of V).map e)))
        (G.map ((Quotient.functor r).map ((Paths.of V).map e))))
    {a b : Quotient r} (f : a ⟶ b) :
    HEq (F.map f) (G.map f) := by
  induction f using Quot.ind with
  | _ p =>
    exact paths_map_heq (Quotient.functor r ⋙ F) (Quotient.functor r ⋙ G)
      (fun x ↦ hobj ((Quotient.functor r).obj x)) hgen p

private def degMapFunctor' {O : Type u} (C : FixedObjCat O)
    {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) : DegCat C m ⥤ DegCat C n where
  obj a := ⟨a.val⟩
  map {a b} k := (C.Hom a.val b.val).map θ k
  map_id a := degMap_id C θ a.val
  map_comp f₁ f₂ := degMap_comp C θ f₁ f₂

/-- Pull back a fixed-object simplicial category along `g : O₁ → O₂`. -/
@[expose] def changeObjRight : FixedObjCat O₂ ⥤ FixedObjCat O₁ where
  obj C :=
    { str :=
        { Hom a b := C.Hom (g a) (g b)
          id a := C.idHom (g a)
          comp a b c := C.compHom (g a) (g b) (g c)
          id_comp a b := C.str.id_comp (g a) (g b)
          comp_id a b := C.str.comp_id (g a) (g b)
          assoc a b c d := C.str.assoc (g a) (g b) (g c) (g d) } }
  map F :=
    { map a b := F.map (g a) (g b)
      map_id a := F.map_id (g a)
      map_comp a b c := F.map_comp (g a) (g b) (g c) }

private structure PushQuiv (g : O₁ → O₂) (C : FixedObjCat O₁) (n : SimplexCategoryᵒᵖ) where
  obj : O₂

private instance instQuiverPushQuiv (C : FixedObjCat O₁) (n : SimplexCategoryᵒᵖ) :
    Quiver.{u} (PushQuiv g C n) where
  Hom u v := Σ (a b : O₁), ULift.{u} (PLift (g a = u.obj ∧ g b = v.obj)) × (C.Hom a b).obj n

private def pushRel (C : FixedObjCat O₁) (n : SimplexCategoryᵒᵖ) :
    HomRel (Paths (PushQuiv g C n)) :=
  fun u v p q ↦
    (∃ (a : O₁) (hu : g a = u.obj) (hv : g a = v.obj),
      p = (Paths.of (PushQuiv g C n)).map
        ⟨a, a, ULift.up (PLift.up ⟨hu, hv⟩), degId C n a⟩ ∧
      q = eqToHom (by cases u; cases v; congr 1; exact hu.symm.trans hv)) ∨
    (∃ (a b c : O₁) (hu : g a = u.obj) (hv : g c = v.obj)
      (f : (C.Hom a b).obj n) (h : (C.Hom b c).obj n),
      p = (Paths.of (PushQuiv g C n)).map
        ⟨a, c, ULift.up (PLift.up ⟨hu, hv⟩), degComp C n f h⟩ ∧
      q = (Paths.of (PushQuiv g C n)).map
          (Y := ⟨g b⟩) ⟨a, b, ULift.up (PLift.up ⟨hu, rfl⟩), f⟩ ≫
        (Paths.of (PushQuiv g C n)).map
          (X := ⟨g b⟩) ⟨b, c, ULift.up (PLift.up ⟨rfl, hv⟩), h⟩)

private def pushQuotObj (C : FixedObjCat O₁) (n : SimplexCategoryᵒᵖ) (u : O₂) :
    Quotient (pushRel g C n) :=
  (Quotient.functor (pushRel g C n)).obj ((Paths.of (PushQuiv g C n)).obj ⟨u⟩)

private def pushDegPrefunctor (C : FixedObjCat O₁) {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) :
    PushQuiv g C m ⥤q PushQuiv g C n where
  obj u := ⟨u.obj⟩
  map e := ⟨e.1, e.2.1, e.2.2.1, (C.Hom e.1 e.2.1).map θ e.2.2.2⟩

private def pushMapDeg (C : FixedObjCat O₁) {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) :
    Quotient (pushRel g C m) ⥤ Quotient (pushRel g C n) :=
  Quotient.lift (pushRel g C m)
    (Paths.lift (pushDegPrefunctor g C θ ⋙q Paths.of (PushQuiv g C n)) ⋙
      Quotient.functor (pushRel g C n))
    (by
      intro u v p q hrel
      rcases hrel with ⟨a, hu, hv, hp, hq⟩ | ⟨a, b, c, hu, hv, f, h, rfl, rfl⟩
      · rw [hp, hq]
        rcases u with ⟨u⟩; rcases v with ⟨v⟩
        dsimp only at hu hv
        subst hu
        have hEq : g a = v := hv
        subst hEq
        have h1 : (Paths.lift (pushDegPrefunctor g C θ ⋙q Paths.of (PushQuiv g C n))).map
            ((Paths.of (PushQuiv g C m)).map
              ⟨a, a, ULift.up (PLift.up ⟨rfl, rfl⟩), degId C m a⟩) =
            (Paths.of (PushQuiv g C n)).map
              (⟨a, a, ULift.up (PLift.up ⟨rfl, rfl⟩), degId C n a⟩ :
                (⟨g a⟩ : PushQuiv g C n) ⟶ ⟨g a⟩) :=
          (paths_lift_of_map _ _).trans (congrArg (fun w ↦
            (Paths.of (PushQuiv g C n)).map
              (⟨a, a, ULift.up (PLift.up ⟨rfl, rfl⟩), w⟩ :
                (⟨g a⟩ : PushQuiv g C n) ⟶ ⟨g a⟩)) (degMap_id C θ a))
        have h2 : (Paths.lift (pushDegPrefunctor g C θ ⋙q Paths.of (PushQuiv g C n)) ⋙
            Quotient.functor (pushRel g C n)).map
              (eqToHom (rfl : (⟨g a⟩ : Paths (PushQuiv g C m)) = ⟨g a⟩)) =
            (Quotient.functor (pushRel g C n)).map
              (eqToHom (rfl : (⟨g a⟩ : Paths (PushQuiv g C n)) = ⟨g a⟩)) :=
          (Functor.map_id _ _).trans (Functor.map_id _ _).symm
        exact (congrArg (Quotient.functor (pushRel g C n)).map h1).trans
          ((Quotient.sound (pushRel g C n) (Or.inl ⟨a, rfl, rfl, rfl, rfl⟩)).trans h2.symm)
      · let u' : PushQuiv g C m := u
        let v' : PushQuiv g C m := v
        let φ := pushDegPrefunctor g C θ ⋙q Paths.of (PushQuiv g C n)
        have h1 : (Paths.lift φ).map ((Paths.of (PushQuiv g C m)).map
            (⟨a, c, ULift.up (PLift.up ⟨hu, hv⟩), degComp C m f h⟩ : u' ⟶ v')) =
            (Paths.of (PushQuiv g C n)).map
              (⟨a, c, ULift.up (PLift.up ⟨hu, hv⟩),
                degComp C n ((C.Hom a b).map θ f) ((C.Hom b c).map θ h)⟩ :
                (⟨u.obj⟩ : PushQuiv g C n) ⟶ ⟨v.obj⟩) :=
          (paths_lift_of_map φ _).trans (congrArg (fun w ↦
            (Paths.of (PushQuiv g C n)).map
              (⟨a, c, ULift.up (PLift.up ⟨hu, hv⟩), w⟩ :
                (⟨u.obj⟩ : PushQuiv g C n) ⟶ ⟨v.obj⟩)) (degMap_comp C θ f h))
        have h2 : (Paths.lift φ).map
            ((Paths.of (PushQuiv g C m)).map (Y := ⟨g b⟩)
                (⟨a, b, ULift.up (PLift.up ⟨hu, rfl⟩), f⟩ : u' ⟶ ⟨g b⟩) ≫
              (Paths.of (PushQuiv g C m)).map (X := ⟨g b⟩)
                (⟨b, c, ULift.up (PLift.up ⟨rfl, hv⟩), h⟩ : ⟨g b⟩ ⟶ v')) =
            (Paths.of (PushQuiv g C n)).map (Y := ⟨g b⟩)
                (⟨a, b, ULift.up (PLift.up ⟨hu, rfl⟩), (C.Hom a b).map θ f⟩ :
                  (⟨u.obj⟩ : PushQuiv g C n) ⟶ ⟨g b⟩) ≫
              (Paths.of (PushQuiv g C n)).map (X := ⟨g b⟩)
                (⟨b, c, ULift.up (PLift.up ⟨rfl, hv⟩), (C.Hom b c).map θ h⟩ :
                  (⟨g b⟩ : PushQuiv g C n) ⟶ ⟨v.obj⟩) :=
          ((Paths.lift φ).map_comp _ _).trans
            (congrArg₂ (· ≫ ·) (paths_lift_of_map φ _) (paths_lift_of_map φ _))
        exact (congrArg (Quotient.functor (pushRel g C n)).map h1).trans
          ((Quotient.sound (pushRel g C n) (Or.inr
            ⟨a, b, c, hu, hv, (C.Hom a b).map θ f, (C.Hom b c).map θ h, rfl, rfl⟩)).trans
            (congrArg (Quotient.functor (pushRel g C n)).map h2.symm)))

private lemma pushMapDeg_id_map (C : FixedObjCat O₁) (n : SimplexCategoryᵒᵖ)
    {u v : O₂} (f : pushQuotObj g C n u ⟶ pushQuotObj g C n v) :
    (pushMapDeg g C (𝟙 n)).map f = f :=
  eq_of_heq <| quotient_paths_map_heq
    (pushMapDeg g C (𝟙 n)) (𝟭 (Quotient (pushRel g C n))) (fun _ ↦ rfl)
    (fun u v ⟨a, b, h, e⟩ ↦ heq_of_eq <| by
      have he : (C.Hom a b).map (𝟙 n) e = e := by rw [Functor.map_id]; rfl
      have h1 : (pushMapDeg g C (𝟙 n)).map
          ((Quotient.functor (pushRel g C n)).map
            ((Paths.of (PushQuiv g C n)).map ⟨a, b, h, e⟩)) =
          (Quotient.functor (pushRel g C n)).map
            ((Paths.of (PushQuiv g C n)).map
              (⟨a, b, h, (C.Hom a b).map (𝟙 n) e⟩ :
                (⟨u.obj⟩ : PushQuiv g C n) ⟶ ⟨v.obj⟩)) :=
        congrArg (Quotient.functor (pushRel g C n)).map (paths_lift_of_map _ _)
      exact h1.trans (congrArg (fun w ↦ (Quotient.functor (pushRel g C n)).map
        ((Paths.of (PushQuiv g C n)).map
          (⟨a, b, h, w⟩ : (⟨u.obj⟩ : PushQuiv g C n) ⟶ ⟨v.obj⟩))) he)) f

private lemma pushMapDeg_comp_map (C : FixedObjCat O₁) {l m n : SimplexCategoryᵒᵖ}
    (θ₁ : l ⟶ m) (θ₂ : m ⟶ n) {u v : O₂} (f : pushQuotObj g C l u ⟶ pushQuotObj g C l v) :
    (pushMapDeg g C (θ₁ ≫ θ₂)).map f =
      (pushMapDeg g C θ₂).map ((pushMapDeg g C θ₁).map f) :=
  eq_of_heq <| quotient_paths_map_heq
    (pushMapDeg g C (θ₁ ≫ θ₂)) (pushMapDeg g C θ₁ ⋙ pushMapDeg g C θ₂) (fun _ ↦ rfl)
    (fun u v ⟨a, b, h, e⟩ ↦ heq_of_eq <| by
      have he : (C.Hom a b).map (θ₁ ≫ θ₂) e =
          (C.Hom a b).map θ₂ ((C.Hom a b).map θ₁ e) := by rw [Functor.map_comp]; rfl
      have h1 : (pushMapDeg g C (θ₁ ≫ θ₂)).map
          ((Quotient.functor (pushRel g C l)).map
            ((Paths.of (PushQuiv g C l)).map ⟨a, b, h, e⟩)) =
          (Quotient.functor (pushRel g C n)).map
            ((Paths.of (PushQuiv g C n)).map
              (⟨a, b, h, (C.Hom a b).map (θ₁ ≫ θ₂) e⟩ :
                (⟨u.obj⟩ : PushQuiv g C n) ⟶ ⟨v.obj⟩)) :=
        congrArg (Quotient.functor (pushRel g C n)).map (paths_lift_of_map _ _)
      have hmid : (pushMapDeg g C θ₁).map
          ((Quotient.functor (pushRel g C l)).map
            ((Paths.of (PushQuiv g C l)).map ⟨a, b, h, e⟩)) =
          (Quotient.functor (pushRel g C m)).map
            ((Paths.of (PushQuiv g C m)).map
              (⟨a, b, h, (C.Hom a b).map θ₁ e⟩ :
                (⟨u.obj⟩ : PushQuiv g C m) ⟶ ⟨v.obj⟩)) :=
        congrArg (Quotient.functor (pushRel g C m)).map (paths_lift_of_map _ _)
      have h2 : (pushMapDeg g C θ₁ ⋙ pushMapDeg g C θ₂).map
          ((Quotient.functor (pushRel g C l)).map
            ((Paths.of (PushQuiv g C l)).map ⟨a, b, h, e⟩)) =
          (Quotient.functor (pushRel g C n)).map
            ((Paths.of (PushQuiv g C n)).map
              (⟨a, b, h, (C.Hom a b).map θ₂ ((C.Hom a b).map θ₁ e)⟩ :
                (⟨u.obj⟩ : PushQuiv g C n) ⟶ ⟨v.obj⟩)) :=
        (congrArg (pushMapDeg g C θ₂).map hmid).trans
          (congrArg (Quotient.functor (pushRel g C n)).map (paths_lift_of_map _ _))
      exact h1.trans ((congrArg (fun w ↦ (Quotient.functor (pushRel g C n)).map
        ((Paths.of (PushQuiv g C n)).map
          (⟨a, b, h, w⟩ : (⟨u.obj⟩ : PushQuiv g C n) ⟶ ⟨v.obj⟩))) he).trans h2.symm)) f

private def pushObj (C : FixedObjCat O₁) : FixedObjCat O₂ :=
  ofDegCat
    (fun n u v ↦ pushQuotObj g C n u ⟶ pushQuotObj g C n v)
    (fun n u ↦ 𝟙 (pushQuotObj g C n u))
    (fun _ _ _ _ f h ↦ f ≫ h)
    (fun _ _ _ f ↦ Category.id_comp f)
    (fun _ _ _ f ↦ Category.comp_id f)
    (fun _ _ _ _ _ f h k ↦ Category.assoc f h k)
    (fun {_ _} θ _ _ f ↦ (pushMapDeg g C θ).map f)
    (fun n _ _ f ↦ pushMapDeg_id_map g C n f)
    (fun {_ _ _} θ₁ θ₂ _ _ f ↦ pushMapDeg_comp_map g C θ₁ θ₂ f)
    (fun {_ _} θ u ↦ (pushMapDeg g C θ).map_id (pushQuotObj g C _ u))
    (fun {_ _} θ _ _ _ f h ↦ (pushMapDeg g C θ).map_comp f h)

private def pushFunPrefunctor {C D : FixedObjCat O₁} (F : C ⟶ D) (n : SimplexCategoryᵒᵖ) :
    PushQuiv g C n ⥤q PushQuiv g D n where
  obj u := ⟨u.obj⟩
  map e := ⟨e.1, e.2.1, e.2.2.1, (F.map e.1 e.2.1).app n e.2.2.2⟩

private def pushMapFunctor {C D : FixedObjCat O₁} (F : C ⟶ D) (n : SimplexCategoryᵒᵖ) :
    Quotient (pushRel g C n) ⥤ Quotient (pushRel g D n) :=
  Quotient.lift (pushRel g C n)
    (Paths.lift (pushFunPrefunctor g F n ⋙q Paths.of (PushQuiv g D n)) ⋙
      Quotient.functor (pushRel g D n))
    (by
      intro u v p q hrel
      rcases hrel with ⟨a, hu, hv, hp, hq⟩ | ⟨a, b, c, hu, hv, f, h, rfl, rfl⟩
      · rw [hp, hq]
        rcases u with ⟨u⟩; rcases v with ⟨v⟩
        dsimp only at hu hv
        subst hu
        have hEq : g a = v := hv
        subst hEq
        have h1 : (Paths.lift (pushFunPrefunctor g F n ⋙q Paths.of (PushQuiv g D n))).map
            ((Paths.of (PushQuiv g C n)).map
              ⟨a, a, ULift.up (PLift.up ⟨rfl, rfl⟩), degId C n a⟩) =
            (Paths.of (PushQuiv g D n)).map
              (⟨a, a, ULift.up (PLift.up ⟨rfl, rfl⟩), degId D n a⟩ :
                (⟨g a⟩ : PushQuiv g D n) ⟶ ⟨g a⟩) :=
          (paths_lift_of_map _ _).trans (congrArg (fun w ↦
            (Paths.of (PushQuiv g D n)).map
              (⟨a, a, ULift.up (PLift.up ⟨rfl, rfl⟩), w⟩ :
                (⟨g a⟩ : PushQuiv g D n) ⟶ ⟨g a⟩)) (hom_degId F n a))
        have h2 : (Paths.lift (pushFunPrefunctor g F n ⋙q Paths.of (PushQuiv g D n)) ⋙
            Quotient.functor (pushRel g D n)).map
              (eqToHom (rfl : (⟨g a⟩ : Paths (PushQuiv g C n)) = ⟨g a⟩)) =
            (Quotient.functor (pushRel g D n)).map
              (eqToHom (rfl : (⟨g a⟩ : Paths (PushQuiv g D n)) = ⟨g a⟩)) :=
          (Functor.map_id _ _).trans (Functor.map_id _ _).symm
        exact (congrArg (Quotient.functor (pushRel g D n)).map h1).trans
          ((Quotient.sound (pushRel g D n) (Or.inl ⟨a, rfl, rfl, rfl, rfl⟩)).trans h2.symm)
      · let u' : PushQuiv g C n := u
        let v' : PushQuiv g C n := v
        let φ := pushFunPrefunctor g F n ⋙q Paths.of (PushQuiv g D n)
        have h1 : (Paths.lift φ).map ((Paths.of (PushQuiv g C n)).map
            (⟨a, c, ULift.up (PLift.up ⟨hu, hv⟩), degComp C n f h⟩ : u' ⟶ v')) =
            (Paths.of (PushQuiv g D n)).map
              (⟨a, c, ULift.up (PLift.up ⟨hu, hv⟩),
                degComp D n ((F.map a b).app n f) ((F.map b c).app n h)⟩ :
                (⟨u.obj⟩ : PushQuiv g D n) ⟶ ⟨v.obj⟩) :=
          (paths_lift_of_map φ _).trans (congrArg (fun w ↦
            (Paths.of (PushQuiv g D n)).map
              (⟨a, c, ULift.up (PLift.up ⟨hu, hv⟩), w⟩ :
                (⟨u.obj⟩ : PushQuiv g D n) ⟶ ⟨v.obj⟩)) (hom_degComp F n f h))
        have h2 : (Paths.lift φ).map
            ((Paths.of (PushQuiv g C n)).map (Y := ⟨g b⟩)
                (⟨a, b, ULift.up (PLift.up ⟨hu, rfl⟩), f⟩ : u' ⟶ ⟨g b⟩) ≫
              (Paths.of (PushQuiv g C n)).map (X := ⟨g b⟩)
                (⟨b, c, ULift.up (PLift.up ⟨rfl, hv⟩), h⟩ : ⟨g b⟩ ⟶ v')) =
            (Paths.of (PushQuiv g D n)).map (Y := ⟨g b⟩)
                (⟨a, b, ULift.up (PLift.up ⟨hu, rfl⟩), (F.map a b).app n f⟩ :
                  (⟨u.obj⟩ : PushQuiv g D n) ⟶ ⟨g b⟩) ≫
              (Paths.of (PushQuiv g D n)).map (X := ⟨g b⟩)
                (⟨b, c, ULift.up (PLift.up ⟨rfl, hv⟩), (F.map b c).app n h⟩ :
                  (⟨g b⟩ : PushQuiv g D n) ⟶ ⟨v.obj⟩) :=
          ((Paths.lift φ).map_comp _ _).trans
            (congrArg₂ (· ≫ ·) (paths_lift_of_map φ _) (paths_lift_of_map φ _))
        exact (congrArg (Quotient.functor (pushRel g D n)).map h1).trans
          ((Quotient.sound (pushRel g D n) (Or.inr
            ⟨a, b, c, hu, hv, (F.map a b).app n f, (F.map b c).app n h, rfl, rfl⟩)).trans
            (congrArg (Quotient.functor (pushRel g D n)).map h2.symm)))

/-- Push forward a fixed-object simplicial category along `g : O₁ → O₂`, left adjoint to
`changeObjRight g`. -/
def changeObjLeft : FixedObjCat O₁ ⥤ FixedObjCat O₂ where
  obj := pushObj g
  map {C D} F :=
    { map u v :=
        { app n := ↾fun p ↦ (pushMapFunctor g F n).map p
          naturality m n θ := by
            ext p
            exact eq_of_heq <| quotient_paths_map_heq
              (pushMapDeg g C θ ⋙ pushMapFunctor g F n)
              (pushMapFunctor g F m ⋙ pushMapDeg g D θ)
              (fun _ ↦ rfl)
              (fun u v ⟨a, b, h, e⟩ ↦ heq_of_eq <| by
                have h1a : (pushMapDeg g C θ).map
                    ((Quotient.functor (pushRel g C m)).map
                      ((Paths.of (PushQuiv g C m)).map ⟨a, b, h, e⟩)) =
                    (Quotient.functor (pushRel g C n)).map
                      ((Paths.of (PushQuiv g C n)).map
                        (⟨a, b, h, (C.Hom a b).map θ e⟩ :
                          (⟨u.obj⟩ : PushQuiv g C n) ⟶ ⟨v.obj⟩)) :=
                  congrArg (Quotient.functor (pushRel g C n)).map (paths_lift_of_map _ _)
                have h1 : (pushMapDeg g C θ ⋙ pushMapFunctor g F n).map
                    ((Quotient.functor (pushRel g C m)).map
                      ((Paths.of (PushQuiv g C m)).map ⟨a, b, h, e⟩)) =
                    (Quotient.functor (pushRel g D n)).map
                      ((Paths.of (PushQuiv g D n)).map
                        (⟨a, b, h, (F.map a b).app n ((C.Hom a b).map θ e)⟩ :
                          (⟨u.obj⟩ : PushQuiv g D n) ⟶ ⟨v.obj⟩)) :=
                  (congrArg (pushMapFunctor g F n).map h1a).trans
                    (congrArg (Quotient.functor (pushRel g D n)).map (paths_lift_of_map _ _))
                have h2a : (pushMapFunctor g F m).map
                    ((Quotient.functor (pushRel g C m)).map
                      ((Paths.of (PushQuiv g C m)).map ⟨a, b, h, e⟩)) =
                    (Quotient.functor (pushRel g D m)).map
                      ((Paths.of (PushQuiv g D m)).map
                        (⟨a, b, h, (F.map a b).app m e⟩ :
                          (⟨u.obj⟩ : PushQuiv g D m) ⟶ ⟨v.obj⟩)) :=
                  congrArg (Quotient.functor (pushRel g D m)).map (paths_lift_of_map _ _)
                have h2 : (pushMapFunctor g F m ⋙ pushMapDeg g D θ).map
                    ((Quotient.functor (pushRel g C m)).map
                      ((Paths.of (PushQuiv g C m)).map ⟨a, b, h, e⟩)) =
                    (Quotient.functor (pushRel g D n)).map
                      ((Paths.of (PushQuiv g D n)).map
                        (⟨a, b, h, (D.Hom a b).map θ ((F.map a b).app m e)⟩ :
                          (⟨u.obj⟩ : PushQuiv g D n) ⟶ ⟨v.obj⟩)) :=
                  (congrArg (pushMapDeg g D θ).map h2a).trans
                    (congrArg (Quotient.functor (pushRel g D n)).map (paths_lift_of_map _ _))
                exact h1.trans ((congrArg (fun w ↦ (Quotient.functor (pushRel g D n)).map
                  ((Paths.of (PushQuiv g D n)).map
                    (⟨a, b, h, w⟩ : (⟨u.obj⟩ : PushQuiv g D n) ⟶ ⟨v.obj⟩)))
                  (NatTrans.naturality_apply (F.map a b) θ e)).trans h2.symm)) p }
      map_id u := by ext n _; exact (pushMapFunctor g F n).map_id _
      map_comp u v w := by ext n p; exact (pushMapFunctor g F n).map_comp p.1 p.2 }
  map_id C := hom_ext fun u v ↦ by
    ext n p
    exact eq_of_heq <| quotient_paths_map_heq
      (pushMapFunctor g (𝟙 C) n) (𝟭 (Quotient (pushRel g C n))) (fun _ ↦ rfl)
      (fun u v ⟨a, b, h, e⟩ ↦ heq_of_eq <|
        congrArg (Quotient.functor (pushRel g C n)).map (paths_lift_of_map _ _)) p
  map_comp {C D E} F H := hom_ext fun u v ↦ by
    ext n p
    exact eq_of_heq <| quotient_paths_map_heq
      (pushMapFunctor g (F ≫ H) n)
      (pushMapFunctor g F n ⋙ pushMapFunctor g H n) (fun _ ↦ rfl)
      (fun u v ⟨a, b, h, e⟩ ↦ heq_of_eq <| by
        have h1 : (pushMapFunctor g (F ≫ H) n).map
            ((Quotient.functor (pushRel g C n)).map
              ((Paths.of (PushQuiv g C n)).map ⟨a, b, h, e⟩)) =
            (Quotient.functor (pushRel g E n)).map
              ((Paths.of (PushQuiv g E n)).map
                (⟨a, b, h, (H.map a b).app n ((F.map a b).app n e)⟩ :
                  (⟨u.obj⟩ : PushQuiv g E n) ⟶ ⟨v.obj⟩)) :=
          congrArg (Quotient.functor (pushRel g E n)).map (paths_lift_of_map _ _)
        have h2a : (pushMapFunctor g F n).map
            ((Quotient.functor (pushRel g C n)).map
              ((Paths.of (PushQuiv g C n)).map ⟨a, b, h, e⟩)) =
            (Quotient.functor (pushRel g D n)).map
              ((Paths.of (PushQuiv g D n)).map
                (⟨a, b, h, (F.map a b).app n e⟩ :
                  (⟨u.obj⟩ : PushQuiv g D n) ⟶ ⟨v.obj⟩)) :=
          congrArg (Quotient.functor (pushRel g D n)).map (paths_lift_of_map _ _)
        have h2 : (pushMapFunctor g F n ⋙ pushMapFunctor g H n).map
            ((Quotient.functor (pushRel g C n)).map
              ((Paths.of (PushQuiv g C n)).map ⟨a, b, h, e⟩)) =
            (Quotient.functor (pushRel g E n)).map
              ((Paths.of (PushQuiv g E n)).map
                (⟨a, b, h, (H.map a b).app n ((F.map a b).app n e)⟩ :
                  (⟨u.obj⟩ : PushQuiv g E n) ⟶ ⟨v.obj⟩)) :=
          (congrArg (pushMapFunctor g H n).map h2a).trans
            (congrArg (Quotient.functor (pushRel g E n)).map (paths_lift_of_map _ _))
        exact h1.trans h2.symm) p

private def pushDescPrefunctor {C : FixedObjCat O₁} {D : FixedObjCat O₂}
    (φ : C ⟶ (changeObjRight g).obj D) (n : SimplexCategoryᵒᵖ) :
    PushQuiv g C n ⥤q DegCat D n where
  obj u := ⟨u.obj⟩
  map {u v} e := by
    rcases e with ⟨a, b, ⟨⟨hu, hv⟩⟩, f⟩
    rcases u with ⟨u⟩; rcases v with ⟨v⟩
    dsimp only at hu hv; subst hu hv
    exact (φ.map a b).app n f

private def pushDescDeg {C : FixedObjCat O₁} {D : FixedObjCat O₂}
    (φ : C ⟶ (changeObjRight g).obj D) (n : SimplexCategoryᵒᵖ) :
    Quotient (pushRel g C n) ⥤ DegCat D n :=
  Quotient.lift (pushRel g C n) (Paths.lift (pushDescPrefunctor g φ n))
    (by
      intro u v p q hrel
      rcases hrel with ⟨a, hu, hv, hp, hq⟩ | ⟨a, b, c, hu, hv, f, h, rfl, rfl⟩
      · rw [hp, hq]
        rcases u with ⟨u⟩; rcases v with ⟨v⟩
        dsimp only at hu hv; subst hu
        have hEq : g a = v := hv
        subst hEq
        exact (paths_lift_of_map (pushDescPrefunctor g φ n) _).trans (hom_degId φ n a)
      · rcases u with ⟨u⟩; rcases v with ⟨v⟩
        dsimp only at hu hv; subst hu hv
        let ug : PushQuiv g C n := ⟨g a⟩
        let vg : PushQuiv g C n := ⟨g b⟩
        let wg : PushQuiv g C n := ⟨g c⟩
        have hf := paths_lift_of_map (pushDescPrefunctor g φ n)
          (⟨a, b, ULift.up (PLift.up ⟨rfl, rfl⟩), f⟩ : ug ⟶ vg)
        have hh := paths_lift_of_map (pushDescPrefunctor g φ n)
          (⟨b, c, ULift.up (PLift.up ⟨rfl, rfl⟩), h⟩ : vg ⟶ wg)
        have hfh := paths_lift_of_map (pushDescPrefunctor g φ n)
          (⟨a, c, ULift.up (PLift.up ⟨rfl, rfl⟩), degComp C n f h⟩ : ug ⟶ wg)
        have hmc := (Paths.lift (pushDescPrefunctor g φ n)).map_comp
          ((Paths.of (PushQuiv g C n)).map (⟨a, b, ULift.up (PLift.up ⟨rfl, rfl⟩), f⟩ : ug ⟶ vg))
          ((Paths.of (PushQuiv g C n)).map (⟨b, c, ULift.up (PLift.up ⟨rfl, rfl⟩), h⟩ : vg ⟶ wg))
        exact hfh.trans ((hom_degComp φ n f h).trans
          ((congrArg₂ (· ≫ ·) hf.symm hh.symm).trans hmc.symm)))

private def changeObjToFun {C : FixedObjCat O₁} {D : FixedObjCat O₂}
    (F : (changeObjLeft g).obj C ⟶ D) : C ⟶ (changeObjRight g).obj D where
  map a b :=
    { app n := ↾fun f ↦ (F.map (g a) (g b)).app n
        ((Quotient.functor (pushRel g C n)).map
          ((Paths.of (PushQuiv g C n)).map
            ⟨a, b, ULift.up (PLift.up ⟨rfl, rfl⟩), f⟩))
      naturality m n θ := by
        ext f
        have hnat := NatTrans.naturality_apply (F.map (g a) (g b)) θ
          ((Quotient.functor (pushRel g C m)).map
            ((Paths.of (PushQuiv g C m)).map
              ⟨a, b, ULift.up (PLift.up ⟨rfl, rfl⟩), f⟩))
        have hstep : (pushMapDeg g C θ).map
            ((Quotient.functor (pushRel g C m)).map
              ((Paths.of (PushQuiv g C m)).map
                ⟨a, b, ULift.up (PLift.up ⟨rfl, rfl⟩), f⟩)) =
            (Quotient.functor (pushRel g C n)).map
              ((Paths.of (PushQuiv g C n)).map
                (⟨a, b, ULift.up (PLift.up ⟨rfl, rfl⟩), (C.Hom a b).map θ f⟩ :
                  (⟨g a⟩ : PushQuiv g C n) ⟶ ⟨g b⟩)) :=
          congrArg (Quotient.functor (pushRel g C n)).map (paths_lift_of_map _ _)
        exact (congrArg ((F.map (g a) (g b)).app n) hstep.symm).trans hnat }
  map_id a := by
    ext n (x : PUnit.{u + 1})
    cases x
    have hq : (Quotient.functor (pushRel g C n)).map
        ((Paths.of (PushQuiv g C n)).map
          ⟨a, a, ULift.up (PLift.up ⟨rfl, rfl⟩), degId C n a⟩) =
        𝟙 (pushQuotObj g C n (g a)) :=
      Quotient.sound (pushRel g C n) (Or.inl ⟨a, rfl, rfl, rfl, rfl⟩)
    exact (congrArg ((F.map (g a) (g a)).app n) hq).trans (hom_degId F n (g a))
  map_comp a b c := by
    ext n (p : (C.Hom a b).obj n × (C.Hom b c).obj n)
    rcases p with ⟨p₁, p₂⟩
    have hq : (Quotient.functor (pushRel g C n)).map
        ((Paths.of (PushQuiv g C n)).map
          ⟨a, c, ULift.up (PLift.up ⟨rfl, rfl⟩), degComp C n p₁ p₂⟩) =
        (Quotient.functor (pushRel g C n)).map
          ((Paths.of (PushQuiv g C n)).map
            ⟨a, b, ULift.up (PLift.up ⟨rfl, rfl⟩), p₁⟩) ≫
        (Quotient.functor (pushRel g C n)).map
          ((Paths.of (PushQuiv g C n)).map
            ⟨b, c, ULift.up (PLift.up ⟨rfl, rfl⟩), p₂⟩) :=
      Quotient.sound (pushRel g C n)
        (Or.inr ⟨a, b, c, rfl, rfl, p₁, p₂, rfl, rfl⟩)
    exact (congrArg ((F.map (g a) (g c)).app n) hq).trans
      (hom_degComp F n
        ((Quotient.functor (pushRel g C n)).map
          ((Paths.of (PushQuiv g C n)).map ⟨a, b, ULift.up (PLift.up ⟨rfl, rfl⟩), p₁⟩))
        ((Quotient.functor (pushRel g C n)).map
          ((Paths.of (PushQuiv g C n)).map ⟨b, c, ULift.up (PLift.up ⟨rfl, rfl⟩), p₂⟩)))

/-- The change-of-objects adjunction `changeObjLeft g ⊣ changeObjRight g`. -/
def changeObjAdj : changeObjLeft g ⊣ changeObjRight g :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun C D ↦
        { toFun := changeObjToFun g
          invFun := fun φ ↦
            { map u v :=
                { app n := ↾fun p ↦ (pushDescDeg g φ n).map p
                  naturality m n θ := by
                    ext p
                    exact eq_of_heq <| quotient_paths_map_heq
                      (pushMapDeg g C θ ⋙ pushDescDeg g φ n)
                      (pushDescDeg g φ m ⋙ degMapFunctor' D θ)
                      (fun _ ↦ rfl)
                      (fun u v e ↦ heq_of_eq <| by
                        rcases e with ⟨a, b, ⟨⟨hu, hv⟩⟩, f⟩
                        rcases u with ⟨u⟩; rcases v with ⟨v⟩
                        dsimp only at hu hv; subst hu hv
                        have h1a : (pushMapDeg g C θ).map
                            ((Quotient.functor (pushRel g C m)).map
                              ((Paths.of (PushQuiv g C m)).map
                                ⟨a, b, ULift.up (PLift.up ⟨rfl, rfl⟩), f⟩)) =
                            (Quotient.functor (pushRel g C n)).map
                              ((Paths.of (PushQuiv g C n)).map
                                (⟨a, b, ULift.up (PLift.up ⟨rfl, rfl⟩), (C.Hom a b).map θ f⟩ :
                                  (⟨g a⟩ : PushQuiv g C n) ⟶ ⟨g b⟩)) :=
                          congrArg (Quotient.functor (pushRel g C n)).map (paths_lift_of_map _ _)
                        have h1 : (pushMapDeg g C θ ⋙ pushDescDeg g φ n).map
                            ((Quotient.functor (pushRel g C m)).map
                              ((Paths.of (PushQuiv g C m)).map
                                ⟨a, b, ULift.up (PLift.up ⟨rfl, rfl⟩), f⟩)) =
                            (φ.map a b).app n ((C.Hom a b).map θ f) :=
                          (congrArg (pushDescDeg g φ n).map h1a).trans
                            (paths_lift_of_map (pushDescPrefunctor g φ n) _)
                        have h2 : (pushDescDeg g φ m ⋙ degMapFunctor' D θ).map
                            ((Quotient.functor (pushRel g C m)).map
                              ((Paths.of (PushQuiv g C m)).map
                                ⟨a, b, ULift.up (PLift.up ⟨rfl, rfl⟩), f⟩)) =
                            (D.Hom (g a) (g b)).map θ ((φ.map a b).app m f) :=
                          congrArg ((D.Hom (g a) (g b)).map θ)
                            (paths_lift_of_map (pushDescPrefunctor g φ m) _)
                        exact h1.trans
                          ((NatTrans.naturality_apply (φ.map a b) θ f).trans h2.symm)) p }
              map_id u := by ext n _; exact (pushDescDeg g φ n).map_id _
              map_comp u v w := by ext n p; exact (pushDescDeg g φ n).map_comp p.1 p.2 }
          left_inv := fun F ↦ hom_ext fun u v ↦ by
            ext n p
            exact eq_of_heq <| quotient_paths_map_heq
              (pushDescDeg g (changeObjToFun g F) n)
              { obj := fun u : Quotient (pushRel g C n) ↦ (⟨u.as.obj⟩ : DegCat D n)
                map := fun {u v} q ↦ (F.map u.as.obj v.as.obj).app n q
                map_id := fun u ↦ hom_degId F n u.as.obj
                map_comp := fun f₁ f₂ ↦ hom_degComp F n f₁ f₂ }
              (fun _ ↦ rfl)
              (fun u v e ↦ heq_of_eq <| by
                rcases e with ⟨a, b, ⟨⟨hu, hv⟩⟩, f⟩
                rcases u with ⟨u⟩; rcases v with ⟨v⟩
                dsimp only at hu hv; subst hu hv
                exact paths_lift_of_map (pushDescPrefunctor g (changeObjToFun g F) n) _) p
          right_inv := fun φ ↦ hom_ext fun a b ↦ by
            ext n f
            exact paths_lift_of_map (pushDescPrefunctor g φ n)
              (⟨a, b, ULift.up (PLift.up ⟨rfl, rfl⟩), f⟩ :
                (⟨g a⟩ : PushQuiv g C n) ⟶ ⟨g b⟩) }
      homEquiv_naturality_left_symm := fun {C' C D} F φ ↦ hom_ext fun u v ↦ by
        ext n p
        exact eq_of_heq <| quotient_paths_map_heq
          (pushDescDeg g (F ≫ φ) n)
          (pushMapFunctor g F n ⋙ pushDescDeg g φ n)
          (fun _ ↦ rfl)
          (fun u v e ↦ heq_of_eq <| by
            rcases e with ⟨a, b, ⟨⟨hu, hv⟩⟩, f⟩
            rcases u with ⟨u⟩; rcases v with ⟨v⟩
            dsimp only at hu hv; subst hu hv
            have h1 : (pushDescDeg g (F ≫ φ) n).map
                ((Quotient.functor (pushRel g C' n)).map
                  ((Paths.of (PushQuiv g C' n)).map
                    ⟨a, b, ULift.up (PLift.up ⟨rfl, rfl⟩), f⟩)) =
                ((F ≫ φ).map a b).app n f :=
              paths_lift_of_map (pushDescPrefunctor g (F ≫ φ) n) _
            have h2a : (pushMapFunctor g F n).map
                ((Quotient.functor (pushRel g C' n)).map
                  ((Paths.of (PushQuiv g C' n)).map
                    ⟨a, b, ULift.up (PLift.up ⟨rfl, rfl⟩), f⟩)) =
                (Quotient.functor (pushRel g C n)).map
                  ((Paths.of (PushQuiv g C n)).map
                    (⟨a, b, ULift.up (PLift.up ⟨rfl, rfl⟩), (F.map a b).app n f⟩ :
                      (⟨g a⟩ : PushQuiv g C n) ⟶ ⟨g b⟩)) :=
              congrArg (Quotient.functor (pushRel g C n)).map (paths_lift_of_map _ _)
            have h2 : (pushMapFunctor g F n ⋙ pushDescDeg g φ n).map
                ((Quotient.functor (pushRel g C' n)).map
                  ((Paths.of (PushQuiv g C' n)).map
                    ⟨a, b, ULift.up (PLift.up ⟨rfl, rfl⟩), f⟩)) =
                (φ.map a b).app n ((F.map a b).app n f) :=
              (congrArg (pushDescDeg g φ n).map h2a).trans
                (paths_lift_of_map (pushDescPrefunctor g φ n) _)
            exact h1.trans h2.symm) p
      homEquiv_naturality_right := fun _ _ ↦ hom_ext fun _ _ ↦ by ext _ _; rfl }

private noncomputable def addIsoHom (C : FixedObjCat O₁)
    (n : SimplexCategoryᵒᵖ) (u v : O₂) : Type u :=
  @dite _ (∃ a, g a = u) (Classical.propDecidable _)
    (fun hu ↦ @dite _ (∃ b, g b = v) (Classical.propDecidable _)
      (fun hv ↦ (C.Hom hu.choose hv.choose).obj n)
      (fun _ ↦ PEmpty.{u + 1}))
    (fun _ ↦ ULift.{u} (PLift (u = v)))

private lemma dite_pos' {P : Prop} {inst : Decidable P} {α : Sort*} {t : P → α} {e : ¬P → α}
    (h : P) : @dite α P inst t e = t h := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private lemma dite_neg' {P : Prop} {inst : Decidable P} {α : Sort*} {t : P → α} {e : ¬P → α}
    (h : ¬P) : @dite α P inst t e = e h := by
  cases inst with
  | isTrue ht => exact absurd ht h
  | isFalse _ => rfl

private lemma addIsoHom_pos_pos (C : FixedObjCat O₁) (n : SimplexCategoryᵒᵖ) {u v : O₂}
    (hu : ∃ a, g a = u) (hv : ∃ b, g b = v) :
    addIsoHom g C n u v = (C.Hom hu.choose hv.choose).obj n := by
  simp only [addIsoHom, dite_pos' hu, dite_pos' hv]

private lemma addIsoHom_pos_neg (C : FixedObjCat O₁) (n : SimplexCategoryᵒᵖ) {u v : O₂}
    (hu : ∃ a, g a = u) (hv : ¬∃ b, g b = v) :
    addIsoHom g C n u v = PEmpty.{u + 1} := by
  simp only [addIsoHom, dite_pos' hu, dite_neg' hv]

private lemma addIsoHom_neg (C : FixedObjCat O₁) (n : SimplexCategoryᵒᵖ) {u v : O₂}
    (hu : ¬∃ a, g a = u) :
    addIsoHom g C n u v = ULift.{u} (PLift (u = v)) := by
  simp only [addIsoHom, dite_neg' hu]

private noncomputable def addIsoId (C : FixedObjCat O₁) (n : SimplexCategoryᵒᵖ) (u : O₂) :
    addIsoHom g C n u u :=
  @dite _ (∃ a, g a = u) (Classical.propDecidable _)
    (fun hu ↦ (addIsoHom_pos_pos g C n hu hu).symm ▸ degId C n hu.choose)
    (fun hu ↦ (addIsoHom_neg g C n hu).symm ▸ ULift.up (PLift.up rfl))

private noncomputable def addIsoComp (C : FixedObjCat O₁) (n : SimplexCategoryᵒᵖ)
    {u v w : O₂} (f : addIsoHom g C n u v) (h : addIsoHom g C n v w) :
    addIsoHom g C n u w :=
  @dite _ (∃ a, g a = u) (Classical.propDecidable _)
    (fun hu ↦ @dite _ (∃ b, g b = v) (Classical.propDecidable _)
      (fun hv ↦ @dite _ (∃ c, g c = w) (Classical.propDecidable _)
        (fun hw ↦
          let f' : (C.Hom hu.choose hv.choose).obj n := (addIsoHom_pos_pos g C n hu hv) ▸ f
          let h' : (C.Hom hv.choose hw.choose).obj n := (addIsoHom_pos_pos g C n hv hw) ▸ h
          (addIsoHom_pos_pos g C n hu hw).symm ▸ degComp C n f' h')
        (fun hw ↦ PEmpty.elim ((addIsoHom_pos_neg g C n hv hw) ▸ h)))
      (fun hv ↦ PEmpty.elim ((addIsoHom_pos_neg g C n hu hv) ▸ f)))
    (fun hu ↦
      let h1 : u = v := ((addIsoHom_neg g C n hu) ▸ f).down.down
      let hv : ¬∃ b, g b = v := h1 ▸ hu
      let h2 : v = w := ((addIsoHom_neg g C n hv) ▸ h).down.down
      (addIsoHom_neg g C n hu).symm ▸ ULift.up (PLift.up (h1.trans h2)))

private noncomputable def addIsoDegMap (C : FixedObjCat O₁) {m n : SimplexCategoryᵒᵖ}
    (θ : m ⟶ n) {u v : O₂} (f : addIsoHom g C m u v) : addIsoHom g C n u v :=
  @dite _ (∃ a, g a = u) (Classical.propDecidable _)
    (fun hu ↦ @dite _ (∃ b, g b = v) (Classical.propDecidable _)
      (fun hv ↦
        (addIsoHom_pos_pos g C n hu hv).symm ▸
          (C.Hom hu.choose hv.choose).map θ ((addIsoHom_pos_pos g C m hu hv) ▸ f))
      (fun hv ↦ PEmpty.elim ((addIsoHom_pos_neg g C m hu hv) ▸ f)))
    (fun hu ↦ (addIsoHom_neg g C n hu).symm ▸ ((addIsoHom_neg g C m hu) ▸ f))

private noncomputable def addIsoFunctorMap {C D : FixedObjCat O₁} (F : C ⟶ D)
    (n : SimplexCategoryᵒᵖ) {u v : O₂} (f : addIsoHom g C n u v) : addIsoHom g D n u v :=
  @dite _ (∃ a, g a = u) (Classical.propDecidable _)
    (fun hu ↦ @dite _ (∃ b, g b = v) (Classical.propDecidable _)
      (fun hv ↦
        (addIsoHom_pos_pos g D n hu hv).symm ▸
          (F.map hu.choose hv.choose).app n ((addIsoHom_pos_pos g C n hu hv) ▸ f))
      (fun hv ↦ PEmpty.elim ((addIsoHom_pos_neg g C n hu hv) ▸ f)))
    (fun hu ↦ (addIsoHom_neg g D n hu).symm ▸ ((addIsoHom_neg g C n hu) ▸ f))

private lemma eqRec_symm_eqRec' {α β : Type u} (h : α = β) (x : α) :
    h.symm ▸ (h ▸ x) = x := by cases h; rfl

private lemma eqRec_eqRec_symm' {α β : Type u} (h : α = β) (x : β) :
    h ▸ (h.symm ▸ x) = x := by cases h; rfl

private lemma cast_heq_eqRec {α β : Type u} (h : α = β) (x : α) :
    HEq (h ▸ x) x := by cases h; rfl

private lemma eqRec_dep_heq {α : Type u} {P : α → Type u} {a b : α} (h : a = b) (x : P a) :
    HEq (h ▸ x) x := by subst h; rfl

private lemma hom_cast_degMap {C : FixedObjCat O₁} {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n)
    {a a' b b' : O₁} (ha : a' = a) (hb : b' = b) (f : (C.Hom a b).obj m) :
    (C.Hom a' b').map θ (ha.symm ▸ hb.symm ▸ f) =
      ha.symm ▸ hb.symm ▸ (C.Hom a b).map θ f := by
  subst ha hb; rfl

private lemma hom_cast_degId {C : FixedObjCat O₁} (n : SimplexCategoryᵒᵖ)
    {a a' : O₁} (ha₁ : a' = a) (ha₂ : a' = a) :
    ha₁.symm ▸ ha₂.symm ▸ degId C n a = degId C n a' := by
  subst ha₁; rfl

private lemma hom_cast_degComp {C : FixedObjCat O₁} (n : SimplexCategoryᵒᵖ)
    {a a' b b' c c' : O₁} (ha : a' = a) (hb : b' = b) (hc : c' = c)
    (f : (C.Hom a b).obj n) (h : (C.Hom b c).obj n) :
    ha.symm ▸ hc.symm ▸ degComp C n f h =
      degComp C n (ha.symm ▸ hb.symm ▸ f) (hb.symm ▸ hc.symm ▸ h) := by
  subst ha hb hc; rfl

private lemma hom_cast_app {C D : FixedObjCat O₁} (F : C ⟶ D) (n : SimplexCategoryᵒᵖ)
    {a a' b b' : O₁} (ha : a' = a) (hb : b' = b) (f : (C.Hom a b).obj n) :
    (F.map a' b').app n (ha.symm ▸ hb.symm ▸ f) =
      ha.symm ▸ hb.symm ▸ (F.map a b).app n f := by
  subst ha hb; rfl

private lemma degHom_cast_heq {O : Type u} (D : FixedObjCat O) (n : SimplexCategoryᵒᵖ)
    {u u' v v' : O} (hu : u = u') (hv : v = v') (x : (D.Hom u v).obj n) :
    HEq (hu ▸ hv ▸ x : (D.Hom u' v').obj n) x := by
  subst hu hv; rfl

private lemma addIsoHom_cast_heq (C : FixedObjCat O₁) (n : SimplexCategoryᵒᵖ)
    {u u' v v' : O₂} (hu : u = u') (hv : v = v') (x : addIsoHom g C n u v) :
    HEq (hu ▸ hv ▸ x : addIsoHom g C n u' v') x := by
  subst hu hv; rfl

private lemma degHom_cast_map {O : Type u} (D : FixedObjCat O) {m n : SimplexCategoryᵒᵖ}
    (θ : m ⟶ n) {u u' v v' : O} (hu : u = u') (hv : v = v') (x : (D.Hom u v).obj m) :
    (D.Hom u' v').map θ (hu ▸ hv ▸ x) = hu ▸ hv ▸ (D.Hom u v).map θ x := by
  subst hu hv; rfl

private lemma degId_heq {O : Type u} (D : FixedObjCat O) (n : SimplexCategoryᵒᵖ)
    {u u' : O} (hu : u = u') :
    HEq (degId D n u) (degId D n u') := by
  subst hu; rfl

private lemma degHom_cast_comp {O : Type u} (D : FixedObjCat O) (n : SimplexCategoryᵒᵖ)
    {u u' v v' w w' : O} (hu : u = u') (hv : v = v') (hw : w = w')
    (x : (D.Hom u v).obj n) (y : (D.Hom v w).obj n) :
    degComp D n (hu ▸ hv ▸ x) (hv ▸ hw ▸ y) = hu ▸ hw ▸ degComp D n x y := by
  subst hu hv hw; rfl

private lemma hom_app_cast {O : Type u} {C D : FixedObjCat O} (F : C ⟶ D)
    (n : SimplexCategoryᵒᵖ) {u u' v v' : O} (hu : u = u') (hv : v = v')
    (x : (C.Hom u v).obj n) :
    (F.map u' v').app n (hu ▸ hv ▸ x) = hu ▸ hv ▸ (F.map u v).app n x := by
  subst hu hv; rfl

private lemma addIso_id_comp (C : FixedObjCat O₁) (n : SimplexCategoryᵒᵖ) {u v : O₂}
    (f : addIsoHom g C n u v) : addIsoComp g C n (addIsoId g C n u) f = f := by
  by_cases hu : ∃ a, g a = u
  · by_cases hv : ∃ b, g b = v
    · simp only [addIsoComp, addIsoId, dite_pos' hu, dite_pos' hv, eqRec_eqRec_symm']
      exact (congrArg (fun x ↦ (addIsoHom_pos_pos g C n hu hv).symm ▸ x)
        (degId_comp C n ((addIsoHom_pos_pos g C n hu hv) ▸ f))).trans
        (eqRec_symm_eqRec' _ _)
    · exact PEmpty.elim ((addIsoHom_pos_neg g C n hu hv) ▸ f)
  · simp only [addIsoComp, addIsoId, dite_neg' hu]
    have hfe := eqRec_symm_eqRec' (addIsoHom_neg g C n hu) f
    cases hf : (addIsoHom_neg g C n hu) ▸ f with
    | up p =>
      rcases p with ⟨huv⟩
      subst huv
      simpa [hf] using hfe

private lemma addIso_comp_id (C : FixedObjCat O₁) (n : SimplexCategoryᵒᵖ) {u v : O₂}
    (f : addIsoHom g C n u v) : addIsoComp g C n f (addIsoId g C n v) = f := by
  by_cases hu : ∃ a, g a = u
  · by_cases hv : ∃ b, g b = v
    · simp only [addIsoComp, addIsoId, dite_pos' hu, dite_pos' hv, eqRec_eqRec_symm']
      exact (congrArg (fun x ↦ (addIsoHom_pos_pos g C n hu hv).symm ▸ x)
        (degComp_id C n ((addIsoHom_pos_pos g C n hu hv) ▸ f))).trans
        (eqRec_symm_eqRec' _ _)
    · exact PEmpty.elim ((addIsoHom_pos_neg g C n hu hv) ▸ f)
  · simp only [addIsoComp, addIsoId, dite_neg' hu]
    have hfe := eqRec_symm_eqRec' (addIsoHom_neg g C n hu) f
    cases hf : (addIsoHom_neg g C n hu) ▸ f with
    | up p =>
      rcases p with ⟨huv⟩
      subst huv
      simpa [hf] using hfe

private lemma addIso_assoc (C : FixedObjCat O₁) (n : SimplexCategoryᵒᵖ) {u v w z : O₂}
    (f : addIsoHom g C n u v) (h : addIsoHom g C n v w) (k : addIsoHom g C n w z) :
    addIsoComp g C n (addIsoComp g C n f h) k =
      addIsoComp g C n f (addIsoComp g C n h k) := by
  by_cases hu : ∃ a, g a = u
  · by_cases hv : ∃ b, g b = v
    · by_cases hw : ∃ c, g c = w
      · by_cases hz : ∃ d, g d = z
        · simp only [addIsoComp, dite_pos' hu, dite_pos' hv, dite_pos' hw, dite_pos' hz,
            eqRec_eqRec_symm']
          exact congrArg (fun x ↦ (addIsoHom_pos_pos g C n hu hz).symm ▸ x)
            (degComp_assoc C n _ _ _)
        · exact PEmpty.elim ((addIsoHom_pos_neg g C n hw hz) ▸ k)
      · exact PEmpty.elim ((addIsoHom_pos_neg g C n hv hw) ▸ h)
    · exact PEmpty.elim ((addIsoHom_pos_neg g C n hu hv) ▸ f)
  · simp only [addIsoComp, dite_neg' hu]

private lemma addIso_degMap_id (C : FixedObjCat O₁) (n : SimplexCategoryᵒᵖ) {u v : O₂}
    (f : addIsoHom g C n u v) : addIsoDegMap g C (𝟙 n) f = f := by
  by_cases hu : ∃ a, g a = u
  · by_cases hv : ∃ b, g b = v
    · simp only [addIsoDegMap, dite_pos' hu, dite_pos' hv]
      have hm : (C.Hom hu.choose hv.choose).map (𝟙 n)
          ((addIsoHom_pos_pos g C n hu hv) ▸ f) = (addIsoHom_pos_pos g C n hu hv) ▸ f := by
        rw [Functor.map_id]; rfl
      rw [hm]; exact eqRec_symm_eqRec' _ _
    · exact PEmpty.elim ((addIsoHom_pos_neg g C n hu hv) ▸ f)
  · simp only [addIsoDegMap, dite_neg' hu]
    exact eqRec_symm_eqRec' _ _

private lemma addIso_degMap_comp (C : FixedObjCat O₁) {l m n : SimplexCategoryᵒᵖ}
    (θ₁ : l ⟶ m) (θ₂ : m ⟶ n) {u v : O₂} (f : addIsoHom g C l u v) :
    addIsoDegMap g C (θ₁ ≫ θ₂) f = addIsoDegMap g C θ₂ (addIsoDegMap g C θ₁ f) := by
  by_cases hu : ∃ a, g a = u
  · by_cases hv : ∃ b, g b = v
    · simp only [addIsoDegMap, dite_pos' hu, dite_pos' hv, eqRec_eqRec_symm']
      have hm : (C.Hom hu.choose hv.choose).map (θ₁ ≫ θ₂)
          ((addIsoHom_pos_pos g C l hu hv) ▸ f) =
          (C.Hom hu.choose hv.choose).map θ₂
            ((C.Hom hu.choose hv.choose).map θ₁ ((addIsoHom_pos_pos g C l hu hv) ▸ f)) := by
        rw [Functor.map_comp]; rfl
      rw [hm]
    · exact PEmpty.elim ((addIsoHom_pos_neg g C l hu hv) ▸ f)
  · simp only [addIsoDegMap, dite_neg' hu, eqRec_eqRec_symm']

private lemma addIso_degMap_degId (C : FixedObjCat O₁) {m n : SimplexCategoryᵒᵖ}
    (θ : m ⟶ n) (u : O₂) :
    addIsoDegMap g C θ (addIsoId g C m u) = addIsoId g C n u := by
  by_cases hu : ∃ a, g a = u
  · simp only [addIsoDegMap, addIsoId, dite_pos' hu, eqRec_eqRec_symm']
    exact congrArg (fun x ↦ (addIsoHom_pos_pos g C n hu hu).symm ▸ x) (degMap_id C θ _)
  · simp only [addIsoDegMap, addIsoId, dite_neg' hu, eqRec_eqRec_symm']

private lemma addIso_degMap_degComp (C : FixedObjCat O₁) {m n : SimplexCategoryᵒᵖ}
    (θ : m ⟶ n) {u v w : O₂} (f : addIsoHom g C m u v) (h : addIsoHom g C m v w) :
    addIsoDegMap g C θ (addIsoComp g C m f h) =
      addIsoComp g C n (addIsoDegMap g C θ f) (addIsoDegMap g C θ h) := by
  by_cases hu : ∃ a, g a = u
  · by_cases hv : ∃ b, g b = v
    · by_cases hw : ∃ c, g c = w
      · simp only [addIsoDegMap, addIsoComp, dite_pos' hu, dite_pos' hv, dite_pos' hw,
          eqRec_eqRec_symm']
        exact congrArg (fun x ↦ (addIsoHom_pos_pos g C n hu hw).symm ▸ x)
          (degMap_comp C θ _ _)
      · exact PEmpty.elim ((addIsoHom_pos_neg g C m hv hw) ▸ h)
    · exact PEmpty.elim ((addIsoHom_pos_neg g C m hu hv) ▸ f)
  · simp only [addIsoDegMap, addIsoComp, dite_neg' hu, eqRec_eqRec_symm']

/-- Explicit isolated-object extension along an injective map `g : O₁ → O₂`: keeps `C` on
`Set.range g` and puts discrete isolated objects on `(Set.range g)ᶜ`. -/
noncomputable def addIsolated (_hg : Function.Injective g) :
    FixedObjCat O₁ ⥤ FixedObjCat O₂ where
  obj C :=
    ofDegCat
      (fun n u v ↦ addIsoHom g C n u v)
      (fun n u ↦ addIsoId g C n u)
      (fun n _ _ _ f h ↦ addIsoComp g C n f h)
      (fun n _ _ f ↦ addIso_id_comp g C n f)
      (fun n _ _ f ↦ addIso_comp_id g C n f)
      (fun n _ _ _ _ f h k ↦ addIso_assoc g C n f h k)
      (fun {_ _} θ _ _ f ↦ addIsoDegMap g C θ f)
      (fun n _ _ f ↦ addIso_degMap_id g C n f)
      (fun {_ _ _} θ₁ θ₂ _ _ f ↦ addIso_degMap_comp g C θ₁ θ₂ f)
      (fun {_ _} θ u ↦ addIso_degMap_degId g C θ u)
      (fun {_ _} θ _ _ _ f h ↦ addIso_degMap_degComp g C θ f h)
  map {C D} F :=
    { map u v :=
        { app n := ↾fun f ↦ addIsoFunctorMap g F n f
          naturality m n θ := by
            ext f
            change addIsoFunctorMap g F n (addIsoDegMap g C θ f) =
              addIsoDegMap g D θ (addIsoFunctorMap g F m f)
            by_cases hu : ∃ a, g a = u
            · by_cases hv : ∃ b, g b = v
              · simp only [addIsoFunctorMap, addIsoDegMap, dite_pos' hu, dite_pos' hv,
                  eqRec_eqRec_symm']
                exact congrArg (fun x ↦ (addIsoHom_pos_pos g D n hu hv).symm ▸ x)
                  (NatTrans.naturality_apply (F.map hu.choose hv.choose) θ _)
              · exact PEmpty.elim ((addIsoHom_pos_neg g C m hu hv) ▸ f)
            · simp only [addIsoFunctorMap, addIsoDegMap, dite_neg' hu, eqRec_eqRec_symm'] }
      map_id u := by
        ext n _
        change addIsoFunctorMap g F n (addIsoId g C n u) = addIsoId g D n u
        by_cases hu : ∃ a, g a = u
        · simp only [addIsoFunctorMap, addIsoId, dite_pos' hu, eqRec_eqRec_symm']
          exact congrArg (fun x ↦ (addIsoHom_pos_pos g D n hu hu).symm ▸ x)
            (hom_degId F n hu.choose)
        · simp only [addIsoFunctorMap, addIsoId, dite_neg' hu, eqRec_eqRec_symm']
      map_comp u v w := by
        ext n p
        change addIsoFunctorMap g F n (addIsoComp g C n p.1 p.2) =
          addIsoComp g D n (addIsoFunctorMap g F n p.1) (addIsoFunctorMap g F n p.2)
        by_cases hu : ∃ a, g a = u
        · by_cases hv : ∃ b, g b = v
          · by_cases hw : ∃ c, g c = w
            · simp only [addIsoFunctorMap, addIsoComp, dite_pos' hu, dite_pos' hv, dite_pos' hw,
                eqRec_eqRec_symm']
              exact congrArg (fun x ↦ (addIsoHom_pos_pos g D n hu hw).symm ▸ x)
                (hom_degComp F n _ _)
            · exact PEmpty.elim ((addIsoHom_pos_neg g C n hv hw) ▸ p.2)
          · exact PEmpty.elim ((addIsoHom_pos_neg g C n hu hv) ▸ p.1)
        · simp only [addIsoFunctorMap, addIsoComp, dite_neg' hu, eqRec_eqRec_symm'] }
  map_id C := hom_ext fun u v ↦ by
    ext n f
    change addIsoFunctorMap g (𝟙 C) n f = f
    by_cases hu : ∃ a, g a = u
    · by_cases hv : ∃ b, g b = v
      · simp only [addIsoFunctorMap, dite_pos' hu, dite_pos' hv]
        exact eqRec_symm_eqRec' _ _
      · exact PEmpty.elim ((addIsoHom_pos_neg g C n hu hv) ▸ f)
    · simp only [addIsoFunctorMap, dite_neg' hu]
      exact eqRec_symm_eqRec' _ _
  map_comp {C D E} F H := hom_ext fun u v ↦ by
    ext n f
    change addIsoFunctorMap g (F ≫ H) n f = addIsoFunctorMap g H n (addIsoFunctorMap g F n f)
    by_cases hu : ∃ a, g a = u
    · by_cases hv : ∃ b, g b = v
      · simp only [addIsoFunctorMap, dite_pos' hu, dite_pos' hv, eqRec_eqRec_symm']; rfl
      · exact PEmpty.elim ((addIsoHom_pos_neg g C n hu hv) ▸ f)
    · simp only [addIsoFunctorMap, dite_neg' hu, eqRec_eqRec_symm']

private noncomputable def addIsoIn (hg : Function.Injective g) (C : FixedObjCat O₁)
    (n : SimplexCategoryᵒᵖ) (a b : O₁) (f : (C.Hom a b).obj n) :
    addIsoHom g C n (g a) (g b) :=
  let ha : ∃ x, g x = g a := ⟨a, rfl⟩
  let hb : ∃ y, g y = g b := ⟨b, rfl⟩
  (addIsoHom_pos_pos g C n ha hb).symm ▸ (hg ha.choose_spec).symm ▸ (hg hb.choose_spec).symm ▸ f

private lemma addIsoIn_pos_eq (hg : Function.Injective g) (C : FixedObjCat O₁)
    (n : SimplexCategoryᵒᵖ) {u v : O₂} (hu : ∃ a, g a = u) (hv : ∃ b, g b = v)
    (f : addIsoHom g C n u v) :
    hu.choose_spec ▸ hv.choose_spec ▸
      addIsoIn g hg C n hu.choose hv.choose ((addIsoHom_pos_pos g C n hu hv) ▸ f) = f := by
  apply eq_of_heq
  refine (addIsoHom_cast_heq g C n hu.choose_spec hv.choose_spec _).trans ?_
  dsimp only [addIsoIn]
  exact (cast_heq_eqRec _ _).trans
    ((degHom_cast_heq C n _ _ _).trans (cast_heq_eqRec _ _))

private lemma addIsoIn_degMap (hg : Function.Injective g) (C : FixedObjCat O₁)
    {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (a b : O₁) (f : (C.Hom a b).obj m) :
    addIsoDegMap g C θ (addIsoIn g hg C m a b f) =
      addIsoIn g hg C n a b ((C.Hom a b).map θ f) := by
  have ha : ∃ x, g x = g a := ⟨a, rfl⟩
  have hb : ∃ y, g y = g b := ⟨b, rfl⟩
  simp only [addIsoDegMap, addIsoIn, dite_pos' ha, dite_pos' hb, eqRec_eqRec_symm']
  exact congrArg (fun x ↦ (addIsoHom_pos_pos g C n ha hb).symm ▸ x)
    (hom_cast_degMap θ (hg ha.choose_spec) (hg hb.choose_spec) f)

private lemma addIsoIn_degId (hg : Function.Injective g) (C : FixedObjCat O₁)
    (n : SimplexCategoryᵒᵖ) (a : O₁) :
    addIsoIn g hg C n a a (degId C n a) = addIsoId g C n (g a) := by
  have ha : ∃ x, g x = g a := ⟨a, rfl⟩
  simp only [addIsoIn, addIsoId, dite_pos' ha]
  apply eq_of_heq
  exact (cast_heq_eqRec _ _).trans
    ((degHom_cast_heq C n _ _ _).trans
      ((degId_heq C n (hg ha.choose_spec).symm).trans (cast_heq_eqRec _ _).symm))

private lemma addIsoIn_degComp (hg : Function.Injective g) (C : FixedObjCat O₁)
    (n : SimplexCategoryᵒᵖ) {a b c : O₁} (f : (C.Hom a b).obj n) (h : (C.Hom b c).obj n) :
    addIsoIn g hg C n a c (degComp C n f h) =
      addIsoComp g C n (addIsoIn g hg C n a b f) (addIsoIn g hg C n b c h) := by
  have ha : ∃ x, g x = g a := ⟨a, rfl⟩
  have hb : ∃ y, g y = g b := ⟨b, rfl⟩
  have hc : ∃ z, g z = g c := ⟨c, rfl⟩
  simp only [addIsoIn, addIsoComp, dite_pos' ha, dite_pos' hb, dite_pos' hc, eqRec_eqRec_symm']
  exact congrArg (fun x ↦ (addIsoHom_pos_pos g C n ha hc).symm ▸ x)
    (hom_cast_degComp n (hg ha.choose_spec) (hg hb.choose_spec) (hg hc.choose_spec) f h)

private noncomputable def addIsoLiftMap {C : FixedObjCat O₁} {D : FixedObjCat O₂}
    (φ : C ⟶ (changeObjRight g).obj D) (n : SimplexCategoryᵒᵖ) {u v : O₂}
    (f : addIsoHom g C n u v) : (D.Hom u v).obj n :=
  @dite _ (∃ a, g a = u) (Classical.propDecidable _)
    (fun hu ↦ @dite _ (∃ b, g b = v) (Classical.propDecidable _)
      (fun hv ↦ hu.choose_spec ▸ hv.choose_spec ▸
        (φ.map hu.choose hv.choose).app n ((addIsoHom_pos_pos g C n hu hv) ▸ f))
      (fun hv ↦ PEmpty.elim ((addIsoHom_pos_neg g C n hu hv) ▸ f)))
    (fun hu ↦ ((addIsoHom_neg g C n hu) ▸ f).down.down ▸ degId D n u)

private noncomputable def addIsoToFun (hg : Function.Injective g)
    {C : FixedObjCat O₁} {D : FixedObjCat O₂} (F : (addIsolated g hg).obj C ⟶ D) :
    C ⟶ (changeObjRight g).obj D where
  map a b :=
    { app n := ↾fun f ↦ (F.map (g a) (g b)).app n (addIsoIn g hg C n a b f)
      naturality m n θ := by
        ext f
        have hnat := NatTrans.naturality_apply (F.map (g a) (g b)) θ
          (addIsoIn g hg C m a b f)
        change (F.map (g a) (g b)).app n (addIsoIn g hg C n a b ((C.Hom a b).map θ f)) =
          (D.Hom (g a) (g b)).map θ ((F.map (g a) (g b)).app m (addIsoIn g hg C m a b f))
        rw [← addIsoIn_degMap g hg C θ a b f]
        exact hnat }
  map_id a := by
    ext n _
    change (F.map (g a) (g a)).app n (addIsoIn g hg C n a a (degId C n a)) = degId D n (g a)
    rw [addIsoIn_degId g hg C n a]
    exact hom_degId F n (g a)
  map_comp a b c := by
    ext n p
    change (F.map (g a) (g c)).app n (addIsoIn g hg C n a c (degComp C n p.1 p.2)) =
      degComp D n
        ((F.map (g a) (g b)).app n (addIsoIn g hg C n a b p.1))
        ((F.map (g b) (g c)).app n (addIsoIn g hg C n b c p.2))
    rw [addIsoIn_degComp g hg C n p.1 p.2]
    exact hom_degComp F n _ _

private noncomputable def addIsoInvFun (hg : Function.Injective g)
    {C : FixedObjCat O₁} {D : FixedObjCat O₂} (φ : C ⟶ (changeObjRight g).obj D) :
    (addIsolated g hg).obj C ⟶ D where
  map u v :=
    { app n := ↾fun f ↦ addIsoLiftMap g φ n f
      naturality m n θ := by
        ext f
        let f' : addIsoHom g C m u v := f
        change addIsoLiftMap g φ n (addIsoDegMap g C θ f') =
          (D.Hom u v).map θ (addIsoLiftMap g φ m f')
        by_cases hu : ∃ a, g a = u
        · by_cases hv : ∃ b, g b = v
          · simp only [addIsoLiftMap, addIsoDegMap, dite_pos' hu, dite_pos' hv, eqRec_eqRec_symm']
            have hnat : (φ.map hu.choose hv.choose).app n
                ((C.Hom hu.choose hv.choose).map θ ((addIsoHom_pos_pos g C m hu hv) ▸ f')) =
                (D.Hom (g hu.choose) (g hv.choose)).map θ
                  ((φ.map hu.choose hv.choose).app m ((addIsoHom_pos_pos g C m hu hv) ▸ f')) :=
              NatTrans.naturality_apply (φ.map hu.choose hv.choose) θ _
            exact (congrArg (fun x : (D.Hom (g hu.choose) (g hv.choose)).obj n ↦
                hu.choose_spec ▸ hv.choose_spec ▸ x) hnat).trans
              (degHom_cast_map D θ hu.choose_spec hv.choose_spec _).symm
          · exact PEmpty.elim ((addIsoHom_pos_neg g C m hu hv) ▸ f')
        · simp only [addIsoLiftMap, addIsoDegMap, dite_neg' hu]
          cases hfe : (addIsoHom_neg g C m hu) ▸ f' with
          | up p => rcases p with ⟨huv⟩; subst huv; exact (degMap_id D θ u).symm }
  map_id u := by
    ext n _
    change addIsoLiftMap g φ n (addIsoId g C n u) = degId D n u
    by_cases hu : ∃ a, g a = u
    · simp only [addIsoLiftMap, addIsoId, dite_pos' hu, eqRec_eqRec_symm']
      have hid : (φ.map hu.choose hu.choose).app n (degId C n hu.choose) =
          degId D n (g hu.choose) := hom_degId φ n hu.choose
      apply eq_of_heq
      exact (degHom_cast_heq D n hu.choose_spec hu.choose_spec _).trans
        ((heq_of_eq hid).trans (degId_heq D n hu.choose_spec))
    · simp only [addIsoLiftMap, addIsoId, dite_neg' hu]
  map_comp u v w := by
    ext n p
    let p₁ : addIsoHom g C n u v := p.1
    let p₂ : addIsoHom g C n v w := p.2
    change addIsoLiftMap g φ n (addIsoComp g C n p₁ p₂) =
      degComp D n (addIsoLiftMap g φ n p₁) (addIsoLiftMap g φ n p₂)
    by_cases hu : ∃ a, g a = u
    · by_cases hv : ∃ b, g b = v
      · by_cases hw : ∃ c, g c = w
        · simp only [addIsoLiftMap, addIsoComp, dite_pos' hu, dite_pos' hv,
            dite_pos' hw, eqRec_eqRec_symm']
          have hmc : (φ.map hu.choose hw.choose).app n
              (degComp C n ((addIsoHom_pos_pos g C n hu hv) ▸ p₁)
                ((addIsoHom_pos_pos g C n hv hw) ▸ p₂)) =
              degComp D n
                ((φ.map hu.choose hv.choose).app n ((addIsoHom_pos_pos g C n hu hv) ▸ p₁))
                ((φ.map hv.choose hw.choose).app n ((addIsoHom_pos_pos g C n hv hw) ▸ p₂)) :=
            hom_degComp φ n ((addIsoHom_pos_pos g C n hu hv) ▸ p₁)
              ((addIsoHom_pos_pos g C n hv hw) ▸ p₂)
          exact (congrArg (fun x : (D.Hom (g hu.choose) (g hw.choose)).obj n ↦
              hu.choose_spec ▸ hw.choose_spec ▸ x) hmc).trans
            (degHom_cast_comp D n hu.choose_spec hv.choose_spec hw.choose_spec _ _).symm
        · exact PEmpty.elim ((addIsoHom_pos_neg g C n hv hw) ▸ p₂)
      · exact PEmpty.elim ((addIsoHom_pos_neg g C n hu hv) ▸ p₁)
    · simp only [addIsoLiftMap, addIsoComp, dite_neg' hu]
      have h1 : u = v := ((addIsoHom_neg g C n hu) ▸ p₁).down.down
      subst h1
      have h2 : u = w := ((addIsoHom_neg g C n hu) ▸ p₂).down.down
      subst h2
      simp only [dite_neg' hu]
      exact (degId_comp D n (degId D n u)).symm

private lemma addIso_left_inv (hg : Function.Injective g)
    {C : FixedObjCat O₁} {D : FixedObjCat O₂} (F : (addIsolated g hg).obj C ⟶ D) :
    addIsoInvFun g hg (addIsoToFun g hg F) = F :=
  hom_ext fun u v ↦ by
    ext n f
    let f' : addIsoHom g C n u v := f
    change addIsoLiftMap g (addIsoToFun g hg F) n f' = (F.map u v).app n f'
    by_cases hu : ∃ a, g a = u
    · by_cases hv : ∃ b, g b = v
      · simp only [addIsoLiftMap, addIsoToFun, dite_pos' hu, dite_pos' hv,
          ConcreteCategory.hom_ofHom]
        have heq := addIsoIn_pos_eq g hg C n hu hv f'
        exact (hom_app_cast F n hu.choose_spec hv.choose_spec _).symm.trans
          (congrArg ((F.map u v).app n) heq)
      · exact PEmpty.elim ((addIsoHom_pos_neg g C n hu hv) ▸ f')
    · simp only [addIsoLiftMap, dite_neg' hu]
      cases hfe : (addIsoHom_neg g C n hu) ▸ f' with
      | up p =>
        rcases p with ⟨huv⟩
        subst huv
        have hf : f' = addIsoId g C n u := by
          simp only [addIsoId, dite_neg' hu]
          exact (eqRec_symm_eqRec' (addIsoHom_neg g C n hu) f').symm.trans
            (congrArg (fun x ↦ (addIsoHom_neg g C n hu).symm ▸ x) hfe)
        rw [hf]
        exact (hom_degId F n u).symm

private lemma addIso_right_inv (hg : Function.Injective g)
    {C : FixedObjCat O₁} {D : FixedObjCat O₂} (φ : C ⟶ (changeObjRight g).obj D) :
    addIsoToFun g hg (addIsoInvFun g hg φ) = φ :=
  hom_ext fun a b ↦ by
    ext n f
    change addIsoLiftMap g φ n (addIsoIn g hg C n a b f) = (φ.map a b).app n f
    have ha : ∃ x, g x = g a := ⟨a, rfl⟩
    have hb : ∃ y, g y = g b := ⟨b, rfl⟩
    simp only [addIsoLiftMap, addIsoIn, dite_pos' ha, dite_pos' hb, eqRec_eqRec_symm']
    rw [hom_cast_app φ n (hg ha.choose_spec) (hg hb.choose_spec) f]
    apply eq_of_heq
    exact (degHom_cast_heq D n ha.choose_spec hb.choose_spec _).trans
      (degHom_cast_heq ((changeObjRight g).obj D) n
        (hg ha.choose_spec).symm (hg hb.choose_spec).symm _)

/-- When `g : O₁ → O₂` is injective, `addIsolated g` is also left adjoint to `changeObjRight g`. -/
noncomputable def addIsolatedAdj (hg : Function.Injective g) :
    addIsolated g hg ⊣ changeObjRight g :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := addIsoToFun g hg
          invFun := addIsoInvFun g hg
          left_inv := addIso_left_inv g hg
          right_inv := addIso_right_inv g hg }
      homEquiv_naturality_left_symm := fun {C' _ _} F φ ↦ hom_ext fun u v ↦ by
        ext n f
        let f' : addIsoHom g C' n u v := f
        change addIsoLiftMap g (F ≫ φ) n f' = addIsoLiftMap g φ n (addIsoFunctorMap g F n f')
        by_cases hu : ∃ a, g a = u
        · by_cases hv : ∃ b, g b = v
          · simp only [addIsoLiftMap, addIsoFunctorMap, dite_pos' hu, dite_pos' hv,
              eqRec_eqRec_symm']
            rfl
          · exact PEmpty.elim ((addIsoHom_pos_neg g C' n hu hv) ▸ f')
        · simp only [addIsoLiftMap, addIsoFunctorMap, dite_neg' hu]
      homEquiv_naturality_right := fun _ _ ↦ hom_ext fun _ _ ↦ by ext _ _; rfl }

/-- When `g : O₁ → O₂` is injective, `changeObjLeft g ≅ addIsolated g hg`. -/
noncomputable def changeObjLeftIsoAddIsolated (hg : Function.Injective g) :
    changeObjLeft g ≅ addIsolated g hg :=
  (changeObjAdj g).leftAdjointUniq (addIsolatedAdj g hg)

private def twoObjMidEquiv (g : TwoObj.{u} → O₂) (K : SSet.{u}) (D : FixedObjCat O₂) :
    (ofEnrichedCat (twoObjCat K) ⟶ (changeObjRight g).obj D) ≃
      (K ⟶ D.Hom (g .src) (g .tgt)) where
  toFun φ := φ.map .src .tgt
  invFun ψ :=
    { map a b := by
        cases a <;> cases b
        · exact D.idHom (g .src)
        · exact ψ
        · exact { app _ := ↾PEmpty.elim, naturality _ _ _ := by ext p; exact PEmpty.elim p }
        · exact D.idHom (g .tgt)
      map_id a := by cases a <;> exact Category.id_comp _
      map_comp a b c := by
        cases a <;> cases b <;> cases c
        · ext n _; exact (degId_comp D n (degId D n (g .src))).symm
        · ext n p; exact (degId_comp D n (ψ.app n p.2)).symm
        · ext _ p; exact PEmpty.elim p.2
        · ext n p; exact (degComp_id D n (ψ.app n p.1)).symm
        · ext _ p; exact PEmpty.elim p.1
        · ext _ p; exact PEmpty.elim p.1
        · ext _ p; exact PEmpty.elim p.2
        · ext n _; exact (degId_comp D n (degId D n (g .tgt))).symm }
  left_inv φ := hom_ext fun a b ↦ by
    cases a <;> cases b
    · exact (φ.map_id .src).symm.trans (Category.id_comp _)
    · rfl
    · ext _ p; exact PEmpty.elim p
    · exact (φ.map_id .tgt).symm.trans (Category.id_comp _)
  right_inv _ := rfl

private def changeObjTwoObjHomEquiv (g : TwoObj.{u} → O₂) (K : SSet.{u}) (D : FixedObjCat O₂) :
    ((changeObjLeft g).obj (ofEnrichedCat (twoObjCat K)) ⟶ D) ≃
      (freeArrowCat O₂ (g .src) (g .tgt) K ⟶ D) :=
  (((changeObjAdj g).homEquiv _ D).trans (twoObjMidEquiv g K D)).trans
    ((freeArrowAdj O₂ (g .src) (g .tgt)).homEquiv K D).symm

private lemma changeObjTwoObjHomEquiv_naturality_right (g : TwoObj.{u} → O₂) (K : SSet.{u})
    {D E : FixedObjCat O₂} (α : (changeObjLeft g).obj (ofEnrichedCat (twoObjCat K)) ⟶ D)
    (β : D ⟶ E) :
    changeObjTwoObjHomEquiv g K E (α ≫ β) = changeObjTwoObjHomEquiv g K D α ≫ β := by
  let ψ : K ⟶ (evalHom O₂ (g .src) (g .tgt)).obj D :=
    twoObjMidEquiv g K D (((changeObjAdj g).homEquiv _ D) α)
  have h1 := (changeObjAdj g).homEquiv_naturality_right α β
  have h2 : twoObjMidEquiv g K E (((changeObjAdj g).homEquiv _ E) (α ≫ β)) =
      ψ ≫ (evalHom O₂ (g .src) (g .tgt)).map β :=
    congrArg (twoObjMidEquiv g K E) h1
  have h3 := (freeArrowAdj O₂ (g .src) (g .tgt)).homEquiv_naturality_right_symm ψ β
  exact (congrArg ((freeArrowAdj O₂ (g .src) (g .tgt)).homEquiv K E).symm h2).trans h3

/-- For `g : TwoObj → O`, `changeObjLeft g (ofEnrichedCat (twoObjCat K))` is canonically
isomorphic to `freeArrowCat O (g .src) (g .tgt) K`. -/
noncomputable def changeObjLeftTwoObjIso (g : TwoObj.{u} → O₂) (K : SSet.{u}) :
    (changeObjLeft g).obj (ofEnrichedCat (twoObjCat K)) ≅
      freeArrowCat O₂ (g .src) (g .tgt) K where
  hom := (changeObjTwoObjHomEquiv g K _).symm (𝟙 _)
  inv := changeObjTwoObjHomEquiv g K _ (𝟙 _)
  hom_inv_id := by
    apply (changeObjTwoObjHomEquiv g K _).injective
    rw [changeObjTwoObjHomEquiv_naturality_right, Equiv.apply_symm_apply, Category.id_comp]
  inv_hom_id := by
    rw [← changeObjTwoObjHomEquiv_naturality_right, Category.id_comp, Equiv.apply_symm_apply]

/-- For any morphism `F : (toEnrichedCat O₁).obj A ⟶ (toEnrichedCat O₂).obj C` in
`EnrichedCat SSet`, extract the corresponding fixed-object morphism
`A ⟶ (changeObjRight F.obj).obj C`. -/
@[expose] def toChangeObjRightHom {A : FixedObjCat O₁} {C : FixedObjCat O₂}
    (F : (toEnrichedCat O₁).obj A ⟶ (toEnrichedCat O₂).obj C) :
    A ⟶ (changeObjRight F.obj).obj C where
  map a b := F.map a b
  map_id a := F.map_id a
  map_comp a b c := F.map_comp a b c

@[simp] lemma toChangeObjRightHom_map {A : FixedObjCat O₁} {C : FixedObjCat O₂}
    (F : (toEnrichedCat O₁).obj A ⟶ (toEnrichedCat O₂).obj C) (a b : O₁) :
    (toChangeObjRightHom F).map a b = F.map a b := rfl

private def toChangeObjRightHomEnr {A : FixedObjCat O₁} {C : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (F : (toEnrichedCat O₁).obj A ⟶ C) :
    A ⟶ (changeObjRight F.obj).obj (ofEnrichedCat C) where
  map a b := F.map a b
  map_id a := F.map_id a
  map_comp a b c := F.map_comp a b c

/-- Canonical unit functor `A ⟶ (changeObjLeft g).obj A` in `EnrichedCat SSet` with object map
`g`. -/
@[expose] def toEnrichedCatUnit (A : FixedObjCat O₁) :
    (toEnrichedCat O₁).obj A ⟶ (toEnrichedCat O₂).obj ((changeObjLeft g).obj A) where
  obj := g
  map a b := ((changeObjAdj g).unit.app A).map a b
  map_id a := ((changeObjAdj g).unit.app A).map_id a
  map_comp a b c := ((changeObjAdj g).unit.app A).map_comp a b c

@[simp] lemma toEnrichedCatUnit_obj (A : FixedObjCat O₁) :
    (toEnrichedCatUnit g A).obj = g := rfl

private lemma enrichedFunctor_congr_map' {C D : EnrichedCat.{u, u + 1, u} SSet.{u}}
    {F G : C ⟶ D} (h : F = G) (x y : C) :
    F.map x y ≫ eqToHom (by rw [congrArg (fun H : C ⟶ D ↦ H.obj x) h,
        congrArg (fun H : C ⟶ D ↦ H.obj y) h]) = G.map x y := by
  subst h
  exact Category.comp_id _

private lemma pushoutCocone_obj_eq {A₀ B₀ : FixedObjCat O₁} {C₀ : FixedObjCat O₂}
    (i₀ : A₀ ⟶ B₀) (f : (toEnrichedCat O₁).obj A₀ ⟶ (toEnrichedCat O₂).obj C₀)
    (s : PushoutCocone ((toEnrichedCat O₁).map i₀) f) (a : O₁) :
    s.inl.obj a = s.inr.obj (f.obj a) := by
  have h := congrArg (fun φ : (toEnrichedCat O₁).obj A₀ ⟶ s.pt ↦ φ.obj a) s.condition
  simpa only [EnrichedCat.comp_eq, EnrichedFunctor.comp, toEnrichedCat_map_obj] using h

private lemma idHom_comp_eqToHom {O : Type u} (C : FixedObjCat O) {x y : O} (h : x = y) :
    C.idHom x ≫ eqToHom (by rw [h]) = C.idHom y := by
  subst h; exact Category.comp_id _

private lemma compHom_comp_eqToHom {O : Type u} (C : FixedObjCat O) {x x' y y' z z' : O}
    (hx : x = x') (hy : y = y') (hz : z = z') {A B : SSet.{u}}
    (f₁ : A ⟶ C.Hom x y) (f₂ : B ⟶ C.Hom y z) :
    (f₁ ⊗ₘ f₂) ≫ C.compHom x y z ≫ eqToHom (by rw [hx, hz]) =
      ((f₁ ≫ eqToHom (by rw [hx, hy])) ⊗ₘ (f₂ ≫ eqToHom (by rw [hy, hz]))) ≫
        C.compHom x' y' z' := by
  subst hx hy hz; simp

private def pushoutBridgeLeftRaw {A₀ B₀ : FixedObjCat O₁} {C₀ : FixedObjCat O₂}
    (i₀ : A₀ ⟶ B₀) (f : (toEnrichedCat O₁).obj A₀ ⟶ (toEnrichedCat O₂).obj C₀)
    (s : PushoutCocone ((toEnrichedCat O₁).map i₀) f) :
    B₀ ⟶ (changeObjRight f.obj).obj ((changeObjRight s.inr.obj).obj (ofEnrichedCat s.pt)) where
  map a b := s.inl.map a b ≫ eqToHom (by
    rw [pushoutCocone_obj_eq i₀ f s a, pushoutCocone_obj_eq i₀ f s b]; rfl)
  map_id a := by
    have hid : B₀.idHom a ≫ s.inl.map a a = (ofEnrichedCat s.pt).idHom (s.inl.obj a) :=
      s.inl.map_id a
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hid).trans (idHom_comp_eqToHom (ofEnrichedCat s.pt)
        (pushoutCocone_obj_eq i₀ f s a)))
  map_comp a b c := by
    have hmc : B₀.compHom a b c ≫ s.inl.map a c =
        (s.inl.map a b ⊗ₘ s.inl.map b c) ≫
          (ofEnrichedCat s.pt).compHom (s.inl.obj a) (s.inl.obj b) (s.inl.obj c) :=
      s.inl.map_comp a b c
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hmc).trans
      ((Category.assoc _ _ _).trans (compHom_comp_eqToHom (ofEnrichedCat s.pt)
        (pushoutCocone_obj_eq i₀ f s a) (pushoutCocone_obj_eq i₀ f s b)
        (pushoutCocone_obj_eq i₀ f s c) (s.inl.map a b) (s.inl.map b c))))

/-- **Pushout Bridge**: the pushout in `EnrichedCat SSet` of a fixed-object morphism
`i₀ : A₀ ⟶ B₀` along an arbitrary functor `f : A₀ ⟶ C₀` (with object map `g := f.obj`) is computed
by pushing out `(changeObjLeft g).map i₀` along the transpose `f̂ : (changeObjLeft g).obj A₀ ⟶ C₀`
in `FixedObjCat O₂`. -/
theorem isPushout_toEnrichedCat_of_changeObjLeft
    {A₀ B₀ : FixedObjCat O₁} {C₀ D₀ : FixedObjCat O₂}
    (i₀ : A₀ ⟶ B₀)
    (f : (toEnrichedCat O₁).obj A₀ ⟶ (toEnrichedCat O₂).obj C₀)
    (f' : (changeObjLeft f.obj).obj B₀ ⟶ D₀)
    (i' : C₀ ⟶ D₀)
    (hpo : IsPushout ((changeObjLeft f.obj).map i₀)
      (((changeObjAdj f.obj).homEquiv A₀ C₀).symm (toChangeObjRightHom f)) f' i') :
    IsPushout ((toEnrichedCat O₁).map i₀) f
      (toEnrichedCatUnit f.obj B₀ ≫ (toEnrichedCat O₂).map f')
      ((toEnrichedCat O₂).map i') := by
  have hw : (toEnrichedCat O₁).map i₀ ≫ (toEnrichedCatUnit f.obj B₀ ≫ (toEnrichedCat O₂).map f') =
      f ≫ (toEnrichedCat O₂).map i' := by
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun a b ↦ ?_
    have h1 := congrArg ((changeObjAdj f.obj).homEquiv A₀ D₀) hpo.w
    have hL1 := (changeObjAdj f.obj).homEquiv_naturality_left i₀ f'
    have hR1 := ((changeObjAdj f.obj).homEquiv_naturality_right
      (((changeObjAdj f.obj).homEquiv A₀ C₀).symm (toChangeObjRightHom f)) i').trans
      (congrArg (· ≫ (changeObjRight f.obj).map i')
        (Equiv.apply_symm_apply ((changeObjAdj f.obj).homEquiv A₀ C₀) (toChangeObjRightHom f)))
    have hcomp := congrArg (fun φ : A₀ ⟶ (changeObjRight f.obj).obj D₀ ↦ φ.map a b)
      (hL1.symm.trans (h1.trans hR1))
    have hL : ((toEnrichedCat O₁).map i₀ ≫
        (toEnrichedCatUnit f.obj B₀ ≫ (toEnrichedCat O₂).map f')).map a b =
        (i₀ ≫ ((changeObjAdj f.obj).homEquiv B₀ D₀) f').map a b := by
      have hu := congrArg (fun φ : B₀ ⟶ (changeObjRight f.obj).obj D₀ ↦ φ.map a b)
        ((changeObjAdj f.obj).homEquiv_unit (X := B₀) (Y := D₀) (f := f'))
      exact (congrArg (i₀.map a b ≫ ·) hu.symm)
    have hR : (f ≫ (toEnrichedCat O₂).map i').map a b =
        (toChangeObjRightHom f ≫ (changeObjRight f.obj).map i').map a b := rfl
    exact (Category.comp_id _).trans (hL.trans (hcomp.trans hR.symm))
  let buildDesc (s : PushoutCocone ((toEnrichedCat O₁).map i₀) f) :
      { d₀ : D₀ ⟶ (changeObjRight s.inr.obj).obj (ofEnrichedCat s.pt) //
        (f' ≫ d₀ = ((changeObjAdj f.obj).homEquiv B₀ _).symm (pushoutBridgeLeftRaw i₀ f s)) ∧
        (i' ≫ d₀ = toChangeObjRightHomEnr s.inr) } :=
    let T : FixedObjCat O₂ := (changeObjRight s.inr.obj).obj (ofEnrichedCat s.pt)
    let sL : (changeObjLeft f.obj).obj B₀ ⟶ T :=
      ((changeObjAdj f.obj).homEquiv B₀ T).symm (pushoutBridgeLeftRaw i₀ f s)
    let sR : C₀ ⟶ T := toChangeObjRightHomEnr s.inr
    have hcond : (changeObjLeft f.obj).map i₀ ≫ sL =
        (((changeObjAdj f.obj).homEquiv A₀ C₀).symm (toChangeObjRightHom f)) ≫ sR := by
      apply ((changeObjAdj f.obj).homEquiv A₀ T).injective
      have hL1 := ((changeObjAdj f.obj).homEquiv_naturality_left i₀ sL).trans
        (congrArg (i₀ ≫ ·) (Equiv.apply_symm_apply ((changeObjAdj f.obj).homEquiv B₀ T)
          (pushoutBridgeLeftRaw i₀ f s)))
      have hR1 := ((changeObjAdj f.obj).homEquiv_naturality_right
        (((changeObjAdj f.obj).homEquiv A₀ C₀).symm (toChangeObjRightHom f)) sR).trans
        (congrArg (· ≫ (changeObjRight f.obj).map sR)
          (Equiv.apply_symm_apply ((changeObjAdj f.obj).homEquiv A₀ C₀) (toChangeObjRightHom f)))
      refine hL1.trans ((hom_ext fun a b ↦ ?_).trans hR1.symm)
      have hM := enrichedFunctor_congr_map' s.condition a b
      exact (Category.assoc _ _ _).symm.trans hM
    ⟨hpo.desc sL sR hcond, hpo.inl_desc sL sR hcond, hpo.inr_desc sL sR hcond⟩
  refine IsPushout.of_isColimit (c := PushoutCocone.mk _ _ hw)
    (PushoutCocone.IsColimit.mk hw
      (fun s ↦
        { obj := s.inr.obj
          map := (buildDesc s).1.map
          map_id := (buildDesc s).1.map_id
          map_comp := (buildDesc s).1.map_comp })
      (fun s ↦ by
        have hobj : ∀ a : O₁, s.inr.obj (f.obj a) = s.inl.obj a := fun a ↦
          (pushoutCocone_obj_eq i₀ f s a).symm
        refine EnrichedFunctor.ext SSet.{u} hobj fun a b ↦ ?_
        have h1 := congrArg (fun φ : B₀ ⟶ (changeObjRight f.obj).obj
            ((changeObjRight s.inr.obj).obj (ofEnrichedCat s.pt)) ↦ φ.map a b)
          ((congrArg ((changeObjAdj f.obj).homEquiv B₀ _) (buildDesc s).2.1).trans
            (Equiv.apply_symm_apply _ _))
        have hu := congrArg (fun φ : B₀ ⟶ (changeObjRight f.obj).obj
            ((changeObjRight s.inr.obj).obj (ofEnrichedCat s.pt)) ↦ φ.map a b)
          ((changeObjAdj f.obj).homEquiv_unit (X := B₀)
            (Y := (changeObjRight s.inr.obj).obj (ofEnrichedCat s.pt)) (f := f' ≫ (buildDesc s).1))
        have hL : ((toEnrichedCatUnit f.obj B₀ ≫ (toEnrichedCat O₂).map f') ≫
            { obj := s.inr.obj, map := (buildDesc s).1.map,
              map_id := (buildDesc s).1.map_id, map_comp := (buildDesc s).1.map_comp }).map a b =
            (((changeObjAdj f.obj).homEquiv B₀ _) (f' ≫ (buildDesc s).1)).map a b :=
          (Category.assoc _ _ _).trans hu.symm
        have hcancel : (s.inl.map a b ≫
            eqToHom (show (s.inl.obj a ⟶[SSet.{u}] s.inl.obj b) =
              (s.inr.obj (f.obj a) ⟶[SSet.{u}] s.inr.obj (f.obj b)) by
              rw [pushoutCocone_obj_eq i₀ f s a, pushoutCocone_obj_eq i₀ f s b])) ≫
            eqToHom (show (s.inr.obj (f.obj a) ⟶[SSet.{u}] s.inr.obj (f.obj b)) =
              (s.inl.obj a ⟶[SSet.{u}] s.inl.obj b) by rw [hobj a, hobj b]) =
            s.inl.map a b :=
          (Category.assoc _ _ _).trans
            ((congrArg (s.inl.map a b ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _))
        exact (congrArg (· ≫ _) (hL.trans h1)).trans hcancel)
      (fun s ↦ by
        refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun u v ↦ ?_
        have h2 := congrArg (fun φ : C₀ ⟶ (changeObjRight s.inr.obj).obj (ofEnrichedCat s.pt) ↦
            φ.map u v) (buildDesc s).2.2
        exact (Category.comp_id _).trans h2)
      (fun s m hm₁ hm₂ ↦ by
        have hobj : m.obj = s.inr.obj := funext fun u ↦
          congrArg (fun φ : (toEnrichedCat O₂).obj C₀ ⟶ s.pt ↦ φ.obj u) hm₂
        refine EnrichedFunctor.ext SSet.{u} (congrFun hobj) fun u v ↦ ?_
        let m₀ : D₀ ⟶ (changeObjRight s.inr.obj).obj (ofEnrichedCat s.pt) :=
          { map u v := m.map u v ≫ eqToHom (by rw [congrFun hobj u, congrFun hobj v]; rfl)
            map_id u := by
              have hid : D₀.idHom u ≫ m.map u u = (ofEnrichedCat s.pt).idHom (m.obj u) :=
                m.map_id u
              exact (Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ _) hid).trans
                  (idHom_comp_eqToHom (ofEnrichedCat s.pt) (congrFun hobj u)))
            map_comp u v w := by
              have hmc : D₀.compHom u v w ≫ m.map u w =
                  (m.map u v ⊗ₘ m.map v w) ≫
                    (ofEnrichedCat s.pt).compHom (m.obj u) (m.obj v) (m.obj w) :=
                m.map_comp u v w
              exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hmc).trans
                ((Category.assoc _ _ _).trans (compHom_comp_eqToHom (ofEnrichedCat s.pt)
                  (congrFun hobj u) (congrFun hobj v) (congrFun hobj w)
                  (m.map u v) (m.map v w)))) }
        have hm₀ : m₀ = (buildDesc s).1 := by
          apply hpo.hom_ext
          · refine Eq.trans ?_ (buildDesc s).2.1.symm
            apply ((changeObjAdj f.obj).homEquiv B₀ _).injective
            refine ((changeObjAdj f.obj).homEquiv_naturality_right f' m₀).trans ?_
            refine (hom_ext fun a b ↦ ?_).trans
              (Equiv.apply_symm_apply ((changeObjAdj f.obj).homEquiv B₀ _)
                (pushoutBridgeLeftRaw i₀ f s)).symm
            have hM := enrichedFunctor_congr_map' hm₁ a b
            have hu := congrArg (fun φ : B₀ ⟶ (changeObjRight f.obj).obj D₀ ↦ φ.map a b)
              ((changeObjAdj f.obj).homEquiv_unit (X := B₀) (Y := D₀) (f := f'))
            have hL : ((toEnrichedCatUnit f.obj B₀ ≫ (toEnrichedCat O₂).map f') ≫ m).map a b =
                (((changeObjAdj f.obj).homEquiv B₀ D₀) f').map a b ≫ m.map (f.obj a) (f.obj b) :=
              congrArg (· ≫ m.map (f.obj a) (f.obj b)) hu.symm
            have hEq : eqToHom (show (m.obj (f.obj a) ⟶[SSet.{u}] m.obj (f.obj b)) =
                  (s.inr.obj (f.obj a) ⟶[SSet.{u}] s.inr.obj (f.obj b)) by
                  rw [congrFun hobj (f.obj a), congrFun hobj (f.obj b)]) =
                eqToHom (show (m.obj (f.obj a) ⟶[SSet.{u}] m.obj (f.obj b)) =
                  (s.inl.obj a ⟶[SSet.{u}] s.inl.obj b) by
                  rw [← congrArg (fun H : (toEnrichedCat O₁).obj B₀ ⟶ s.pt ↦ H.obj a) hm₁,
                    ← congrArg (fun H : (toEnrichedCat O₁).obj B₀ ⟶ s.pt ↦ H.obj b) hm₁]; rfl) ≫
                eqToHom (show (s.inl.obj a ⟶[SSet.{u}] s.inl.obj b) =
                  (s.inr.obj (f.obj a) ⟶[SSet.{u}] s.inr.obj (f.obj b)) by
                  rw [pushoutCocone_obj_eq i₀ f s a, pushoutCocone_obj_eq i₀ f s b]) :=
              (eqToHom_trans _ _).symm
            exact (Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _) hL.symm).trans
                ((congrArg (_ ≫ ·) hEq).trans
                  ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hM))))
          · refine Eq.trans ?_ (buildDesc s).2.2.symm
            apply hom_ext; intro u v
            have hM := enrichedFunctor_congr_map' hm₂ u v
            exact (Category.assoc _ _ _).symm.trans hM
        exact congrArg (fun φ : D₀ ⟶ (changeObjRight s.inr.obj).obj (ofEnrichedCat s.pt) ↦
          φ.map u v) hm₀))

end ChangeObj

end FixedObjCat

end CategoryTheory.EnrichedCat
