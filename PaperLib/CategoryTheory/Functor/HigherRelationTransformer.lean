module

public import PaperLib.CategoryTheory.Presentable.AdamekOmegaChain
public import PaperLib.CategoryTheory.Functor.RelationTransformer
public import Mathlib.CategoryTheory.Whiskering
import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# Higher-Order Relation Transformers, Initial Chain Fixpoints, and Graph Liftings

We develop higher-order relation transformers on `RelTransformer.{u} k`, construct least fixpoints
via `AdamekOmegaChain` (`mu`, `muIso`, `muIn`, `muFold`), establish graph and equality relation
transformers (`graphRelTransformer`, `eqRelTransformer`), and provide positive and negative
witnesses.
-/

public section

namespace CategoryTheory

open Limits ConcreteCategory
open PaperLib.CategoryTheory (BinaryRel)

universe w' w v₁ u₁ u

section Helpers

private lemma typeCat_hom_ext {X Y : Type u} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  TypeCat.Hom.ext (TypeCat.Fun.ext (funext h))

private instance instPreservesFilteredColimitsPiEvalPi₁ (k : ℕ) (i : Fin k) :
    PreservesFilteredColimitsOfSize.{w', w}
      (Pi.eval (fun _ : Fin k ↦ BinaryRel.{u}) i ⋙ BinaryRel.pi₁.{u}) where
  preserves_filtered_colimits J _ _ := by
    have := preservesColimitsOfShape_piEval (fun _ : Fin k ↦ BinaryRel.{u}) i J
    infer_instance

private instance instPreservesFilteredColimitsPiEvalPi₂ (k : ℕ) (i : Fin k) :
    PreservesFilteredColimitsOfSize.{w', w}
      (Pi.eval (fun _ : Fin k ↦ BinaryRel.{u}) i ⋙ BinaryRel.pi₂.{u}) where
  preserves_filtered_colimits J _ _ := by
    have := preservesColimitsOfShape_piEval (fun _ : Fin k ↦ BinaryRel.{u}) i J
    infer_instance

private def tuplePi₁ (k : ℕ) : (Fin k → BinaryRel.{u}) ⥤ (Fin k → Type u) :=
  Functor.pi' (fun i : Fin k ↦ Pi.eval (fun _ : Fin k ↦ BinaryRel.{u}) i ⋙ BinaryRel.pi₁.{u})

private def tuplePi₂ (k : ℕ) : (Fin k → BinaryRel.{u}) ⥤ (Fin k → Type u) :=
  Functor.pi' (fun i : Fin k ↦ Pi.eval (fun _ : Fin k ↦ BinaryRel.{u}) i ⋙ BinaryRel.pi₂.{u})

private instance instPreservesFilteredColimitsTuplePi₁ (k : ℕ) :
    PreservesFilteredColimitsOfSize.{w', w} (tuplePi₁.{u} k) :=
  preservesFilteredColimitsOfSize_pi'.{w', w}
    (fun i : Fin k ↦ Pi.eval (fun _ : Fin k ↦ BinaryRel.{u}) i ⋙ BinaryRel.pi₁.{u})

private instance instPreservesFilteredColimitsTuplePi₂ (k : ℕ) :
    PreservesFilteredColimitsOfSize.{w', w} (tuplePi₂.{u} k) :=
  preservesFilteredColimitsOfSize_pi'.{w', w}
    (fun i : Fin k ↦ Pi.eval (fun _ : Fin k ↦ BinaryRel.{u}) i ⋙ BinaryRel.pi₂.{u})

private lemma omegaCocont_map_id_apply {C : Type u₁} [Category.{v₁} C]
    (F : OmegaCocontFunctor.{w', w} C (Type u)) (X : C) (x : F.obj X) :
    F.map (𝟙 X) x = x := by
  rw [F.map_id]; rfl

private lemma omegaCocont_map_comp_apply {C : Type u₁} [Category.{v₁} C]
    (F : OmegaCocontFunctor.{w', w} C (Type u)) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : F.obj X) : F.map (f ≫ g) x = F.map g (F.map f x) := by
  rw [F.map_comp]; rfl

end Helpers

section HigherOrderAndFixpoints

/-- A higher-order `k`-ary relation transformer $H = (H^1, H^2, H^*)$ acting on
`RelTransformer.{u} k` with compatible endofunctors `fst, snd` on `k`-ary $\omega$-cocontinuous
type constructors. -/
@[ext]
structure HigherOrderRelTransformer (k : ℕ) : Type (u + 1) where
  /-- Left higher-order type constructor $H^1$. -/
  fst : OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u) ⥤
    OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)
  /-- Right higher-order type constructor $H^2$. -/
  snd : OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u) ⥤
    OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)
  /-- Action $H^*$ on `k`-ary relation transformers. -/
  toFunctor : RelTransformer.{u} k ⥤ RelTransformer.{u} k
  /-- Compatibility of `toFunctor` with left type constructors on objects. -/
  fst_eq : ∀ F : RelTransformer.{u} k, (toFunctor.obj F).fst = fst.obj F.fst
  /-- Compatibility of `toFunctor` with right type constructors on objects. -/
  snd_eq : ∀ F : RelTransformer.{u} k, (toFunctor.obj F).snd = snd.obj F.snd
  /-- Compatibility of `toFunctor` with left type constructors on morphisms. -/
  map_fst_eq : ∀ {F G : RelTransformer.{u} k} (δ : F ⟶ G),
    (toFunctor.map δ).fst = eqToHom (fst_eq F) ≫ fst.map δ.fst ≫ eqToHom (fst_eq G).symm
  /-- Compatibility of `toFunctor` with right type constructors on morphisms. -/
  map_snd_eq : ∀ {F G : RelTransformer.{u} k} (δ : F ⟶ G),
    (toFunctor.map δ).snd = eqToHom (snd_eq F) ≫ snd.map δ.snd ≫ eqToHom (snd_eq G).symm

namespace HigherOrderRelTransformer

section BasicAPI

variable {k : ℕ}

/-- Object action of a `HigherOrderRelTransformer`. -/
@[expose] def obj (H : HigherOrderRelTransformer.{u} k) (F : RelTransformer.{u} k) :
    RelTransformer.{u} k := H.toFunctor.obj F

/-- Morphism action of a `HigherOrderRelTransformer`. -/
@[expose] def map (H : HigherOrderRelTransformer.{u} k) {F G : RelTransformer.{u} k}
    (δ : F ⟶ G) : H.obj F ⟶ H.obj G := H.toFunctor.map δ

@[simp] theorem obj_def (H : HigherOrderRelTransformer.{u} k) (F : RelTransformer.{u} k) :
    H.obj F = H.toFunctor.obj F := rfl

@[simp] theorem map_def (H : HigherOrderRelTransformer.{u} k) {F G : RelTransformer.{u} k}
    (δ : F ⟶ G) : H.map δ = H.toFunctor.map δ := rfl

theorem toFunctor_fst (H : HigherOrderRelTransformer.{u} k) :
    H.toFunctor ⋙ RelTransformer.fstFunctor k = RelTransformer.fstFunctor k ⋙ H.fst :=
  Functor.ext H.fst_eq fun _ _ δ ↦ H.map_fst_eq δ

theorem toFunctor_snd (H : HigherOrderRelTransformer.{u} k) :
    H.toFunctor ⋙ RelTransformer.sndFunctor k = RelTransformer.sndFunctor k ⋙ H.snd :=
  Functor.ext H.snd_eq fun _ _ δ ↦ H.map_snd_eq δ

/-- Morphism between higher-order relation transformers. -/
@[ext]
structure Hom (H K : HigherOrderRelTransformer.{u} k) : Type (u + 1) where
  /-- Natural transformation on left higher-order type constructors. -/
  fst : H.fst ⟶ K.fst
  /-- Natural transformation on right higher-order type constructors. -/
  snd : H.snd ⟶ K.snd
  /-- Natural transformation on relation transformers. -/
  toNatTrans : H.toFunctor ⟶ K.toFunctor
  /-- Compatibility with `fstFunctor`. -/
  whisker_fst : Functor.whiskerRight toNatTrans (RelTransformer.fstFunctor k) =
    eqToHom H.toFunctor_fst ≫ Functor.whiskerLeft (RelTransformer.fstFunctor k) fst ≫
      eqToHom K.toFunctor_fst.symm
  /-- Compatibility with `sndFunctor`. -/
  whisker_snd : Functor.whiskerRight toNatTrans (RelTransformer.sndFunctor k) =
    eqToHom H.toFunctor_snd ≫ Functor.whiskerLeft (RelTransformer.sndFunctor k) snd ≫
      eqToHom K.toFunctor_snd.symm

/-- Category instance on `HigherOrderRelTransformer.{u} k`. -/
instance instCategory : Category.{u + 1, u + 1} (HigherOrderRelTransformer.{u} k) where
  Hom := Hom
  id H :=
    { fst := 𝟙 H.fst, snd := 𝟙 H.snd, toNatTrans := 𝟙 H.toFunctor
      whisker_fst := by simp, whisker_snd := by simp }
  comp α β :=
    { fst := α.fst ≫ β.fst, snd := α.snd ≫ β.snd, toNatTrans := α.toNatTrans ≫ β.toNatTrans
      whisker_fst := by
        rw [Functor.whiskerRight_comp, α.whisker_fst, β.whisker_fst, Functor.whiskerLeft_comp]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      whisker_snd := by
        rw [Functor.whiskerRight_comp, α.whisker_snd, β.whisker_snd, Functor.whiskerLeft_comp]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] }
  id_comp _ := by ext <;> simp
  comp_id _ := by ext <;> simp
  assoc _ _ _ := by ext <;> simp

@[simp] theorem id_fst (H : HigherOrderRelTransformer.{u} k) : (𝟙 H : H ⟶ H).fst = 𝟙 H.fst := rfl

@[simp] theorem id_snd (H : HigherOrderRelTransformer.{u} k) : (𝟙 H : H ⟶ H).snd = 𝟙 H.snd := rfl

@[simp] theorem id_toNatTrans (H : HigherOrderRelTransformer.{u} k) :
    (𝟙 H : H ⟶ H).toNatTrans = 𝟙 H.toFunctor := rfl

@[simp] theorem comp_fst {H K L : HigherOrderRelTransformer.{u} k} (α : H ⟶ K) (β : K ⟶ L) :
    (α ≫ β).fst = α.fst ≫ β.fst := rfl

@[simp] theorem comp_snd {H K L : HigherOrderRelTransformer.{u} k} (α : H ⟶ K) (β : K ⟶ L) :
    (α ≫ β).snd = α.snd ≫ β.snd := rfl

@[simp] theorem comp_toNatTrans {H K L : HigherOrderRelTransformer.{u} k}
    (α : H ⟶ K) (β : K ⟶ L) : (α ≫ β).toNatTrans = α.toNatTrans ≫ β.toNatTrans := rfl

/-- Identity higher-order relation transformer. -/
@[expose] def id (k : ℕ) : HigherOrderRelTransformer.{u} k where
  fst := 𝟭 _
  snd := 𝟭 _
  toFunctor := 𝟭 _
  fst_eq _ := rfl
  snd_eq _ := rfl
  map_fst_eq _ := by simp
  map_snd_eq _ := by simp

theorem id_obj (F : RelTransformer.{u} k) : (id.{u} k).obj F = F := rfl

theorem id_map {F G : RelTransformer.{u} k} (δ : F ⟶ G) : (id.{u} k).map δ = δ := rfl

/-- Composition of higher-order relation transformers. -/
@[expose] def comp (H K : HigherOrderRelTransformer.{u} k) : HigherOrderRelTransformer.{u} k where
  fst := H.fst ⋙ K.fst
  snd := H.snd ⋙ K.snd
  toFunctor := H.toFunctor ⋙ K.toFunctor
  fst_eq F := (K.fst_eq (H.toFunctor.obj F)).trans (congrArg K.fst.obj (H.fst_eq F))
  snd_eq F := (K.snd_eq (H.toFunctor.obj F)).trans (congrArg K.snd.obj (H.snd_eq F))
  map_fst_eq {F G} δ := by
    have h1 : (K.toFunctor.map (H.toFunctor.map δ)).fst =
        eqToHom (K.fst_eq (H.toFunctor.obj F)) ≫ K.fst.map (H.toFunctor.map δ).fst ≫
          eqToHom (K.fst_eq (H.toFunctor.obj G)).symm :=
      K.map_fst_eq (H.toFunctor.map δ)
    have h2 : K.fst.map (H.toFunctor.map δ).fst =
        eqToHom (congrArg K.fst.obj (H.fst_eq F)) ≫ K.fst.map (H.fst.map δ.fst) ≫
          eqToHom (congrArg K.fst.obj (H.fst_eq G)).symm := by
      rw [H.map_fst_eq δ, K.fst.map_comp, K.fst.map_comp, eqToHom_map, eqToHom_map]
    change (K.toFunctor.map (H.toFunctor.map δ)).fst = _
    rw [h1, h2]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rfl
  map_snd_eq {F G} δ := by
    have h1 : (K.toFunctor.map (H.toFunctor.map δ)).snd =
        eqToHom (K.snd_eq (H.toFunctor.obj F)) ≫ K.snd.map (H.toFunctor.map δ).snd ≫
          eqToHom (K.snd_eq (H.toFunctor.obj G)).symm :=
      K.map_snd_eq (H.toFunctor.map δ)
    have h2 : K.snd.map (H.toFunctor.map δ).snd =
        eqToHom (congrArg K.snd.obj (H.snd_eq F)) ≫ K.snd.map (H.snd.map δ.snd) ≫
          eqToHom (congrArg K.snd.obj (H.snd_eq G)).symm := by
      rw [H.map_snd_eq δ, K.snd.map_comp, K.snd.map_comp, eqToHom_map, eqToHom_map]
    change (K.toFunctor.map (H.toFunctor.map δ)).snd = _
    rw [h1, h2]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rfl

theorem comp_obj (H K : HigherOrderRelTransformer.{u} k) (F : RelTransformer.{u} k) :
    (H.comp K).obj F = K.obj (H.obj F) := rfl

theorem comp_map (H K : HigherOrderRelTransformer.{u} k) {F G : RelTransformer.{u} k}
    (δ : F ⟶ G) : (H.comp K).map δ = K.map (H.map δ) := rfl

/-- Constant higher-order relation transformer sending every input to `F`. -/
@[expose] def const (k : ℕ) (F : RelTransformer.{u} k) : HigherOrderRelTransformer.{u} k where
  fst := (Functor.const _).obj F.fst
  snd := (Functor.const _).obj F.snd
  toFunctor := (Functor.const _).obj F
  fst_eq _ := rfl
  snd_eq _ := rfl
  map_fst_eq _ := by simp
  map_snd_eq _ := by simp

theorem const_obj (F X : RelTransformer.{u} k) : (const.{u} k F).obj X = F := rfl

theorem const_map (F : RelTransformer.{u} k) {X Y : RelTransformer.{u} k} (δ : X ⟶ Y) :
    (const.{u} k F).map δ = 𝟙 F := rfl

end BasicAPI

end HigherOrderRelTransformer

/-- An $\omega$-cocontinuous higher-order `k`-ary relation transformer. -/
structure OmegaCocontHigherOrderRelTransformer (k : ℕ) extends
    HigherOrderRelTransformer.{u} k where
  /-- Preservation of `{u, u}`-filtered colimits on relation transformers. -/
  [preserves : PreservesFilteredColimitsOfSize.{u, u} toFunctor]
  /-- Preservation of `{u, u}`-filtered colimits on left type constructors. -/
  [preserves_fst : PreservesFilteredColimitsOfSize.{u, u} fst]
  /-- Preservation of `{u, u}`-filtered colimits on right type constructors. -/
  [preserves_snd : PreservesFilteredColimitsOfSize.{u, u} snd]

attribute [instance] OmegaCocontHigherOrderRelTransformer.preserves
  OmegaCocontHigherOrderRelTransformer.preserves_fst
  OmegaCocontHigherOrderRelTransformer.preserves_snd

namespace OmegaCocontHigherOrderRelTransformer

variable {k : ℕ}

/-- Identity $\omega$-cocontinuous higher-order relation transformer. -/
@[expose] def id (k : ℕ) : OmegaCocontHigherOrderRelTransformer.{u} k where
  toHigherOrderRelTransformer := HigherOrderRelTransformer.id k
  preserves := inferInstanceAs (PreservesFilteredColimitsOfSize.{u, u} (𝟭 _))
  preserves_fst := inferInstanceAs (PreservesFilteredColimitsOfSize.{u, u} (𝟭 _))
  preserves_snd := inferInstanceAs (PreservesFilteredColimitsOfSize.{u, u} (𝟭 _))

@[simp] theorem id_toHigherOrderRelTransformer (k : ℕ) :
    (id.{u} k).toHigherOrderRelTransformer = HigherOrderRelTransformer.id k := rfl

/-- Composition of $\omega$-cocontinuous higher-order relation transformers. -/
@[expose] def comp (H K : OmegaCocontHigherOrderRelTransformer.{u} k) :
    OmegaCocontHigherOrderRelTransformer.{u} k where
  toHigherOrderRelTransformer := H.toHigherOrderRelTransformer.comp K.toHigherOrderRelTransformer
  preserves := inferInstanceAs
    (PreservesFilteredColimitsOfSize.{u, u} (H.toFunctor ⋙ K.toFunctor))
  preserves_fst := inferInstanceAs
    (PreservesFilteredColimitsOfSize.{u, u} (H.fst ⋙ K.fst))
  preserves_snd := inferInstanceAs
    (PreservesFilteredColimitsOfSize.{u, u} (H.snd ⋙ K.snd))

@[simp] theorem comp_toHigherOrderRelTransformer
    (H K : OmegaCocontHigherOrderRelTransformer.{u} k) :
    (H.comp K).toHigherOrderRelTransformer =
      H.toHigherOrderRelTransformer.comp K.toHigherOrderRelTransformer := rfl

/-- Constant $\omega$-cocontinuous higher-order relation transformer. -/
@[expose] def const (k : ℕ) (F : RelTransformer.{u} k) :
    OmegaCocontHigherOrderRelTransformer.{u} k where
  toHigherOrderRelTransformer := HigherOrderRelTransformer.const k F
  preserves := preservesFilteredColimitsOfSize_const _ F
  preserves_fst := preservesFilteredColimitsOfSize_const _ F.fst
  preserves_snd := preservesFilteredColimitsOfSize_const _ F.snd

@[simp] theorem const_toHigherOrderRelTransformer (k : ℕ) (F : RelTransformer.{u} k) :
    (const.{u} k F).toHigherOrderRelTransformer = HigherOrderRelTransformer.const k F := rfl

instance instPreservesColimitsOfShapeNat (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    PreservesColimitsOfShape ℕ T.toFunctor :=
  preservesColimitsOfShape_nat_of_preservesFilteredColimitsOfSize T.toFunctor

/-- Least fixpoint $\mu T = (\mathrm{adamekAlgebra}\, T.\mathrm{toFunctor}).a$ of an
$\omega$-cocontinuous higher-order relation transformer `T`. -/
@[expose] noncomputable def mu (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    RelTransformer.{u} k :=
  (CategoryTheory.adamekAlgebra T.toFunctor).a

theorem mu_def (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    T.mu = (CategoryTheory.adamekAlgebra T.toFunctor).a := rfl

/-- Lambek's fixpoint isomorphism `T.obj T.mu ≅ T.mu`. -/
@[expose] noncomputable def muIso (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    T.obj T.mu ≅ T.mu :=
  CategoryTheory.adamekAlgebraIso T.toFunctor

theorem muIso_def (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    T.muIso = CategoryTheory.adamekAlgebraIso T.toFunctor := rfl

/-- Initial algebra structure morphism `T.obj T.mu ⟶ T.mu`. -/
@[expose] noncomputable def muIn (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    T.obj T.mu ⟶ T.mu :=
  (CategoryTheory.adamekAlgebra T.toFunctor).str

theorem muIn_def (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    T.muIn = (CategoryTheory.adamekAlgebra T.toFunctor).str := rfl

@[simp] theorem muIso_hom (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    T.muIso.hom = T.muIn := rfl

theorem ι_app_muIn (T : OmegaCocontHigherOrderRelTransformer.{u} k) (n : ℕ) :
    (T.toFunctor.mapCocone (CategoryTheory.adamekInitialCocone T.toFunctor)).ι.app n ≫ T.muIn =
      (CategoryTheory.adamekInitialCocone T.toFunctor).ι.app (n + 1) :=
  CategoryTheory.adamekAlgebra_str_fac T.toFunctor n

/-- Catamorphism `T.mu ⟶ X` for any `T`-algebra `α : T.obj X ⟶ X`. -/
@[expose] noncomputable def muFold (T : OmegaCocontHigherOrderRelTransformer.{u} k)
    {X : RelTransformer.{u} k} (α : T.obj X ⟶ X) : T.mu ⟶ X :=
  ((CategoryTheory.isInitialAdamekAlgebra T.toFunctor).to ⟨X, α⟩).f

theorem muFold_def (T : OmegaCocontHigherOrderRelTransformer.{u} k)
    {X : RelTransformer.{u} k} (α : T.obj X ⟶ X) :
    T.muFold α = ((CategoryTheory.isInitialAdamekAlgebra T.toFunctor).to ⟨X, α⟩).f := rfl

theorem muFold_comm (T : OmegaCocontHigherOrderRelTransformer.{u} k)
    {X : RelTransformer.{u} k} (α : T.obj X ⟶ X) :
    T.muIn ≫ T.muFold α = T.map (T.muFold α) ≫ α :=
  (((CategoryTheory.isInitialAdamekAlgebra T.toFunctor).to ⟨X, α⟩).h).symm

theorem muFold_uniq (T : OmegaCocontHigherOrderRelTransformer.{u} k)
    {X : RelTransformer.{u} k} (α : T.obj X ⟶ X) (h : T.mu ⟶ X)
    (hh : T.muIn ≫ h = T.map h ≫ α) : h = T.muFold α := by
  let f : CategoryTheory.adamekAlgebra T.toFunctor ⟶ ⟨X, α⟩ := { f := h, h := hh.symm }
  exact congrArg Endofunctor.Algebra.Hom.f
    ((CategoryTheory.isInitialAdamekAlgebra T.toFunctor).hom_ext f _)

end OmegaCocontHigherOrderRelTransformer

end HigherOrderAndFixpoints

section GraphAndEqualityTransformers

/-- Underlying relation of the graph relation transformer `graphRelTransformer α` at `R`. -/
@[expose] def graphRelSet {k : ℕ} {F G : OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)}
    (α : F ⟶ G) (R : Fin k → BinaryRel.{u}) :
    SetRel (F.obj (fun i ↦ (R i).fst)) (G.obj (fun i ↦ (R i).snd)) :=
  { p | ∃ z : F.obj (fun i ↦ ↥(R i).rel),
      F.map (fun i ↦ (↾fun q : ↥(R i).rel ↦ q.1.1)) z = p.1 ∧
      α.app (fun i ↦ (R i).snd)
        (F.map (fun i ↦ (↾fun q : ↥(R i).rel ↦ q.1.2)) z) = p.2 }

theorem graphRelSet_def {k : ℕ} {F G : OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)}
    (α : F ⟶ G) (R : Fin k → BinaryRel.{u}) :
    graphRelSet α R =
      { p | ∃ z : F.obj (fun i ↦ ↥(R i).rel),
          F.map (fun i ↦ (↾fun q : ↥(R i).rel ↦ q.1.1)) z = p.1 ∧
          α.app (fun i ↦ (R i).snd)
            (F.map (fun i ↦ (↾fun q : ↥(R i).rel ↦ q.1.2)) z) = p.2 } := rfl

/-- Functorial action of `graphRelSet α` on morphisms `f : R ⟶ S`. -/
theorem graphRelSet_map {k : ℕ} {F G : OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)}
    (α : F ⟶ G) {R S : Fin k → BinaryRel.{u}} (f : R ⟶ S)
    {x : F.obj (fun i ↦ (R i).fst)} {y : G.obj (fun i ↦ (R i).snd)}
    (hxy : (x, y) ∈ graphRelSet α R) :
    (F.map (fun i ↦ ↾(f i).fst) x, G.map (fun i ↦ ↾(f i).snd) y) ∈ graphRelSet α S := by
  obtain ⟨z, hzx, hzy⟩ := hxy
  let fRel : (fun i ↦ ↥(R i).rel) ⟶ (fun i ↦ ↥(S i).rel) :=
    fun i ↦ ↾fun q : ↥(R i).rel ↦ ⟨((f i).fst q.1.1, (f i).snd q.1.2), (f i).map_rel q.2⟩
  refine ⟨F.map fRel z, ?_, ?_⟩
  · have hcomp : fRel ≫ (fun i ↦ (↾fun q : ↥(S i).rel ↦ q.1.1)) =
        (fun i ↦ (↾fun q : ↥(R i).rel ↦ q.1.1)) ≫ (fun i ↦ ↾(f i).fst) := rfl
    rw [← omegaCocont_map_comp_apply, hcomp, omegaCocont_map_comp_apply, hzx]
  · have hcomp : fRel ≫ (fun i ↦ (↾fun q : ↥(S i).rel ↦ q.1.2)) =
        (fun i ↦ (↾fun q : ↥(R i).rel ↦ q.1.2)) ≫ (fun i ↦ ↾(f i).snd) := rfl
    rw [← omegaCocont_map_comp_apply, hcomp, omegaCocont_map_comp_apply]
    have hnat := congr_hom (α.naturality (fun i ↦ ↾(f i).snd))
      (F.map (fun i ↦ (↾fun q : ↥(R i).rel ↦ q.1.2)) z)
    exact hnat.trans (congrArg (G.map (fun i ↦ ↾(f i).snd)) hzy)

private def relSubtypeDiagram {k : ℕ} {J : Type u} [Category.{u} J]
    (K : J ⥤ (Fin k → BinaryRel.{u})) : J ⥤ (Fin k → Type u) where
  obj j i := ↥((K.obj j) i).rel
  map u i := ↾fun q : ↥((K.obj _) i).rel ↦
    ⟨(((K.map u) i).fst q.1.1, ((K.map u) i).snd q.1.2), ((K.map u) i).map_rel q.2⟩

private def relSubtypeCocone {k : ℕ} {J : Type u} [Category.{u} J]
    {K : J ⥤ (Fin k → BinaryRel.{u})} (c : Cocone K) : Cocone (relSubtypeDiagram K) where
  pt i := ↥(c.pt i).rel
  ι :=
    { app := fun j i ↦ ↾fun q : ↥((K.obj j) i).rel ↦
        ⟨((c.ι.app j i).fst q.1.1, (c.ι.app j i).snd q.1.2), (c.ι.app j i).map_rel q.2⟩
      naturality := fun j₁ j₂ u ↦ funext fun i ↦ typeCat_hom_ext fun q ↦ by
        have hw := c.ι.naturality u
        have hwfst : (c.ι.app j₂ i).fst (((K.map u) i).fst q.1.1) = (c.ι.app j₁ i).fst q.1.1 :=
          congrFun (congrArg BinaryRel.Hom.fst (congrFun hw i)) q.1.1
        have hwsnd : (c.ι.app j₂ i).snd (((K.map u) i).snd q.1.2) = (c.ι.app j₁ i).snd q.1.2 :=
          congrFun (congrArg BinaryRel.Hom.snd (congrFun hw i)) q.1.2
        exact Subtype.ext (Prod.ext hwfst hwsnd) }

private noncomputable def isColimitRelSubtypeCocone {k : ℕ} {J : Type u} [Category.{u} J]
    [IsFiltered J] {K : J ⥤ (Fin k → BinaryRel.{u})} {c : Cocone K} (hc : IsColimit c) :
    IsColimit (relSubtypeCocone c) := by
  have hci_rel : ∀ i : Fin k, IsColimit ((Pi.eval _ i).mapCocone (relSubtypeCocone c)) := by
    intro i
    have : PreservesColimitsOfShape J (Pi.eval (fun _ : Fin k ↦ BinaryRel.{u}) i) :=
      preservesColimitsOfShape_piEval (fun _ : Fin k ↦ BinaryRel.{u}) i J
    have hci : IsColimit ((Pi.eval _ i).mapCocone c) := isColimitOfPreserves (Pi.eval _ i) hc
    have hci₁ : IsColimit (BinaryRel.pi₁.mapCocone ((Pi.eval _ i).mapCocone c)) :=
      isColimitOfPreserves BinaryRel.pi₁ hci
    have hci₂ : IsColimit (BinaryRel.pi₂.mapCocone ((Pi.eval _ i).mapCocone c)) :=
      isColimitOfPreserves BinaryRel.pi₂ hci
    refine Types.FilteredColimit.isColimitOf' _ _
      (fun (q : ↥(c.pt i).rel) ↦ by
        obtain ⟨j, a', b', ha', hb', hab'⟩ :=
          (BinaryRel.rel_of_isColimit hci q.1.1 q.1.2).mp q.2
        exact ⟨j, ⟨(a', b'), hab'⟩, Subtype.ext (Prod.ext ha'.symm hb'.symm)⟩)
      fun j (q₁ q₂ : ↥((K.obj j) i).rel) hq ↦ ?_
    have hq₁ : ((Pi.eval _ i).mapCocone c |>.ι.app j).fst q₁.1.1 =
        ((Pi.eval _ i).mapCocone c |>.ι.app j).fst q₂.1.1 :=
      congrArg (fun r : ↥(c.pt i).rel ↦ r.1.1) hq
    have hq₂ : ((Pi.eval _ i).mapCocone c |>.ι.app j).snd q₁.1.2 =
        ((Pi.eval _ i).mapCocone c |>.ι.app j).snd q₂.1.2 :=
      congrArg (fun r : ↥(c.pt i).rel ↦ r.1.2) hq
    obtain ⟨m₁, u₁, hu₁⟩ :=
      (Types.FilteredColimit.isColimit_eq_iff' hci₁ q₁.1.1 q₂.1.1).mp hq₁
    obtain ⟨m₂, u₂, hu₂⟩ :=
      (Types.FilteredColimit.isColimit_eq_iff' hci₂ q₁.1.2 q₂.1.2).mp hq₂
    let φ₁ := u₁ ≫ IsFiltered.leftToMax m₁ m₂
    let φ₂ := u₂ ≫ IsFiltered.rightToMax m₁ m₂
    let c₀ := IsFiltered.coeqHom φ₁ φ₂
    refine ⟨_, φ₁ ≫ c₀, Subtype.ext (Prod.ext ?_ ?_)⟩
    · have h1 : (((K.map u₁) i).fst q₁.1.1) = (((K.map u₁) i).fst q₂.1.1) := hu₁
      change (((K.map (φ₁ ≫ c₀)) i).fst q₁.1.1) = (((K.map (φ₁ ≫ c₀)) i).fst q₂.1.1)
      simp only [K.map_comp, Pi.comp_apply, BinaryRel.comp_fst, Function.comp_apply, φ₁, h1]
    · have h2 : (((K.map u₂) i).snd q₁.1.2) = (((K.map u₂) i).snd q₂.1.2) := hu₂
      change (((K.map (φ₁ ≫ c₀)) i).snd q₁.1.2) = (((K.map (φ₁ ≫ c₀)) i).snd q₂.1.2)
      rw [IsFiltered.coeq_condition φ₁ φ₂]
      simp only [K.map_comp, Pi.comp_apply, BinaryRel.comp_snd, Function.comp_apply, φ₂, h2]
  exact
    { desc := fun s i ↦ (hci_rel i).desc
        { pt := s.pt i, ι.app := fun j ↦ s.ι.app j i
          ι.naturality := fun _ _ u ↦ (congrFun (s.w u) i).trans (Category.comp_id _).symm }
      fac := fun s j ↦ funext fun i ↦ (hci_rel i).fac _ j
      uniq := fun s m hm ↦ funext fun i ↦
        (hci_rel i).uniq
          { pt := s.pt i, ι.app := fun j ↦ s.ι.app j i
            ι.naturality := fun _ _ u ↦ (congrFun (s.w u) i).trans (Category.comp_id _).symm }
          (m i) fun j ↦ congrFun (hm j) i }

/-- Filtered-colimit preservation for the graph relation functor of `α : F ⟶ G`. -/
theorem preservesFilteredColimitsOfSize_graphRel {k : ℕ}
    {F G : OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)} (α : F ⟶ G) :
    PreservesFilteredColimitsOfSize.{u, u}
      (RelTransformer.relFunctorOfSetRel F G (graphRelSet α) (graphRelSet_map α)) where
  preserves_filtered_colimits J _ _ := ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨by
    have hc₁ : IsColimit ((tuplePi₁.{u} k).mapCocone c) :=
      isColimitOfPreserves (tuplePi₁.{u} k) hc
    have hc₂ : IsColimit ((tuplePi₂.{u} k).mapCocone c) :=
      isColimitOfPreserves (tuplePi₂.{u} k) hc
    have hF : IsColimit (F.toFunctor.mapCocone ((tuplePi₁.{u} k).mapCocone c)) :=
      isColimitOfPreserves F.toFunctor hc₁
    have hG : IsColimit (G.toFunctor.mapCocone ((tuplePi₂.{u} k).mapCocone c)) :=
      isColimitOfPreserves G.toFunctor hc₂
    refine BinaryRel.isColimitOfForget _
      (IsColimit.ofIsoColimit hF (Cocone.ext (Iso.refl _) fun _ ↦ rfl))
      (IsColimit.ofIsoColimit hG (Cocone.ext (Iso.refl _) fun _ ↦ rfl))
      fun x y ⟨z, hzx, hzy⟩ ↦ ?_
    have hFrel : IsColimit (F.toFunctor.mapCocone (relSubtypeCocone c)) :=
      isColimitOfPreserves F.toFunctor (isColimitRelSubtypeCocone hc)
    obtain ⟨j, z', hz'⟩ := Types.jointly_surjective_of_isColimit hFrel
      (z : (F.toFunctor.mapCocone (relSubtypeCocone c)).pt)
    let z₀ : F.obj (fun i ↦ ↥((K.obj j) i).rel) := z'
    let π₁K : (fun i ↦ ↥((K.obj j) i).rel) ⟶ (fun i ↦ ((K.obj j) i).fst) :=
      fun i ↦ ↾fun q : ↥((K.obj j) i).rel ↦ q.1.1
    let π₂K : (fun i ↦ ↥((K.obj j) i).rel) ⟶ (fun i ↦ ((K.obj j) i).snd) :=
      fun i ↦ ↾fun q : ↥((K.obj j) i).rel ↦ q.1.2
    let π₁c : (fun i ↦ ↥(c.pt i).rel) ⟶ (fun i ↦ (c.pt i).fst) :=
      fun i ↦ ↾fun q : ↥(c.pt i).rel ↦ q.1.1
    let π₂c : (fun i ↦ ↥(c.pt i).rel) ⟶ (fun i ↦ (c.pt i).snd) :=
      fun i ↦ ↾fun q : ↥(c.pt i).rel ↦ q.1.2
    refine ⟨j, F.map π₁K z₀, α.app (fun i ↦ ((K.obj j) i).snd) (F.map π₂K z₀), ?_, ?_,
      ⟨z₀, rfl, rfl⟩⟩
    · have hcomm : π₁K ≫ (fun i ↦ ↾(c.ι.app j i).fst) =
          (relSubtypeCocone c).ι.app j ≫ π₁c := rfl
      have h1 : (((RelTransformer.relFunctorOfSetRel F G (graphRelSet α)
          (graphRelSet_map α)).mapCocone c).ι.app j).fst (F.map π₁K z₀) =
          F.map (π₁K ≫ (fun i ↦ ↾(c.ι.app j i).fst)) z₀ :=
        (omegaCocont_map_comp_apply F π₁K (fun i ↦ ↾(c.ι.app j i).fst) z₀).symm
      have h2 : F.map (π₁K ≫ (fun i ↦ ↾(c.ι.app j i).fst)) z₀ =
          F.map ((relSubtypeCocone c).ι.app j ≫ π₁c) z₀ :=
        congrArg (fun g ↦ F.map g z₀) hcomm
      have h3 : F.map ((relSubtypeCocone c).ι.app j ≫ π₁c) z₀ =
          F.map π₁c (F.map ((relSubtypeCocone c).ι.app j) z₀) :=
        omegaCocont_map_comp_apply F ((relSubtypeCocone c).ι.app j) π₁c z₀
      exact h1.trans (h2.trans (h3.trans ((congrArg (F.map π₁c) hz').trans hzx)))
    · have hcomm : π₂K ≫ (fun i ↦ ↾(c.ι.app j i).snd) =
          (relSubtypeCocone c).ι.app j ≫ π₂c := rfl
      have hnat := congr_hom (α.naturality (fun i ↦ ↾(c.ι.app j i).snd)) (F.map π₂K z₀)
      have h1 : (((RelTransformer.relFunctorOfSetRel F G (graphRelSet α)
          (graphRelSet_map α)).mapCocone c).ι.app j).snd
            (α.app (fun i ↦ ((K.obj j) i).snd) (F.map π₂K z₀)) =
          α.app (fun i ↦ (c.pt i).snd)
            (F.map (fun i ↦ ↾(c.ι.app j i).snd) (F.map π₂K z₀)) := hnat.symm
      have h2 : α.app (fun i ↦ (c.pt i).snd)
            (F.map (fun i ↦ ↾(c.ι.app j i).snd) (F.map π₂K z₀)) =
          α.app (fun i ↦ (c.pt i).snd)
            (F.map (π₂K ≫ (fun i ↦ ↾(c.ι.app j i).snd)) z₀) :=
        congrArg (α.app (fun i ↦ (c.pt i).snd))
          (omegaCocont_map_comp_apply F π₂K (fun i ↦ ↾(c.ι.app j i).snd) z₀).symm
      have h3 : α.app (fun i ↦ (c.pt i).snd)
            (F.map (π₂K ≫ (fun i ↦ ↾(c.ι.app j i).snd)) z₀) =
          α.app (fun i ↦ (c.pt i).snd)
            (F.map ((relSubtypeCocone c).ι.app j ≫ π₂c) z₀) :=
        congrArg (fun g ↦ α.app (fun i ↦ (c.pt i).snd) (F.map g z₀)) hcomm
      have h4 : α.app (fun i ↦ (c.pt i).snd)
            (F.map ((relSubtypeCocone c).ι.app j ≫ π₂c) z₀) =
          α.app (fun i ↦ (c.pt i).snd)
            (F.map π₂c (F.map ((relSubtypeCocone c).ι.app j) z₀)) :=
        congrArg (α.app (fun i ↦ (c.pt i).snd))
          (omegaCocont_map_comp_apply F ((relSubtypeCocone c).ι.app j) π₂c z₀)
      exact h1.trans (h2.trans (h3.trans (h4.trans
        ((congrArg (fun w ↦ α.app (fun i ↦ (c.pt i).snd) (F.map π₂c w)) hz').trans hzy))))⟩⟩⟩

/-- Graph relation transformer $\langle \alpha \rangle = (F, G, \langle \alpha \rangle^*)$
associated to a natural transformation `α : F ⟶ G` between `k`-ary $\omega$-cocontinuous type
constructors. -/
@[expose] def graphRelTransformer {k : ℕ}
    {F G : OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)} (α : F ⟶ G) :
    RelTransformer.{u} k :=
  RelTransformer.mkOfRel F G (graphRelSet α) (graphRelSet_map α)
    (preservesFilteredColimitsOfSize_graphRel α)

@[simp] theorem graphRelTransformer_fst {k : ℕ}
    {F G : OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)} (α : F ⟶ G) :
    (graphRelTransformer α).fst = F := rfl

@[simp] theorem graphRelTransformer_snd {k : ℕ}
    {F G : OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)} (α : F ⟶ G) :
    (graphRelTransformer α).snd = G := rfl

@[simp, grind =] theorem mem_graphRelTransformer_applyRel_iff {k : ℕ}
    {F G : OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)} (α : F ⟶ G)
    (R : Fin k → BinaryRel.{u}) (x : F.obj (fun i ↦ (R i).fst))
    (y : G.obj (fun i ↦ (R i).snd)) :
    (x, y) ∈ ((graphRelTransformer α).applyRel R).rel ↔
      ∃ z : F.obj (fun i ↦ ↥(R i).rel),
        F.map (fun i ↦ (↾fun q : ↥(R i).rel ↦ q.1.1)) z = x ∧
        α.app (fun i ↦ (R i).snd)
          (F.map (fun i ↦ (↾fun q : ↥(R i).rel ↦ q.1.2)) z) = y := Iff.rfl

/-- Equality relation transformer $\mathrm{Eq}_F = \langle \mathrm{id}_F \rangle$ associated to
a `k`-ary $\omega$-cocontinuous type constructor `F`. -/
@[expose] def eqRelTransformer {k : ℕ}
    (F : OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)) : RelTransformer.{u} k :=
  graphRelTransformer (𝟙 F)

@[simp] theorem eqRelTransformer_fst {k : ℕ}
    (F : OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)) :
    (eqRelTransformer F).fst = F := rfl

@[simp] theorem eqRelTransformer_snd {k : ℕ}
    (F : OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)) :
    (eqRelTransformer F).snd = F := rfl

@[simp, grind =] theorem mem_eqRelTransformer_applyRel_iff {k : ℕ}
    (F : OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u))
    (R : Fin k → BinaryRel.{u}) (x : F.obj (fun i ↦ (R i).fst))
    (y : F.obj (fun i ↦ (R i).snd)) :
    (x, y) ∈ ((eqRelTransformer F).applyRel R).rel ↔
      ∃ z : F.obj (fun i ↦ ↥(R i).rel),
        F.map (fun i ↦ (↾fun q : ↥(R i).rel ↦ q.1.1)) z = x ∧
        F.map (fun i ↦ (↾fun q : ↥(R i).rel ↦ q.1.2)) z = y := Iff.rfl

/-- Fundamental graph-preservation identity $\langle \alpha \rangle^* \langle \overline{f} \rangle =
\langle \alpha_{\overline{B}} \circ F \overline{f} \rangle$. -/
theorem graphRelTransformer_apply_graph {k : ℕ}
    {F G : OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)} (α : F ⟶ G)
    {A B : Fin k → Type u} (f : ∀ i : Fin k, A i → B i) :
    (graphRelTransformer α).applyRel (fun i ↦ BinaryRel.graphRel (f i)) =
      BinaryRel.graphRel (fun x : F.obj A ↦ α.app B (F.map (fun i ↦ ↾(f i)) x)) := by
  ext
  · rfl
  · rfl
  · refine heq_of_eq (Set.ext fun ⟨(x : F.obj A), (y : G.obj B)⟩ ↦ ?_)
    change (∃ z : F.obj (fun i ↦ ↥(BinaryRel.graphRel (f i)).rel),
        F.map (fun i ↦ (↾fun q : ↥(BinaryRel.graphRel (f i)).rel ↦ q.1.1)) z = x ∧
        α.app B (F.map (fun i ↦ (↾fun q : ↥(BinaryRel.graphRel (f i)).rel ↦ q.1.2)) z) = y) ↔
      α.app B (F.map (fun i ↦ ↾(f i)) x) = y
    refine ⟨fun ⟨z, hzx, hzy⟩ ↦ ?_, fun hxy ↦ ?_⟩
    · let p₁ : (fun i ↦ ↥(BinaryRel.graphRel (f i)).rel) ⟶ A :=
        fun i ↦ ↾fun q : ↥(BinaryRel.graphRel (f i)).rel ↦ q.1.1
      let p₂ : (fun i ↦ ↥(BinaryRel.graphRel (f i)).rel) ⟶ B :=
        fun i ↦ ↾fun q : ↥(BinaryRel.graphRel (f i)).rel ↦ q.1.2
      let ff : A ⟶ B := fun i ↦ ↾(f i)
      have hproj : p₁ ≫ ff = p₂ :=
        funext fun i ↦ typeCat_hom_ext fun q ↦ q.2
      have hp1 : F.map p₁ z = x := hzx
      rw [← hzy]
      change α.app B (F.map ff x) = α.app B (F.map p₂ z)
      rw [← hproj, omegaCocont_map_comp_apply, hp1]
    · let diag : A ⟶ (fun i ↦ ↥(BinaryRel.graphRel (f i)).rel) :=
        fun i ↦ ↾fun a : A i ↦ ⟨(a, f i a), rfl⟩
      refine ⟨F.map diag x, ?_, ?_⟩
      · have h1 : diag ≫ (fun i ↦ (↾fun q : ↥(BinaryRel.graphRel (f i)).rel ↦ q.1.1)) = 𝟙 A := rfl
        rw [← omegaCocont_map_comp_apply, h1]
        exact omegaCocont_map_id_apply F A x
      · have h2 : diag ≫ (fun i ↦ (↾fun q : ↥(BinaryRel.graphRel (f i)).rel ↦ q.1.2)) =
            (fun i ↦ ↾(f i)) := rfl
        rw [← omegaCocont_map_comp_apply, h2]
        exact hxy

/-- Naturality variant $\langle \alpha \rangle^* \langle \overline{f} \rangle =
\langle G \overline{f} \circ \alpha_{\overline{A}} \rangle$. -/
theorem graphRelTransformer_apply_graph_nat {k : ℕ}
    {F G : OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)} (α : F ⟶ G)
    {A B : Fin k → Type u} (f : ∀ i : Fin k, A i → B i) :
    (graphRelTransformer α).applyRel (fun i ↦ BinaryRel.graphRel (f i)) =
      BinaryRel.graphRel (fun x : F.obj A ↦ G.map (fun i ↦ ↾(f i)) (α.app A x)) := by
  rw [graphRelTransformer_apply_graph]
  congr 1
  funext x
  exact congr_hom (α.naturality (fun i ↦ ↾(f i))) x

/-- Graph preservation by equality relation transformers:
$\mathrm{Eq}_F^* \langle \overline{f} \rangle = \langle F \overline{f} \rangle$. -/
theorem eqRelTransformer_apply_graph {k : ℕ}
    (F : OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u))
    {A B : Fin k → Type u} (f : ∀ i : Fin k, A i → B i) :
    (eqRelTransformer F).applyRel (fun i ↦ BinaryRel.graphRel (f i)) =
      BinaryRel.graphRel (fun x : F.obj A ↦ F.map (fun i ↦ ↾(f i)) x) :=
  graphRelTransformer_apply_graph (𝟙 F) f

/-- Identity extension (equality preservation) $\mathrm{Eq}_F^* \overline{\mathrm{Eq}_A} =
\mathrm{Eq}_{F \overline{A}}$. -/
theorem eqRelTransformer_apply_eq {k : ℕ}
    (F : OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)) (A : Fin k → Type u) :
    (eqRelTransformer F).applyRel (fun i ↦ BinaryRel.eqRel (A i)) =
      BinaryRel.eqRel (F.obj A) := by
  have hgraph : (fun i ↦ BinaryRel.eqRel (A i)) =
      (fun i ↦ BinaryRel.graphRel (_root_.id : A i → A i)) := rfl
  rw [hgraph, eqRelTransformer_apply_graph]
  have hid : (fun x : F.obj A ↦ F.map (fun i ↦ ↾(_root_.id : A i → A i)) x) = _root_.id :=
    funext fun x ↦ omegaCocont_map_id_apply F A x
  rw [hid]
  rfl

/-- Relational parametricity consequence: any morphism `δ : eqRelTransformer F ⟶ eqRelTransformer G`
has equal left and right natural transformation components `δ.fst = δ.snd`. -/
theorem relTransformer_hom_eq_of_eqRel {k : ℕ}
    {F G : OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)}
    (δ : eqRelTransformer F ⟶ eqRelTransformer G) :
    δ.fst = δ.snd := by
  ext A : 2
  refine congrArg ConcreteCategory.hom (typeCat_hom_ext fun (x : F.obj A) ↦ ?_)
  have hmem : (x, x) ∈
      ((eqRelTransformer F).applyRel (fun i ↦ BinaryRel.eqRel (A i))).rel := by
    let diag : A ⟶ (fun i ↦ ↥(BinaryRel.eqRel (A i)).rel) :=
      fun i ↦ ↾fun a : A i ↦ ⟨(a, a), rfl⟩
    refine ⟨F.map diag x, ?_, ?_⟩
    · have h1 : diag ≫ (fun i ↦ (↾fun q : ↥(BinaryRel.eqRel (A i)).rel ↦ q.1.1)) = 𝟙 A := rfl
      rw [← omegaCocont_map_comp_apply, h1]
      exact omegaCocont_map_id_apply F A x
    · have h2 : diag ≫ (fun i ↦ (↾fun q : ↥(BinaryRel.eqRel (A i)).rel ↦ q.1.2)) = 𝟙 A := rfl
      rw [← omegaCocont_map_comp_apply, h2]
      exact omegaCocont_map_id_apply F A x
  have hmap := δ.map_rel (fun i ↦ BinaryRel.eqRel (A i)) x x hmem
  obtain ⟨z, hzx, hzy⟩ := hmap
  dsimp only at hzx hzy
  let p₁ : (fun i ↦ ↥(BinaryRel.eqRel (A i)).rel) ⟶ A :=
    fun i ↦ ↾fun q : ↥(BinaryRel.eqRel (A i)).rel ↦ q.1.1
  let p₂ : (fun i ↦ ↥(BinaryRel.eqRel (A i)).rel) ⟶ A :=
    fun i ↦ ↾fun q : ↥(BinaryRel.eqRel (A i)).rel ↦ q.1.2
  have hzx' : G.map p₁ z = δ.fst.app A x :=
    eq_of_heq ((heq_of_eq hzx).trans (cast_heq _ _))
  have hzy' : G.map p₂ z = δ.snd.app A x := by
    change NatTrans.app (𝟙 G : G ⟶ G) (fun i ↦ (BinaryRel.eqRel (A i)).snd) (G.map p₂ z) =
      δ.snd.app A x
    exact eq_of_heq ((heq_of_eq hzy).trans (cast_heq _ _))
  have hproj : p₁ = p₂ := funext fun i ↦ typeCat_hom_ext fun q ↦ q.2
  exact hzx'.symm.trans ((congrArg (fun f ↦ ConcreteCategory.hom (G.map f) z) hproj).trans hzy')

end GraphAndEqualityTransformers

section Witnesses

open PaperLib.CategoryTheory (powersetFunctor)

namespace RelTransformer

/-- Positive witness: `RelTransformer.{u} k` is nontrivial (`initial ≠ terminal`) for every `k`. -/
instance instNontrivial (k : ℕ) : Nontrivial (RelTransformer.{u} k) :=
  ⟨⟨initial.{u} k, terminal.{u} k, fun h ↦ by
    have hfst : PUnit.{u + 1} = PEmpty.{u + 1} :=
      congrArg (fun F : RelTransformer.{u} k ↦ F.fst.obj (fun _ ↦ PUnit.{u + 1})) h.symm
    exact PEmpty.elim (hfst ▸ PUnit.unit)⟩⟩

/-- Positive witness: for `0 < k`, `RelTransformer.proj k ⟨0, hk⟩` separates `initial` from
`terminal`. -/
theorem exists_nonconstant (k : ℕ) (hk : 0 < k) :
    ∃ F : RelTransformer.{u} k,
      (F.applyRel (fun _ ↦ BinaryRel.initial.{u})).fst ≠
        (F.applyRel (fun _ ↦ BinaryRel.terminal.{u})).fst := by
  refine ⟨proj.{u} k ⟨0, hk⟩, fun h ↦ ?_⟩
  change PEmpty.{u + 1} = PUnit.{u + 1} at h
  exact PEmpty.elim (h.symm ▸ PUnit.unit)

/-- Negative witness: the covariant powerset functor cannot underlie the `.fst` component of any
unary relation transformer `F : RelTransformer.{u} 1`. -/
theorem not_exists_fst_eq_powerset :
    ¬ ∃ F : RelTransformer.{u} 1,
      F.fst.toFunctor =
        { obj := fun X : Fin 1 → Type u ↦ powersetFunctor.{u}.obj (X 0)
          map := fun f ↦ powersetFunctor.{u}.map (f 0)
          map_id := fun _ ↦ powersetFunctor.{u}.map_id _
          map_comp := fun f g ↦ powersetFunctor.{u}.map_comp (f 0) (g 0) } := by
  rintro ⟨F, hF⟩
  let emb : Type u ⥤ (Fin 1 → Type u) :=
    { obj := fun X _ ↦ X
      map := fun f _ ↦ f }
  let adj : emb ⊣ Pi.eval (fun _ : Fin 1 ↦ Type u) 0 := Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        ⟨fun f ↦ f 0, fun g i ↦ Subsingleton.elim (0 : Fin 1) i ▸ g,
         fun f ↦ funext fun i ↦ by
           obtain rfl : i = 0 := Subsingleton.elim i 0
           rfl,
         fun _ ↦ rfl⟩
      homEquiv_naturality_left_symm := fun f g ↦ funext fun i ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }
  have : PreservesColimitsOfSize.{u, u} emb := Adjunction.leftAdjoint_preservesColimits adj
  have hcomp : PreservesFilteredColimitsOfSize.{u, u} (emb ⋙ F.fst.toFunctor) :=
    inferInstance
  have heq : emb ⋙ F.fst.toFunctor = powersetFunctor.{u} := by
    rw [hF]; rfl
  exact not_preservesFilteredColimitsOfSize_powersetFunctor.{u} (heq ▸ hcomp)

end RelTransformer

namespace HigherOrderRelTransformer

/-- Positive witness: for every `k : ℕ`, there exists an $\omega$-cocontinuous higher-order
relation transformer admitting a non-empty fixpoint isomorphism `T.obj T.mu ≅ T.mu`. -/
theorem exists_omegaCocont_with_fixpoint (k : ℕ) :
    ∃ T : OmegaCocontHigherOrderRelTransformer.{u} k, Nonempty (T.obj T.mu ≅ T.mu) :=
  ⟨OmegaCocontHigherOrderRelTransformer.id k, ⟨(OmegaCocontHigherOrderRelTransformer.id k).muIso⟩⟩

end HigherOrderRelTransformer

end Witnesses

end CategoryTheory
