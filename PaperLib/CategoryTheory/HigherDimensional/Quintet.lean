module

public import PaperLib.CategoryTheory.HigherDimensional.DoubleCategory
public import PaperLib.CategoryTheory.HigherDimensional.StructuredCospan
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Quintet Double Categories, Pseudo Double Functors, Conjoints, Companions, and Tabulators
Develops: (1) `LaxQuintetDouble` (`K^□_lax`) and `OplaxQuintetDouble` (`K^□_oplax`) for a strict
bicategory `K`, with `TransposeDouble (LaxQuintetDouble K) ≅ OplaxQuintetDouble K`;
(2) `PseudoDoubleFunctor` between strict double categories, with `ofStrict`, `id`, `comp`,
`transpose`, `horOp`, `toHorPseudofunctor`, and `toVerPseudofunctor`;
(3) `DoubleConjoint`, `DoubleCompanion`, horizontal opposite duality, preservation under
`PseudoDoubleFunctor`, and `mapHorOpConjointToCompanion`;
(4) `VerticalTabulatorCone` and `IsVerticalTabulator` (Paré 2011, Definition 3.21) with `lift`,
`liftSq`, and `uniqueIso`.
-/

public section

namespace CategoryTheory
open Bicategory StrictDoubleCategory
universe w w' w'' v v₁ v₁' v₁'' v₂ v₂' v₂'' u u' u''
/-! ### 1. Lax and Oplax Quintet Double Categories -/
/-- Object wrapper for the lax quintet strict double category `LaxQuintetDouble K` (`K^□_lax`) of a
strict bicategory `K`, with `Sq f u v g := (f ≫ v ⟶ u ≫ g)`. -/
@[ext] structure LaxQuintetDouble (K : Type u) where
  /-- Wrap an object of `K` as an object of `LaxQuintetDouble K`. -/ of ::
  /-- Underlying object in `K`. -/ as : K
namespace LaxQuintetDouble
@[simp] lemma of_as {K : Type u} (a : LaxQuintetDouble K) : of a.as = a := rfl
section StrictHelpers
variable {K : Type u} [Bicategory.{w, v} K]
private lemma strict_wL_eq {a b c : K} (f : a ⟶ b) {g h : b ⟶ c} (η : g = h) :
    f ◁ eqToHom η = eqToHom (congrArg (f ≫ ·) η) := by subst η; simp
private lemma strict_eq_wR {a b c : K} {f g : a ⟶ b} (η : f = g) (h : b ⟶ c) :
    eqToHom η ▷ h = eqToHom (congrArg (· ≫ h) η) := by subst η; simp
section
variable [Bicategory.Strict K]
open Bicategory.Strict
private lemma strict_id_wL {a b : K} {f g : a ⟶ b} (α : f ⟶ g) : 𝟙 a ◁ α = eqToHom (id_comp f) ≫
    α ≫ eqToHom (id_comp g).symm := by
  rw [id_whiskerLeft, leftUnitor_eqToIso, leftUnitor_eqToIso]; rfl
private lemma strict_wR_id {a b : K} {f g : a ⟶ b} (α : f ⟶ g) : α ▷ 𝟙 b = eqToHom (comp_id f) ≫
    α ≫ eqToHom (comp_id g).symm := by
  rw [whiskerRight_id, rightUnitor_eqToIso, rightUnitor_eqToIso]; rfl
private lemma strict_c_wL {a b c d : K} (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d} (α : h ⟶ h') :
    (f ≫ g) ◁ α = eqToHom (assoc f g h) ≫ (f ◁ g ◁ α) ≫ eqToHom (assoc f g h').symm := by
  rw [comp_whiskerLeft, associator_eqToIso, associator_eqToIso]; rfl
private lemma strict_wR_c {a b c d : K} {f f' : a ⟶ b} (α : f ⟶ f') (g : b ⟶ c) (h : c ⟶ d) :
    α ▷ (g ≫ h) = eqToHom (assoc f g h).symm ≫ ((α ▷ g) ▷ h) ≫ eqToHom (assoc f' g h) := by
  rw [whiskerRight_comp, associator_eqToIso, associator_eqToIso]; rfl
private lemma strict_w_a {a b c d : K} (f : a ⟶ b) {g g' : b ⟶ c} (α : g ⟶ g') (h : c ⟶ d) :
    (f ◁ α) ▷ h = eqToHom (assoc f g h) ≫ (f ◁ (α ▷ h)) ≫ eqToHom (assoc f g' h).symm := by
  rw [whisker_assoc, associator_eqToIso, associator_eqToIso]; rfl
end
end StrictHelpers
section StrictBicategory
variable {K : Type u} [Bicategory.{w, v} K] [Bicategory.Strict K]
/-- Vertical category structure on `LaxQuintetDouble K` inherited from `K`. -/
@[instance_reducible] instance instCategory : Category.{v} (LaxQuintetDouble K) where
  Hom a b := a.as ⟶ b.as; id a := 𝟙 a.as; comp u v := u ≫ v
  id_comp := Bicategory.Strict.id_comp; comp_id := Bicategory.Strict.comp_id
  assoc := Bicategory.Strict.assoc
/-- View a 1-morphism `f : a ⟶ b` in `K` as a vertical morphism `of a ⟶ of b`. -/
abbrev ofHom {a b : K} (f : a ⟶ b) : of a ⟶ of b := f
/-- Underlying 1-morphism in `K` of a vertical morphism in `LaxQuintetDouble K`. -/
abbrev toHom {a b : LaxQuintetDouble K} (f : a ⟶ b) : a.as ⟶ b.as := f
lemma toHom_id (a : LaxQuintetDouble K) : toHom (𝟙 a) = 𝟙 a.as := rfl
lemma toHom_comp {a b c : LaxQuintetDouble K} (f : a ⟶ b) (g : b ⟶ c) :
    toHom (f ≫ g) = toHom f ≫ toHom g := rfl
lemma ofHom_id (a : K) : ofHom (𝟙 a) = 𝟙 (of a) := rfl
lemma ofHom_comp {a b c : K} (f : a ⟶ b) (g : b ⟶ c) :
    ofHom (f ≫ g) = ofHom f ≫ ofHom g := rfl
section
open Bicategory.Strict
/-- Strict double category structure on `LaxQuintetDouble K` (`K^□_lax`). -/
instance instStrictDoubleCategory : StrictDoubleCategory.{w, v, v} (LaxQuintetDouble K) where
  Pro a b := a.as ⟶ b.as; hId a := 𝟙 a.as; hComp f g := f ≫ g
  hId_hComp := id_comp; hComp_hId := comp_id; hComp_assoc := assoc; Sq f u v g := f ≫ v ⟶ u ≫ g
  vIdSq f := eqToHom ((comp_id f).trans (id_comp f).symm)
  vCompSq {a b a' b' a'' b'' f f' f'' u v u' v'} α β := eqToHom (assoc f v v').symm ≫
    (α ▷ v') ≫ eqToHom (assoc u f' v') ≫ (u ◁ β) ≫ eqToHom (assoc u u' f'').symm
  vIdSq_vCompSq {a b a' b' f f' u v} α := (conj_eqToHom_iff_heq _ α (congrArg (f ≫ ·)
    (id_comp v)) (congrArg (· ≫ f') (id_comp u))).mp (by
      change eqToHom _ ≫ eqToHom _ ▷ v ≫ eqToHom _ ≫ 𝟙 a.as ◁ α ≫ eqToHom _ = _
      simp only [strict_eq_wR, strict_id_wL, Category.assoc, eqToHom_trans_assoc, eqToHom_trans])
  vCompSq_vIdSq {a b a' b' f f' u v} α := (conj_eqToHom_iff_heq _ α (congrArg (f ≫ ·)
    (comp_id v)) (congrArg (· ≫ f') (comp_id u))).mp (by
      change eqToHom _ ≫ α ▷ 𝟙 b'.as ≫ eqToHom _ ≫ u ◁ eqToHom _ ≫ eqToHom _ = _
      simp only [strict_wL_eq, strict_wR_id, Category.assoc, eqToHom_trans_assoc, eqToHom_trans])
  vCompSq_assoc {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ f₀ f₁ f₂ f₃ u₀ v₀ u₁ v₁ u₂ v₂} α β γ := by
    refine (conj_eqToHom_iff_heq _ _ (congrArg (f₀ ≫ ·) (assoc v₀ v₁ v₂))
      (congrArg (· ≫ f₃) (assoc u₀ u₁ u₂))).mp ?_
    change eqToHom _ ≫ (eqToHom _ ≫ α ▷ v₁ ≫ eqToHom _ ≫ u₀ ◁ β ≫ eqToHom _) ▷ v₂ ≫
        eqToHom _ ≫ (u₀ ≫ u₁) ◁ γ ≫ eqToHom _ = eqToHom _ ≫ (eqToHom _ ≫ α ▷ (v₁ ≫ v₂) ≫
        eqToHom _ ≫ u₀ ◁ (eqToHom _ ≫ β ▷ v₂ ≫ eqToHom _ ≫ u₁ ◁ γ ≫ eqToHom _) ≫
        eqToHom _) ≫ eqToHom _
    simp only [comp_whiskerRight, whiskerLeft_comp, strict_eq_wR, strict_wL_eq, strict_w_a,
      strict_wR_c, strict_c_wL, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  hIdSq u := eqToHom ((id_comp u).trans (comp_id u).symm); hIdSq_id _ := rfl
  hIdSq_comp _ _ := by simp only [strict_eq_wR, strict_wL_eq, eqToHom_trans]
  hCompSq {a b c a' b' c' f g f' g' u v w} α γ := eqToHom (assoc f g w) ≫ (f ◁ γ) ≫
    eqToHom (assoc f v g').symm ≫ (α ▷ g') ≫ eqToHom (assoc u f' g')
  hIdSq_hCompSq {a b a' b' f f' u v} α := (conj_eqToHom_iff_heq _ α (congrArg (· ≫ v)
    (id_comp f)) (congrArg (u ≫ ·) (id_comp f'))).mp (by
      simp only [strict_id_wL, strict_eq_wR, Category.assoc, eqToHom_trans_assoc, eqToHom_trans])
  hCompSq_hIdSq {a b a' b' f f' u v} α := (conj_eqToHom_iff_heq _ α (congrArg (· ≫ v)
    (comp_id f)) (congrArg (u ≫ ·) (comp_id f'))).mp (by
      simp only [strict_wL_eq, strict_wR_id, Category.assoc, eqToHom_trans_assoc, eqToHom_trans])
  hCompSq_assoc {a b c d a' b' c' d' f g h f' g' h' u v x y} α β γ := (conj_eqToHom_iff_heq _ _
    (congrArg (· ≫ y) (assoc f g h)) (congrArg (u ≫ ·) (assoc f' g' h'))).mp (by
      simp only [whiskerLeft_comp, comp_whiskerRight, strict_wL_eq, strict_eq_wR, strict_w_a,
        strict_c_wL, strict_wR_c, Category.assoc, eqToHom_trans_assoc, eqToHom_trans])
  hCompSq_vIdSq _ _ := by simp only [strict_wL_eq, strict_eq_wR, eqToHom_trans]
  interchange {a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ f₀ f₁ f₂ g₀ g₁ g₂ u₁ v₁ w₁ u₂ v₂ w₂} α₁ α₂ γ₁ γ₂ := by
    have hex := congrArg (fun m ↦ eqToHom (assoc f₀ g₀ (w₁ ≫ w₂)) ≫ (f₀ ◁ eqToHom (assoc g₀ w₁
      w₂).symm) ≫ (f₀ ◁ (γ₁ ▷ w₂)) ≫ eqToHom (assoc f₀ (v₁ ≫ g₁) w₂).symm ≫ (eqToHom (assoc f₀
      v₁ g₁).symm ▷ w₂) ≫ eqToHom (assoc (f₀ ≫ v₁) g₁ w₂) ≫ m ≫ eqToHom (assoc (u₁ ≫ f₁) v₂
      g₂).symm ≫ (eqToHom (assoc u₁ f₁ v₂) ▷ g₂) ≫ eqToHom (assoc u₁ (f₁ ≫ v₂) g₂) ≫ (u₁ ◁ (α₂
      ▷ g₂)) ≫ eqToHom (assoc u₁ (u₂ ≫ f₂) g₂).symm ≫ (eqToHom (assoc u₁ u₂ f₂).symm ▷ g₂) ≫
      eqToHom (assoc (u₁ ≫ u₂) f₂ g₂)) (whisker_exchange α₁ γ₂)
    simp only [strict_c_wL, strict_wR_c, whiskerLeft_comp, comp_whiskerRight, strict_wL_eq,
      strict_eq_wR, strict_w_a, Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at hex ⊢
    exact hex
end
end StrictBicategory
end LaxQuintetDouble
/-- Object wrapper for the oplax quintet strict double category `OplaxQuintetDouble K`
(`K^□_oplax`) of a strict bicategory `K`, with squares `Sq f u v g := (u ≫ g ⟶ f ≫ v)`. -/
@[ext] structure OplaxQuintetDouble (K : Type u) where
  /-- Wrap an object of `K` as an object of `OplaxQuintetDouble K`. -/ of ::
  /-- Underlying object in `K`. -/ as : K
namespace OplaxQuintetDouble
@[simp] lemma of_as {K : Type u} (a : OplaxQuintetDouble K) : of a.as = a := rfl
section StrictBicategory
variable {K : Type u} [Bicategory.{w, v} K] [Bicategory.Strict K]
/-- Vertical category structure on `OplaxQuintetDouble K` inherited from `K`. -/
@[instance_reducible] instance instCategory : Category.{v} (OplaxQuintetDouble K) where
  Hom a b := a.as ⟶ b.as; id a := 𝟙 a.as; comp u v := u ≫ v
  id_comp := Bicategory.Strict.id_comp; comp_id := Bicategory.Strict.comp_id
  assoc := Bicategory.Strict.assoc
/-- View a 1-morphism `f : a ⟶ b` in `K` as a vertical morphism `of a ⟶ of b`. -/
abbrev ofHom {a b : K} (f : a ⟶ b) : of a ⟶ of b := f
/-- Underlying 1-morphism in `K` of a vertical morphism in `OplaxQuintetDouble K`. -/
abbrev toHom {a b : OplaxQuintetDouble K} (f : a ⟶ b) : a.as ⟶ b.as := f
lemma toHom_id (a : OplaxQuintetDouble K) : toHom (𝟙 a) = 𝟙 a.as := rfl
lemma toHom_comp {a b c : OplaxQuintetDouble K} (f : a ⟶ b) (g : b ⟶ c) :
    toHom (f ≫ g) = toHom f ≫ toHom g := rfl
lemma ofHom_id (a : K) : ofHom (𝟙 a) = 𝟙 (of a) := rfl
lemma ofHom_comp {a b c : K} (f : a ⟶ b) (g : b ⟶ c) :
    ofHom (f ≫ g) = ofHom f ≫ ofHom g := rfl
/-- Strict double category structure on `OplaxQuintetDouble K` (`K^□_oplax`), inherited from
`TransposeDouble (LaxQuintetDouble K)`. -/
instance instStrictDoubleCategory : StrictDoubleCategory.{w, v, v} (OplaxQuintetDouble K) where
  Pro a b := a.as ⟶ b.as; hId a := 𝟙 a.as; hComp f g := f ≫ g
  hId_hComp := Bicategory.Strict.id_comp; hComp_hId := Bicategory.Strict.comp_id
  hComp_assoc := Bicategory.Strict.assoc; Sq f u v g := u ≫ g ⟶ f ≫ v
  vIdSq {a b} f := @vIdSq (TransposeDouble (LaxQuintetDouble K)) _ ⟨⟨a.as⟩⟩ ⟨⟨b.as⟩⟩ f
  vCompSq {a b a' b' a'' b'' f f' f'' u v u' v'} α β := @vCompSq (TransposeDouble
    (LaxQuintetDouble K)) _ ⟨⟨a.as⟩⟩ ⟨⟨b.as⟩⟩ ⟨⟨a'.as⟩⟩ ⟨⟨b'.as⟩⟩ ⟨⟨a''.as⟩⟩ ⟨⟨b''.as⟩⟩ f f' f''
    u v u' v' α β
  vIdSq_vCompSq {a b a' b' f f' u v} α := @vIdSq_vCompSq (TransposeDouble (LaxQuintetDouble K))
    _ ⟨⟨a.as⟩⟩ ⟨⟨b.as⟩⟩ ⟨⟨a'.as⟩⟩ ⟨⟨b'.as⟩⟩ f f' u v α
  vCompSq_vIdSq {a b a' b' f f' u v} α := @vCompSq_vIdSq (TransposeDouble (LaxQuintetDouble K))
    _ ⟨⟨a.as⟩⟩ ⟨⟨b.as⟩⟩ ⟨⟨a'.as⟩⟩ ⟨⟨b'.as⟩⟩ f f' u v α
  vCompSq_assoc {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ f₀ f₁ f₂ f₃ u₀ v₀ u₁ v₁ u₂ v₂} α β γ := @vCompSq_assoc
    (TransposeDouble (LaxQuintetDouble K)) _ ⟨⟨a₀.as⟩⟩ ⟨⟨b₀.as⟩⟩ ⟨⟨a₁.as⟩⟩ ⟨⟨b₁.as⟩⟩ ⟨⟨a₂.as⟩⟩
    ⟨⟨b₂.as⟩⟩ ⟨⟨a₃.as⟩⟩ ⟨⟨b₃.as⟩⟩ f₀ f₁ f₂ f₃ u₀ v₀ u₁ v₁ u₂ v₂ α β γ
  hIdSq {a a'} u := @hIdSq (TransposeDouble (LaxQuintetDouble K)) _ ⟨⟨a.as⟩⟩ ⟨⟨a'.as⟩⟩ u
  hIdSq_id a := hIdSq_id (D := TransposeDouble (LaxQuintetDouble K)) ⟨⟨a.as⟩⟩
  hIdSq_comp {a a' a''} u u' := @hIdSq_comp (TransposeDouble (LaxQuintetDouble K)) _ ⟨⟨a.as⟩⟩
    ⟨⟨a'.as⟩⟩ ⟨⟨a''.as⟩⟩ u u'
  hCompSq {a b c a' b' c' f g f' g' u v w} α γ := @hCompSq (TransposeDouble (LaxQuintetDouble K))
    _ ⟨⟨a.as⟩⟩ ⟨⟨b.as⟩⟩ ⟨⟨c.as⟩⟩ ⟨⟨a'.as⟩⟩ ⟨⟨b'.as⟩⟩ ⟨⟨c'.as⟩⟩ f g f' g' u v w α γ
  hIdSq_hCompSq {a b a' b' f f' u v} α := @hIdSq_hCompSq (TransposeDouble (LaxQuintetDouble K))
    _ ⟨⟨a.as⟩⟩ ⟨⟨b.as⟩⟩ ⟨⟨a'.as⟩⟩ ⟨⟨b'.as⟩⟩ f f' u v α
  hCompSq_hIdSq {a b a' b' f f' u v} α := @hCompSq_hIdSq (TransposeDouble (LaxQuintetDouble K))
    _ ⟨⟨a.as⟩⟩ ⟨⟨b.as⟩⟩ ⟨⟨a'.as⟩⟩ ⟨⟨b'.as⟩⟩ f f' u v α
  hCompSq_assoc {a b c d a' b' c' d' f g h f' g' h' u v x y} α β γ := @hCompSq_assoc
    (TransposeDouble (LaxQuintetDouble K)) _ ⟨⟨a.as⟩⟩ ⟨⟨b.as⟩⟩ ⟨⟨c.as⟩⟩ ⟨⟨d.as⟩⟩ ⟨⟨a'.as⟩⟩
    ⟨⟨b'.as⟩⟩ ⟨⟨c'.as⟩⟩ ⟨⟨d'.as⟩⟩ f g h f' g' h' u v x y α β γ
  hCompSq_vIdSq {a b c} f g := @hCompSq_vIdSq (TransposeDouble (LaxQuintetDouble K)) _ ⟨⟨a.as⟩⟩
    ⟨⟨b.as⟩⟩ ⟨⟨c.as⟩⟩ f g
  interchange {a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ f₀ f₁ f₂ g₀ g₁ g₂ u₁ v₁ w₁ u₂ v₂ w₂} α₁ α₂ γ₁ γ₂ :=
    @interchange (TransposeDouble (LaxQuintetDouble K)) _ ⟨⟨a₀.as⟩⟩ ⟨⟨b₀.as⟩⟩ ⟨⟨c₀.as⟩⟩ ⟨⟨a₁.as⟩⟩
      ⟨⟨b₁.as⟩⟩ ⟨⟨c₁.as⟩⟩ ⟨⟨a₂.as⟩⟩ ⟨⟨b₂.as⟩⟩ ⟨⟨c₂.as⟩⟩ f₀ f₁ f₂ g₀ g₁ g₂ u₁ v₁ w₁ u₂ v₂ w₂ α₁ α₂
      γ₁ γ₂
end StrictBicategory
end OplaxQuintetDouble
namespace LaxQuintetDouble
section TransposeIso
variable (K : Type u) [Bicategory.{w, v} K] [Bicategory.Strict K]
/-- Forward strict double functor `TransposeDouble (LaxQuintetDouble K) → OplaxQuintetDouble K`. -/
@[expose] def transposeIsoOplaxTo :
    StrictDoubleFunctor (TransposeDouble (LaxQuintetDouble K)) (OplaxQuintetDouble K) where
  obj a := OplaxQuintetDouble.of a.as.as; map f := f; map_id _ := rfl; map_comp _ _ := rfl
  mapPro u := u; mapPro_hId _ := rfl; mapPro_hComp _ _ := rfl; mapSq α := α; mapSq_vIdSq _ :=
    HEq.rfl; mapSq_vCompSq _ _ := HEq.rfl; mapSq_hIdSq _ := HEq.rfl; mapSq_hCompSq _ _ := HEq.rfl
/-- Inverse strict double functor `OplaxQuintetDouble K → TransposeDouble (LaxQuintetDouble K)`. -/
@[expose] def transposeIsoOplaxFrom :
    StrictDoubleFunctor (OplaxQuintetDouble K) (TransposeDouble (LaxQuintetDouble K)) where
  obj a := TransposeDouble.mk (LaxQuintetDouble.of a.as); map f := f; map_id _ := rfl
  map_comp _ _ := rfl; mapPro u := u; mapPro_hId _ := rfl; mapPro_hComp _ _ := rfl; mapSq α := α
  mapSq_vIdSq _ := HEq.rfl; mapSq_vCompSq _ _ := HEq.rfl; mapSq_hIdSq _ := HEq.rfl
  mapSq_hCompSq _ _ := HEq.rfl
@[simp] lemma transposeIsoOplaxTo_comp_from : (transposeIsoOplaxTo K).comp
    (transposeIsoOplaxFrom K) = StrictDoubleFunctor.id (TransposeDouble (LaxQuintetDouble K)) :=
  rfl
@[simp] lemma transposeIsoOplaxFrom_comp_to : (transposeIsoOplaxFrom K).comp
    (transposeIsoOplaxTo K) = StrictDoubleFunctor.id (OplaxQuintetDouble K) := rfl
end TransposeIso
end LaxQuintetDouble
/-! ### 2. Pseudo Double Functors -/
/-- A pseudo double functor `F : PseudoDoubleFunctor D E` between strict double categories, weak
in both vertical (`verIdIso`, `verCompIso`) and horizontal (`proIdIso`, `proCompIso`) directions. -/
structure PseudoDoubleFunctor (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D]
    (E : Type u') [StrictDoubleCategory.{w', v₁', v₂'} E] where
  /-- Action on objects. -/ obj : D → E
  /-- Action on vertical morphisms. -/ mapVer {a b : D} : (a ⟶ b) → (obj a ⟶ obj b)
  /-- Action on horizontal proarrows. -/ mapPro {a b : D} : Pro a b → Pro (obj a) (obj b)
  /-- Action on squares. -/ mapSq {a b a' b' : D} {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'}
    {M' : Pro a' b'} : Sq M u v M' → Sq (mapPro M) (mapVer u) (mapVer v) (mapPro M')
  /-- Globular vertical 2-iso `mapVer (𝟙 a) ≅ 𝟙 (obj a)`. -/
  verIdIso (a : D) : VerBicat.ofHom (mapVer (𝟙 a)) ≅ 𝟙 (VerBicat.mk (obj a))
  /-- Globular vertical 2-iso `mapVer (u ≫ v) ≅ mapVer u ≫ mapVer v`. -/
  verCompIso {a b c : D} (u : a ⟶ b) (v : b ⟶ c) :
    VerBicat.ofHom (mapVer (u ≫ v)) ≅ VerBicat.ofHom (mapVer u) ≫ VerBicat.ofHom (mapVer v)
  /-- Globular horizontal 2-iso `mapPro (hId a) ≅ hId (obj a)`. -/
  proIdIso (a : D) : HorBicat.ofPro (mapPro (hId a)) ≅ 𝟙 (HorBicat.mk (obj a))
  /-- Globular horizontal 2-iso `mapPro (hComp M N) ≅ hComp (mapPro M) (mapPro N)`. -/
  proCompIso {a b c : D} (M : Pro a b) (N : Pro b c) :
    HorBicat.ofPro (mapPro (hComp M N)) ≅ HorBicat.ofPro (mapPro M) ≫ HorBicat.ofPro (mapPro N)
  /-- Left unitor coherence for `verCompIso`. -/
  verComp_id_left {a b : D} (u : a ⟶ b) : HEq ((verCompIso (𝟙 a) u).hom : Sq (D := E) (hId
    (obj a)) (VerBicat.ofHom (mapVer (𝟙 a ≫ u))) (VerBicat.ofHom (mapVer (𝟙 a)) ≫ VerBicat.ofHom
    (mapVer u)) (hId (obj b))) (vCompSq (D := E) (verIdIso a).inv (hIdSq (D := E) (mapVer u)))
  /-- Right unitor coherence for `verCompIso`. -/
  verComp_id_right {a b : D} (u : a ⟶ b) : HEq ((verCompIso u (𝟙 b)).hom : Sq (D := E) (hId
    (obj a)) (VerBicat.ofHom (mapVer (u ≫ 𝟙 b))) (VerBicat.ofHom (mapVer u) ≫ VerBicat.ofHom
    (mapVer (𝟙 b))) (hId (obj b))) (vCompSq (D := E) (hIdSq (D := E) (mapVer u)) (verIdIso b).inv)
  /-- Associativity pentagon coherence for `verCompIso`. -/
  verComp_assoc {a b c d : D} (u : a ⟶ b) (v : b ⟶ c) (x : c ⟶ d) : HEq (hCompSq (D := E)
    ((verCompIso (u ≫ v) x).hom : Sq (D := E) (hId (obj a)) (VerBicat.ofHom (mapVer ((u ≫ v) ≫ x)))
      (VerBicat.ofHom (mapVer (u ≫ v)) ≫ VerBicat.ofHom (mapVer x)) (hId (obj d))) (vCompSq
    (D := E) ((verCompIso u v).hom : Sq (D := E) (hId (obj a)) (VerBicat.ofHom (mapVer (u ≫ v)))
      (VerBicat.ofHom (mapVer u) ≫ VerBicat.ofHom (mapVer v)) (hId (obj c))) (hIdSq (D := E)
      (mapVer x)))) (hCompSq (D := E) ((verCompIso u (v ≫ x)).hom : Sq (D := E) (hId (obj a))
      (VerBicat.ofHom (mapVer (u ≫ (v ≫ x)))) (VerBicat.ofHom (mapVer u) ≫ VerBicat.ofHom (mapVer
      (v ≫ x))) (hId (obj d))) (vCompSq (D := E) (hIdSq (D := E) (mapVer u)) ((verCompIso v x).hom :
      Sq (D := E) (hId (obj b)) (VerBicat.ofHom (mapVer (v ≫ x))) (VerBicat.ofHom (mapVer v) ≫
      VerBicat.ofHom (mapVer x)) (hId (obj d)))))
  /-- Left unitor coherence for `proCompIso`. -/ proComp_id_left {a b : D} (M : Pro a b) :
    HEq (proCompIso (hId a) M).hom (hCompSq (D := E) (proIdIso a).inv (vIdSq (D := E) (mapPro M)))
  /-- Right unitor coherence for `proCompIso`. -/ proComp_id_right {a b : D} (M : Pro a b) :
    HEq (proCompIso M (hId b)).hom (hCompSq (D := E) (vIdSq (D := E) (mapPro M)) (proIdIso b).inv)
  /-- Associativity pentagon coherence for `proCompIso`. -/ proComp_assoc {a b c d : D} (M : Pro
    a b) (N : Pro b c) (P : Pro c d) : HEq (vCompSq (D := E) (proCompIso (hComp M N) P).hom
    (hCompSq (D := E) (proCompIso M N).hom (vIdSq (D := E) (mapPro P)))) (vCompSq (D := E)
    (proCompIso M (hComp N P)).hom (hCompSq (D := E) (vIdSq (D := E) (mapPro M)) (proCompIso N
    P).hom))
  /-- Coherence of `mapSq` with `vIdSq`. -/ mapSq_vIdSq {a b : D} (M : Pro a b) : HEq (hCompSq
    (D := E) (verIdIso a).inv (hCompSq (D := E) (mapSq (vIdSq M)) (verIdIso b).hom))
    (vIdSq (D := E) (mapPro M))
  /-- Coherence of `mapSq` with `vCompSq`. -/ mapSq_vCompSq {a b a' b' a'' b'' : D} {M : Pro a b}
    {M' : Pro a' b'} {M'' : Pro a'' b''} {u : a ⟶ a'} {v : b ⟶ b'} {u' : a' ⟶ a''} {v' : b' ⟶ b''}
    (α : Sq M u v M') (β : Sq M' u' v' M'') : HEq (vCompSq (D := E) (mapSq α) (mapSq β)) (hCompSq
    (D := E) ((verCompIso u u').inv : Sq (D := E) (hId (obj a)) (VerBicat.ofHom (mapVer u ≫
    mapVer u')) (VerBicat.ofHom (mapVer (u ≫ u'))) (hId (obj a''))) (hCompSq (D := E) (mapSq
    (vCompSq α β)) ((verCompIso v v').hom : Sq (D := E) (hId (obj b)) (VerBicat.ofHom (mapVer (v ≫
    v'))) (VerBicat.ofHom (mapVer v ≫ mapVer v')) (hId (obj b'')))))
  /-- Coherence of `mapSq` with `hIdSq`. -/ mapSq_hIdSq {a a' : D} (u : a ⟶ a') : HEq (vCompSq
    (D := E) (proIdIso a).inv (vCompSq (D := E) (mapSq (hIdSq u)) (proIdIso a').hom))
    (hIdSq (D := E) (mapVer u))
  /-- Coherence of `mapSq` with `hCompSq`. -/ mapSq_hCompSq {a b c a' b' c' : D} {M : Pro a b}
    {N : Pro b c} {M' : Pro a' b'} {N' : Pro b' c'} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'} (α : Sq
    M u v M') (γ : Sq N v w N') : HEq (hCompSq (D := E) (mapSq α) (mapSq γ)) (vCompSq (D := E)
    (proCompIso M N).inv (vCompSq (D := E) (mapSq (hCompSq α γ)) (proCompIso M' N').hom))
namespace PseudoDoubleFunctor
section BasicAPI
variable {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
  {E : Type u'} [StrictDoubleCategory.{w', v₁', v₂'} E]
/-- Heterogeneous congruence for `PseudoDoubleFunctor.mapSq`. -/
lemma mapSq_heq (F : PseudoDoubleFunctor D E) {a b a' b' : D} {M₁ M₂ : Pro a b}
    {u₁ u₂ : a ⟶ a'} {v₁ v₂ : b ⟶ b'} {M₁' M₂' : Pro a' b'} (hM : M₁ = M₂) (hu : u₁ = u₂)
    (hv : v₁ = v₂) (hM' : M₁' = M₂') {α₁ : Sq M₁ u₁ v₁ M₁'} {α₂ : Sq M₂ u₂ v₂ M₂'}
    (hα : HEq α₁ α₂) : HEq (F.mapSq α₁) (F.mapSq α₂) := by subst hM hu hv hM'; cases hα; rfl
/-- Horizontal product of two globular 2-isomorphisms in `HorBicat D`. -/
@[expose] def horComp₂Iso {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] {a b c : D}
    {X₁ Y₁ : HorBicat.mk a ⟶ HorBicat.mk b} {X₂ Y₂ : HorBicat.mk b ⟶ HorBicat.mk c}
    (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂) : X₁ ≫ X₂ ≅ Y₁ ≫ Y₂ where
  hom := HorBicat.hComp₂ e₁.hom e₂.hom; inv := HorBicat.hComp₂ e₁.inv e₂.inv
  hom_inv_id := (HorBicat.hComp₂_comp _ _ _ _).symm.trans (by rw [e₁.hom_inv_id, e₂.hom_inv_id,
    HorBicat.hComp₂_id])
  inv_hom_id := (HorBicat.hComp₂_comp _ _ _ _).symm.trans (by rw [e₁.inv_hom_id, e₂.inv_hom_id,
    HorBicat.hComp₂_id])
/-- Vertical composition of `e.hom` and `e.inv` in `HorBicat D` equals `vIdSq`. -/
lemma horIso_hom_inv_heq {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] {a b : D}
    {X Y : HorBicat.mk a ⟶ HorBicat.mk b} (e : X ≅ Y) : HEq (vCompSq e.hom e.inv)
    (vIdSq (HorBicat.toPro X)) :=
      (vCompGlobular_heq e.hom e.inv).symm.trans (heq_of_eq e.hom_inv_id)
/-- Vertical composition of `e.inv` and `e.hom` in `HorBicat D` equals `vIdSq`. -/
lemma horIso_inv_hom_heq {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] {a b : D}
    {X Y : HorBicat.mk a ⟶ HorBicat.mk b} (e : X ≅ Y) : HEq (vCompSq e.inv e.hom)
    (vIdSq (HorBicat.toPro Y)) := horIso_hom_inv_heq e.symm
/-- Horizontal composition of `e.hom` and `e.inv` in `VerBicat D` equals `hIdSq`. -/
lemma verIso_hom_inv_heq {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] {a b : D}
    {u v : VerBicat.mk a ⟶ VerBicat.mk b} (e : u ≅ v) : HEq (hCompSq (D := D) e.hom e.inv)
    (hIdSq (D := D) (HorBicat.toPro u)) := horIso_hom_inv_heq (D := TransposeDouble D) e
/-- Horizontal composition of `e.inv` and `e.hom` in `VerBicat D` equals `hIdSq`. -/
lemma verIso_inv_hom_heq {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] {a b : D}
    {u v : VerBicat.mk a ⟶ VerBicat.mk b} (e : u ≅ v) : HEq (hCompSq (D := D) e.inv e.hom)
    (hIdSq (D := D) (HorBicat.toPro v)) := horIso_hom_inv_heq (D := TransposeDouble D) e.symm
/-- Cancellation of `e.hom` and `e.inv` on the top of a vertically pasted square. -/
lemma vCompSq_cancel_hom_inv_left {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {a b a' b' : D} {B : Pro a' b'} {X Y : HorBicat.mk a ⟶ HorBicat.mk b} (e : X ≅ Y)
    {u : a ⟶ a'} {v : b ⟶ b'} (β : Sq (HorBicat.toPro X) u v B) : HEq (vCompSq e.hom
    (vCompSq e.inv β)) β := (vCompSq_assoc e.hom e.inv β).symm.trans ((vCompSq_heq rfl rfl rfl
    (Category.id_comp _) (Category.id_comp _) rfl rfl (horIso_hom_inv_heq e) (HEq.refl β)).trans
    (vIdSq_vCompSq β))
/-- Cancellation of `e.hom` and `e.inv` on the bottom of a vertically pasted square. -/
lemma vCompSq_cancel_hom_inv_right {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {a b a' b' : D} {A : Pro a b} {X Y : HorBicat.mk a' ⟶ HorBicat.mk b'} (e : X ≅ Y)
    {u : a ⟶ a'} {v : b ⟶ b'} (α : Sq A u v (HorBicat.toPro X)) : HEq (vCompSq (vCompSq α
    e.hom) e.inv) α := (vCompSq_assoc α e.hom e.inv).trans ((vCompSq_heq rfl rfl rfl rfl rfl
    (Category.id_comp _) (Category.id_comp _) (HEq.refl α) (horIso_hom_inv_heq e)).trans
    (vCompSq_vIdSq α))
/-- Cancellation of `e.hom` and `e.inv` on the left of a horizontally pasted square. -/
lemma hCompSq_cancel_hom_inv_left {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {a b a' b' : D} {M : Pro a b} {M' : Pro a' b'} {x y : VerBicat.mk a ⟶ VerBicat.mk a'}
    (e : x ≅ y) {v : b ⟶ b'} (α : Sq M (HorBicat.toPro x) v M') : HEq (hCompSq e.hom
    (hCompSq e.inv α)) α := vCompSq_cancel_hom_inv_left (D := TransposeDouble D) e α
/-- Cancellation of `e.hom` and `e.inv` on the right of a horizontally pasted square. -/
lemma hCompSq_cancel_hom_inv_right {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {a b a' b' : D} {M : Pro a b} {M' : Pro a' b'} {x y : VerBicat.mk b ⟶ VerBicat.mk b'}
    (e : x ≅ y) {u : a ⟶ a'} (α : Sq M u (HorBicat.toPro x) M') : HEq (hCompSq (hCompSq α
    e.hom) e.inv) α := vCompSq_cancel_hom_inv_right (D := TransposeDouble D) e α
/-- Conjugation equivalence for vertical boundary 2-isomorphisms (`HorBicat D`). -/
lemma horIso_conj_iso_heq {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] {a b a' b' : D}
    {X₁ X₂ : HorBicat.mk a ⟶ HorBicat.mk b} {Y₁ Y₂ : HorBicat.mk a' ⟶ HorBicat.mk b'}
    (e₁ : X₁ ≅ X₂) (e₂ : Y₁ ≅ Y₂) {u : a ⟶ a'} {v : b ⟶ b'} {K : Sq (HorBicat.toPro X₁) u v
    (HorBicat.toPro Y₁)} {L : Sq (HorBicat.toPro X₂) u v (HorBicat.toPro Y₂)} (h : HEq (vCompSq
    e₁.inv (vCompSq K e₂.hom)) L) : HEq (vCompSq e₁.hom (vCompSq L e₂.inv)) K := by
  have c4 := vCompSq_heq rfl rfl rfl (by rw [Category.id_comp, Category.comp_id])
    (by rw [Category.id_comp, Category.comp_id]) rfl rfl h (HEq.refl e₂.inv)
  exact ((vCompSq_cancel_hom_inv_left e₁ K).symm.trans (vCompSq_heq rfl rfl rfl rfl rfl
    (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.id_comp, Category.comp_id])
    (HEq.refl e₁.hom) ((vCompSq_cancel_hom_inv_right e₂ (vCompSq e₁.inv K)).symm.trans
      ((vCompSq_heq rfl rfl rfl (Category.assoc _ _ _) (Category.assoc _ _ _) rfl rfl
        (vCompSq_assoc e₁.inv K e₂.hom) (HEq.refl e₂.inv)).trans c4)))).symm
/-- Conjugation equivalence for horizontal boundary 2-isomorphisms (`VerBicat D`). -/
lemma verIso_conj_iso_heq {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] {a b a' b' : D}
    {M : Pro a b} {M' : Pro a' b'} {x₁ x₂ : VerBicat.mk a ⟶ VerBicat.mk a'} {y₁ y₂ : VerBicat.mk
    b ⟶ VerBicat.mk b'} (e₁ : x₁ ≅ x₂) (e₂ : y₁ ≅ y₂) {K : Sq M (HorBicat.toPro x₁)
    (HorBicat.toPro y₁) M'} {L : Sq M (HorBicat.toPro x₂) (HorBicat.toPro y₂) M'} (h : HEq
    (hCompSq e₁.inv (hCompSq K e₂.hom)) L) : HEq (hCompSq e₁.hom (hCompSq L e₂.inv)) K :=
  horIso_conj_iso_heq (D := TransposeDouble D) e₁ e₂ h
private lemma vComp_rfl {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] {a b a' b' a'' b'' : D}
    {M : Pro a b} {N₁ N₂ : Pro a' b'} {P : Pro a'' b''} {u u' : a ⟶ a'} {v v' : b ⟶ b'}
    {x x' : a' ⟶ a''} {y y' : b' ⟶ b''} (hN : N₁ = N₂) (hu : u = u') (hv : v = v') (hx : x = x')
    (hy : y = y') {A : Sq M u v N₁} {A' : Sq M u' v' N₂} {B : Sq N₁ x y P} {B' : Sq N₂ x' y' P}
    (hA : HEq A A') (hB : HEq B B') : HEq (vCompSq A B) (vCompSq A' B') := by
  subst hN hu hv hx hy; cases hA; cases hB; rfl
private lemma hComp_rfl {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] {a b c a' b' c' : D}
    {M M' : Pro a b} {N N' : Pro b c} {P P' : Pro a' b'} {Q Q' : Pro b' c'} {u : a ⟶ a'}
    {v₁ v₂ : b ⟶ b'} {w : c ⟶ c'} (hM : M = M') (hN : N = N') (hP : P = P') (hQ : Q = Q')
    (hv : v₁ = v₂) {A : Sq M u v₁ P} {A' : Sq M' u v₂ P'} {B : Sq N v₁ w Q} {B' : Sq N' v₂ w Q'}
    (hA : HEq A A') (hB : HEq B B') : HEq (hCompSq A B) (hCompSq A' B') := by
  subst hM hN hP hQ hv; cases hA; cases hB; rfl
private lemma heq_hIdSq_of_eq {E : Type u'} [StrictDoubleCategory.{w', v₁', v₂'} E] {a b : E}
    {u₁ u₂ : a ⟶ b} (h : u₁ = u₂) : HEq (hIdSq (D := E) u₁) (hIdSq (D := E) u₂) := by subst h; rfl
private lemma heq_vIdSq_of_eq {E : Type u'} [StrictDoubleCategory.{w', v₁', v₂'} E] {a b : E}
    {M₁ M₂ : Pro a b} (h : M₁ = M₂) : HEq (vIdSq (D := E) M₁) (vIdSq (D := E) M₂) := by subst h; rfl
private lemma hor_eqToIso_hom_heq {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] {a b : D}
    {M N : HorBicat.mk a ⟶ HorBicat.mk b} (h : M = N) : HEq (eqToIso h).hom
    (vIdSq (HorBicat.toPro M)) := by cases h; exact heq_of_eq (HorBicat.toSq_id M)
private lemma ver_eqToIso_hom_heq {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] {a b : D}
    {u v : VerBicat.mk a ⟶ VerBicat.mk b} (h : u = v) : HEq (eqToIso h).hom (hIdSq (D := D) u) := by
  cases h; exact heq_of_eq (HorBicat.toSq_id u)
private lemma ver_eqToIso_inv_heq {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] {a b : D}
    {u v : VerBicat.mk a ⟶ VerBicat.mk b} (h : u = v) : HEq (eqToIso h).inv (hIdSq (D := D) u) := by
  cases h; exact heq_of_eq (HorBicat.toSq_id u)
private lemma ver_refl_heq {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] {a b : D} (u : a ⟶ b) :
    HEq (Iso.refl (VerBicat.ofHom u)).hom (hIdSq u) :=
  heq_of_eq (HorBicat.toSq_id (VerBicat.ofHom u))
private lemma hIdSq_hCompSq_hIdSq {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] {a b a' b' : D}
    {M : Pro a b} {N : Pro a' b'} {u : a ⟶ a'} {v : b ⟶ b'} (S : Sq M u v N) : HEq (hCompSq
    (hIdSq u) (hCompSq S (hIdSq v))) S := (hComp_rfl rfl (hComp_hId M) rfl (hComp_hId N) rfl
  (HEq.refl _) (hCompSq_hIdSq S)).trans (hIdSq_hCompSq S)
private lemma vIdSq_vCompSq_vIdSq {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] {a b a' b' : D}
    {M : Pro a b} {N : Pro a' b'} {u : a ⟶ a'} {v : b ⟶ b'} (S : Sq M u v N) :
    HEq (vCompSq (vIdSq M) (vCompSq S (vIdSq N))) S := hIdSq_hCompSq_hIdSq (D :=
      TransposeDouble D) S
/-- Action of a pseudo double functor on globular horizontal 2-cells. -/
@[expose] def mapGlobularHorSq (F : PseudoDoubleFunctor D E) {a b : D} {M M' : Pro a b}
    (α : GlobularHorSq M M') : GlobularHorSq (F.mapPro M) (F.mapPro M') :=
  castSq ((hId_hComp _).trans (hComp_hId _)) rfl rfl ((hId_hComp _).trans (hComp_hId _))
    (hCompSq (F.verIdIso a).inv (hCompSq (F.mapSq α) (F.verIdIso b).hom))
/-- `F.mapGlobularHorSq α` is heterogeneously equal to its unconjugated `hCompSq` expression. -/
lemma mapGlobularHorSq_heq (F : PseudoDoubleFunctor D E) {a b : D} {M M' : Pro a b}
    (α : GlobularHorSq M M') : HEq (F.mapGlobularHorSq α)
    (hCompSq (F.verIdIso a).inv (hCompSq (F.mapSq α) (F.verIdIso b).hom)) := castSq_heq _ _ _ _ _
/-- Action of a pseudo double functor on globular vertical 2-cells. -/
@[expose] def mapGlobularVerSq (F : PseudoDoubleFunctor D E) {a b : D} {u v : a ⟶ b}
    (θ : GlobularVerSq u v) : GlobularVerSq (F.mapVer u) (F.mapVer v) :=
  castSq rfl (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id,
    Category.id_comp]) rfl (vCompSq (F.proIdIso a).inv (vCompSq (F.mapSq θ) (F.proIdIso b).hom))
/-- `F.mapGlobularVerSq θ` is heterogeneously equal to its unconjugated `vCompSq` expression. -/
lemma mapGlobularVerSq_heq (F : PseudoDoubleFunctor D E) {a b : D} {u v : a ⟶ b}
    (θ : GlobularVerSq u v) : HEq (F.mapGlobularVerSq θ)
    (vCompSq (F.proIdIso a).inv (vCompSq (F.mapSq θ) (F.proIdIso b).hom)) := castSq_heq _ _ _ _ _
private lemma hCompSq_cancel_inv_of_iso_eq {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {a b : D} {u₀ u₁ : VerBicat.mk a ⟶ VerBicat.mk b} (e : u₀ ≅ u₁) {u₂ : a ⟶ b}
    (C : Sq (hId a) (HorBicat.toPro u₁) u₂ (hId b)) (h_eq : u₂ = HorBicat.toPro u₀)
    (hI : HEq (hCompSq e.hom C) (hIdSq u₂)) : HEq e.inv C := by
  subst h_eq
  exact (hCompSq_hIdSq e.inv).symm.trans ((hComp_rfl rfl (hId_hComp _).symm rfl (hId_hComp _).symm
    rfl (HEq.refl e.inv) hI.symm).trans ((hCompSq_assoc e.inv e.hom C).symm.trans ((hComp_rfl
    (hId_hComp _) rfl (hId_hComp _) rfl rfl (verIso_inv_hom_heq e) (HEq.refl C)).trans
    (hIdSq_hCompSq C))))
private lemma ver_conj_id_heq (F : PseudoDoubleFunctor D E) (a : D) :
    HEq (hCompSq (vCompSq (F.verIdIso a).inv (F.verIdIso a).inv) (F.verCompIso (𝟙 a) (𝟙 a)).inv)
      (F.verIdIso a).inv ∧ HEq (hCompSq (F.verCompIso (𝟙 a) (𝟙 a)).hom
        (vCompSq (F.verIdIso a).hom (F.verIdIso a).hom)) (F.verIdIso a).hom := by
  let vi : Sq (D := E) (hId (F.obj a)) (𝟙 (F.obj a)) (F.mapVer (𝟙 a)) (hId (F.obj a)) :=
    (F.verIdIso a).inv
  let vh : Sq (D := E) (hId (F.obj a)) (F.mapVer (𝟙 a)) (𝟙 (F.obj a)) (hId (F.obj a)) :=
    (F.verIdIso a).hom
  let K := vCompSq (hIdSq (F.mapVer (𝟙 a))) vh
  have hr : F.mapVer (𝟙 a) ≫ 𝟙 (F.obj a) = F.mapVer (𝟙 a ≫ 𝟙 a) := by simp
  have hl : F.mapVer (𝟙 a ≫ 𝟙 a) = 𝟙 (F.obj a) ≫ F.mapVer (𝟙 a) := by simp
  have h1 := ((hCompSq_heq rfl rfl rfl rfl hr.symm rfl rfl (F.verComp_id_right (𝟙 a)) (HEq.refl
    K)).trans (heq_of_eq (interchange (hIdSq (F.mapVer (𝟙 a))) vi (hIdSq (F.mapVer (𝟙 a)))
    vh))).trans ((vCompSq_heq (hId_hComp _) (hId_hComp _) (hId_hComp _) rfl rfl rfl rfl
    (hIdSq_hCompSq _) (verIso_hom_inv_heq (F.verIdIso a).symm)).trans (heq_of_eq (hIdSq_comp
    (F.mapVer (𝟙 a)) (𝟙 (F.obj a))).symm))
  have hIdV : HEq (hCompSq vi vh) (vIdSq (hId (F.obj a))) :=
    (verIso_hom_inv_heq (F.verIdIso a).symm).trans (heq_of_eq (hIdSq_id (F.obj a)))
  refine ⟨((hCompSq_heq rfl rfl rfl rfl rfl rfl hr.symm (HEq.refl _) (hCompSq_cancel_inv_of_iso_eq
      (F.verCompIso (𝟙 a) (𝟙 a)) K hr h1)).trans (heq_of_eq (interchange vi vi (hIdSq (F.mapVer
      (𝟙 a))) vh))).trans ((vCompSq_heq (hComp_hId _) (hComp_hId _) (hComp_hId _) rfl rfl rfl rfl
      (hCompSq_hIdSq vi) hIdV).trans (vCompSq_vIdSq vi)),
    ((hCompSq_heq rfl rfl rfl rfl hl rfl rfl (F.verComp_id_left (𝟙 a)) (HEq.refl _)).trans
      (heq_of_eq (interchange vi (hIdSq (F.mapVer (𝟙 a))) vh vh))).trans ((vCompSq_heq (hId_hComp _)
      (hId_hComp _) (hId_hComp _) rfl rfl rfl rfl hIdV (hIdSq_hCompSq vh)).trans
      (vIdSq_vCompSq _))⟩
/-- Every `PseudoDoubleFunctor` strictly preserves vertical composition of globular horizontal
2-cells. -/
lemma mapGlobularHorSq_comp (F : PseudoDoubleFunctor D E) {a b : D} {M₁ M₂ M₃ : Pro a b}
    (α : GlobularHorSq M₁ M₂) (β : GlobularHorSq M₂ M₃) : F.mapGlobularHorSq (vCompGlobular α β) =
      vCompGlobular (F.mapGlobularHorSq α) (F.mapGlobularHorSq β) := by
  refine eq_of_heq ?_
  have h12 : ∀ {M : Pro a b}, F.mapPro M = hComp (hId (F.obj a)) (hComp (F.mapPro M)
      (hId (F.obj b))) := fun {_} ↦ ((hId_hComp _).trans (hComp_hId _)).symm
  have hS : ∀ x : E, hComp (hId x) (hId x) = hId x := fun x ↦ hId_hComp (hId x)
  let vb : Sq (D := E) (hId (F.obj b)) (F.mapVer (𝟙 b)) (𝟙 (F.obj b)) (hId (F.obj b)) :=
    (F.verIdIso b).hom
  have t2 := hCompSq_heq rfl (congrArg (hComp · (hId (F.obj b))) (h12 (M := M₁))) rfl
    (congrArg (hComp · (hId (F.obj b))) (h12 (M := M₃))) rfl rfl rfl (HEq.refl (vCompSq
    (F.verIdIso a).inv (F.verIdIso a).inv)) ((heq_of_eq (interchange (F.mapSq α) (F.mapSq β) vb
    vb)).symm.trans (hCompSq_heq h12 rfl h12 rfl rfl rfl rfl (F.mapSq_vCompSq α β) (HEq.refl
    (vCompSq vb vb))))
  have hT : ∀ {M : Pro a b}, hComp (hComp (hId (F.obj a)) (hComp (F.mapPro M) (hId (F.obj b))))
      (hId (F.obj b)) = hComp (hId (F.obj a)) (hComp (F.mapPro M) (hComp (hId (F.obj b))
        (hId (F.obj b)))) := fun {_} ↦ by rw [hComp_assoc, hComp_assoc]
  have t3 := (((vCompGlobular_heq (F.mapGlobularHorSq α) (F.mapGlobularHorSq β)).trans (vCompSq_heq
    h12 h12 h12 rfl rfl rfl rfl (F.mapGlobularHorSq_heq α) (F.mapGlobularHorSq_heq β))).trans
    ((heq_of_eq (interchange _ _ _ _)).symm.trans t2)).trans (hComp_rfl rfl hT rfl hT rfl
    (HEq.refl _) ((hCompSq_assoc (F.verCompIso (𝟙 a) (𝟙 a)).inv _ _).trans (hComp_rfl rfl
    (hComp_assoc _ _ _) rfl (hComp_assoc _ _ _) rfl (HEq.refl _) (hCompSq_assoc _
    (F.verCompIso (𝟙 b) (𝟙 b)).hom _))))
  have t4 := hCompSq_heq (hS _) (congrArg (hComp (F.mapPro M₁)) (hS _)) (hS _) (congrArg (hComp
    (F.mapPro M₃)) (hS _)) (Category.id_comp _) (congrArg F.mapVer (Category.id_comp _))
    (Category.id_comp _) (ver_conj_id_heq F a).1 (hCompSq_heq rfl (hS _) rfl (hS _) (congrArg
      F.mapVer (Category.id_comp _)) (congrArg F.mapVer (Category.id_comp _)) (Category.id_comp _)
      (F.mapSq_heq rfl (Category.id_comp _) (Category.id_comp _) rfl (vCompGlobular_heq α β).symm)
      (ver_conj_id_heq F b).2)
  exact ((t3.trans ((hCompSq_assoc (vCompSq (F.verIdIso a).inv (F.verIdIso a).inv)
    (F.verCompIso (𝟙 a) (𝟙 a)).inv _).symm.trans t4)).trans
    (F.mapGlobularHorSq_heq (vCompGlobular α β)).symm).symm
/-- Every `PseudoDoubleFunctor` preserves vertical identities on globular horizontal 2-cells. -/
lemma mapGlobularHorSq_id (F : PseudoDoubleFunctor D E) {a b : D} (M : Pro a b) :
    F.mapGlobularHorSq (vIdSq M) = vIdSq (F.mapPro M) :=
  eq_of_heq ((F.mapGlobularHorSq_heq (vIdSq M)).trans (F.mapSq_vIdSq M))
private lemma mapGlobularHorSq_eqToIso_hom (F : PseudoDoubleFunctor D E) {a b : D}
    {M N : HorBicat.mk a ⟶ HorBicat.mk b} (h : M = N) : HEq (F.mapGlobularHorSq
    (HorBicat.toSq (eqToIso h).hom)) (vIdSq (F.mapPro (HorBicat.toPro M))) := by
  cases h; exact heq_of_eq (F.mapGlobularHorSq_id (HorBicat.toPro M))
private lemma mapGlobularHorSq_hCompSq_aux (F : PseudoDoubleFunctor D E) {a b c : D}
    {M₁ M₂ : Pro a b} {N₁ N₂ : Pro b c} (α : GlobularHorSq M₁ M₂) (γ : GlobularHorSq N₁ N₂) :
    HEq (hCompSq (F.mapGlobularHorSq α) (F.mapGlobularHorSq γ)) (vCompSq (F.proCompIso M₁ N₁).inv
      (vCompSq (F.mapGlobularHorSq (hCompSq α γ)) (F.proCompIso M₂ N₂).hom)) := by
  let va : Sq (D := E) (hId (F.obj a)) (𝟙 (F.obj a)) (F.mapVer (𝟙 a)) (hId (F.obj a)) :=
    (F.verIdIso a).inv
  let vb : Sq (D := E) (hId (F.obj b)) (F.mapVer (𝟙 b)) (𝟙 (F.obj b)) (hId (F.obj b)) :=
    (F.verIdIso b).hom
  let vbi : Sq (D := E) (hId (F.obj b)) (𝟙 (F.obj b)) (F.mapVer (𝟙 b)) (hId (F.obj b)) :=
    (F.verIdIso b).inv
  let vc : Sq (D := E) (hId (F.obj c)) (F.mapVer (𝟙 c)) (𝟙 (F.obj c)) (hId (F.obj c)) :=
    (F.verIdIso c).hom
  let q := F.mapSq (hCompSq α γ); let pi := (F.proCompIso M₁ N₁).inv
  let ph := (F.proCompIso M₂ N₂).hom
  have h12 : ∀ {x y : D} (P : Pro x y), F.mapPro P =
      hComp (hId (F.obj x)) (hComp (F.mapPro P) (hId (F.obj y))) :=
    fun _ ↦ ((hId_hComp _).trans (hComp_hId _)).symm
  have hMidId : ∀ {x y z : D} (P : Pro x y) (Q : Pro y z), hComp (hComp (F.mapPro P) (hId
      (F.obj y))) (hComp (hId (F.obj y)) (hComp (F.mapPro Q) (hId (F.obj z)))) =
      hComp (hComp (F.mapPro P) (F.mapPro Q)) (hId (F.obj z)) := fun P Q ↦ by
    rw [hComp_hId, (hId_hComp _).trans (hComp_hId _), hComp_hId]
  have hMid := ((hCompSq_heq (h12 M₁) (h12 N₁) (h12 M₂) (h12 N₂) rfl rfl rfl (F.mapGlobularHorSq_heq
    α) (F.mapGlobularHorSq_heq γ)).trans (hCompSq_assoc va (hCompSq (F.mapSq α) vb) (hCompSq vbi
      (hCompSq (F.mapSq γ) vc)))).trans (hComp_rfl rfl (hMidId M₁ N₁) rfl (hMidId M₂ N₂) rfl
      (HEq.refl va) (((hCompSq_assoc (hCompSq (F.mapSq α) vb) vbi
      (hCompSq (F.mapSq γ) vc)).symm.trans (hComp_rfl ((hComp_hId _).trans (hComp_hId _)) rfl
      ((hComp_hId _).trans (hComp_hId _)) rfl rfl (hCompSq_cancel_hom_inv_right (F.verIdIso b)
      (F.mapSq α)) (HEq.refl _))).trans (hCompSq_assoc (F.mapSq α) (F.mapSq γ) vc).symm))
  have hV1 : F.mapVer (𝟙 a) = 𝟙 (F.obj a) ≫ F.mapVer (𝟙 a) ≫ 𝟙 (F.obj a) := by simp
  have hV2 : F.mapVer (𝟙 c) = 𝟙 (F.obj c) ≫ F.mapVer (𝟙 c) ≫ 𝟙 (F.obj c) := by simp
  have hConj := hCompSq_heq rfl rfl rfl rfl (by simp) hV1 (by simp) (vIdSq_vCompSq_vIdSq va).symm
    (hCompSq_heq rfl rfl rfl rfl hV1 hV2 (by simp) (F.mapSq_hCompSq α γ)
      (vIdSq_vCompSq_vIdSq vc).symm)
  have e3 := ((hComp_rfl rfl rfl rfl rfl rfl (HEq.refl _) ((heq_of_eq (interchange pi (vCompSq q ph)
    (vIdSq (hId (F.obj c))) (vCompSq vc (vIdSq (hId (F.obj c)))))).trans (vComp_rfl rfl rfl rfl
    rfl rfl (HEq.refl _) (heq_of_eq (interchange q ph vc (vIdSq (hId (F.obj c)))))))).trans
    (heq_of_eq (interchange (vIdSq (hId (F.obj a))) (vCompSq va (vIdSq (hId (F.obj a)))) (hCompSq
    pi (vIdSq (hId (F.obj c)))) (vCompSq (hCompSq q vc) (hCompSq ph (vIdSq (hId (F.obj
    c)))))))).trans (vComp_rfl rfl rfl rfl rfl rfl (HEq.refl _) (heq_of_eq (interchange va (vIdSq
    (hId (F.obj a))) (hCompSq q vc) (hCompSq ph (vIdSq (hId (F.obj c)))))))
  have hBot : hComp (hId (F.obj a)) (hComp (HorBicat.ofPro (F.mapPro M₂) ≫ HorBicat.ofPro
      (F.mapPro N₂)) (hId (F.obj c))) = HorBicat.ofPro (F.mapPro M₂) ≫ HorBicat.ofPro
      (F.mapPro N₂) := (hId_hComp _).trans (hComp_hId _)
  have hGlob {x y : E} {M M' : Pro x y} (S : GlobularHorSq M M') :
      HEq (hCompSq (vIdSq (hId x)) (hCompSq S (vIdSq (hId y)))) S :=
    (hComp_rfl rfl (hComp_hId M) rfl (hComp_hId M') rfl (HEq.refl _)
      (hCompSq_vIdSq_globular S)).trans (vIdSq_hCompSq_globular S)
  exact ((hMid.trans hConj).trans e3).trans (vCompSq_heq ((hId_hComp _).trans (hComp_hId _))
    (h12 (hComp M₁ N₁)).symm hBot rfl rfl rfl rfl (hGlob pi) (vCompSq_heq (h12 (hComp M₁ N₁)).symm
    (h12 (hComp M₂ N₂)).symm hBot rfl rfl rfl rfl (F.mapGlobularHorSq_heq (hCompSq α γ)).symm
    (hGlob ph)))
/-- Naturality of `proCompIso` on horizontal composition of globular horizontal 2-cells. -/
lemma mapGlobularHorSq_hCompSq (F : PseudoDoubleFunctor D E) {a b c : D}
    {M₁ M₂ : Pro a b} {N₁ N₂ : Pro b c} (α : GlobularHorSq M₁ M₂) (γ : GlobularHorSq N₁ N₂) :
    HEq (F.mapGlobularHorSq (hCompSq α γ)) (vCompSq (F.proCompIso M₁ N₁).hom
      (vCompSq (hCompSq (F.mapGlobularHorSq α) (F.mapGlobularHorSq γ)) (F.proCompIso M₂ N₂).inv)) :=
  (horIso_conj_iso_heq (F.proCompIso M₁ N₁) (F.proCompIso M₂ N₂)
    (mapGlobularHorSq_hCompSq_aux F α γ).symm).symm
end BasicAPI
section TransposeAndHorOp
variable {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
  {E : Type u'} [StrictDoubleCategory.{w', v₁', v₂'} E]
private lemma vCompGlobular_eq_id {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {a b : HorBicat D} {X Y : a ⟶ b} (f : X ⟶ Y) (g : Y ⟶ X)
    (h : HEq (vCompSq (HorBicat.toSq f) (HorBicat.toSq g)) (vIdSq (HorBicat.toPro X))) :
    vCompGlobular (HorBicat.toSq f) (HorBicat.toSq g) = 𝟙 X :=
  eq_of_heq ((vCompGlobular_heq _ _).trans (h.trans (heq_of_eq (HorBicat.toSq_id X)).symm))
private lemma horOp_ver_iso_cancel {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] {a b : D}
    {u v : VerBicat.mk a ⟶ VerBicat.mk b} (e : u ≅ v) : vCompGlobular (D := TransposeDouble
      (HorOpDouble D)) (e.inv : VerBicat.ofHom (D := HorOpDouble D) u ⟶ VerBicat.ofHom (D :=
      HorOpDouble D) v) (e.hom : VerBicat.ofHom (D := HorOpDouble D) v ⟶ VerBicat.ofHom (D :=
      HorOpDouble D) u) = 𝟙 (VerBicat.ofHom (D := HorOpDouble D) u) :=
  eq_of_heq ((vCompGlobular_heq (D := TransposeDouble (HorOpDouble D)) _ _).trans
    ((verIso_hom_inv_heq e).trans (heq_of_eq (HorBicat.toSq_id (VerBicat.ofHom (D := HorOpDouble D)
      u))).symm))
private lemma horOp_hor_iso_cancel {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] {a b : D}
    {M N : HorBicat.mk b ⟶ HorBicat.mk a} (e : M ≅ N) : vCompGlobular (D := HorOpDouble D)
      (e.hom : HorBicat.ofPro (D := HorOpDouble D) (a := ⟨a⟩) (b := ⟨b⟩) (HorBicat.toPro M) ⟶
        HorBicat.ofPro (D := HorOpDouble D) (a := ⟨a⟩) (b := ⟨b⟩) (HorBicat.toPro N))
      (e.inv : HorBicat.ofPro (D := HorOpDouble D) (a := ⟨a⟩) (b := ⟨b⟩) (HorBicat.toPro N) ⟶
        HorBicat.ofPro (D := HorOpDouble D) (a := ⟨a⟩) (b := ⟨b⟩) (HorBicat.toPro M)) =
      𝟙 (HorBicat.ofPro (D := HorOpDouble D) (a := ⟨a⟩) (b := ⟨b⟩) (HorBicat.toPro M)) :=
  eq_of_heq ((vCompGlobular_heq (D := HorOpDouble D) _ _).trans ((horIso_hom_inv_heq e).trans
    (heq_of_eq (HorBicat.toSq_id (HorBicat.ofPro (D := HorOpDouble D) (a := ⟨a⟩) (b := ⟨b⟩)
      (HorBicat.toPro M)))).symm))
/-- Transpose a pseudo double functor `F : PseudoDoubleFunctor D E` to
`PseudoDoubleFunctor (TransposeDouble D) (TransposeDouble E)`. -/
@[expose] def transpose (F : PseudoDoubleFunctor D E) :
    PseudoDoubleFunctor (TransposeDouble D) (TransposeDouble E) where
  obj a := TransposeDouble.mk (F.obj a.as); mapVer M := F.mapPro M; mapPro u := F.mapVer u
  mapSq α := F.mapSq α
  verIdIso a := ⟨(F.proIdIso a.as).hom, (F.proIdIso a.as).inv,
    by exact vCompGlobular_eq_id _ _ (horIso_hom_inv_heq (F.proIdIso a.as)),
    by exact vCompGlobular_eq_id _ _ (horIso_inv_hom_heq (F.proIdIso a.as))⟩
  verCompIso M N := ⟨(F.proCompIso M N).hom, (F.proCompIso M N).inv,
    by exact vCompGlobular_eq_id _ _ (horIso_hom_inv_heq (F.proCompIso M N)),
    by exact vCompGlobular_eq_id _ _ (horIso_inv_hom_heq (F.proCompIso M N))⟩
  proIdIso a := F.verIdIso a.as; proCompIso u v := F.verCompIso u v
  verComp_id_left M := by exact F.proComp_id_left M
  verComp_id_right M := by exact F.proComp_id_right M
  verComp_assoc M N P := by exact F.proComp_assoc M N P
  proComp_id_left u := by exact F.verComp_id_left u
  proComp_id_right u := by exact F.verComp_id_right u
  proComp_assoc u v x := by exact F.verComp_assoc u v x
  mapSq_vIdSq u := by exact F.mapSq_hIdSq u
  mapSq_vCompSq α γ := by exact F.mapSq_hCompSq α γ
  mapSq_hIdSq M := by exact F.mapSq_vIdSq M
  mapSq_hCompSq α β := by exact F.mapSq_vCompSq α β
@[simp] lemma transpose_obj (F : PseudoDoubleFunctor D E) (a : TransposeDouble D) :
    F.transpose.obj a = TransposeDouble.mk (F.obj a.as) := rfl
@[simp] lemma transpose_mapVer (F : PseudoDoubleFunctor D E) {a b : TransposeDouble D}
    (M : a ⟶ b) : F.transpose.mapVer M = F.mapPro M := rfl
@[simp] lemma transpose_mapPro (F : PseudoDoubleFunctor D E) {a b : TransposeDouble D}
    (u : Pro a b) : F.transpose.mapPro u = F.mapVer u := rfl
@[simp] lemma transpose_mapSq (F : PseudoDoubleFunctor D E) {a b a' b' : TransposeDouble D}
    {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'} (α : Sq M u v M') :
    F.transpose.mapSq α = F.mapSq α := rfl
private lemma horOp_verComp_id_left_heq (F : PseudoDoubleFunctor D E) {a b : D} (u : a ⟶ b) :
    HEq (F.verCompIso (𝟙 a) u).inv (vCompSq (F.verIdIso a).hom (hIdSq (D := E) (F.mapVer u))) := by
  have h_eq : 𝟙 (F.obj a) ≫ F.mapVer u = F.mapVer (𝟙 a ≫ u) := by simp
  exact hCompSq_cancel_inv_of_iso_eq (F.verCompIso (𝟙 a) u) _ h_eq <|
    ((hCompSq_heq rfl rfl rfl rfl h_eq.symm rfl rfl (F.verComp_id_left u) (HEq.refl _)).trans
      (heq_of_eq (interchange _ _ _ _))).trans ((vCompSq_heq (hId_hComp _) (hId_hComp _)
      (hId_hComp _) rfl rfl rfl rfl (verIso_inv_hom_heq (F.verIdIso a)) (hIdSq_hCompSq _)).trans
      (heq_of_eq (hIdSq_comp (𝟙 (F.obj a)) (F.mapVer u)).symm))
private lemma horOp_verComp_id_right_heq (F : PseudoDoubleFunctor D E) {a b : D} (u : a ⟶ b) :
    HEq (F.verCompIso u (𝟙 b)).inv (vCompSq (hIdSq (D := E) (F.mapVer u)) (F.verIdIso b).hom) := by
  have h_eq : F.mapVer u ≫ 𝟙 (F.obj b) = F.mapVer (u ≫ 𝟙 b) := by simp
  exact hCompSq_cancel_inv_of_iso_eq (F.verCompIso u (𝟙 b)) _ h_eq <|
    ((hCompSq_heq rfl rfl rfl rfl h_eq.symm rfl rfl (F.verComp_id_right u) (HEq.refl _)).trans
      (heq_of_eq (interchange _ _ _ _))).trans ((vCompSq_heq (hId_hComp _) (hId_hComp _)
      (hId_hComp _) rfl rfl rfl rfl (hIdSq_hCompSq _) (verIso_inv_hom_heq (F.verIdIso b))).trans
      (heq_of_eq (hIdSq_comp (F.mapVer u) (𝟙 (F.obj b))).symm))
private lemma hCompSq_inv_unique_hId {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {a d : D} {A C : Pro a a} {B E : Pro d d} (hA : A = hId a) (hB : B = hId d) (hC : C = hId a)
    (hE : E = hId d) {u₁ u₂ v₁ v₂ : a ⟶ d} (hu : u₁ = u₂) (hv : v₁ = v₂) (L : Sq A u₁ v₁ B)
    (L' : Sq A v₁ u₁ B) (R' : Sq C v₂ u₂ E) (R : Sq C u₂ v₂ E) (hLR : HEq L R)
    (hLL' : HEq (hCompSq L L') (hIdSq u₁)) (hRR' : HEq (hCompSq R' R) (hIdSq v₂)) : HEq L' R' := by
  subst hA hB hC hE hu hv; obtain rfl := eq_of_heq hLR
  exact ((hIdSq_hCompSq L').symm.trans (hComp_rfl (hId_hComp _).symm rfl (hId_hComp _).symm rfl rfl
    hRR'.symm (HEq.refl L'))).trans ((hCompSq_assoc R' L L').trans ((hComp_rfl rfl (hId_hComp _) rfl
    (hId_hComp _) rfl (HEq.refl R') hLL').trans (hCompSq_hIdSq R')))
private lemma horOp_verComp_assoc_heq (F : PseudoDoubleFunctor D E) {a b c d : D} (u : a ⟶ b)
    (v : b ⟶ c) (x : c ⟶ d) : HEq (hCompSq (D := E) (vCompSq (F.verCompIso u v).inv (hIdSq
    (D := E) (F.mapVer x))) (F.verCompIso (u ≫ v) x).inv) (hCompSq (D := E) (vCompSq (hIdSq
    (D := E) (F.mapVer u)) (F.verCompIso v x).inv) (F.verCompIso u (v ≫ x)).inv) := by
  have hId3 : ∀ z : E, hComp (hId z) (hComp (hId z) (hId z)) = hId z := fun z ↦ by
    rw [hId_hComp, hId_hComp]
  let q1 := vCompSq (F.verCompIso u v).hom (hIdSq (D := E) (F.mapVer x))
  let q2 := vCompSq (F.verCompIso u v).inv (hIdSq (D := E) (F.mapVer x))
  have m1 := (heq_of_eq (interchange (F.verCompIso u v).hom (hIdSq (F.mapVer x))
    (F.verCompIso u v).inv (hIdSq (F.mapVer x)))).trans ((vCompSq_heq (hId_hComp _) (hId_hComp _)
    (hId_hComp _) rfl rfl rfl rfl (verIso_hom_inv_heq (F.verCompIso u v))
    (hIdSq_hCompSq _)).trans (heq_of_eq (hIdSq_comp (F.mapVer (u ≫ v)) (F.mapVer x)).symm))
  have hLL' : HEq (hCompSq (hCompSq (D := E) (F.verCompIso (u ≫ v) x).hom q1) (hCompSq (D := E) q2
      (F.verCompIso (u ≫ v) x).inv)) (hIdSq (D := E) (F.mapVer ((u ≫ v) ≫ x))) :=
    ((hCompSq_assoc (F.verCompIso (u ≫ v) x).hom q1 _).trans (hComp_rfl rfl (hId3 _) rfl (hId3 _)
      rfl (HEq.refl _) ((hCompSq_assoc q1 q2 _).symm.trans ((hComp_rfl (hId_hComp _) rfl
      (hId_hComp _) rfl rfl m1 (HEq.refl _)).trans (hIdSq_hCompSq _))))).trans
      (verIso_hom_inv_heq (F.verCompIso (u ≫ v) x))
  let p1 := vCompSq (hIdSq (D := E) (F.mapVer u)) (F.verCompIso v x).inv
  let p2 := vCompSq (hIdSq (D := E) (F.mapVer u)) (F.verCompIso v x).hom
  have hRR' : HEq (hCompSq (hCompSq (D := E) p1 (F.verCompIso u (v ≫ x)).inv) (hCompSq (D := E)
      (F.verCompIso u (v ≫ x)).hom p2)) (hIdSq (D := E) (F.mapVer u ≫ F.mapVer v ≫
      F.mapVer x)) := ((hCompSq_assoc p1 (F.verCompIso u (v ≫ x)).inv _).trans (hComp_rfl rfl
    (hId3 _) rfl (hId3 _) rfl (HEq.refl p1) (hCompSq_cancel_hom_inv_left
    (F.verCompIso u (v ≫ x)).symm p2))).trans ((heq_of_eq (interchange (hIdSq (F.mapVer u))
    (F.verCompIso v x).inv (hIdSq (F.mapVer u)) (F.verCompIso v x).hom)).trans ((vCompSq_heq
    (hId_hComp _) (hId_hComp _) (hId_hComp _) rfl rfl rfl rfl (hIdSq_hCompSq _)
    (verIso_inv_hom_heq (F.verCompIso v x))).trans (heq_of_eq (hIdSq_comp (F.mapVer u)
    (F.mapVer v ≫ F.mapVer x)).symm)))
  exact hCompSq_inv_unique_hId (hId_hComp _) (hId_hComp _) (hId_hComp _) (hId_hComp _)
    (congrArg F.mapVer (Category.assoc u v x)) (Category.assoc _ _ _) _ _ _ _ (F.verComp_assoc
    u v x) hLL' hRR'
/-- Horizontal opposite `F.horOp : PseudoDoubleFunctor (HorOpDouble D) (HorOpDouble E)` of a
pseudo double functor `F : PseudoDoubleFunctor D E`. -/
@[expose] def horOp (F : PseudoDoubleFunctor D E) :
    PseudoDoubleFunctor (HorOpDouble D) (HorOpDouble E) where
  obj a := HorOpDouble.mk (F.obj a.as); mapVer u := F.mapVer u; mapPro M := F.mapPro M
  mapSq α := F.mapSq α
  verIdIso a := ⟨(F.verIdIso a.as).inv, (F.verIdIso a.as).hom,
    by exact horOp_ver_iso_cancel (F.verIdIso a.as),
    by exact horOp_ver_iso_cancel (F.verIdIso a.as).symm⟩
  verCompIso u v := ⟨(F.verCompIso u v).inv, (F.verCompIso u v).hom,
    by exact horOp_ver_iso_cancel (F.verCompIso u v),
    by exact horOp_ver_iso_cancel (F.verCompIso u v).symm⟩
  proIdIso a := ⟨(F.proIdIso a.as).hom, (F.proIdIso a.as).inv,
    by exact horOp_hor_iso_cancel (F.proIdIso a.as),
    by exact horOp_hor_iso_cancel (F.proIdIso a.as).symm⟩
  proCompIso M N := ⟨(F.proCompIso N M).hom, (F.proCompIso N M).inv,
    by exact horOp_hor_iso_cancel (F.proCompIso N M),
    by exact horOp_hor_iso_cancel (F.proCompIso N M).symm⟩
  verComp_id_left u := by exact horOp_verComp_id_left_heq F u
  verComp_id_right u := by exact horOp_verComp_id_right_heq F u
  verComp_assoc u v x := by exact horOp_verComp_assoc_heq F u v x
  proComp_id_left M := by exact F.proComp_id_right M
  proComp_id_right M := by exact F.proComp_id_left M
  proComp_assoc M N P := by exact (F.proComp_assoc P N M).symm
  mapSq_vIdSq {a b} M := ((hCompSq_assoc (D := E) (F.verIdIso b.as).inv (F.mapSq (vIdSq M))
    (F.verIdIso a.as).hom).trans (F.mapSq_vIdSq M))
  mapSq_vCompSq α β := ((F.mapSq_vCompSq α β).trans (hCompSq_assoc (D := E)
    (F.verCompIso _ _).inv (F.mapSq (vCompSq α β)) (F.verCompIso _ _).hom).symm)
  mapSq_hIdSq u := by exact F.mapSq_hIdSq u
  mapSq_hCompSq α γ := by exact F.mapSq_hCompSq γ α
@[simp] lemma horOp_obj (F : PseudoDoubleFunctor D E) (a : HorOpDouble D) :
    F.horOp.obj a = HorOpDouble.mk (F.obj a.as) := rfl
@[simp] lemma horOp_mapVer (F : PseudoDoubleFunctor D E) {a b : HorOpDouble D}
    (u : a ⟶ b) : F.horOp.mapVer u = F.mapVer u := rfl
@[simp] lemma horOp_mapPro (F : PseudoDoubleFunctor D E) {a b : HorOpDouble D}
    (M : Pro a b) : F.horOp.mapPro M = F.mapPro M := rfl
@[simp] lemma horOp_mapSq (F : PseudoDoubleFunctor D E) {a b a' b' : HorOpDouble D}
    {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'} (α : Sq M u v M') :
    F.horOp.mapSq α = F.mapSq α := rfl
/-- Every `PseudoDoubleFunctor` strictly preserves vertical composition of globular vertical
2-cells. -/
lemma mapGlobularVerSq_comp (F : PseudoDoubleFunctor D E) {a b : D} {u₁ u₂ u₃ : a ⟶ b}
    (θ₁ : GlobularVerSq u₁ u₂) (θ₂ : GlobularVerSq u₂ u₃) :
    F.mapGlobularVerSq (castSq (hId_hComp _) rfl rfl (hId_hComp _) (hCompSq θ₁ θ₂)) =
      castSq (hId_hComp _) rfl rfl (hId_hComp _)
        (hCompSq (F.mapGlobularVerSq θ₁) (F.mapGlobularVerSq θ₂)) :=
  eq_of_heq <| ((F.mapGlobularVerSq_heq _).trans ((F.transpose.mapGlobularHorSq_heq (vCompGlobular
    (D := TransposeDouble D) θ₁ θ₂)).symm.trans (heq_of_eq (congrArg F.transpose.mapGlobularHorSq
    (eq_of_heq ((vCompGlobular_heq (D := TransposeDouble D) θ₁ θ₂).trans (castSq_heq (hId_hComp _)
      rfl rfl (hId_hComp _) (hCompSq θ₁ θ₂)).symm)))))).trans (((heq_of_eq
    (F.transpose.mapGlobularHorSq_comp θ₁ θ₂)).trans ((vCompGlobular_heq (D := TransposeDouble E)
    (F.transpose.mapGlobularHorSq θ₁) (F.transpose.mapGlobularHorSq θ₂)).trans (hComp_rfl rfl rfl
    rfl rfl rfl ((F.transpose.mapGlobularHorSq_heq θ₁).trans (F.mapGlobularVerSq_heq θ₁).symm)
    ((F.transpose.mapGlobularHorSq_heq θ₂).trans (F.mapGlobularVerSq_heq θ₂).symm)))).trans
    (castSq_heq (hId_hComp _) rfl rfl (hId_hComp _) _).symm)
end TransposeAndHorOp
section IdCompAndStrict
variable {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
  {E : Type u'} [StrictDoubleCategory.{w', v₁', v₂'} E]
private lemma eqToIso_ver_assoc_left_heq {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {a b c d : D} (u : a ⟶ b) (v : b ⟶ c) (x : c ⟶ d) {uv : a ⟶ c} {uvx : a ⟶ d}
    (h₁ : uv = u ≫ v) (h₂ : uvx = uv ≫ x) : HEq (hCompSq (eqToIso (C := VerBicat.mk a ⟶
      VerBicat.mk d) h₂).hom (vCompSq (eqToIso (C := VerBicat.mk a ⟶ VerBicat.mk c) h₁).hom
      (hIdSq x))) (hIdSq (D := D) uvx) := by
  subst h₁ h₂
  exact (hComp_rfl rfl rfl rfl rfl rfl (ver_refl_heq ((u ≫ v) ≫ x)) (vComp_rfl rfl rfl rfl rfl rfl
    (ver_refl_heq (u ≫ v)) (HEq.refl _))).trans ((hComp_rfl rfl rfl rfl rfl rfl (HEq.refl _)
    (heq_of_eq (hIdSq_comp (u ≫ v) x).symm)).trans (hIdSq_hCompSq _))
private lemma eqToIso_ver_assoc_right_heq {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {a b c d : D} (u : a ⟶ b) (v : b ⟶ c) (x : c ⟶ d) {vx : b ⟶ d} {uvx : a ⟶ d}
    (h₁ : vx = v ≫ x) (h₂ : uvx = u ≫ vx) : HEq (hCompSq (eqToIso (C := VerBicat.mk a ⟶
      VerBicat.mk d) h₂).hom (vCompSq (hIdSq u) (eqToIso (C := VerBicat.mk b ⟶
      VerBicat.mk d) h₁).hom)) (hIdSq (D := D) uvx) := by
  subst h₁ h₂
  exact (hComp_rfl rfl rfl rfl rfl rfl (ver_refl_heq (u ≫ (v ≫ x))) (vComp_rfl rfl rfl rfl rfl rfl
    (HEq.refl _) (ver_refl_heq (v ≫ x)))).trans ((hComp_rfl rfl rfl rfl rfl rfl (HEq.refl _)
    (heq_of_eq (hIdSq_comp u (v ≫ x)).symm)).trans (hIdSq_hCompSq _))
private lemma eqToIso_ver_conj_heq {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {a b a' b' : D} {M : Pro a b} {N : Pro a' b'} {u₁ u₂ : a ⟶ a'} {v₁ v₂ : b ⟶ b'}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (α : Sq M u₁ v₁ N) (β : Sq M u₂ v₂ N) (hαβ : HEq α β) :
    HEq (hCompSq (eqToIso (C := VerBicat.mk a ⟶ VerBicat.mk a') hu).inv
      (hCompSq α (eqToIso (C := VerBicat.mk b ⟶ VerBicat.mk b') hv).hom)) β := by
  subst hu hv; cases hαβ
  exact (hComp_rfl rfl (hComp_hId M) rfl (hComp_hId N) rfl (ver_eqToIso_inv_heq (rfl : u₁ = u₁))
    ((hComp_rfl rfl rfl rfl rfl rfl (HEq.refl α) (ver_eqToIso_hom_heq (rfl : v₁ = v₁))).trans
    (hCompSq_hIdSq α))).trans (hIdSq_hCompSq α)
private lemma eqToIso_hor_conj_heq {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {a b a' b' : D} {M₁ M₂ : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {P₁ P₂ : Pro a' b'}
    (hM : M₁ = M₂) (hN : P₁ = P₂) (α : Sq M₁ u v P₁) (β : Sq M₂ u v P₂) (hαβ : HEq α β) :
    HEq (vCompSq (eqToIso (C := HorBicat.mk a ⟶ HorBicat.mk b) hM).inv (vCompSq α
      (eqToIso (C := HorBicat.mk a' ⟶ HorBicat.mk b') hN).hom)) β :=
  eqToIso_ver_conj_heq (D := TransposeDouble D) hM hN α β hαβ
private lemma ofStrict_verComp_id_left_heq {E : Type u'} [StrictDoubleCategory.{w', v₁', v₂'} E]
    {a b : E} {u₁ : a ⟶ a} {u₂ u₃ : a ⟶ b} (h1 : u₁ = 𝟙 a) (h2 : u₃ = u₂) (h3 : u₃ = u₁ ≫ u₂) :
    HEq (eqToIso (C := VerBicat.mk a ⟶ VerBicat.mk b) h3).hom
      (vCompSq (eqToIso (C := VerBicat.mk a ⟶ VerBicat.mk a) h1).inv (hIdSq (D := E) u₂)) := by
  subst h1 h2
  exact (ver_eqToIso_hom_heq (D := E) h3).trans ((vIdSq_vCompSq (hIdSq (D := E) u₃)).symm.trans
    (vComp_rfl rfl rfl rfl rfl rfl ((ver_eqToIso_inv_heq (D := E) (rfl : 𝟙 a = 𝟙 a)).trans
      (heq_of_eq (hIdSq_id a))).symm (HEq.refl (hIdSq (D := E) u₃))))
private lemma ofStrict_verComp_id_right_heq {E : Type u'} [StrictDoubleCategory.{w', v₁', v₂'} E]
    {a b : E} {u₁ : b ⟶ b} {u₂ u₃ : a ⟶ b} (h1 : u₁ = 𝟙 b) (h2 : u₃ = u₂) (h3 : u₃ = u₂ ≫ u₁) :
    HEq (eqToIso (C := VerBicat.mk a ⟶ VerBicat.mk b) h3).hom
      (vCompSq (hIdSq (D := E) u₂) (eqToIso (C := VerBicat.mk b ⟶ VerBicat.mk b) h1).inv) := by
  subst h1 h2
  exact (ver_eqToIso_hom_heq (D := E) h3).trans ((vCompSq_vIdSq (hIdSq (D := E) u₃)).symm.trans
    (vComp_rfl rfl rfl rfl rfl rfl (HEq.refl (hIdSq (D := E) u₃)) ((ver_eqToIso_inv_heq (D := E)
      (rfl : 𝟙 b = 𝟙 b)).trans (heq_of_eq (hIdSq_id b))).symm))
/-- View any `StrictDoubleFunctor D E` as a `PseudoDoubleFunctor D E` via `eqToIso`. -/
@[expose] def ofStrict (F : StrictDoubleFunctor D E) : PseudoDoubleFunctor D E where
  obj := F.obj; mapVer := F.map; mapPro := F.mapPro; mapSq := F.mapSq
  verIdIso a := eqToIso (C := VerBicat.mk (F.obj a) ⟶ VerBicat.mk (F.obj a)) (F.map_id a)
  verCompIso u v := eqToIso (C := VerBicat.mk (F.obj _) ⟶ VerBicat.mk (F.obj _)) (F.map_comp u v)
  proIdIso a := eqToIso (C := HorBicat.mk (F.obj a) ⟶ HorBicat.mk (F.obj a)) (F.mapPro_hId a)
  proCompIso M N := eqToIso (C := HorBicat.mk (F.obj _) ⟶ HorBicat.mk (F.obj _))
    (F.mapPro_hComp M N)
  verComp_id_left u := (by
    exact ofStrict_verComp_id_left_heq (F.map_id _) (congrArg F.map (Category.id_comp u))
      (F.map_comp (𝟙 _) u))
  verComp_id_right u := (by
    exact ofStrict_verComp_id_right_heq (F.map_id _) (congrArg F.map (Category.comp_id u))
      (F.map_comp u (𝟙 _)))
  verComp_assoc u v x := (by
    exact (eqToIso_ver_assoc_left_heq (F.map u) (F.map v) (F.map x) (F.map_comp u v)
      (F.map_comp (u ≫ v) x)).trans ((heq_hIdSq_of_eq (congrArg F.map (Category.assoc u v x))).trans
      (eqToIso_ver_assoc_right_heq (F.map u) (F.map v) (F.map x) (F.map_comp v x)
      (F.map_comp u (v ≫ x))).symm))
  proComp_id_left M := (by
    exact ofStrict_verComp_id_left_heq (E := TransposeDouble E) (F.mapPro_hId _)
      (congrArg F.mapPro (hId_hComp M)) (F.mapPro_hComp (hId _) M))
  proComp_id_right M := (by
    exact ofStrict_verComp_id_right_heq (E := TransposeDouble E) (F.mapPro_hId _)
      (congrArg F.mapPro (hComp_hId M)) (F.mapPro_hComp M (hId _)))
  proComp_assoc M N P := (by
    exact (eqToIso_ver_assoc_left_heq (D := TransposeDouble E) (F.mapPro M) (F.mapPro N)
      (F.mapPro P) (F.mapPro_hComp M N) (F.mapPro_hComp (hComp M N) P)).trans ((heq_vIdSq_of_eq
      (congrArg F.mapPro (hComp_assoc M N P))).trans (eqToIso_ver_assoc_right_heq (D :=
      TransposeDouble E) (F.mapPro M) (F.mapPro N) (F.mapPro P) (F.mapPro_hComp N P)
      (F.mapPro_hComp M (hComp N P))).symm))
  mapSq_vIdSq M := (by
    exact eqToIso_ver_conj_heq (F.map_id _) (F.map_id _) (F.mapSq (vIdSq M)) (vIdSq _)
      (F.mapSq_vIdSq M))
  mapSq_vCompSq α β := (by
    exact (eqToIso_ver_conj_heq (F.map_comp _ _) (F.map_comp _ _) (F.mapSq (vCompSq α β))
      (vCompSq (F.mapSq α) (F.mapSq β)) (F.mapSq_vCompSq α β)).symm)
  mapSq_hIdSq u := (by
    exact eqToIso_hor_conj_heq (F.mapPro_hId _) (F.mapPro_hId _) (F.mapSq (hIdSq u)) (hIdSq _)
      (F.mapSq_hIdSq u))
  mapSq_hCompSq α γ := (by
    exact (eqToIso_hor_conj_heq (F.mapPro_hComp _ _) (F.mapPro_hComp _ _) (F.mapSq (hCompSq α γ))
      (hCompSq (F.mapSq α) (F.mapSq γ)) (F.mapSq_hCompSq α γ)).symm)
@[simp] lemma ofStrict_obj (F : StrictDoubleFunctor D E) (a : D) :
    (ofStrict F).obj a = F.obj a := rfl
@[simp] lemma ofStrict_mapVer (F : StrictDoubleFunctor D E) {a b : D} (u : a ⟶ b) :
    (ofStrict F).mapVer u = F.map u := rfl
@[simp] lemma ofStrict_mapPro (F : StrictDoubleFunctor D E) {a b : D} (M : Pro a b) :
    (ofStrict F).mapPro M = F.mapPro M := rfl
@[simp] lemma ofStrict_mapSq (F : StrictDoubleFunctor D E) {a b a' b' : D} {M : Pro a b}
    {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'} (α : Sq M u v M') :
    (ofStrict F).mapSq α = F.mapSq α := rfl
/-- Identity pseudo double functor on `D`. -/
@[expose] def id (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] : PseudoDoubleFunctor D D :=
  ofStrict (StrictDoubleFunctor.id D)
@[simp] lemma id_obj (a : D) : (id D).obj a = a := rfl
@[simp] lemma id_mapVer {a b : D} (u : a ⟶ b) : (id D).mapVer u = u := rfl
@[simp] lemma id_mapPro {a b : D} (M : Pro a b) : (id D).mapPro M = M := rfl
@[simp] lemma id_mapSq {a b a' b' : D} {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'}
    (α : Sq M u v M') : (id D).mapSq α = α := rfl
end IdCompAndStrict
end PseudoDoubleFunctor
/-- View a `StrictDoubleFunctor D E` as a `PseudoDoubleFunctor D E`. -/
@[expose] def StrictDoubleFunctor.toPseudoDoubleFunctor {D : Type u}
    [StrictDoubleCategory.{w, v₁, v₂} D] {E : Type u'} [StrictDoubleCategory.{w', v₁', v₂'} E]
    (F : StrictDoubleFunctor D E) : PseudoDoubleFunctor D E := PseudoDoubleFunctor.ofStrict F
namespace PseudoDoubleFunctor
section HorAndVerPseudofunctors
variable {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
  {E : Type u'} [StrictDoubleCategory.{w', v₁', v₂'} E]
private lemma hor_comp_eqToHom_of_heq {C : Type*} [Category C] {A₁ A₂ X Y : C}
    {f : A₁ ⟶ X} {g : A₂ ⟶ Y} (hA : A₁ = A₂) (hXY : X = Y) (hf : HEq f g) :
    f ≫ eqToHom hXY = eqToHom hA ≫ g := by
  subst hA hXY; simp only [eqToHom_refl, Category.comp_id, Category.id_comp]; exact eq_of_heq hf
private lemma hor_vComp_eq_toHor {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {a b : D} {M₁ M₂ M₃ N₁ N₂ N₃ : HorBicat.mk a ⟶ HorBicat.mk b} (h1 : M₁ = N₁) (h2 : M₂ = N₂)
    (h3 : M₃ = N₃) {α : M₁ ⟶ M₂} {β : M₂ ⟶ M₃} {γ : N₁ ⟶ N₂} {δ : N₂ ⟶ N₃}
    (hα : HEq α γ) (hβ : HEq β δ) : HEq (α ≫ β) (γ ≫ δ) := by
  subst h1 h2 h3; cases hα; cases hβ; rfl
private lemma toHorPseudofunctor_unitor_aux {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {a b : D} {M₁ M₂ : HorBicat.mk a ⟶ HorBicat.mk b} (hTop : M₁ = M₂)
    {c1 : M₁ ⟶ M₂} (h12 : HEq c1 (𝟙 M₂)) (hA : M₁ = M₂) : c1 = eqToHom hA :=
  eq_of_heq (h12.trans ((heq_of_eq (HorBicat.toSq_id _)).trans
    ((heq_vIdSq_of_eq hTop.symm).trans (hor_eqToIso_hom_heq hA).symm)))
private lemma toHorPseudofunctor_whisker_left (F : PseudoDoubleFunctor D E) {a b c : HorBicat D}
    (M : a ⟶ b) {N N' : b ⟶ c} (γ : N ⟶ N') : F.mapGlobularHorSq (HorBicat.toSq (M ◁ γ)) =
      (F.proCompIso (HorBicat.toPro M) (HorBicat.toPro N)).hom ≫
        (HorBicat.ofPro (F.mapPro (HorBicat.toPro M)) ◁ F.mapGlobularHorSq (HorBicat.toSq γ)) ≫
        (F.proCompIso (HorBicat.toPro M) (HorBicat.toPro N')).inv :=
  eq_of_heq <| ((F.mapGlobularHorSq_hCompSq (vIdSq (HorBicat.toPro M)) (HorBicat.toSq γ)).trans
    (vComp_rfl rfl rfl rfl rfl rfl (HEq.refl _) (vComp_rfl rfl rfl rfl rfl rfl (hComp_rfl rfl rfl
      rfl rfl rfl (heq_of_eq (F.mapGlobularHorSq_id _)) (HEq.refl _)) (HEq.refl _)))).trans
    ((vComp_rfl rfl rfl rfl (Category.id_comp _) (Category.id_comp _) (HEq.refl _) ((vComp_rfl rfl
      rfl rfl rfl rfl (HEq.refl (hCompSq (vIdSq (F.mapPro (HorBicat.toPro M))) (F.mapGlobularHorSq
        (HorBicat.toSq γ)))) (HEq.refl _)).trans (vCompGlobular_heq _ _).symm)).trans
      (vCompGlobular_heq _ _).symm)
private lemma toHorPseudofunctor_whisker_right (F : PseudoDoubleFunctor D E) {a b c : HorBicat D}
    {M M' : a ⟶ b} (α : M ⟶ M') (N : b ⟶ c) : F.mapGlobularHorSq (HorBicat.toSq (α ▷ N)) =
      (F.proCompIso (HorBicat.toPro M) (HorBicat.toPro N)).hom ≫
        (F.mapGlobularHorSq (HorBicat.toSq α) ▷ HorBicat.ofPro (F.mapPro (HorBicat.toPro N))) ≫
        (F.proCompIso (HorBicat.toPro M') (HorBicat.toPro N)).inv :=
  eq_of_heq <| ((F.mapGlobularHorSq_hCompSq (HorBicat.toSq α) (vIdSq (HorBicat.toPro N))).trans
    (vComp_rfl rfl rfl rfl rfl rfl (HEq.refl _) (vComp_rfl rfl rfl rfl rfl rfl (hComp_rfl rfl rfl
      rfl rfl rfl (HEq.refl _) (heq_of_eq (F.mapGlobularHorSq_id _))) (HEq.refl _)))).trans
    ((vComp_rfl rfl rfl rfl (Category.id_comp _) (Category.id_comp _) (HEq.refl _) ((vComp_rfl rfl
      rfl rfl rfl rfl (HEq.refl (hCompSq (F.mapGlobularHorSq (HorBicat.toSq α)) (vIdSq (F.mapPro
        (HorBicat.toPro N))))) (HEq.refl _)).trans (vCompGlobular_heq _ _).symm)).trans
      (vCompGlobular_heq _ _).symm)
/-- Induced horizontal pseudofunctor `HorBicat D ⥤ᵖ HorBicat E` of `F : PseudoDoubleFunctor D E`. -/
@[expose] def toHorPseudofunctor (F : PseudoDoubleFunctor D E) : HorBicat D ⥤ᵖ HorBicat E where
  obj a := HorBicat.mk (F.obj a.as); map M := HorBicat.ofPro (F.mapPro (HorBicat.toPro M))
  map₂ α := F.mapGlobularHorSq (HorBicat.toSq α)
  map₂_id M := F.mapGlobularHorSq_id (HorBicat.toPro M)
  map₂_comp α β := F.mapGlobularHorSq_comp (HorBicat.toSq α) (HorBicat.toSq β)
  mapId a := F.proIdIso a.as; mapComp M N := F.proCompIso (HorBicat.toPro M) (HorBicat.toPro N)
  map₂_whisker_left := @fun _ _ _ M _ _ γ ↦ by exact toHorPseudofunctor_whisker_left F M γ
  map₂_whisker_right := @fun _ _ _ _ _ α N ↦ by exact toHorPseudofunctor_whisker_right F α N
  map₂_associator {a b c d} M N P := by
    let fM := HorBicat.ofPro (F.mapPro M); let fN := HorBicat.ofPro (F.mapPro N)
    let fP := HorBicat.ofPro (F.mapPro P); let c1 := (F.proCompIso (hComp M N) P).hom
    let c2 := (F.proCompIso M N).hom ▷ fP; let w4 := fM ◁ (F.proCompIso N P).hom
    have h12 : HEq (c1 ≫ c2) ((F.proCompIso M (hComp N P)).hom ≫ w4) := (vCompGlobular_heq c1
      c2).trans (((vCompSq_heq rfl (HorBicat.toPro_comp _ _) rfl rfl rfl rfl rfl (HEq.refl c1)
      (heq_of_eq (HorBicat.toSq_whiskerRight _ _))).trans ((F.proComp_assoc M N P).trans
      (vCompSq_heq rfl rfl (HorBicat.toPro_comp _ _) rfl rfl rfl rfl (HEq.refl _) (heq_of_eq
      (HorBicat.toSq_whiskerLeft _ _)).symm))).trans (vCompGlobular_heq _ w4).symm)
    have hA : HorBicat.ofPro (F.mapPro (hComp (hComp M N) P)) = HorBicat.ofPro (F.mapPro (hComp M
      (hComp N P))) := congrArg (fun x ↦ HorBicat.ofPro (F.mapPro x)) (hComp_assoc M N P)
    have hAssoc := hor_comp_eqToHom_of_heq hA (HorBicat.assoc_hom _ _ _) h12
    have hA3 : (α_ fM fN fP).hom = eqToHom (HorBicat.assoc_hom fM fN fP) := rfl
    have hEq : c1 ≫ c2 ≫ (α_ fM fN fP).hom ≫ (fM ◁ (F.proCompIso N P).inv) ≫
        (F.proCompIso M (hComp N P)).inv = eqToHom hA := by
      rw [hA3, ← Category.assoc c1, ← Category.assoc (c1 ≫ c2), hAssoc, Category.assoc (eqToHom hA),
        Category.assoc _ w4, ← Category.assoc w4, Bicategory.whiskerLeft_hom_inv, Category.id_comp,
        Iso.hom_inv_id, Category.comp_id]
    exact (eq_of_heq ((F.mapGlobularHorSq_eqToIso_hom (HorBicat.assoc_hom M N P)).trans
      (hor_eqToIso_hom_heq hA).symm)).trans hEq.symm
  map₂_left_unitor {a b} M := by
    let fM := HorBicat.ofPro (F.mapPro M); let c2 := (F.proIdIso a.as).hom ▷ fM
    have hT : HorBicat.ofPro (F.mapPro (hComp (hId a.as) (HorBicat.toPro M))) = 𝟙 (HorBicat.mk
      (F.obj a.as)) ≫ fM := (congrArg F.mapPro (hId_hComp _)).trans (hId_hComp _).symm
    have hA : HorBicat.ofPro (F.mapPro (hComp (hId a.as) (HorBicat.toPro M))) = fM :=
      congrArg (fun x ↦ HorBicat.ofPro (F.mapPro x)) (hId_hComp _)
    have hL : (F.proCompIso (hId a.as) (HorBicat.toPro M)).hom ≫ c2 ≫ (λ_ fM).hom = eqToHom hA := by
      rw [← Category.assoc, toHorPseudofunctor_unitor_aux hT ((hor_vComp_eq_toHor hT rfl rfl
        ((F.proComp_id_left (HorBicat.toPro M)).trans (heq_of_eq (HorBicat.toSq_whiskerRight _
        _)).symm) (HEq.refl c2)).trans (heq_of_eq (Bicategory.inv_hom_whiskerRight (F.proIdIso a.as)
        _))) hT]
      exact eqToHom_trans hT (HorBicat.id_comp_hom fM)
    exact (eq_of_heq ((F.mapGlobularHorSq_eqToIso_hom (HorBicat.id_comp_hom M)).trans
      (hor_eqToIso_hom_heq hA).symm)).trans hL.symm
  map₂_right_unitor {a b} M := by
    let fM := HorBicat.ofPro (F.mapPro M); let c2 := fM ◁ (F.proIdIso b.as).hom
    have hT : HorBicat.ofPro (F.mapPro (hComp (HorBicat.toPro M) (hId b.as))) = fM ≫ 𝟙
      (HorBicat.mk (F.obj b.as)) := (congrArg F.mapPro (hComp_hId _)).trans (hComp_hId _).symm
    have hA : HorBicat.ofPro (F.mapPro (hComp (HorBicat.toPro M) (hId b.as))) = fM :=
      congrArg (fun x ↦ HorBicat.ofPro (F.mapPro x)) (hComp_hId _)
    have hL : (F.proCompIso (HorBicat.toPro M) (hId b.as)).hom ≫ c2 ≫ (ρ_ fM).hom = eqToHom hA := by
      rw [← Category.assoc, toHorPseudofunctor_unitor_aux hT ((hor_vComp_eq_toHor hT rfl rfl
        ((F.proComp_id_right (HorBicat.toPro M)).trans (heq_of_eq (HorBicat.toSq_whiskerLeft _
        _)).symm) (HEq.refl c2)).trans (heq_of_eq (Bicategory.whiskerLeft_inv_hom _
        (F.proIdIso b.as)))) hT]
      exact eqToHom_trans hT (HorBicat.comp_id_hom fM)
    exact (eq_of_heq ((F.mapGlobularHorSq_eqToIso_hom (HorBicat.comp_id_hom M)).trans
      (hor_eqToIso_hom_heq hA).symm)).trans hL.symm
/-- Induced vertical pseudofunctor `VerBicat D ⥤ᵖ VerBicat E` of `F : PseudoDoubleFunctor D E`. -/
@[expose] def toVerPseudofunctor (F : PseudoDoubleFunctor D E) : VerBicat D ⥤ᵖ VerBicat E :=
  F.transpose.toHorPseudofunctor
@[simp] lemma toHorPseudofunctor_obj (F : PseudoDoubleFunctor D E) (a : HorBicat D) :
    F.toHorPseudofunctor.obj a = HorBicat.mk (F.obj a.as) := rfl
@[simp] lemma toHorPseudofunctor_map (F : PseudoDoubleFunctor D E) {a b : HorBicat D}
    (M : a ⟶ b) : F.toHorPseudofunctor.map M = HorBicat.ofPro (F.mapPro (HorBicat.toPro M)) := rfl
@[simp] lemma toHorPseudofunctor_map₂ (F : PseudoDoubleFunctor D E) {a b : HorBicat D}
    {M M' : a ⟶ b} (α : M ⟶ M') :
    F.toHorPseudofunctor.map₂ α = F.mapGlobularHorSq (HorBicat.toSq α) := rfl
@[simp] lemma toVerPseudofunctor_obj (F : PseudoDoubleFunctor D E) (a : VerBicat D) :
    F.toVerPseudofunctor.obj a = VerBicat.mk (F.obj a.as.as) := rfl
end HorAndVerPseudofunctors
section Composition
variable {D₁ : Type u} [StrictDoubleCategory.{w, v₁, v₂} D₁]
  {D₂ : Type u'} [StrictDoubleCategory.{w', v₁', v₂'} D₂]
  {D₃ : Type u''} [StrictDoubleCategory.{w'', v₁'', v₂''} D₃]
private lemma heq_eqToHom_comp_left {C : Type*} [Category C] {X₁ X₂ Y : C} (h : X₁ = X₂)
    (f : X₂ ⟶ Y) : HEq (eqToHom h ≫ f) f := by subst h; simp
private lemma heq_comp_eqToHom_right {C : Type*} [Category C] {X Y₁ Y₂ : C} (f : X ⟶ Y₁)
    (h : Y₁ = Y₂) : HEq (f ≫ eqToHom h) f := by subst h; simp
private lemma compHor_map₂_eqToIso_hom (F : PseudoDoubleFunctor D₁ D₂)
    (G : PseudoDoubleFunctor D₂ D₃) {a b : HorBicat D₁} {M N : a ⟶ b} (h : M = N) :
    (F.toHorPseudofunctor.comp G.toHorPseudofunctor).map₂ (eqToIso h).hom =
      eqToHom (congrArg (F.toHorPseudofunctor.comp G.toHorPseudofunctor).map h) := by subst h; simp
private lemma compProComp_id_left (F : PseudoDoubleFunctor D₁ D₂) (G : PseudoDoubleFunctor D₂ D₃)
    {a b : D₁} (M : Pro a b) : HEq ((G.toHorPseudofunctor.map₂Iso (F.proCompIso (hId a) M)).trans
      (G.proCompIso (F.mapPro (hId a)) (F.mapPro M))).hom (hCompSq ((G.toHorPseudofunctor.map₂Iso
      (F.proIdIso a)).trans (G.proIdIso (F.obj a))).inv (vIdSq (G.mapPro (F.mapPro M)))) := by
  let H := F.toHorPseudofunctor.comp G.toHorPseudofunctor; let mM := HorBicat.ofPro M
  have h1 := H.mapComp_id_left_hom mM
  have h2 : (λ_ mM).hom = (eqToIso (HorBicat.id_comp_hom mM)).hom := rfl
  have h3 : (λ_ (H.map mM)).inv = eqToHom (HorBicat.id_comp_hom (H.map mM)).symm := rfl
  rw [h2, h3, compHor_map₂_eqToIso_hom F G (HorBicat.id_comp_hom mM), eqToHom_trans_assoc] at h1
  exact ((heq_of_eq h1).trans (heq_eqToHom_comp_left _ _)).trans
    (heq_of_eq (HorBicat.toSq_whiskerRight _ _))
private lemma compProComp_id_right (F : PseudoDoubleFunctor D₁ D₂) (G : PseudoDoubleFunctor D₂ D₃)
    {a b : D₁} (M : Pro a b) : HEq ((G.toHorPseudofunctor.map₂Iso (F.proCompIso M (hId b))).trans
      (G.proCompIso (F.mapPro M) (F.mapPro (hId b)))).hom (hCompSq (vIdSq (G.mapPro (F.mapPro M)))
      ((G.toHorPseudofunctor.map₂Iso (F.proIdIso b)).trans (G.proIdIso (F.obj b))).inv) := by
  let H := F.toHorPseudofunctor.comp G.toHorPseudofunctor; let mM := HorBicat.ofPro M
  have h1 := H.mapComp_id_right_hom mM
  have h2 : (ρ_ mM).hom = (eqToIso (HorBicat.comp_id_hom mM)).hom := rfl
  have h3 : (ρ_ (H.map mM)).inv = eqToHom (HorBicat.comp_id_hom (H.map mM)).symm := rfl
  rw [h2, h3, compHor_map₂_eqToIso_hom F G (HorBicat.comp_id_hom mM), eqToHom_trans_assoc] at h1
  exact ((heq_of_eq h1).trans (heq_eqToHom_comp_left _ _)).trans
    (heq_of_eq (HorBicat.toSq_whiskerLeft _ _))
private lemma compProComp_assoc (F : PseudoDoubleFunctor D₁ D₂) (G : PseudoDoubleFunctor D₂ D₃)
    {a b c d : D₁} (M : Pro a b) (N : Pro b c) (P : Pro c d) :
    HEq (vCompSq ((G.toHorPseudofunctor.map₂Iso (F.proCompIso (hComp M N) P)).trans
          (G.proCompIso (F.mapPro (hComp M N)) (F.mapPro P))).hom
        (hCompSq ((G.toHorPseudofunctor.map₂Iso (F.proCompIso M N)).trans
          (G.proCompIso (F.mapPro M) (F.mapPro N))).hom (vIdSq (G.mapPro (F.mapPro P)))))
      (vCompSq ((G.toHorPseudofunctor.map₂Iso (F.proCompIso M (hComp N P))).trans
          (G.proCompIso (F.mapPro M) (F.mapPro (hComp N P)))).hom
        (hCompSq (vIdSq (G.mapPro (F.mapPro M))) ((G.toHorPseudofunctor.map₂Iso
          (F.proCompIso N P)).trans (G.proCompIso (F.mapPro N) (F.mapPro P))).hom)) := by
  let H := F.toHorPseudofunctor.comp G.toHorPseudofunctor
  let mM := HorBicat.ofPro M; let mN := HorBicat.ofPro N; let mP := HorBicat.ofPro P
  let c1 := (H.mapComp (mM ≫ mN) mP).hom; let c2 := (H.mapComp mM mN).hom ▷ H.map mP
  let R := (H.mapComp mM (mN ≫ mP)).hom ≫ H.map mM ◁ (H.mapComp mN mP).hom
  have h1 := H.mapComp_assoc_left_hom mM mN mP; have hA := HorBicat.assoc_hom mM mN mP
  have hA' := HorBicat.assoc_hom (H.map mM) (H.map mN) (H.map mP)
  have h2 : (α_ mM mN mP).hom = (eqToIso hA).hom := rfl
  have h3 : (α_ (H.map mM) (H.map mN) (H.map mP)).inv = eqToHom hA'.symm := rfl
  rw [h2, h3, compHor_map₂_eqToIso_hom F G hA] at h1
  have h1' : c1 ≫ c2 = eqToHom (congrArg H.map hA) ≫ R ≫ eqToHom hA'.symm := by
    simpa only [c1, c2, R, Category.assoc] using h1
  exact ((vComp_rfl rfl rfl rfl rfl rfl (HEq.refl c1) (heq_of_eq (HorBicat.toSq_whiskerRight
    (H.mapComp mM mN).hom (H.map mP))).symm).trans (vCompGlobular_heq c1 c2).symm).trans
    (((heq_of_eq h1').trans ((heq_eqToHom_comp_left _ _).trans (heq_comp_eqToHom_right R _))).trans
      ((vCompGlobular_heq _ _).trans (vComp_rfl rfl rfl rfl rfl rfl (HEq.refl _)
        (heq_of_eq (HorBicat.toSq_whiskerLeft (H.map mM) (H.mapComp mN mP).hom)))))
private lemma ver_triple_unit_left_heq (G : PseudoDoubleFunctor D₂ D₃) {a a' : D₂} (u : a ⟶ a') :
    HEq (vCompSq (G.verIdIso a).inv (vCompSq (hIdSq (D := D₃) (G.mapVer u)) (G.verIdIso a').inv))
      (hCompSq (G.verCompIso (𝟙 a) (u ≫ 𝟙 a')).hom
        (vCompSq (hIdSq (D := D₃) (G.mapVer (𝟙 a))) (G.verCompIso u (𝟙 a')).hom)) := by
  let ia : Sq (hId (G.obj a)) (𝟙 (G.obj a)) (G.mapVer (𝟙 a)) (hId (G.obj a)) := (G.verIdIso a).inv
  let ia' : Sq (hId (G.obj a')) (𝟙 (G.obj a')) (G.mapVer (𝟙 a')) (hId (G.obj a')) :=
    (G.verIdIso a').inv
  let gu := hIdSq (D := D₃) (G.mapVer u); let g1a' := hIdSq (D := D₃) (G.mapVer (𝟙 a'))
  have huL : G.mapVer (𝟙 a ≫ u) = 𝟙 (G.obj a) ≫ G.mapVer u := by simp
  have hMidL : G.mapVer ((𝟙 a ≫ u) ≫ 𝟙 a') = 𝟙 (G.obj a) ≫ G.mapVer u ≫ 𝟙 (G.obj a') := by simp
  have hCol1 : HEq (G.verCompIso (𝟙 a ≫ u) (𝟙 a')).hom (vCompSq (hIdSq (𝟙 (G.obj a)))
      (vCompSq gu ia')) := (G.verComp_id_right (𝟙 a ≫ u)).trans ((vCompSq_heq rfl rfl rfl huL
    huL rfl rfl ((heq_hIdSq_of_eq huL).trans (heq_of_eq (hIdSq_comp (𝟙 (G.obj a)) (G.mapVer u))))
    (HEq.refl ia')).trans (vCompSq_assoc (hIdSq (𝟙 (G.obj a))) gu ia'))
  have hCol2 : HEq (vCompSq (G.verCompIso (𝟙 a) u).hom g1a') (vCompSq ia (vCompSq gu g1a')) :=
    (vCompSq_heq rfl rfl rfl huL rfl rfl rfl (G.verComp_id_left u) (HEq.refl g1a')).trans
      (vCompSq_assoc ia gu g1a')
  exact ((G.verComp_assoc (𝟙 a) u (𝟙 a')).symm.trans (((hCompSq_heq rfl rfl rfl rfl hMidL
    ((congrArg (· ≫ G.mapVer (𝟙 a')) huL).trans (Category.assoc _ _ _)) (Category.assoc _ _ _)
    hCol1 hCol2).trans (heq_of_eq (interchange (hIdSq (𝟙 (G.obj a))) (vCompSq gu ia') ia
    (vCompSq gu g1a')))).trans (vCompSq_heq (hId_hComp _) (hId_hComp _) (hId_hComp _) rfl rfl rfl
    rfl (hIdSq_hCompSq ia) ((heq_of_eq (interchange gu ia' gu g1a')).trans (vCompSq_heq
    (hId_hComp _) (hId_hComp _) (hId_hComp _) rfl rfl rfl rfl (hIdSq_hCompSq gu)
    (hCompSq_hIdSq ia')))))).symm
private lemma hCompSq_cancel_LR {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {a b a' b' : D} {M N : Pro a b} {M' N' : Pro a' b'} {u₁ u₂ : a ⟶ a'} {v₁ v₂ : b ⟶ b'}
    (L' : Sq (hId a) u₂ u₁ (hId a')) (L : Sq (hId a) u₁ u₂ (hId a'))
    (R : Sq (hId b) v₂ v₁ (hId b')) (R' : Sq (hId b) v₁ v₂ (hId b'))
    (hL : HEq (hCompSq L' L) (hIdSq u₂)) (hR : HEq (hCompSq R R') (hIdSq v₂))
    (K₁ : Sq M u₂ v₂ M') (K₂ : Sq N u₂ v₂ N') (hMN : M = N) (hMN' : M' = N')
    (hEq : HEq (hCompSq L (hCompSq K₁ R)) (hCompSq L (hCompSq K₂ R))) : HEq K₁ K₂ := by
  subst hMN hMN'
  have step (K : Sq M u₂ v₂ M') : HEq (hCompSq L' (hCompSq (hCompSq L (hCompSq K R)) R')) K :=
    ((hComp_rfl rfl (by rw [hComp_assoc, hComp_assoc]) rfl (by rw [hComp_assoc, hComp_assoc]) rfl
      (HEq.refl L') ((hCompSq_assoc L (hCompSq K R) R').trans (hComp_rfl rfl (hComp_assoc _ _ _)
      rfl (hComp_assoc _ _ _) rfl (HEq.refl L) (hCompSq_assoc K R R')))).trans ((hCompSq_assoc
      L' L _).symm.trans (hComp_rfl (hId_hComp _) ((congrArg (hComp M) (hId_hComp _)).trans
      (hComp_hId M)) (hId_hComp _) ((congrArg (hComp M') (hId_hComp _)).trans (hComp_hId M')) rfl
      hL ((hComp_rfl rfl (hComp_hId _) rfl (hComp_hId _) rfl (HEq.refl K) hR).trans
      (hCompSq_hIdSq K))))).trans (hIdSq_hCompSq K)
  exact (step K₁).symm.trans ((hComp_rfl rfl rfl rfl rfl rfl (HEq.refl L')
    (hComp_rfl rfl rfl rfl rfl rfl hEq (HEq.refl R'))).trans (step K₂))
private lemma ver_conj_chain_cancel_inv {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {a a' : D} {x₁ x₂ : VerBicat.mk a ⟶ VerBicat.mk a}
    {y₁ y₂ : VerBicat.mk a' ⟶ VerBicat.mk a'} (e₁ : x₁ ≅ x₂) (e₂ : y₁ ≅ y₂) (u : a ⟶ a') :
    HEq (hCompSq (vCompSq (e₁.inv : Sq (hId a) _ _ (hId a)) (vCompSq (hIdSq u) (e₂.inv :
        Sq (hId a') _ _ (hId a')))) (vCompSq (e₁.hom : Sq (hId a) _ _ (hId a)) (vCompSq
        (hIdSq u) (e₂.hom : Sq (hId a') _ _ (hId a')))))
      (hIdSq (HorBicat.toPro x₂ ≫ u ≫ HorBicat.toPro y₂)) :=
  (heq_of_eq (interchange (e₁.inv : Sq (hId a) _ _ (hId a)) (vCompSq (hIdSq u) (e₂.inv :
    Sq (hId a') _ _ (hId a'))) (e₁.hom : Sq (hId a) _ _ (hId a)) (vCompSq (hIdSq u) (e₂.hom :
    Sq (hId a') _ _ (hId a'))))).trans ((vCompSq_heq (hId_hComp _) (hId_hComp _) (hId_hComp _) rfl
    rfl rfl rfl (verIso_inv_hom_heq e₁) ((heq_of_eq (interchange (hIdSq u) (e₂.inv : Sq (hId a') _ _
    (hId a')) (hIdSq u) (e₂.hom : Sq (hId a') _ _ (hId a')))).trans (vCompSq_heq (hId_hComp _)
    (hId_hComp _) (hId_hComp _) rfl rfl rfl rfl (hIdSq_hCompSq (hIdSq u))
    (verIso_inv_hom_heq e₂)))).trans ((vComp_rfl rfl rfl rfl rfl rfl (HEq.refl _)
    (heq_of_eq (hIdSq_comp u (HorBicat.toPro y₂)).symm)).trans
    (heq_of_eq (hIdSq_comp (HorBicat.toPro x₂) (u ≫ HorBicat.toPro y₂)).symm)))
private lemma vCompSq_three_mapGlobular_heq (G : PseudoDoubleFunctor D₂ D₃) {a b a' b' : D₂}
    {M₁ M₂ : Pro a b} {M₃ M₄ : Pro a' b'} {u : a ⟶ a'} {v : b ⟶ b'} (A : GlobularHorSq M₁ M₂)
    (B : Sq M₂ u v M₃) (C : GlobularHorSq M₃ M₄) : HEq (vCompSq (G.mapGlobularHorSq A)
      (vCompSq (G.mapSq B) (G.mapGlobularHorSq C))) (G.mapSq (vCompSq A (vCompSq B C))) := by
  let ga := G.mapGlobularHorSq A; let gc := G.mapGlobularHorSq C; let gb := G.mapSq B
  let L := vCompSq (G.verIdIso a).hom (vCompSq (hIdSq (G.mapVer u)) (G.verIdIso a').hom)
  let L' := vCompSq (G.verIdIso a).inv (vCompSq (hIdSq (G.mapVer u)) (G.verIdIso a').inv)
  let R := vCompSq (G.verIdIso b).inv (vCompSq (hIdSq (G.mapVer v)) (G.verIdIso b').inv)
  let R' := vCompSq (G.verIdIso b).hom (vCompSq (hIdSq (G.mapVer v)) (G.verIdIso b').hom)
  have hu : G.mapVer u = 𝟙 (G.obj a) ≫ G.mapVer u ≫ 𝟙 (G.obj a') := by simp
  have hv : G.mapVer v = 𝟙 (G.obj b) ≫ G.mapVer v ≫ 𝟙 (G.obj b') := by simp
  have hP : ∀ {x y : D₂} (P : Pro x y), G.mapPro P = hComp (hId (G.obj x)) (hComp (G.mapPro P)
      (hId (G.obj y))) := fun _ ↦ ((hId_hComp _).trans (hComp_hId _)).symm
  have hMid1a := (vCompSq_heq (hP M₁) (hP M₂) (hP M₄) rfl rfl rfl rfl (verIso_conj_iso_heq
    (G.verIdIso a) (G.verIdIso b) (G.mapGlobularHorSq_heq A).symm).symm ((vCompSq_heq (hP M₂)
    (hP M₃) (hP M₄) rfl rfl rfl rfl (hIdSq_hCompSq_hIdSq gb).symm (verIso_conj_iso_heq
    (G.verIdIso a') (G.verIdIso b') (G.mapGlobularHorSq_heq C).symm).symm).trans (heq_of_eq
    (interchange (hIdSq (G.mapVer u)) (G.verIdIso a').hom (hCompSq gb (hIdSq (G.mapVer v)))
    (hCompSq gc (G.verIdIso b').inv)).symm))).trans (heq_of_eq (interchange (G.verIdIso a).hom
    (vCompSq (hIdSq (G.mapVer u)) (G.verIdIso a').hom) (hCompSq ga (G.verIdIso b).inv) _).symm)
  have hMid1b := (vComp_rfl rfl rfl rfl rfl rfl (HEq.refl _) (heq_of_eq (interchange gb gc
    (hIdSq (G.mapVer v)) (G.verIdIso b').inv).symm)).trans (heq_of_eq (interchange ga
    (vCompSq gb gc) (G.verIdIso b).inv (vCompSq (hIdSq (G.mapVer v)) (G.verIdIso b').inv)).symm)
  have h123 := ((vCompSq_heq (hP M₁) (hP M₂) (hP M₄) rfl rfl rfl rfl
    (hIdSq_hCompSq_hIdSq (G.mapSq A)).symm (G.mapSq_vCompSq B C)).trans (heq_of_eq (interchange
    (hIdSq (G.mapVer (𝟙 a))) (G.verCompIso u (𝟙 a')).inv (hCompSq (G.mapSq A) (hIdSq (G.mapVer
    (𝟙 b)))) (hCompSq (G.mapSq (vCompSq B C)) (G.verCompIso v (𝟙 b')).hom)).symm)).trans
    (hComp_rfl rfl rfl rfl rfl rfl (HEq.refl _) (heq_of_eq (interchange (G.mapSq A)
      (G.mapSq (vCompSq B C)) (hIdSq (G.mapVer (𝟙 b))) (G.verCompIso v (𝟙 b')).hom).symm))
  have hu0 : 𝟙 a ≫ u ≫ 𝟙 a' = u := by simp
  have hv0 : 𝟙 b ≫ v ≫ 𝟙 b' = v := by simp
  let midGoal : Sq (G.mapPro M₁) (𝟙 (G.obj a) ≫ G.mapVer u ≫ 𝟙 (G.obj a'))
      (𝟙 (G.obj b) ≫ G.mapVer v ≫ 𝟙 (G.obj b')) (G.mapPro M₄) :=
    castSq rfl ((congrArg G.mapVer hu0).trans hu) ((congrArg G.mapVer hv0).trans hv) rfl
      (G.mapSq (vCompSq A (vCompSq B C)))
  have hRe : HEq (vCompSq (G.mapSq A) (vCompSq gb (G.mapSq C))) (hCompSq L (hCompSq midGoal R)) :=
    ((h123.trans (hComp_rfl rfl (congrArg (hComp · (hId (G.obj b))) (hP M₁)) rfl
      (congrArg (hComp · (hId (G.obj b'))) (hP M₄)) rfl (HEq.refl _) (hCompSq_heq (hP M₁) rfl
      (hP M₄) rfl rfl rfl rfl (G.mapSq_vCompSq A (vCompSq B C)) (HEq.refl _)))).trans (hComp_rfl
      rfl (hComp_assoc _ _ _) rfl (hComp_assoc _ _ _) rfl (HEq.refl _) (hCompSq_assoc
      (G.verCompIso (𝟙 a) (u ≫ 𝟙 a')).inv (hCompSq (G.mapSq (vCompSq A (vCompSq B C)))
      (G.verCompIso (𝟙 b) (v ≫ 𝟙 b')).hom) _))).trans (((hCompSq_assoc _ (G.verCompIso (𝟙 a)
      (u ≫ 𝟙 a')).inv _).symm.trans (hComp_rfl rfl (hComp_assoc _ _ _) rfl (hComp_assoc _ _ _) rfl
      (HEq.refl _) (hCompSq_assoc (G.mapSq (vCompSq A (vCompSq B C))) (G.verCompIso (𝟙 b)
      (v ≫ 𝟙 b')).hom _))).trans (hCompSq_heq (hId_hComp _) (congrArg (hComp (G.mapPro M₁))
      (hId_hComp _)) (hId_hComp _) (congrArg (hComp (G.mapPro M₄)) (hId_hComp _)) rfl
      ((congrArg G.mapVer hu0).trans hu) rfl (ver_triple_unit_left_heq G.horOp
      (a := HorOpDouble.mk a) (a' := HorOpDouble.mk a') u).symm (hCompSq_heq rfl (hId_hComp _) rfl
      (hId_hComp _) ((congrArg G.mapVer hu0).trans hu) ((congrArg G.mapVer hv0).trans hv) rfl
      (castSq_heq _ _ _ _ _).symm (ver_triple_unit_left_heq G v).symm)))
  exact (hCompSq_cancel_LR L' L R R' ((ver_conj_chain_cancel_inv (G.verIdIso a) (G.verIdIso a')
    (G.mapVer u)).trans (heq_hIdSq_of_eq (by rw [HorBicat.toPro_id]; rfl)))
    ((ver_conj_chain_cancel_inv (G.verIdIso b) (G.verIdIso b') (G.mapVer v)).trans
      (heq_hIdSq_of_eq (by rw [HorBicat.toPro_id]; rfl))) (vCompSq ga (vCompSq gb gc)) midGoal rfl
    rfl ((hMid1a.trans (hComp_rfl rfl rfl rfl rfl rfl (HEq.refl L) hMid1b)).symm.trans hRe)).trans
    (castSq_heq _ _ _ _ _)
private lemma compSq_vComp_conj_heq (G : PseudoDoubleFunctor D₂ D₃) {a b a' b' : D₂}
    {A₁ A₂ : HorBicat.mk a ⟶ HorBicat.mk b} {B₁ B₂ : HorBicat.mk a' ⟶ HorBicat.mk b'}
    {A₃ : G.toHorPseudofunctor.obj (HorBicat.mk a) ⟶ G.toHorPseudofunctor.obj (HorBicat.mk b)}
    {B₃ : G.toHorPseudofunctor.obj (HorBicat.mk a') ⟶ G.toHorPseudofunctor.obj (HorBicat.mk b')}
    (eA : G.toHorPseudofunctor.map A₂ ≅ A₃) (eB : G.toHorPseudofunctor.map B₂ ≅ B₃)
    (p : A₁ ≅ A₂) (q : B₁ ≅ B₂) {u : a ⟶ a'} {v : b ⟶ b'}
    (Msq : Sq (HorBicat.toPro A₁) u v (HorBicat.toPro B₁)) (Nsq : Sq (HorBicat.toPro A₂) u v
    (HorBicat.toPro B₂)) (hMN : HEq (G.mapSq Nsq) (vCompSq (G.mapGlobularHorSq p.inv) (vCompSq
    (G.mapSq Msq) (G.mapGlobularHorSq q.hom)))) : HEq (vCompSq (eA.inv : Sq (HorBicat.toPro A₃) _
      _ (G.mapPro (HorBicat.toPro A₂))) (vCompSq (G.mapSq Nsq) (eB.hom : Sq (HorBicat.toPro
      (G.toHorPseudofunctor.map B₂)) _ _ (HorBicat.toPro B₃)))) (vCompSq
      ((G.toHorPseudofunctor.map₂Iso p ≪≫ eA).inv : Sq (HorBicat.toPro A₃) _ _ (G.mapPro
      (HorBicat.toPro A₁))) (vCompSq (G.mapSq Msq) ((G.toHorPseudofunctor.map₂Iso q ≪≫ eB).hom :
      Sq (G.mapPro (HorBicat.toPro B₁)) _ _ (HorBicat.toPro B₃)))) := by
  have hu3 : G.mapVer u = 𝟙 (G.obj a) ≫ G.mapVer u ≫ 𝟙 (G.obj a') := by simp
  have hv3 : G.mapVer v = 𝟙 (G.obj b) ≫ G.mapVer v ≫ 𝟙 (G.obj b') := by simp
  let eaI : Sq (HorBicat.toPro A₃) _ _ (G.mapPro (HorBicat.toPro A₂)) := eA.inv
  let ebH : Sq (HorBicat.toPro (G.toHorPseudofunctor.map B₂)) _ _ (HorBicat.toPro B₃) := eB.hom
  have h1 := (vComp_rfl rfl rfl rfl (congrArg (· ≫ 𝟙 (G.obj a')) hu3) (congrArg (· ≫ 𝟙 (G.obj b'))
    hv3) (HEq.refl eaI) (vComp_rfl rfl hu3 hv3 rfl rfl hMN (HEq.refl ebH))).trans (vComp_rfl rfl
    rfl rfl (Category.assoc _ _ _) (Category.assoc _ _ _) (HEq.refl eaI) (vCompSq_assoc
    (G.mapGlobularHorSq p.inv) (vCompSq (G.mapSq Msq) (G.mapGlobularHorSq q.hom)) ebH))
  have h3 := (vCompSq_assoc (G.mapSq Msq) (G.mapGlobularHorSq q.hom) ebH).trans (vComp_rfl rfl rfl
    rfl (Category.comp_id _) (Category.comp_id _) (HEq.refl _) (vCompGlobular_heq
    (G.mapGlobularHorSq q.hom) ebH).symm)
  exact (h1.trans (vCompSq_assoc eaI (G.mapGlobularHorSq p.inv) _).symm).trans (vCompSq_heq rfl
    rfl rfl (Category.id_comp _) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
    (vCompGlobular_heq eaI (G.mapGlobularHorSq p.inv)).symm h3)
private lemma compMapSq_hIdSq (F : PseudoDoubleFunctor D₁ D₂) (G : PseudoDoubleFunctor D₂ D₃)
    {a a' : D₁} (u : a ⟶ a') : HEq (vCompSq ((G.toHorPseudofunctor.map₂Iso (F.proIdIso a)).trans
      (G.proIdIso (F.obj a))).inv (vCompSq (G.mapSq (F.mapSq (hIdSq u)))
        ((G.toHorPseudofunctor.map₂Iso (F.proIdIso a')).trans (G.proIdIso (F.obj a'))).hom))
      (hIdSq (G.mapVer (F.mapVer u))) := by
  have hu : F.mapVer u = 𝟙 (F.obj a) ≫ F.mapVer u ≫ 𝟙 (F.obj a') := by simp
  have hMN := (G.mapSq_heq rfl hu hu rfl (F.mapSq_hIdSq u).symm).trans
    (vCompSq_three_mapGlobular_heq G (F.proIdIso a).inv (F.mapSq (hIdSq u))
      (F.proIdIso a').hom).symm
  exact (compSq_vComp_conj_heq G (G.proIdIso (F.obj a)) (G.proIdIso (F.obj a')) (F.proIdIso a)
    (F.proIdIso a') (F.mapSq (hIdSq u)) (hIdSq (F.mapVer u)) hMN).symm.trans
    (G.mapSq_hIdSq (F.mapVer u))
private lemma compMapSq_hCompSq (F : PseudoDoubleFunctor D₁ D₂) (G : PseudoDoubleFunctor D₂ D₃)
    {a b c a' b' c' : D₁} {M : Pro a b} {N : Pro b c} {M' : Pro a' b'} {N' : Pro b' c'}
    {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'} (α : Sq M u v M') (γ : Sq N v w N') : HEq (hCompSq
    (G.mapSq (F.mapSq α)) (G.mapSq (F.mapSq γ))) (vCompSq ((G.toHorPseudofunctor.map₂Iso
      (F.proCompIso M N)).trans (G.proCompIso (F.mapPro M) (F.mapPro N))).inv (vCompSq (G.mapSq
      (F.mapSq (hCompSq α γ))) ((G.toHorPseudofunctor.map₂Iso (F.proCompIso M' N')).trans
      (G.proCompIso (F.mapPro M') (F.mapPro N'))).hom)) := by
  have hu : F.mapVer u = 𝟙 (F.obj a) ≫ F.mapVer u ≫ 𝟙 (F.obj a') := by simp
  have hw : F.mapVer w = 𝟙 (F.obj c) ≫ F.mapVer w ≫ 𝟙 (F.obj c') := by simp
  have hMN := (G.mapSq_heq rfl hu hw rfl (F.mapSq_hCompSq α γ)).trans
    (vCompSq_three_mapGlobular_heq G (F.proCompIso M N).inv (F.mapSq (hCompSq α γ))
      (F.proCompIso M' N').hom).symm
  exact (G.mapSq_hCompSq (F.mapSq α) (F.mapSq γ)).trans (compSq_vComp_conj_heq G (G.proCompIso
    (F.mapPro M) (F.mapPro N)) (G.proCompIso (F.mapPro M') (F.mapPro N')) (F.proCompIso M N)
    (F.proCompIso M' N') (F.mapSq (hCompSq α γ)) (hCompSq (F.mapSq α) (F.mapSq γ)) hMN)
/-- Diagrammatic composition `F.comp G : PseudoDoubleFunctor D₁ D₃`. -/
@[expose] def comp (F : PseudoDoubleFunctor D₁ D₂) (G : PseudoDoubleFunctor D₂ D₃) :
    PseudoDoubleFunctor D₁ D₃ where
  obj a := G.obj (F.obj a); mapVer u := G.mapVer (F.mapVer u)
  mapPro M := G.mapPro (F.mapPro M); mapSq α := G.mapSq (F.mapSq α)
  verIdIso a := (G.toVerPseudofunctor.map₂Iso (F.verIdIso a)).trans (G.verIdIso (F.obj a))
  verCompIso u v := (G.toVerPseudofunctor.map₂Iso (F.verCompIso u v)).trans (G.verCompIso
    (F.mapVer u) (F.mapVer v))
  proIdIso a := (G.toHorPseudofunctor.map₂Iso (F.proIdIso a)).trans (G.proIdIso (F.obj a))
  proCompIso M N := (G.toHorPseudofunctor.map₂Iso (F.proCompIso M N)).trans (G.proCompIso
    (F.mapPro M) (F.mapPro N))
  verComp_id_left u := by exact compProComp_id_left F.transpose G.transpose u
  verComp_id_right u := by exact compProComp_id_right F.transpose G.transpose u
  verComp_assoc u v x := by exact compProComp_assoc F.transpose G.transpose u v x
  proComp_id_left M := by exact compProComp_id_left F G M
  proComp_id_right M := by exact compProComp_id_right F G M
  proComp_assoc M N P := by exact compProComp_assoc F G M N P
  mapSq_vIdSq M := by exact compMapSq_hIdSq F.transpose G.transpose M
  mapSq_vCompSq α β := by exact compMapSq_hCompSq F.transpose G.transpose α β
  mapSq_hIdSq u := by exact compMapSq_hIdSq F G u
  mapSq_hCompSq α γ := by exact compMapSq_hCompSq F G α γ
@[simp] lemma comp_obj (F : PseudoDoubleFunctor D₁ D₂) (G : PseudoDoubleFunctor D₂ D₃) (a : D₁) :
    (F.comp G).obj a = G.obj (F.obj a) := rfl
@[simp] lemma comp_mapVer (F : PseudoDoubleFunctor D₁ D₂) (G : PseudoDoubleFunctor D₂ D₃)
    {a b : D₁} (u : a ⟶ b) : (F.comp G).mapVer u = G.mapVer (F.mapVer u) := rfl
@[simp] lemma comp_mapPro (F : PseudoDoubleFunctor D₁ D₂) (G : PseudoDoubleFunctor D₂ D₃)
    {a b : D₁} (M : Pro a b) : (F.comp G).mapPro M = G.mapPro (F.mapPro M) := rfl
@[simp] lemma comp_mapSq (F : PseudoDoubleFunctor D₁ D₂) (G : PseudoDoubleFunctor D₂ D₃)
    {a b a' b' : D₁} {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'} (α : Sq M u v M') :
    (F.comp G).mapSq α = G.mapSq (F.mapSq α) := rfl
end Composition
end PseudoDoubleFunctor
/-! ### 3. Conjoints and Companions -/
section ConjointsAndCompanions
/-- A conjoint pair `(f, g)` in a strict double category `D` (`f : Pro a b`, `g : b ⟶ a`)
with binding squares `counit` and `unit` satisfying the vertical and horizontal triangle laws. -/
structure DoubleConjoint {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] {a b : D}
    (f : Pro a b) (g : b ⟶ a) where
  /-- Counit square from `f` to `hId a` along `𝟙 a` and `g`. -/ counit : Sq f (𝟙 a) g (hId a)
  /-- Unit square from `hId b` to `f` along `g` and `𝟙 b`. -/ unit : Sq (hId b) g (𝟙 b) f
  /-- Vertical triangle identity `unit ⋆_v counit = hIdSq g`. -/ vComp_eq : HEq (vCompSq unit
    counit) (hIdSq g)
  /-- Horizontal triangle identity `counit ⋆_h unit = vIdSq f`. -/ hComp_eq : HEq (hCompSq counit
    unit) (vIdSq f)
/-- A companion pair `(f, g)` in a strict double category `D` (`f : Pro a b`, `g : a ⟶ b`)
with binding squares `unit` and `counit` satisfying the vertical and horizontal triangle laws. -/
structure DoubleCompanion {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] {a b : D}
    (f : Pro a b) (g : a ⟶ b) where
  /-- Unit square from `hId a` to `f` along `𝟙 a` and `g`. -/ unit : Sq (hId a) (𝟙 a) g f
  /-- Counit square from `f` to `hId b` along `g` and `𝟙 b`. -/ counit : Sq f g (𝟙 b) (hId b)
  /-- Vertical triangle identity `unit ⋆_v counit = hIdSq g`. -/ vComp_eq : HEq (vCompSq unit
    counit) (hIdSq g)
  /-- Horizontal triangle identity `unit ⋆_h counit = vIdSq f`. -/ hComp_eq : HEq (hCompSq unit
    counit) (vIdSq f)
/-- A conjoint `(f, g)` in `D` is a companion `(f, g)` in `HorOpDouble D`. -/
@[expose] def DoubleConjoint.toHorOpCompanion {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {a b : D} {f : Pro a b} {g : b ⟶ a} (C : DoubleConjoint f g) : DoubleCompanion (D :=
    HorOpDouble D) (a := HorOpDouble.mk b) (b := HorOpDouble.mk a) f g where
  unit := C.unit; counit := C.counit; vComp_eq := C.vComp_eq; hComp_eq := C.hComp_eq
/-- A companion `(f, g)` in `HorOpDouble D` is a conjoint `(f, g)` in `D`. -/
@[expose] def DoubleCompanion.toHorOpConjoint {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {a b : D} {f : Pro a b} {g : b ⟶ a} (C : DoubleCompanion (D := HorOpDouble D)
    (a := HorOpDouble.mk b) (b := HorOpDouble.mk a) f g) : DoubleConjoint f g where
  counit := C.counit; unit := C.unit; vComp_eq := C.vComp_eq; hComp_eq := C.hComp_eq
private lemma hCompSq_three_cancel_ver {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] {a b : D}
    {A : Pro a a} {B : Pro b b} {u₀ u₁ u₂ u₃ : a ⟶ b} (wL : Sq (hId a) u₀ u₁ (hId b))
    (wLi : Sq (hId a) u₁ u₀ (hId b)) (wR : Sq (hId a) u₂ u₃ (hId b)) (wRi : Sq (hId a) u₃ u₂
    (hId b)) (hwL : HEq (hCompSq wL wLi) (hIdSq u₀)) (hwR : HEq (hCompSq wR wRi) (hIdSq u₂))
    (vc : Sq A u₀ u₂ B) : HEq (hCompSq wL (hCompSq (hCompSq wLi (hCompSq vc wR)) wRi)) vc :=
  (((hCompSq_heq rfl (hComp_assoc _ _ _) rfl (hComp_assoc _ _ _) rfl rfl rfl (HEq.refl wL)
    (hCompSq_assoc wLi (hCompSq vc wR) wRi)).trans (hCompSq_assoc wL wLi (hCompSq (hCompSq vc wR)
    wRi)).symm).trans (hCompSq_heq (hId_hComp _) ((hComp_hId _).trans (hComp_hId _)) (hId_hComp _)
    ((hComp_hId _).trans (hComp_hId _)) rfl rfl rfl hwL ((hCompSq_assoc vc wR wRi).trans
    ((hCompSq_heq rfl (hComp_hId _) rfl (hComp_hId _) rfl rfl rfl (HEq.refl vc) hwR).trans
    (hCompSq_hIdSq vc))))).trans (hIdSq_hCompSq vc)
private lemma companion_vComp_cancel_aux {E : Type u'} [StrictDoubleCategory.{w', v₁', v₂'} E]
    {a b : E} {A₁ A₂ : Pro a a} {B₁ B₂ : Pro b b} {P₀ P₁ : Pro a a} {Q₀ Q₁ : Pro b b}
    {x₀ u₀ u₁ u₂ u₃ y₀ : a ⟶ b} (hA : A₁ = hId a) (hA2 : A₂ = hId a) (hB : B₁ = hId b)
    (hB2 : B₂ = hId b) (hP : P₀ = hComp (hId a) (hComp P₁ (hId a))) (hQ : Q₀ = hComp (hId b) (hComp
    Q₁ (hId b))) (hx : x₀ = u₀) (hy : y₀ = u₂) (L1 : Sq A₁ x₀ u₁ B₁) (M1 : Sq P₀ u₁ u₃ Q₀)
    (R1 : Sq A₂ u₃ y₀ B₂) (wL : Sq (hId a) u₀ u₁ (hId b)) (wLi : Sq (hId a) u₁ u₀ (hId b))
    (vc : Sq P₁ u₀ u₂ Q₁) (wR : Sq (hId a) u₂ u₃ (hId b)) (wRi : Sq (hId a) u₃ u₂ (hId b))
    (hL : HEq L1 wL) (hM : HEq M1 (hCompSq wLi (hCompSq vc wR))) (hR : HEq R1 wRi)
    (hwL : HEq (hCompSq wL wLi) (hIdSq u₀)) (hwR : HEq (hCompSq wR wRi) (hIdSq u₂)) :
    HEq (hCompSq L1 (hCompSq M1 R1)) vc := by
  subst hA hA2 hB hB2 hP hQ hx hy; obtain rfl := eq_of_heq hL; obtain rfl := eq_of_heq hM
  obtain rfl := eq_of_heq hR; exact hCompSq_three_cancel_ver _ wLi wR _ hwL hwR vc
private lemma vComp_hComp_swap_left {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {a b : D} {P₀ : Pro a a} {M : Pro a b} {u : a ⟶ a} {v : a ⟶ b}
    (P : Sq (hId a) (𝟙 a) (𝟙 a) P₀) (I : Sq (hId a) (𝟙 a) u (hId a)) (U : Sq P₀ u v M)
    {X Y : Sq (hId a) (𝟙 a) v M} {UM : Sq P₀ (𝟙 a) v M} {PU : Sq (hId a) u v M} (hX : HEq X
    (vCompSq P UM)) (hUM : HEq UM (hCompSq I U)) (hY : HEq Y (hCompSq I PU)) (hPU : HEq PU
    (vCompSq P U)) : HEq X Y :=
  (hX.trans ((vCompSq_heq (hId_hComp _).symm (hId_hComp _).symm (hId_hComp _).symm rfl rfl rfl rfl
    (hIdSq_hCompSq P).symm hUM).trans ((heq_of_eq (interchange (hIdSq (𝟙 a)) I P U).symm).trans
    (hCompSq_heq rfl rfl rfl rfl (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
    ((vCompSq_heq rfl rfl rfl rfl rfl rfl rfl (heq_of_eq (hIdSq_id a)) (HEq.refl I)).trans
    (vIdSq_vCompSq I)) hPU.symm)))).trans hY.symm
private lemma vComp_hComp_swap_right {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {a b : D} {M : Pro a b} {P₀ : Pro b b} {u : b ⟶ b} {v : a ⟶ b}
    (V : Sq M v u P₀) (J : Sq (hId b) u (𝟙 b) (hId b)) (Q : Sq P₀ (𝟙 b) (𝟙 b) (hId b))
    {X Y : Sq M v (𝟙 b) (hId b)} {VJ : Sq M v (𝟙 b) P₀} {VQ : Sq M v u (hId b)} (hX : HEq X
    (vCompSq VJ Q)) (hVJ : HEq VJ (hCompSq V J)) (hY : HEq Y (hCompSq VQ J)) (hVQ : HEq VQ
    (vCompSq V Q)) : HEq X Y :=
  (hX.trans ((vCompSq_heq (hComp_hId _).symm (hComp_hId _).symm (hComp_hId _).symm rfl rfl rfl rfl
    hVJ (hCompSq_hIdSq Q).symm).trans ((heq_of_eq (interchange V Q J (hIdSq (𝟙 b))).symm).trans
    (hCompSq_heq rfl rfl rfl rfl (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
    hVQ.symm ((vCompSq_heq rfl rfl rfl rfl rfl rfl rfl (HEq.refl J) (heq_of_eq
    (hIdSq_id b))).trans (vCompSq_vIdSq J)))))).trans hY.symm
private lemma vComp_mid_cancel_heq {E : Type u'} [StrictDoubleCategory.{w', v₁', v₂'} E]
    {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : E} {M₀ : Pro a₀ b₀} {M₁ : Pro a₁ b₁} {M₂ : Pro a₂ b₂}
    {M₃ : Pro a₃ b₃} {u₀ : a₀ ⟶ a₁} {u₁ : a₁ ⟶ a₂} {uC : a₀ ⟶ a₂} {u₂ : a₂ ⟶ a₃}
    {v₀ : b₀ ⟶ b₁} {v₁ : b₁ ⟶ b₂} {vC : b₀ ⟶ b₂} {v₂ : b₂ ⟶ b₃} (hu : u₀ ≫ u₁ = uC) (hv : v₀ ≫
    v₁ = vC) (A : Sq M₀ u₀ v₀ M₁) (B : Sq M₁ u₁ v₁ M₂) (C : Sq M₀ uC vC M₂) (D : Sq M₂ u₂ v₂ M₃)
    (hAB : HEq (vCompSq A B) C) : HEq (vCompSq A (vCompSq B D)) (vCompSq C D) := by
  subst hu hv; exact (vCompSq_assoc A B D).symm.trans (vCompSq_heq rfl rfl rfl rfl rfl rfl rfl hAB
    (HEq.refl D))
private lemma mapCompanion_vComp_clean {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {E : Type u'} [StrictDoubleCategory.{w', v₁', v₂'} E] (F : PseudoDoubleFunctor D E) {a b : D}
    {f : Pro a b} {g : a ⟶ b} (C : DoubleCompanion f g) :
    let umid : Sq (D := E) (F.mapPro (hId a)) (𝟙 (F.obj a)) (F.mapVer g) (F.mapPro f) :=
      castSq (hId_hComp _) rfl rfl (hId_hComp _) (hCompSq (F.verIdIso a).inv (F.mapSq C.unit))
    let cmid : Sq (D := E) (F.mapPro f) (F.mapVer g) (𝟙 (F.obj b)) (F.mapPro (hId b)) :=
      castSq (hComp_hId _) rfl rfl (hComp_hId _) (hCompSq (F.mapSq C.counit) (F.verIdIso b).hom)
    let u₁ : Sq (D := E) (hId (F.obj a)) (𝟙 (F.obj a)) (F.mapVer g) (F.mapPro f) :=
      castSq rfl (Category.id_comp _) (Category.id_comp _) rfl (vCompSq (F.proIdIso a).inv umid)
    let c₁ : Sq (D := E) (F.mapPro f) (F.mapVer g) (𝟙 (F.obj b)) (hId (F.obj b)) :=
      castSq rfl (Category.comp_id _) (Category.comp_id _) rfl (vCompSq cmid (F.proIdIso b).hom)
    HEq (vCompSq u₁ c₁) (hIdSq (F.mapVer g)) := by
  intro umid cmid u₁ c₁
  have hS : ∀ {x y : E} (P : Pro x y), hComp (hId x) (hComp P (hId y)) = P := fun _ ↦
    (hId_hComp _).trans (hComp_hId _)
  let ia : Sq (D := E) (hId (F.obj a)) (𝟙 (F.obj a)) (F.mapVer (𝟙 a)) (hId (F.obj a)) :=
    (F.verIdIso a).inv
  let ib : Sq (D := E) (hId (F.obj b)) (F.mapVer (𝟙 b)) (𝟙 (F.obj b)) (hId (F.obj b)) :=
    (F.verIdIso b).hom
  let pb : GlobularHorSq (F.mapPro (hId b)) (hId (F.obj b)) := (F.proIdIso b).hom
  let mg := hIdSq (D := E) (F.mapVer g)
  have huL : 𝟙 (F.obj a) ≫ F.mapVer g = F.mapVer (𝟙 a ≫ g) := by simp
  have hvR : F.mapVer g ≫ 𝟙 (F.obj b) = F.mapVer (g ≫ 𝟙 b) := by simp
  have hUC := vCompSq_heq (hS _).symm (hS _).symm (hS _).symm rfl rfl rfl rfl
    ((castSq_heq _ _ _ _ _ : HEq umid _).trans ((hCompSq_hIdSq _).symm.trans (hCompSq_assoc _ _ _)))
    ((castSq_heq _ _ _ _ _ : HEq cmid _).trans (hIdSq_hCompSq _).symm)
  have hmid := (heq_of_eq (interchange ia mg (hCompSq (F.mapSq C.unit) mg)
    (hCompSq (F.mapSq C.counit) ib)).symm).trans (hCompSq_heq rfl rfl rfl rfl rfl rfl rfl
      (HEq.refl _) (heq_of_eq (interchange (F.mapSq C.unit) (F.mapSq C.counit) mg ib).symm))
  have h3 := companion_vComp_cancel_aux rfl rfl rfl rfl (hS _).symm (hS _).symm huL hvR
    (vCompSq ia mg) (vCompSq (F.mapSq C.unit) (F.mapSq C.counit)) (vCompSq mg ib)
    (F.verCompIso (𝟙 a) g).hom (F.verCompIso (𝟙 a) g).inv (F.mapSq (vCompSq C.unit C.counit))
    (F.verCompIso g (𝟙 b)).hom (F.verCompIso g (𝟙 b)).inv (F.verComp_id_left g).symm
    (F.mapSq_vCompSq C.unit C.counit) (PseudoDoubleFunctor.horOp_verComp_id_right_heq F g).symm
    (PseudoDoubleFunctor.verIso_hom_inv_heq (F.verCompIso (𝟙 a) g))
    (PseudoDoubleFunctor.verIso_hom_inv_heq (F.verCompIso g (𝟙 b)))
  have h3' : HEq (vCompSq umid cmid) (F.mapSq (hIdSq g)) := hUC.trans (hmid.trans (h3.trans
    (PseudoDoubleFunctor.mapSq_heq F rfl (Category.id_comp g) (Category.comp_id g) rfl C.vComp_eq)))
  exact (vCompSq_heq rfl rfl rfl (Category.id_comp _).symm (Category.id_comp _).symm
    (Category.comp_id _).symm (Category.comp_id _).symm (castSq_heq _ _ _ _ _ : HEq u₁ _)
    (castSq_heq _ _ _ _ _ : HEq c₁ _)).trans ((vCompSq_assoc (F.proIdIso a).inv umid
    (vCompSq cmid pb)).trans ((vCompSq_heq rfl rfl rfl rfl rfl (Category.id_comp _) (congrArg
    (F.mapVer g ≫ ·) (Category.id_comp _)) (HEq.refl _) (vComp_mid_cancel_heq (Category.id_comp _)
    (Category.comp_id _) umid cmid (F.mapSq (hIdSq g)) pb h3')).trans (F.mapSq_hIdSq g)))
private lemma mapCompanion_hComp_clean {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {E : Type u'} [StrictDoubleCategory.{w', v₁', v₂'} E] (F : PseudoDoubleFunctor D E) {a b : D}
    {f : Pro a b} {g : a ⟶ b} (C : DoubleCompanion f g) :
    let umid : Sq (D := E) (F.mapPro (hId a)) (𝟙 (F.obj a)) (F.mapVer g) (F.mapPro f) :=
      castSq (hId_hComp _) rfl rfl (hId_hComp _) (hCompSq (F.verIdIso a).inv (F.mapSq C.unit))
    let cmid : Sq (D := E) (F.mapPro f) (F.mapVer g) (𝟙 (F.obj b)) (F.mapPro (hId b)) :=
      castSq (hComp_hId _) rfl rfl (hComp_hId _) (hCompSq (F.mapSq C.counit) (F.verIdIso b).hom)
    let u₁ : Sq (D := E) (hId (F.obj a)) (𝟙 (F.obj a)) (F.mapVer g) (F.mapPro f) :=
      castSq rfl (Category.id_comp _) (Category.id_comp _) rfl (vCompSq (F.proIdIso a).inv umid)
    let c₁ : Sq (D := E) (F.mapPro f) (F.mapVer g) (𝟙 (F.obj b)) (hId (F.obj b)) :=
      castSq rfl (Category.comp_id _) (Category.comp_id _) rfl (vCompSq cmid (F.proIdIso b).hom)
    HEq (hCompSq u₁ c₁) (vIdSq (F.mapPro f)) := by
  intro umid cmid u₁ c₁
  let umid' : Sq (D := E) (hId (F.obj a)) (F.mapVer (𝟙 a)) (F.mapVer g) (F.mapPro f) := castSq
    rfl (Category.id_comp _) (Category.id_comp _) rfl (vCompSq (F.proIdIso a).inv (F.mapSq C.unit))
  let cmid' : Sq (D := E) (F.mapPro f) (F.mapVer g) (F.mapVer (𝟙 b)) (hId (F.obj b)) := castSq
    rfl (Category.comp_id _) (Category.comp_id _) rfl (vCompSq (F.mapSq C.counit)
    (F.proIdIso b).hom)
  let u₁' : Sq (D := E) (hId (F.obj a)) (𝟙 (F.obj a)) (F.mapVer g) (F.mapPro f) :=
    castSq (hId_hComp _) rfl rfl (hId_hComp _) (hCompSq (F.verIdIso a).inv umid')
  let c₁' : Sq (D := E) (F.mapPro f) (F.mapVer g) (𝟙 (F.obj b)) (hId (F.obj b)) :=
    castSq (hComp_hId _) rfl rfl (hComp_hId _) (hCompSq cmid' (F.verIdIso b).hom)
  have hUeq : HEq u₁ u₁' := vComp_hComp_swap_left (F.proIdIso a).inv (F.verIdIso a).inv
    (F.mapSq C.unit) (castSq_heq _ _ _ _ _) (castSq_heq _ _ _ _ _) (castSq_heq _ _ _ _ _)
    (castSq_heq _ _ _ _ _)
  have hCeq : HEq c₁ c₁' := vComp_hComp_swap_right (F.mapSq C.counit) (F.verIdIso b).hom
    (F.proIdIso b).hom (castSq_heq _ _ _ _ _) (castSq_heq _ _ _ _ _) (castSq_heq _ _ _ _ _)
    (castSq_heq _ _ _ _ _)
  exact (hCompSq_heq rfl rfl rfl rfl rfl rfl rfl hUeq hCeq).trans (mapCompanion_vComp_clean
    F.transpose (⟨C.unit, C.counit, C.hComp_eq, C.vComp_eq⟩ : DoubleCompanion (D :=
    TransposeDouble D) (a := TransposeDouble.mk a) (b := TransposeDouble.mk b) g f))
/-- Every `PseudoDoubleFunctor` preserves companions. -/
def PseudoDoubleFunctor.mapCompanion {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {E : Type u'} [StrictDoubleCategory.{w', v₁', v₂'} E] (F : PseudoDoubleFunctor D E) {a b : D}
    {f : Pro a b} {g : a ⟶ b} (C : DoubleCompanion f g) :
    DoubleCompanion (F.mapPro f) (F.mapVer g) where
  unit := castSq rfl (Category.id_comp _) (Category.id_comp _) rfl (vCompSq (F.proIdIso a).inv
    (castSq (hId_hComp _) rfl rfl (hId_hComp _) (hCompSq (F.verIdIso a).inv (F.mapSq C.unit))))
  counit := castSq rfl (Category.comp_id _) (Category.comp_id _) rfl (vCompSq
    (castSq (hComp_hId _) rfl rfl (hComp_hId _) (hCompSq (F.mapSq C.counit) (F.verIdIso b).hom))
    (F.proIdIso b).hom)
  vComp_eq := mapCompanion_vComp_clean F C; hComp_eq := mapCompanion_hComp_clean F C
/-- Every `PseudoDoubleFunctor` preserves conjoints (dual to `mapCompanion` via `horOp`). -/
def PseudoDoubleFunctor.mapConjoint {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {E : Type u'} [StrictDoubleCategory.{w', v₁', v₂'} E] (F : PseudoDoubleFunctor D E) {a b : D}
    {f : Pro a b} {g : b ⟶ a} (C : DoubleConjoint f g) :
    DoubleConjoint (F.mapPro f) (F.mapVer g) :=
  (F.horOp.mapCompanion C.toHorOpCompanion).toHorOpConjoint
/-- A horizontally contravariant, vertically covariant pseudo double functor
`F : PseudoDoubleFunctor (HorOpDouble D) E` sends conjoints in `D` to companions in `E`. -/
def PseudoDoubleFunctor.mapHorOpConjointToCompanion {D : Type u} [StrictDoubleCategory.{w, v₁, v₂}
    D] {E : Type u'} [StrictDoubleCategory.{w', v₁', v₂'} E] (F : PseudoDoubleFunctor
    (HorOpDouble D) E) {a b : D} {f : Pro a b} {g : b ⟶ a} (C : DoubleConjoint f g) :
    DoubleCompanion (D := E) (a := F.obj (HorOpDouble.mk b)) (b := F.obj (HorOpDouble.mk a))
    (F.mapPro f) (F.mapVer g) := F.mapCompanion C.toHorOpCompanion
end ConjointsAndCompanions
/-! ### 4. Vertical Tabulators -/
section VerticalTabulators
/-- A vertical tabulator cone for `f : Pro a b` in a strict double category `D`. -/
structure VerticalTabulatorCone {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {a b : D} (f : Pro a b) where
  /-- Apex object of the vertical tabulator cone. -/ pt : D
  /-- First vertical projection `pt ⟶ a`. -/ π₀ : pt ⟶ a
  /-- Second vertical projection `pt ⟶ b`. -/ π₁ : pt ⟶ b
  /-- Universal square `cell : Sq (hId pt) π₀ π₁ f`. -/ cell : Sq (hId pt) π₀ π₁ f
/-- Universal property of a vertical tabulator `T : VerticalTabulatorCone f` (Paré 2011,
Definition 3.21): 1-cell universal property (`uniq_lift`) and 2-cell tetrahedron property
(`uniq_liftSq`). -/
structure IsVerticalTabulator {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {a b : D} {f : Pro a b} (T : VerticalTabulatorCone f) : Prop where
  /-- 1-cell universal property for squares `Sq (hId c) u v f`. -/
  uniq_lift : ∀ {c : D} {u : c ⟶ a} {v : c ⟶ b} (_φ : Sq (hId c) u v f),
    ∃! k : c ⟶ T.pt, k ≫ T.π₀ = u ∧ k ≫ T.π₁ = v ∧ HEq (vCompSq (hIdSq k) T.cell) _φ
  /-- 2-cell tetrahedron property for compatible pairs `(γ, κ)`. -/
  uniq_liftSq : ∀ {c₁ c₂ : D} {h : Pro c₁ c₂} {u₁ : c₁ ⟶ a} {v₁ : c₁ ⟶ b} {u₂ : c₂ ⟶ a}
    {v₂ : c₂ ⟶ b} {φ₁ : Sq (hId c₁) u₁ v₁ f} {φ₂ : Sq (hId c₂) u₂ v₂ f}
    (k₁ : c₁ ⟶ T.pt) (k₂ : c₂ ⟶ T.pt), k₁ ≫ T.π₀ = u₁ → k₁ ≫ T.π₁ = v₁ →
    HEq (vCompSq (hIdSq k₁) T.cell) φ₁ → k₂ ≫ T.π₀ = u₂ → k₂ ≫ T.π₁ = v₂ →
    HEq (vCompSq (hIdSq k₂) T.cell) φ₂ → ∀ (γ : Sq h u₁ u₂ (hId a)) (κ : Sq h v₁ v₂ (hId b)),
    HEq (hCompSq γ φ₂) (hCompSq φ₁ κ) → ∃! θ : Sq h k₁ k₂ (hId T.pt),
      HEq (vCompSq θ (hIdSq T.π₀)) γ ∧ HEq (vCompSq θ (hIdSq T.π₁)) κ
namespace IsVerticalTabulator
variable {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
  {a b : D} {f : Pro a b} {T : VerticalTabulatorCone f}
/-- The unique 1-cell lift `c ⟶ T.pt` induced by a square `φ : Sq (hId c) u v f`. -/
noncomputable def lift (hT : IsVerticalTabulator T) {c : D} {u : c ⟶ a} {v : c ⟶ b}
    (φ : Sq (hId c) u v f) : c ⟶ T.pt := (hT.uniq_lift φ).choose
lemma lift_π₀ (hT : IsVerticalTabulator T) {c : D} {u : c ⟶ a} {v : c ⟶ b}
    (φ : Sq (hId c) u v f) : hT.lift φ ≫ T.π₀ = u := (hT.uniq_lift φ).choose_spec.1.1
lemma lift_π₁ (hT : IsVerticalTabulator T) {c : D} {u : c ⟶ a} {v : c ⟶ b}
    (φ : Sq (hId c) u v f) : hT.lift φ ≫ T.π₁ = v := (hT.uniq_lift φ).choose_spec.1.2.1
lemma lift_fac (hT : IsVerticalTabulator T) {c : D} {u : c ⟶ a} {v : c ⟶ b}
    (φ : Sq (hId c) u v f) : HEq (vCompSq (hIdSq (hT.lift φ)) T.cell) φ :=
  (hT.uniq_lift φ).choose_spec.1.2.2
lemma lift_uniq (hT : IsVerticalTabulator T) {c : D} {u : c ⟶ a} {v : c ⟶ b}
    (φ : Sq (hId c) u v f) (k : c ⟶ T.pt) (h₀ : k ≫ T.π₀ = u) (h₁ : k ≫ T.π₁ = v)
    (hφ : HEq (vCompSq (hIdSq k) T.cell) φ) : k = hT.lift φ :=
  (hT.uniq_lift φ).choose_spec.2 k ⟨h₀, h₁, hφ⟩
private lemma liftSq_spec (hT : IsVerticalTabulator T) {c₁ c₂ : D} {h : Pro c₁ c₂} {u₁ : c₁ ⟶ a}
    {v₁ : c₁ ⟶ b} {u₂ : c₂ ⟶ a} {v₂ : c₂ ⟶ b} {φ₁ : Sq (hId c₁) u₁ v₁ f} {φ₂ : Sq (hId c₂) u₂
    v₂ f} (γ : Sq h u₁ u₂ (hId a)) (κ : Sq h v₁ v₂ (hId b)) (hc : HEq (hCompSq γ φ₂)
    (hCompSq φ₁ κ)) : ∃! θ : Sq h (hT.lift φ₁) (hT.lift φ₂) (hId T.pt),
      HEq (vCompSq θ (hIdSq T.π₀)) γ ∧ HEq (vCompSq θ (hIdSq T.π₁)) κ := hT.uniq_liftSq
  (hT.lift φ₁) (hT.lift φ₂) (hT.lift_π₀ φ₁) (hT.lift_π₁ φ₁) (hT.lift_fac φ₁) (hT.lift_π₀ φ₂)
  (hT.lift_π₁ φ₂) (hT.lift_fac φ₂) γ κ hc
/-- The unique 2-cell lift `Sq h (hT.lift φ₁) (hT.lift φ₂) (hId T.pt)` induced by `(γ, κ)`. -/
noncomputable def liftSq (hT : IsVerticalTabulator T) {c₁ c₂ : D} {h : Pro c₁ c₂} {u₁ : c₁ ⟶ a}
    {v₁ : c₁ ⟶ b} {u₂ : c₂ ⟶ a} {v₂ : c₂ ⟶ b} {φ₁ : Sq (hId c₁) u₁ v₁ f} {φ₂ : Sq (hId c₂) u₂
    v₂ f} (γ : Sq h u₁ u₂ (hId a)) (κ : Sq h v₁ v₂ (hId b)) (hcompat : HEq (hCompSq γ φ₂)
    (hCompSq φ₁ κ)) : Sq h (hT.lift φ₁) (hT.lift φ₂) (hId T.pt) :=
      (hT.liftSq_spec γ κ hcompat).choose
lemma liftSq_π₀ (hT : IsVerticalTabulator T) {c₁ c₂ : D} {h : Pro c₁ c₂} {u₁ : c₁ ⟶ a} {v₁ : c₁
    ⟶ b} {u₂ : c₂ ⟶ a} {v₂ : c₂ ⟶ b} {φ₁ : Sq (hId c₁) u₁ v₁ f} {φ₂ : Sq (hId c₂) u₂ v₂ f}
    (γ : Sq h u₁ u₂ (hId a)) (κ : Sq h v₁ v₂ (hId b)) (hcompat : HEq (hCompSq γ φ₂)
    (hCompSq φ₁ κ)) : HEq (vCompSq (hT.liftSq γ κ hcompat) (hIdSq T.π₀)) γ :=
  (hT.liftSq_spec γ κ hcompat).choose_spec.1.1
lemma liftSq_π₁ (hT : IsVerticalTabulator T) {c₁ c₂ : D} {h : Pro c₁ c₂} {u₁ : c₁ ⟶ a} {v₁ : c₁
    ⟶ b} {u₂ : c₂ ⟶ a} {v₂ : c₂ ⟶ b} {φ₁ : Sq (hId c₁) u₁ v₁ f} {φ₂ : Sq (hId c₂) u₂ v₂ f}
    (γ : Sq h u₁ u₂ (hId a)) (κ : Sq h v₁ v₂ (hId b)) (hcompat : HEq (hCompSq γ φ₂)
    (hCompSq φ₁ κ)) : HEq (vCompSq (hT.liftSq γ κ hcompat) (hIdSq T.π₁)) κ :=
  (hT.liftSq_spec γ κ hcompat).choose_spec.1.2
private lemma uniqueIso_comp_eq {T T' : VerticalTabulatorCone f} (hT : IsVerticalTabulator T)
    (hT' : IsVerticalTabulator T') : hT'.lift T.cell ≫ hT.lift T'.cell = 𝟙 T.pt :=
  (hT.lift_uniq T.cell (hT'.lift T.cell ≫ hT.lift T'.cell)
    (by rw [Category.assoc, hT.lift_π₀, hT'.lift_π₀]) (by rw [Category.assoc, hT.lift_π₁,
      hT'.lift_π₁]) ((vCompSq_heq rfl rfl rfl rfl rfl rfl rfl (heq_of_eq (hIdSq_comp _ _))
      (HEq.refl _)).trans ((vCompSq_assoc (hIdSq (hT'.lift T.cell)) (hIdSq (hT.lift T'.cell))
        T.cell).trans ((vCompSq_heq rfl rfl rfl rfl rfl (hT.lift_π₀ T'.cell) (hT.lift_π₁ T'.cell)
        (HEq.refl _) (hT.lift_fac T'.cell)).trans (hT'.lift_fac T.cell))))).trans
    (hT.lift_uniq T.cell (𝟙 T.pt) (Category.id_comp _) (Category.id_comp _)
      ((vCompSq_heq rfl rfl rfl rfl rfl rfl rfl (heq_of_eq (hIdSq_id T.pt))
        (HEq.refl _)).trans (vIdSq_vCompSq _))).symm
/-- Essential uniqueness of vertical tabulators: any two vertical tabulators of `f` are
canonically vertically isomorphic. -/
noncomputable def uniqueIso {T' : VerticalTabulatorCone f} (hT : IsVerticalTabulator T)
    (hT' : IsVerticalTabulator T') : T.pt ≅ T'.pt where
  hom := hT'.lift T.cell; inv := hT.lift T'.cell
  hom_inv_id := uniqueIso_comp_eq hT hT'; inv_hom_id := uniqueIso_comp_eq hT' hT
end IsVerticalTabulator
end VerticalTabulators
end CategoryTheory
