module

public import PaperLib.CategoryTheory.Abelian.LocallyFinite.SubobjectAB5
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products

import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory

/-!
# Outgoing Morphism Preorders, Functor-Category Subobjects, and Free Copower Representations

This module develops the general categorical infrastructure for free copower representation functors
`freeRepFunctor C B x : B ⥤ (C ⥤ B)` and subobject lattices in functor categories `C ⥤ B`:

1. **Left-divisibility preorder on outgoing morphisms (`CategoryTheory.OutMor`)**: equips
   `OutMor C x := Σ y : C, (x ⟶ y)` with the canonical left-divisibility preorder
   (`p ≤ q ↔ ∃ χ : q.1 ⟶ p.1, q.2 ≫ χ = p.2`) and top element `⟨x, 𝟙 x⟩`.
2. **Pointwise subobject lattice API and Grothendieck functor categories**: constructs the
   componentwise evaluation order embedding `Subobject.evalOrderEmbedding` on
   `Subobject (F : C ⥤ B)`, transfers `HasSubobjectLUB` and `HasSubobjectAB5` from `B` to
   `C ⥤ B`, and proves that evaluation preserves all subobject least upper bounds.
3. **Free copower representation functors and adjunction (`\label{eq:adj}`, `\label{le:gen}`)**:
   defines `freeRepFunctor C B x`, canonical coproduct inclusions `freeRepIncl`, the adjunction
   `freeRepAdjunction C B x : freeRepFunctor C B x ⊣ (evaluation C B).obj x`, separation transfer
   to `C ⥤ B`, and the Grothendieck abelian instance `IsGrothendieckAbelian.{w} (C ⥤ B)` for
   small `C : Type w`.
4. **Finite generation and finite length (`\label{le:fg}`)**: defines split-monic summand subobjects
   `subCoprod`, proves that `freeRepFunctor C B x` preserves `IsFGObject`, and proves that when
   `Finite (OutMor C x)`, `freeRepFunctor C B x` sends finite-length objects in `B` to
   finite-length objects in `C ⥤ B`.

## Main declarations

- `CategoryTheory.OutMor`, `CategoryTheory.OutMor.instPreorder`, `CategoryTheory.OutMor.le_iff`,
  `CategoryTheory.OutMor.comp_le`, `CategoryTheory.OutMor.instOrderTop`
- `CategoryTheory.Subobject.eval`, `CategoryTheory.Subobject.eval_inf`,
  `CategoryTheory.Subobject.evalOrderEmbedding`, `CategoryTheory.Subobject.ofEvalFamily`,
  `CategoryTheory.Subobject.eval_ofEvalFamily`,
  `CategoryTheory.Subobject.map_pullback_arrow_eq_inf`, `CategoryTheory.Subobject.map_arrow_inf`,
  `CategoryTheory.instHasSubobjectLUBFunctor`,
  `CategoryTheory.Subobject.isLUB_iff_forall_eval_isLUB`,
  `CategoryTheory.instHasSubobjectAB5Functor`
- `CategoryTheory.Abelian.freeRepFunctor`, `CategoryTheory.Abelian.freeRepIncl`,
  `CategoryTheory.Abelian.freeRepAdjunction`, `CategoryTheory.Abelian.isSeparating_freeRepFunctor`,
  `CategoryTheory.Abelian.isSeparating_freeRepFunctor_family`,
  `CategoryTheory.Abelian.instIsGrothendieckAbelianFunctor`,
  `CategoryTheory.Abelian.isGrothendieckAbelian_functor_of_univLE`
- `CategoryTheory.Abelian.subCoprod`, `CategoryTheory.Abelian.isFGObject_freeRepFunctor_obj`,
  `CategoryTheory.Abelian.isFiniteLengthObject_freeRepFunctor_obj_of_finite_outMor`
-/

@[expose] public section

universe w v u u_c v_c u_b v_b

open CategoryTheory CategoryTheory.Limits Opposite ZeroObject

namespace CategoryTheory

/-! ### Left-divisibility preorder on outgoing morphisms -/

section OutMor

variable {C : Type u_c} [Category.{v_c} C] {x : C}

/-- The type `Σ y : C, (x ⟶ y)` of all morphisms in `C` with domain `x`. -/
def OutMor (C : Type u_c) [Category.{v_c} C] (x : C) : Type max u_c v_c :=
  Σ y : C, (x ⟶ y)

namespace OutMor

/-- Construct an element of `OutMor C x` from a target object `y` and morphism `φ : x ⟶ y`. -/
abbrev mk (y : C) (φ : x ⟶ y) : OutMor C x := ⟨y, φ⟩

/-- Extensionality for `OutMor C x`. -/
theorem ext {p q : OutMor C x} (h₁ : p.1 = q.1) (h₂ : p.2 ≫ eqToHom h₁ = q.2) : p = q := by
  rcases p with ⟨y₁, φ₁⟩
  rcases q with ⟨y₂, φ₂⟩
  dsimp at h₁ h₂
  subst h₁
  simp only [eqToHom_refl, Category.comp_id] at h₂
  rw [h₂]

/-- Equivalence between `OutMor C x` and the sigma type `Σ y : C, (x ⟶ y)`. -/
def equivSigma (C : Type u_c) [Category.{v_c} C] (x : C) :
    OutMor C x ≃ Σ y : C, (x ⟶ y) :=
  Equiv.refl _

lemma equivSigma_def (C : Type u_c) [Category.{v_c} C] (x : C) :
    equivSigma C x = Equiv.refl _ := rfl

@[simp, grind =]
lemma equivSigma_apply (p : OutMor C x) : equivSigma C x p = p := rfl

@[simp, grind =]
lemma equivSigma_symm_apply (p : Σ y : C, (x ⟶ y)) : (equivSigma C x).symm p = p := rfl

/-- Canonical left-divisibility preorder on `OutMor C x`: `p ≤ q` means `q` left-divides `p`,
i.e., `∃ χ : q.1 ⟶ p.1, q.2 ≫ χ = p.2`. -/
instance instPreorder : Preorder (OutMor C x) where
  le p q := ∃ χ : q.1 ⟶ p.1, q.2 ≫ χ = p.2
  le_refl p := ⟨𝟙 p.1, Category.comp_id p.2⟩
  le_trans _ _ _ hpq hqr :=
    let ⟨χ₁, h₁⟩ := hpq
    let ⟨χ₂, h₂⟩ := hqr
    ⟨χ₂ ≫ χ₁, by rw [← Category.assoc, h₂, h₁]⟩

/-- Characterization of `≤` in `OutMor C x` as left-divisibility `q.2 ≫ χ = p.2`. -/
@[simp, grind =]
theorem le_iff {p q : OutMor C x} : p ≤ q ↔ ∃ χ : q.1 ⟶ p.1, q.2 ≫ χ = p.2 := Iff.rfl

/-- Characterization of `<` in `OutMor C x`. -/
@[simp, grind =]
theorem lt_iff {p q : OutMor C x} :
    p < q ↔ (∃ χ : q.1 ⟶ p.1, q.2 ≫ χ = p.2) ∧ ¬ ∃ χ : p.1 ⟶ q.1, p.2 ≫ χ = q.2 :=
  Iff.rfl

/-- Postcomposition produces a smaller or equal element in `OutMor C x`. -/
theorem comp_le {y z : C} (φ : x ⟶ y) (χ : y ⟶ z) :
    OutMor.mk z (φ ≫ χ) ≤ OutMor.mk y φ :=
  ⟨χ, rfl⟩

/-- `⟨x, 𝟙 x⟩` is the top element of `OutMor C x`. -/
instance instOrderTop : OrderTop (OutMor C x) where
  top := ⟨x, 𝟙 x⟩
  le_top p := ⟨p.2, Category.id_comp p.2⟩

@[simp]
theorem top_eq : (⊤ : OutMor C x) = OutMor.mk x (𝟙 x) := rfl

end OutMor

end OutMor

/-! ### Functor-category subobject lattice helpers -/

section FunctorSubobject

variable {C : Type u_c} [Category.{v_c} C] {B : Type u_b} [Category.{v_b} B]

section Pullbacks

variable [HasPullbacks B]

/-- Componentwise evaluation `Subobject F →o Subobject (F.obj y)` on a functor category `C ⥤ B`. -/
noncomputable def Subobject.eval (F : C ⥤ B) (y : C) : Subobject F →o Subobject (F.obj y) where
  toFun S := Subobject.mk (S.arrow.app y)
  monotone' _ _ h := Subobject.mk_le_mk_of_comm ((Subobject.ofLE _ _ h).app y)
    (congr_app (Subobject.ofLE_arrow h) y)

lemma Subobject.eval_def (F : C ⥤ B) (y : C) (S : Subobject F) :
    Subobject.eval F y S = Subobject.mk (S.arrow.app y) := rfl

theorem Subobject.eval_apply (F : C ⥤ B) (y : C) (S : Subobject F) :
    Subobject.eval F y S = Subobject.mk (S.arrow.app y) := rfl

@[simp, grind =]
theorem Subobject.eval_top (F : C ⥤ B) (y : C) :
    Subobject.eval F y ⊤ = ⊤ := by
  rw [Subobject.eval_apply]
  exact (Subobject.isIso_iff_mk_eq_top ((⊤ : Subobject F).arrow.app y)).mp inferInstance

/-- Componentwise subobject evaluation commutes with binary intersections `⊓`. -/
@[simp, grind =]
theorem Subobject.eval_inf (F : C ⥤ B) (y : C) (S T : Subobject F) :
    Subobject.eval F y (S ⊓ T) = Subobject.eval F y S ⊓ Subobject.eval F y T := by
  refine le_antisymm (_root_.le_inf
      ((Subobject.eval F y).monotone (_root_.inf_le_left (a := S) (b := T)))
      ((Subobject.eval F y).monotone (_root_.inf_le_right (a := S) (b := T)))) ?_
  have hpb := ((evaluation C B).obj y).map_isPullback (Subobject.inf_isPullback S T)
  let W := Subobject.eval F y S ⊓ Subobject.eval F y T
  have hfacL : (Subobject.mk (S.arrow.app y)).Factors W.arrow :=
    Subobject.inf_arrow_factors_left _ _
  have hfacR : (Subobject.mk (T.arrow.app y)).Factors W.arrow :=
    Subobject.inf_arrow_factors_right _ _
  let uL : (W : B) ⟶ (S : C ⥤ B).obj y :=
    (Subobject.mk (S.arrow.app y)).factorThru W.arrow hfacL ≫
      (Subobject.underlyingIso (S.arrow.app y)).hom
  let uR : (W : B) ⟶ (T : C ⥤ B).obj y :=
    (Subobject.mk (T.arrow.app y)).factorThru W.arrow hfacR ≫
      (Subobject.underlyingIso (T.arrow.app y)).hom
  have hcond : uL ≫ S.arrow.app y = uR ≫ T.arrow.app y := by
    dsimp [uL, uR]
    rw [Category.assoc, Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk,
      Subobject.underlyingIso_hom_comp_eq_mk, Subobject.factorThru_arrow,
      Subobject.factorThru_arrow]
  let l : (W : B) ⟶ ((S ⊓ T : Subobject F) : C ⥤ B).obj y := hpb.lift uL uR hcond
  have hl' : l ≫ ((S ⊓ T).ofLE S _root_.inf_le_left).app y = uL := hpb.lift_fst uL uR hcond
  have hl : l ≫ (S ⊓ T).arrow.app y = W.arrow := by
    calc
      l ≫ (S ⊓ T).arrow.app y
          = l ≫ (Subobject.ofLE (S ⊓ T) S _root_.inf_le_left).app y ≫ S.arrow.app y := by
            rw [← NatTrans.comp_app, Subobject.ofLE_arrow]
      _ = uL ≫ S.arrow.app y := by rw [← Category.assoc, hl']
      _ = W.arrow := by
            dsimp [uL]
            rw [Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk, Subobject.factorThru_arrow]
  exact Subobject.le_mk_of_comm l hl

end Pullbacks

section AbelianSubobject

variable [Abelian B]

@[simp, grind =]
theorem Subobject.eval_bot (F : C ⥤ B) (y : C) :
    Subobject.eval F y ⊥ = ⊥ := by
  have hzero : IsZero (((⊥ : Subobject F) : C ⥤ B).obj y) :=
    ((evaluation C B).obj y).map_isZero
      (IsZero.of_iso (isZero_zero (C ⥤ B)) Subobject.botCoeIsoZero)
  rw [Subobject.eval_apply]
  exact le_bot_iff.mp (Subobject.mk_le_of_comm (hzero.to_ ((⊥ : Subobject (F.obj y)) : B))
    (hzero.eq_of_src _ _))

/-- Componentwise evaluation defines an order embedding
`Subobject F ↪o ∀ y : C, Subobject (F.obj y)` when `B` is abelian. -/
noncomputable def Subobject.evalOrderEmbedding (F : C ⥤ B) :
    Subobject F ↪o ∀ y : C, Subobject (F.obj y) where
  toFun S y := Subobject.eval F y S
  inj' S T h := le_antisymm
    (Subobject.le_of_comm
      { app y := Subobject.ofMkLEMk (S.arrow.app y) (T.arrow.app y)
          (by simpa [Subobject.eval_apply] using (congrFun h y).le)
        naturality y z ω := by
          rw [← cancel_mono (T.arrow.app z)]
          simp only [Category.assoc, Subobject.ofMkLEMk_comp, NatTrans.naturality]
          rw [← Category.assoc, Subobject.ofMkLEMk_comp] }
      (NatTrans.ext (funext fun y ↦ Subobject.ofMkLEMk_comp _)))
    (Subobject.le_of_comm
      { app y := Subobject.ofMkLEMk (T.arrow.app y) (S.arrow.app y)
          (by simpa [Subobject.eval_apply] using (congrFun h y).ge)
        naturality y z ω := by
          rw [← cancel_mono (S.arrow.app z)]
          simp only [Category.assoc, Subobject.ofMkLEMk_comp, NatTrans.naturality]
          rw [← Category.assoc, Subobject.ofMkLEMk_comp] }
      (NatTrans.ext (funext fun y ↦ Subobject.ofMkLEMk_comp _)))
  map_rel_iff' {S T} :=
    ⟨fun h ↦ Subobject.le_of_comm
      { app y := Subobject.ofMkLEMk (S.arrow.app y) (T.arrow.app y)
          (by simpa [Subobject.eval_apply] using h y)
        naturality y z ω := by
          rw [← cancel_mono (T.arrow.app z)]
          simp only [Category.assoc, Subobject.ofMkLEMk_comp, NatTrans.naturality]
          rw [← Category.assoc, Subobject.ofMkLEMk_comp] }
      (NatTrans.ext (funext fun y ↦ Subobject.ofMkLEMk_comp _)),
     fun h y ↦ (Subobject.eval F y).monotone h⟩

@[simp, grind =]
theorem Subobject.evalOrderEmbedding_apply (F : C ⥤ B) (S : Subobject F) (y : C) :
    Subobject.evalOrderEmbedding F S y = Subobject.eval F y S := rfl

theorem Subobject.le_iff_eval_le (F : C ⥤ B) {S T : Subobject F} :
    S ≤ T ↔ ∀ y : C, Subobject.eval F y S ≤ Subobject.eval F y T :=
  (Subobject.evalOrderEmbedding F).le_iff_le.symm

theorem Subobject.eq_iff_eval_eq (F : C ⥤ B) {S T : Subobject F} :
    S = T ↔ ∀ y : C, Subobject.eval F y S = Subobject.eval F y T :=
  ((Subobject.evalOrderEmbedding F).inj).symm.trans funext_iff

/-- Pushing forward the pullback of `A` along `T.arrow` equals `A ⊓ T`. -/
theorem Subobject.map_pullback_arrow_eq_inf {Y : B} (A T : Subobject Y) :
    (Subobject.map T.arrow).obj ((Subobject.pullback T.arrow).obj A) = A ⊓ T := by
  let P := (Subobject.pullback T.arrow).obj A
  change (Subobject.map T.arrow).obj P = A ⊓ T
  rw [← Subobject.mk_arrow P, Subobject.map_mk]
  refine le_antisymm (_root_.le_inf ?_ ?_) ?_
  · rw [Subobject.mk_le_iff_factors, ← (Subobject.isPullback T.arrow A).w]
    exact Subobject.factors_comp_arrow _
  · exact Subobject.mk_le_of_comm P.arrow rfl
  · let k : ((A ⊓ T : Subobject Y) : B) ⟶ (P : B) :=
      (Subobject.isPullback T.arrow A).lift (Subobject.ofLE (A ⊓ T) A _root_.inf_le_left)
        (Subobject.ofLE (A ⊓ T) T _root_.inf_le_right) (by simp)
    have hk : k ≫ P.arrow ≫ T.arrow = (A ⊓ T).arrow := by
      rw [← Category.assoc, (Subobject.isPullback T.arrow A).lift_snd, Subobject.ofLE_arrow]
    exact Subobject.le_mk_of_comm k hk

/-- `Subobject.map f` reflects as well as preserves order when `f` is monomorphic. -/
@[simp]
theorem Subobject.map_le_map_iff {X Y : B} (f : X ⟶ Y) [Mono f] (U V : Subobject X) :
    (Subobject.map f).obj U ≤ (Subobject.map f).obj V ↔ U ≤ V :=
  ⟨fun h ↦ by
    have := (Subobject.pullback f).monotone h
    simpa only [Subobject.pullback_map_self] using this,
   fun h ↦ (Subobject.map f).monotone h⟩

/-- `Subobject.map T.arrow` preserves binary meets. -/
theorem Subobject.map_arrow_inf {Y : B} (T : Subobject Y) (U V : Subobject (T : B)) :
    (Subobject.map T.arrow).obj (U ⊓ V) =
      (Subobject.map T.arrow).obj U ⊓ (Subobject.map T.arrow).obj V := by
  refine le_antisymm (_root_.le_inf ((Subobject.map T.arrow).monotone _root_.inf_le_left)
    ((Subobject.map T.arrow).monotone _root_.inf_le_right)) ?_
  have hUT : (Subobject.map T.arrow).obj U ≤ T := by
    rw [← Subobject.mk_arrow U, Subobject.map_mk]
    exact Subobject.mk_le_of_comm U.arrow rfl
  have hleT : (Subobject.map T.arrow).obj U ⊓ (Subobject.map T.arrow).obj V ≤ T :=
    _root_.inf_le_left.trans hUT
  let Z := (Subobject.pullback T.arrow).obj
    ((Subobject.map T.arrow).obj U ⊓ (Subobject.map T.arrow).obj V)
  have hmapZ : (Subobject.map T.arrow).obj Z =
      (Subobject.map T.arrow).obj U ⊓ (Subobject.map T.arrow).obj V := by
    rw [Subobject.map_pullback_arrow_eq_inf, inf_of_le_left hleT]
  rw [← hmapZ, Subobject.map_le_map_iff, le_inf_iff, ← Subobject.map_le_map_iff T.arrow,
    ← Subobject.map_le_map_iff T.arrow, hmapZ]
  exact ⟨_root_.inf_le_left, _root_.inf_le_right⟩

/-- In any object with `HasSubobjectLUB Z`, every subset of `Subobject Z` admits a greatest lower
bound. -/
theorem Subobject.exists_isGLB_of_hasSubobjectLUB {D : Type*} [Category* D] {Z : D}
    [HasSubobjectLUB Z] (𝒮 : Set (Subobject Z)) :
    ∃ U : Subobject Z, IsGLB 𝒮 U := by
  obtain ⟨U, hU⟩ := HasSubobjectLUB.exists_isLUB {b : Subobject Z | ∀ s ∈ 𝒮, b ≤ s}
  exact ⟨U, ⟨fun s hs ↦ hU.2 fun _ hb ↦ hb s hs, fun _ hb ↦ hU.1 hb⟩⟩

/-- Functor underlying a natural evaluation family of subobjects `U : ∀ y : C, Subobject (F.obj y)`.
-/
noncomputable def Subobject.ofEvalFamilyObj {F : C ⥤ B} (U : ∀ y : C, Subobject (F.obj y))
    (hnat : ∀ {y z : C} (ω : y ⟶ z), U y ≤ (Subobject.pullback (F.map ω)).obj (U z)) :
    C ⥤ B where
  obj y := (U y : B)
  map {y z} ω :=
    Subobject.ofLE (U y) ((Subobject.pullback (F.map ω)).obj (U z)) (hnat ω) ≫
      Subobject.pullbackπ (F.map ω) (U z)
  map_id y := by
    rw [← cancel_mono (U y).arrow, Category.id_comp, Category.assoc,
      (Subobject.isPullback (F.map (𝟙 y)) (U y)).w, Subobject.ofLE_arrow_assoc,
      F.map_id, Category.comp_id]
  map_comp {x y z} f g := by
    have hmap : ∀ {a b : C} (ω : a ⟶ b),
        (Subobject.ofLE (U a) ((Subobject.pullback (F.map ω)).obj (U b)) (hnat ω) ≫
          Subobject.pullbackπ (F.map ω) (U b)) ≫ (U b).arrow = (U a).arrow ≫ F.map ω := by
      intro a b ω
      rw [Category.assoc, (Subobject.isPullback (F.map ω) (U b)).w, Subobject.ofLE_arrow_assoc]
    have lhs := hmap (f ≫ g)
    have rhs :
        ((Subobject.ofLE (U x) ((Subobject.pullback (F.map f)).obj (U y)) (hnat f) ≫
            Subobject.pullbackπ (F.map f) (U y)) ≫
          (Subobject.ofLE (U y) ((Subobject.pullback (F.map g)).obj (U z)) (hnat g) ≫
            Subobject.pullbackπ (F.map g) (U z))) ≫ (U z).arrow =
          (U x).arrow ≫ F.map (f ≫ g) := by
      rw [Category.assoc, hmap g, ← Category.assoc, hmap f, Category.assoc, F.map_comp]
    exact (cancel_mono (U z).arrow).mp (lhs.trans rhs.symm)

/-- Monomorphism `Subobject.ofEvalFamilyObj U hnat ⟶ F` from a natural family of subobjects. -/
noncomputable def Subobject.ofEvalFamilyArrow {F : C ⥤ B} (U : ∀ y : C, Subobject (F.obj y))
    (hnat : ∀ {y z : C} (ω : y ⟶ z), U y ≤ (Subobject.pullback (F.map ω)).obj (U z)) :
    Subobject.ofEvalFamilyObj U hnat ⟶ F where
  app y := (U y).arrow
  naturality {_ _} ω := by
    dsimp only [Subobject.ofEvalFamilyObj]
    rw [Category.assoc, (Subobject.isPullback (F.map ω) (U _)).w, Subobject.ofLE_arrow_assoc]

instance Subobject.instMonoOfEvalFamilyArrow {F : C ⥤ B} (U : ∀ y : C, Subobject (F.obj y))
    (hnat : ∀ {y z : C} (ω : y ⟶ z), U y ≤ (Subobject.pullback (F.map ω)).obj (U z)) :
    Mono (Subobject.ofEvalFamilyArrow U hnat) :=
  have (y : C) : Mono ((Subobject.ofEvalFamilyArrow U hnat).app y) :=
    inferInstanceAs (Mono (U y).arrow)
  NatTrans.mono_of_mono_app _

/-- Assemble a natural family `U : ∀ y : C, Subobject (F.obj y)` into a subobject of `F : C ⥤ B`. -/
noncomputable def Subobject.ofEvalFamily {F : C ⥤ B} (U : ∀ y : C, Subobject (F.obj y))
    (hnat : ∀ {y z : C} (ω : y ⟶ z), U y ≤ (Subobject.pullback (F.map ω)).obj (U z)) :
    Subobject F :=
  Subobject.mk (Subobject.ofEvalFamilyArrow U hnat)

@[simp, grind =]
theorem Subobject.eval_ofEvalFamily {F : C ⥤ B} (U : ∀ y : C, Subobject (F.obj y))
    (hnat : ∀ {y z : C} (ω : y ⟶ z), U y ≤ (Subobject.pullback (F.map ω)).obj (U z)) (y : C) :
    Subobject.eval F y (Subobject.ofEvalFamily U hnat) = U y := by
  rw [Subobject.eval_apply]
  dsimp only [Subobject.ofEvalFamily]
  refine (Subobject.mk_eq_mk_of_comm
    ((Subobject.mk (Subobject.ofEvalFamilyArrow U hnat)).arrow.app y) (U y).arrow
    (((evaluation C B).obj y).mapIso
      (Subobject.underlyingIso (Subobject.ofEvalFamilyArrow U hnat))) ?_).trans
      (Subobject.mk_arrow (U y))
  exact congr_app (Subobject.underlyingIso_hom_comp_eq_mk
    (Subobject.ofEvalFamilyArrow U hnat)) y

private lemma exists_functorSubobject_isLUB [∀ Z : B, HasSubobjectLUB Z]
    {F : C ⥤ B} (𝒮 : Set (Subobject F)) :
    ∃ U : Subobject F,
      IsLUB 𝒮 U ∧ ∀ y : C, IsLUB (Subobject.eval F y '' 𝒮) (Subobject.eval F y U) := by
  choose u hu using fun y : C ↦ HasSubobjectLUB.exists_isLUB (Subobject.eval F y '' 𝒮)
  have hnat : ∀ {y z : C} (ω : y ⟶ z), u y ≤ (Subobject.pullback (F.map ω)).obj (u z) := by
    intro y z ω
    refine (hu y).2 ?_
    rintro _ ⟨S, hS, rfl⟩
    let q : (Subobject.mk (S.arrow.app y) : B) ⟶ (u z : B) :=
      (Subobject.underlyingIso (S.arrow.app y)).hom ≫ (S : C ⥤ B).map ω ≫
        (Subobject.underlyingIso (S.arrow.app z)).inv ≫
        Subobject.ofLE (Subobject.mk (S.arrow.app z)) (u z) ((hu z).1 ⟨S, hS, rfl⟩)
    have hq : Subobject.mk (S.arrow.app y) ≤ (Subobject.pullback (F.map ω)).obj (u z) := by
      refine Subobject.le_pullback_of_comm (F.map ω) q ?_
      dsimp [q]
      rw [Category.assoc, Category.assoc, Category.assoc, Subobject.ofLE_arrow]
      have h1 : (Subobject.underlyingIso (S.arrow.app z)).inv ≫
          (Subobject.mk (S.arrow.app z)).arrow = S.arrow.app z :=
        Subobject.underlyingIso_arrow (S.arrow.app z)
      rw [h1, S.arrow.naturality ω]
      have h2 : (Subobject.underlyingIso (S.arrow.app y)).hom ≫ S.arrow.app y =
          (Subobject.mk (S.arrow.app y)).arrow := by simp
      rw [← Category.assoc, h2]
    rwa [← Subobject.eval_apply] at hq
  let U := Subobject.ofEvalFamily u hnat
  have hU_eval (y : C) : Subobject.eval F y U = u y := Subobject.eval_ofEvalFamily u hnat y
  refine ⟨U, ⟨fun S hS ↦ (Subobject.le_iff_eval_le F).mpr fun y ↦ ?_,
    fun T hT ↦ (Subobject.le_iff_eval_le F).mpr fun y ↦ ?_⟩, fun y ↦ hU_eval y ▸ hu y⟩
  · rw [hU_eval y]
    exact (hu y).1 ⟨S, hS, rfl⟩
  · rw [hU_eval y]
    exact (hu y).2 (by rintro _ ⟨S, hS, rfl⟩; exact (Subobject.eval F y).monotone (hT hS))

/-- If every object of `B` satisfies `HasSubobjectLUB`, then every functor `F : C ⥤ B` satisfies
`HasSubobjectLUB`. -/
instance instHasSubobjectLUBFunctor [∀ Z : B, HasSubobjectLUB Z] (F : C ⥤ B) :
    HasSubobjectLUB F where
  exists_isLUB 𝒮 :=
    let ⟨U, hU, _⟩ := exists_functorSubobject_isLUB 𝒮
    ⟨U, hU⟩

/-- Under `[Abelian B]` and `[∀ Z : B, HasSubobjectLUB Z]`, a subobject `U : Subobject F` is the
least upper bound of `𝒮 : Set (Subobject F)` if and only if each evaluation `Subobject.eval F y U`
is the least upper bound of `Subobject.eval F y '' 𝒮`. -/
theorem Subobject.isLUB_iff_forall_eval_isLUB [∀ Z : B, HasSubobjectLUB Z]
    {F : C ⥤ B} {𝒮 : Set (Subobject F)} {U : Subobject F} :
    IsLUB 𝒮 U ↔ ∀ y : C, IsLUB (Subobject.eval F y '' 𝒮) (Subobject.eval F y U) := by
  constructor
  · intro hU y
    obtain ⟨U', hU', heval⟩ := exists_functorSubobject_isLUB 𝒮
    obtain rfl := hU.unique hU'
    exact heval y
  · intro heval
    refine ⟨fun S hS ↦ (Subobject.le_iff_eval_le F).mpr fun y ↦ (heval y).1 ⟨S, hS, rfl⟩,
      fun T hT ↦ (Subobject.le_iff_eval_le F).mpr fun y ↦ (heval y).2 ?_⟩
    rintro _ ⟨S, hS, rfl⟩
    exact (Subobject.eval F y).monotone (hT hS)

/-- Indexed form of `Subobject.isLUB_iff_forall_eval_isLUB`. -/
theorem Subobject.isLUB_range_iff_forall_eval [∀ Z : B, HasSubobjectLUB Z]
    {F : C ⥤ B} {I : Sort*} {s : I → Subobject F} {U : Subobject F} :
    IsLUB (Set.range s) U ↔
      ∀ y : C, IsLUB (Set.range fun i ↦ Subobject.eval F y (s i)) (Subobject.eval F y U) := by
  rw [Subobject.isLUB_iff_forall_eval_isLUB]
  simp_rw [← Set.range_comp']

/-- If `B` is abelian with subobject LUBs and `HasSubobjectAB5 B`, then `C ⥤ B` satisfies
`HasSubobjectAB5`. -/
instance instHasSubobjectAB5Functor [∀ Z : B, HasSubobjectLUB Z] [HasSubobjectAB5 B] :
    HasSubobjectAB5 (C ⥤ B) where
  isLUB_inf {F 𝒮 U} hne hdir hlub T := by
    rw [Subobject.isLUB_iff_forall_eval_isLUB]
    intro y
    have hdir_y : DirectedOn (· ≤ ·) (Subobject.eval F y '' 𝒮) := by
      rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩
      obtain ⟨S₃, hS₃, h₁, h₂⟩ := hdir S₁ hS₁ S₂ hS₂
      exact ⟨Subobject.eval F y S₃, ⟨S₃, hS₃, rfl⟩,
        (Subobject.eval F y).monotone h₁, (Subobject.eval F y).monotone h₂⟩
    have hlub_y := (Subobject.isLUB_iff_forall_eval_isLUB.mp hlub) y
    have hAB5 := HasSubobjectAB5.isLUB_inf (hne.image _) hdir_y hlub_y (Subobject.eval F y T)
    rw [← Subobject.eval_inf] at hAB5
    convert hAB5 using 1
    ext z
    simp only [Set.mem_image, exists_exists_and_eq_and, Subobject.eval_inf]

end AbelianSubobject

end FunctorSubobject

/-! ### Free copower representation functors, adjunction, and separation -/

namespace Abelian

section FreeRepFunctor

variable (C : Type u_c) [Category.{v_c} C] (B : Type u_b) [Category.{v_b} B] [HasCoproducts.{v_c} B]

/-- The **free copower representation functor** `freeRepFunctor C B x : B ⥤ (C ⥤ B)` sending an
object `N : B` to the functor `y ↦ ∐ (_ : x ⟶ y), N`. -/
noncomputable def freeRepFunctor (x : C) : B ⥤ (C ⥤ B) where
  obj N :=
    { obj y := ∐ (fun (_ : x ⟶ y) ↦ N)
      map {y z} ω := Sigma.desc fun φ : x ⟶ y ↦ Sigma.ι (fun _ : x ⟶ z ↦ N) (φ ≫ ω)
      map_id y := Sigma.hom_ext _ _ fun φ ↦ by simp
      map_comp f g := Sigma.hom_ext _ _ fun φ ↦ by simp }
  map {N₁ N₂} f :=
    { app y := Sigma.desc fun φ : x ⟶ y ↦ f ≫ Sigma.ι (fun _ : x ⟶ y ↦ N₂) φ
      naturality y z ω := Sigma.hom_ext _ _ fun φ ↦ by simp }
  map_id N := NatTrans.ext (funext fun y ↦ Sigma.hom_ext _ _ fun φ ↦ by simp)
  map_comp f g := NatTrans.ext (funext fun y ↦ Sigma.hom_ext _ _ fun φ ↦ by simp)

lemma freeRepFunctor_def (x : C) (N : B) (y : C) :
    ((freeRepFunctor C B x).obj N).obj y = ∐ (fun (_ : x ⟶ y) ↦ N) := rfl

lemma freeRepFunctor_obj_obj (x : C) (N : B) (y : C) :
    ((freeRepFunctor C B x).obj N).obj y = ∐ (fun (_ : x ⟶ y) ↦ N) := rfl

lemma freeRepFunctor_obj_map (x : C) (N : B) {y z : C} (ω : y ⟶ z) :
    ((freeRepFunctor C B x).obj N).map ω =
      Sigma.desc fun φ : x ⟶ y ↦ Sigma.ι (fun _ : x ⟶ z ↦ N) (φ ≫ ω) := rfl

@[simp, grind =]
lemma freeRepFunctor_map_app (x : C) {N₁ N₂ : B} (f : N₁ ⟶ N₂) (y : C) :
    ((freeRepFunctor C B x).map f).app y =
      Sigma.desc fun φ : x ⟶ y ↦ f ≫ Sigma.ι (fun _ : x ⟶ y ↦ N₂) φ := rfl

variable {C B}

/-- Canonical summand inclusion `N ⟶ ((freeRepFunctor C B x).obj N).obj y` indexed by
`φ : x ⟶ y`. -/
noncomputable def freeRepIncl {x : C} (N : B) {y : C} (φ : x ⟶ y) :
    N ⟶ ((freeRepFunctor C B x).obj N).obj y :=
  Sigma.ι (fun (_ : x ⟶ y) ↦ N) φ

lemma freeRepIncl_def {x : C} (N : B) {y : C} (φ : x ⟶ y) :
    freeRepIncl N φ = Sigma.ι (fun (_ : x ⟶ y) ↦ N) φ := rfl

@[simp, reassoc, grind =]
theorem freeRepIncl_naturality {x : C} (N : B) {y z : C} (φ : x ⟶ y) (ω : y ⟶ z) :
    freeRepIncl N φ ≫ ((freeRepFunctor C B x).obj N).map ω = freeRepIncl N (φ ≫ ω) := by
  simp [freeRepIncl, freeRepFunctor_obj_map, freeRepFunctor_obj_obj]

@[simp, reassoc, grind =]
theorem freeRepIncl_map {x : C} {N₁ N₂ : B} (f : N₁ ⟶ N₂) {y : C} (φ : x ⟶ y) :
    f ≫ freeRepIncl N₂ φ = freeRepIncl N₁ φ ≫ ((freeRepFunctor C B x).map f).app y := by
  simp [freeRepIncl, freeRepFunctor]

variable (C B)

/-- Left adjunction `freeRepFunctor C B x ⊣ (evaluation C B).obj x` (`\label{eq:adj}`). -/
noncomputable def freeRepAdjunction (x : C) :
    freeRepFunctor C B x ⊣ (evaluation C B).obj x where
  unit :=
    { app N := freeRepIncl N (𝟙 x)
      naturality N₁ N₂ f := freeRepIncl_map f (𝟙 x) }
  counit :=
    { app F :=
        { app y := Sigma.desc fun φ : x ⟶ y ↦ F.map φ
          naturality y z ω := Sigma.hom_ext _ _ fun φ ↦ by
            simp [freeRepFunctor_obj_map, freeRepFunctor_obj_obj] }
      naturality F G α := NatTrans.ext (funext fun y ↦ Sigma.hom_ext _ _ fun φ ↦ by
        simp [freeRepFunctor]) }
  left_triangle_components N := NatTrans.ext (funext fun y ↦ Sigma.hom_ext _ _ fun φ ↦ by
    dsimp [freeRepFunctor, freeRepIncl]
    simp)
  right_triangle_components F := by
    dsimp [freeRepIncl, freeRepFunctor]
    simp

@[simp, grind =]
theorem freeRepAdjunction_unit_app (x : C) (N : B) :
    (freeRepAdjunction C B x).unit.app N = freeRepIncl N (𝟙 x) := rfl

@[simp, grind =]
theorem freeRepAdjunction_counit_app_app (x : C) (F : C ⥤ B) (y : C) :
    ((freeRepAdjunction C B x).counit.app F).app y = Sigma.desc fun φ : x ⟶ y ↦ F.map φ := rfl

theorem freeRepAdjunction_homEquiv_apply (x : C) (N : B) (F : C ⥤ B)
    (α : (freeRepFunctor C B x).obj N ⟶ F) :
    (freeRepAdjunction C B x).homEquiv N F α = freeRepIncl N (𝟙 x) ≫ α.app x := rfl

@[reassoc, grind =]
theorem freeRepIncl_homEquiv_symm_app (x : C) (N : B) (F : C ⥤ B) (β : N ⟶ F.obj x)
    {y : C} (φ : x ⟶ y) :
    freeRepIncl N φ ≫ ((freeRepAdjunction C B x).homEquiv N F |>.symm β).app y = β ≫ F.map φ := by
  rw [Adjunction.homEquiv_symm_apply]
  dsimp [freeRepAdjunction, freeRepIncl]
  simp [freeRepFunctor_obj_obj]

/-- If `P : ObjectProperty B` is separating in `B`, then the free copower representations
`(freeRepFunctor C B x).obj N` (for `x : C`, `P N`) separate `C ⥤ B` (`\label{le:gen}`). -/
theorem isSeparating_freeRepFunctor {P : ObjectProperty B} (hP : P.IsSeparating) :
    ObjectProperty.IsSeparating (fun F : C ⥤ B ↦ ∃ (x : C) (N : B),
      P N ∧ F = (freeRepFunctor C B x).obj N) := by
  intro F G f g h
  ext x
  refine hP (f.app x) (g.app x) fun N hN β ↦ ?_
  let α := ((freeRepAdjunction C B x).homEquiv N F).symm β
  have hα := h ((freeRepFunctor C B x).obj N) ⟨x, N, hN, rfl⟩ α
  have h1 := congrArg ((freeRepAdjunction C B x).homEquiv N G) hα
  simpa [α, Adjunction.homEquiv_naturality_right] using h1

/-- Indexed-family separation lemma (`\label{le:gen}`): if `G : I → B` separates `B`, then
`(x, i) ↦ (freeRepFunctor C B x).obj (G i)` separates `C ⥤ B`. -/
theorem isSeparating_freeRepFunctor_family {I : Type*} {G : I → B}
    (hG : (ObjectProperty.ofObj G).IsSeparating) :
    (ObjectProperty.ofObj (fun p : C × I ↦ (freeRepFunctor C B p.1).obj (G p.2))).IsSeparating :=
  (isSeparating_freeRepFunctor C B hG).of_le fun _ ⟨x, _, ⟨i⟩, hF⟩ ↦
    hF ▸ ObjectProperty.ofObj_apply _ (x, i)

end FreeRepFunctor

section GrothendieckFunctor

/-- If `C : Type u_c` is a small category with `[UnivLE.{u_c, w}]` and `B` is `w`-Grothendieck
abelian, then `C ⥤ B` is `w`-Grothendieck abelian. -/
theorem isGrothendieckAbelian_functor_of_univLE {C : Type u_c} [SmallCategory C]
    {B : Type u_b} [Category.{v_b} B] [Abelian B] [IsGrothendieckAbelian.{w} B]
    [UnivLE.{u_c, w}] : IsGrothendieckAbelian.{w} (C ⥤ B) := by
  have : LocallySmall.{w} (C ⥤ B) := ⟨fun F G ↦
    small_of_injective (f := fun α : F ⟶ G ↦ fun x : C ↦ α.app x) fun _ _ h ↦
      NatTrans.ext (funext fun x ↦ congrFun h x)⟩
  have : HasColimitsOfSize.{w, w} B := IsGrothendieckAbelian.hasColimits B
  have : HasColimitsOfSize.{u_c, u_c} B := hasColimitsOfSizeOfUnivLE.{w, w, u_c, u_c} B
  have : HasFilteredColimitsOfSize.{w, w} (C ⥤ B) := inferInstance
  have : AB5OfSize.{w, w} (C ⥤ B) := ⟨fun {J _ _} ↦ inferInstance⟩
  have hsep : (ObjectProperty.ofObj (fun p : C × Unit ↦
      (freeRepFunctor C B p.1).obj (separator B))).IsSeparating :=
    isSeparating_freeRepFunctor_family C B (G := fun _ : Unit ↦ separator B)
      (by simpa using! isSeparator_separator B)
  have : HasCoproduct (fun p : C × Unit ↦ (freeRepFunctor C B p.1).obj (separator B)) :=
    inferInstance
  exact ⟨inferInstance, inferInstance, inferInstance, ⟨_, hsep.isSeparator_coproduct⟩⟩

/-- If `C : Type w` is a `w`-small category and `B` is `w`-Grothendieck abelian, then `C ⥤ B` is
`w`-Grothendieck abelian. -/
instance instIsGrothendieckAbelianFunctor {C : Type w} [SmallCategory C]
    {B : Type u_b} [Category.{v_b} B] [Abelian B] [IsGrothendieckAbelian.{w} B] :
    IsGrothendieckAbelian.{w} (C ⥤ B) :=
  @isGrothendieckAbelian_functor_of_univLE C _ B _ _ _ _

end GrothendieckFunctor

/-! ### Split-monic summand subobjects, finite generation (`le:fg`), and finite length -/

section SummandSubobjectsAndFG

variable {C : Type u_c} [Category.{v_c} C] {B : Type u_b} [Category.{v_b} B]

section CoprodSubobject

variable [Abelian B] [HasCoproducts.{v_c} B]

/-- Inclusion `∐ (_ : S) ↦ M ⟶ ∐ (_ : x ⟶ y) ↦ M` for `S : Set (x ⟶ y)`. -/
noncomputable def coprodInclSubobj {x : C} (M : B) (y : C) (S : Set (x ⟶ y)) :
    (∐ fun (_ : S) ↦ M) ⟶ ((freeRepFunctor C B x).obj M).obj y :=
  Sigma.desc fun s : S ↦ Sigma.ι (fun _ : x ⟶ y ↦ M) s.1

omit [Abelian B] in
@[simp, reassoc, grind =]
theorem ι_comp_coprodInclSubobj {x : C} (M : B) (y : C) (S : Set (x ⟶ y)) (s : S) :
    Sigma.ι (fun _ : S ↦ M) s ≫ coprodInclSubobj M y S = freeRepIncl M s.1 := by
  simp [coprodInclSubobj, freeRepIncl, freeRepFunctor_obj_obj]

/-- Canonical retraction of `coprodInclSubobj M y S`. -/
noncomputable def coprodRetractSubobj {x : C} (M : B) (y : C) (S : Set (x ⟶ y)) :
    ((freeRepFunctor C B x).obj M).obj y ⟶ (∐ fun (_ : S) ↦ M) := by
  classical
  exact Sigma.desc fun φ : x ⟶ y ↦
    if h : φ ∈ S then Sigma.ι (fun _ : S ↦ M) ⟨φ, h⟩ else 0

@[simp, reassoc]
theorem coprodInclSubobj_comp_retract {x : C} (M : B) (y : C) (S : Set (x ⟶ y)) :
    coprodInclSubobj M y S ≫ coprodRetractSubobj M y S = 𝟙 _ := by
  classical
  refine Sigma.hom_ext _ _ fun s ↦ ?_
  simp [coprodInclSubobj, coprodRetractSubobj, freeRepFunctor_obj_obj, s.2]

/-- `coprodInclSubobj M y S` admits a retraction. -/
noncomputable def coprodInclSubobjSplitMono {x : C} (M : B) (y : C) (S : Set (x ⟶ y)) :
    SplitMono (coprodInclSubobj M y S) :=
  ⟨coprodRetractSubobj M y S, coprodInclSubobj_comp_retract M y S⟩

instance instMonoCoprodInclSubobj {x : C} (M : B) (y : C) (S : Set (x ⟶ y)) :
    Mono (coprodInclSubobj M y S) :=
  (coprodInclSubobjSplitMono M y S).mono

/-- Subobject of `((freeRepFunctor C B x).obj M).obj y` spanned by the `S`-summands. -/
noncomputable def subCoprod {x : C} (M : B) (y : C) (S : Set (x ⟶ y)) :
    Subobject (((freeRepFunctor C B x).obj M).obj y) :=
  Subobject.mk (coprodInclSubobj M y S)

lemma subCoprod_def {x : C} (M : B) (y : C) (S : Set (x ⟶ y)) :
    subCoprod M y S = Subobject.mk (coprodInclSubobj M y S) := rfl

theorem subCoprod_mono {x : C} (M : B) (y : C) {S₁ S₂ : Set (x ⟶ y)} (h : S₁ ⊆ S₂) :
    subCoprod M y S₁ ≤ subCoprod M y S₂ := by
  rw [subCoprod_def, subCoprod_def]
  refine Subobject.mk_le_mk_of_comm (Sigma.desc fun s : S₁ ↦ Sigma.ι (fun _ : S₂ ↦ M) ⟨s.1, h s.2⟩)
    (Sigma.hom_ext _ _ fun s ↦ ?_)
  simp [coprodInclSubobj, freeRepFunctor_obj_obj]

@[simp, grind =]
theorem subCoprod_empty {x : C} (M : B) (y : C) :
    subCoprod M y (∅ : Set (x ⟶ y)) = ⊥ :=
  le_bot_iff.mp (Subobject.mk_le_of_comm 0 (Sigma.hom_ext _ _ fun s ↦ False.elim s.2))

@[simp, grind =]
theorem subCoprod_univ {x : C} (M : B) (y : C) :
    subCoprod M y (Set.univ : Set (x ⟶ y)) = ⊤ := by
  have : IsIso (coprodInclSubobj M y (Set.univ : Set (x ⟶ y))) :=
    ⟨⟨Sigma.desc fun φ : x ⟶ y ↦ Sigma.ι (fun _ : (Set.univ : Set (x ⟶ y)) ↦ M) ⟨φ, trivial⟩,
      Sigma.hom_ext _ _ fun s ↦ by simp [coprodInclSubobj, freeRepFunctor_obj_obj],
      Sigma.hom_ext _ _ fun φ ↦ by simp [coprodInclSubobj, freeRepFunctor_obj_obj]⟩⟩
  exact (Subobject.isIso_iff_mk_eq_top _).mp this

theorem freeRepIncl_factors_subCoprod_iff {x : C} (M : B) (hM : 𝟙 M ≠ 0) {y : C}
    (S : Set (x ⟶ y)) (φ : x ⟶ y) :
    (subCoprod M y S).Factors (freeRepIncl M φ) ↔ φ ∈ S := by
  constructor
  · intro hfac
    by_contra hmem
    let π : ((freeRepFunctor C B x).obj M).obj y ⟶ M := by
      classical
      exact Sigma.desc fun ψ : x ⟶ y ↦ if ψ = φ then 𝟙 M else 0
    have hcomp : coprodInclSubobj M y S ≫ π = 0 := Sigma.hom_ext _ _ fun s ↦ by
      have hne : s.1 ≠ φ := fun heq ↦ hmem (heq ▸ s.2)
      simp [coprodInclSubobj, π, freeRepFunctor_obj_obj, hne]
    have h1 : (subCoprod M y S).arrow ≫ π = 0 := by
      dsimp only [subCoprod]
      calc
        (Subobject.mk (coprodInclSubobj M y S)).arrow ≫ π
            = ((Subobject.underlyingIso (coprodInclSubobj M y S)).hom ≫
                coprodInclSubobj M y S) ≫ π := by
              rw [Subobject.underlyingIso_hom_comp_eq_mk]
        _ = (Subobject.underlyingIso (coprodInclSubobj M y S)).hom ≫
              (coprodInclSubobj M y S ≫ π) := Category.assoc _ _ _
        _ = 0 := by rw [hcomp, comp_zero]
    have h2 : freeRepIncl M φ ≫ π = 𝟙 M := by simp [freeRepIncl, π, freeRepFunctor_obj_obj]
    rw [← (subCoprod M y S).factorThru_arrow _ hfac, Category.assoc, h1, comp_zero] at h2
    exact hM h2.symm
  · intro hmem
    rw [subCoprod_def]
    refine (Subobject.mk_factors_iff _ _).mpr ⟨Sigma.ι (fun _ : S ↦ M) ⟨φ, hmem⟩, ?_⟩
    change Sigma.ι (fun _ : S ↦ M) ⟨φ, hmem⟩ ≫
      Sigma.desc (fun s : S ↦ Sigma.ι (fun _ : x ⟶ y ↦ M) s.1) = Sigma.ι (fun _ : x ⟶ y ↦ M) φ
    simp

theorem isLUB_subCoprod_sUnion {x : C} (M : B) (y : C) (𝒞 : Set (Set (x ⟶ y))) :
    IsLUB (subCoprod M y '' 𝒞) (subCoprod M y (⋃₀ 𝒞)) := by
  refine ⟨?_, fun T hT ↦ ?_⟩
  · rintro _ ⟨S, hS, rfl⟩
    exact subCoprod_mono M y (Set.subset_sUnion_of_mem hS)
  · have hfac : ∀ φ ∈ ⋃₀ 𝒞, T.Factors (freeRepIncl M φ) := by
      rintro φ ⟨S, hS, hφ⟩
      refine Subobject.factors_of_le _ (hT ⟨S, hS, rfl⟩) ?_
      rw [subCoprod_def]
      refine (Subobject.mk_factors_iff _ _).mpr ⟨Sigma.ι (fun _ : S ↦ M) ⟨φ, hφ⟩, ?_⟩
      change Sigma.ι (fun _ : S ↦ M) ⟨φ, hφ⟩ ≫
        Sigma.desc (fun s : S ↦ Sigma.ι (fun _ : x ⟶ y ↦ M) s.1) = Sigma.ι (fun _ : x ⟶ y ↦ M) φ
      simp
    rw [subCoprod_def]
    refine Subobject.mk_le_of_comm
      (Sigma.desc fun s : ⋃₀ 𝒞 ↦ T.factorThru (freeRepIncl M s.1) (hfac s.1 s.2)) ?_
    refine Sigma.hom_ext _ _ fun s ↦ ?_
    dsimp [coprodInclSubobj, freeRepFunctor]
    simp only [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
    exact T.factorThru_arrow (freeRepIncl M s.1) (hfac s.1 s.2)

/-- Every subobject `U : Subobject ((freeRepFunctor C B x).obj N)` whose `x`-evaluation factors
`freeRepIncl N (𝟙 x)` equals `⊤`. -/
theorem eq_top_of_factors_freeRepIncl_id {x : C} {N : B}
    (U : Subobject ((freeRepFunctor C B x).obj N))
    (hfac : (Subobject.eval ((freeRepFunctor C B x).obj N) x U).Factors (freeRepIncl N (𝟙 x))) :
    U = ⊤ := by
  have hfac' : (Subobject.mk (U.arrow.app x)).Factors (freeRepIncl N (𝟙 x)) :=
    (Subobject.eval_apply _ x U) ▸ hfac
  let g : N ⟶ (U : C ⥤ B).obj x :=
    (Subobject.mk (U.arrow.app x)).factorThru _ hfac' ≫
      (Subobject.underlyingIso (U.arrow.app x)).hom
  have hg : g ≫ U.arrow.app x = freeRepIncl N (𝟙 x) := by
    dsimp [g]
    calc
      ((Subobject.mk (U.arrow.app x)).factorThru _ hfac' ≫
          (Subobject.underlyingIso (U.arrow.app x)).hom) ≫ U.arrow.app x
          = (Subobject.mk (U.arrow.app x)).factorThru _ hfac' ≫
              ((Subobject.underlyingIso (U.arrow.app x)).hom ≫ U.arrow.app x) :=
            Category.assoc _ _ _
      _ = (Subobject.mk (U.arrow.app x)).factorThru _ hfac' ≫
            (Subobject.mk (U.arrow.app x)).arrow := by
          rw [Subobject.underlyingIso_hom_comp_eq_mk]
      _ = freeRepIncl N (𝟙 x) := Subobject.factorThru_arrow _ _ _
  let α : (freeRepFunctor C B x).obj N ⟶ (U : C ⥤ B) :=
    ((freeRepAdjunction C B x).homEquiv N (U : C ⥤ B)).symm g
  have hα : α ≫ U.arrow = 𝟙 ((freeRepFunctor C B x).obj N) := by
    apply ((freeRepAdjunction C B x).homEquiv N _).injective
    simp only [freeRepAdjunction_homEquiv_apply, NatTrans.id_app, Category.comp_id,
      NatTrans.comp_app, α]
    have heq : freeRepIncl N (𝟙 x) ≫ α.app x = g := by
      simpa using freeRepIncl_homEquiv_symm_app C B x N (U : C ⥤ B) g (𝟙 x)
    rw [← Category.assoc, heq, hg]
  exact top_unique (Subobject.le_of_comm ((⊤ : Subobject ((freeRepFunctor C B x).obj N)).arrow ≫ α)
    (by simp [hα]))

/-- Free copower representations preserve finitely generated objects (`\label{le:fg}`). -/
theorem isFGObject_freeRepFunctor_obj [∀ Z : B, HasSubobjectLUB Z] [HasSubobjectAB5 B]
    (x : C) (N : B) [IsFGObject N] :
    IsFGObject ((freeRepFunctor C B x).obj N) where
  top_mem_of_isLUB {𝒮} hne hdir hlub := by
    let F := (freeRepFunctor C B x).obj N
    have hlub_x : IsLUB (Subobject.eval F x '' 𝒮) ⊤ := by
      have h := Subobject.isLUB_iff_forall_eval_isLUB.mp hlub x
      simpa only [Subobject.eval_top] using h
    have : Nonempty 𝒮 := hne.to_subtype
    have hrange : Set.range (fun s : 𝒮 ↦ Subobject.eval F x s.1) = Subobject.eval F x '' 𝒮 := by
      ext z
      exact ⟨fun ⟨⟨s, hs⟩, h⟩ ↦ ⟨s, hs, h⟩, fun ⟨s, hs, h⟩ ↦ ⟨⟨s, hs⟩, h⟩⟩
    obtain ⟨U, hU⟩ := IsFGObject.exists_factors_of_isLUB_top
      (s := fun s : 𝒮 ↦ Subobject.eval F x s.1)
      (fun s₁ s₂ ↦ by
        obtain ⟨U₃, hU₃, h₁, h₂⟩ := hdir s₁.1 s₁.2 s₂.1 s₂.2
        exact ⟨⟨U₃, hU₃⟩, (Subobject.eval F x).monotone h₁, (Subobject.eval F x).monotone h₂⟩)
      (hrange ▸ hlub_x)
      (freeRepIncl N (𝟙 x))
    obtain ⟨g, hg⟩ := hU
    have hfac : (Subobject.eval F x U.1).Factors (freeRepIncl N (𝟙 x)) :=
      (Subobject.factors_iff _ _).mpr ⟨g, hg⟩
    have htop := eq_top_of_factors_freeRepIncl_id U.1 hfac
    exact htop ▸ U.2

end CoprodSubobject

section FiniteOutMor

private lemma pi_wellFoundedGT {ι : Type*} [Finite ι] {α : ι → Type*}
    [∀ i, Preorder (α i)] [∀ i, WellFoundedGT (α i)] :
    WellFoundedGT (∀ i, α i) := by
  rw [WellFoundedGT, RelEmbedding.wellFounded_iff_isEmpty]
  refine ⟨fun f ↦ ?_⟩
  have hstep (n : ℕ) : ∃ i : ι, f n i < f (n + 1) i := by
    have hlt : f n < f (n + 1) := f.map_rel_iff.mpr (Nat.lt_succ_self n)
    by_contra! hle
    exact hlt.not_ge fun i ↦ by
      by_contra hni
      exact hle i (lt_of_le_not_ge (le_of_lt hlt i) hni)
  choose idx hidx using hstep
  obtain ⟨i₀, hi₀⟩ := Finite.exists_infinite_fiber idx
  have hi₀_set : (idx ⁻¹' {i₀}).Infinite := Set.infinite_coe_iff.mp hi₀
  have hmono : ∀ n m : ℕ, n ≤ m → f n i₀ ≤ f m i₀ := fun n m hnm ↦ by
    rcases hnm.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (f.map_rel_iff.mpr hlt).le i₀
  have hex (k : ℕ) : ∃ m > k, f k i₀ < f m i₀ := by
    obtain ⟨n, hn_mem, hn_gt⟩ := hi₀_set.exists_gt k
    have hn_eq : idx n = i₀ := hn_mem
    refine ⟨n + 1, by omega, ?_⟩
    exact lt_of_le_of_lt (hmono k n hn_gt.le) (hn_eq ▸ hidx n)
  choose step hstep_gt hstep_lt using hex
  let seq : ℕ → ℕ := Nat.rec 0 fun _ n ↦ step n
  have hstrict : StrictMono (fun k ↦ f (seq k) i₀) :=
    strictMono_nat_of_lt_succ fun k ↦ hstep_lt (seq k)
  exact not_strictMono_of_wellFoundedGT (fun k ↦ f (seq k) i₀) hstrict

private lemma pi_wellFoundedLT {ι : Type*} [Finite ι] {α : ι → Type*}
    [∀ i, Preorder (α i)] [∀ i, WellFoundedLT (α i)] :
    WellFoundedLT (∀ i, α i) :=
  let _ : ∀ i, WellFoundedGT (α i)ᵒᵈ := fun _ ↦ inferInstance
  let e : (∀ i, α i)ᵒᵈ ≃o ∀ i, (α i)ᵒᵈ :=
    { toFun x i := OrderDual.toDual (OrderDual.ofDual x i)
      invFun x := OrderDual.toDual fun i ↦ OrderDual.ofDual (x i)
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }
  have : WellFoundedGT (∀ i, (α i)ᵒᵈ) := pi_wellFoundedGT
  have : WellFoundedGT (∀ i, α i)ᵒᵈ := e.toOrderEmbedding.wellFoundedGT
  (wellFoundedGT_dual_iff (∀ i, α i)).mp this

variable [Abelian B] [HasCoproducts.{v_c} B]

private lemma isZero_sigma_of_isEmpty {ι : Type v_c} [IsEmpty ι] (M : B) :
    IsZero (∐ fun (_ : ι) ↦ M) := by
  rw [IsZero.iff_id_eq_zero]
  exact Sigma.hom_ext _ _ fun i ↦ IsEmpty.elim ‹_› i

/-- Restricting componentwise subobject evaluation to `{y : C // Nonempty (x ⟶ y)}` is an order
embedding on `Subobject ((freeRepFunctor C B x).obj M)`. -/
noncomputable def freeRepSubobjectOrderEmbeddingOfSupport (x : C) (M : B) :
    Subobject ((freeRepFunctor C B x).obj M) ↪o
      ∀ y : {y : C // Nonempty (x ⟶ y)}, Subobject (((freeRepFunctor C B x).obj M).obj y.1) where
  toFun S y := Subobject.eval ((freeRepFunctor C B x).obj M) y.1 S
  inj' S T h := (Subobject.eq_iff_eval_eq _).mpr fun y ↦ by
    by_cases hy : Nonempty (x ⟶ y)
    · exact congrFun h ⟨y, hy⟩
    · have : IsEmpty (x ⟶ y) := not_nonempty_iff.mp hy
      have hz : IsZero (((freeRepFunctor C B x).obj M).obj y) := isZero_sigma_of_isEmpty M
      exact @Subsingleton.elim _ (Subobject.subsingleton_of_isZero hz) _ _
  map_rel_iff' {S T} := by
    change (∀ y : {y : C // Nonempty (x ⟶ y)},
        Subobject.eval ((freeRepFunctor C B x).obj M) y.1 S ≤
          Subobject.eval ((freeRepFunctor C B x).obj M) y.1 T) ↔ S ≤ T
    rw [Subobject.le_iff_eval_le]
    refine ⟨fun h y ↦ ?_, fun h y ↦ h y.1⟩
    by_cases hy : Nonempty (x ⟶ y)
    · exact h ⟨y, hy⟩
    · have : IsEmpty (x ⟶ y) := not_nonempty_iff.mp hy
      have hz : IsZero (((freeRepFunctor C B x).obj M).obj y) := isZero_sigma_of_isEmpty M
      exact le_of_eq (@Subsingleton.elim _ (Subobject.subsingleton_of_isZero hz) _ _)

/-- If `OutMor C x` is finite and `M : B` has finite length, then `(freeRepFunctor C B x).obj M`
has finite length in `C ⥤ B`. -/
theorem isFiniteLengthObject_freeRepFunctor_obj_of_finite_outMor
    (x : C) [Finite (OutMor C x)] (M : B) [IsFiniteLengthObject M] :
    IsFiniteLengthObject ((freeRepFunctor C B x).obj M) := by
  have hfin_sigma : Finite (Σ y : C, (x ⟶ y)) :=
    Finite.of_equiv (OutMor C x) (OutMor.equivSigma C x)
  have hfin_tgt : Finite {y : C // Nonempty (x ⟶ y)} :=
    Finite.of_injective (fun y : {y : C // Nonempty (x ⟶ y)} ↦
      (⟨y.1, Classical.choice y.2⟩ : Σ y : C, (x ⟶ y))) fun y₁ y₂ h ↦
        Subtype.ext (congrArg Sigma.fst h)
  have hfin_hom (y : C) : Finite (x ⟶ y) :=
    Finite.of_injective (fun φ : x ⟶ y ↦ (⟨y, φ⟩ : Σ y : C, (x ⟶ y))) fun φ₁ φ₂ h ↦ by
      simpa using h
  have hnoeth_obj (y : C) : IsNoetherianObject (((freeRepFunctor C B x).obj M).obj y) :=
    isNoetherianObject_coproduct (fun _ : x ⟶ y ↦ M)
  have hart_obj (y : C) : IsArtinianObject (((freeRepFunctor C B x).obj M).obj y) :=
    isArtinianObject_coproduct (fun _ : x ⟶ y ↦ M)
  have hwf_gt : ∀ y : {y : C // Nonempty (x ⟶ y)},
      WellFoundedGT (Subobject (((freeRepFunctor C B x).obj M).obj y.1)) := fun y ↦
    isNoetherianObject.prop_of_is _
  have hwf_lt : ∀ y : {y : C // Nonempty (x ⟶ y)},
      WellFoundedLT (Subobject (((freeRepFunctor C B x).obj M).obj y.1)) := fun y ↦
    isArtinianObject.prop_of_is _
  have : WellFoundedGT (∀ y : {y : C // Nonempty (x ⟶ y)},
      Subobject (((freeRepFunctor C B x).obj M).obj y.1)) := pi_wellFoundedGT
  have : WellFoundedLT (∀ y : {y : C // Nonempty (x ⟶ y)},
      Subobject (((freeRepFunctor C B x).obj M).obj y.1)) := pi_wellFoundedLT
  let e := freeRepSubobjectOrderEmbeddingOfSupport x M
  exact ⟨(isArtinianObject.is_iff _).mpr e.wellFoundedLT,
    (isNoetherianObject.is_iff _).mpr e.wellFoundedGT⟩

end FiniteOutMor

end SummandSubobjectsAndFG

end Abelian

end CategoryTheory
