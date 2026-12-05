module

public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Cat
public import PaperLib.CategoryTheory.Monoidal.FreeSymmetric
public import PaperLib.CategoryTheory.FiberedCategory.Opfibration

/-!
# Monoidal, Symmetric, and Strict Monoidal Grothendieck Opfibrations

For any functor `F : C ⥤ Cat.{v₂, u₂}`, the Grothendieck construction `Grothendieck F` projects to
`C` via a canonical Grothendieck opfibration `Grothendieck.forget F` whose transport morphisms
`x.toTransport t` are strongly cocartesian and whose cocartesian morphisms are characterized by
having isomorphism fiber components.

Following Moeller and Vasilakopoulou, when `C` is a monoidal (respectively braided, symmetric, or
strict monoidal) category and `F : C ⥤ Cat.{v₂, u₂}` is a lax monoidal (respectively lax braided)
functor into `Cat` equipped with its Cartesian symmetric monoidal structure, `Grothendieck F`
inherits a canonical monoidal (respectively braided, symmetric, or strict monoidal) category
structure strictly preserved by `Grothendieck.forget F`, and functorially compatible with monoidal
natural transformations (`Grothendieck.map α`) and monoidal base-change functors
(`Grothendieck.pre F G`).

## Main declarations

* `CategoryTheory.Grothendieck.instIsStronglyCocartesianToTransport`,
  `CategoryTheory.Grothendieck.instIsOpfiberedForget`,
  `CategoryTheory.Grothendieck.isCocartesian_iff_isIso_fiber`: opfibration on `forget F`.
* `CategoryTheory.Grothendieck.instMonoidalCategoryStruct`,
  `CategoryTheory.Grothendieck.instMonoidalCategory`,
  `CategoryTheory.Grothendieck.instBraidedCategory`,
  `CategoryTheory.Grothendieck.instSymmetricCategory`,
  `CategoryTheory.Grothendieck.instStrictMonoidalCategory`: monoidal structures on `Grothendieck F`.
* `CategoryTheory.Grothendieck.instMonoidalForget`, `CategoryTheory.Grothendieck.instBraidedForget`,
  `CategoryTheory.Grothendieck.instStrictMonoidalForget`: monoidal structures on `forget F`.
* `CategoryTheory.Grothendieck.instMonoidalMap`,
  `CategoryTheory.Grothendieck.instStrictMonoidalMap`,
  `CategoryTheory.Grothendieck.instBraidedMap`, `CategoryTheory.Grothendieck.instLaxMonoidalPre`,
  `CategoryTheory.Grothendieck.instMonoidalPre`,
  `CategoryTheory.Grothendieck.instStrictMonoidalPre`,
  `CategoryTheory.Grothendieck.instLaxBraidedPre`, `CategoryTheory.Grothendieck.instBraidedPre`:
  monoidal functoriality of `Grothendieck.map` and `Grothendieck.pre`.
* `CategoryTheory.Grothendieck.constDiscreteBool`,
  `CategoryTheory.Grothendieck.nontrivial_braiding_constDiscreteBool`: non-degenerate witness.

## References

* J. Moeller and C. Vasilakopoulou, *Monoidal Grothendieck construction*, Theory Appl. Categ. 35
  (2020), 1159–1207.
-/

@[expose] public section

namespace CategoryTheory.Grothendieck

open Category MonoidalCategory BraidedCategory CategoryTheory.Prod

attribute [local instance] CategoryTheory.uliftCategory
attribute [local simp] eqToHom_map

universe v₁ v₂ v₃ u₁ u₂ u₃

section CatHelpers

/-- Naturality of `eqToHom` along an equality of 1-morphisms in `Cat`. -/
lemma cat_hom_congr_map {A B : Cat.{v₂, u₂}} {H₁ H₂ : A ⟶ B} (h : H₁ = H₂)
    {x y : A} (u : x ⟶ y) :
    H₁.toFunctor.map u ≫ eqToHom (congrArg (fun k : A ⟶ B ↦ k.toFunctor.obj y) h) =
      eqToHom (congrArg (fun k : A ⟶ B ↦ k.toFunctor.obj x) h) ≫ H₂.toFunctor.map u := by
  subst h; simp

/-- Evaluating `eqToHom` in `Cat` on an object is heterogeneously the identity. -/
lemma cat_eqToHom_obj_heq {A B : Cat.{v₂, u₂}} (h : A = B) (x : A) :
    HEq ((eqToHom h).toFunctor.obj x) x := by
  cases h; rfl

lemma cat_eqToHom_toNatTrans_app {A B : Cat.{v₂, u₂}} {H₁ H₂ : A ⟶ B} (h : H₁ = H₂) (x : A) :
    (eqToHom h).toNatTrans.app x = eqToHom (congrArg (fun k : A ⟶ B ↦ k.toFunctor.obj x) h) := by
  subst h; simp

@[local simp]
lemma eqToHom_comp_heq_iff {K : Type*} [Category K] {A B C : K} (h : A = B) (u : B ⟶ C)
    {A' C' : K} (v : A' ⟶ C') :
    HEq (eqToHom h ≫ u) v ↔ HEq u v := by
  subst h; simp

@[local simp]
lemma heq_eqToHom_comp_iff {K : Type*} [Category K] {A' C' : K} (u : A' ⟶ C')
    {A B C : K} (h : A = B) (v : B ⟶ C) :
    HEq u (eqToHom h ≫ v) ↔ HEq u v := by
  subst h; simp

@[local simp]
lemma comp_eqToHom_heq_iff {K : Type*} [Category K] {A B C : K} (u : A ⟶ B) (h : B = C)
    {A' C' : K} (v : A' ⟶ C') :
    HEq (u ≫ eqToHom h) v ↔ HEq u v := by
  subst h; simp

@[local simp]
lemma heq_comp_eqToHom_iff {K : Type*} [Category K] {A' C' : K} (u : A' ⟶ C')
    {A B C : K} (v : A ⟶ B) (h : B = C) :
    HEq u (v ≫ eqToHom h) ↔ HEq u v := by
  subst h; simp

lemma eqToHom_comp_heq {K : Type*} [Category K] {A B C : K} {p : A = B} {u : B ⟶ C}
    {A' C' : K} {v : A' ⟶ C'} (h : HEq u v) : HEq (eqToHom p ≫ u) v := by subst p; simpa using h

lemma heq_eqToHom_comp {K : Type*} [Category K] {A' C' : K} {v : A' ⟶ C'}
    {A B C : K} {p : A = B} {u : B ⟶ C} (h : HEq v u) : HEq v (eqToHom p ≫ u) := by
  subst p; simpa using h

lemma toFunctor_map_eqToHom_comp_heq {M N : Cat.{v₂, u₂}} {k : M ⟶ N}
    {A B : M} {p : A = B} {C : N} {u : k.toFunctor.obj B ⟶ C}
    {A' C' : N} {v : A' ⟶ C'} (h : HEq u v) :
    HEq (k.toFunctor.map (eqToHom p) ≫ u) v := by subst p; simpa using h

lemma heq_toFunctor_map_eqToHom_comp {M N : Cat.{v₂, u₂}} {A' C' : N} {v : A' ⟶ C'}
    {k : M ⟶ N} {A B : M} {p : A = B} {C : N} {u : k.toFunctor.obj B ⟶ C}
    (h : HEq v u) : HEq v (k.toFunctor.map (eqToHom p) ≫ u) := by subst p; simpa using h

lemma toFunctor_map_eqToHom₂_comp_heq {M N : Cat.{v₂, u₂}} {k : M ⟶ N}
    {A B C : M} {p₁ : A = B} {p₂ : B = C} {D : N} {u : k.toFunctor.obj C ⟶ D}
    {A' D' : N} {v : A' ⟶ D'} (h : HEq u v) :
    HEq (k.toFunctor.map (eqToHom p₁ ≫ eqToHom p₂) ≫ u) v := by subst p₁; subst p₂; simpa using h

lemma heq_toFunctor_map_eqToHom₂_comp {M N : Cat.{v₂, u₂}} {A' D' : N} {v : A' ⟶ D'}
    {k : M ⟶ N} {A B C : M} {p₁ : A = B} {p₂ : B = C} {D : N} {u : k.toFunctor.obj C ⟶ D}
    (h : HEq v u) :
    HEq v (k.toFunctor.map (eqToHom p₁ ≫ eqToHom p₂) ≫ u) := by subst p₁; subst p₂; simpa using h

lemma heq_eqToHom_of_eq {K : Type*} [Category K] {A B C D : K} (h₁ : A = B) (h₂ : C = D)
    (h : A = C ∨ B = D := by first | exact Or.inr rfl | exact Or.inl rfl) :
    HEq (eqToHom h₁) (eqToHom h₂) := by
  subst h₁; subst h₂; rcases h with rfl | rfl <;> rfl

lemma id_heq_eqToHom {K : Type*} [Category K] {A C D : K} (h : C = D)
    (hAC : A = C := by rfl) :
    HEq (𝟙 A) (eqToHom h) := by
  subst h; subst hAC; rfl

lemma id_heq_eqToHom_of_tgt {K : Type*} [Category K] {A C : K} {h : C = A} :
    HEq (𝟙 A) (eqToHom h) := by
  subst h; rfl

lemma eqToHom_heq_id {K : Type*} [Category K] {A B C : K} (h : A = B)
    (hAC : A = C := by rfl) :
    HEq (eqToHom h) (𝟙 C) := by
  subst h; subst hAC; rfl

lemma id_heq_id {K : Type*} [Category K] {A B : K} (hAB : A = B := by rfl) :
    HEq (𝟙 A) (𝟙 B) := by
  subst hAB; rfl

lemma cat_map_eqToHom {K L : Type*} [Category K] [Category L] (G : K ⥤ L)
    {A₁ B₁ A₂ B₂ : K} (h : A₁ = B₁) (hA : A₁ = A₂ := by rfl) (hB : B₁ = B₂ := by rfl) :
    @Functor.map _ _ _ _ G A₂ B₂ (hA ▸ hB ▸ eqToHom h) =
      eqToHom (congrArg G.obj (hA.symm.trans (h.trans hB))) := by
  subst hA; subst hB; subst h; simp

lemma heq_strip_2_1 {K : Type*} [Category K] {A₁ B₁ C₁ D₁ A₂ C₂ D₂ : K}
    {p₁ : A₁ = B₁} {p₂ : B₁ = C₁} {u : C₁ ⟶ D₁} {q₁ : A₂ = C₂} {v : C₂ ⟶ D₂}
    (h : HEq u v) : HEq (eqToHom p₁ ≫ eqToHom p₂ ≫ u) (eqToHom q₁ ≫ v) := by
  subst p₁; subst p₂; subst q₁; simpa using h

lemma heq_strip_2_2 {K : Type*} [Category K] {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : K}
    {p₁ : A₁ = B₁} {p₂ : B₁ = C₁} {u : C₁ ⟶ D₁}
    {q₁ : A₂ = B₂} {q₂ : B₂ = C₂} {v : C₂ ⟶ D₂} (h : HEq u v) :
    HEq (eqToHom p₁ ≫ eqToHom p₂ ≫ u) (eqToHom q₁ ≫ eqToHom q₂ ≫ v) := by
  subst p₁; subst p₂; subst q₁; subst q₂; simpa using h

lemma heq_eqToHom_of_tgt {K : Type*} [Category K] {A B C : K} {h₁ : A = B} {h₂ : C = B} :
    HEq (eqToHom h₁) (eqToHom h₂) := by
  subst h₁; subst h₂; rfl

lemma heq_eqToHom_of_src {K : Type*} [Category K] {A B D : K} {h₁ : A = B} {h₂ : A = D} :
    HEq (eqToHom h₁) (eqToHom h₂) := by
  subst h₁; subst h₂; rfl

lemma eq_id_of_eqToHom_comp {K : Type*} [Category K] {A B : K} {u : A ⟶ A}
    {p : A = B} {q : B = A} (h : u = eqToHom p ≫ eqToHom q) :
    u = 𝟙 A := by
  subst p; simpa using h

end CatHelpers

attribute [local simp] eqToHom_comp_heq_iff heq_eqToHom_comp_iff
  comp_eqToHom_heq_iff heq_comp_eqToHom_iff

/-! ### 1. Opfibration Structure on `Grothendieck.forget` -/

section Opfibration

variable {C : Type u₁} [Category.{v₁} C]

/-- Equality of two objects of `Grothendieck F` from base equality and heterogeneous fiber
equality. -/
lemma obj_ext {F : C ⥤ Cat.{v₂, u₂}} {X Y : Grothendieck F}
    (hb : X.base = Y.base) (hf : HEq X.fiber Y.fiber) : X = Y := by
  cases X; cases Y; dsimp at hb hf; subst hb; cases hf; rfl

/-- Equality of two morphisms in `Grothendieck F` from base equality and heterogeneous fiber
equality. -/
lemma hom_ext_heq {F : C ⥤ Cat.{v₂, u₂}} {X Y : Grothendieck F} (f g : X ⟶ Y)
    (hb : f.base = g.base) (hf : HEq f.fiber g.fiber) : f = g := by
  cases f; cases g; dsimp at hb hf; subst hb; cases hf; rfl

private lemma forget_base_eq {F : C ⥤ Cat.{v₂, u₂}} {x y : Grothendieck F}
    {R S : C} (f : R ⟶ S) (φ : x ⟶ y) [h : (Grothendieck.forget F).IsHomLift f φ]
    (f' : x.base ⟶ y.base) (hf : HEq f f' := by rfl) : φ.base = f' := by
  cases h
  exact eq_of_heq ((show HEq φ.base ((Grothendieck.forget F).map φ) from HEq.rfl).trans hf)

/-- The canonical transport morphism `x.toTransport t` lifts `t` along `Grothendieck.forget F`. -/
scoped instance instIsHomLiftToTransport {F : C ⥤ Cat.{v₂, u₂}} (x : Grothendieck F) {c : C}
    (t : x.base ⟶ c) : (Grothendieck.forget F).IsHomLift t (x.toTransport t) :=
  IsHomLift.map (Grothendieck.forget F) (x.toTransport t)

/-- Every transport morphism `x.toTransport t : x ⟶ x.transport t` is strongly cocartesian over `t`
with respect to `Grothendieck.forget F`. -/
scoped instance instIsStronglyCocartesianToTransport {F : C ⥤ Cat.{v₂, u₂}} (x : Grothendieck F)
    {c : C} (t : x.base ⟶ c) :
    (Grothendieck.forget F).IsStronglyCocartesian t (x.toTransport t) where
  universal_property' := by
    intro b' g φ' hφ'
    have : (Grothendieck.forget F).IsHomLift (t ≫ g) φ' := hφ'
    let g' : c ⟶ b'.base := g
    have hg' : φ'.base = t ≫ g' := forget_base_eq (t ≫ g) φ' (t ≫ g')
    let χ : x.transport t ⟶ b' :=
      ⟨g', eqToHom (by
        dsimp [transport]
        rw [hg', F.map_comp, Cat.Hom.comp_toFunctor]
        rfl) ≫ φ'.fiber⟩
    refine ⟨χ, ⟨IsHomLift.map (Grothendieck.forget F) χ, ?_⟩, ?_⟩
    · exact hom_ext_heq _ _ (by dsimp [χ, toTransport]; exact hg'.symm)
        (by
          simp only [comp_fiber, toTransport_fiber, χ]
          erw [Functor.map_id, Category.id_comp]
          exact (eqToHom_comp_heq_iff _ _ _).mpr ((eqToHom_comp_heq_iff _ _ _).mpr HEq.rfl))
    · rintro π ⟨hπ_lift, hπ_comp⟩
      have : (Grothendieck.forget F).IsHomLift g π := hπ_lift
      have hπ : π.base = g' := forget_base_eq g π g'
      apply hom_ext_heq _ _ (by dsimp [χ]; exact hπ)
      have hfib := Grothendieck.congr hπ_comp
      simp only [comp_fiber, toTransport_fiber] at hfib
      erw [Functor.map_id, Category.id_comp, eqToHom_comp_iff] at hfib
      rw [hfib]
      exact heq_strip_2_1 HEq.rfl

/-- Every transport morphism `x.toTransport t` is cocartesian over `t` with respect to
`Grothendieck.forget F`. -/
scoped instance instIsCocartesianToTransport {F : C ⥤ Cat.{v₂, u₂}} (x : Grothendieck F) {c : C}
    (t : x.base ⟶ c) : (Grothendieck.forget F).IsCocartesian t (x.toTransport t) :=
  inferInstance

/-- The projection functor `Grothendieck.forget F : Grothendieck F ⥤ C` is a Grothendieck
opfibration. -/
instance instIsOpfiberedForget (F : C ⥤ Cat.{v₂, u₂}) : (Grothendieck.forget F).IsOpfibered :=
  Functor.IsOpfibered.of_exists_isStronglyCocartesian fun a _ f ↦
    ⟨a.transport f, a.toTransport f, instIsStronglyCocartesianToTransport a f⟩

/-- Evaluating `(F.map h).toFunctor.map` when `h = 𝟙 c`. -/
lemma map_id_toFunctor_map {F : C ⥤ Cat.{v₂, u₂}} {c : C} {h : c ⟶ c} (hh : h = 𝟙 c)
    {u v : F.obj c} (f : u ⟶ v) :
    (F.map h).toFunctor.map f =
      eqToHom (congrArg (fun k : F.obj c ⟶ F.obj c ↦ k.toFunctor.obj u)
        ((congrArg F.map hh).trans (F.map_id c))) ≫ f ≫
      eqToHom (congrArg (fun k : F.obj c ⟶ F.obj c ↦ k.toFunctor.obj v)
        ((congrArg F.map hh).trans (F.map_id c)).symm) := by
  subst hh
  simpa using Functor.congr_hom congr($(F.map_id c).toFunctor) f

/-- A morphism `φ : x ⟶ y` in `Grothendieck F` is cocartesian over `φ.base` with respect to
`Grothendieck.forget F` if and only if its fiber component `φ.fiber` is an isomorphism in
`F.obj y.base`. -/
theorem isCocartesian_iff_isIso_fiber {F : C ⥤ Cat.{v₂, u₂}} {x y : Grothendieck F}
    (φ : x ⟶ y) :
    (Grothendieck.forget F).IsCocartesian φ.base φ ↔ IsIso φ.fiber := by
  have : (Grothendieck.forget F).IsHomLift φ.base φ := IsHomLift.map (Grothendieck.forget F) φ
  let tx : Grothendieck F := ⟨y.base, (F.map φ.base).toFunctor.obj x.fiber⟩
  let ι : x ⟶ tx := ⟨φ.base, 𝟙 _⟩
  have hι_lift : (Grothendieck.forget F).IsHomLift φ.base ι :=
    IsHomLift.map (Grothendieck.forget F) ι
  have hι_cocart : (Grothendieck.forget F).IsCocartesian φ.base ι :=
    instIsCocartesianToTransport x φ.base
  constructor
  · intro hcocart
    let χ : y ⟶ tx :=
      Functor.IsCocartesian.map (Grothendieck.forget F) φ.base φ ι
    have hχ : χ.base = 𝟙 y.base := forget_base_eq (𝟙 y.base) χ (𝟙 y.base)
    have hfac : φ ≫ χ = ι :=
      Functor.IsCocartesian.fac (Grothendieck.forget F) φ.base φ ι
    let invFib : y.fiber ⟶ (F.map φ.base).toFunctor.obj x.fiber :=
      eqToHom (congrArg (fun k : F.obj y.base ⟶ F.obj y.base ↦ k.toFunctor.obj y.fiber)
        ((congrArg F.map hχ).trans (F.map_id y.base)).symm) ≫ χ.fiber
    have h1 : φ.fiber ≫ invFib = 𝟙 _ := by
      have hf := Grothendieck.congr hfac
      change eqToHom _ ≫ (F.map χ.base).toFunctor.map φ.fiber ≫ χ.fiber =
        eqToHom _ ≫ 𝟙 ((F.map φ.base).toFunctor.obj x.fiber) at hf
      rw [map_id_toFunctor_map hχ φ.fiber] at hf
      simp only [Category.assoc, eqToHom_trans_assoc, Category.comp_id] at hf
      rw [eqToHom_comp_iff] at hf
      dsimp only [tx] at hf
      exact eq_id_of_eqToHom_comp hf
    refine ⟨⟨invFib, h1, ?_⟩⟩
    let ψ : y ⟶ y :=
      ⟨𝟙 y.base, eqToHom (by rw [F.map_id, Cat.Hom.id_toFunctor]; rfl) ≫ invFib ≫ φ.fiber⟩
    have hψ_lift : (Grothendieck.forget F).IsHomLift (𝟙 y.base) ψ :=
      IsHomLift.map (Grothendieck.forget F) ψ
    have hid_lift : (Grothendieck.forget F).IsHomLift (𝟙 y.base) (𝟙 y) := IsHomLift.id rfl
    have hφψ : φ ≫ ψ = φ ≫ 𝟙 y := by
      rw [Category.comp_id]
      apply hom_ext_heq _ _ (by simp [ψ])
      change HEq (eqToHom _ ≫ (F.map (𝟙 y.base)).toFunctor.map φ.fiber ≫
        (eqToHom _ ≫ invFib ≫ φ.fiber)) φ.fiber
      rw [map_id_toFunctor_map rfl φ.fiber]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        eqToHom_comp_heq_iff]
      rw [reassoc_of% h1]
    have hψ_id : ψ = 𝟙 y :=
      Functor.IsCocartesian.ext (Grothendieck.forget F) φ.base φ ψ (𝟙 y) hφψ
    have hf2 := Grothendieck.congr hψ_id
    simp only [id_fiber, ψ] at hf2
    rw [eqToHom_comp_iff] at hf2
    simpa using hf2
  · intro hIso
    let e : tx ≅ y :=
      Grothendieck.isoMk (Iso.refl y.base)
        (eqToIso (by dsimp [tx]; rw [F.map_id, Cat.Hom.id_toFunctor]; rfl) ≪≫ asIso φ.fiber)
    have : (Grothendieck.forget F).IsHomLift (𝟙 y.base) e.hom :=
      IsHomLift.map (Grothendieck.forget F) e.hom
    have hcomp : ι ≫ e.hom = φ :=
      hom_ext_heq _ _ (by dsimp [e, ι, tx, Grothendieck.isoMk]; exact Category.comp_id φ.base)
        (by
          dsimp [CategoryStruct.comp, Grothendieck.comp, e, ι, tx, Grothendieck.isoMk]
          rw [map_id_toFunctor_map rfl]
          simp)
    have hcocart := Functor.IsCocartesian.of_comp_iso (Grothendieck.forget F) φ.base ι e
    rwa [hcomp] at hcocart

end Opfibration

/-! ### 2. Monoidal, Braided, Symmetric, and Strict Monoidal Structures on `Grothendieck F` -/

section Monoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]

/-- Underlying binary tensorator functor `F.obj c₁ × F.obj c₂ ⥤ F.obj (c₁ ⊗ c₂)` with syntactic
product domain `F.obj c₁ × F.obj c₂`. -/
def μFunctor (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] (c₁ c₂ : C) :
    F.obj c₁ × F.obj c₂ ⥤ F.obj (c₁ ⊗ c₂) where
  obj p := (Functor.LaxMonoidal.μ F c₁ c₂).toFunctor.obj p
  map f := (Functor.LaxMonoidal.μ F c₁ c₂).toFunctor.map f
  map_id p := (Functor.LaxMonoidal.μ F c₁ c₂).toFunctor.map_id p
  map_comp f g := (Functor.LaxMonoidal.μ F c₁ c₂).toFunctor.map_comp f g

private lemma cat_whiskerLeft_toFunctor_map (A : Cat.{v₂, u₂}) {B₁ B₂ : Cat.{v₂, u₂}}
    (G : B₁ ⟶ B₂) {x₁ y₁ : A} {x₂ y₂ : B₁} (f₁ : x₁ ⟶ y₁) (f₂ : x₂ ⟶ y₂) :
    (A ◁ G).toFunctor.map (f₁ ×ₘ f₂) = f₁ ×ₘ G.toFunctor.map f₂ := rfl

private lemma cat_whiskerRight_toFunctor_map {A₁ A₂ : Cat.{v₂, u₂}} (G : A₁ ⟶ A₂)
    (B : Cat.{v₂, u₂}) {x₁ y₁ : A₁} {x₂ y₂ : B} (f₁ : x₁ ⟶ y₁) (f₂ : x₂ ⟶ y₂) :
    (G ▷ B).toFunctor.map (f₁ ×ₘ f₂) = G.toFunctor.map f₁ ×ₘ f₂ := rfl

private lemma cat_tensorHom_toFunctor_map {A₁ A₂ B₁ B₂ : Cat.{v₂, u₂}}
    (G₁ : A₁ ⟶ A₂) (G₂ : B₁ ⟶ B₂) {x₁ y₁ : A₁} {x₂ y₂ : B₁}
    (f₁ : x₁ ⟶ y₁) (f₂ : x₂ ⟶ y₂) :
    (G₁ ⊗ₘ G₂).toFunctor.map (f₁ ×ₘ f₂) = G₁.toFunctor.map f₁ ×ₘ G₂.toFunctor.map f₂ := rfl

private lemma cat_leftUnitor_hom_toFunctor_map (A : Cat.{v₂, u₂})
    {u₁ u₂ : 𝟙_ Cat.{v₂, u₂}} {x₁ x₂ : A} (f₁ : u₁ ⟶ u₂) (f₂ : x₁ ⟶ x₂) :
    (λ_ A).hom.toFunctor.map (f₁ ×ₘ f₂) = f₂ := rfl

private lemma cat_rightUnitor_hom_toFunctor_map (A : Cat.{v₂, u₂})
    {x₁ x₂ : A} {u₁ u₂ : 𝟙_ Cat.{v₂, u₂}} (f₁ : x₁ ⟶ x₂) (f₂ : u₁ ⟶ u₂) :
    (ρ_ A).hom.toFunctor.map (f₁ ×ₘ f₂) = f₁ := rfl

@[simp]
lemma μFunctor_map_id_id (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] (c₁ c₂ : C)
    (x : F.obj c₁) (y : F.obj c₂) :
    (μFunctor F c₁ c₂).map (𝟙 x ×ₘ 𝟙 y) = 𝟙 ((μFunctor F c₁ c₂).obj (x, y)) :=
  (μFunctor F c₁ c₂).map_id (x, y)

@[simp]
lemma μFunctor_map_eqToHom_id (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] (c₁ c₂ : C)
    {x₁ x₂ : F.obj c₁} (p : x₁ = x₂) (y : F.obj c₂) :
    (μFunctor F c₁ c₂).map (eqToHom p ×ₘ 𝟙 y) =
      eqToHom (congrArg (fun a ↦ (μFunctor F c₁ c₂).obj (a, y)) p) := by
  subst p; exact (μFunctor F c₁ c₂).map_id (x₁, y)

@[simp]
lemma μFunctor_map_id_eqToHom (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] (c₁ c₂ : C)
    (x : F.obj c₁) {y₁ y₂ : F.obj c₂} (q : y₁ = y₂) :
    (μFunctor F c₁ c₂).map (𝟙 x ×ₘ eqToHom q) =
      eqToHom (congrArg (fun b ↦ (μFunctor F c₁ c₂).obj (x, b)) q) := by
  subst q; exact (μFunctor F c₁ c₂).map_id (x, y₁)

@[simp]
lemma μFunctor_map_eqToHom_eqToHom (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] (c₁ c₂ : C)
    {x₁ x₂ : F.obj c₁} {y₁ y₂ : F.obj c₂} (p : x₁ = x₂) (q : y₁ = y₂) :
    (μFunctor F c₁ c₂).map (eqToHom p ×ₘ eqToHom q) =
      eqToHom (congrArg₂ (fun a b ↦ (μFunctor F c₁ c₂).obj (a, b)) p q) := by
  subst p; subst q; exact (μFunctor F c₁ c₂).map_id (x₁, y₁)

@[simp]
lemma μFunctor_map_eqToHom_comp_left (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] (c₁ c₂ : C)
    {x₁ x₂ x₃ : F.obj c₁} {y₁ y₂ : F.obj c₂}
    (p : x₁ = x₂) (f : x₂ ⟶ x₃) (g : y₁ ⟶ y₂) :
    (μFunctor F c₁ c₂).map ((eqToHom p ≫ f) ×ₘ g) =
      eqToHom (congrArg (fun a ↦ (μFunctor F c₁ c₂).obj (a, y₁)) p) ≫
        (μFunctor F c₁ c₂).map (f ×ₘ g) := by
  subst p; simp

@[simp]
lemma μFunctor_map_eqToHom_comp_right (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] (c₁ c₂ : C)
    {x₁ x₂ : F.obj c₁} {y₁ y₂ y₃ : F.obj c₂}
    (f : x₁ ⟶ x₂) (q : y₁ = y₂) (g : y₂ ⟶ y₃) :
    (μFunctor F c₁ c₂).map (f ×ₘ (eqToHom q ≫ g)) =
      eqToHom (congrArg (fun b ↦ (μFunctor F c₁ c₂).obj (x₁, b)) q) ≫
        (μFunctor F c₁ c₂).map (f ×ₘ g) := by
  subst q; simp

lemma μ_natural_obj (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] {X₁ Y₁ X₂ Y₂ : C}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (u₁ : F.obj X₁) (u₂ : F.obj X₂) :
    (F.map (f ⊗ₘ g)).toFunctor.obj ((μFunctor F X₁ X₂).obj (u₁, u₂)) =
      (μFunctor F Y₁ Y₂).obj ((F.map f).toFunctor.obj u₁, (F.map g).toFunctor.obj u₂) :=
  congrArg (fun k : F.obj X₁ ⊗ F.obj X₂ ⟶ F.obj (Y₁ ⊗ Y₂) ↦ k.toFunctor.obj (u₁, u₂))
    (Functor.LaxMonoidal.μ_natural F f g).symm

lemma μ_natural_right_obj (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] (X : C) {Y₁ Y₂ : C}
    (g : Y₁ ⟶ Y₂) (u : F.obj X) (v : F.obj Y₁) :
    (F.map (X ◁ g)).toFunctor.obj ((μFunctor F X Y₁).obj (u, v)) =
      (μFunctor F X Y₂).obj (u, (F.map g).toFunctor.obj v) :=
  congrArg (fun k : F.obj X ⊗ F.obj Y₁ ⟶ F.obj (X ⊗ Y₂) ↦ k.toFunctor.obj (u, v))
    (Functor.LaxMonoidal.μ_natural_right F X g).symm

lemma μ_natural_left_obj (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] {X₁ X₂ : C}
    (f : X₁ ⟶ X₂) (Y : C) (u : F.obj X₁) (v : F.obj Y) :
    (F.map (f ▷ Y)).toFunctor.obj ((μFunctor F X₁ Y).obj (u, v)) =
      (μFunctor F X₂ Y).obj ((F.map f).toFunctor.obj u, v) :=
  congrArg (fun k : F.obj X₁ ⊗ F.obj Y ⟶ F.obj (X₂ ⊗ Y) ↦ k.toFunctor.obj (u, v))
    (Functor.LaxMonoidal.μ_natural_left F f Y).symm

lemma associativity_obj (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] (X Y Z : C)
    (u : F.obj X) (v : F.obj Y) (w : F.obj Z) :
    (F.map (α_ X Y Z).hom).toFunctor.obj
        ((μFunctor F (X ⊗ Y) Z).obj ((μFunctor F X Y).obj (u, v), w)) =
      (μFunctor F X (Y ⊗ Z)).obj (u, (μFunctor F Y Z).obj (v, w)) :=
  congrArg (fun k : (F.obj X ⊗ F.obj Y) ⊗ F.obj Z ⟶ F.obj (X ⊗ (Y ⊗ Z)) ↦
    k.toFunctor.obj ((u, v), w)) (Functor.LaxMonoidal.associativity F X Y Z)

lemma left_unitality_obj (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] (X : C) (u : F.obj X) :
    (F.map (λ_ X).hom).toFunctor.obj
        ((μFunctor F (𝟙_ C) X).obj ((Functor.LaxMonoidal.ε F).toFunctor.obj ⟨⟨()⟩⟩, u)) = u :=
  congrArg (fun k : 𝟙_ Cat.{v₂, u₂} ⊗ F.obj X ⟶ F.obj X ↦ k.toFunctor.obj (⟨⟨()⟩⟩, u))
    (Functor.LaxMonoidal.left_unitality F X).symm

lemma right_unitality_obj (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] (X : C) (u : F.obj X) :
    (F.map (ρ_ X).hom).toFunctor.obj
        ((μFunctor F X (𝟙_ C)).obj (u, (Functor.LaxMonoidal.ε F).toFunctor.obj ⟨⟨()⟩⟩)) = u :=
  congrArg (fun k : F.obj X ⊗ 𝟙_ Cat.{v₂, u₂} ⟶ F.obj X ↦ k.toFunctor.obj (u, ⟨⟨()⟩⟩))
    (Functor.LaxMonoidal.right_unitality F X).symm

@[reassoc]
lemma μ_natural_map (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] {X₁ Y₁ X₂ Y₂ : C}
    (g₁ : X₁ ⟶ Y₁) (g₂ : X₂ ⟶ Y₂) {a₁ b₁ : F.obj X₁} {a₂ b₂ : F.obj X₂}
    (u₁ : a₁ ⟶ b₁) (u₂ : a₂ ⟶ b₂) :
    (F.map (g₁ ⊗ₘ g₂)).toFunctor.map ((μFunctor F X₁ X₂).map (u₁ ×ₘ u₂)) ≫
        eqToHom (μ_natural_obj F g₁ g₂ b₁ b₂) =
      eqToHom (μ_natural_obj F g₁ g₂ a₁ a₂) ≫
        (μFunctor F Y₁ Y₂).map ((F.map g₁).toFunctor.map u₁ ×ₘ (F.map g₂).toFunctor.map u₂) :=
  cat_hom_congr_map (Functor.LaxMonoidal.μ_natural F g₁ g₂).symm (u₁ ×ₘ u₂)

@[reassoc]
lemma μ_natural_right_map (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] (Y₁ : C) {X₂ Y₂ : C}
    (g : X₂ ⟶ Y₂) {a₁ b₁ : F.obj Y₁} (u : a₁ ⟶ b₁) (v : F.obj X₂) :
    (F.map (Y₁ ◁ g)).toFunctor.map ((μFunctor F Y₁ X₂).map (u ×ₘ 𝟙 v)) ≫
        eqToHom (μ_natural_right_obj F Y₁ g b₁ v) =
      eqToHom (μ_natural_right_obj F Y₁ g a₁ v) ≫
        (μFunctor F Y₁ Y₂).map (u ×ₘ 𝟙 ((F.map g).toFunctor.obj v)) := by
  have h := cat_hom_congr_map (Functor.LaxMonoidal.μ_natural_right F Y₁ g).symm (u ×ₘ 𝟙 v)
  simp only [Cat.Hom.comp_toFunctor] at h
  change (F.map (Y₁ ◁ g)).toFunctor.map ((μFunctor F Y₁ X₂).map (u ×ₘ 𝟙 v)) ≫
      eqToHom (μ_natural_right_obj F Y₁ g b₁ v) =
    eqToHom (μ_natural_right_obj F Y₁ g a₁ v) ≫
      (μFunctor F Y₁ Y₂).map (u ×ₘ (F.map g).toFunctor.map (𝟙 v)) at h
  rw [(F.map g).toFunctor.map_id v] at h
  exact h

@[reassoc]
lemma associativity_map (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] (Y₁ Y₂ Y₃ : C)
    {a₁ b₁ : F.obj Y₁} {a₂ b₂ : F.obj Y₂} {a₃ b₃ : F.obj Y₃}
    (u₁ : a₁ ⟶ b₁) (u₂ : a₂ ⟶ b₂) (u₃ : a₃ ⟶ b₃) :
    (F.map (α_ Y₁ Y₂ Y₃).hom).toFunctor.map
        ((μFunctor F (Y₁ ⊗ Y₂) Y₃).map ((μFunctor F Y₁ Y₂).map (u₁ ×ₘ u₂) ×ₘ u₃)) ≫
        eqToHom (associativity_obj F Y₁ Y₂ Y₃ b₁ b₂ b₃) =
      eqToHom (associativity_obj F Y₁ Y₂ Y₃ a₁ a₂ a₃) ≫
        (μFunctor F Y₁ (Y₂ ⊗ Y₃)).map (u₁ ×ₘ (μFunctor F Y₂ Y₃).map (u₂ ×ₘ u₃)) := by
  have h := cat_hom_congr_map (Functor.LaxMonoidal.associativity F Y₁ Y₂ Y₃)
    ((u₁ ×ₘ u₂) ×ₘ u₃)
  dsimp only [Cat.Hom.comp_toFunctor, Functor.comp_map, Monoidal.whiskerRight,
    Monoidal.whiskerLeft, Monoidal.associator_hom, Functor.prod', Functor.prod] at h
  exact h

@[reassoc]
lemma left_unitality_map (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] (Y : C) {a b : F.obj Y}
    (u : a ⟶ b) :
    (F.map (λ_ Y).hom).toFunctor.map
        ((μFunctor F (𝟙_ C) Y).map (𝟙 ((Functor.LaxMonoidal.ε F).toFunctor.obj ⟨⟨()⟩⟩) ×ₘ u)) ≫
        eqToHom (left_unitality_obj F Y b) =
      eqToHom (left_unitality_obj F Y a) ≫ u := by
  have h := cat_hom_congr_map (Functor.LaxMonoidal.left_unitality F Y).symm
    (𝟙 (⟨⟨()⟩⟩ : 𝟙_ Cat.{v₂, u₂}) ×ₘ u)
  simp only [Cat.Hom.comp_toFunctor] at h
  change (F.map (λ_ Y).hom).toFunctor.map
      ((μFunctor F (𝟙_ C) Y).map ((Functor.LaxMonoidal.ε F).toFunctor.map (𝟙 ⟨⟨()⟩⟩) ×ₘ u)) ≫
      eqToHom (left_unitality_obj F Y b) =
    eqToHom (left_unitality_obj F Y a) ≫ u at h
  rw [(Functor.LaxMonoidal.ε F).toFunctor.map_id] at h
  exact h

@[reassoc]
lemma right_unitality_map (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] (Y : C) {a b : F.obj Y}
    (u : a ⟶ b) :
    (F.map (ρ_ Y).hom).toFunctor.map
        ((μFunctor F Y (𝟙_ C)).map (u ×ₘ 𝟙 ((Functor.LaxMonoidal.ε F).toFunctor.obj ⟨⟨()⟩⟩))) ≫
        eqToHom (right_unitality_obj F Y b) =
      eqToHom (right_unitality_obj F Y a) ≫ u := by
  have h := cat_hom_congr_map (Functor.LaxMonoidal.right_unitality F Y).symm
    (u ×ₘ 𝟙 (⟨⟨()⟩⟩ : 𝟙_ Cat.{v₂, u₂}))
  simp only [Cat.Hom.comp_toFunctor] at h
  change (F.map (ρ_ Y).hom).toFunctor.map
      ((μFunctor F Y (𝟙_ C)).map (u ×ₘ (Functor.LaxMonoidal.ε F).toFunctor.map (𝟙 ⟨⟨()⟩⟩))) ≫
      eqToHom (right_unitality_obj F Y b) =
    eqToHom (right_unitality_obj F Y a) ≫ u at h
  rw [(Functor.LaxMonoidal.ε F).toFunctor.map_id] at h
  exact h

/-- Monoidal unit of `Grothendieck F` for a lax monoidal functor `F : C ⥤ Cat`. -/
abbrev tensorUnitObj (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] : Grothendieck F where
  base := 𝟙_ C
  fiber := (Functor.LaxMonoidal.ε F).toFunctor.obj ⟨⟨()⟩⟩

/-- Tensor product of objects in `Grothendieck F` for a lax monoidal functor `F : C ⥤ Cat`. -/
abbrev tensorObj (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] (X Y : Grothendieck F) :
    Grothendieck F where
  base := X.base ⊗ Y.base
  fiber := (μFunctor F X.base Y.base).obj (X.fiber, Y.fiber)

/-- Tensor product of morphisms in `Grothendieck F`. -/
abbrev tensorHom {F : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal] {X₁ Y₁ X₂ Y₂ : Grothendieck F}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : tensorObj F X₁ X₂ ⟶ tensorObj F Y₁ Y₂ where
  base := f.base ⊗ₘ g.base
  fiber :=
    eqToHom (μ_natural_obj F f.base g.base X₁.fiber X₂.fiber) ≫
      (μFunctor F Y₁.base Y₂.base).map (f.fiber ×ₘ g.fiber)

/-- Left whiskering in `Grothendieck F`. -/
abbrev whiskerLeftHom {F : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal] (X : Grothendieck F)
    {Y₁ Y₂ : Grothendieck F} (g : Y₁ ⟶ Y₂) : tensorObj F X Y₁ ⟶ tensorObj F X Y₂ where
  base := X.base ◁ g.base
  fiber :=
    eqToHom (μ_natural_right_obj F X.base g.base X.fiber Y₁.fiber) ≫
      (μFunctor F X.base Y₂.base).map (𝟙 X.fiber ×ₘ g.fiber)

/-- Right whiskering in `Grothendieck F`. -/
abbrev whiskerRightHom {F : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal] {X₁ X₂ : Grothendieck F}
    (f : X₁ ⟶ X₂) (Y : Grothendieck F) : tensorObj F X₁ Y ⟶ tensorObj F X₂ Y where
  base := f.base ▷ Y.base
  fiber :=
    eqToHom (μ_natural_left_obj F f.base Y.base X₁.fiber Y.fiber) ≫
      (μFunctor F X₂.base Y.base).map (f.fiber ×ₘ 𝟙 Y.fiber)

/-- Associator isomorphism in `Grothendieck F`. -/
abbrev associatorIso {F : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal] (X Y Z : Grothendieck F) :
    tensorObj F (tensorObj F X Y) Z ≅ tensorObj F X (tensorObj F Y Z) :=
  Grothendieck.isoMk (α_ X.base Y.base Z.base)
    (eqToIso (associativity_obj F X.base Y.base Z.base X.fiber Y.fiber Z.fiber))

/-- Left unitor isomorphism in `Grothendieck F`. -/
abbrev leftUnitorIso {F : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal] (X : Grothendieck F) :
    tensorObj F (tensorUnitObj F) X ≅ X :=
  Grothendieck.isoMk (λ_ X.base) (eqToIso (left_unitality_obj F X.base X.fiber))

/-- Right unitor isomorphism in `Grothendieck F`. -/
abbrev rightUnitorIso {F : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal] (X : Grothendieck F) :
    tensorObj F X (tensorUnitObj F) ≅ X :=
  Grothendieck.isoMk (ρ_ X.base) (eqToIso (right_unitality_obj F X.base X.fiber))

/-- Monoidal category structure data on `Grothendieck F`. -/
@[reducible]
scoped instance instMonoidalCategoryStruct (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] :
    MonoidalCategoryStruct (Grothendieck F) where
  tensorObj := tensorObj F
  whiskerLeft := whiskerLeftHom
  whiskerRight := whiskerRightHom
  tensorHom := tensorHom
  tensorUnit := tensorUnitObj F
  associator := associatorIso
  leftUnitor := leftUnitorIso
  rightUnitor := rightUnitorIso

@[scoped simp] theorem tensorUnit_base (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] :
    (𝟙_ (Grothendieck F)).base = 𝟙_ C := rfl

@[scoped simp] theorem tensorUnit_fiber (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] :
    (𝟙_ (Grothendieck F)).fiber = (Functor.LaxMonoidal.ε F).toFunctor.obj ⟨⟨()⟩⟩ := rfl

@[scoped simp] theorem tensorObj_base (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal]
    (X Y : Grothendieck F) :
    (X ⊗ Y).base = X.base ⊗ Y.base := rfl

@[scoped simp] theorem tensorObj_fiber (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal]
    (X Y : Grothendieck F) :
    (X ⊗ Y).fiber = (μFunctor F X.base Y.base).obj (X.fiber, Y.fiber) := rfl

@[scoped simp] theorem tensorHom_base {F : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal]
    {X₁ Y₁ X₂ Y₂ : Grothendieck F} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).base = f.base ⊗ₘ g.base := rfl

@[scoped simp] theorem tensorHom_fiber {F : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal]
    {X₁ Y₁ X₂ Y₂ : Grothendieck F} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).fiber =
      eqToHom (μ_natural_obj F f.base g.base X₁.fiber X₂.fiber) ≫
        (μFunctor F Y₁.base Y₂.base).map (f.fiber ×ₘ g.fiber) := rfl

@[scoped simp] theorem whiskerLeft_base {F : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal]
    (X : Grothendieck F) {Y₁ Y₂ : Grothendieck F} (g : Y₁ ⟶ Y₂) :
    (X ◁ g).base = X.base ◁ g.base := rfl

@[scoped simp] theorem whiskerLeft_fiber {F : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal]
    (X : Grothendieck F) {Y₁ Y₂ : Grothendieck F} (g : Y₁ ⟶ Y₂) :
    (X ◁ g).fiber =
      eqToHom (μ_natural_right_obj F X.base g.base X.fiber Y₁.fiber) ≫
        (μFunctor F X.base Y₂.base).map (𝟙 X.fiber ×ₘ g.fiber) := rfl

@[scoped simp] theorem whiskerRight_base {F : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal]
    {X₁ X₂ : Grothendieck F} (f : X₁ ⟶ X₂) (Y : Grothendieck F) :
    (f ▷ Y).base = f.base ▷ Y.base := rfl

@[scoped simp] theorem whiskerRight_fiber {F : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal]
    {X₁ X₂ : Grothendieck F} (f : X₁ ⟶ X₂) (Y : Grothendieck F) :
    (f ▷ Y).fiber =
      eqToHom (μ_natural_left_obj F f.base Y.base X₁.fiber Y.fiber) ≫
        (μFunctor F X₂.base Y.base).map (f.fiber ×ₘ 𝟙 Y.fiber) := rfl

@[scoped simp] theorem associator_hom_base {F : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal]
    (X Y Z : Grothendieck F) : (α_ X Y Z).hom.base = (α_ X.base Y.base Z.base).hom := rfl

@[scoped simp] theorem associator_hom_fiber {F : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal]
    (X Y Z : Grothendieck F) :
    (α_ X Y Z).hom.fiber =
      eqToHom (associativity_obj F X.base Y.base Z.base X.fiber Y.fiber Z.fiber) := rfl

@[scoped simp] theorem associator_inv_base {F : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal]
    (X Y Z : Grothendieck F) : (α_ X Y Z).inv.base = (α_ X.base Y.base Z.base).inv := rfl

theorem associator_eq {F : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal]
    (X Y Z : Grothendieck F) : α_ X Y Z = associatorIso X Y Z := rfl

lemma associator_inv_obj {F : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal] (X Y Z : Grothendieck F) :
    (F.map (α_ X.base Y.base Z.base).inv).toFunctor.obj ((X ⊗ (Y ⊗ Z)).fiber) =
      ((X ⊗ Y) ⊗ Z).fiber := by
  have h := congrArg
    (fun k : F.obj ((X.base ⊗ Y.base) ⊗ Z.base) ⟶ F.obj ((X.base ⊗ Y.base) ⊗ Z.base) ↦
      k.toFunctor.obj (((X ⊗ Y) ⊗ Z).fiber))
    (by rw [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id] :
      F.map (α_ X.base Y.base Z.base).hom ≫ F.map (α_ X.base Y.base Z.base).inv = 𝟙 _)
  dsimp only [Cat.Hom.comp_toFunctor, Functor.comp_obj, Cat.Hom.id_toFunctor, Functor.id_obj] at h
  exact (congrArg (F.map (α_ X.base Y.base Z.base).inv).toFunctor.obj
    (associativity_obj F X.base Y.base Z.base X.fiber Y.fiber Z.fiber)).symm.trans h

@[scoped simp] theorem associator_inv_fiber {F : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal]
    (X Y Z : Grothendieck F) :
    (α_ X Y Z).inv.fiber = eqToHom (associator_inv_obj X Y Z) := by
  change ((associatorIso X Y Z).inv).fiber = _
  dsimp only [associatorIso, Grothendieck.isoMk, eqToIso.inv]
  rw [eqToHom_map, eqToHom_trans]

@[scoped simp] theorem leftUnitor_hom_base {F : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal]
    (X : Grothendieck F) : (λ_ X).hom.base = (λ_ X.base).hom := rfl

@[scoped simp] theorem leftUnitor_hom_fiber {F : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal]
    (X : Grothendieck F) : (λ_ X).hom.fiber = eqToHom (left_unitality_obj F X.base X.fiber) := rfl

@[scoped simp] theorem rightUnitor_hom_base {F : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal]
    (X : Grothendieck F) : (ρ_ X).hom.base = (ρ_ X.base).hom := rfl

@[scoped simp] theorem rightUnitor_hom_fiber {F : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal]
    (X : Grothendieck F) : (ρ_ X).hom.fiber = eqToHom (right_unitality_obj F X.base X.fiber) := rfl

lemma cat_toFunctor_map_eqToHom {A B : Cat.{v₂, u₂}} (k : A ⟶ B) {x y : A} (p : x = y) :
    k.toFunctor.map (eqToHom p) = eqToHom (congrArg k.toFunctor.obj p) :=
  eqToHom_map k.toFunctor p

private theorem instMonoidalCategory_pentagon_triangle (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] :
    (∀ W X Y Z : Grothendieck F,
      (α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom =
        (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom) ∧
    (∀ X Y : Grothendieck F,
      (α_ X (𝟙_ (Grothendieck F)) Y).hom ≫ X ◁ (λ_ Y).hom = (ρ_ X).hom ▷ Y) := by
  constructor <;>
  · intros
    refine hom_ext_heq _ _ (by simp [MonoidalCategory.pentagon]) ?_
    (repeat' erw [comp_fiber]); (repeat' erw [whiskerLeft_fiber])
    (repeat' erw [whiskerRight_fiber]); (repeat' erw [associator_hom_fiber])
    (repeat' erw [leftUnitor_hom_fiber]); (repeat' erw [rightUnitor_hom_fiber])
    (repeat' erw [μFunctor_map_eqToHom_id]); (repeat' erw [μFunctor_map_id_eqToHom])
    (repeat' erw [cat_toFunctor_map_eqToHom]); (repeat' erw [eqToHom_trans_assoc])
    (repeat' erw [eqToHom_trans]); (repeat' erw [cat_toFunctor_map_eqToHom])
    (repeat' erw [eqToHom_trans_assoc]); (repeat' erw [eqToHom_trans])
    apply heq_eqToHom_of_tgt

/-- Monoidal category instance on `Grothendieck F` for a lax monoidal functor `F : C ⥤ Cat`. -/
@[reducible]
scoped instance instMonoidalCategory (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] :
    MonoidalCategory (Grothendieck F) where
  tensorHom_def {X₁ Y₁ X₂ Y₂} f g := by
    apply hom_ext_heq _ _ (by simp [MonoidalCategory.tensorHom_def])
    simp only [comp_fiber, tensorHom_fiber, whiskerLeft_fiber, whiskerRight_fiber,
      whiskerLeft_base, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_comp_heq_iff,
      heq_eqToHom_comp_iff]
    rw [μ_natural_right_map_assoc, ← Functor.map_comp]
    simp
  id_tensorHom_id X Y := hom_ext_heq _ _ (by simp)
    (by
      dsimp [CategoryStruct.id, Grothendieck.id]
      rw [μFunctor_map_eqToHom_eqToHom, eqToHom_trans]
      apply heq_eqToHom_of_tgt)
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ := by
    apply hom_ext_heq _ _ (by simp)
    simp only [comp_fiber, tensorHom_fiber, tensorHom_base, Functor.map_comp, eqToHom_map,
      Category.assoc, eqToHom_comp_heq_iff, heq_eqToHom_comp_iff]
    rw [μ_natural_map_assoc, ← Functor.map_comp]
    simp only [prod_comp, eqToHom_comp_heq_iff]
    rw [μFunctor_map_eqToHom_comp_left, μFunctor_map_eqToHom_comp_right]
    exact (heq_eqToHom_comp_iff _ _ _).mpr ((heq_eqToHom_comp_iff _ _ _).mpr HEq.rfl)
  whiskerLeft_id X Y := hom_ext_heq _ _ (by simp)
    (by
      dsimp [CategoryStruct.id, Grothendieck.id]
      rw [μFunctor_map_id_eqToHom, eqToHom_trans]
      apply heq_eqToHom_of_tgt)
  id_whiskerRight X Y := hom_ext_heq _ _ (by simp)
    (by
      dsimp [CategoryStruct.id, Grothendieck.id]
      rw [μFunctor_map_eqToHom_id, eqToHom_trans]
      apply heq_eqToHom_of_tgt)
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    apply hom_ext_heq _ _ (by simp)
    dsimp [Grothendieck.comp, Grothendieck.isoMk]
    simp only [μFunctor_map_eqToHom_comp_left, μFunctor_map_eqToHom_comp_right,
      Functor.map_comp, eqToHom_map, Category.assoc]
    rw [associativity_map F Y₁.base Y₂.base Y₃.base f₁.fiber f₂.fiber f₃.fiber]
    simp only [eqToHom_trans_assoc]
    exact heq_strip_2_2 HEq.rfl
  leftUnitor_naturality {X Y} f := by
    apply hom_ext_heq _ _ (by simp)
    dsimp [Grothendieck.comp, Grothendieck.isoMk]
    simp only [Functor.map_comp, eqToHom_map, Category.assoc]
    rw [left_unitality_map F Y.base f.fiber]
    exact heq_strip_2_2 ((eqToHom_comp_heq_iff _ _ _).mpr HEq.rfl)
  rightUnitor_naturality {X Y} f := by
    apply hom_ext_heq _ _ (by simp)
    dsimp [Grothendieck.comp, Grothendieck.isoMk]
    simp only [Functor.map_comp, eqToHom_map, Category.assoc]
    rw [right_unitality_map F Y.base f.fiber]
    exact heq_strip_2_2 ((eqToHom_comp_heq_iff _ _ _).mpr HEq.rfl)
  pentagon W X Y Z := by exact (instMonoidalCategory_pentagon_triangle F).1 W X Y Z
  triangle X Y := by exact (instMonoidalCategory_pentagon_triangle F).2 X Y

/-- When `C` is a strict monoidal category, `Grothendieck F` is also a strict monoidal category. -/
scoped instance instStrictMonoidalCategory [MonoidalCategory.Strict C]
    (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] :
    MonoidalCategory.Strict (Grothendieck F) where
  tensorUnit_tensorObj X := by
    have hb := MonoidalCategory.Strict.tensorUnit_tensorObj X.base
    refine obj_ext hb ?_
    have hl := congrArg (fun k : 𝟙_ Cat.{v₂, u₂} ⊗ F.obj X.base ⟶ F.obj X.base ↦
      k.toFunctor.obj (⟨⟨()⟩⟩, X.fiber)) (Functor.LaxMonoidal.left_unitality F X.base)
    dsimp only [Cat.Hom.comp_toFunctor, Functor.comp_obj, Monoidal.whiskerRight,
      Monoidal.leftUnitor_hom, Functor.prod_obj, Functor.id_obj, Prod.snd_obj] at hl
    have hmap : F.map (λ_ X.base).hom = eqToHom (congrArg F.obj hb) := by
      rw [congrArg Iso.hom (MonoidalCategory.Strict.leftUnitor_eqToIso X.base), eqToIso.hom,
        eqToHom_map]
    rw [hmap] at hl
    exact (cat_eqToHom_obj_heq (congrArg F.obj hb) ((𝟙_ (Grothendieck F) ⊗ X).fiber)).symm.trans
      (heq_of_eq hl.symm)
  tensorObj_tensorUnit X := by
    have hb := MonoidalCategory.Strict.tensorObj_tensorUnit X.base
    refine obj_ext hb ?_
    have hr := congrArg (fun k : F.obj X.base ⊗ 𝟙_ Cat.{v₂, u₂} ⟶ F.obj X.base ↦
      k.toFunctor.obj (X.fiber, ⟨⟨()⟩⟩)) (Functor.LaxMonoidal.right_unitality F X.base)
    dsimp only [Cat.Hom.comp_toFunctor, Functor.comp_obj, Monoidal.whiskerLeft,
      Monoidal.rightUnitor_hom, Functor.prod_obj, Functor.id_obj, Prod.fst_obj] at hr
    have hmap : F.map (ρ_ X.base).hom = eqToHom (congrArg F.obj hb) := by
      rw [congrArg Iso.hom (MonoidalCategory.Strict.rightUnitor_eqToIso X.base), eqToIso.hom,
        eqToHom_map]
    rw [hmap] at hr
    exact (cat_eqToHom_obj_heq (congrArg F.obj hb) ((X ⊗ 𝟙_ (Grothendieck F)).fiber)).symm.trans
      (heq_of_eq hr.symm)
  tensorObj_assoc X Y Z := by
    have hb := MonoidalCategory.Strict.tensorObj_assoc X.base Y.base Z.base
    refine obj_ext hb ?_
    have ha := congrArg
      (fun k : (F.obj X.base ⊗ F.obj Y.base) ⊗ F.obj Z.base ⟶
          F.obj (X.base ⊗ (Y.base ⊗ Z.base)) ↦
        k.toFunctor.obj ((X.fiber, Y.fiber), Z.fiber))
      (Functor.LaxMonoidal.associativity F X.base Y.base Z.base)
    dsimp only [Cat.Hom.comp_toFunctor, Functor.comp_obj, Monoidal.whiskerRight,
      Monoidal.whiskerLeft, Monoidal.associator_hom, Functor.prod_obj, Functor.id_obj,
      Functor.prod'_obj, Prod.fst_obj, Prod.snd_obj] at ha
    have hmap : F.map (α_ X.base Y.base Z.base).hom = eqToHom (congrArg F.obj hb) := by
      rw [congrArg Iso.hom (MonoidalCategory.Strict.associator_eqToIso X.base Y.base Z.base),
        eqToIso.hom, eqToHom_map]
    rw [hmap] at ha
    exact (cat_eqToHom_obj_heq (congrArg F.obj hb) (((X ⊗ Y) ⊗ Z).fiber)).symm.trans
      (heq_of_eq ha)
  leftUnitor_eqToIso X := Iso.ext <| hom_ext_heq _ _
    (by simp [congrArg Iso.hom (MonoidalCategory.Strict.leftUnitor_eqToIso X.base)])
    (by
      simp only [eqToIso.hom, leftUnitor_hom_fiber, Grothendieck.fiber_eqToHom]
      apply heq_eqToHom_of_tgt)
  rightUnitor_eqToIso X := Iso.ext <| hom_ext_heq _ _
    (by simp [congrArg Iso.hom (MonoidalCategory.Strict.rightUnitor_eqToIso X.base)])
    (by
      simp only [eqToIso.hom, rightUnitor_hom_fiber, Grothendieck.fiber_eqToHom]
      apply heq_eqToHom_of_tgt)
  associator_eqToIso X Y Z := Iso.ext <| hom_ext_heq _ _
    (by simp [congrArg Iso.hom (MonoidalCategory.Strict.associator_eqToIso X.base Y.base Z.base)])
    (by
      simp only [eqToIso.hom, associator_hom_fiber, Grothendieck.fiber_eqToHom]
      apply heq_eqToHom_of_tgt)

/-- Core strong monoidal structure on `Grothendieck.forget F`. -/
@[implicit_reducible]
def forgetCoreMonoidal (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] :
    (Grothendieck.forget F).CoreMonoidal where
  εIso := Iso.refl (𝟙_ C)
  μIso X Y := Iso.refl (X.base ⊗ Y.base)
  μIso_hom_natural_left _ _ := by simp [Grothendieck.forget]
  μIso_hom_natural_right _ _ := by simp [Grothendieck.forget]
  associativity _ _ _ := by simp [Grothendieck.forget]
  left_unitality _ := by simp [Grothendieck.forget]
  right_unitality _ := by simp [Grothendieck.forget]

/-- The projection functor `Grothendieck.forget F` is strong monoidal. -/
@[implicit_reducible]
scoped instance instMonoidalForget (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] :
    (Grothendieck.forget F).Monoidal :=
  (forgetCoreMonoidal F).toMonoidal

/-- The projection functor `Grothendieck.forget F` is strict monoidal. -/
scoped instance instStrictMonoidalForget (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] :
    (Grothendieck.forget F).StrictMonoidal where
  map_tensorUnit := rfl
  map_tensorObj _ _ := rfl
  ε_eqToHom := rfl
  μ_eqToHom _ _ := rfl

theorem forget_laxMonoidal_μ (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] (X Y : Grothendieck F) :
    Functor.LaxMonoidal.μ (Grothendieck.forget F) X Y = 𝟙 (X.base ⊗ Y.base) := rfl

lemma braided_obj [BraidedCategory.{v₁} C] (F : C ⥤ Cat.{v₂, u₂}) [F.LaxBraided] (X Y : C)
    (u : F.obj X) (v : F.obj Y) :
    (F.map (β_ X Y).hom).toFunctor.obj ((μFunctor F X Y).obj (u, v)) =
      (μFunctor F Y X).obj (v, u) :=
  congrArg (fun k : F.obj X ⊗ F.obj Y ⟶ F.obj (Y ⊗ X) ↦ k.toFunctor.obj (u, v))
    (Functor.LaxBraided.braided X Y)

lemma braided_map_right [BraidedCategory.{v₁} C] (F : C ⥤ Cat.{v₂, u₂}) [F.LaxBraided]
    (X Z : C) {a b : F.obj Z} (u : F.obj X) (f : a ⟶ b) :
    (F.map (β_ X Z).hom).toFunctor.map ((μFunctor F X Z).map (𝟙 u ×ₘ f)) ≫
        eqToHom (braided_obj F X Z u b) =
      eqToHom (braided_obj F X Z u a) ≫ (μFunctor F Z X).map (f ×ₘ 𝟙 u) :=
  cat_hom_congr_map (Functor.LaxBraided.braided X Z) (𝟙 u ×ₘ f)

lemma braided_map_left [BraidedCategory.{v₁} C] (F : C ⥤ Cat.{v₂, u₂}) [F.LaxBraided]
    (Y Z : C) {a b : F.obj Y} (f : a ⟶ b) (v : F.obj Z) :
    (F.map (β_ Y Z).hom).toFunctor.map ((μFunctor F Y Z).map (f ×ₘ 𝟙 v)) ≫
        eqToHom (braided_obj F Y Z b v) =
      eqToHom (braided_obj F Y Z a v) ≫ (μFunctor F Z Y).map (𝟙 v ×ₘ f) :=
  cat_hom_congr_map (Functor.LaxBraided.braided Y Z) (f ×ₘ 𝟙 v)

/-- Braiding isomorphism in `Grothendieck F` for a lax braided functor `F : C ⥤ Cat`. -/
abbrev braidingIso [BraidedCategory.{v₁} C] {F : C ⥤ Cat.{v₂, u₂}} [F.LaxBraided]
    (X Y : Grothendieck F) : X ⊗ Y ≅ Y ⊗ X :=
  Grothendieck.isoMk (β_ X.base Y.base)
    (eqToIso (braided_obj F X.base Y.base X.fiber Y.fiber))

@[scoped simp]
lemma braidingIso_hom_base [BraidedCategory.{v₁} C] {F : C ⥤ Cat.{v₂, u₂}} [F.LaxBraided]
    (X Y : Grothendieck F) : (braidingIso X Y).hom.base = (β_ X.base Y.base).hom := rfl

@[scoped simp]
lemma braidingIso_hom_fiber [BraidedCategory.{v₁} C] {F : C ⥤ Cat.{v₂, u₂}} [F.LaxBraided]
    (X Y : Grothendieck F) :
    (braidingIso X Y).hom.fiber = eqToHom (braided_obj F X.base Y.base X.fiber Y.fiber) := rfl

/-- Braided category instance on `Grothendieck F` when `C` is braided and `F` is lax braided. -/
@[reducible]
scoped instance instBraidedCategory [BraidedCategory.{v₁} C] (F : C ⥤ Cat.{v₂, u₂})
    [F.LaxBraided] : BraidedCategory (Grothendieck F) where
  braiding := braidingIso
  braiding_naturality_right X {Y Z} f := by
    apply hom_ext_heq _ _ (by simp)
    dsimp [CategoryStruct.comp, Grothendieck.comp, MonoidalCategoryStruct.whiskerLeft,
      MonoidalCategoryStruct.whiskerRight, whiskerLeftHom, whiskerRightHom, braidingIso,
      Grothendieck.isoMk]
    simp only [Functor.map_comp, eqToHom_map, Category.assoc]
    rw [braided_map_right F X.base Z.base X.fiber f.fiber]
    simp only [eqToHom_trans_assoc]
    exact heq_strip_2_2 HEq.rfl
  braiding_naturality_left {X Y} f Z := by
    apply hom_ext_heq _ _ (by simp)
    dsimp [CategoryStruct.comp, Grothendieck.comp, MonoidalCategoryStruct.whiskerLeft,
      MonoidalCategoryStruct.whiskerRight, whiskerLeftHom, whiskerRightHom, braidingIso,
      Grothendieck.isoMk]
    simp only [Functor.map_comp, eqToHom_map, Category.assoc]
    rw [braided_map_left F Y.base Z.base f.fiber Z.fiber]
    simp only [eqToHom_trans_assoc]
    exact heq_strip_2_2 HEq.rfl
  hexagon_forward X Y Z := hom_ext_heq _ _ (by simp) (by
    dsimp [CategoryStruct.comp, Grothendieck.comp, MonoidalCategoryStruct.whiskerLeft,
      MonoidalCategoryStruct.whiskerRight, whiskerLeftHom, whiskerRightHom,
      MonoidalCategoryStruct.associator, associatorIso, braidingIso, Grothendieck.isoMk, eqToIso]
    simp only [μFunctor_map_id_eqToHom, μFunctor_map_eqToHom_id, eqToHom_map, eqToHom_trans]
    exact heq_eqToHom_of_tgt)
  hexagon_reverse X Y Z := hom_ext_heq _ _ (by simp) (by
    dsimp [CategoryStruct.comp, Grothendieck.comp, MonoidalCategoryStruct.whiskerLeft,
      MonoidalCategoryStruct.whiskerRight, whiskerLeftHom, whiskerRightHom,
      MonoidalCategoryStruct.associator, associatorIso, braidingIso, Grothendieck.isoMk, eqToIso]
    simp only [μFunctor_map_id_eqToHom, μFunctor_map_eqToHom_id, eqToHom_map, eqToHom_trans]
    exact heq_eqToHom_of_tgt)

@[scoped simp]
theorem braiding_hom_base [BraidedCategory.{v₁} C] {F : C ⥤ Cat.{v₂, u₂}} [F.LaxBraided]
    (X Y : Grothendieck F) : (β_ X Y).hom.base = (β_ X.base Y.base).hom := rfl

@[scoped simp]
theorem braiding_hom_fiber [BraidedCategory.{v₁} C] {F : C ⥤ Cat.{v₂, u₂}} [F.LaxBraided]
    (X Y : Grothendieck F) :
    (β_ X Y).hom.fiber = eqToHom (braided_obj F X.base Y.base X.fiber Y.fiber) := rfl

/-- Symmetric monoidal category instance on `Grothendieck F` when `C` is symmetric and `F` is lax
braided. -/
scoped instance instSymmetricCategory [SymmetricCategory.{v₁} C] (F : C ⥤ Cat.{v₂, u₂})
    [F.LaxBraided] : SymmetricCategory (Grothendieck F) where
  symmetry X Y := hom_ext_heq _ _ (by simp)
    (by
      dsimp [CategoryStruct.comp, Grothendieck.comp, CategoryStruct.id, Grothendieck.id,
        BraidedCategory.braiding, instBraidedCategory, braidingIso, Grothendieck.isoMk, eqToIso]
      simp only [eqToHom_map, eqToHom_trans]
      exact heq_eqToHom_of_tgt)

/-- The projection functor `Grothendieck.forget F` is braided when `C` is braided and `F` is lax
braided. -/
scoped instance instBraidedForget [BraidedCategory.{v₁} C] (F : C ⥤ Cat.{v₂, u₂}) [F.LaxBraided] :
    (Grothendieck.forget F).Braided where
  braided _ _ := by
    rw [forget_laxMonoidal_μ, forget_laxMonoidal_μ]
    simp [Grothendieck.forget]

end Monoidal

/-! ### 3. Monoidal Functoriality of `Grothendieck.map` and `Grothendieck.pre` -/

section Functoriality

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]

omit [MonoidalCategory.{v₁} C] in
lemma cat_map_id_toFunctor_map (F : C ⥤ Cat.{v₂, u₂}) (X : C) {a b : F.obj X} (u : a ⟶ b) :
    (F.map (𝟙 X)).toFunctor.map u =
      eqToHom (congrArg (fun k : F.obj X ⟶ F.obj X ↦ k.toFunctor.obj a) (F.map_id X)) ≫
        u ≫
        eqToHom (congrArg (fun k : F.obj X ⟶ F.obj X ↦ k.toFunctor.obj b) (F.map_id X).symm) := by
  have h := cat_hom_congr_map (F.map_id X) u
  dsimp only [Cat.Hom.id_toFunctor, Functor.id_map] at h
  rw [← Category.assoc, ← h, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- `Grothendieck.map α` preserves the monoidal unit strictly on objects for any monoidal natural
transformation `α : F ⟶ F'`. -/
theorem map_obj_tensorUnit {F F' : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal] [F'.LaxMonoidal]
    (α : F ⟶ F') [NatTrans.IsMonoidal α] :
    (Grothendieck.map α).obj (𝟙_ (Grothendieck F)) = 𝟙_ (Grothendieck F') :=
  obj_ext rfl <| heq_of_eq <|
    congrArg (fun k : 𝟙_ Cat.{v₂, u₂} ⟶ F'.obj (𝟙_ C) ↦ k.toFunctor.obj ⟨⟨()⟩⟩)
      (NatTrans.IsMonoidal.unit (τ := α))

lemma natTrans_tensor_obj {F F' : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal] [F'.LaxMonoidal]
    (α : F ⟶ F') [NatTrans.IsMonoidal α] (X Y : C) (u : F.obj X) (v : F.obj Y) :
    (α.app (X ⊗ Y)).toFunctor.obj ((μFunctor F X Y).obj (u, v)) =
      (μFunctor F' X Y).obj ((α.app X).toFunctor.obj u, (α.app Y).toFunctor.obj v) :=
  congrArg (fun k : F.obj X ⊗ F.obj Y ⟶ F'.obj (X ⊗ Y) ↦ k.toFunctor.obj (u, v))
    (NatTrans.IsMonoidal.tensor (τ := α) X Y)

lemma natTrans_tensor_map_left {F F' : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal] [F'.LaxMonoidal]
    (α : F ⟶ F') [NatTrans.IsMonoidal α] (Y X' : C) {a b : F.obj Y} (u : a ⟶ b)
    (v : F.obj X') :
    (α.app (Y ⊗ X')).toFunctor.map ((μFunctor F Y X').map (u ×ₘ 𝟙 v)) =
      eqToHom (natTrans_tensor_obj α Y X' a v) ≫
        (μFunctor F' Y X').map ((α.app Y).toFunctor.map u ×ₘ 𝟙 ((α.app X').toFunctor.obj v)) ≫
        eqToHom (natTrans_tensor_obj α Y X' b v).symm := by
  have h := cat_hom_congr_map (NatTrans.IsMonoidal.tensor (τ := α) Y X') (u ×ₘ 𝟙 v)
  simp only [Cat.Hom.comp_toFunctor] at h
  change (α.app (Y ⊗ X')).toFunctor.map ((μFunctor F Y X').map (u ×ₘ 𝟙 v)) ≫
      eqToHom (natTrans_tensor_obj α Y X' b v) =
    eqToHom (natTrans_tensor_obj α Y X' a v) ≫
      (μFunctor F' Y X').map ((α.app Y).toFunctor.map u ×ₘ (α.app X').toFunctor.map (𝟙 v)) at h
  rw [(α.app X').toFunctor.map_id v] at h
  simpa using h =≫ eqToHom (natTrans_tensor_obj α Y X' b v).symm

lemma natTrans_tensor_map_right {F F' : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal] [F'.LaxMonoidal]
    (α : F ⟶ F') [NatTrans.IsMonoidal α] (X' Y : C) (u : F.obj X') {a b : F.obj Y}
    (v : a ⟶ b) :
    (α.app (X' ⊗ Y)).toFunctor.map ((μFunctor F X' Y).map (𝟙 u ×ₘ v)) =
      eqToHom (natTrans_tensor_obj α X' Y u a) ≫
        (μFunctor F' X' Y).map (𝟙 ((α.app X').toFunctor.obj u) ×ₘ (α.app Y).toFunctor.map v) ≫
        eqToHom (natTrans_tensor_obj α X' Y u b).symm := by
  have h := cat_hom_congr_map (NatTrans.IsMonoidal.tensor (τ := α) X' Y) (𝟙 u ×ₘ v)
  simp only [Cat.Hom.comp_toFunctor] at h
  change (α.app (X' ⊗ Y)).toFunctor.map ((μFunctor F X' Y).map (𝟙 u ×ₘ v)) ≫
      eqToHom (natTrans_tensor_obj α X' Y u b) =
    eqToHom (natTrans_tensor_obj α X' Y u a) ≫
      (μFunctor F' X' Y).map ((α.app X').toFunctor.map (𝟙 u) ×ₘ (α.app Y).toFunctor.map v) at h
  rw [(α.app X').toFunctor.map_id u] at h
  simpa using h =≫ eqToHom (natTrans_tensor_obj α X' Y u b).symm

/-- `Grothendieck.map α` preserves tensor products strictly on objects for any monoidal natural
transformation `α : F ⟶ F'`. -/
theorem map_obj_tensorObj {F F' : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal] [F'.LaxMonoidal]
    (α : F ⟶ F') [NatTrans.IsMonoidal α] (X Y : Grothendieck F) :
    (Grothendieck.map α).obj (X ⊗ Y) =
      (Grothendieck.map α).obj X ⊗ (Grothendieck.map α).obj Y :=
  obj_ext rfl (heq_of_eq (natTrans_tensor_obj α X.base Y.base X.fiber Y.fiber))

omit [MonoidalCategory.{v₁} C] in
@[local simp] private lemma gmap_obj_base {F F' : C ⥤ Cat.{v₂, u₂}} (α : F ⟶ F')
    (X : Grothendieck F) : ((Grothendieck.map α).obj X).base = X.base := rfl

omit [MonoidalCategory.{v₁} C] in
@[local simp] private lemma gmap_obj_fiber {F F' : C ⥤ Cat.{v₂, u₂}} (α : F ⟶ F')
    (X : Grothendieck F) :
    ((Grothendieck.map α).obj X).fiber = (α.app X.base).toFunctor.obj X.fiber := rfl

omit [MonoidalCategory.{v₁} C] in
@[local simp] private lemma gmap_map_base {F F' : C ⥤ Cat.{v₂, u₂}} (α : F ⟶ F')
    {X Y : Grothendieck F} (f : X ⟶ Y) : ((Grothendieck.map α).map f).base = f.base := rfl

omit [MonoidalCategory.{v₁} C] in
@[local simp] private lemma gmap_map_fiber {F F' : C ⥤ Cat.{v₂, u₂}} (α : F ⟶ F')
    {X Y : Grothendieck F} (f : X ⟶ Y) :
    ((Grothendieck.map α).map f).fiber =
      (eqToHom (α.naturality f.base).symm).toNatTrans.app X.fiber ≫
        (α.app Y.base).toFunctor.map f.fiber := rfl

lemma mapεIso_hom_fiber_eq {F F' : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal] [F'.LaxMonoidal]
    (α : F ⟶ F') [NatTrans.IsMonoidal α] :
    (F'.map (𝟙 (𝟙_ C))).toFunctor.obj (𝟙_ (Grothendieck F')).fiber =
      ((Grothendieck.map α).obj (𝟙_ (Grothendieck F))).fiber := by
  dsimp [Grothendieck.map]; rw [F'.map_id, Cat.Hom.id_toFunctor]
  exact congrArg (fun k : 𝟙_ Cat.{v₂, u₂} ⟶ F'.obj (𝟙_ C) ↦ k.toFunctor.obj ⟨⟨()⟩⟩)
    (NatTrans.IsMonoidal.unit (τ := α)).symm

/-- Unit isomorphism in `Grothendieck F'` for `Grothendieck.map α`. -/
def mapεIso {F F' : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal] [F'.LaxMonoidal]
    (α : F ⟶ F') [NatTrans.IsMonoidal α] :
    𝟙_ (Grothendieck F') ≅ (Grothendieck.map α).obj (𝟙_ (Grothendieck F)) :=
  Grothendieck.isoMk (Iso.refl (𝟙_ C)) (eqToIso (mapεIso_hom_fiber_eq α))

@[simp] lemma mapεIso_hom_base {F F' : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal] [F'.LaxMonoidal]
    (α : F ⟶ F') [NatTrans.IsMonoidal α] : (mapεIso α).hom.base = 𝟙 (𝟙_ C) := rfl

@[simp] lemma mapεIso_hom_fiber {F F' : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal] [F'.LaxMonoidal]
    (α : F ⟶ F') [NatTrans.IsMonoidal α] :
    (mapεIso α).hom.fiber = eqToHom (mapεIso_hom_fiber_eq α) := rfl

lemma mapμIso_hom_fiber_eq {F F' : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal] [F'.LaxMonoidal]
    (α : F ⟶ F') [NatTrans.IsMonoidal α] (X Y : Grothendieck F) :
    (F'.map (𝟙 (X.base ⊗ Y.base))).toFunctor.obj
        ((Grothendieck.map α).obj X ⊗ (Grothendieck.map α).obj Y).fiber =
      ((Grothendieck.map α).obj (X ⊗ Y)).fiber := by
  dsimp [Grothendieck.map]; rw [F'.map_id, Cat.Hom.id_toFunctor]
  exact (natTrans_tensor_obj α X.base Y.base X.fiber Y.fiber).symm

/-- Tensorator isomorphism in `Grothendieck F'` for `Grothendieck.map α`. -/
def mapμIso {F F' : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal] [F'.LaxMonoidal]
    (α : F ⟶ F') [NatTrans.IsMonoidal α] (X Y : Grothendieck F) :
    (Grothendieck.map α).obj X ⊗ (Grothendieck.map α).obj Y ≅
      (Grothendieck.map α).obj (X ⊗ Y) :=
  Grothendieck.isoMk (Iso.refl (X.base ⊗ Y.base)) (eqToIso (mapμIso_hom_fiber_eq α X Y))

@[simp] lemma mapμIso_hom_base {F F' : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal] [F'.LaxMonoidal]
    (α : F ⟶ F') [NatTrans.IsMonoidal α] (X Y : Grothendieck F) :
    (mapμIso α X Y).hom.base = 𝟙 (X.base ⊗ Y.base) := rfl

@[simp] lemma mapμIso_hom_fiber {F F' : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal] [F'.LaxMonoidal]
    (α : F ⟶ F') [NatTrans.IsMonoidal α] (X Y : Grothendieck F) :
    (mapμIso α X Y).hom.fiber = eqToHom (mapμIso_hom_fiber_eq α X Y) := rfl

private theorem mapCoreMonoidal_laws {F F' : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal] [F'.LaxMonoidal]
    (α : F ⟶ F') [NatTrans.IsMonoidal α] :
    (∀ {X Y : Grothendieck F} (f : X ⟶ Y) (X' : Grothendieck F),
      (mapμIso α X X').hom ≫ (Grothendieck.map α).map (f ▷ X') =
        ((Grothendieck.map α).map f ▷ (Grothendieck.map α).obj X') ≫ (mapμIso α Y X').hom) ∧
    (∀ {X Y : Grothendieck F} (X' : Grothendieck F) (f : X ⟶ Y),
      (mapμIso α X' X).hom ≫ (Grothendieck.map α).map (X' ◁ f) =
        ((Grothendieck.map α).obj X' ◁ (Grothendieck.map α).map f) ≫ (mapμIso α X' Y).hom) ∧
    (∀ X Y Z : Grothendieck F,
      ((mapμIso α X Y).hom ▷ (Grothendieck.map α).obj Z) ≫ (mapμIso α (X ⊗ Y) Z).hom ≫
          (Grothendieck.map α).map (α_ X Y Z).hom =
        (α_ ((Grothendieck.map α).obj X) ((Grothendieck.map α).obj Y)
          ((Grothendieck.map α).obj Z)).hom ≫
          ((Grothendieck.map α).obj X ◁ (mapμIso α Y Z).hom) ≫ (mapμIso α X (Y ⊗ Z)).hom) ∧
    (∀ X : Grothendieck F,
      (λ_ ((Grothendieck.map α).obj X)).hom =
        ((mapεIso α).hom ▷ (Grothendieck.map α).obj X) ≫ (mapμIso α (𝟙_ _) X).hom ≫
          (Grothendieck.map α).map (λ_ X).hom) ∧
    (∀ X : Grothendieck F,
      (ρ_ ((Grothendieck.map α).obj X)).hom =
        ((Grothendieck.map α).obj X ◁ (mapεIso α).hom) ≫ (mapμIso α X (𝟙_ _)).hom ≫
          (Grothendieck.map α).map (ρ_ X).hom) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  iterate 2
    intros
    refine hom_ext_heq _ _ (by simp) ?_
    simp only [comp_fiber, comp_base, tensorObj_base, mapμIso_hom_base, mapμIso_hom_fiber,
      whiskerLeft_base, whiskerRight_base, whiskerLeft_fiber, whiskerRight_fiber, gmap_obj_base,
      gmap_obj_fiber, gmap_map_base, gmap_map_fiber, cat_eqToHom_toNatTrans_app,
      Functor.map_comp, Cat.Hom.comp_toFunctor, eqToHom_map]
    (repeat' erw [μFunctor_map_eqToHom_comp_left]); (repeat' erw [μFunctor_map_eqToHom_comp_right])
    (repeat' erw [cat_map_id_toFunctor_map]); (repeat' erw [cat_toFunctor_map_eqToHom])
    first | rw [natTrans_tensor_map_left] | rw [natTrans_tensor_map_right]
    (repeat' erw [Category.assoc]); (repeat' erw [eqToHom_trans_assoc])
    (repeat' erw [eqToHom_trans]); (repeat' erw [eqToHom_comp_heq_iff])
    (repeat' erw [heq_eqToHom_comp_iff]); (repeat' erw [comp_eqToHom_heq_iff])
    (repeat' erw [heq_comp_eqToHom_iff]); rfl
  all_goals
    intros
    refine hom_ext_heq _ _ (by simp) ?_
    simp only [comp_fiber, comp_base, mapεIso_hom_base, mapεIso_hom_fiber, mapμIso_hom_base,
      mapμIso_hom_fiber, tensorObj_base, tensorUnit_base, whiskerLeft_base, whiskerRight_base,
      whiskerLeft_fiber, whiskerRight_fiber, associator_hom_base, associator_hom_fiber,
      leftUnitor_hom_base, leftUnitor_hom_fiber, rightUnitor_hom_base, rightUnitor_hom_fiber,
      gmap_obj_base, gmap_obj_fiber, gmap_map_base, gmap_map_fiber, Cat.Hom.comp_toFunctor,
      eqToHom_map]
    (repeat' erw [cat_eqToHom_toNatTrans_app]); (repeat' erw [μFunctor_map_eqToHom_id])
    repeat' erw [μFunctor_map_id_eqToHom]
    (repeat' erw [cat_map_id_toFunctor_map]); (repeat' erw [cat_toFunctor_map_eqToHom])
    repeat' erw [Category.assoc]
    repeat' first
      | apply eqToHom_comp_heq | apply heq_eqToHom_comp
      | apply toFunctor_map_eqToHom₂_comp_heq | apply heq_toFunctor_map_eqToHom₂_comp
    exact heq_eqToHom_of_tgt

/-- Core strong monoidal structure on `Grothendieck.map α` for a monoidal natural transformation
`α : F ⟶ F'`. -/
@[implicit_reducible]
def mapCoreMonoidal {F F' : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal] [F'.LaxMonoidal]
    (α : F ⟶ F') [NatTrans.IsMonoidal α] : (Grothendieck.map α).CoreMonoidal where
  εIso := mapεIso α
  μIso := mapμIso α
  μIso_hom_natural_left f X' := by exact ((mapCoreMonoidal_laws α).1 f X').symm
  μIso_hom_natural_right X' f := by exact ((mapCoreMonoidal_laws α).2.1 X' f).symm
  associativity X Y Z := by exact (mapCoreMonoidal_laws α).2.2.1 X Y Z
  left_unitality X := by exact (mapCoreMonoidal_laws α).2.2.2.1 X
  right_unitality X := by exact (mapCoreMonoidal_laws α).2.2.2.2 X

/-- Strong monoidal structure on `Grothendieck.map α` for any monoidal natural transformation
`α : F ⟶ F'`. -/
@[implicit_reducible]
scoped instance instMonoidalMap {F F' : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal] [F'.LaxMonoidal]
    (α : F ⟶ F') [NatTrans.IsMonoidal α] : (Grothendieck.map α).Monoidal :=
  (mapCoreMonoidal α).toMonoidal

/-- Strict monoidal structure on `Grothendieck.map α` for any monoidal natural transformation
`α : F ⟶ F'`. -/
scoped instance instStrictMonoidalMap {F F' : C ⥤ Cat.{v₂, u₂}} [F.LaxMonoidal] [F'.LaxMonoidal]
    (α : F ⟶ F') [NatTrans.IsMonoidal α] : (Grothendieck.map α).StrictMonoidal where
  map_tensorUnit := map_obj_tensorUnit α
  map_tensorObj := map_obj_tensorObj α
  ε_eqToHom := hom_ext_heq _ _
    ((eqToHom_refl _ _).symm.trans (Grothendieck.base_eqToHom (map_obj_tensorUnit α).symm).symm)
    (HEq.trans (heq_eqToHom_of_tgt (h₁ := mapεIso_hom_fiber_eq α))
      (heq_of_eq (Grothendieck.fiber_eqToHom (map_obj_tensorUnit α).symm).symm))
  μ_eqToHom X Y := hom_ext_heq _ _
    ((eqToHom_refl _ _).symm.trans (Grothendieck.base_eqToHom (map_obj_tensorObj α X Y).symm).symm)
    (HEq.trans (heq_eqToHom_of_tgt (h₁ := mapμIso_hom_fiber_eq α X Y))
      (heq_of_eq (Grothendieck.fiber_eqToHom (map_obj_tensorObj α X Y).symm).symm))

/-- `Grothendieck.map α` is braided when `C` is braided, `F, F'` are lax braided, and `α` is
monoidal. -/
scoped instance instBraidedMap [BraidedCategory.{v₁} C] {F F' : C ⥤ Cat.{v₂, u₂}}
    [F.LaxBraided] [F'.LaxBraided] (α : F ⟶ F') [NatTrans.IsMonoidal α] :
    (Grothendieck.map α).Braided where
  braided X Y := hom_ext_heq _ _
    (by
      change 𝟙 _ ≫ ((Grothendieck.map α).map (β_ X Y).hom).base =
        (β_ ((Grothendieck.map α).obj X) ((Grothendieck.map α).obj Y)).hom.base ≫ 𝟙 _
      simp)
    (by
      change ((mapμIso α X Y).hom ≫ (Grothendieck.map α).map (β_ X Y).hom).fiber ≍
        ((β_ ((Grothendieck.map α).obj X) ((Grothendieck.map α).obj Y)).hom ≫
          (mapμIso α Y X).hom).fiber
      simp only [comp_fiber, comp_base, gmap_map_base, gmap_map_fiber, gmap_obj_base,
        gmap_obj_fiber, braiding_hom_base, braiding_hom_fiber, mapμIso_hom_base,
        mapμIso_hom_fiber, Cat.Hom.comp_toFunctor, eqToHom_map]
      repeat' erw [cat_eqToHom_toNatTrans_app]
      (repeat' erw [cat_map_id_toFunctor_map]); (repeat' erw [cat_toFunctor_map_eqToHom])
      repeat' erw [Category.assoc]
      repeat' first | apply eqToHom_comp_heq | apply heq_eqToHom_comp
      exact heq_eqToHom_of_tgt)

variable {D : Type u₃} [Category.{v₃} D] [MonoidalCategory.{v₃} D]

omit [MonoidalCategory.{v₁} C] [MonoidalCategory.{v₃} D] in
@[local simp] private lemma gpre_obj_base (F : C ⥤ Cat.{v₂, u₂}) (G : D ⥤ C)
    (X : Grothendieck (G ⋙ F)) : ((Grothendieck.pre F G).obj X).base = G.obj X.base := rfl

omit [MonoidalCategory.{v₁} C] [MonoidalCategory.{v₃} D] in
@[local simp] private lemma gpre_obj_fiber (F : C ⥤ Cat.{v₂, u₂}) (G : D ⥤ C)
    (X : Grothendieck (G ⋙ F)) : ((Grothendieck.pre F G).obj X).fiber = X.fiber := rfl

omit [MonoidalCategory.{v₁} C] [MonoidalCategory.{v₃} D] in
@[local simp] private lemma gpre_map_base (F : C ⥤ Cat.{v₂, u₂}) (G : D ⥤ C)
    {X Y : Grothendieck (G ⋙ F)} (f : X ⟶ Y) :
    ((Grothendieck.pre F G).map f).base = G.map f.base := rfl

omit [MonoidalCategory.{v₁} C] [MonoidalCategory.{v₃} D] in
@[local simp] private lemma gpre_map_fiber (F : C ⥤ Cat.{v₂, u₂}) (G : D ⥤ C)
    {X Y : Grothendieck (G ⋙ F)} (f : X ⟶ Y) :
    ((Grothendieck.pre F G).map f).fiber = f.fiber := rfl

@[local simp]
lemma μFunctor_comp_map (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal]
    (G : D ⥤ C) [G.LaxMonoidal] (X Y : D)
    {p q : (G ⋙ F).obj X × (G ⋙ F).obj Y} (m : p ⟶ q) :
    (μFunctor (G ⋙ F) X Y).map m =
      (F.map (Functor.LaxMonoidal.μ G X Y)).toFunctor.map
        ((μFunctor F (G.obj X) (G.obj Y)).map m) := rfl

lemma preε_fiber_eq (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] (G : D ⥤ C) [G.LaxMonoidal] :
    (F.map (Functor.LaxMonoidal.ε G)).toFunctor.obj (𝟙_ (Grothendieck F)).fiber =
      ((Grothendieck.pre F G).obj (𝟙_ (Grothendieck (G ⋙ F)))).fiber := rfl

/-- Unit morphism in `Grothendieck F` for `Grothendieck.pre F G`. -/
def preε (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] (G : D ⥤ C) [G.LaxMonoidal] :
    𝟙_ (Grothendieck F) ⟶ (Grothendieck.pre F G).obj (𝟙_ (Grothendieck (G ⋙ F))) :=
  ⟨Functor.LaxMonoidal.ε G, eqToHom (preε_fiber_eq F G)⟩

@[simp] lemma preε_base (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] (G : D ⥤ C) [G.LaxMonoidal] :
    (preε F G).base = Functor.LaxMonoidal.ε G := rfl

@[simp] lemma preε_fiber (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] (G : D ⥤ C) [G.LaxMonoidal] :
    (preε F G).fiber = eqToHom (preε_fiber_eq F G) := rfl

lemma preμ_fiber_eq (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] (G : D ⥤ C) [G.LaxMonoidal]
    (X Y : Grothendieck (G ⋙ F)) :
    (F.map (Functor.LaxMonoidal.μ G X.base Y.base)).toFunctor.obj
        ((Grothendieck.pre F G).obj X ⊗ (Grothendieck.pre F G).obj Y).fiber =
      ((Grothendieck.pre F G).obj (X ⊗ Y)).fiber := rfl

/-- Tensorator morphism in `Grothendieck F` for `Grothendieck.pre F G`. -/
def preμ (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] (G : D ⥤ C) [G.LaxMonoidal]
    (X Y : Grothendieck (G ⋙ F)) :
    (Grothendieck.pre F G).obj X ⊗ (Grothendieck.pre F G).obj Y ⟶
      (Grothendieck.pre F G).obj (X ⊗ Y) :=
  ⟨Functor.LaxMonoidal.μ G X.base Y.base, eqToHom (preμ_fiber_eq F G X Y)⟩

@[simp] lemma preμ_base (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] (G : D ⥤ C) [G.LaxMonoidal]
    (X Y : Grothendieck (G ⋙ F)) :
    (preμ F G X Y).base = Functor.LaxMonoidal.μ G X.base Y.base := rfl

@[simp] lemma preμ_fiber (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal] (G : D ⥤ C) [G.LaxMonoidal]
    (X Y : Grothendieck (G ⋙ F)) : (preμ F G X Y).fiber = eqToHom (preμ_fiber_eq F G X Y) := rfl

/-- Lax monoidal structure on `Grothendieck.pre F G` when `G : D ⥤ C` is lax monoidal. -/
@[implicit_reducible]
scoped instance instLaxMonoidalPre (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal]
    (G : D ⥤ C) [G.LaxMonoidal] : (Grothendieck.pre F G).LaxMonoidal where
  ε := preε F G
  μ := preμ F G
  μ_natural_left f X' := hom_ext_heq _ _ (by simp) (by
    simp only [comp_fiber, whiskerRight_fiber, whiskerRight_base, gpre_obj_base, gpre_obj_fiber,
      gpre_map_base, gpre_map_fiber, preμ_base, preμ_fiber, μFunctor_comp_map, Functor.map_comp,
      Functor.comp_map, eqToHom_map]
    (repeat' erw [Category.id_comp]); (repeat' erw [Category.comp_id])
    (repeat' erw [eqToHom_comp_heq_iff]); (repeat' erw [heq_eqToHom_comp_iff]); rfl)
  μ_natural_right X' f := hom_ext_heq _ _ (by simp) (by
    simp only [comp_fiber, whiskerLeft_fiber, whiskerLeft_base, gpre_obj_base, gpre_obj_fiber,
      gpre_map_base, gpre_map_fiber, preμ_base, preμ_fiber, μFunctor_comp_map, Functor.map_comp,
      Functor.comp_map, eqToHom_map]
    (repeat' erw [Category.id_comp]); (repeat' erw [Category.comp_id])
    (repeat' erw [eqToHom_comp_heq_iff]); (repeat' erw [heq_eqToHom_comp_iff]); rfl)
  associativity X Y Z := hom_ext_heq _ _ (by simp) (by
    simp only [comp_fiber, comp_base, whiskerRight_fiber, whiskerLeft_fiber, whiskerRight_base,
      whiskerLeft_base, tensorObj_base, associator_hom_base, associator_hom_fiber, gpre_obj_base,
      gpre_obj_fiber, gpre_map_base, gpre_map_fiber, preμ_base, preμ_fiber,
      μFunctor_map_eqToHom_id, μFunctor_map_id_eqToHom, Functor.map_comp, Functor.comp_map,
      eqToHom_map, Category.assoc, eqToHom_trans]
    (repeat' erw [cat_toFunctor_map_eqToHom]); (repeat' erw [eqToHom_trans_assoc])
    (repeat' erw [eqToHom_trans]); apply heq_eqToHom_of_tgt)
  left_unitality X := hom_ext_heq _ _ (by simp) (by
    simp only [comp_fiber, comp_base, whiskerRight_fiber, whiskerRight_base, tensorUnit_base,
      leftUnitor_hom_base, leftUnitor_hom_fiber, gpre_obj_base, gpre_obj_fiber, gpre_map_base,
      gpre_map_fiber, preε_base, preε_fiber, preμ_base, preμ_fiber, μFunctor_map_eqToHom_id,
      Functor.map_comp, Functor.comp_map, eqToHom_map, Category.assoc, eqToHom_trans]
    (repeat' erw [cat_toFunctor_map_eqToHom]); (repeat' erw [eqToHom_trans_assoc])
    (repeat' erw [eqToHom_trans]); apply heq_eqToHom_of_tgt)
  right_unitality X := hom_ext_heq _ _ (by simp) (by
    simp only [comp_fiber, comp_base, whiskerLeft_fiber, whiskerLeft_base, tensorUnit_base,
      rightUnitor_hom_base, rightUnitor_hom_fiber, gpre_obj_base, gpre_obj_fiber, gpre_map_base,
      gpre_map_fiber, preε_base, preε_fiber, preμ_base, preμ_fiber, μFunctor_map_id_eqToHom,
      Functor.map_comp, Functor.comp_map, eqToHom_map, Category.assoc, eqToHom_trans]
    (repeat' erw [cat_toFunctor_map_eqToHom]); (repeat' erw [eqToHom_trans_assoc])
    (repeat' erw [eqToHom_trans]); apply heq_eqToHom_of_tgt)

@[scoped simp] theorem pre_laxMonoidal_ε_base (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal]
    (G : D ⥤ C) [G.LaxMonoidal] :
    (Functor.LaxMonoidal.ε (Grothendieck.pre F G)).base = Functor.LaxMonoidal.ε G := rfl

@[scoped simp] theorem pre_laxMonoidal_ε_fiber (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal]
    (G : D ⥤ C) [G.LaxMonoidal] :
    (Functor.LaxMonoidal.ε (Grothendieck.pre F G)).fiber = 𝟙 _ := rfl

@[scoped simp] theorem pre_laxMonoidal_μ_base (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal]
    (G : D ⥤ C) [G.LaxMonoidal] (X Y : Grothendieck (G ⋙ F)) :
    (Functor.LaxMonoidal.μ (Grothendieck.pre F G) X Y).base =
      Functor.LaxMonoidal.μ G X.base Y.base := rfl

@[scoped simp] theorem pre_laxMonoidal_μ_fiber (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal]
    (G : D ⥤ C) [G.LaxMonoidal] (X Y : Grothendieck (G ⋙ F)) :
    (Functor.LaxMonoidal.μ (Grothendieck.pre F G) X Y).fiber = 𝟙 _ := rfl

/-- Core strong monoidal structure on `Grothendieck.pre F G` when `G : D ⥤ C` is strong
monoidal. -/
@[implicit_reducible]
def preCoreMonoidal (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal]
    (G : D ⥤ C) [G.Monoidal] : (Grothendieck.pre F G).CoreMonoidal where
  εIso := Grothendieck.isoMk (Functor.Monoidal.εIso G) (Iso.refl _)
  μIso X Y := Grothendieck.isoMk (Functor.Monoidal.μIso G X.base Y.base) (Iso.refl _)
  μIso_hom_natural_left := Functor.LaxMonoidal.μ_natural_left (Grothendieck.pre F G)
  μIso_hom_natural_right := Functor.LaxMonoidal.μ_natural_right (Grothendieck.pre F G)
  associativity := Functor.LaxMonoidal.associativity (Grothendieck.pre F G)
  left_unitality := Functor.LaxMonoidal.left_unitality (Grothendieck.pre F G)
  right_unitality := Functor.LaxMonoidal.right_unitality (Grothendieck.pre F G)

/-- Oplax monoidal structure on `Grothendieck.pre F G` when `G : D ⥤ C` is strong monoidal. -/
@[implicit_reducible]
scoped instance instOplaxMonoidalPre (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal]
    (G : D ⥤ C) [G.Monoidal] : (Grothendieck.pre F G).OplaxMonoidal :=
  (preCoreMonoidal F G).toOplaxMonoidal

/-- Strong monoidal structure on `Grothendieck.pre F G` when `G : D ⥤ C` is strong monoidal. -/
@[implicit_reducible]
scoped instance instMonoidalPre (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal]
    (G : D ⥤ C) [G.Monoidal] : (Grothendieck.pre F G).Monoidal :=
  (preCoreMonoidal F G).toMonoidal

theorem pre_obj_tensorUnit (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal]
    (G : D ⥤ C) [G.Monoidal] [G.StrictMonoidal] :
    (Grothendieck.pre F G).obj (𝟙_ (Grothendieck (G ⋙ F))) = 𝟙_ (Grothendieck F) := by
  have hb := Functor.StrictMonoidal.map_tensorUnit (F := G)
  refine obj_ext hb ?_
  change HEq ((F.map (Functor.LaxMonoidal.ε G)).toFunctor.obj _) _
  rw [Functor.StrictMonoidal.ε_eqToHom (F := G), eqToHom_map]
  exact cat_eqToHom_obj_heq (congrArg F.obj hb.symm) _

theorem pre_obj_tensorObj (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal]
    (G : D ⥤ C) [G.Monoidal] [G.StrictMonoidal] (X Y : Grothendieck (G ⋙ F)) :
    (Grothendieck.pre F G).obj (X ⊗ Y) =
      (Grothendieck.pre F G).obj X ⊗ (Grothendieck.pre F G).obj Y := by
  have hb := Functor.StrictMonoidal.map_tensorObj (F := G) X.base Y.base
  refine obj_ext hb ?_
  change HEq ((F.map (Functor.LaxMonoidal.μ G X.base Y.base)).toFunctor.obj _) _
  rw [Functor.StrictMonoidal.μ_eqToHom (F := G) X.base Y.base, eqToHom_map]
  exact cat_eqToHom_obj_heq (congrArg F.obj hb.symm) _

/-- Strict monoidal structure on `Grothendieck.pre F G` when `G : D ⥤ C` is strict monoidal. -/
scoped instance instStrictMonoidalPre (F : C ⥤ Cat.{v₂, u₂}) [F.LaxMonoidal]
    (G : D ⥤ C) [G.Monoidal] [G.StrictMonoidal] : (Grothendieck.pre F G).StrictMonoidal where
  map_tensorUnit := pre_obj_tensorUnit F G
  map_tensorObj := pre_obj_tensorObj F G
  ε_eqToHom := hom_ext_heq _ _
    ((Functor.StrictMonoidal.ε_eqToHom (F := G)).trans
      (Grothendieck.base_eqToHom (pre_obj_tensorUnit F G).symm).symm)
    (HEq.trans id_heq_eqToHom_of_tgt
      (heq_of_eq (Grothendieck.fiber_eqToHom (pre_obj_tensorUnit F G).symm).symm))
  μ_eqToHom X Y := hom_ext_heq _ _
    ((Functor.StrictMonoidal.μ_eqToHom (F := G) X.base Y.base).trans
      (Grothendieck.base_eqToHom (pre_obj_tensorObj F G X Y).symm).symm)
    (HEq.trans id_heq_eqToHom_of_tgt
      (heq_of_eq (Grothendieck.fiber_eqToHom (pre_obj_tensorObj F G X Y).symm).symm))

/-- Lax braided structure on `Grothendieck.pre F G` when `G : D ⥤ C` is lax braided. -/
scoped instance instLaxBraidedPre [BraidedCategory.{v₁} C] [BraidedCategory.{v₃} D]
    (F : C ⥤ Cat.{v₂, u₂}) [F.LaxBraided] (G : D ⥤ C) [G.LaxBraided] :
    (Grothendieck.pre F G).LaxBraided where
  braided X Y := hom_ext_heq _ _ (by simp [Functor.LaxBraided.braided])
    (by
      change (preμ F G X Y ≫ (Grothendieck.pre F G).map (β_ X Y).hom).fiber ≍
        ((β_ ((Grothendieck.pre F G).obj X) ((Grothendieck.pre F G).obj Y)).hom ≫
          preμ F G Y X).fiber
      simp only [comp_fiber, comp_base, gpre_map_base, gpre_map_fiber, gpre_obj_base,
        gpre_obj_fiber, braiding_hom_base, braiding_hom_fiber, preμ_base, preμ_fiber,
        Functor.comp_map, eqToHom_map, eqToHom_trans]
      (repeat' erw [eqToHom_trans]); apply heq_eqToHom_of_tgt)

/-- Braided structure on `Grothendieck.pre F G` when `G : D ⥤ C` is braided strong monoidal. -/
scoped instance instBraidedPre [BraidedCategory.{v₁} C] [BraidedCategory.{v₃} D]
    (F : C ⥤ Cat.{v₂, u₂}) [F.LaxBraided] (G : D ⥤ C) [G.Braided] :
    (Grothendieck.pre F G).Braided where

end Functoriality

/-! ### 4. Concrete Non-Degenerate Witness -/

section Witnesses

/-- Constant functor `TauCeti.FiniteBijection ⥤ Cat.{0, 0}` valued at `Discrete Bool`. -/
@[implicit_reducible]
def constDiscreteBool : TauCeti.FiniteBijection ⥤ Cat.{0, 0} where
  obj _ := Cat.of (Discrete Bool)
  map _ := 𝟙 (Cat.of (Discrete Bool))

/-- Lax monoidal structure on `constDiscreteBool` via boolean disjunction on fibers. -/
instance instLaxMonoidalConstDiscreteBool : constDiscreteBool.LaxMonoidal where
  ε := (Functor.const _ |>.obj (⟨false⟩ : Discrete Bool)).toCatHom
  μ _ _ :=
    ({ obj := fun p : Discrete Bool × Discrete Bool ↦ ⟨p.1.as || p.2.as⟩
       map := fun {p q} (f : p ⟶ q) ↦
         Discrete.eqToHom (by
           rw [Discrete.eq_of_hom f.1, Discrete.eq_of_hom f.2]) } :
      Discrete Bool × Discrete Bool ⥤ Discrete Bool).toCatHom
  μ_natural_left _ _ := Cat.Hom.ext <| Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Discrete.hom_eq)
  μ_natural_right _ _ := Cat.Hom.ext <| Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Discrete.hom_eq)
  associativity _ _ _ := Cat.Hom.ext <| Functor.ext
    (fun p ↦ Discrete.ext (Bool.or_assoc p.1.1.as p.1.2.as p.2.as))
    (fun _ _ _ ↦ Discrete.hom_eq)
  left_unitality _ := Cat.Hom.ext <| Functor.ext
    (fun p ↦ Discrete.ext (Bool.false_or p.2.as).symm)
    (fun _ _ _ ↦ Discrete.hom_eq)
  right_unitality _ := Cat.Hom.ext <| Functor.ext
    (fun p ↦ Discrete.ext (Bool.or_false p.1.as).symm)
    (fun _ _ _ ↦ Discrete.hom_eq)

/-- Lax braided structure on `constDiscreteBool` via commutativity of boolean disjunction. -/
instance instLaxBraidedConstDiscreteBool : constDiscreteBool.LaxBraided where
  braided _ _ := Cat.Hom.ext <| Functor.ext
    (fun p ↦ Discrete.ext (Bool.or_comm p.1.as p.2.as))
    (fun _ _ _ ↦ Discrete.hom_eq)

/-- Concrete non-degeneracy witness: `Grothendieck constDiscreteBool` is a strict symmetric monoidal
category whose tensor product combines arity addition on `TauCeti.FiniteBijection` with boolean
disjunction on fibers, and whose braiding on `(⟨1, true⟩, ⟨1, false⟩)` is non-identity. -/
theorem nontrivial_braiding_constDiscreteBool :
    let X : Grothendieck constDiscreteBool := ⟨TauCeti.FiniteBijection.mk 1, ⟨true⟩⟩
    let Y : Grothendieck constDiscreteBool := ⟨TauCeti.FiniteBijection.mk 1, ⟨false⟩⟩
    (X ⊗ Y).base.len = 2 ∧ (X ⊗ Y).fiber = ⟨true⟩ ∧
      (β_ X Y).hom.base ≠ 𝟙 (TauCeti.FiniteBijection.mk 1 ⊗ TauCeti.FiniteBijection.mk 1) := by
  refine ⟨rfl, rfl, fun h ↦ ?_⟩
  rw [braiding_hom_base] at h
  have hval := congrArg (fun g :
      (TauCeti.FiniteBijection.mk 1 ⊗ TauCeti.FiniteBijection.mk 1) ⟶ _ ↦
      (g.toEquiv (Fin.castAdd 1 (0 : Fin 1)) : ℕ)) h
  rw [TauCeti.FiniteBijection.toEquiv_braiding_hom_castAdd] at hval
  exact absurd hval (by decide)

end Witnesses

end CategoryTheory.Grothendieck
