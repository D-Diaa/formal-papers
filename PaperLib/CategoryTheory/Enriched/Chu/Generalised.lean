module

public import PaperLib.CategoryTheory.Enriched.Chu.Basic
public import Mathlib.CategoryTheory.Functor.Const

/-!
# Generalised Chu Categories over Endofunctors

This module defines the generalised Chu category `PaperLib.CategoryTheory.GenChu C Γ` over a
category `C` with chosen finite products (`CartesianMonoidalCategory C`) and an endofunctor
`Γ : C ⥤ C`, together with:

- The embedding `PaperLib.CategoryTheory.GenChu.ofConst` of the ordinary Chu category `Chu C γ`
  into `GenChu C ((CategoryTheory.Functor.const C).obj γ)`.
- The generalised local Chu functor
  `PaperLib.CategoryTheory.GenChu.localFunctor C : (C ⥤ C) ⥤ Cat` and its full-embedding
  preservation on componentwise monomorphisms.
- The category `PaperLib.CategoryTheory.CCCatEnd` of pairs `(C, Γ)` of a cartesian closed
  category and an endofunctor, with morphisms `(F, η)` where `F` preserves binary products and
  `η : Γ ⋙ F ⟶ F ⋙ Δ`.
- The generalised global Chu functor
  `PaperLib.CategoryTheory.GenChu.globalFunctor : CCCatEnd ⥤ Cat` and its full-embedding
  preservation when `F` is a full embedding and `η` is componentwise monic.
- The category `PaperLib.CategoryTheory.PredCat C` of monomorphisms in `C`
  (`(x, a, i : a ⟶ x)` with `[Mono i]`) and its strict generalised Chu representation
  `PaperLib.CategoryTheory.GenChu.predRepr C : PredCat C ⥤ GenChu C (𝟭 C)`.

## Main declarations

- `PaperLib.CategoryTheory.GenChu`, `PaperLib.CategoryTheory.GenChu.Hom`,
  `PaperLib.CategoryTheory.GenChu.instCategory`
- `PaperLib.CategoryTheory.GenChu.ofConst`, `PaperLib.CategoryTheory.GenChu.isEmbedding_ofConst`
- `PaperLib.CategoryTheory.GenChu.mapEndo`, `PaperLib.CategoryTheory.GenChu.localFunctor`,
  `PaperLib.CategoryTheory.GenChu.isRepresentation_mapEndo_of_mono`
- `PaperLib.CategoryTheory.GenChu.mapFunctor`, `PaperLib.CategoryTheory.CCCatEnd`,
  `PaperLib.CategoryTheory.GenChu.globalFunctor`,
  `PaperLib.CategoryTheory.GenChu.isRepresentation_mapFunctor`
- `PaperLib.CategoryTheory.PredCat`, `PaperLib.CategoryTheory.PredCat.Hom`,
  `PaperLib.CategoryTheory.PredCat.instCategory`
- `PaperLib.CategoryTheory.GenChu.predRepr`,
  `PaperLib.CategoryTheory.GenChu.isRepresentation_predRepr`

## References

- M. Barr, *\*-Autonomous Categories*, Lecture Notes in Mathematics 752, Springer-Verlag,
  Berlin, 1979. DOI: `10.1007/bfb0064579`.
- M. Barr, *The Chu construction*, Theory and Applications of Categories 2 (1996), 17–35.
  DOI: `10.70930/tac/fdcpc2vj`.
- V. Pratt, *Chu spaces from the representational viewpoint*, Annals of Pure and Applied Logic
  96 (1999), 319–333. DOI: `10.1016/s0168-0072(98)00043-8`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace PaperLib.CategoryTheory

universe v u v₁ u₁ v₂ u₂

/-! ### The generalised Chu category `GenChu C Γ` -/

section GenChuCategory

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]

/-- An object of the generalised Chu category `GenChu C Γ` over a category `C` with chosen
finite products and an endofunctor `Γ : C ⥤ C` is a quadruple `(base; left, eval, right)`
with `eval : left ⊗ right ⟶ Γ.obj base`. -/
@[ext]
structure GenChu (Γ : C ⥤ C) where
  /-- The base (index) object in `C`. -/
  base : C
  /-- The covariant (left) object in `C`. -/
  left : C
  /-- The contravariant (right) object in `C`. -/
  right : C
  /-- The evaluation morphism `left ⊗ right ⟶ Γ.obj base`. -/
  eval : left ⊗ right ⟶ Γ.obj base

namespace GenChu

variable {C} {Γ : C ⥤ C}

/-- A morphism in `GenChu C Γ` from `A` to `B` is a triple `(zero, plus, minus)` with
`zero : A.base ⟶ B.base`, `plus : A.left ⟶ B.left`, `minus : B.right ⟶ A.right` satisfying
`(A.left ◁ minus) ≫ A.eval ≫ Γ.map zero = (plus ▷ B.right) ≫ B.eval`. -/
@[ext]
structure Hom (A B : GenChu C Γ) where
  /-- The morphism on base objects `A.base ⟶ B.base`. -/
  zero : A.base ⟶ B.base
  /-- The covariant morphism `A.left ⟶ B.left`. -/
  plus : A.left ⟶ B.left
  /-- The contravariant morphism `B.right ⟶ A.right`. -/
  minus : B.right ⟶ A.right
  /-- The generalised Chu commutativity condition. -/
  comm : (A.left ◁ minus) ≫ A.eval ≫ Γ.map zero = (plus ▷ B.right) ≫ B.eval

/-- Identity morphism in `GenChu C Γ`. -/
@[expose]
def id (A : GenChu C Γ) : Hom A A where
  zero := 𝟙 A.base
  plus := 𝟙 A.left
  minus := 𝟙 A.right
  comm := by simp

/-- Composition of morphisms in `GenChu C Γ`. -/
@[expose]
def comp {A B D : GenChu C Γ} (φ : Hom A B) (θ : Hom B D) : Hom A D where
  zero := φ.zero ≫ θ.zero
  plus := φ.plus ≫ θ.plus
  minus := θ.minus ≫ φ.minus
  comm := by
    calc
      (A.left ◁ (θ.minus ≫ φ.minus)) ≫ A.eval ≫ Γ.map (φ.zero ≫ θ.zero)
        = (A.left ◁ θ.minus) ≫ ((A.left ◁ φ.minus) ≫ A.eval ≫ Γ.map φ.zero) ≫ Γ.map θ.zero := by
            rw [MonoidalCategory.whiskerLeft_comp, Γ.map_comp, Category.assoc, Category.assoc,
              Category.assoc]
      _ = (A.left ◁ θ.minus) ≫ ((φ.plus ▷ B.right) ≫ B.eval) ≫ Γ.map θ.zero := by rw [φ.comm]
      _ = ((A.left ◁ θ.minus) ≫ (φ.plus ▷ B.right)) ≫ B.eval ≫ Γ.map θ.zero := by
            simp only [Category.assoc]
      _ = ((φ.plus ▷ D.right) ≫ (B.left ◁ θ.minus)) ≫ B.eval ≫ Γ.map θ.zero := by
            rw [MonoidalCategory.whisker_exchange]
      _ = (φ.plus ▷ D.right) ≫ (B.left ◁ θ.minus) ≫ B.eval ≫ Γ.map θ.zero := by
            rw [Category.assoc]
      _ = (φ.plus ▷ D.right) ≫ (θ.plus ▷ D.right) ≫ D.eval := by rw [θ.comm]
      _ = ((φ.plus ≫ θ.plus) ▷ D.right) ≫ D.eval := by
            rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight]

/-- Category structure on `GenChu C Γ`. -/
instance instCategory : Category.{v} (GenChu C Γ) where
  Hom := Hom
  id := id
  comp := comp
  id_comp _ := by ext <;> simp [id, comp]
  comp_id _ := by ext <;> simp [id, comp]
  assoc _ _ _ := by ext <;> simp [comp]

@[simp, grind =]
lemma id_zero (A : GenChu C Γ) : (𝟙 A : A ⟶ A).zero = 𝟙 A.base := rfl

@[simp, grind =]
lemma id_plus (A : GenChu C Γ) : (𝟙 A : A ⟶ A).plus = 𝟙 A.left := rfl

@[simp, grind =]
lemma id_minus (A : GenChu C Γ) : (𝟙 A : A ⟶ A).minus = 𝟙 A.right := rfl

@[simp, grind =]
lemma comp_zero {A B D : GenChu C Γ} (φ : A ⟶ B) (θ : B ⟶ D) :
    (φ ≫ θ).zero = φ.zero ≫ θ.zero := rfl

@[simp, grind =]
lemma comp_plus {A B D : GenChu C Γ} (φ : A ⟶ B) (θ : B ⟶ D) :
    (φ ≫ θ).plus = φ.plus ≫ θ.plus := rfl

@[simp, grind =]
lemma comp_minus {A B D : GenChu C Γ} (φ : A ⟶ B) (θ : B ⟶ D) :
    (φ ≫ θ).minus = θ.minus ≫ φ.minus := rfl

@[ext]
lemma hom_ext {A B : GenChu C Γ} {φ ψ : A ⟶ B}
    (h₀ : φ.zero = ψ.zero) (h₁ : φ.plus = ψ.plus) (h₂ : φ.minus = ψ.minus) : φ = ψ :=
  Hom.ext h₀ h₁ h₂

/-! ### Embedding `Chu C γ` into `GenChu C (const γ)` -/

/-- The embedding `E^γ : Chu C γ ⥤ GenChu C ((CategoryTheory.Functor.const C).obj γ)` sending
`(a, f, b)` to `(γ; a, f, b)` and `(φ⁺, φ⁻)` to `(𝟙 γ, φ⁺, φ⁻)`. -/
@[expose, simps]
def ofConst (γ : C) : Chu C γ ⥤ GenChu C ((_root_.CategoryTheory.Functor.const C).obj γ) where
  obj A := ⟨γ, A.left, A.right, A.eval⟩
  map φ :=
    { zero := 𝟙 γ
      plus := φ.plus
      minus := φ.minus
      comm := by simpa using φ.comm }
  map_id _ := by apply GenChu.hom_ext <;> rfl
  map_comp _ _ := by apply GenChu.hom_ext <;> simp

/-- `ofConst γ` is an embedding of `Chu C γ` into
`GenChu C ((CategoryTheory.Functor.const C).obj γ)`. -/
theorem isEmbedding_ofConst (γ : C) : Functor.IsEmbedding (ofConst γ) where
  obj_injective := by
    intro A B h
    cases A with
    | mk a₁ x₁ f₁ =>
      cases B with
      | mk a₂ x₂ f₂ =>
        simp only [ofConst, GenChu.mk.injEq] at h
        obtain ⟨_, rfl, rfl, hf⟩ := h
        cases eq_of_heq hf
        rfl
  faithful :=
    { map_injective := fun {A B} {φ ψ} h ↦ by
        apply Chu.hom_ext
        · exact congrArg Hom.plus h
        · exact congrArg Hom.minus h }

/-! ### The generalised local Chu functor -/

/-- Pushforward functor `GenChu C Γ ⥤ GenChu C Δ` induced by a natural transformation
`η : Γ ⟶ Δ`. -/
@[expose, simps]
def mapEndo {Γ Δ : C ⥤ C} (η : Γ ⟶ Δ) : GenChu C Γ ⥤ GenChu C Δ where
  obj A := ⟨A.base, A.left, A.right, A.eval ≫ η.app A.base⟩
  map {A B} φ :=
    { zero := φ.zero
      plus := φ.plus
      minus := φ.minus
      comm := by
        dsimp
        have hnat : η.app A.base ≫ Δ.map φ.zero = Γ.map φ.zero ≫ η.app B.base :=
          (η.naturality φ.zero).symm
        calc
          (A.left ◁ φ.minus) ≫ (A.eval ≫ η.app A.base) ≫ Δ.map φ.zero
            = (A.left ◁ φ.minus) ≫ A.eval ≫ (η.app A.base ≫ Δ.map φ.zero) := by
                simp only [Category.assoc]
          _ = ((A.left ◁ φ.minus) ≫ A.eval ≫ Γ.map φ.zero) ≫ η.app B.base := by
                rw [hnat]; simp only [Category.assoc]
          _ = ((φ.plus ▷ B.right) ≫ B.eval) ≫ η.app B.base := by rw [φ.comm]
          _ = (φ.plus ▷ B.right) ≫ B.eval ≫ η.app B.base := by rw [Category.assoc] }
  map_id _ := by apply GenChu.hom_ext <;> rfl
  map_comp _ _ := by apply GenChu.hom_ext <;> rfl

/-- `eqToHom` on generalised Chu spaces induces `eqToHom` on the `zero` component. -/
lemma eqToHom_zero {A B : GenChu C Γ} (h : A = B) :
    (eqToHom h).zero = eqToHom (congrArg GenChu.base h) := by
  subst h; rfl

/-- `eqToHom` on generalised Chu spaces induces `eqToHom` on the `plus` component. -/
lemma eqToHom_plus {A B : GenChu C Γ} (h : A = B) :
    (eqToHom h).plus = eqToHom (congrArg GenChu.left h) := by
  subst h; rfl

/-- `eqToHom` on generalised Chu spaces induces `eqToHom` on the `minus` component. -/
lemma eqToHom_minus {A B : GenChu C Γ} (h : A = B) :
    (eqToHom h).minus = eqToHom (congrArg GenChu.right h).symm := by
  subst h; rfl

omit [CartesianMonoidalCategory C] in
private lemma eq_comp_eqToHom_of_heq {a₁ b₁ a₂ b₂ : C} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {p₁ : a₁ ⟶ b₁} {p₂ : a₂ ⟶ b₂} (hp : HEq p₁ p₂) :
    p₁ = eqToHom ha ≫ p₂ ≫ eqToHom hb.symm := by
  subst ha; subst hb
  cases eq_of_heq hp
  simp

/-- Extensionality for functors into `GenChu C Γ` via heterogeneously equal components. -/
lemma functor_ext_heq {D : Type u₁} [Category.{v₁} D] {F G : D ⥤ GenChu C Γ}
    (hobj : ∀ X, F.obj X = G.obj X)
    (hzero : ∀ {X Y : D} (f : X ⟶ Y), HEq (F.map f).zero (G.map f).zero)
    (hplus : ∀ {X Y : D} (f : X ⟶ Y), HEq (F.map f).plus (G.map f).plus)
    (hminus : ∀ {X Y : D} (f : X ⟶ Y), HEq (F.map f).minus (G.map f).minus) : F = G := by
  refine _root_.CategoryTheory.Functor.ext hobj (fun X Y f ↦ ?_)
  apply GenChu.hom_ext
  · rw [comp_zero, comp_zero, eqToHom_zero, eqToHom_zero]
    exact eq_comp_eqToHom_of_heq (congrArg GenChu.base (hobj X)) (congrArg GenChu.base (hobj Y))
      (hzero f)
  · rw [comp_plus, comp_plus, eqToHom_plus, eqToHom_plus]
    exact eq_comp_eqToHom_of_heq (congrArg GenChu.left (hobj X)) (congrArg GenChu.left (hobj Y))
      (hplus f)
  · rw [comp_minus, comp_minus, eqToHom_minus, eqToHom_minus, Category.assoc]
    exact eq_comp_eqToHom_of_heq (congrArg GenChu.right (hobj Y)) (congrArg GenChu.right (hobj X))
      (hminus f)

end GenChu

end GenChuCategory

namespace GenChu

section LocalFunctorObj

/-- The generalised local Chu functor `Chu^C : (C ⥤ C) ⥤ Cat` sending an endofunctor `Γ` to
`GenChu C Γ` and a natural transformation `η : Γ ⟶ Δ` to `mapEndo η`. -/
@[expose]
def localFunctor (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] :
    (C ⥤ C) ⥤ Cat.{v, max u v} where
  obj Γ := Cat.of (GenChu C Γ)
  map η := (mapEndo η).toCatHom
  map_id Γ := by
    apply Cat.Hom.ext
    refine GenChu.functor_ext_heq (fun A ↦ ?_) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
      (fun _ ↦ HEq.rfl)
    cases A; simp [mapEndo]
  map_comp η θ := by
    apply Cat.Hom.ext
    refine GenChu.functor_ext_heq (fun A ↦ ?_) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
      (fun _ ↦ HEq.rfl)
    cases A; simp [mapEndo, Category.assoc]

section LocalFunctorLemmas

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

@[simp, grind =]
lemma localFunctor_obj (Γ : C ⥤ C) : (localFunctor C).obj Γ = Cat.of (GenChu C Γ) := rfl

@[simp, grind =]
lemma localFunctor_map {Γ Δ : C ⥤ C} (η : Γ ⟶ Δ) :
    ((localFunctor C).map η).toFunctor = mapEndo η := rfl

/-- If every component `η.app x` is a monomorphism, then `mapEndo η` is a full embedding
(representation) of `GenChu C Γ` into `GenChu C Δ`. -/
theorem isRepresentation_mapEndo_of_mono {Γ Δ : C ⥤ C} (η : Γ ⟶ Δ)
    [∀ x : C, Mono (η.app x)] : Functor.IsRepresentation (mapEndo η) where
  obj_injective := by
    intro A B h
    cases A with
    | mk x₁ a₁ b₁ f₁ =>
      cases B with
      | mk x₂ a₂ b₂ f₂ =>
        simp only [mapEndo, GenChu.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, hf⟩ := h
        have hfeq : f₁ ≫ η.app x₁ = f₂ ≫ η.app x₁ := eq_of_heq hf
        have hff : f₁ = f₂ := (cancel_mono (η.app x₁)).mp hfeq
        simp [hff]
  faithful :=
    { map_injective := fun {A B} {φ ψ} h ↦ by
        apply GenChu.hom_ext
        · exact congrArg (fun k : (mapEndo η).obj A ⟶ (mapEndo η).obj B ↦ k.zero) h
        · exact congrArg (fun k : (mapEndo η).obj A ⟶ (mapEndo η).obj B ↦ k.plus) h
        · exact congrArg (fun k : (mapEndo η).obj A ⟶ (mapEndo η).obj B ↦ k.minus) h }
  full :=
    { map_surjective := fun {A B} ψ ↦ by
        let z : A.base ⟶ B.base := ψ.zero
        let p : A.left ⟶ B.left := ψ.plus
        let m : B.right ⟶ A.right := ψ.minus
        refine ⟨⟨z, p, m, ?_⟩, by apply GenChu.hom_ext <;> rfl⟩
        apply (cancel_mono (η.app B.base)).mp
        have hc : (A.left ◁ m) ≫ (A.eval ≫ η.app A.base) ≫ Δ.map z =
            (p ▷ B.right) ≫ B.eval ≫ η.app B.base := ψ.comm
        rw [Category.assoc, Category.assoc, η.naturality z]
        simpa [Category.assoc] using hc }

end LocalFunctorLemmas

end LocalFunctorObj

/-! ### The generalised global Chu functor -/

section GlobalFunctor

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
variable {D : Type u₁} [Category.{v₁} D] [CartesianMonoidalCategory D]

/-- Given a binary-product-preserving functor `F : C ⥤ D`, endofunctors `Γ : C ⥤ C` and
`Δ : D ⥤ D`, and a natural transformation `η : Γ ⋙ F ⟶ F ⋙ Δ`, the induced functor
`F_* : GenChu C Γ ⥤ GenChu D Δ`. -/
@[expose]
noncomputable def mapFunctor (F : C ⥤ D) [PreservesLimitsOfShape (Discrete WalkingPair) F]
    {Γ : C ⥤ C} {Δ : D ⥤ D} (η : Γ ⋙ F ⟶ F ⋙ Δ) : GenChu C Γ ⥤ GenChu D Δ where
  obj A :=
    ⟨F.obj A.base, F.obj A.left, F.obj A.right,
      inv (CartesianMonoidalCategory.prodComparison F A.left A.right) ≫
        F.map A.eval ≫ η.app A.base⟩
  map {A B} ψ :=
    { zero := F.map ψ.zero
      plus := F.map ψ.plus
      minus := F.map ψ.minus
      comm := by
        dsimp
        have hnat : η.app A.base ≫ Δ.map (F.map ψ.zero) =
            F.map (Γ.map ψ.zero) ≫ η.app B.base := by
          simpa using (η.naturality ψ.zero).symm
        calc
          (F.obj A.left ◁ F.map ψ.minus) ≫
              (inv (CartesianMonoidalCategory.prodComparison F A.left A.right) ≫
                F.map A.eval ≫ η.app A.base) ≫ Δ.map (F.map ψ.zero)
            = ((F.obj A.left ◁ F.map ψ.minus) ≫
                inv (CartesianMonoidalCategory.prodComparison F A.left A.right)) ≫
                F.map A.eval ≫ (η.app A.base ≫ Δ.map (F.map ψ.zero)) := by
                simp only [Category.assoc]
          _ = (inv (CartesianMonoidalCategory.prodComparison F A.left B.right) ≫
                F.map (A.left ◁ ψ.minus)) ≫
                F.map A.eval ≫ (F.map (Γ.map ψ.zero) ≫ η.app B.base) := by
                rw [← CartesianMonoidalCategory.prodComparison_inv_natural_whiskerLeft, hnat]
          _ = inv (CartesianMonoidalCategory.prodComparison F A.left B.right) ≫
                F.map ((A.left ◁ ψ.minus) ≫ A.eval ≫ Γ.map ψ.zero) ≫ η.app B.base := by
                simp only [F.map_comp, Category.assoc]
          _ = inv (CartesianMonoidalCategory.prodComparison F A.left B.right) ≫
                F.map ((ψ.plus ▷ B.right) ≫ B.eval) ≫ η.app B.base := by rw [ψ.comm]
          _ = (inv (CartesianMonoidalCategory.prodComparison F A.left B.right) ≫
                F.map (ψ.plus ▷ B.right)) ≫ F.map B.eval ≫ η.app B.base := by
                simp only [F.map_comp, Category.assoc]
          _ = (F.map ψ.plus ▷ F.obj B.right) ≫
                inv (CartesianMonoidalCategory.prodComparison F B.left B.right) ≫
                F.map B.eval ≫ η.app B.base := by
                rw [CartesianMonoidalCategory.prodComparison_inv_natural_whiskerRight,
                  Category.assoc] }
  map_id A := by apply GenChu.hom_ext <;> simp
  map_comp ψ θ := by apply GenChu.hom_ext <;> simp

@[simp, grind =]
lemma mapFunctor_obj_base (F : C ⥤ D) [PreservesLimitsOfShape (Discrete WalkingPair) F]
    {Γ : C ⥤ C} {Δ : D ⥤ D} (η : Γ ⋙ F ⟶ F ⋙ Δ) (A : GenChu C Γ) :
    ((mapFunctor F η).obj A).base = F.obj A.base := rfl

@[simp, grind =]
lemma mapFunctor_obj_left (F : C ⥤ D) [PreservesLimitsOfShape (Discrete WalkingPair) F]
    {Γ : C ⥤ C} {Δ : D ⥤ D} (η : Γ ⋙ F ⟶ F ⋙ Δ) (A : GenChu C Γ) :
    ((mapFunctor F η).obj A).left = F.obj A.left := rfl

@[simp, grind =]
lemma mapFunctor_obj_right (F : C ⥤ D) [PreservesLimitsOfShape (Discrete WalkingPair) F]
    {Γ : C ⥤ C} {Δ : D ⥤ D} (η : Γ ⋙ F ⟶ F ⋙ Δ) (A : GenChu C Γ) :
    ((mapFunctor F η).obj A).right = F.obj A.right := rfl

@[simp, grind =]
lemma mapFunctor_obj_eval (F : C ⥤ D) [PreservesLimitsOfShape (Discrete WalkingPair) F]
    {Γ : C ⥤ C} {Δ : D ⥤ D} (η : Γ ⋙ F ⟶ F ⋙ Δ) (A : GenChu C Γ) :
    ((mapFunctor F η).obj A).eval =
      inv (CartesianMonoidalCategory.prodComparison F A.left A.right) ≫
        F.map A.eval ≫ η.app A.base := rfl

@[simp, grind =]
lemma mapFunctor_map_zero (F : C ⥤ D) [PreservesLimitsOfShape (Discrete WalkingPair) F]
    {Γ : C ⥤ C} {Δ : D ⥤ D} (η : Γ ⋙ F ⟶ F ⋙ Δ) {A B : GenChu C Γ} (ψ : A ⟶ B) :
    ((mapFunctor F η).map ψ).zero = F.map ψ.zero := rfl

@[simp, grind =]
lemma mapFunctor_map_plus (F : C ⥤ D) [PreservesLimitsOfShape (Discrete WalkingPair) F]
    {Γ : C ⥤ C} {Δ : D ⥤ D} (η : Γ ⋙ F ⟶ F ⋙ Δ) {A B : GenChu C Γ} (ψ : A ⟶ B) :
    ((mapFunctor F η).map ψ).plus = F.map ψ.plus := rfl

@[simp, grind =]
lemma mapFunctor_map_minus (F : C ⥤ D) [PreservesLimitsOfShape (Discrete WalkingPair) F]
    {Γ : C ⥤ C} {Δ : D ⥤ D} (η : Γ ⋙ F ⟶ F ⋙ Δ) {A B : GenChu C Γ} (ψ : A ⟶ B) :
    ((mapFunctor F η).map ψ).minus = F.map ψ.minus := rfl

/-- If `F : C ⥤ D` is a product-preserving full embedding and every component `η.app a` is a
monomorphism, then `mapFunctor F η : GenChu C Γ ⥤ GenChu D Δ` is a full embedding. -/
theorem isRepresentation_mapFunctor (F : C ⥤ D)
    [PreservesLimitsOfShape (Discrete WalkingPair) F]
    {Γ : C ⥤ C} {Δ : D ⥤ D} (η : Γ ⋙ F ⟶ F ⋙ Δ)
    (hF : Functor.IsRepresentation F) [∀ a : C, Mono (η.app a)] :
    Functor.IsRepresentation (mapFunctor F η) := by
  have : F.Faithful := hF.faithful
  have : F.Full := hF.full
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro A B h
    cases A with
    | mk x₁ a₁ b₁ f₁ =>
      cases B with
      | mk x₂ a₂ b₂ f₂ =>
        simp only [mapFunctor, GenChu.mk.injEq] at h
        obtain ⟨hx, ha, hb, heval⟩ := h
        have hx' : x₁ = x₂ := hF.obj_injective hx
        have ha' : a₁ = a₂ := hF.obj_injective ha
        have hb' : b₁ = b₂ := hF.obj_injective hb
        subst hx'; subst ha'; subst hb'
        have h1 :
            inv (CartesianMonoidalCategory.prodComparison F a₁ b₁) ≫ F.map f₁ ≫ η.app x₁ =
              inv (CartesianMonoidalCategory.prodComparison F a₁ b₁) ≫ F.map f₂ ≫ η.app x₁ :=
          eq_of_heq heval
        have h2 : F.map f₁ ≫ η.app x₁ = F.map f₂ ≫ η.app x₁ := (cancel_epi _).mp h1
        have h3 : F.map f₁ = F.map f₂ := (cancel_mono (η.app x₁)).mp h2
        have h4 : f₁ = f₂ := F.map_injective h3
        simp [h4]
  · exact
      { map_injective := fun {A B} {ψ₁ ψ₂} h ↦ by
          apply GenChu.hom_ext
          · exact F.map_injective (congrArg Hom.zero h)
          · exact F.map_injective (congrArg Hom.plus h)
          · exact F.map_injective (congrArg Hom.minus h) }
  · exact
      { map_surjective := fun {A B} ψ ↦ by
          let z : A.base ⟶ B.base := F.preimage ψ.zero
          let p : A.left ⟶ B.left := F.preimage ψ.plus
          let m : B.right ⟶ A.right := F.preimage ψ.minus
          have hz : F.map z = ψ.zero := F.map_preimage ψ.zero
          have hp : F.map p = ψ.plus := F.map_preimage ψ.plus
          have hm : F.map m = ψ.minus := F.map_preimage ψ.minus
          refine ⟨⟨z, p, m, ?_⟩, ?_⟩
          · apply F.map_injective
            apply (cancel_mono (η.app B.base)).mp
            apply (cancel_epi
              (inv (CartesianMonoidalCategory.prodComparison F A.left B.right))).mp
            have hc := ψ.comm
            dsimp only [mapFunctor_obj_base, mapFunctor_obj_left, mapFunctor_obj_right,
              mapFunctor_obj_eval] at hc
            have hnat : F.map (Γ.map z) ≫ η.app B.base = η.app A.base ≫ Δ.map (F.map z) := by
              simpa using η.naturality z
            have hnatL :=
              CartesianMonoidalCategory.prodComparison_inv_natural_whiskerLeft F (A := A.left) m
            have hnatR :=
              CartesianMonoidalCategory.prodComparison_inv_natural_whiskerRight F (B := B.right) p
            rw [F.map_comp, F.map_comp, F.map_comp, Category.assoc, Category.assoc,
              Category.assoc, hnat, ← Category.assoc (inv _), ← Category.assoc (inv _),
              hnatL, hnatR, Category.assoc, Category.assoc, hm, hz, hp]
            simpa [Category.assoc] using hc
          · apply GenChu.hom_ext
            · exact hz
            · exact hp
            · exact hm }

/-- For the identity functor and `𝟙 Γ`, `mapFunctor (𝟭 C) (𝟙 Γ)` equals `𝟭 (GenChu C Γ)`. -/
lemma mapFunctor_id (Γ : C ⥤ C) : mapFunctor (𝟭 C) (𝟙 Γ) = 𝟭 (GenChu C Γ) := by
  refine GenChu.functor_ext_heq (fun A ↦ ?_) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
    (fun _ ↦ HEq.rfl)
  cases A; simp [mapFunctor]

omit [CartesianMonoidalCategory C] [CartesianMonoidalCategory D] in
/-- Horizontal composition `(θ * η)_a = G.map (η.app a) ≫ θ.app (F.obj a)` of natural
transformations `η : Γ ⋙ F ⟶ F ⋙ Δ` and `θ : Δ ⋙ G ⟶ G ⋙ E`. -/
@[expose]
def compEndoNatTrans {E : Type u₂} [Category.{v₂} E]
    {F : C ⥤ D} {G : D ⥤ E} {Γ : C ⥤ C} {Δ : D ⥤ D} {Ξ : E ⥤ E}
    (η : Γ ⋙ F ⟶ F ⋙ Δ) (θ : Δ ⋙ G ⟶ G ⋙ Ξ) :
    Γ ⋙ (F ⋙ G) ⟶ (F ⋙ G) ⋙ Ξ where
  app a := G.map (η.app a) ≫ θ.app (F.obj a)
  naturality a b f := by
    dsimp
    have hη : G.map (F.map (Γ.map f)) ≫ G.map (η.app b) =
        G.map (η.app a) ≫ G.map (Δ.map (F.map f)) := by
      rw [← G.map_comp, ← G.map_comp]
      exact congrArg G.map (η.naturality f)
    have hθ : G.map (Δ.map (F.map f)) ≫ θ.app (F.obj b) =
        θ.app (F.obj a) ≫ Ξ.map (G.map (F.map f)) := by
      simpa using θ.naturality (F.map f)
    calc
      G.map (F.map (Γ.map f)) ≫ G.map (η.app b) ≫ θ.app (F.obj b)
        = (G.map (F.map (Γ.map f)) ≫ G.map (η.app b)) ≫ θ.app (F.obj b) := by
            rw [Category.assoc]
      _ = G.map (η.app a) ≫ G.map (Δ.map (F.map f)) ≫ θ.app (F.obj b) := by
            rw [hη, Category.assoc]
      _ = G.map (η.app a) ≫ θ.app (F.obj a) ≫ Ξ.map (G.map (F.map f)) := by
            rw [hθ]
      _ = (G.map (η.app a) ≫ θ.app (F.obj a)) ≫ Ξ.map (G.map (F.map f)) := by
            rw [Category.assoc]

omit [CartesianMonoidalCategory C] [CartesianMonoidalCategory D] in
@[simp, grind =]
lemma compEndoNatTrans_app {E : Type u₂} [Category.{v₂} E]
    {F : C ⥤ D} {G : D ⥤ E} {Γ : C ⥤ C} {Δ : D ⥤ D} {Ξ : E ⥤ E}
    (η : Γ ⋙ F ⟶ F ⋙ Δ) (θ : Δ ⋙ G ⟶ G ⋙ Ξ) (a : C) :
    (compEndoNatTrans η θ).app a = G.map (η.app a) ≫ θ.app (F.obj a) := rfl

/-- Functoriality of `GenChu.mapFunctor` under composition of pairs `(F, η)` and `(G, θ)`. -/
lemma mapFunctor_comp {E : Type u₂} [Category.{v₂} E] [CartesianMonoidalCategory E]
    (F : C ⥤ D) [PreservesLimitsOfShape (Discrete WalkingPair) F]
    (G : D ⥤ E) [PreservesLimitsOfShape (Discrete WalkingPair) G]
    {Γ : C ⥤ C} {Δ : D ⥤ D} {Ξ : E ⥤ E}
    (η : Γ ⋙ F ⟶ F ⋙ Δ) (θ : Δ ⋙ G ⟶ G ⋙ Ξ) :
    mapFunctor (F ⋙ G) (compEndoNatTrans η θ) = mapFunctor F η ⋙ mapFunctor G θ := by
  refine GenChu.functor_ext_heq (fun A ↦ ?_) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
    (fun _ ↦ HEq.rfl)
  cases A with
  | mk x a b f =>
    simp only [mapFunctor, _root_.CategoryTheory.Functor.comp_obj, compEndoNatTrans_app,
      GenChu.mk.injEq, true_and]
    have hcomp :
        inv (CartesianMonoidalCategory.prodComparison (F ⋙ G) a b) =
          inv (CartesianMonoidalCategory.prodComparison G (F.obj a) (F.obj b)) ≫
            G.map (inv (CartesianMonoidalCategory.prodComparison F a b)) := by
      apply IsIso.inv_eq_of_hom_inv_id
      rw [CartesianMonoidalCategory.prodComparison_comp, Category.assoc,
        IsIso.hom_inv_id_assoc, ← G.map_comp, IsIso.hom_inv_id, G.map_id]
      rfl
    rw [hcomp]
    simp [Category.assoc]

end GlobalFunctor

end GenChu

/-! ### The category `CCCatEnd` and the generalised global Chu functor -/

/-- The category `CCCatEnd` (`∑_{C ∈ ccCat} End(C)`) of pairs `(C, Γ)` consisting of a
cartesian closed category `C` and an endofunctor `Γ : C ⥤ C`. -/
structure CCCatEnd : Type (max (u + 1) (v + 1)) where
  /-- The underlying category. -/
  cat : Type u
  /-- The category structure. -/
  [instCat : Category.{v} cat]
  /-- Chosen finite products. -/
  [instCart : CartesianMonoidalCategory cat]
  /-- Cartesian closed structure. -/
  [instClosed : MonoidalClosed cat]
  /-- The distinguished endofunctor on `cat`. -/
  endo : cat ⥤ cat

attribute [instance] CCCatEnd.instCat CCCatEnd.instCart CCCatEnd.instClosed

namespace CCCatEnd

/-- A morphism in `CCCatEnd` from `(C, Γ)` to `(D, Δ)` is a binary-product-preserving functor
`F : C ⥤ D` together with a natural transformation `η : Γ ⋙ F ⟶ F ⋙ Δ`. -/
structure Hom (X Y : CCCatEnd.{v, u}) where
  /-- The underlying functor `X.cat ⥤ Y.cat`. -/
  functor : X.cat ⥤ Y.cat
  /-- Proof that `functor` preserves binary products. -/
  [preservesProd : PreservesLimitsOfShape (Discrete WalkingPair) functor]
  /-- The intertwining natural transformation `X.endo ⋙ functor ⟶ functor ⋙ Y.endo`. -/
  natTrans : X.endo ⋙ functor ⟶ functor ⋙ Y.endo

attribute [instance] Hom.preservesProd

@[ext (iff := false)]
lemma Hom.ext {X Y : CCCatEnd.{v, u}} {f g : Hom X Y}
    (hf : f.functor = g.functor)
    (hη : ∀ a : X.cat, HEq (f.natTrans.app a) (g.natTrans.app a)) :
    f = g := by
  cases f with
  | mk F η =>
    cases g with
    | mk G θ =>
      dsimp at hf hη
      subst hf
      have hnt : η = θ := by
        ext a
        exact eq_of_heq (hη a)
      subst hnt
      rfl

/-- Identity morphism in `CCCatEnd`. -/
@[expose]
def id (X : CCCatEnd.{v, u}) : Hom X X where
  functor := 𝟭 X.cat
  preservesProd := inferInstance
  natTrans := 𝟙 X.endo

/-- Composition of morphisms in `CCCatEnd`. -/
@[expose]
def comp {X Y Z : CCCatEnd.{v, u}} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  functor := f.functor ⋙ g.functor
  preservesProd := inferInstance
  natTrans := GenChu.compEndoNatTrans f.natTrans g.natTrans

/-- Category instance on `CCCatEnd`. -/
instance instCategory : Category.{max u v} CCCatEnd.{v, u} where
  Hom := Hom
  id := id
  comp := comp
  id_comp f := by
    apply Hom.ext (by exact _root_.CategoryTheory.Functor.id_comp f.functor)
    intro a
    exact heq_of_eq (by simp [id, comp])
  comp_id f := by
    apply Hom.ext (by exact _root_.CategoryTheory.Functor.comp_id f.functor)
    intro a
    exact heq_of_eq (by simp [id, comp])
  assoc f g h := by
    apply Hom.ext (by exact _root_.CategoryTheory.Functor.assoc f.functor g.functor h.functor)
    intro a
    exact heq_of_eq (by simp [comp])

@[simp, grind =]
lemma id_functor (X : CCCatEnd.{v, u}) : (𝟙 X : X ⟶ X).functor = 𝟭 X.cat := rfl

@[simp, grind =]
lemma id_natTrans (X : CCCatEnd.{v, u}) : (𝟙 X : X ⟶ X).natTrans = 𝟙 X.endo := rfl

@[simp, grind =]
lemma comp_functor {X Y Z : CCCatEnd.{v, u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).functor = f.functor ⋙ g.functor := rfl

@[simp, grind =]
lemma comp_natTrans {X Y Z : CCCatEnd.{v, u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).natTrans = GenChu.compEndoNatTrans f.natTrans g.natTrans := rfl

end CCCatEnd

/-- The generalised global Chu functor `CHU : CCCatEnd ⥤ Cat` sending `(C, Γ)` to
`GenChu C Γ` and `(F, η)` to `GenChu.mapFunctor F η`. -/
@[expose]
noncomputable def GenChu.globalFunctor :
    CCCatEnd.{v, u} ⥤ Cat.{v, max u v} where
  obj X := Cat.of (GenChu X.cat X.endo)
  map f := (GenChu.mapFunctor f.functor f.natTrans).toCatHom
  map_id X := by
    apply Cat.Hom.ext
    exact GenChu.mapFunctor_id X.endo
  map_comp f g := by
    apply Cat.Hom.ext
    exact GenChu.mapFunctor_comp f.functor g.functor f.natTrans g.natTrans

@[simp, grind =]
lemma GenChu.globalFunctor_obj (X : CCCatEnd.{v, u}) :
    GenChu.globalFunctor.obj X = Cat.of (GenChu X.cat X.endo) := rfl

@[simp, grind =]
lemma GenChu.globalFunctor_map {X Y : CCCatEnd.{v, u}} (f : X ⟶ Y) :
    (GenChu.globalFunctor.map f).toFunctor = GenChu.mapFunctor f.functor f.natTrans := rfl

/-- The generalised local Chu functor factors through the generalised global Chu functor at
the identity functor. -/
lemma GenChu.globalFunctor_map_id_eq_localFunctor {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] {Γ Δ : C ⥤ C} (η : Γ ⟶ Δ) :
    (GenChu.globalFunctor.map
      (⟨𝟭 C, η⟩ : CCCatEnd.mk C Γ ⟶ CCCatEnd.mk C Δ)).toFunctor =
      ((GenChu.localFunctor C).map η).toFunctor := by
  refine GenChu.functor_ext_heq (fun A ↦ ?_) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
    (fun _ ↦ HEq.rfl)
  cases A; simp [GenChu.globalFunctor, GenChu.localFunctor, GenChu.mapFunctor, GenChu.mapEndo]

/-! ### The category of predicates `PredCat C` and its generalised Chu representation -/

/-- The category `PredCat C` (`Pred(C)`) of predicates (monomorphisms) in a category `C`,
with objects triples `(base, sub, mono : sub ⟶ base)` equipped with `[Mono mono]`. -/
@[ext]
structure PredCat (C : Type u) [Category.{v} C] where
  /-- The ambient object. -/
  base : C
  /-- The subobject domain. -/
  sub : C
  /-- The monomorphism `sub ⟶ base`. -/
  incl : sub ⟶ base
  /-- Proof that `incl` is a monomorphism. -/
  [mono : Mono incl]

attribute [instance] PredCat.mono

namespace PredCat

variable {C : Type u} [Category.{v} C]

/-- A morphism in `PredCat C` from `A` to `B` is a pair `(zero, plus)` with
`zero : A.base ⟶ B.base` and `plus : A.sub ⟶ B.sub` satisfying
`A.incl ≫ zero = plus ≫ B.incl`. -/
@[ext]
structure Hom (A B : PredCat C) where
  /-- The morphism on ambient objects `A.base ⟶ B.base`. -/
  zero : A.base ⟶ B.base
  /-- The morphism on subobject domains `A.sub ⟶ B.sub`. -/
  plus : A.sub ⟶ B.sub
  /-- Commutativity of the predicate square. -/
  comm : A.incl ≫ zero = plus ≫ B.incl

/-- Category structure on `PredCat C`. -/
instance instCategory : Category.{v} (PredCat C) where
  Hom := Hom
  id A := ⟨𝟙 A.base, 𝟙 A.sub, by simp⟩
  comp f g := ⟨f.zero ≫ g.zero, f.plus ≫ g.plus, by
    rw [← Category.assoc, f.comm, Category.assoc, g.comm, ← Category.assoc]⟩
  id_comp _ := by ext <;> simp
  comp_id _ := by ext <;> simp
  assoc _ _ _ := by ext <;> simp

@[simp, grind =]
lemma id_zero (A : PredCat C) : (𝟙 A : A ⟶ A).zero = 𝟙 A.base := rfl

@[simp, grind =]
lemma id_plus (A : PredCat C) : (𝟙 A : A ⟶ A).plus = 𝟙 A.sub := rfl

@[simp, grind =]
lemma comp_zero {A B D : PredCat C} (f : A ⟶ B) (g : B ⟶ D) :
    (f ≫ g).zero = f.zero ≫ g.zero := rfl

@[simp, grind =]
lemma comp_plus {A B D : PredCat C} (f : A ⟶ B) (g : B ⟶ D) :
    (f ≫ g).plus = f.plus ≫ g.plus := rfl

@[ext]
lemma hom_ext {A B : PredCat C} {f g : A ⟶ B}
    (h₀ : f.zero = g.zero) (h₁ : f.plus = g.plus) : f = g :=
  Hom.ext h₀ h₁

end PredCat

section PredRepr

/-- The strict generalised Chu representation `E^{Pred(C)} : PredCat C ⥤ GenChu C (𝟭 C)`
sending `(x, a, i)` to `(x; a, fst a (𝟙_ C) ≫ i, 𝟙_ C)` and `(f⁰, f⁺)` to `(f⁰, f⁺, 𝟙 (𝟙_ C))`. -/
@[expose]
def GenChu.predRepr (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] :
    PredCat C ⥤ GenChu C (𝟭 C) where
  obj A := ⟨A.base, A.sub, 𝟙_ C, fst A.sub (𝟙_ C) ≫ A.incl⟩
  map {A B} f :=
    { zero := f.zero
      plus := f.plus
      minus := 𝟙 (𝟙_ C)
      comm := by
        dsimp
        rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc, f.comm,
          ← Category.assoc, ← CartesianMonoidalCategory.whiskerRight_fst, Category.assoc] }
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> simp

section PredReprLemmas

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

@[simp, grind =]
lemma GenChu.predRepr_obj_base (A : PredCat C) : ((GenChu.predRepr C).obj A).base = A.base := rfl

@[simp, grind =]
lemma GenChu.predRepr_obj_left (A : PredCat C) : ((GenChu.predRepr C).obj A).left = A.sub := rfl

@[simp, grind =]
lemma GenChu.predRepr_obj_right (A : PredCat C) : ((GenChu.predRepr C).obj A).right = 𝟙_ C := rfl

@[simp, grind =]
lemma GenChu.predRepr_obj_eval (A : PredCat C) :
    ((GenChu.predRepr C).obj A).eval = fst A.sub (𝟙_ C) ≫ A.incl := rfl

@[simp, grind =]
lemma GenChu.predRepr_map_zero {A B : PredCat C} (f : A ⟶ B) :
    ((GenChu.predRepr C).map f).zero = f.zero := rfl

@[simp, grind =]
lemma GenChu.predRepr_map_plus {A B : PredCat C} (f : A ⟶ B) :
    ((GenChu.predRepr C).map f).plus = f.plus := rfl

@[simp, grind =]
lemma GenChu.predRepr_map_minus {A B : PredCat C} (f : A ⟶ B) :
    ((GenChu.predRepr C).map f).minus = 𝟙 (𝟙_ C) := rfl

end PredReprLemmas

/-- `GenChu.predRepr C` is a strict generalised Chu representation of `PredCat C` into
`GenChu C (𝟭 C)`. -/
theorem GenChu.isRepresentation_predRepr (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory C] : Functor.IsRepresentation (GenChu.predRepr C) where
  obj_injective := by
    intro A B h
    cases A with
    | mk x₁ a₁ i₁ =>
      cases B with
      | mk x₂ a₂ i₂ =>
        simp only [GenChu.predRepr, GenChu.mk.injEq] at h
        obtain ⟨rfl, rfl, _, heval⟩ := h
        have heq : fst a₁ (𝟙_ C) ≫ i₁ = fst a₁ (𝟙_ C) ≫ i₂ := eq_of_heq heval
        have hi : i₁ = i₂ := by
          have hru : (ρ_ a₁).hom = fst a₁ (𝟙_ C) := by
            rw [CartesianMonoidalCategory.fst_def]
            simp
          rw [← hru] at heq
          exact (cancel_epi (ρ_ a₁).hom).mp heq
        subst hi
        rfl
  faithful :=
    { map_injective := fun h ↦
        PredCat.hom_ext (congrArg GenChu.Hom.zero h) (congrArg GenChu.Hom.plus h) }
  full :=
    { map_surjective := fun {A B} ψ ↦ by
        let z : A.base ⟶ B.base := ψ.zero
        let p : A.sub ⟶ B.sub := ψ.plus
        let m : 𝟙_ C ⟶ 𝟙_ C := ψ.minus
        have hw : A.incl ≫ z = p ≫ B.incl := by
          have hc : fst A.sub (𝟙_ C) ≫ A.incl ≫ z = fst A.sub (𝟙_ C) ≫ p ≫ B.incl := by
            have h0 : (A.sub ◁ m) ≫ (fst A.sub (𝟙_ C) ≫ A.incl) ≫ z =
                (p ▷ 𝟙_ C) ≫ fst B.sub (𝟙_ C) ≫ B.incl := ψ.comm
            have hminus : m = 𝟙 (𝟙_ C) := CartesianMonoidalCategory.toUnit_unique _ _
            rw [hminus, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc,
              CartesianMonoidalCategory.whiskerRight_fst_assoc] at h0
            exact h0
          have hru : (ρ_ A.sub).hom = fst A.sub (𝟙_ C) := by
            rw [CartesianMonoidalCategory.fst_def]
            simp
          rw [← hru] at hc
          exact (cancel_epi (ρ_ A.sub).hom).mp hc
        refine ⟨⟨z, p, hw⟩, ?_⟩
        apply GenChu.hom_ext
        · rfl
        · rfl
        · exact CartesianMonoidalCategory.toUnit_unique _ _ }

end PredRepr

end PaperLib.CategoryTheory
