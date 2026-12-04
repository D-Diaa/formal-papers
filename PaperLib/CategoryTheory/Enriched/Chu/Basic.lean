module

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.CategoryTheory.Subobject.MonoOver

/-!
# The Chu Construction, Affine Categories, and Strict Embeddings

This module defines the Chu category `PaperLib.CategoryTheory.Chu C γ` over a category `C` with
chosen finite products (`CartesianMonoidalCategory C`) and a dualising object `γ : C`, together
with:

- Separability, extensionality, biextensionality, normality, and Boolean Chu spaces in
  `PaperLib.CategoryTheory.Chu (Type u) X`.
- The affine category `PaperLib.CategoryTheory.Aff C γ` over an arbitrary category `C` and
  `γ : C`.
- Categorical embeddings (`PaperLib.CategoryTheory.Functor.IsEmbedding`), full embeddings /
  representations (`PaperLib.CategoryTheory.Functor.IsRepresentation`), and arrow-injectivity
  (`PaperLib.CategoryTheory.Functor.IsInjectiveOnArrows`).
- The local Chu functor `PaperLib.CategoryTheory.Chu.localFunctor C : C ⥤ Cat` and its
  full-embedding preservation on monomorphisms.
- The strict Chu representation `PaperLib.CategoryTheory.Chu.cccRepr C γ : C ⥤ Chu C γ` of a
  cartesian closed category.
- The global Chu functor `PaperLib.CategoryTheory.Chu.globalFunctor` on pointed cartesian closed
  categories (`PaperLib.CategoryTheory.PointedCCCat`) with product-preserving functors.
- Strict Chu representations of `MonoOver γ` (`PaperLib.CategoryTheory.Chu.subRepr`) and
  `Aff (Type u) X` (`PaperLib.CategoryTheory.Chu.affRepr`).

## Main declarations

- `PaperLib.CategoryTheory.Functor.IsEmbedding`,
  `PaperLib.CategoryTheory.Functor.IsRepresentation`,
  `PaperLib.CategoryTheory.Functor.IsInjectiveOnArrows`
- `PaperLib.CategoryTheory.Chu`, `PaperLib.CategoryTheory.Chu.Hom`,
  `PaperLib.CategoryTheory.Chu.instCategory`
- `PaperLib.CategoryTheory.Chu.IsSeparable`, `PaperLib.CategoryTheory.Chu.IsExtensional`,
  `PaperLib.CategoryTheory.Chu.IsBiextensional`, `PaperLib.CategoryTheory.Chu.IsNormal`,
  `PaperLib.CategoryTheory.Chu.IsBoolean`
- `PaperLib.CategoryTheory.Aff`, `PaperLib.CategoryTheory.Aff.Hom`,
  `PaperLib.CategoryTheory.Aff.instCategory`
- `PaperLib.CategoryTheory.Chu.mapTarget`, `PaperLib.CategoryTheory.Chu.localFunctor`,
  `PaperLib.CategoryTheory.Chu.isRepresentation_mapTarget_of_mono`
- `PaperLib.CategoryTheory.Chu.cccRepr`, `PaperLib.CategoryTheory.Chu.isRepresentation_cccRepr`
- `PaperLib.CategoryTheory.Chu.mapFunctor`, `PaperLib.CategoryTheory.PointedCCCat`,
  `PaperLib.CategoryTheory.Chu.globalFunctor`,
  `PaperLib.CategoryTheory.Chu.isRepresentation_mapFunctor`
- `PaperLib.CategoryTheory.Chu.subRepr`, `PaperLib.CategoryTheory.Chu.isRepresentation_subRepr`
- `PaperLib.CategoryTheory.Chu.affRepr`, `PaperLib.CategoryTheory.Chu.isRepresentation_affRepr`

## References

- M. Barr, *\*-Autonomous Categories*, Lecture Notes in Mathematics 752, Springer-Verlag,
  Berlin, 1979. DOI: `10.1007/bfb0064579`.
- F. Borceux, *Handbook of Categorical Algebra: Volume 2, Categories and Structures*,
  Encyclopedia of Mathematics and its Applications 51, Cambridge University Press, 1994.
  DOI: `10.1017/cbo9780511525865`.
- M. Barr, *The Chu construction*, Theory and Applications of Categories 2 (1996), 17–35.
  DOI: `10.70930/tac/fdcpc2vj`.
- V. Pratt, *Chu spaces from the representational viewpoint*, Annals of Pure and Applied Logic
  96 (1999), 319–333. DOI: `10.1016/s0168-0072(98)00043-8`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace PaperLib.CategoryTheory

universe v u v₁ u₁ v₂ u₂

/-! ### Embeddings, representations, and strict representations -/

section FunctorEmbeddings

variable {C : Type u} [Category.{v} C] {D : Type u₁} [Category.{v₁} D]

/-- A functor is an embedding if it is injective on objects and faithful. -/
structure Functor.IsEmbedding (F : C ⥤ D) : Prop where
  /-- Injectivity on objects. -/
  obj_injective : Function.Injective F.obj
  /-- Faithfulness (injectivity on hom-sets). -/
  faithful : F.Faithful

/-- A functor is a representation if it is a full embedding (injective on objects, faithful,
and full). -/
structure Functor.IsRepresentation (F : C ⥤ D) : Prop extends Functor.IsEmbedding F where
  /-- Fullness (surjectivity on hom-sets). -/
  full : F.Full

/-- A functor is injective on arrows if any two morphisms with the same image (under the
induced object equalities) have equal domain, codomain, and value. -/
def Functor.IsInjectiveOnArrows (F : C ⥤ D) : Prop :=
  ∀ {a b a' b' : C} (f : a ⟶ b) (g : a' ⟶ b')
    (ha : F.obj a = F.obj a') (hb : F.obj b = F.obj b'),
    eqToHom ha.symm ≫ F.map f ≫ eqToHom hb = F.map g →
      ∃ (ea : a = a') (eb : b = b'), eqToHom ea.symm ≫ f ≫ eqToHom eb = g

lemma Functor.isInjectiveOnArrows_def (F : C ⥤ D) :
    Functor.IsInjectiveOnArrows F ↔
      ∀ {a b a' b' : C} (f : a ⟶ b) (g : a' ⟶ b')
        (ha : F.obj a = F.obj a') (hb : F.obj b = F.obj b'),
        eqToHom ha.symm ≫ F.map f ≫ eqToHom hb = F.map g →
          ∃ (ea : a = a') (eb : b = b'), eqToHom ea.symm ≫ f ≫ eqToHom eb = g :=
  Iff.rfl

/-- Every embedding is automatically injective on arrows. -/
theorem Functor.IsEmbedding.isInjectiveOnArrows {F : C ⥤ D} (hF : Functor.IsEmbedding F) :
    Functor.IsInjectiveOnArrows F := by
  intro a b a' b' f g ha hb hmap
  have ea : a = a' := hF.obj_injective ha
  have eb : b = b' := hF.obj_injective hb
  subst ea; subst eb
  have : F.Faithful := hF.faithful
  refine ⟨rfl, rfl, F.map_injective ?_⟩
  simpa using hmap

/-- Composition of two embeddings is an embedding. -/
theorem Functor.IsEmbedding.comp {E : Type u₂} [Category.{v₂} E]
    {F : C ⥤ D} {G : D ⥤ E} (hF : Functor.IsEmbedding F) (hG : Functor.IsEmbedding G) :
    Functor.IsEmbedding (F ⋙ G) where
  obj_injective := hG.obj_injective.comp hF.obj_injective
  faithful := by
    have := hF.faithful
    have := hG.faithful
    infer_instance

/-- Composition of two representations is a representation. -/
theorem Functor.IsRepresentation.comp {E : Type u₂} [Category.{v₂} E]
    {F : C ⥤ D} {G : D ⥤ E} (hF : Functor.IsRepresentation F)
    (hG : Functor.IsRepresentation G) : Functor.IsRepresentation (F ⋙ G) where
  toIsEmbedding := hF.toIsEmbedding.comp hG.toIsEmbedding
  full := by
    have := hF.full
    have := hG.full
    infer_instance

end FunctorEmbeddings

/-! ### The Chu category `Chu C γ` -/

section ChuCategory

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]

/-- An object of the Chu category `Chu C γ` over a category `C` with chosen finite products
and a dualising object `γ : C` is a triple `(a, eval, x)` with `eval : a ⊗ x ⟶ γ`. -/
@[ext]
structure Chu (γ : C) where
  /-- The covariant (left) component object. -/
  left : C
  /-- The contravariant (right) component object. -/
  right : C
  /-- The evaluation morphism `left ⊗ right ⟶ γ`. -/
  eval : left ⊗ right ⟶ γ

namespace Chu

variable {C} {γ : C}

/-- A Chu transform (morphism in `Chu C γ`) from `A` to `B` consists of a forward morphism
`plus : A.left ⟶ B.left` and a backward morphism `minus : B.right ⟶ A.right` satisfying the
adjointness square `(A.left ◁ minus) ≫ A.eval = (plus ▷ B.right) ≫ B.eval`. -/
@[ext]
structure Hom (A B : Chu C γ) where
  /-- The covariant component `A.left ⟶ B.left`. -/
  plus : A.left ⟶ B.left
  /-- The contravariant component `B.right ⟶ A.right`. -/
  minus : B.right ⟶ A.right
  /-- The adjointness condition making the Chu square commute. -/
  comm : (A.left ◁ minus) ≫ A.eval = (plus ▷ B.right) ≫ B.eval

/-- Identity morphism in `Chu C γ`. -/
@[expose]
def id (A : Chu C γ) : Hom A A where
  plus := 𝟙 A.left
  minus := 𝟙 A.right
  comm := by simp

/-- Composition of morphisms in `Chu C γ`. -/
@[expose]
def comp {A B D : Chu C γ} (φ : Hom A B) (θ : Hom B D) : Hom A D where
  plus := φ.plus ≫ θ.plus
  minus := θ.minus ≫ φ.minus
  comm := by
    calc
      (A.left ◁ (θ.minus ≫ φ.minus)) ≫ A.eval
        = (A.left ◁ θ.minus) ≫ (A.left ◁ φ.minus) ≫ A.eval := by
            rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = (A.left ◁ θ.minus) ≫ (φ.plus ▷ B.right) ≫ B.eval := by rw [φ.comm]
      _ = ((φ.plus ▷ D.right) ≫ (B.left ◁ θ.minus)) ≫ B.eval := by
            rw [← Category.assoc, MonoidalCategory.whisker_exchange]
      _ = (φ.plus ▷ D.right) ≫ (B.left ◁ θ.minus) ≫ B.eval := by rw [Category.assoc]
      _ = (φ.plus ▷ D.right) ≫ (θ.plus ▷ D.right) ≫ D.eval := by rw [θ.comm]
      _ = ((φ.plus ≫ θ.plus) ▷ D.right) ≫ D.eval := by
            rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight]

/-- The category structure on `Chu C γ`. -/
instance instCategory : Category.{v} (Chu C γ) where
  Hom := Hom
  id := id
  comp := comp
  id_comp _ := by ext <;> simp [id, comp]
  comp_id _ := by ext <;> simp [id, comp]
  assoc _ _ _ := by ext <;> simp [comp]

@[simp, grind =]
lemma id_plus (A : Chu C γ) : (𝟙 A : A ⟶ A).plus = 𝟙 A.left := rfl

@[simp, grind =]
lemma id_minus (A : Chu C γ) : (𝟙 A : A ⟶ A).minus = 𝟙 A.right := rfl

@[simp, grind =]
lemma comp_plus {A B D : Chu C γ} (φ : A ⟶ B) (θ : B ⟶ D) :
    (φ ≫ θ).plus = φ.plus ≫ θ.plus := rfl

@[simp, grind =]
lemma comp_minus {A B D : Chu C γ} (φ : A ⟶ B) (θ : B ⟶ D) :
    (φ ≫ θ).minus = θ.minus ≫ φ.minus := rfl

@[ext]
lemma hom_ext {A B : Chu C γ} {φ ψ : A ⟶ B}
    (h₁ : φ.plus = ψ.plus) (h₂ : φ.minus = ψ.minus) : φ = ψ :=
  Hom.ext h₁ h₂

/-! ### Properties of Chu spaces in `Chu (Type u) X` -/

section SetChu

variable {X : Type u}

/-- The curried map `A.left → (A.right → X)` associated to a Chu space in `Chu (Type u) X`. -/
@[expose]
def curryLeft (A : Chu (Type u) X) : A.left → (A.right → X) :=
  fun a b ↦ A.eval (a, b)

/-- The flipped curried map `A.right → (A.left → X)` associated to a Chu space in
`Chu (Type u) X`. -/
@[expose]
def curryRight (A : Chu (Type u) X) : A.right → (A.left → X) :=
  fun b a ↦ A.eval (a, b)

@[simp, grind =]
lemma curryLeft_apply (A : Chu (Type u) X) (a : A.left) (b : A.right) :
    A.curryLeft a b = A.eval (a, b) := rfl

@[simp, grind =]
lemma curryRight_apply (A : Chu (Type u) X) (b : A.right) (a : A.left) :
    A.curryRight b a = A.eval (a, b) := rfl

/-- A Chu space in `Chu (Type u) X` is separable if `curryLeft` is injective. -/
def IsSeparable (A : Chu (Type u) X) : Prop :=
  Function.Injective A.curryLeft

/-- A Chu space in `Chu (Type u) X` is extensional if `curryRight` is injective. -/
def IsExtensional (A : Chu (Type u) X) : Prop :=
  Function.Injective A.curryRight

/-- A Chu space in `Chu (Type u) X` is biextensional if it is both separable and extensional. -/
def IsBiextensional (A : Chu (Type u) X) : Prop :=
  A.IsSeparable ∧ A.IsExtensional

lemma isSeparable_iff (A : Chu (Type u) X) :
    A.IsSeparable ↔ ∀ a₁ a₂ : A.left, (∀ b : A.right, A.eval (a₁, b) = A.eval (a₂, b)) →
      a₁ = a₂ := by
  constructor
  · intro h a₁ a₂ hab
    exact h (funext hab)
  · intro h a₁ a₂ hab
    exact h a₁ a₂ (fun b ↦ congr_fun hab b)

lemma isExtensional_iff (A : Chu (Type u) X) :
    A.IsExtensional ↔ ∀ b₁ b₂ : A.right, (∀ a : A.left, A.eval (a, b₁) = A.eval (a, b₂)) →
      b₁ = b₂ := by
  constructor
  · intro h b₁ b₂ hab
    exact h (funext hab)
  · intro h b₁ b₂ hab
    exact h b₁ b₂ (fun a ↦ congr_fun hab a)

lemma isBiextensional_iff (A : Chu (Type u) X) :
    A.IsBiextensional ↔ A.IsSeparable ∧ A.IsExtensional := Iff.rfl

/-- A normal Chu space in `Chu (Type u) X` built from a subset `B ⊆ (A → X)` with canonical
evaluation `(a, b) ↦ b.1 a`. -/
@[expose]
def ofNormal (A : Type u) (B : Set (A → X)) : Chu (Type u) X where
  left := A
  right := B
  eval := TypeCat.ofHom fun p ↦ p.2.1 p.1

@[simp, grind =]
lemma ofNormal_left (A : Type u) (B : Set (A → X)) : (ofNormal A B).left = A := rfl

@[simp, grind =]
lemma ofNormal_right (A : Type u) (B : Set (A → X)) : (ofNormal A B).right = B := rfl

lemma ofNormal_eval (A : Type u) (B : Set (A → X)) (a : A) (b : B) :
    (ofNormal A B).eval (a, b) = b.1 a := rfl

/-- A Chu space in `Chu (Type u) X` is normal if it is of the form `ofNormal A B` for some
subset `B ⊆ (A → X)`. -/
def IsNormal (S : Chu (Type u) X) : Prop :=
  ∃ B : Set (S.left → X), S = ofNormal S.left B

lemma isNormal_iff (S : Chu (Type u) X) :
    S.IsNormal ↔ ∃ B : Set (S.left → X), S = ofNormal S.left B :=
  Iff.rfl

lemma isNormal_ofNormal (A : Type u) (B : Set (A → X)) : (ofNormal A B).IsNormal :=
  ⟨B, rfl⟩

/-- Every normal Chu space is extensional. -/
theorem isExtensional_ofNormal (A : Type u) (B : Set (A → X)) :
    (ofNormal A B).IsExtensional := by
  intro b₁ b₂ h
  apply Subtype.ext
  funext a
  exact congr_fun h a

/-- Boolean Chu spaces are objects of `Chu (Type u) (ULift Bool)`. -/
abbrev BooleanChu := Chu (Type u) (ULift.{u} Bool)

/-- A Chu space in `Chu (Type u) X` is Boolean if its dualising set `X` has two elements
(`Nonempty (X ≃ Bool)`). -/
def IsBoolean {X : Type u} (_ : Chu (Type u) X) : Prop :=
  Nonempty (X ≃ Bool)

lemma isBoolean_def {X : Type u} (A : Chu (Type u) X) :
    A.IsBoolean = Nonempty (X ≃ Bool) := by
  delta IsBoolean; rfl

lemma isBoolean_booleanChu (A : BooleanChu.{u}) : A.IsBoolean :=
  ⟨Equiv.ulift⟩

/-- Explicit pointwise form of the Chu transform commutativity condition in `Chu (Type u) X`. -/
lemma hom_comm_apply {A B : Chu (Type u) X} (φ : A ⟶ B) (a : A.left) (d : B.right) :
    A.eval (a, φ.minus d) = B.eval (φ.plus a, d) := by
  have h := congrArg (fun k : A.left ⊗ B.right ⟶ X ↦ k (a, d)) φ.comm
  exact h

/-- Construct a Chu transform in `Chu (Type u) X` from functions and pointwise adjointness. -/
@[expose]
def mkSetHom {A B : Chu (Type u) X} (f : A.left → B.left) (g : B.right → A.right)
    (h : ∀ a d, A.eval (a, g d) = B.eval (f a, d)) : A ⟶ B where
  plus := TypeCat.ofHom f
  minus := TypeCat.ofHom g
  comm := by
    ext ⟨a, d⟩
    exact h a d

@[simp, grind =]
lemma mkSetHom_plus {A B : Chu (Type u) X} (f : A.left → B.left) (g : B.right → A.right)
    (h : ∀ a d, A.eval (a, g d) = B.eval (f a, d)) (a : A.left) :
    (mkSetHom f g h).plus a = f a := rfl

@[simp, grind =]
lemma mkSetHom_minus {A B : Chu (Type u) X} (f : A.left → B.left) (g : B.right → A.right)
    (h : ∀ a d, A.eval (a, g d) = B.eval (f a, d)) (d : B.right) :
    (mkSetHom f g h).minus d = g d := rfl

end SetChu

/-! ### The local Chu functor -/

section LocalFunctor

/-- Pushforward functor `u_* : Chu C γ ⥤ Chu C δ` along a morphism `u : γ ⟶ δ` in `C`. -/
@[expose, simps]
def mapTarget {γ δ : C} (u : γ ⟶ δ) : Chu C γ ⥤ Chu C δ where
  obj A := ⟨A.left, A.right, A.eval ≫ u⟩
  map φ :=
    { plus := φ.plus
      minus := φ.minus
      comm := by
        rw [← Category.assoc, φ.comm, Category.assoc] }
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> rfl

/-- `eqToHom` on Chu spaces induces `eqToHom` on the `plus` component. -/
lemma eqToHom_plus {A B : Chu C γ} (h : A = B) :
    (eqToHom h).plus = eqToHom (congrArg Chu.left h) := by
  subst h; rfl

/-- `eqToHom` on Chu spaces induces `eqToHom` on the `minus` component. -/
lemma eqToHom_minus {A B : Chu C γ} (h : A = B) :
    (eqToHom h).minus = eqToHom (congrArg Chu.right h).symm := by
  subst h; rfl

omit [CartesianMonoidalCategory C] in
private lemma eq_comp_eqToHom_of_heq {a₁ b₁ a₂ b₂ : C} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {p₁ : a₁ ⟶ b₁} {p₂ : a₂ ⟶ b₂} (hp : HEq p₁ p₂) :
    p₁ = eqToHom ha ≫ p₂ ≫ eqToHom hb.symm := by
  subst ha; subst hb
  cases eq_of_heq hp
  simp

/-- Two functors into `Chu C γ` that agree on objects and have heterogeneously equal `plus`
and `minus` components are equal. -/
lemma functor_ext_heq {D : Type u₁} [Category.{v₁} D] {F G : D ⥤ Chu C γ}
    (hobj : ∀ X, F.obj X = G.obj X)
    (hplus : ∀ {X Y : D} (f : X ⟶ Y), HEq (F.map f).plus (G.map f).plus)
    (hminus : ∀ {X Y : D} (f : X ⟶ Y), HEq (F.map f).minus (G.map f).minus) : F = G := by
  refine CategoryTheory.Functor.ext hobj (fun X Y f ↦ ?_)
  apply Chu.hom_ext
  · rw [comp_plus, comp_plus, eqToHom_plus, eqToHom_plus]
    exact eq_comp_eqToHom_of_heq (congrArg Chu.left (hobj X)) (congrArg Chu.left (hobj Y)) (hplus f)
  · rw [comp_minus, comp_minus, eqToHom_minus, eqToHom_minus, Category.assoc]
    exact eq_comp_eqToHom_of_heq (congrArg Chu.right (hobj Y)) (congrArg Chu.right (hobj X))
      (hminus f)

end LocalFunctor

end Chu

end ChuCategory

namespace Chu

section LocalFunctorObj

/-- The local Chu functor `Chu^C : C ⥤ Cat` sending `γ` to `Chu C γ` and `u : γ ⟶ δ` to
`mapTarget u`. -/
@[expose]
def localFunctor (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] :
    C ⥤ Cat.{v, max u v} where
  obj γ := Cat.of (Chu C γ)
  map u := (mapTarget u).toCatHom
  map_id γ := by
    apply Cat.Hom.ext
    refine Chu.functor_ext_heq (fun A ↦ ?_) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
    cases A; simp [mapTarget]
  map_comp u w := by
    apply Cat.Hom.ext
    refine Chu.functor_ext_heq (fun A ↦ ?_) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
    cases A; simp [mapTarget, Category.assoc]

section LocalFunctorLemmas

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

@[simp, grind =]
lemma localFunctor_obj (γ : C) : (localFunctor C).obj γ = Cat.of (Chu C γ) := rfl

@[simp, grind =]
lemma localFunctor_map {γ δ : C} (u : γ ⟶ δ) :
    ((localFunctor C).map u).toFunctor = mapTarget u := rfl

/-- If `u : γ ⟶ δ` is a monomorphism, then `mapTarget u : Chu C γ ⥤ Chu C δ` is a full
embedding (representation). -/
theorem isRepresentation_mapTarget_of_mono {γ δ : C} (u : γ ⟶ δ) [Mono u] :
    Functor.IsRepresentation (mapTarget u) where
  obj_injective := by
    intro A B h
    cases A with
    | mk a₁ x₁ f₁ =>
      cases B with
      | mk a₂ x₂ f₂ =>
        simp only [mapTarget, Chu.mk.injEq] at h
        obtain ⟨rfl, rfl, hf⟩ := h
        have hfeq : f₁ ≫ u = f₂ ≫ u := eq_of_heq hf
        have hff : f₁ = f₂ := (cancel_mono u).mp hfeq
        simp [hff]
  faithful :=
    { map_injective := fun {A B} {φ ψ} h ↦ by
        apply Chu.hom_ext
        · exact congrArg (fun k : (mapTarget u).obj A ⟶ (mapTarget u).obj B ↦ k.plus) h
        · exact congrArg (fun k : (mapTarget u).obj A ⟶ (mapTarget u).obj B ↦ k.minus) h }
  full :=
    { map_surjective := fun {A B} ψ ↦ by
        refine ⟨⟨ψ.plus, ψ.minus, ?_⟩, by ext <;> rfl⟩
        apply (cancel_mono u).mp
        simpa [mapTarget, Category.assoc] using ψ.comm }

end LocalFunctorLemmas

end LocalFunctorObj

end Chu

/-! ### Chu representation of a cartesian closed category -/

section CCCRepr

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] [MonoidalClosed C]

/-- The strict Chu representation `E^{C, γ} : C ⥤ Chu C γ` of a cartesian closed category `C`,
sending `a` to `(a, ev_{γ, a}, a ⟹ γ)`. -/
@[expose]
noncomputable def Chu.cccRepr (γ : C) : C ⥤ Chu C γ where
  obj a := ⟨a, (ihom a).obj γ, (ihom.ev a).app γ⟩
  map {a b} f :=
    { plus := f
      minus := MonoidalClosed.curry ((f ▷ (ihom b).obj γ) ≫ (ihom.ev b).app γ)
      comm := by simp }
  map_id a := by
    apply Chu.hom_ext
    · rfl
    · dsimp
      apply (MonoidalClosed.curry_eq_iff _ _).mpr
      simp [MonoidalClosed.uncurry_eq]
  map_comp {a b c} f g := by
    apply Chu.hom_ext
    · rfl
    · dsimp
      apply (MonoidalClosed.curry_eq_iff _ _).mpr
      simp only [MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      have h1 : (a ◁ MonoidalClosed.curry ((f ▷ (ihom b).obj γ) ≫ (ihom.ev b).app γ)) ≫
          (ihom.ev a).app γ = (f ▷ (ihom b).obj γ) ≫ (ihom.ev b).app γ := by
        simp
      have h2 : (b ◁ MonoidalClosed.curry ((g ▷ (ihom c).obj γ) ≫ (ihom.ev c).app γ)) ≫
          (ihom.ev b).app γ = (g ▷ (ihom c).obj γ) ≫ (ihom.ev c).app γ := by
        simp
      rw [h1, ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc, h2,
        ← Category.assoc, ← MonoidalCategory.comp_whiskerRight]

@[simp, grind =]
lemma Chu.cccRepr_obj_left (γ a : C) : ((Chu.cccRepr C γ).obj a).left = a := rfl

@[simp, grind =]
lemma Chu.cccRepr_obj_right (γ a : C) : ((Chu.cccRepr C γ).obj a).right = (ihom a).obj γ := rfl

@[simp, grind =]
lemma Chu.cccRepr_obj_eval (γ a : C) : ((Chu.cccRepr C γ).obj a).eval = (ihom.ev a).app γ := rfl

@[simp, grind =]
lemma Chu.cccRepr_map_plus {γ a b : C} (f : a ⟶ b) : ((Chu.cccRepr C γ).map f).plus = f := rfl

@[simp, grind =]
lemma Chu.cccRepr_map_minus {γ a b : C} (f : a ⟶ b) :
    ((Chu.cccRepr C γ).map f).minus =
      MonoidalClosed.curry ((f ▷ (ihom b).obj γ) ≫ (ihom.ev b).app γ) := rfl

/-- For any cartesian closed category `C` and any object `γ : C`, `Chu.cccRepr C γ` is a strict
Chu representation of `C` into `Chu C γ`. -/
theorem Chu.isRepresentation_cccRepr (γ : C) : Functor.IsRepresentation (Chu.cccRepr C γ) where
  obj_injective := fun _ _ h ↦ congrArg Chu.left h
  faithful :=
    { map_injective := fun h ↦ congrArg Chu.Hom.plus h }
  full :=
    { map_surjective := fun {a b} ψ ↦ by
        refine ⟨ψ.plus, ?_⟩
        apply Chu.hom_ext
        · rfl
        · dsimp [Chu.cccRepr]
          apply (MonoidalClosed.curry_eq_iff _ _).mpr
          simpa [MonoidalClosed.uncurry_eq] using ψ.comm.symm }

end CCCRepr

/-! ### The global Chu functor -/

section GlobalFunctor

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
variable {D : Type u₁} [Category.{v₁} D] [CartesianMonoidalCategory D]

/-- Given a binary-product-preserving functor `F : C ⥤ D` and `φ : F.obj γ ⟶ δ`, the induced
functor `F_* : Chu C γ ⥤ Chu D δ` sending `(a, f, b)` to
`(F a, inv (prodComparison F a b) ≫ F.map f ≫ φ, F b)`. -/
@[expose]
noncomputable def Chu.mapFunctor (F : C ⥤ D) [PreservesLimitsOfShape (Discrete WalkingPair) F]
    {γ : C} {δ : D} (φ : F.obj γ ⟶ δ) : Chu C γ ⥤ Chu D δ where
  obj A := ⟨F.obj A.left, F.obj A.right,
    inv (CartesianMonoidalCategory.prodComparison F A.left A.right) ≫ F.map A.eval ≫ φ⟩
  map {A B} ψ :=
    { plus := F.map ψ.plus
      minus := F.map ψ.minus
      comm := by
        dsimp
        calc
          (F.obj A.left ◁ F.map ψ.minus) ≫
              inv (CartesianMonoidalCategory.prodComparison F A.left A.right) ≫ F.map A.eval ≫ φ
            = ((F.obj A.left ◁ F.map ψ.minus) ≫
                inv (CartesianMonoidalCategory.prodComparison F A.left A.right)) ≫
                F.map A.eval ≫ φ := by rw [Category.assoc]
          _ = (inv (CartesianMonoidalCategory.prodComparison F A.left B.right) ≫
                F.map (A.left ◁ ψ.minus)) ≫ F.map A.eval ≫ φ := by
                rw [← CartesianMonoidalCategory.prodComparison_inv_natural_whiskerLeft]
          _ = inv (CartesianMonoidalCategory.prodComparison F A.left B.right) ≫
                F.map ((A.left ◁ ψ.minus) ≫ A.eval) ≫ φ := by
                rw [Category.assoc, ← F.map_comp_assoc]
          _ = inv (CartesianMonoidalCategory.prodComparison F A.left B.right) ≫
                F.map ((ψ.plus ▷ B.right) ≫ B.eval) ≫ φ := by rw [ψ.comm]
          _ = (inv (CartesianMonoidalCategory.prodComparison F A.left B.right) ≫
                F.map (ψ.plus ▷ B.right)) ≫ F.map B.eval ≫ φ := by
                rw [F.map_comp, Category.assoc, Category.assoc]
          _ = (F.map ψ.plus ▷ F.obj B.right) ≫
                inv (CartesianMonoidalCategory.prodComparison F B.left B.right) ≫
                F.map B.eval ≫ φ := by
                rw [CartesianMonoidalCategory.prodComparison_inv_natural_whiskerRight,
                  Category.assoc] }
  map_id A := by apply Chu.hom_ext <;> simp
  map_comp ψ θ := by apply Chu.hom_ext <;> simp

@[simp, grind =]
lemma Chu.mapFunctor_obj_left (F : C ⥤ D) [PreservesLimitsOfShape (Discrete WalkingPair) F]
    {γ : C} {δ : D} (φ : F.obj γ ⟶ δ) (A : Chu C γ) :
    ((Chu.mapFunctor F φ).obj A).left = F.obj A.left := rfl

@[simp, grind =]
lemma Chu.mapFunctor_obj_right (F : C ⥤ D) [PreservesLimitsOfShape (Discrete WalkingPair) F]
    {γ : C} {δ : D} (φ : F.obj γ ⟶ δ) (A : Chu C γ) :
    ((Chu.mapFunctor F φ).obj A).right = F.obj A.right := rfl

@[simp, grind =]
lemma Chu.mapFunctor_obj_eval (F : C ⥤ D) [PreservesLimitsOfShape (Discrete WalkingPair) F]
    {γ : C} {δ : D} (φ : F.obj γ ⟶ δ) (A : Chu C γ) :
    ((Chu.mapFunctor F φ).obj A).eval =
      inv (CartesianMonoidalCategory.prodComparison F A.left A.right) ≫ F.map A.eval ≫ φ := rfl

@[simp, grind =]
lemma Chu.mapFunctor_map_plus (F : C ⥤ D) [PreservesLimitsOfShape (Discrete WalkingPair) F]
    {γ : C} {δ : D} (φ : F.obj γ ⟶ δ) {A B : Chu C γ} (ψ : A ⟶ B) :
    ((Chu.mapFunctor F φ).map ψ).plus = F.map ψ.plus := rfl

@[simp, grind =]
lemma Chu.mapFunctor_map_minus (F : C ⥤ D) [PreservesLimitsOfShape (Discrete WalkingPair) F]
    {γ : C} {δ : D} (φ : F.obj γ ⟶ δ) {A B : Chu C γ} (ψ : A ⟶ B) :
    ((Chu.mapFunctor F φ).map ψ).minus = F.map ψ.minus := rfl

/-- If `F : C ⥤ D` is a product-preserving full embedding and `φ : F.obj γ ⟶ δ` is a
monomorphism, then `Chu.mapFunctor F φ : Chu C γ ⥤ Chu D δ` is a full embedding. -/
theorem Chu.isRepresentation_mapFunctor (F : C ⥤ D)
    [PreservesLimitsOfShape (Discrete WalkingPair) F]
    {γ : C} {δ : D} (φ : F.obj γ ⟶ δ) (hF : Functor.IsRepresentation F) [Mono φ] :
    Functor.IsRepresentation (Chu.mapFunctor F φ) := by
  have : F.Faithful := hF.faithful
  have : F.Full := hF.full
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro A B h
    cases A with
    | mk a₁ x₁ f₁ =>
      cases B with
      | mk a₂ x₂ f₂ =>
        simp only [Chu.mapFunctor, Chu.mk.injEq] at h
        obtain ⟨ha, hx, heval⟩ := h
        have ha' : a₁ = a₂ := hF.obj_injective ha
        have hx' : x₁ = x₂ := hF.obj_injective hx
        subst ha'; subst hx'
        have h1 :
            inv (CartesianMonoidalCategory.prodComparison F a₁ x₁) ≫ F.map f₁ ≫ φ =
              inv (CartesianMonoidalCategory.prodComparison F a₁ x₁) ≫ F.map f₂ ≫ φ :=
          eq_of_heq heval
        have h2 : F.map f₁ ≫ φ = F.map f₂ ≫ φ := (cancel_epi _).mp h1
        have h3 : F.map f₁ = F.map f₂ := (cancel_mono φ).mp h2
        have h4 : f₁ = f₂ := F.map_injective h3
        simp [h4]
  · exact
      { map_injective := fun {A B} {ψ₁ ψ₂} h ↦ by
          apply Chu.hom_ext
          · exact F.map_injective (congrArg Chu.Hom.plus h)
          · exact F.map_injective (congrArg Chu.Hom.minus h) }
  · exact
      { map_surjective := fun {A B} ψ ↦ by
          let p : A.left ⟶ B.left := F.preimage ψ.plus
          let m : B.right ⟶ A.right := F.preimage ψ.minus
          have hp : F.map p = ψ.plus := F.map_preimage ψ.plus
          have hm : F.map m = ψ.minus := F.map_preimage ψ.minus
          refine ⟨⟨p, m, ?_⟩, ?_⟩
          · apply F.map_injective
            apply (cancel_mono φ).mp
            apply (cancel_epi
              (inv (CartesianMonoidalCategory.prodComparison F A.left B.right))).mp
            have hc := ψ.comm
            dsimp only [Chu.mapFunctor_obj_left, Chu.mapFunctor_obj_right,
              Chu.mapFunctor_obj_eval] at hc
            have hnatL :=
              CartesianMonoidalCategory.prodComparison_inv_natural_whiskerLeft F (A := A.left) m
            have hnatR :=
              CartesianMonoidalCategory.prodComparison_inv_natural_whiskerRight F (B := B.right) p
            rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc,
              ← Category.assoc (inv _), ← Category.assoc (inv _),
              hnatL, hnatR, Category.assoc, Category.assoc, hm, hp]
            exact hc
          · apply Chu.hom_ext
            · exact hp
            · exact hm }

/-- For the identity functor and `𝟙 γ`, `Chu.mapFunctor (𝟭 C) (𝟙 γ)` equals `𝟭 (Chu C γ)`. -/
lemma Chu.mapFunctor_id (γ : C) : Chu.mapFunctor (𝟭 C) (𝟙 γ) = 𝟭 (Chu C γ) := by
  refine Chu.functor_ext_heq (fun A ↦ ?_) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
  cases A; simp [Chu.mapFunctor]

/-- Functoriality of `Chu.mapFunctor` under composition of product-preserving functors. -/
lemma Chu.mapFunctor_comp {E : Type u₂} [Category.{v₂} E] [CartesianMonoidalCategory E]
    (F : C ⥤ D) [PreservesLimitsOfShape (Discrete WalkingPair) F]
    (G : D ⥤ E) [PreservesLimitsOfShape (Discrete WalkingPair) G]
    {γ : C} {δ : D} {ε : E} (φ : F.obj γ ⟶ δ) (θ : G.obj δ ⟶ ε) :
    Chu.mapFunctor (F ⋙ G) (G.map φ ≫ θ) = Chu.mapFunctor F φ ⋙ Chu.mapFunctor G θ := by
  refine Chu.functor_ext_heq (fun A ↦ ?_) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
  cases A with
  | mk a x f =>
    simp only [Chu.mapFunctor, CategoryTheory.Functor.comp_obj, Chu.mk.injEq, true_and]
    have hcomp :
        inv (CartesianMonoidalCategory.prodComparison (F ⋙ G) a x) =
          inv (CartesianMonoidalCategory.prodComparison G (F.obj a) (F.obj x)) ≫
            G.map (inv (CartesianMonoidalCategory.prodComparison F a x)) := by
      apply IsIso.inv_eq_of_hom_inv_id
      rw [CartesianMonoidalCategory.prodComparison_comp, Category.assoc,
        IsIso.hom_inv_id_assoc, ← G.map_comp, IsIso.hom_inv_id, G.map_id]
      rfl
    rw [hcomp]
    simp [Category.assoc]

end GlobalFunctor

/-! ### Pointed cartesian closed categories and the global Chu functor -/

/-- The category `PointedCCCat` (the covariant Grothendieck category
`Groth(ccCat, Id^{ccCat})`) whose objects are pairs `(C, γ)` of a cartesian closed category `C`
and a distinguished object `γ : C`, and whose morphisms `(C, γ) ⟶ (D, δ)` are pairs `(F, φ)`
where `F : C ⥤ D` preserves binary products and `φ : F.obj γ ⟶ δ`. -/
structure PointedCCCat : Type (max (u + 1) (v + 1)) where
  /-- The underlying category. -/
  cat : Type u
  /-- The category structure. -/
  [instCat : Category.{v} cat]
  /-- Chosen finite products. -/
  [instCart : CartesianMonoidalCategory cat]
  /-- Cartesian closed structure. -/
  [instClosed : MonoidalClosed cat]
  /-- The distinguished dualising object. -/
  pt : cat

attribute [instance] PointedCCCat.instCat PointedCCCat.instCart PointedCCCat.instClosed

namespace PointedCCCat

/-- A morphism in `PointedCCCat` from `X` to `Y` is a binary-product-preserving functor
`X.cat ⥤ Y.cat` together with a morphism `F.obj X.pt ⟶ Y.pt`. -/
structure Hom (X Y : PointedCCCat.{v, u}) where
  /-- The underlying functor. -/
  functor : X.cat ⥤ Y.cat
  /-- Proof that the functor preserves binary products. -/
  [preservesProd : PreservesLimitsOfShape (Discrete WalkingPair) functor]
  /-- The comparison morphism on distinguished objects. -/
  ptHom : functor.obj X.pt ⟶ Y.pt

attribute [instance] Hom.preservesProd

@[ext (iff := false)]
lemma Hom.ext {X Y : PointedCCCat.{v, u}} {f g : Hom X Y}
    (hf : f.functor = g.functor)
    (hp : HEq f.ptHom g.ptHom) : f = g := by
  cases f
  cases g
  dsimp at hf hp
  subst hf
  cases eq_of_heq hp
  rfl

/-- Identity morphism in `PointedCCCat`. -/
@[expose]
def id (X : PointedCCCat.{v, u}) : Hom X X where
  functor := 𝟭 X.cat
  preservesProd := inferInstance
  ptHom := 𝟙 X.pt

/-- Composition of morphisms in `PointedCCCat`. -/
@[expose]
def comp {X Y Z : PointedCCCat.{v, u}} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  functor := f.functor ⋙ g.functor
  preservesProd := inferInstance
  ptHom := g.functor.map f.ptHom ≫ g.ptHom

/-- Category instance on `PointedCCCat`. -/
instance instCategory : Category.{max u v} PointedCCCat.{v, u} where
  Hom := Hom
  id := id
  comp := comp
  id_comp f := by
    apply Hom.ext (by exact CategoryTheory.Functor.id_comp f.functor)
    exact heq_of_eq (by simp [id, comp])
  comp_id f := by
    apply Hom.ext (by exact CategoryTheory.Functor.comp_id f.functor)
    exact heq_of_eq (by simp [id, comp])
  assoc f g h := by
    apply Hom.ext (by exact CategoryTheory.Functor.assoc f.functor g.functor h.functor)
    exact heq_of_eq (by simp [comp])

@[simp, grind =]
lemma id_functor (X : PointedCCCat.{v, u}) : (𝟙 X : X ⟶ X).functor = 𝟭 X.cat := rfl

@[simp, grind =]
lemma id_ptHom (X : PointedCCCat.{v, u}) : (𝟙 X : X ⟶ X).ptHom = 𝟙 X.pt := rfl

@[simp, grind =]
lemma comp_functor {X Y Z : PointedCCCat.{v, u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).functor = f.functor ⋙ g.functor := rfl

@[simp, grind =]
lemma comp_ptHom {X Y Z : PointedCCCat.{v, u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).ptHom = g.functor.map f.ptHom ≫ g.ptHom := rfl

end PointedCCCat

/-- The global Chu functor `Chu : PointedCCCat ⥤ Cat` sending `(C, γ)` to `Chu C γ` and
`(F, φ)` to `Chu.mapFunctor F φ`. -/
@[expose]
noncomputable def Chu.globalFunctor :
    PointedCCCat.{v, u} ⥤ Cat.{v, max u v} where
  obj X := Cat.of (Chu X.cat X.pt)
  map f := (Chu.mapFunctor f.functor f.ptHom).toCatHom
  map_id X := by
    apply Cat.Hom.ext
    exact Chu.mapFunctor_id X.pt
  map_comp f g := by
    apply Cat.Hom.ext
    exact Chu.mapFunctor_comp f.functor g.functor f.ptHom g.ptHom

@[simp, grind =]
lemma Chu.globalFunctor_obj (X : PointedCCCat.{v, u}) :
    Chu.globalFunctor.obj X = Cat.of (Chu X.cat X.pt) := rfl

@[simp, grind =]
lemma Chu.globalFunctor_map {X Y : PointedCCCat.{v, u}} (f : X ⟶ Y) :
    (Chu.globalFunctor.map f).toFunctor = Chu.mapFunctor f.functor f.ptHom := rfl

/-- The local Chu functor factors through the global Chu functor at the identity functor. -/
lemma Chu.globalFunctor_map_id_eq_localFunctor {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] {γ δ : C} (u : γ ⟶ δ) :
    (Chu.globalFunctor.map (⟨𝟭 C, u⟩ : PointedCCCat.mk C γ ⟶ PointedCCCat.mk C δ)).toFunctor =
      ((Chu.localFunctor C).map u).toFunctor := by
  refine Chu.functor_ext_heq (fun A ↦ ?_) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
  cases A; simp [Chu.globalFunctor, Chu.localFunctor, Chu.mapFunctor, Chu.mapTarget]

/-! ### The affine category `Aff C γ` and its Chu representation -/

section AffineCategory

variable (C : Type u) [Category.{v} C]

/-- The affine category `Aff C γ` over a category `C` and an object `γ : C` has objects pairs
`(obj, homs)` where `obj : C` and `homs : Set (obj ⟶ γ)`. -/
@[ext]
structure Aff (γ : C) where
  /-- The underlying object in `C`. -/
  obj : C
  /-- A set of morphisms `obj ⟶ γ`. -/
  homs : Set (obj ⟶ γ)

namespace Aff

variable {C} {γ : C}

/-- A morphism in `Aff C γ` from `A` to `B` is a morphism `h : A.obj ⟶ B.obj` such that
`h ≫ g ∈ A.homs` for every `g ∈ B.homs`. -/
@[ext]
structure Hom (A B : Aff C γ) where
  /-- The underlying morphism `A.obj ⟶ B.obj`. -/
  hom : A.obj ⟶ B.obj
  /-- Pullback stability of the distinguished hom sets. -/
  pullback_mem : ∀ g ∈ B.homs, hom ≫ g ∈ A.homs

/-- Category instance on `Aff C γ`. -/
instance instCategory : Category.{v} (Aff C γ) where
  Hom := Hom
  id A := ⟨𝟙 A.obj, fun g hg ↦ by simpa using hg⟩
  comp f g := ⟨f.hom ≫ g.hom, fun h hh ↦ by
    rw [Category.assoc]
    exact f.pullback_mem _ (g.pullback_mem h hh)⟩
  id_comp _ := by ext; simp
  comp_id _ := by ext; simp
  assoc _ _ _ := by ext; simp

@[simp, grind =]
lemma id_hom (A : Aff C γ) : (𝟙 A : A ⟶ A).hom = 𝟙 A.obj := rfl

@[simp, grind =]
lemma comp_hom {A B D : Aff C γ} (f : A ⟶ B) (g : B ⟶ D) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

@[ext]
lemma hom_ext {A B : Aff C γ} {f g : A ⟶ B} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

end Aff

end AffineCategory

/-- The strict normal Chu representation `Aff (Type u) X ⥤ Chu (Type u) X` sending `(A, F)` to
`(A, ev_{A, F}, F)` and `h` to `(h, fun g ↦ g ∘ h)`. -/
@[expose]
def Chu.affRepr (X : Type u) : Aff (Type u) X ⥤ Chu (Type u) X where
  obj A :=
    { left := A.obj
      right := A.homs
      eval := TypeCat.ofHom fun p ↦ p.2.1 p.1 }
  map {A B} h :=
    { plus := h.hom
      minus := TypeCat.ofHom fun g ↦ ⟨h.hom ≫ g.1, h.pullback_mem g.1 g.2⟩
      comm := by
        ext ⟨a, g⟩
        rfl }
  map_id A := by
    apply Chu.hom_ext
    · rfl
    · ext x
      rfl
  map_comp f g := by
    apply Chu.hom_ext
    · rfl
    · ext x
      rfl

@[simp, grind =]
lemma Chu.affRepr_obj_left (X : Type u) (A : Aff (Type u) X) :
    ((Chu.affRepr X).obj A).left = A.obj := rfl

@[simp, grind =]
lemma Chu.affRepr_obj_right (X : Type u) (A : Aff (Type u) X) :
    ((Chu.affRepr X).obj A).right = A.homs := rfl

lemma Chu.affRepr_obj_eval (X : Type u) (A : Aff (Type u) X) (a : A.obj) (g : A.homs) :
    ((Chu.affRepr X).obj A).eval (a, g) = g.1 a := rfl

@[simp, grind =]
lemma Chu.affRepr_map_plus {X : Type u} {A B : Aff (Type u) X} (h : A ⟶ B) :
    ((Chu.affRepr X).map h).plus = h.hom := rfl

/-- `Chu.affRepr X` is a strict Chu representation of `Aff (Type u) X` into `Chu (Type u) X`. -/
theorem Chu.isRepresentation_affRepr (X : Type u) :
    Functor.IsRepresentation (Chu.affRepr X) where
  obj_injective := by
    intro A B h
    cases A with
    | mk a₁ F₁ =>
      cases B with
      | mk a₂ F₂ =>
        simp only [Chu.affRepr, Chu.mk.injEq] at h
        obtain ⟨rfl, hF, heval⟩ := h
        congr 1
        ext g
        constructor
        · intro hg
          have heq := heq_of_heq_comp_cast hF heval
          have hmem : ∀ x : F₁, ∃ y : F₂, y.1 = x.1 := by
            intro x
            refine ⟨(Equiv.cast hF) x, ?_⟩
            ext a
            have h1 := congrArg (fun k : a₁ ⊗ F₁ ⟶ X ↦ k (a, x)) heq
            exact h1.symm
          obtain ⟨y, hy⟩ := hmem ⟨g, hg⟩
          have hy' : y.1 = g := hy
          rw [← hy']
          exact y.2
        · intro hg
          have heq := heq_of_heq_comp_cast hF heval
          have hmem : ∀ y : F₂, ∃ x : F₁, x.1 = y.1 := by
            intro y
            refine ⟨(Equiv.cast hF.symm) y, ?_⟩
            ext a
            have h1 := congrArg (fun k : a₁ ⊗ F₁ ⟶ X ↦ k (a, (Equiv.cast hF.symm) y)) heq
            simpa using h1
          obtain ⟨x, hx⟩ := hmem ⟨g, hg⟩
          have hx' : x.1 = g := hx
          rw [← hx']
          exact x.2
  faithful :=
    { map_injective := fun h ↦ Aff.hom_ext (congrArg Chu.Hom.plus h) }
  full :=
    { map_surjective := fun {A B} ψ ↦ by
        have hpull : ∀ g ∈ B.homs, ψ.plus ≫ g ∈ A.homs := by
          intro g hg
          have hfun : (ψ.minus ⟨g, hg⟩).1 = ψ.plus ≫ g := by
            ext a
            exact Chu.hom_comm_apply ψ a ⟨g, hg⟩
          exact hfun ▸ (ψ.minus ⟨g, hg⟩).2
        refine ⟨⟨ψ.plus, hpull⟩, ?_⟩
        apply Chu.hom_ext
        · rfl
        · ext x
          exact Subtype.ext (by
            ext a
            exact (Chu.hom_comm_apply ψ a x).symm) }
where
  heq_of_heq_comp_cast {α β₁ β₂ γ : Type u} (hβ : β₁ = β₂)
      {f₁ : α ⊗ β₁ ⟶ γ} {f₂ : α ⊗ β₂ ⟶ γ} (hf : HEq f₁ f₂) :
      f₁ = TypeCat.ofHom fun p : α × β₁ ↦ f₂ (p.1, Equiv.cast hβ p.2) := by
    subst hβ
    cases eq_of_heq hf
    rfl

/-! ### Chu representation of `MonoOver γ` (`Sub(C, γ)`) -/

section SubRepr

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]

/-- The strict Chu representation `E^{Sub(C, γ)} : MonoOver γ ⥤ Chu C γ` sending a
monomorphism `i : a ⟶ γ` to `(a, fst a (𝟙_ C) ≫ i, 𝟙_ C)`. -/
@[expose]
def Chu.subRepr (γ : C) : MonoOver γ ⥤ Chu C γ where
  obj i := ⟨(i : C), 𝟙_ C, fst (i : C) (𝟙_ C) ≫ i.arrow⟩
  map {i j} f :=
    { plus := f.hom.left
      minus := 𝟙 (𝟙_ C)
      comm := by
        dsimp
        rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, ← Category.assoc,
          CartesianMonoidalCategory.whiskerRight_fst, Category.assoc, MonoOver.w f] }
  map_id i := by apply Chu.hom_ext <;> rfl
  map_comp f g := by apply Chu.hom_ext <;> simp

@[simp, grind =]
lemma Chu.subRepr_obj_left (γ : C) (i : MonoOver γ) :
    ((Chu.subRepr C γ).obj i).left = (i : C) := rfl

@[simp, grind =]
lemma Chu.subRepr_obj_right (γ : C) (i : MonoOver γ) :
    ((Chu.subRepr C γ).obj i).right = 𝟙_ C := rfl

@[simp, grind =]
lemma Chu.subRepr_obj_eval (γ : C) (i : MonoOver γ) :
    ((Chu.subRepr C γ).obj i).eval = fst (i : C) (𝟙_ C) ≫ i.arrow := rfl

@[simp, grind =]
lemma Chu.subRepr_map_plus {γ : C} {i j : MonoOver γ} (f : i ⟶ j) :
    ((Chu.subRepr C γ).map f).plus = f.hom.left := rfl

@[simp, grind =]
lemma Chu.subRepr_map_minus {γ : C} {i j : MonoOver γ} (f : i ⟶ j) :
    ((Chu.subRepr C γ).map f).minus = 𝟙 (𝟙_ C) := rfl

/-- `Chu.subRepr C γ` is a strict Chu representation of `MonoOver γ` into `Chu C γ`. -/
theorem Chu.isRepresentation_subRepr (γ : C) :
    Functor.IsRepresentation (Chu.subRepr C γ) where
  obj_injective := by
    intro i j h
    cases i with
    | mk oi pi =>
      cases j with
      | mk oj pj =>
        cases oi with
        | mk ai r₁ fi =>
          cases oj with
          | mk aj r₂ fj =>
            cases r₁ with
            | mk u₁ =>
              cases r₂ with
              | mk u₂ =>
                cases u₁; cases u₂
                simp only [Chu.subRepr, Chu.mk.injEq, MonoOver.arrow] at h
                obtain ⟨rfl, _, heval⟩ := h
                have heq : fst ai (𝟙_ C) ≫ fi = fst ai (𝟙_ C) ≫ fj := eq_of_heq heval
                have hfi : fi = fj := by
                  have hru : (ρ_ ai).hom = fst ai (𝟙_ C) := by
                    rw [CartesianMonoidalCategory.fst_def]
                    simp
                  rw [← hru] at heq
                  exact (cancel_epi (ρ_ ai).hom).mp heq
                subst hfi
                rfl
  faithful :=
    { map_injective := fun h ↦ by
        apply InducedCategory.hom_ext
        apply Over.OverMorphism.ext
        exact congrArg Chu.Hom.plus h }
  full :=
    { map_surjective := fun {i j} ψ ↦ by
        have hw : ψ.plus ≫ j.arrow = i.arrow := by
          have hc : fst (i : C) (𝟙_ C) ≫ i.arrow = fst (i : C) (𝟙_ C) ≫ ψ.plus ≫ j.arrow := by
            have h0 := ψ.comm
            dsimp [Chu.subRepr] at h0
            have hminus : ψ.minus = 𝟙 (𝟙_ C) := CartesianMonoidalCategory.toUnit_unique _ _
            rw [hminus, MonoidalCategory.whiskerLeft_id, Category.id_comp, ← Category.assoc,
              CartesianMonoidalCategory.whiskerRight_fst, Category.assoc] at h0
            exact h0
          have hru : (ρ_ (i : C)).hom = fst (i : C) (𝟙_ C) := by
            rw [CartesianMonoidalCategory.fst_def]
            simp
          rw [← hru] at hc
          exact ((cancel_epi (ρ_ (i : C)).hom).mp hc).symm
        refine ⟨MonoOver.homMk ψ.plus hw, ?_⟩
        apply Chu.hom_ext
        · rfl
        · exact CartesianMonoidalCategory.toUnit_unique _ _ }

end SubRepr

end PaperLib.CategoryTheory
