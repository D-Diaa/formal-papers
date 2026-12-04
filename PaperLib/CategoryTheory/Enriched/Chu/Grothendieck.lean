module

public import PaperLib.CategoryTheory.Enriched.Chu.Basic
public import Mathlib.CategoryTheory.Grothendieck
import Mathlib.CategoryTheory.Products.Basic

/-!
# Antiparallel and Reverse Grothendieck Constructions for Chu Categories

This module develops the relation between the Chu construction and two Grothendieck
constructions:

1. **Reverse Grothendieck construction (`PaperLib.CategoryTheory.RevGroth`)**: for a
   contravariant functor `P : Cᵒᵖ ⥤ Cat`, this is `Grothendieck P` (with reversed base arrow
   direction: `base : X.base ⟶ Y.base` in `Cᵒᵖ`, i.e., `base.unop : Y.base.unop ⟶ X.base.unop`
   in `C`, and `fiber : (P.map base).toFunctor.obj X.fiber ⟶ Y.fiber`). Applied to the Chu fibre
   functor `PaperLib.CategoryTheory.Chu.fiberFunctor C γ : Cᵒᵖ ⥤ Cat`, this recovers
   `PaperLib.CategoryTheory.Chu C γ` via a strict isomorphism of categories
   (`PaperLib.CategoryTheory.Chu.revGrothIsoChu`).
2. **Antiparallel Grothendieck construction (`PaperLib.CategoryTheory.AntiparallelGroth`)**: for a
   contravariant functor `S : (C × C)ᵒᵖ ⥤ Type w`, objects are triples `(left, right, elem)`
   with `elem : S.obj (op (left, right))`, and morphisms `(a, x, u) ⟶ (b, y, v)` are pairs
   `(plus : a ⟶ b, minus : y ⟶ x)` satisfying
   `S.map (op (𝟙 a, minus)) u = S.map (op (plus, 𝟙 y)) v`. For
   `S = PaperLib.CategoryTheory.Chu.prodHomFunctor C γ`, this recovers
   `PaperLib.CategoryTheory.Chu C γ` via a strict isomorphism of categories
   (`PaperLib.CategoryTheory.Chu.antiparallelIsoChu`).
3. **Global hom-product functor (`PaperLib.CategoryTheory.Chu.globalProdHomFunctor C`)**: the
   functor `C ⥤ ((C × C)ᵒᵖ ⥤ Type v)` sending `γ` to `Hom(- ⊗ -, γ)` and `f : γ ⟶ γ'` to
   postcomposition `h ↦ h ≫ f` is faithful, determines codomains up to canonical isomorphism
   (`PaperLib.CategoryTheory.Chu.isoOfProdHomFunctorEq`), and is an embedding whenever codomains
   are determined by their hom-sets (in particular on skeletal categories).

## Main declarations

- `PaperLib.CategoryTheory.RevGroth`, `PaperLib.CategoryTheory.RevGroth.mk`,
  `PaperLib.CategoryTheory.RevGroth.homMk`
- `PaperLib.CategoryTheory.Chu.Fiber`, `PaperLib.CategoryTheory.Chu.fiberReindex`,
  `PaperLib.CategoryTheory.Chu.fiberFunctor`, `PaperLib.CategoryTheory.Chu.revGrothToChu`,
  `PaperLib.CategoryTheory.Chu.chuToRevGroth`, `PaperLib.CategoryTheory.Chu.revGrothIsoChu`
- `PaperLib.CategoryTheory.AntiparallelGroth`,
  `PaperLib.CategoryTheory.AntiparallelGroth.Hom`,
  `PaperLib.CategoryTheory.AntiparallelGroth.instCategory`
- `PaperLib.CategoryTheory.Chu.prodHomFunctor`, `PaperLib.CategoryTheory.Chu.antiparallelToChu`,
  `PaperLib.CategoryTheory.Chu.chuToAntiparallel`,
  `PaperLib.CategoryTheory.Chu.antiparallelIsoChu`
- `PaperLib.CategoryTheory.Chu.globalProdHomFunctor`,
  `PaperLib.CategoryTheory.Chu.faithful_globalProdHomFunctor`,
  `PaperLib.CategoryTheory.Chu.isoOfProdHomFunctorEq`,
  `PaperLib.CategoryTheory.Chu.isEmbedding_globalProdHomFunctor_of_hom_inj`,
  `PaperLib.CategoryTheory.Chu.isEmbedding_globalProdHomFunctor_of_skeletal`

## References

- M. Barr, *\*-Autonomous Categories*, Lecture Notes in Mathematics 752, Springer-Verlag,
  Berlin, 1979. DOI: `10.1007/bfb0064579`.
- F. Borceux, *Handbook of Categorical Algebra: Volume 2, Categories and Structures*,
  Encyclopedia of Mathematics and its Applications 51, Cambridge University Press, 1994.
  DOI: `10.1017/cbo9780511525865`.
- M. Barr, *The Chu construction*, Theory and Applications of Categories 2 (1996), 17–35.
  DOI: `10.70930/tac/fdcpc2vj`.
- B. Jacobs, *Categorical Logic and Type Theory*, Studies in Logic and the Foundations of
  Mathematics 141, Elsevier, Amsterdam, 1999. ISBN: `978-0-444-50170-7`.
- A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, `arXiv:math/0206203`,
  2002. DOI: `10.48550/arxiv.math/0206203`.
-/

public section

open CategoryTheory Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace PaperLib.CategoryTheory

universe w v u v₁ u₁

/-! ### Reverse Grothendieck construction for `P : Cᵒᵖ ⥤ Cat` -/

section RevGroth

variable {C : Type u} [Category.{v} C] (P : Cᵒᵖ ⥤ Cat.{v₁, u₁})

/-- The reverse Grothendieck category of a contravariant functor `P : Cᵒᵖ ⥤ Cat` is the
Mathlib Grothendieck construction `Grothendieck P`: objects are pairs `(op x, u)` with `x : C`
and `u : P.obj (op x)`, and morphisms `(op x, u) ⟶ (op y, v)` consist of `f : y ⟶ x` (i.e.
`f.op : op x ⟶ op y`) and `φ : (P.map f.op).toFunctor.obj u ⟶ v`. -/
abbrev RevGroth (P : Cᵒᵖ ⥤ Cat.{v₁, u₁}) := Grothendieck P

namespace RevGroth

variable {P}

/-- Construct an object of `RevGroth P` from `x : C` and `u : P.obj (op x)`. -/
@[expose]
def mk (x : C) (u : P.obj (op x)) : RevGroth P :=
  ⟨op x, u⟩

/-- Construct a morphism in `RevGroth P` from `f : Y.base.unop ⟶ X.base.unop` and
`φ : (P.map f.op).toFunctor.obj X.fiber ⟶ Y.fiber`. -/
@[expose]
def homMk {X Y : RevGroth P} (f : Y.base.unop ⟶ X.base.unop)
    (φ : (P.map f.op).toFunctor.obj X.fiber ⟶ Y.fiber) : X ⟶ Y where
  base := f.op
  fiber := φ

@[simp, grind =]
lemma mk_base (x : C) (u : P.obj (op x)) : (mk (P := P) x u).base = op x := rfl

@[simp, grind =]
lemma mk_fiber (x : C) (u : P.obj (op x)) : (mk (P := P) x u).fiber = u := rfl

@[simp, grind =]
lemma homMk_base {X Y : RevGroth P} (f : Y.base.unop ⟶ X.base.unop)
    (φ : (P.map f.op).toFunctor.obj X.fiber ⟶ Y.fiber) :
    (homMk f φ).base = f.op := rfl

@[simp, grind =]
lemma homMk_fiber {X Y : RevGroth P} (f : Y.base.unop ⟶ X.base.unop)
    (φ : (P.map f.op).toFunctor.obj X.fiber ⟶ Y.fiber) :
    (homMk f φ).fiber = φ := rfl

end RevGroth

end RevGroth

/-! ### Abramsky's fibre description of `Chu C γ` via `RevGroth` -/

namespace Chu

section FiberGroth

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]

/-- The fibre category `Chu.Fiber C γ x` (`Chu_x(C, γ)`) with objects `(a, f : a ⊗ x ⟶ γ)` and
morphisms `φ⁺ : a ⟶ b` satisfying `(φ⁺ ▷ x) ≫ g = f`. -/
@[ext]
structure Fiber (γ x : C) where
  /-- The covariant object `a : C`. -/
  left : C
  /-- The evaluation morphism `a ⊗ x ⟶ γ`. -/
  eval : left ⊗ x ⟶ γ

namespace Fiber

variable {C} {γ x : C}

/-- A morphism in the fibre `Chu.Fiber C γ x` is a morphism `plus : A.left ⟶ B.left`
compatible with the evaluation maps. -/
@[ext]
structure Hom (A B : Fiber C γ x) where
  /-- The underlying morphism `A.left ⟶ B.left`. -/
  plus : A.left ⟶ B.left
  /-- Compatibility with evaluations: `(plus ▷ x) ≫ B.eval = A.eval`. -/
  comm : (plus ▷ x) ≫ B.eval = A.eval

/-- Category structure on `Chu.Fiber C γ x`. -/
instance instCategory : Category.{v} (Fiber C γ x) where
  Hom := Hom
  id A := ⟨𝟙 A.left, by simp⟩
  comp φ θ := ⟨φ.plus ≫ θ.plus, by
    rw [MonoidalCategory.comp_whiskerRight, Category.assoc, θ.comm, φ.comm]⟩
  id_comp _ := by ext; simp
  comp_id _ := by ext; simp
  assoc _ _ _ := by ext; simp

@[simp, grind =]
lemma id_plus (A : Fiber C γ x) : (𝟙 A : A ⟶ A).plus = 𝟙 A.left := rfl

@[simp, grind =]
lemma comp_plus {A B D : Fiber C γ x} (φ : A ⟶ B) (θ : B ⟶ D) :
    (φ ≫ θ).plus = φ.plus ≫ θ.plus := rfl

@[ext]
lemma hom_ext {A B : Fiber C γ x} {φ ψ : A ⟶ B} (h : φ.plus = ψ.plus) : φ = ψ :=
  Hom.ext h

lemma eqToHom_plus {A B : Fiber C γ x} (h : A = B) :
    (eqToHom h).plus = eqToHom (congrArg Fiber.left h) := by
  subst h; rfl

omit [CartesianMonoidalCategory C] in
private lemma eq_comp_eqToHom_of_heq {a₁ b₁ a₂ b₂ : C} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {p₁ : a₁ ⟶ b₁} {p₂ : a₂ ⟶ b₂} (hp : HEq p₁ p₂) :
    p₁ = eqToHom ha ≫ p₂ ≫ eqToHom hb.symm := by
  subst ha; subst hb
  cases eq_of_heq hp
  simp

/-- Extensionality for functors into `Fiber C γ x` via heterogeneously equal `plus` maps. -/
lemma functor_ext_heq {D : Type u₁} [Category.{v₁} D] {F G : D ⥤ Fiber C γ x}
    (hobj : ∀ A, F.obj A = G.obj A)
    (hplus : ∀ {A B : D} (f : A ⟶ B), HEq (F.map f).plus (G.map f).plus) : F = G := by
  refine CategoryTheory.Functor.ext hobj (fun A B f ↦ ?_)
  apply Fiber.hom_ext
  rw [comp_plus, comp_plus, eqToHom_plus, eqToHom_plus]
  exact eq_comp_eqToHom_of_heq (congrArg Fiber.left (hobj A)) (congrArg Fiber.left (hobj B))
    (hplus f)

end Fiber

/-- Reindexing functor `h^* : Chu.Fiber C γ x ⥤ Chu.Fiber C γ x'` along `h : x' ⟶ x`, sending
`(a, f)` to `(a, (a ◁ h) ≫ f)` and `φ⁺` to `φ⁺`. -/
@[expose, simps, implicit_reducible]
def fiberReindex {γ x x' : C} (h : x' ⟶ x) : Fiber C γ x ⥤ Fiber C γ x' where
  obj A := ⟨A.left, (A.left ◁ h) ≫ A.eval⟩
  map {A B} φ :=
    { plus := φ.plus
      comm := by
        dsimp
        rw [← Category.assoc, ← MonoidalCategory.whisker_exchange, Category.assoc, φ.comm] }
  map_id _ := by apply Fiber.hom_ext; rfl
  map_comp _ _ := by apply Fiber.hom_ext; rfl

/-- Contravariant Chu fibre functor `Chu^γ : Cᵒᵖ ⥤ Cat` sending `x` to `Chu.Fiber C γ x` and
`h : x' ⟶ x` to `fiberReindex h`. -/
@[expose, implicit_reducible]
def fiberFunctor (γ : C) : Cᵒᵖ ⥤ Cat.{v, max u v} where
  obj x := Cat.of (Fiber C γ x.unop)
  map h := (fiberReindex C h.unop).toCatHom
  map_id x := by
    apply Cat.Hom.ext
    refine Fiber.functor_ext_heq (fun A ↦ ?_) (fun _ ↦ HEq.rfl)
    cases A; simp [fiberReindex]
  map_comp {x y z} f g := by
    apply Cat.Hom.ext
    refine Fiber.functor_ext_heq (fun A ↦ ?_) (fun _ ↦ HEq.rfl)
    cases A
    simp [fiberReindex, MonoidalCategory.whiskerLeft_comp, Category.assoc]

@[simp, grind =]
lemma fiberFunctor_obj (γ : C) (x : Cᵒᵖ) :
    (fiberFunctor C γ).obj x = Cat.of (Fiber C γ x.unop) := rfl

@[simp, grind =]
lemma fiberFunctor_map (γ : C) {x y : Cᵒᵖ} (h : x ⟶ y) :
    ((fiberFunctor C γ).map h).toFunctor = fiberReindex C h.unop := rfl

/-- The canonical functor `RevGroth (fiberFunctor C γ) ⥤ Chu C γ`. -/
@[expose]
def revGrothToChu (γ : C) : RevGroth (fiberFunctor C γ) ⥤ Chu C γ where
  obj X := ⟨X.fiber.left, X.base.unop, X.fiber.eval⟩
  map φ :=
    { plus := φ.fiber.plus
      minus := φ.base.unop
      comm := φ.fiber.comm.symm }
  map_id X := by
    apply Chu.hom_ext
    · dsimp only
      rw [Grothendieck.id_fiber, Fiber.eqToHom_plus]
      simp
    · rfl
  map_comp φ θ := by
    apply Chu.hom_ext
    · dsimp only
      rw [Grothendieck.comp_fiber, Fiber.comp_plus, Fiber.comp_plus, Fiber.eqToHom_plus]
      simp [fiberReindex]
    · rfl

/-- The inverse canonical functor `Chu C γ ⥤ RevGroth (fiberFunctor C γ)`. -/
@[expose]
def chuToRevGroth (γ : C) : Chu C γ ⥤ RevGroth (fiberFunctor C γ) where
  obj A := ⟨op A.right, ⟨A.left, A.eval⟩⟩
  map φ :=
    { base := φ.minus.op
      fiber := ⟨φ.plus, φ.comm.symm⟩ }
  map_id A := by
    refine Grothendieck.ext _ _ rfl ?_
    apply Fiber.hom_ext
    rw [Grothendieck.id_fiber, Fiber.comp_plus, Fiber.eqToHom_plus, Fiber.eqToHom_plus]
    simp
  map_comp φ θ := by
    refine Grothendieck.ext _ _ rfl ?_
    apply Fiber.hom_ext
    rw [Grothendieck.comp_fiber, Fiber.comp_plus, Fiber.comp_plus, Fiber.comp_plus,
      Fiber.eqToHom_plus, Fiber.eqToHom_plus]
    simp [fiberReindex]

/-- Strict isomorphism identity `revGrothToChu C γ ⋙ chuToRevGroth C γ = 𝟭 _`. -/
lemma revGrothToChu_comp_chuToRevGroth (γ : C) :
    revGrothToChu C γ ⋙ chuToRevGroth C γ = 𝟭 (RevGroth (fiberFunctor C γ)) := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨⟨x⟩, ⟨a, f⟩⟩
    rfl
  · rintro ⟨⟨x⟩, ⟨a, f⟩⟩ ⟨⟨y⟩, ⟨b, g⟩⟩ ⟨⟨m⟩, ⟨p, hc⟩⟩
    exact HEq.rfl

/-- Strict reverse identity `chuToRevGroth C γ ⋙ revGrothToChu C γ = 𝟭 (Chu C γ)`. -/
lemma chuToRevGroth_comp_revGrothToChu (γ : C) :
    chuToRevGroth C γ ⋙ revGrothToChu C γ = 𝟭 (Chu C γ) := by
  refine Chu.functor_ext_heq (fun A ↦ ?_) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
  cases A; rfl

/-- Bundled isomorphism in `Cat` between `RevGroth (fiberFunctor C γ)` and `Chu C γ`
(Abramsky's Grothendieck construction description of `Chu C γ`). -/
@[expose]
def revGrothIsoChu (γ : C) :
    Cat.of (RevGroth (fiberFunctor C γ)) ≅ Cat.of (Chu C γ) where
  hom := (revGrothToChu C γ).toCatHom
  inv := (chuToRevGroth C γ).toCatHom
  hom_inv_id := Cat.Hom.ext (revGrothToChu_comp_chuToRevGroth C γ)
  inv_hom_id := Cat.Hom.ext (chuToRevGroth_comp_revGrothToChu C γ)

end FiberGroth

end Chu

/-! ### The antiparallel Grothendieck construction -/

section AntiparallelGroth

open _root_.CategoryTheory.Prod

variable {C : Type u} [Category.{v} C] (S : (C × C)ᵒᵖ ⥤ Type w)

/-- An object of the antiparallel Grothendieck category `AntiparallelGroth S` over a
contravariant functor `S : (C × C)ᵒᵖ ⥤ Type w` is a triple `(left, right, elem)` with
`elem : S.obj (op (left, right))`. -/
@[ext]
structure AntiparallelGroth where
  /-- The first (covariant) component object in `C`. -/
  left : C
  /-- The second (contravariant) component object in `C`. -/
  right : C
  /-- The element of `S.obj (op (left, right))`. -/
  elem : S.obj (op (left, right))

namespace AntiparallelGroth

variable {S}

/-- A morphism in `AntiparallelGroth S` from `A` to `B` consists of `plus : A.left ⟶ B.left`
and `minus : B.right ⟶ A.right` satisfying
`S.map (𝟙 A.left ×ₘ minus).op A.elem = S.map (plus ×ₘ 𝟙 B.right).op B.elem`. -/
@[ext]
structure Hom (A B : AntiparallelGroth S) where
  /-- The covariant component `A.left ⟶ B.left`. -/
  plus : A.left ⟶ B.left
  /-- The contravariant component `B.right ⟶ A.right`. -/
  minus : B.right ⟶ A.right
  /-- The antiparallel Grothendieck compatibility equation. -/
  comm : S.map (𝟙 A.left ×ₘ minus).op A.elem = S.map (plus ×ₘ 𝟙 B.right).op B.elem

/-- Identity morphism in `AntiparallelGroth S`. -/
@[expose]
def id (A : AntiparallelGroth S) : Hom A A where
  plus := 𝟙 A.left
  minus := 𝟙 A.right
  comm := rfl

/-- Composition of morphisms in `AntiparallelGroth S`. -/
@[expose]
def comp {A B D : AntiparallelGroth S} (φ : Hom A B) (θ : Hom B D) : Hom A D where
  plus := φ.plus ≫ θ.plus
  minus := θ.minus ≫ φ.minus
  comm := by
    have h1 : ((𝟙 A.left ×ₘ (θ.minus ≫ φ.minus)).op :
        op (A.left, A.right) ⟶ op (A.left, D.right)) =
        (𝟙 A.left ×ₘ φ.minus).op ≫ (𝟙 A.left ×ₘ θ.minus).op := by
      rw [← op_comp]
      apply congrArg Quiver.Hom.op
      ext <;> simp
    have h2 : ((φ.plus ×ₘ 𝟙 B.right).op ≫ (𝟙 A.left ×ₘ θ.minus).op :
        op (B.left, B.right) ⟶ op (A.left, D.right)) =
        (𝟙 B.left ×ₘ θ.minus).op ≫ (φ.plus ×ₘ 𝟙 D.right).op := by
      rw [← op_comp, ← op_comp]
      apply congrArg Quiver.Hom.op
      ext <;> simp
    have h3 : ((θ.plus ×ₘ 𝟙 D.right).op ≫ (φ.plus ×ₘ 𝟙 D.right).op :
        op (D.left, D.right) ⟶ op (A.left, D.right)) =
        ((φ.plus ≫ θ.plus) ×ₘ 𝟙 D.right).op := by
      rw [← op_comp]
      apply congrArg Quiver.Hom.op
      ext <;> simp
    calc
      S.map (𝟙 A.left ×ₘ (θ.minus ≫ φ.minus)).op A.elem
        = S.map (𝟙 A.left ×ₘ θ.minus).op (S.map (𝟙 A.left ×ₘ φ.minus).op A.elem) := by
            rw [h1, S.map_comp]; rfl
      _ = S.map (𝟙 A.left ×ₘ θ.minus).op (S.map (φ.plus ×ₘ 𝟙 B.right).op B.elem) := by
            rw [φ.comm]
      _ = S.map ((φ.plus ×ₘ 𝟙 B.right).op ≫ (𝟙 A.left ×ₘ θ.minus).op) B.elem := by
            rw [S.map_comp]; rfl
      _ = S.map ((𝟙 B.left ×ₘ θ.minus).op ≫ (φ.plus ×ₘ 𝟙 D.right).op) B.elem := by
            rw [h2]
      _ = S.map (φ.plus ×ₘ 𝟙 D.right).op (S.map (𝟙 B.left ×ₘ θ.minus).op B.elem) := by
            rw [S.map_comp]; rfl
      _ = S.map (φ.plus ×ₘ 𝟙 D.right).op (S.map (θ.plus ×ₘ 𝟙 D.right).op D.elem) := by
            rw [θ.comm]
      _ = S.map ((θ.plus ×ₘ 𝟙 D.right).op ≫ (φ.plus ×ₘ 𝟙 D.right).op) D.elem := by
            rw [S.map_comp]; rfl
      _ = S.map ((φ.plus ≫ θ.plus) ×ₘ 𝟙 D.right).op D.elem := by
            rw [h3]

/-- Category structure on `AntiparallelGroth S`. -/
instance instCategory : Category.{v} (AntiparallelGroth S) where
  Hom := Hom
  id := id
  comp := comp
  id_comp _ := by ext <;> simp [id, comp]
  comp_id _ := by ext <;> simp [id, comp]
  assoc _ _ _ := by ext <;> simp [comp]

@[simp, grind =]
lemma id_plus (A : AntiparallelGroth S) : (𝟙 A : A ⟶ A).plus = 𝟙 A.left := rfl

@[simp, grind =]
lemma id_minus (A : AntiparallelGroth S) : (𝟙 A : A ⟶ A).minus = 𝟙 A.right := rfl

@[simp, grind =]
lemma comp_plus {A B D : AntiparallelGroth S} (φ : A ⟶ B) (θ : B ⟶ D) :
    (φ ≫ θ).plus = φ.plus ≫ θ.plus := rfl

@[simp, grind =]
lemma comp_minus {A B D : AntiparallelGroth S} (φ : A ⟶ B) (θ : B ⟶ D) :
    (φ ≫ θ).minus = θ.minus ≫ φ.minus := rfl

@[ext]
lemma hom_ext {A B : AntiparallelGroth S} {φ ψ : A ⟶ B}
    (h₁ : φ.plus = ψ.plus) (h₂ : φ.minus = ψ.minus) : φ = ψ :=
  Hom.ext h₁ h₂

lemma eqToHom_plus {A B : AntiparallelGroth S} (h : A = B) :
    (eqToHom h).plus = eqToHom (congrArg AntiparallelGroth.left h) := by
  subst h; rfl

lemma eqToHom_minus {A B : AntiparallelGroth S} (h : A = B) :
    (eqToHom h).minus = eqToHom (congrArg AntiparallelGroth.right h).symm := by
  subst h; rfl

private lemma eq_comp_eqToHom_of_heq {a₁ b₁ a₂ b₂ : C} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {p₁ : a₁ ⟶ b₁} {p₂ : a₂ ⟶ b₂} (hp : HEq p₁ p₂) :
    p₁ = eqToHom ha ≫ p₂ ≫ eqToHom hb.symm := by
  subst ha; subst hb
  cases eq_of_heq hp
  simp

/-- Extensionality for functors into `AntiparallelGroth S` via components. -/
lemma functor_ext_heq {D : Type u₁} [Category.{v₁} D] {F G : D ⥤ AntiparallelGroth S}
    (hobj : ∀ A, F.obj A = G.obj A)
    (hplus : ∀ {A B : D} (f : A ⟶ B), HEq (F.map f).plus (G.map f).plus)
    (hminus : ∀ {A B : D} (f : A ⟶ B), HEq (F.map f).minus (G.map f).minus) : F = G := by
  refine CategoryTheory.Functor.ext hobj (fun A B f ↦ ?_)
  apply AntiparallelGroth.hom_ext
  · rw [comp_plus, comp_plus, eqToHom_plus, eqToHom_plus]
    exact eq_comp_eqToHom_of_heq (congrArg AntiparallelGroth.left (hobj A))
      (congrArg AntiparallelGroth.left (hobj B)) (hplus f)
  · rw [comp_minus, comp_minus, eqToHom_minus, eqToHom_minus, Category.assoc]
    exact eq_comp_eqToHom_of_heq (congrArg AntiparallelGroth.right (hobj B))
      (congrArg AntiparallelGroth.right (hobj A)) (hminus f)

end AntiparallelGroth

end AntiparallelGroth

/-! ### `Chu C γ` as an antiparallel Grothendieck category and the global hom-product functor -/

namespace Chu

section ProdHom

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]

/-- The contravariant hom-product functor `Hom(- ⊗ -, γ) : (C × C)ᵒᵖ ⥤ Type v`. -/
@[expose, simps]
def prodHomFunctor (γ : C) : (C × C)ᵒᵖ ⥤ Type v where
  obj p := p.unop.1 ⊗ p.unop.2 ⟶ γ
  map {p q} f := TypeCat.ofHom fun h ↦ (f.unop.1 ⊗ₘ f.unop.2) ≫ h
  map_id p := by
    ext h
    simp
  map_comp f g := by
    ext h
    simp [MonoidalCategory.tensorHom_comp_tensorHom_assoc]

/-- The canonical functor `AntiparallelGroth (prodHomFunctor C γ) ⥤ Chu C γ`. -/
@[expose, simps!]
def antiparallelToChu (γ : C) : AntiparallelGroth (prodHomFunctor C γ) ⥤ Chu C γ where
  obj A := ⟨A.left, A.right, A.elem⟩
  map {A B} φ :=
    { plus := φ.plus
      minus := φ.minus
      comm := by
        have hc : (𝟙 A.left ⊗ₘ φ.minus) ≫ A.elem = (φ.plus ⊗ₘ 𝟙 B.right) ≫ B.elem := φ.comm
        simpa [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id] using hc }
  map_id _ := by apply Chu.hom_ext <;> rfl
  map_comp _ _ := by apply Chu.hom_ext <;> rfl

/-- The inverse canonical functor `Chu C γ ⥤ AntiparallelGroth (prodHomFunctor C γ)`. -/
@[expose, simps!]
def chuToAntiparallel (γ : C) : Chu C γ ⥤ AntiparallelGroth (prodHomFunctor C γ) where
  obj A := ⟨A.left, A.right, A.eval⟩
  map {A B} φ :=
    { plus := φ.plus
      minus := φ.minus
      comm := by
        change (𝟙 A.left ⊗ₘ φ.minus) ≫ A.eval = (φ.plus ⊗ₘ 𝟙 B.right) ≫ B.eval
        simpa [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id] using φ.comm }
  map_id _ := by apply AntiparallelGroth.hom_ext <;> rfl
  map_comp _ _ := by apply AntiparallelGroth.hom_ext <;> rfl

/-- Strict identity `antiparallelToChu C γ ⋙ chuToAntiparallel C γ = 𝟭 _`. -/
lemma antiparallelToChu_comp_chuToAntiparallel (γ : C) :
    antiparallelToChu C γ ⋙ chuToAntiparallel C γ = 𝟭 _ := by
  refine AntiparallelGroth.functor_ext_heq (fun A ↦ ?_) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
  cases A; rfl

/-- Strict identity `chuToAntiparallel C γ ⋙ antiparallelToChu C γ = 𝟭 _`. -/
lemma chuToAntiparallel_comp_antiparallelToChu (γ : C) :
    chuToAntiparallel C γ ⋙ antiparallelToChu C γ = 𝟭 _ := by
  refine Chu.functor_ext_heq (fun A ↦ ?_) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
  cases A; rfl

/-- Strict isomorphism in `Cat` identifying `Chu C γ` with the antiparallel Grothendieck
category `AntiparallelGroth (prodHomFunctor C γ)`. -/
@[expose]
noncomputable def antiparallelIsoChu (γ : C) :
    Cat.of (AntiparallelGroth (prodHomFunctor C γ)) ≅ Cat.of (Chu C γ) where
  hom := (antiparallelToChu C γ).toCatHom
  inv := (chuToAntiparallel C γ).toCatHom
  hom_inv_id := Cat.Hom.ext (antiparallelToChu_comp_chuToAntiparallel C γ)
  inv_hom_id := Cat.Hom.ext (chuToAntiparallel_comp_antiparallelToChu C γ)

/-- The global hom-product functor `Hom(- ⊗ -, -) : C ⥤ ((C × C)ᵒᵖ ⥤ Type v)` sending `γ` to
`prodHomFunctor C γ` and `f : γ ⟶ γ'` to postcomposition `h ↦ h ≫ f`. -/
@[expose, simps!]
def globalProdHomFunctor : C ⥤ ((C × C)ᵒᵖ ⥤ Type v) where
  obj γ := prodHomFunctor C γ
  map {γ γ'} f :=
    { app := fun p ↦ TypeCat.ofHom fun h ↦ h ≫ f
      naturality := fun p q u ↦ by
        ext (h : p.unop.1 ⊗ p.unop.2 ⟶ γ)
        change ((u.unop.1 ⊗ₘ u.unop.2) ≫ h) ≫ f = (u.unop.1 ⊗ₘ u.unop.2) ≫ h ≫ f
        rw [Category.assoc] }
  map_id γ := by
    ext p (h : p.unop.1 ⊗ p.unop.2 ⟶ γ)
    change h ≫ 𝟙 γ = h
    rw [Category.comp_id]
  map_comp {γ γ' γ''} f g := by
    ext p (h : p.unop.1 ⊗ p.unop.2 ⟶ γ)
    change h ≫ f ≫ g = (h ≫ f) ≫ g
    rw [Category.assoc]

/-- `globalProdHomFunctor C` is faithful. -/
instance faithful_globalProdHomFunctor : (globalProdHomFunctor C).Faithful where
  map_injective {γ γ'} f g hfg := by
    have happ := congrArg
      (fun k : ((prodHomFunctor C γ).obj (op (γ, 𝟙_ C)) ⟶
          (prodHomFunctor C γ').obj (op (γ, 𝟙_ C))) ↦
        (k : (γ ⊗ 𝟙_ C ⟶ γ) → (γ ⊗ 𝟙_ C ⟶ γ')) (fst γ (𝟙_ C)))
      (NatTrans.congr_app hfg (op (γ, 𝟙_ C)))
    dsimp [globalProdHomFunctor] at happ
    have hru : (ρ_ γ).hom = fst γ (𝟙_ C) := by
      rw [CartesianMonoidalCategory.fst_def]
      simp
    rw [← hru] at happ
    exact (cancel_epi (ρ_ γ).hom).mp happ

/-- If `prodHomFunctor C γ = prodHomFunctor C γ'`, then `γ ≅ γ'`. -/
@[expose]
noncomputable def isoOfProdHomFunctorEq {γ γ' : C}
    (h : prodHomFunctor C γ = prodHomFunctor C γ') : γ ≅ γ' := by
  let e : prodHomFunctor C γ ≅ prodHomFunctor C γ' := eqToIso h
  let fwd0 : (γ ⊗ 𝟙_ C ⟶ γ) → (γ ⊗ 𝟙_ C ⟶ γ') := e.hom.app (op (γ, 𝟙_ C))
  let bwd0 : (γ' ⊗ 𝟙_ C ⟶ γ') → (γ' ⊗ 𝟙_ C ⟶ γ) := e.inv.app (op (γ', 𝟙_ C))
  let fwd : γ ⟶ γ' := (ρ_ γ).inv ≫ fwd0 (ρ_ γ).hom
  let bwd : γ' ⟶ γ := (ρ_ γ').inv ≫ bwd0 (ρ_ γ').hom
  refine ⟨fwd, bwd, ?_, ?_⟩
  · have hnat := congrArg
      (fun k : ((prodHomFunctor C γ').obj (op (γ', 𝟙_ C)) ⟶
          (prodHomFunctor C γ).obj (op (γ, 𝟙_ C))) ↦
        (k : (γ' ⊗ 𝟙_ C ⟶ γ') → (γ ⊗ 𝟙_ C ⟶ γ)) (ρ_ γ').hom)
      (e.inv.naturality (Prod.mkHom fwd (𝟙 (𝟙_ C))).op)
    dsimp [prodHomFunctor] at hnat
    have hcomp : ((fwd ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ γ').hom : γ ⊗ 𝟙_ C ⟶ γ') = fwd0 (ρ_ γ).hom := by
      rw [MonoidalCategory.tensorHom_id, MonoidalCategory.rightUnitor_naturality]
      dsimp [fwd]
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    have hleft : (e.inv.app (op (γ, 𝟙_ C)) : (γ ⊗ 𝟙_ C ⟶ γ') → (γ ⊗ 𝟙_ C ⟶ γ))
        ((fwd ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ γ').hom) = (ρ_ γ).hom := by
      rw [hcomp]
      exact congrArg
        (fun k : ((prodHomFunctor C γ).obj (op (γ, 𝟙_ C)) ⟶
            (prodHomFunctor C γ).obj (op (γ, 𝟙_ C))) ↦
          (k : (γ ⊗ 𝟙_ C ⟶ γ) → (γ ⊗ 𝟙_ C ⟶ γ)) (ρ_ γ).hom)
        (NatTrans.congr_app e.hom_inv_id (op (γ, 𝟙_ C)))
    have hstep : (ρ_ γ).hom = (fwd ⊗ₘ 𝟙 (𝟙_ C)) ≫ bwd0 (ρ_ γ').hom := by
      rw [← hleft]
      exact hnat
    have hstep' : (ρ_ γ).hom = (ρ_ γ).hom ≫ fwd ≫ bwd := by
      calc
        (ρ_ γ).hom = (fwd ⊗ₘ 𝟙 (𝟙_ C)) ≫ bwd0 (ρ_ γ').hom := hstep
        _ = (fwd ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ γ').hom ≫ bwd := by
              dsimp [bwd]; rw [Iso.hom_inv_id_assoc]
        _ = ((fwd ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ γ').hom) ≫ bwd := by rw [Category.assoc]
        _ = ((ρ_ γ).hom ≫ fwd) ≫ bwd := by
              rw [MonoidalCategory.tensorHom_id, MonoidalCategory.rightUnitor_naturality]
        _ = (ρ_ γ).hom ≫ fwd ≫ bwd := by rw [Category.assoc]
    exact ((cancel_epi (ρ_ γ).hom).mp (by simpa using hstep')).symm
  · have hnat := congrArg
      (fun k : ((prodHomFunctor C γ).obj (op (γ, 𝟙_ C)) ⟶
          (prodHomFunctor C γ').obj (op (γ', 𝟙_ C))) ↦
        (k : (γ ⊗ 𝟙_ C ⟶ γ) → (γ' ⊗ 𝟙_ C ⟶ γ')) (ρ_ γ).hom)
      (e.hom.naturality (Prod.mkHom bwd (𝟙 (𝟙_ C))).op)
    dsimp [prodHomFunctor] at hnat
    have hcomp : ((bwd ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ γ).hom : γ' ⊗ 𝟙_ C ⟶ γ) = bwd0 (ρ_ γ').hom := by
      rw [MonoidalCategory.tensorHom_id, MonoidalCategory.rightUnitor_naturality]
      dsimp [bwd]
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    have hleft : (e.hom.app (op (γ', 𝟙_ C)) : (γ' ⊗ 𝟙_ C ⟶ γ) → (γ' ⊗ 𝟙_ C ⟶ γ'))
        ((bwd ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ γ).hom) = (ρ_ γ').hom := by
      rw [hcomp]
      exact congrArg
        (fun k : ((prodHomFunctor C γ').obj (op (γ', 𝟙_ C)) ⟶
            (prodHomFunctor C γ').obj (op (γ', 𝟙_ C))) ↦
          (k : (γ' ⊗ 𝟙_ C ⟶ γ') → (γ' ⊗ 𝟙_ C ⟶ γ')) (ρ_ γ').hom)
        (NatTrans.congr_app e.inv_hom_id (op (γ', 𝟙_ C)))
    have hstep : (ρ_ γ').hom = (bwd ⊗ₘ 𝟙 (𝟙_ C)) ≫ fwd0 (ρ_ γ).hom := by
      rw [← hleft]
      exact hnat
    have hstep' : (ρ_ γ').hom = (ρ_ γ').hom ≫ bwd ≫ fwd := by
      calc
        (ρ_ γ').hom = (bwd ⊗ₘ 𝟙 (𝟙_ C)) ≫ fwd0 (ρ_ γ).hom := hstep
        _ = (bwd ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ γ).hom ≫ fwd := by
              dsimp [fwd]; rw [Iso.hom_inv_id_assoc]
        _ = ((bwd ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ γ).hom) ≫ fwd := by rw [Category.assoc]
        _ = ((ρ_ γ').hom ≫ bwd) ≫ fwd := by
              rw [MonoidalCategory.tensorHom_id, MonoidalCategory.rightUnitor_naturality]
        _ = (ρ_ γ').hom ≫ bwd ≫ fwd := by rw [Category.assoc]
    exact ((cancel_epi (ρ_ γ').hom).mp (by simpa using hstep')).symm

/-- `globalProdHomFunctor C` is an embedding whenever equal hom-sets determine equal codomains
(for example, whenever `C` is skeletal, or whenever hom-types are tagged by codomain as in
set-theoretic category theory where `Hom(a, γ)` are pairwise disjoint for distinct `γ`). -/
theorem isEmbedding_globalProdHomFunctor_of_hom_inj
    (hcod : ∀ {γ γ' : C}, ((γ ⊗ 𝟙_ C) ⟶ γ) = ((γ ⊗ 𝟙_ C) ⟶ γ') → γ = γ') :
    Functor.IsEmbedding (globalProdHomFunctor C) where
  obj_injective := fun γ γ' h ↦ by
    have h' : prodHomFunctor C γ = prodHomFunctor C γ' := h
    exact hcod (congrFun (congrArg CategoryTheory.Functor.obj h') (op (γ, 𝟙_ C)))
  faithful := faithful_globalProdHomFunctor C

/-- In a skeletal category `C` with chosen finite products, `globalProdHomFunctor C` is an
embedding. -/
theorem isEmbedding_globalProdHomFunctor_of_skeletal (hs : Skeletal C) :
    Functor.IsEmbedding (globalProdHomFunctor C) where
  obj_injective := fun γ γ' h ↦ by
    have h' : prodHomFunctor C γ = prodHomFunctor C γ' := h
    exact hs ⟨isoOfProdHomFunctorEq C h'⟩
  faithful := faithful_globalProdHomFunctor C

end ProdHom

end Chu

end PaperLib.CategoryTheory
