module

public import PaperLib.CategoryTheory.Functor.PolynomialFunctor.Basic
public import PaperLib.Data.W.Basic
public import Mathlib.CategoryTheory.Extensive

import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone
import Mathlib.CategoryTheory.Limits.Shapes.StrictInitial
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.VanKampen
import Mathlib.CategoryTheory.NatTrans
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Sum.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum

/-!
# Polynomial Containers, Extensive Distributive Categories, Derivatives, and W-Types

This module develops the structural theory of unary polynomial containers (`UnaryContainer.{u} =
PaperLib.CategoryTheory.PolynomialFunctor.{u, u}` and general
`PaperLib.CategoryTheory.PolynomialFunctor.{u, v}`), Leinster extensive distributive categories,
McBride's one-hole zipper derivative with Leibniz sum/product/chain rules, and Martin-Löf
`W`-type initial algebra semantics.

## Main declarations

* `UnaryContainer`, `mkContainer`, `extObj`, `extFunctor`,
  `containerMorphismEquivNaturalTransYoneda`: same-universe unary containers extending
  `PolynomialFunctor.{u, u}`, heterogeneous container constructor, extensionality, and Yoneda
  full faithfulness into endofunctors on `Type`.
* `distribLeftComparison`, `initialProdComparison`, `IsDistributiveCategory`,
  `isDistributiveCategory_of_finitaryPreExtensive`, `types_isDistributiveCategory`,
  `hasStrictInitialObjects_of_isDistributiveCategory`: categorical distributivity, derivation from
  `FinitaryPreExtensive`, and strict initiality of distributive categories.
* `containerProdDistribCoprodIso`, `containerProdInitIso`, `containerInitProdIso`,
  `evalObjCoprodEquiv`, `containerCoprodDisjoint_isPullback`, `containerCoprod_isUniversal`,
  `container_isDistributiveCategory`: explicit distributivity, disjointness, and universality for
  `PolynomialFunctor` coproducts.
* `containerSigma`, `containerSigmaHomEquiv`, `evalObjSigmaEquiv`, `containerComp`,
  `evalObjCompEquiv`, `containerCompMap`, `containerCompLeftUnitIso`,
  `containerCompRightUnitIso`, `containerCompAssocIso`: indexed dependent coproducts and
  composition of unary containers.
* `containerDeriv`, `containerDerivConstIso`, `containerDerivYonIso`,
  `containerDerivCoprodIso`, `containerDerivProdIso`, `containerDerivCompIso`,
  `containerSumProdComp_closed_derivative`: one-hole zipper derivative, constant/identity/sum/
  product/chain Leibniz laws, and master closure theorem.
* `ContainerWType`, `containerWTypeLambekEquiv`, `containerWTypeMap`, `containerWTypeFold`:
  `W`-type semantics, Lambek initial-algebra equivalence, functoriality via `WType.map`, and
  structural catamorphism uniqueness.
* `maybeContainer`, `listContainer`, `binaryTreeContainer`, `derivMaybeContainerIso`,
  `derivYonProdYonIso`, `derivBinaryTreeIso`, `Diamond5`, `not_isDistributiveCategory_diamond5`,
  `not_isDistributiveCategory_of_zero_nontrivial`: concrete positive and negative witnesses.
-/

public section

universe u v w u₁ v₁ u₂ v₂ u₃ v₃ w'

namespace PaperLib.Data.ContainerLeviKostka

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open PaperLib.CategoryTheory PaperLib.CategoryTheory.PolynomialFunctor

/-! ### 1. Polynomial Containers (`UnaryContainer`) and Yoneda Full Faithfulness -/

/-- Same-universe unary polynomial containers (`S ◁ P`), reusing the canonical `PaperLib`
polynomial functor carrier `PaperLib.CategoryTheory.PolynomialFunctor.{u, u}`. -/
abbrev UnaryContainer := PaperLib.CategoryTheory.PolynomialFunctor.{u, u}

/-- Construct a unary container from a shape type `S` and position family `P : S → Type v`. -/
@[expose] def mkContainer (S : Type u) (P : S → Type v) : PolynomialFunctor.{u, v} := ⟨S, P⟩

@[simp] lemma mkContainer_pos (S : Type u) (P : S → Type v) : (mkContainer S P).pos = S := rfl

@[simp] lemma mkContainer_dir (S : Type u) (P : S → Type v) (s : S) :
    (mkContainer S P).dir s = P s := rfl

@[simp] lemma evalObj_mkContainer (S : Type u) (P : S → Type v) (X : Type w) :
    (mkContainer S P).evalObj X = ((s : S) × (P s → X)) := rfl

/-- Pointwise extensionality for elements of `P.evalObj X = (s : P.pos) × (P.dir s → X)`. -/
theorem extObj {P : PolynomialFunctor.{u, v}} {X : Type w} {x y : P.evalObj X}
    (hpos : x.1 = y.1)
    (hdir : ∀ d : P.dir y.1, x.2 (cast (congrArg P.dir hpos.symm) d) = y.2 d) :
    x = y := by
  obtain ⟨sx, fx⟩ := x; obtain ⟨sy, fy⟩ := y
  dsimp only at hpos hdir; subst hpos; congr 1; exact funext hdir

/-- Extensionality for container morphisms via equality of their evaluation natural
transformations on `Type w`. -/
theorem extFunctor {P Q : PolynomialFunctor.{u, v}} {φ ψ : P ⟶ Q}
    (h : ∀ (X : Type w) (x : P.evalObj X),
      ((evalFunctor.{u, v, w}).map φ).app X x = ((evalFunctor.{u, v, w}).map ψ).app X x) :
    φ = ψ := by
  refine (evalFunctor.{u, v, w}).map_injective ?_
  exact NatTrans.ext (funext fun X ↦ by ext x; exact h X x)

/-- Full and faithful Yoneda equivalence between container morphisms `P ⟶ Q` and natural
transformations between their evaluation endofunctors on `Type (max v w)`. -/
@[expose]
def containerMorphismEquivNaturalTransYoneda (P Q : PolynomialFunctor.{u, v}) :
    (P ⟶ Q) ≃
      ((evalFunctor.{u, v, max v w}).obj P ⟶ (evalFunctor.{u, v, max v w}).obj Q) :=
  (evalFunctorFullyFaithfulMax.{u, v, w}).homEquiv

lemma containerMorphismEquivNaturalTransYoneda_def (P Q : PolynomialFunctor.{u, v}) :
    containerMorphismEquivNaturalTransYoneda.{u, v, w} P Q =
      (evalFunctorFullyFaithfulMax.{u, v, w}).homEquiv := rfl

@[simp] lemma containerMorphismEquivNaturalTransYoneda_apply
    (P Q : PolynomialFunctor.{u, v}) (φ : P ⟶ Q) :
    containerMorphismEquivNaturalTransYoneda.{u, v, w} P Q φ =
      (evalFunctor.{u, v, max v w}).map φ :=
  (evalFunctorFullyFaithfulMax.{u, v, w}).homEquiv_apply φ

lemma containerMorphismEquivNaturalTransYoneda_apply_app
    (P Q : PolynomialFunctor.{u, v}) (φ : P ⟶ Q) (X : Type (max v w)) (x : P.evalObj X) :
    (containerMorphismEquivNaturalTransYoneda.{u, v, w} P Q φ).app X x =
      ⟨φ.onPos x.1, fun d ↦ x.2 (φ.onDir x.1 d)⟩ := rfl

lemma containerMorphismEquivNaturalTransYoneda_symm_def
    (P Q : PolynomialFunctor.{u, v})
    (α : (evalFunctor.{u, v, max v w}).obj P ⟶ (evalFunctor.{u, v, max v w}).obj Q) :
    (containerMorphismEquivNaturalTransYoneda.{u, v, w} P Q).symm α =
      evalFunctorPreimage.{u, v, w} α :=
  (evalFunctorFullyFaithfulMax.{u, v, w}).homEquiv_symm_apply α

@[simp] lemma containerMorphismEquivNaturalTransYoneda_symm_onPos
    (P Q : PolynomialFunctor.{u, v})
    (α : (evalFunctor.{u, v, max v w}).obj P ⟶ (evalFunctor.{u, v, max v w}).obj Q)
    (c : P.pos) :
    ((containerMorphismEquivNaturalTransYoneda.{u, v, w} P Q).symm α).onPos c =
      (α.app PUnit.{(max v w) + 1} ⟨c, fun _ ↦ PUnit.unit⟩).1 := rfl

@[simp] lemma containerMorphismEquivNaturalTransYoneda_symm_onDir
    (P Q : PolynomialFunctor.{u, v})
    (α : (evalFunctor.{u, v, max v w}).obj P ⟶ (evalFunctor.{u, v, max v w}).obj Q)
    (c : P.pos)
    (d : Q.dir (((containerMorphismEquivNaturalTransYoneda.{u, v, w} P Q).symm α).onPos c)) :
    ((containerMorphismEquivNaturalTransYoneda.{u, v, w} P Q).symm α).onDir c d =
      ((α.app (ULift.{w} (P.dir c)) ⟨c, ULift.up⟩).2
        (cast (congrArg Q.dir (evalFunctorPreimage_pos_eq α c).symm) d)).down := rfl

/-- Naturality equation for the Yoneda natural transformation induced by a container morphism. -/
theorem containerMorphismEquivNaturalTransYoneda_naturality
    {P Q : PolynomialFunctor.{u, v}} (φ : P ⟶ Q) {X Y : Type (max v w)}
    (f : X ⟶ Y) (x : P.evalObj X) :
    ((containerMorphismEquivNaturalTransYoneda.{u, v, w} P Q φ).app Y)
        ((eval P).map f x) =
      (eval Q).map f
        (((containerMorphismEquivNaturalTransYoneda.{u, v, w} P Q φ).app X) x) :=
  types_congr_hom ((containerMorphismEquivNaturalTransYoneda.{u, v, w} P Q φ).naturality f) x

/-! ### 2. Leinster Extensive Distributive Categories -/

/-- Canonical left distributivity comparison morphism `(X ⨯ Y) ⨿ (X ⨯ Z) ⟶ X ⨯ (Y ⨿ Z)`. -/
noncomputable def distribLeftComparison {C : Type u} [Category.{v} C]
    [HasBinaryProducts C] [HasBinaryCoproducts C] (X Y Z : C) :
    (X ⨯ Y) ⨿ (X ⨯ Z) ⟶ X ⨯ (Y ⨿ Z) :=
  Limits.coprod.desc
    (Limits.prod.map (𝟙 X) Limits.coprod.inl)
    (Limits.prod.map (𝟙 X) Limits.coprod.inr)

/-- Canonical right distributivity comparison morphism `(X ⨯ Z) ⨿ (Y ⨯ Z) ⟶ (X ⨿ Y) ⨯ Z`. -/
noncomputable def distribRightComparison {C : Type u} [Category.{v} C]
    [HasBinaryProducts C] [HasBinaryCoproducts C] (X Y Z : C) :
    (X ⨯ Z) ⨿ (Y ⨯ Z) ⟶ (X ⨿ Y) ⨯ Z :=
  Limits.coprod.desc
    (Limits.prod.map Limits.coprod.inl (𝟙 Z))
    (Limits.prod.map Limits.coprod.inr (𝟙 Z))

/-- Canonical comparison morphism `⊥_ C ⟶ X ⨯ ⊥_ C` witnessing left annihilation of the initial
object. -/
noncomputable def initialProdComparison {C : Type u} [Category.{v} C]
    [HasBinaryProducts C] [HasInitial C] (X : C) : ⊥_ C ⟶ X ⨯ ⊥_ C :=
  Limits.initial.to (X ⨯ ⊥_ C)

/-- Canonical comparison morphism `⊥_ C ⟶ ⊥_ C ⨯ X` witnessing right annihilation of the initial
object. -/
noncomputable def prodInitialComparison {C : Type u} [Category.{v} C]
    [HasBinaryProducts C] [HasInitial C] (X : C) : ⊥_ C ⟶ (⊥_ C) ⨯ X :=
  Limits.initial.to ((⊥_ C) ⨯ X)

/-- `distribLeftComparison` agrees with Mathlib's `Limits.coprodComparison`. -/
lemma distribLeftComparison_eq_coprodComparison {C : Type u} [Category.{v} C]
    [HasBinaryProducts C] [HasBinaryCoproducts C] (X Y Z : C) :
    distribLeftComparison X Y Z = Limits.coprodComparison (Limits.prod.functor.obj X) Y Z := by
  apply Limits.coprod.hom_ext <;> simp [distribLeftComparison, Limits.coprodComparison]

/-- A category with finite products and finite coproducts is distributive if the canonical left
distributivity map `(X ⨯ Y) ⨿ (X ⨯ Z) ⟶ X ⨯ (Y ⨿ Z)` and `⊥_ C ⟶ X ⨯ ⊥_ C` are isomorphisms for
all objects `X, Y, Z`. -/
class IsDistributiveCategory (C : Type u) [Category.{v} C]
    [HasFiniteProducts C] [HasFiniteCoproducts C] : Prop where
  isIso_distribLeftComparison : ∀ (X Y Z : C), IsIso (distribLeftComparison X Y Z)
  isIso_initialProdComparison : ∀ (X : C), IsIso (initialProdComparison X)

section DistributiveAPI

variable (C : Type u) [Category.{v} C] [HasFiniteProducts C] [HasFiniteCoproducts C]
  [IsDistributiveCategory C]

/-- The canonical left distributivity isomorphism `(X ⨯ Y) ⨿ (X ⨯ Z) ≅ X ⨯ (Y ⨿ Z)`. -/
noncomputable def distribLeftIso (X Y Z : C) : (X ⨯ Y) ⨿ (X ⨯ Z) ≅ X ⨯ (Y ⨿ Z) :=
  have := IsDistributiveCategory.isIso_distribLeftComparison X Y Z
  asIso (distribLeftComparison X Y Z)

/-- The canonical left annihilation isomorphism `⊥_ C ≅ X ⨯ ⊥_ C`. -/
noncomputable def initialProdIso (X : C) : ⊥_ C ≅ X ⨯ ⊥_ C :=
  have := IsDistributiveCategory.isIso_initialProdComparison X
  asIso (initialProdComparison X)

/-- Right distributivity holds in any distributive category via product braiding. -/
theorem isIso_distribRightComparison (X Y Z : C) : IsIso (distribRightComparison X Y Z) := by
  have := IsDistributiveCategory.isIso_distribLeftComparison Z X Y
  have hfac : distribRightComparison X Y Z =
      (Limits.coprod.map (Limits.prod.braiding X Z).hom (Limits.prod.braiding Y Z).hom) ≫
        distribLeftComparison Z X Y ≫ (Limits.prod.braiding Z (X ⨿ Y)).hom := by
    apply Limits.coprod.hom_ext <;> apply Limits.prod.hom_ext <;>
      simp [distribRightComparison, distribLeftComparison]
  rw [hfac]; infer_instance

/-- The canonical right distributivity isomorphism `(X ⨯ Z) ⨿ (Y ⨯ Z) ≅ (X ⨿ Y) ⨯ Z`. -/
noncomputable def distribRightIso (X Y Z : C) : (X ⨯ Z) ⨿ (Y ⨯ Z) ≅ (X ⨿ Y) ⨯ Z :=
  have := isIso_distribRightComparison C X Y Z
  asIso (distribRightComparison X Y Z)

/-- Right initial annihilation holds in any distributive category. -/
theorem isIso_prodInitialComparison (X : C) : IsIso (prodInitialComparison X) := by
  have := IsDistributiveCategory.isIso_initialProdComparison X
  have hfac : prodInitialComparison X =
      initialProdComparison X ≫ (Limits.prod.braiding X (⊥_ C)).hom := by
    apply Limits.initial.hom_ext
  rw [hfac]; infer_instance

/-- Every distributive category has strict initial objects. -/
theorem hasStrictInitialObjects_of_isDistributiveCategory : HasStrictInitialObjects C := by
  refine hasStrictInitialObjects_of_initial_is_strict fun A f ↦ ?_
  have := IsDistributiveCategory.isIso_initialProdComparison A
  let k : A ⟶ ⊥_ C := Limits.prod.lift (𝟙 A) f ≫ inv (initialProdComparison A)
  have hfst : initialProdComparison A ≫ Limits.prod.fst = Limits.initial.to A := by
    apply Limits.initial.hom_ext
  have hinv : inv (initialProdComparison A) ≫ Limits.initial.to A = Limits.prod.fst := by
    rw [← hfst, IsIso.inv_hom_id_assoc]
  have hkg : k ≫ Limits.initial.to A = 𝟙 A := by
    dsimp [k]; rw [Category.assoc, hinv, Limits.prod.lift_fst]
  have hgf : Limits.initial.to A ≫ f = 𝟙 (⊥_ C) := by apply Limits.initial.hom_ext
  have hfk : f = k := by rw [← Category.id_comp f, ← hkg, Category.assoc, hgf, Category.comp_id]
  exact ⟨⟨Limits.initial.to A, by rw [hfk, hkg], hgf⟩⟩

end DistributiveAPI

private lemma isPullback_prodMap_id_snd {C : Type u} [Category.{v} C]
    [HasBinaryProducts C] (X : C) {A B : C} (g : A ⟶ B) :
    IsPullback (Limits.prod.map (𝟙 X) g) Limits.prod.snd Limits.prod.snd g where
  w := by simp
  isLimit' := ⟨PullbackCone.IsLimit.mk (by simp)
    (fun s ↦ Limits.prod.lift (s.fst ≫ Limits.prod.fst) s.snd)
    (fun s ↦ by apply Limits.prod.hom_ext <;> simp [s.condition.symm])
    (fun _ ↦ by simp)
    (fun s m h₁ h₂ ↦ by
      apply Limits.prod.hom_ext
      · simpa using congr($h₁ ≫ Limits.prod.fst)
      · simpa using h₂)⟩

/-- Every finitary pre-extensive category with finite products and coproducts is distributive. -/
theorem isDistributiveCategory_of_finitaryPreExtensive {C : Type u} [Category.{v} C]
    [HasFiniteProducts C] [HasFiniteCoproducts C] [FinitaryPreExtensive C] :
    IsDistributiveCategory C where
  isIso_distribLeftComparison X Y Z := by
    let c : BinaryCofan Y Z := BinaryCofan.mk Limits.coprod.inl Limits.coprod.inr
    have hu : IsUniversalColimit c :=
      FinitaryPreExtensive.universal' c (Limits.coprodIsCoprod Y Z)
    let c' : BinaryCofan (X ⨯ Y) (X ⨯ Z) :=
      BinaryCofan.mk (Limits.prod.map (𝟙 X) Limits.coprod.inl)
        (Limits.prod.map (𝟙 X) Limits.coprod.inr)
    let α : pair (X ⨯ Y) (X ⨯ Z) ⟶ pair Y Z :=
      Limits.mapPair Limits.prod.snd Limits.prod.snd
    let f : X ⨯ (Y ⨿ Z) ⟶ Y ⨿ Z := Limits.prod.snd
    have hcomm : α ≫ c.ι = c'.ι ≫ (Functor.const (Discrete WalkingPair)).map f := by
      ext ⟨⟨⟩⟩ <;> simp [c, c', α, f]
    have hpb : ∀ j : Discrete WalkingPair,
        IsPullback (c'.ι.app j) (α.app j) f (c.ι.app j) := by
      rintro ⟨⟨⟩⟩
      · simpa [c, c', α, f] using isPullback_prodMap_id_snd X (Limits.coprod.inl : Y ⟶ Y ⨿ Z)
      · simpa [c, c', α, f] using isPullback_prodMap_id_snd X (Limits.coprod.inr : Z ⟶ Y ⨿ Z)
    obtain ⟨hc'⟩ := hu c' α f hcomm (.of_discrete α) hpb
    let e : (X ⨯ Y) ⨿ (X ⨯ Z) ≅ X ⨯ (Y ⨿ Z) :=
      (Limits.coprodIsCoprod (X ⨯ Y) (X ⨯ Z)).coconePointUniqueUpToIso hc'
    have he : e.hom = distribLeftComparison X Y Z := by
      apply Limits.coprod.hom_ext
      · have h1 := (Limits.coprodIsCoprod (X ⨯ Y) (X ⨯ Z)).comp_coconePointUniqueUpToIso_hom
          hc' ⟨WalkingPair.left⟩
        simpa [e, c', distribLeftComparison] using h1
      · have h2 := (Limits.coprodIsCoprod (X ⨯ Y) (X ⨯ Z)).comp_coconePointUniqueUpToIso_hom
          hc' ⟨WalkingPair.right⟩
        simpa [e, c', distribLeftComparison] using h2
    rw [← he]; infer_instance
  isIso_initialProdComparison X := by
    have : HasStrictInitialObjects C := hasStrictInitialObjects_of_finitaryPreExtensive
    dsimp [initialProdComparison]
    rw [← Limits.mulInitial_inv X]; infer_instance

/-- The category `Type u` is distributive. -/
theorem types_isDistributiveCategory : IsDistributiveCategory (Type u) :=
  isDistributiveCategory_of_finitaryPreExtensive

/-! ### 3. Explicit Distributivity, Pullbacks, Disjointness, and Universality -/

/-- Explicit distributivity isomorphism `P ⨯ (Q ⨿ R) ≅ (P ⨯ Q) ⨿ (P ⨯ R)`. -/
@[expose] def containerProdDistribCoprodIso (P Q R : PolynomialFunctor.{u, v}) :
    P.prod (Q.coprod R) ≅ (P.prod Q).coprod (P.prod R) :=
  isoMk (Equiv.prodSumDistrib P.pos Q.pos R.pos) fun c ↦ by
    rcases c with ⟨p, q | r⟩ <;> exact Equiv.refl _

@[simp] lemma containerProdDistribCoprodIso_hom_onPos_inl (P Q R : PolynomialFunctor.{u, v})
    (p : P.pos) (q : Q.pos) :
    (containerProdDistribCoprodIso P Q R).hom.onPos (p, Sum.inl q) = Sum.inl (p, q) := rfl

@[simp] lemma containerProdDistribCoprodIso_hom_onPos_inr (P Q R : PolynomialFunctor.{u, v})
    (p : P.pos) (r : R.pos) :
    (containerProdDistribCoprodIso P Q R).hom.onPos (p, Sum.inr r) = Sum.inr (p, r) := rfl

@[simp] lemma containerProdDistribCoprodIso_inv_onPos_inl (P Q R : PolynomialFunctor.{u, v})
    (p : P.pos) (q : Q.pos) :
    (containerProdDistribCoprodIso P Q R).inv.onPos (Sum.inl (p, q)) = (p, Sum.inl q) := rfl

@[simp] lemma containerProdDistribCoprodIso_inv_onPos_inr (P Q R : PolynomialFunctor.{u, v})
    (p : P.pos) (r : R.pos) :
    (containerProdDistribCoprodIso P Q R).inv.onPos (Sum.inr (p, r)) = (p, Sum.inr r) := rfl

/-- Explicit right annihilation isomorphism `P ⨯ 0 ≅ 0`. -/
@[expose] def containerProdInitIso (P : PolynomialFunctor.{u, v}) :
    P.prod init.{u, v} ≅ init.{u, v} :=
  isoMk (Equiv.prodPEmpty P.pos) fun ⟨_, e⟩ ↦ e.elim

/-- Explicit left annihilation isomorphism `0 ⨯ P ≅ 0`. -/
@[expose] def containerInitProdIso (P : PolynomialFunctor.{u, v}) :
    init.{u, v}.prod P ≅ init.{u, v} :=
  isoMk (Equiv.pemptyProd P.pos) fun ⟨e, _⟩ ↦ e.elim

/-- Canonical evaluation equivalence `(P ⨿ Q).evalObj X ≃ P.evalObj X ⊕ Q.evalObj X`. -/
abbrev evalObjCoprodEquiv (P Q : PolynomialFunctor.{u, v}) (X : Type w) :
    (P.coprod Q).evalObj X ≃ P.evalObj X ⊕ Q.evalObj X :=
  PaperLib.CategoryTheory.PolynomialFunctor.evalObjCoprodEquiv P Q X

/-- Evaluation-level distributivity equivalence. -/
@[expose] def evalObjProdDistribCoprodEquiv (P Q R : PolynomialFunctor.{u, v}) (X : Type w) :
    (P.prod (Q.coprod R)).evalObj X ≃ (P.prod Q).evalObj X ⊕ (P.prod R).evalObj X :=
  ((evalObjProdEquiv P (Q.coprod R) X).trans
    ((Equiv.refl _).prodCongr (evalObjCoprodEquiv Q R X))).trans
      ((Equiv.prodSumDistrib _ _ _).trans
        (Equiv.sumCongr (evalObjProdEquiv P Q X).symm (evalObjProdEquiv P R X).symm))

/-- Disjointness and exhaustive partition of `(P.coprod Q).evalObj X`. -/
theorem evalObjCoprod_disjoint (P Q : PolynomialFunctor.{u, v}) (X : Type w) :
    (∀ (p : P.pos) (f : P.dir p → X) (q : Q.pos) (g : Q.dir q → X),
      (⟨Sum.inl p, f⟩ : (P.coprod Q).evalObj X) ≠ ⟨Sum.inr q, g⟩) ∧
    (∀ z : (P.coprod Q).evalObj X,
      (∃ x : P.evalObj X, (evalObjCoprodEquiv P Q X).symm (Sum.inl x) = z) ∨
      (∃ y : Q.evalObj X, (evalObjCoprodEquiv P Q X).symm (Sum.inr y) = z)) := by
  refine ⟨fun p f q g h ↦ ?_, fun z ↦ ?_⟩
  · have h' : (Sum.inl p : P.pos ⊕ Q.pos) = Sum.inr q := congrArg Sigma.fst h
    cases h'
  · rcases z with ⟨p | q, f⟩
    · exact Or.inl ⟨⟨p, f⟩, rfl⟩
    · exact Or.inr ⟨⟨q, f⟩, rfl⟩

private lemma sigma_snd_cast {α : Type u₁} {β : α → Type u₂} {γ : Type u₃}
    {a₁ a₂ : α} {f₁ : β a₁ → γ} {f₂ : β a₂ → γ}
    (h : (⟨a₁, f₁⟩ : (a : α) × (β a → γ)) = ⟨a₂, f₂⟩) (ha : a₁ = a₂) (d : β a₂) :
    f₁ (cast (congrArg β ha.symm) d) = f₂ d := by
  cases ha; cases h; rfl

/-- Left coproduct injection `coprodInl P Q` is a monomorphism. -/
theorem containerCoprodInl_mono (P Q : PolynomialFunctor.{u, v}) : Mono (coprodInl P Q) where
  right_cancellation {R} f g h := extFunctor.{u, v, max u v} fun X ⟨r, k⟩ ↦ by
    have he := congrArg
      (fun ξ : R ⟶ P.coprod Q ↦ ((evalFunctor.{u, v, max u v}).map ξ).app X ⟨r, k⟩) h
    rw [(evalFunctor.{u, v, max u v}).map_comp, (evalFunctor.{u, v, max u v}).map_comp] at he
    have hpos : f.onPos r = g.onPos r := Sum.inl_injective (congrArg Sigma.fst he)
    exact extObj hpos fun d ↦ sigma_snd_cast he (congrArg Sum.inl hpos) d

/-- Right coproduct injection `coprodInr P Q` is a monomorphism. -/
theorem containerCoprodInr_mono (P Q : PolynomialFunctor.{u, v}) : Mono (coprodInr P Q) where
  right_cancellation {R} f g h := extFunctor.{u, v, max u v} fun X ⟨r, k⟩ ↦ by
    have he := congrArg
      (fun ξ : R ⟶ P.coprod Q ↦ ((evalFunctor.{u, v, max u v}).map ξ).app X ⟨r, k⟩) h
    rw [(evalFunctor.{u, v, max u v}).map_comp, (evalFunctor.{u, v, max u v}).map_comp] at he
    have hpos : f.onPos r = g.onPos r := Sum.inr_injective (congrArg Sigma.fst he)
    exact extObj hpos fun d ↦ sigma_snd_cast he (congrArg Sum.inr hpos) d

/-- Binary coproducts in `PolynomialFunctor.{u, v}` are disjoint: the pullback of `coprodInl P Q`
and `coprodInr P Q` is `init`. -/
theorem containerCoprodDisjoint_isPullback (P Q : PolynomialFunctor.{u, v}) :
    IsPullback (fromInit P) (fromInit Q) (coprodInl P Q) (coprodInr P Q) where
  w := hom_ext' (fun c ↦ c.elim) fun c ↦ c.elim
  isLimit' := ⟨PullbackCone.isLimitAux' _ fun s ↦ by
    have he : IsEmpty s.pt.pos := ⟨fun c ↦ by
      have h := congrArg (fun η : s.pt ⟶ P.coprod Q ↦ η.onPos c) s.condition
      rw [comp_onPos, comp_onPos, coprodInl_onPos, coprodInr_onPos] at h
      cases h⟩
    exact ⟨⟨fun c ↦ he.elim c, fun c ↦ he.elim c⟩,
      hom_ext' (fun c ↦ he.elim c) fun c ↦ he.elim c,
      hom_ext' (fun c ↦ he.elim c) fun c ↦ he.elim c,
      fun {_} _ _ ↦ hom_ext' (fun c ↦ he.elim c) fun c ↦ he.elim c⟩⟩

private lemma comp_hom_ext {P Q R : PolynomialFunctor.{u, v}}
    {φ : P ⟶ Q} {ψ : Q ⟶ R} {η : P ⟶ R}
    (hPos : ∀ c : P.pos, ψ.onPos (φ.onPos c) = η.onPos c)
    (hDir : ∀ (c : P.pos) (d : R.dir (η.onPos c)),
      φ.onDir c (ψ.onDir (φ.onPos c) (cast (congrArg R.dir (hPos c).symm) d)) = η.onDir c d) :
    φ ≫ ψ = η := by
  refine extFunctor.{u, v, max u v} fun X ⟨c, g⟩ ↦ ?_
  rw [(evalFunctor.{u, v, max u v}).map_comp, NatTrans.comp_app]
  erw [types_comp_apply]
  exact extObj (hPos c) fun d ↦ congrArg g (hDir c d)

private lemma comp_eq_comp_onDir {P A B R : PolynomialFunctor.{u, v}}
    {φ₁ : P ⟶ A} {φ₂ : A ⟶ R} {ψ₁ : P ⟶ B} {ψ₂ : B ⟶ R}
    (h : φ₁ ≫ φ₂ = ψ₁ ≫ ψ₂) (c : P.pos)
    (hpos : φ₂.onPos (φ₁.onPos c) = ψ₂.onPos (ψ₁.onPos c))
    (d : R.dir (ψ₂.onPos (ψ₁.onPos c))) :
    φ₁.onDir c (φ₂.onDir (φ₁.onPos c) (cast (congrArg R.dir hpos.symm) d)) =
      ψ₁.onDir c (ψ₂.onDir (ψ₁.onPos c) d) := by
  have he := congrArg
    (fun ξ : P ⟶ R ↦ ((evalFunctor.{u, v, max u v}).map ξ).app (ULift.{max u v} (P.dir c))
      ⟨c, ULift.up⟩) h
  rw [(evalFunctor.{u, v, max u v}).map_comp, (evalFunctor.{u, v, max u v}).map_comp] at he
  exact congrArg ULift.down (sigma_snd_cast he hpos d)

private lemma cast_inl_dir {P Q : PolynomialFunctor.{u, v}} {b₁ : (P.coprod Q).pos} {p₂ p₃ : P.pos}
    (h1 : b₁ = Sum.inl p₂) (h2 : b₁ = Sum.inl p₃) (hp : p₂ = p₃) (d : P.dir p₃) :
    cast (congrArg (P.coprod Q).dir h1.symm) (cast (congrArg P.dir hp.symm) d) =
      cast (congrArg (P.coprod Q).dir h2.symm) d := by
  cases hp; rfl

private lemma cast_inr_dir {P Q : PolynomialFunctor.{u, v}} {b₁ : (P.coprod Q).pos} {q₂ q₃ : Q.pos}
    (h1 : b₁ = Sum.inr q₂) (h2 : b₁ = Sum.inr q₃) (hq : q₂ = q₃) (d : Q.dir q₃) :
    cast (congrArg (P.coprod Q).dir h1.symm) (cast (congrArg Q.dir hq.symm) d) =
      cast (congrArg (P.coprod Q).dir h2.symm) d := by
  cases hq; rfl

/-- Explicit left fiber pullback `f⁻¹(P)` of a container `R` along `f : R ⟶ P.coprod Q`. -/
@[expose] def containerCoprodPullbackInl {P Q R : PolynomialFunctor.{u, v}}
    (f : R ⟶ P.coprod Q) : PolynomialFunctor.{u, v} where
  pos := { r : R.pos // ∃ p : P.pos, f.onPos r = Sum.inl p }
  dir r := R.dir r.1

/-- First pullback projection `f⁻¹(P) ⟶ R`. -/
@[expose] def containerCoprodPullbackInlFst {P Q R : PolynomialFunctor.{u, v}}
    (f : R ⟶ P.coprod Q) : containerCoprodPullbackInl f ⟶ R where
  onPos r := r.1
  onDir _ d := d

private noncomputable def choosePosInl {P Q R : PolynomialFunctor.{u, v}} (f : R ⟶ P.coprod Q)
    (r : (containerCoprodPullbackInl f).pos) : { p : P.pos // f.onPos r.1 = Sum.inl p } :=
  Classical.indefiniteDescription _ r.2

/-- Second pullback projection `f⁻¹(P) ⟶ P`. -/
noncomputable def containerCoprodPullbackInlSnd {P Q R : PolynomialFunctor.{u, v}}
    (f : R ⟶ P.coprod Q) : containerCoprodPullbackInl f ⟶ P where
  onPos r := (choosePosInl f r).1
  onDir r d := f.onDir r.1 (cast (congrArg (P.coprod Q).dir (choosePosInl f r).2.symm) d)

/-- Pullback witness for the left fiber along `coprodInl P Q`. -/
theorem containerCoprodPullbackInl_isPullback {P Q R : PolynomialFunctor.{u, v}}
    (f : R ⟶ P.coprod Q) :
    IsPullback (containerCoprodPullbackInlFst f) (containerCoprodPullbackInlSnd f)
      f (coprodInl P Q) := by
  have hcomm : containerCoprodPullbackInlFst f ≫ f =
      containerCoprodPullbackInlSnd f ≫ coprodInl P Q :=
    comp_hom_ext (fun r ↦ (choosePosInl f r).2) fun _ _ ↦ rfl
  refine ⟨⟨hcomm⟩, ⟨PullbackCone.IsLimit.mk hcomm
    (fun s ↦ ⟨fun t ↦ ⟨s.fst.onPos t, s.snd.onPos t, by
      simpa [comp_onPos, coprodInl_onPos] using congrArg (fun η ↦ η.onPos t) s.condition⟩,
      fun t d ↦ s.fst.onDir t d⟩)
    (fun _ ↦ comp_hom_ext (fun _ ↦ rfl) fun _ _ ↦ rfl)
    (fun s ↦ by
      have hcond (t) : f.onPos (s.fst.onPos t) = Sum.inl (s.snd.onPos t) := by
        simpa [comp_onPos, coprodInl_onPos] using congrArg (fun η ↦ η.onPos t) s.condition
      refine comp_hom_ext
        (fun t ↦ Sum.inl_injective
          ((choosePosInl f ⟨s.fst.onPos t, s.snd.onPos t, hcond t⟩).2.symm.trans (hcond t)))
        fun t d ↦ ?_
      have hp : (choosePosInl f ⟨s.fst.onPos t, s.snd.onPos t, hcond t⟩).1 = s.snd.onPos t :=
        Sum.inl_injective
          ((choosePosInl f ⟨s.fst.onPos t, s.snd.onPos t, hcond t⟩).2.symm.trans (hcond t))
      have hcast := cast_inl_dir (choosePosInl f ⟨s.fst.onPos t, s.snd.onPos t, hcond t⟩).2
        (hcond t) hp d
      have hcomp := comp_eq_comp_onDir s.condition t (hcond t) d
      simp only [coprodInl_onDir] at hcomp
      change s.fst.onDir t (f.onDir (s.fst.onPos t)
        (cast (congrArg (P.coprod Q).dir
          (choosePosInl f ⟨s.fst.onPos t, s.snd.onPos t, hcond t⟩).2.symm)
          (cast (congrArg P.dir hp.symm) d))) = s.snd.onDir t d
      rw [hcast]; exact hcomp)
    (fun s m hm₁ _ ↦ extFunctor.{u, v, max u v} fun X ⟨t, g⟩ ↦ by
      have hm := congrArg (fun ξ ↦ ((evalFunctor.{u, v, max u v}).map ξ).app X ⟨t, g⟩) hm₁
      rw [(evalFunctor.{u, v, max u v}).map_comp] at hm
      have h1 : (m.onPos t).1 = s.fst.onPos t := congrArg Sigma.fst hm
      exact extObj (Subtype.ext h1) fun d ↦ sigma_snd_cast hm h1 d)⟩⟩

/-- Explicit right fiber pullback `f⁻¹(Q)` of a container `R` along `f : R ⟶ P.coprod Q`. -/
@[expose] def containerCoprodPullbackInr {P Q R : PolynomialFunctor.{u, v}}
    (f : R ⟶ P.coprod Q) : PolynomialFunctor.{u, v} where
  pos := { r : R.pos // ∃ q : Q.pos, f.onPos r = Sum.inr q }
  dir r := R.dir r.1

/-- First pullback projection `f⁻¹(Q) ⟶ R`. -/
@[expose] def containerCoprodPullbackInrFst {P Q R : PolynomialFunctor.{u, v}}
    (f : R ⟶ P.coprod Q) : containerCoprodPullbackInr f ⟶ R where
  onPos r := r.1
  onDir _ d := d

private noncomputable def choosePosInr {P Q R : PolynomialFunctor.{u, v}} (f : R ⟶ P.coprod Q)
    (r : (containerCoprodPullbackInr f).pos) : { q : Q.pos // f.onPos r.1 = Sum.inr q } :=
  Classical.indefiniteDescription _ r.2

/-- Second pullback projection `f⁻¹(Q) ⟶ Q`. -/
noncomputable def containerCoprodPullbackInrSnd {P Q R : PolynomialFunctor.{u, v}}
    (f : R ⟶ P.coprod Q) : containerCoprodPullbackInr f ⟶ Q where
  onPos r := (choosePosInr f r).1
  onDir r d := f.onDir r.1 (cast (congrArg (P.coprod Q).dir (choosePosInr f r).2.symm) d)

/-- Pullback witness for the right fiber along `coprodInr P Q`. -/
theorem containerCoprodPullbackInr_isPullback {P Q R : PolynomialFunctor.{u, v}}
    (f : R ⟶ P.coprod Q) :
    IsPullback (containerCoprodPullbackInrFst f) (containerCoprodPullbackInrSnd f)
      f (coprodInr P Q) := by
  have hcomm : containerCoprodPullbackInrFst f ≫ f =
      containerCoprodPullbackInrSnd f ≫ coprodInr P Q :=
    comp_hom_ext (fun r ↦ (choosePosInr f r).2) fun _ _ ↦ rfl
  refine ⟨⟨hcomm⟩, ⟨PullbackCone.IsLimit.mk hcomm
    (fun s ↦ ⟨fun t ↦ ⟨s.fst.onPos t, s.snd.onPos t, by
      simpa [comp_onPos, coprodInr_onPos] using congrArg (fun η ↦ η.onPos t) s.condition⟩,
      fun t d ↦ s.fst.onDir t d⟩)
    (fun _ ↦ comp_hom_ext (fun _ ↦ rfl) fun _ _ ↦ rfl)
    (fun s ↦ by
      have hcond (t) : f.onPos (s.fst.onPos t) = Sum.inr (s.snd.onPos t) := by
        simpa [comp_onPos, coprodInr_onPos] using congrArg (fun η ↦ η.onPos t) s.condition
      refine comp_hom_ext
        (fun t ↦ Sum.inr_injective
          ((choosePosInr f ⟨s.fst.onPos t, s.snd.onPos t, hcond t⟩).2.symm.trans (hcond t)))
        fun t d ↦ ?_
      have hq : (choosePosInr f ⟨s.fst.onPos t, s.snd.onPos t, hcond t⟩).1 = s.snd.onPos t :=
        Sum.inr_injective
          ((choosePosInr f ⟨s.fst.onPos t, s.snd.onPos t, hcond t⟩).2.symm.trans (hcond t))
      have hcast := cast_inr_dir (choosePosInr f ⟨s.fst.onPos t, s.snd.onPos t, hcond t⟩).2
        (hcond t) hq d
      have hcomp := comp_eq_comp_onDir s.condition t (hcond t) d
      simp only [coprodInr_onDir] at hcomp
      change s.fst.onDir t (f.onDir (s.fst.onPos t)
        (cast (congrArg (P.coprod Q).dir
          (choosePosInr f ⟨s.fst.onPos t, s.snd.onPos t, hcond t⟩).2.symm)
          (cast (congrArg Q.dir hq.symm) d))) = s.snd.onDir t d
      rw [hcast]; exact hcomp)
    (fun s m hm₁ _ ↦ extFunctor.{u, v, max u v} fun X ⟨t, g⟩ ↦ by
      have hm := congrArg (fun ξ ↦ ((evalFunctor.{u, v, max u v}).map ξ).app X ⟨t, g⟩) hm₁
      rw [(evalFunctor.{u, v, max u v}).map_comp] at hm
      have h1 : (m.onPos t).1 = s.fst.onPos t := congrArg Sigma.fst hm
      exact extObj (Subtype.ext h1) fun d ↦ sigma_snd_cast hm h1 d)⟩⟩

private lemma pullback_iso_onDir {P Q R : PolynomialFunctor.{u, v}} {e : P ≅ Q} {f : Q ⟶ R}
    {g : P ⟶ R} (he : e.hom ≫ f = g) (p : P.pos) (hpos : f.onPos (e.hom.onPos p) = g.onPos p)
    (d : R.dir (g.onPos p)) :
    e.hom.onDir p (f.onDir (e.hom.onPos p) (cast (congrArg R.dir hpos.symm) d)) = g.onDir p d := by
  have he' := congrArg (fun ξ : P ⟶ R ↦
    ((evalFunctor.{u, v, max u v}).map ξ).app (ULift.{max u v} (P.dir p)) ⟨p, ULift.up⟩) he
  rw [(evalFunctor.{u, v, max u v}).map_comp] at he'
  exact congrArg ULift.down (sigma_snd_cast he' hpos d)

/-- Binary coproducts in `PolynomialFunctor.{u, v}` are universal colimits. -/
theorem containerCoprod_isUniversal (P Q : PolynomialFunctor.{u, v}) :
    IsUniversalColimit (coprodCocone P Q) := by
  intro F' c' α f hcomm _ hpb
  classical
  let P' := F'.obj ⟨WalkingPair.left⟩; let Q' := F'.obj ⟨WalkingPair.right⟩
  have hF' : F' = pair P' Q' := Functor.hext (by rintro ⟨⟨⟩⟩ <;> rfl)
    (by rintro ⟨⟨⟩⟩ ⟨j⟩ ⟨⟨rfl : _ = j⟩⟩ <;> simp [P', Q'])
  clear_value P' Q'; subst hF'
  let inl' : P' ⟶ c'.pt := c'.ι.app ⟨WalkingPair.left⟩
  let inr' : Q' ⟶ c'.pt := c'.ι.app ⟨WalkingPair.right⟩
  have hL : IsPullback inl' (α.app ⟨WalkingPair.left⟩) f (coprodInl P Q) := hpb ⟨WalkingPair.left⟩
  have hR : IsPullback inr' (α.app ⟨WalkingPair.right⟩) f (coprodInr P Q) :=
    hpb ⟨WalkingPair.right⟩
  let eL := hL.isoIsPullback _ _ (containerCoprodPullbackInl_isPullback f)
  let eR := hR.isoIsPullback _ _ (containerCoprodPullbackInr_isPullback f)
  have heL : eL.hom ≫ containerCoprodPullbackInlFst f = inl' :=
    hL.isoIsPullback_hom_fst _ _ (containerCoprodPullbackInl_isPullback f)
  have heR : eR.hom ≫ containerCoprodPullbackInrFst f = inr' :=
    hR.isoIsPullback_hom_fst _ _ (containerCoprodPullbackInr_isPullback f)
  have heL' : eL.inv ≫ inl' = containerCoprodPullbackInlFst f := by rw [Iso.inv_comp_eq, heL]
  have heR' : eR.inv ≫ inr' = containerCoprodPullbackInrFst f := by rw [Iso.inv_comp_eq, heR]
  let fPos : c'.pt.pos → P.pos ⊕ Q.pos := f.onPos
  have hpart : ∀ c : c'.pt.pos,
      (∃ p : P.pos, fPos c = Sum.inl p) ∨ (∃ q : Q.pos, fPos c = Sum.inr q) := by
    intro c
    cases hfc : fPos c with
    | inl p => exact Or.inl ⟨p, rfl⟩
    | inr q => exact Or.inr ⟨q, rfl⟩
  let fwdPos : c'.pt.pos → P'.pos ⊕ Q'.pos := fun c ↦
    if hc : ∃ p, fPos c = Sum.inl p then Sum.inl (eL.inv.onPos ⟨c, hc⟩)
    else Sum.inr (eR.inv.onPos ⟨c, (hpart c).resolve_left hc⟩)
  let bwdPos : P'.pos ⊕ Q'.pos → c'.pt.pos := Sum.elim inl'.onPos inr'.onPos
  let ePos : (P'.coprod Q').pos ≃ c'.pt.pos :=
    { toFun := bwdPos, invFun := fwdPos
      left_inv := fun s ↦ by
        rcases s with p' | q'
        · have hc0 : (inl' ≫ f).onPos p' = (α.app ⟨WalkingPair.left⟩ ≫ coprodInl P Q).onPos p' :=
            congrArg (fun η : P' ⟶ P.coprod Q ↦ η.onPos p')
              (NatTrans.congr_app hcomm ⟨WalkingPair.left⟩).symm
          rw [comp_onPos, comp_onPos, coprodInl_onPos] at hc0
          have hc : ∃ p, fPos (inl'.onPos p') = Sum.inl p := ⟨_, hc0⟩
          have heL0 := congrArg (fun η : P' ⟶ c'.pt ↦ η.onPos p') heL
          rw [comp_onPos] at heL0
          have heq1 : (⟨inl'.onPos p', hc⟩ : (containerCoprodPullbackInl f).pos) =
              eL.hom.onPos p' := Subtype.ext heL0.symm
          change fwdPos (inl'.onPos p') = Sum.inl p'; dsimp only [fwdPos]
          rw [dite_eq_left hc, heq1]
          have hidL := congrArg (fun η : P' ⟶ P' ↦ η.onPos p') eL.hom_inv_id
          rw [comp_onPos, id_onPos] at hidL; exact congrArg Sum.inl hidL
        · have hfq : (inr' ≫ f).onPos q' = (α.app ⟨WalkingPair.right⟩ ≫ coprodInr P Q).onPos q' :=
            congrArg (fun η : Q' ⟶ P.coprod Q ↦ η.onPos q')
              (NatTrans.congr_app hcomm ⟨WalkingPair.right⟩).symm
          rw [comp_onPos, comp_onPos, coprodInr_onPos] at hfq
          have hnc : ¬ ∃ p, fPos (inr'.onPos q') = Sum.inl p :=
            fun ⟨_, hp⟩ ↦ by cases hfq.symm.trans hp
          have heR0 := congrArg (fun η : Q' ⟶ c'.pt ↦ η.onPos q') heR
          rw [comp_onPos] at heR0
          have heq2 : (⟨inr'.onPos q', (hpart (inr'.onPos q')).resolve_left hnc⟩ :
              (containerCoprodPullbackInr f).pos) = eR.hom.onPos q' := Subtype.ext heR0.symm
          change fwdPos (inr'.onPos q') = Sum.inr q'; dsimp only [fwdPos]
          rw [dite_eq_right hnc, heq2]
          have hidR := congrArg (fun η : Q' ⟶ Q' ↦ η.onPos q') eR.hom_inv_id
          rw [comp_onPos, id_onPos] at hidR; exact congrArg Sum.inr hidR
      right_inv := fun c ↦ by
        dsimp only [fwdPos, bwdPos]
        split_ifs with hc
        · exact (comp_onPos eL.inv inl' ⟨c, hc⟩).symm.trans
            (congrArg (fun η : containerCoprodPullbackInl f ⟶ c'.pt ↦ η.onPos ⟨c, hc⟩) heL')
        · exact (comp_onPos eR.inv inr' ⟨c, (hpart c).resolve_left hc⟩).symm.trans
            (congrArg (fun η : containerCoprodPullbackInr f ⟶ c'.pt ↦
              η.onPos ⟨c, (hpart c).resolve_left hc⟩) heR') }
  have hposL (p' : P'.pos) : (eL.hom.onPos p').1 = inl'.onPos p' :=
    (comp_onPos eL.hom (containerCoprodPullbackInlFst f) p').symm.trans
      (congrArg (fun η : P' ⟶ c'.pt ↦ η.onPos p') heL)
  have hposR (q' : Q'.pos) : (eR.hom.onPos q').1 = inr'.onPos q' :=
    (comp_onPos eR.hom (containerCoprodPullbackInrFst f) q').symm.trans
      (congrArg (fun η : Q' ⟶ c'.pt ↦ η.onPos q') heR)
  let eqL (p' : P'.pos) : c'.pt.dir (inl'.onPos p') ≃ P'.dir p' :=
    (Equiv.cast (congrArg c'.pt.dir (hposL p').symm)).trans (dirEquivOfIso eL p')
  let eqR (q' : Q'.pos) : c'.pt.dir (inr'.onPos q') ≃ Q'.dir q' :=
    (Equiv.cast (congrArg c'.pt.dir (hposR q').symm)).trans (dirEquivOfIso eR q')
  let iso : P'.coprod Q' ≅ c'.pt := isoMk ePos fun | Sum.inl p' => eqL p' | Sum.inr q' => eqR q'
  have hiso_inl : coprodInl P' Q' ≫ iso.hom = inl' :=
    comp_hom_ext (fun _ ↦ rfl) fun p' d ↦ pullback_iso_onDir heL p' (hposL p') d
  have hiso_inr : coprodInr P' Q' ≫ iso.hom = inr' :=
    comp_hom_ext (fun _ ↦ rfl) fun q' d ↦ pullback_iso_onDir heR q' (hposR q') d
  refine ⟨IsColimit.ofIsoColimit (coprodIsColimit P' Q') (Cocone.ext iso ?_)⟩
  rintro ⟨⟨⟩⟩
  · exact hiso_inl
  · exact hiso_inr

/-- `PolynomialFunctor.{u, v}` is finitary pre-extensive (registered as a theorem, avoiding global
orphan instances). -/
theorem container_finitaryPreExtensive : FinitaryPreExtensive PolynomialFunctor.{u, v} := by
  have hpull : HasPullbacksOfInclusions PolynomialFunctor.{u, v} :=
    { hasPullbackInl := fun {P Q R} f ↦ by
        let g : R ⟶ P.coprod Q := f ≫ (coprodIso P Q).hom
        have hpb := ((containerCoprodPullbackInl_isPullback g).paste_horiz
          (IsPullback.of_horiz_isIso
            (⟨by simp [g]⟩ : CommSq (𝟙 R) g f (coprodIso P Q).inv))).flip
        exact ⟨⟨⟨_, hpb.isLimit⟩⟩⟩ }
  refine ⟨fun {P Q} c hc ↦ ?_⟩
  exact (containerCoprod_isUniversal P Q).of_iso ((coprodIsColimit P Q).uniqueUpToIso hc)

/-- `PolynomialFunctor.{u, v}` is a distributive category. -/
theorem container_isDistributiveCategory : IsDistributiveCategory PolynomialFunctor.{u, v} :=
  have : FinitaryPreExtensive PolynomialFunctor.{u, v} := container_finitaryPreExtensive
  isDistributiveCategory_of_finitaryPreExtensive

/-! ### 4. Dependent Indexed Coproducts (`containerSigma`) -/

/-- Dependent `Σ`-indexed coproduct `Σ i : ι, F i` of unary containers. -/
@[expose] def containerSigma {ι : Type w} (F : ι → PolynomialFunctor.{u, v}) :
    PolynomialFunctor.{max w u, v} where
  pos := (i : ι) × (F i).pos
  dir ip := (F ip.1).dir ip.2

@[simp] lemma containerSigma_pos {ι : Type w} (F : ι → PolynomialFunctor.{u, v}) :
    (containerSigma F).pos = ((i : ι) × (F i).pos) := rfl

@[simp] lemma containerSigma_dir {ι : Type w} (F : ι → PolynomialFunctor.{u, v})
    (i : ι) (p : (F i).pos) : (containerSigma F).dir ⟨i, p⟩ = (F i).dir p := rfl

/-- Evaluation equivalence `(containerSigma F).evalObj X ≃ Σ i, (F i).evalObj X`. -/
@[expose] def evalObjSigmaEquiv {ι : Type w} (F : ι → PolynomialFunctor.{u, v}) (X : Type w') :
    (containerSigma F).evalObj X ≃ (i : ι) × (F i).evalObj X :=
  Equiv.sigmaAssoc fun i p ↦ (F i).dir p → X

@[simp] lemma evalObjSigmaEquiv_apply {ι : Type w} (F : ι → PolynomialFunctor.{u, v})
    (X : Type w') (i : ι) (p : (F i).pos) (f : (F i).dir p → X) :
    evalObjSigmaEquiv F X ⟨⟨i, p⟩, f⟩ = ⟨i, ⟨p, f⟩⟩ := rfl

@[simp] lemma evalObjSigmaEquiv_symm_apply {ι : Type w} (F : ι → PolynomialFunctor.{u, v})
    (X : Type w') (i : ι) (x : (F i).evalObj X) :
    (evalObjSigmaEquiv F X).symm ⟨i, x⟩ = ⟨⟨i, x.1⟩, x.2⟩ := rfl

/-- Canonical coproduct injection `F i ⟶ containerSigma F` for `ι : Type u`. -/
@[expose] def containerSigmaInl {ι : Type u} (F : ι → PolynomialFunctor.{u, v}) (i : ι) :
    F i ⟶ containerSigma F where
  onPos p := ⟨i, p⟩
  onDir _ d := d

@[simp] lemma containerSigmaInl_onPos {ι : Type u} (F : ι → PolynomialFunctor.{u, v}) (i : ι)
    (p : (F i).pos) : (containerSigmaInl F i).onPos p = ⟨i, p⟩ := rfl

@[simp] lemma containerSigmaInl_onDir {ι : Type u} (F : ι → PolynomialFunctor.{u, v}) (i : ι)
    (p : (F i).pos) (d : (F i).dir p) : (containerSigmaInl F i).onDir p d = d := rfl

/-- Universal copairing morphism `containerSigma F ⟶ Q` from a family `φ : ∀ i, F i ⟶ Q`. -/
@[expose] def containerSigmaDesc {ι : Type u} {F : ι → PolynomialFunctor.{u, v}}
    {Q : PolynomialFunctor.{u, v}} (φ : ∀ i : ι, F i ⟶ Q) : containerSigma F ⟶ Q where
  onPos ip := (φ ip.1).onPos ip.2
  onDir ip d := (φ ip.1).onDir ip.2 d

@[simp] lemma containerSigmaDesc_onPos {ι : Type u} {F : ι → PolynomialFunctor.{u, v}}
    {Q : PolynomialFunctor.{u, v}} (φ : ∀ i : ι, F i ⟶ Q) (i : ι) (p : (F i).pos) :
    (containerSigmaDesc φ).onPos ⟨i, p⟩ = (φ i).onPos p := rfl

@[simp] lemma containerSigmaDesc_onDir {ι : Type u} {F : ι → PolynomialFunctor.{u, v}}
    {Q : PolynomialFunctor.{u, v}} (φ : ∀ i : ι, F i ⟶ Q) (i : ι) (p : (F i).pos)
    (d : Q.dir ((φ i).onPos p)) :
    (containerSigmaDesc φ).onDir ⟨i, p⟩ d = (φ i).onDir p d := rfl

@[simp] theorem containerSigmaInl_comp_desc {ι : Type u} {F : ι → PolynomialFunctor.{u, v}}
    {Q : PolynomialFunctor.{u, v}} (φ : ∀ i : ι, F i ⟶ Q) (i : ι) :
    containerSigmaInl F i ≫ containerSigmaDesc φ = φ i :=
  hom_ext' (fun _ ↦ rfl) fun _ _ ↦ rfl

/-- Uniqueness of morphisms out of `containerSigma F` via injections `containerSigmaInl`. -/
theorem containerSigma_hom_ext {ι : Type u} {F : ι → PolynomialFunctor.{u, v}}
    {Q : PolynomialFunctor.{u, v}} {h₁ h₂ : containerSigma F ⟶ Q}
    (h : ∀ i : ι, containerSigmaInl F i ≫ h₁ = containerSigmaInl F i ≫ h₂) : h₁ = h₂ := by
  refine hom_ext' (fun ⟨i, p⟩ ↦ congrArg (fun η ↦ η.onPos p) (h i)) fun ⟨i, p⟩ d ↦ ?_
  simpa [containerSigmaInl] using onDir_eq_of_eq (h i) p d

/-- Universal property equivalence `(containerSigma F ⟶ Q) ≃ ∀ i, F i ⟶ Q`. -/
@[expose] def containerSigmaHomEquiv {ι : Type u} (F : ι → PolynomialFunctor.{u, v})
    (Q : PolynomialFunctor.{u, v}) : (containerSigma F ⟶ Q) ≃ (∀ i : ι, F i ⟶ Q) where
  toFun h i := containerSigmaInl F i ≫ h
  invFun φ := containerSigmaDesc φ
  left_inv h := containerSigma_hom_ext fun i ↦
    containerSigmaInl_comp_desc (fun j ↦ containerSigmaInl F j ≫ h) i
  right_inv φ := funext fun i ↦ containerSigmaInl_comp_desc φ i

@[simp] lemma containerSigmaHomEquiv_apply {ι : Type u} (F : ι → PolynomialFunctor.{u, v})
    (Q : PolynomialFunctor.{u, v}) (h : containerSigma F ⟶ Q) (i : ι) :
    containerSigmaHomEquiv F Q h i = containerSigmaInl F i ≫ h := rfl

@[simp] lemma containerSigmaHomEquiv_symm_apply {ι : Type u} (F : ι → PolynomialFunctor.{u, v})
    (Q : PolynomialFunctor.{u, v}) (φ : ∀ i : ι, F i ⟶ Q) :
    (containerSigmaHomEquiv F Q).symm φ = containerSigmaDesc φ := rfl

/-- Explicit coproduct cocone on `containerSigma F` in `PolynomialFunctor.{u, v}`. -/
def containerSigmaCocone {ι : Type u} (F : ι → PolynomialFunctor.{u, v}) : Cofan F :=
  Cofan.mk (containerSigma F) (containerSigmaInl F)

/-- `containerSigmaCocone F` is a colimit cocone in `PolynomialFunctor.{u, v}`. -/
def containerSigmaIsColimit {ι : Type u} (F : ι → PolynomialFunctor.{u, v}) :
    IsColimit (containerSigmaCocone F) :=
  Cofan.IsColimit.mk _ (fun s ↦ containerSigmaDesc fun i ↦ s.inj i)
    (fun _ i ↦ containerSigmaInl_comp_desc _ i)
    (fun _ _ hm ↦ containerSigma_hom_ext fun i ↦
      (hm i).trans (containerSigmaInl_comp_desc _ i).symm)

/-! ### 5. Substitution / Composition (`containerComp`) -/

/-- Lift the shape universe of a unary container without altering its evaluation functor. -/
@[expose] def liftPos (P : PolynomialFunctor.{u, v}) : PolynomialFunctor.{max u w, v} where
  pos := ULift.{w} P.pos
  dir c := P.dir c.down

@[simp] lemma liftPos_pos (P : PolynomialFunctor.{u, v}) :
    (liftPos.{u, v, w} P).pos = ULift.{w} P.pos := rfl

@[simp] lemma liftPos_dir (P : PolynomialFunctor.{u, v}) (c : ULift.{w} P.pos) :
    (liftPos.{u, v, w} P).dir c = P.dir c.down := rfl

/-- Evaluation equivalence `(liftPos P).evalObj X ≃ P.evalObj X`. -/
@[expose] def evalObjLiftPosEquiv (P : PolynomialFunctor.{u, v}) (X : Type w') :
    (liftPos.{u, v, w} P).evalObj X ≃ P.evalObj X where
  toFun x := ⟨x.1.down, x.2⟩
  invFun x := ⟨ULift.up x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Substitution / composition `P ∘ Q` of unary containers:
positions `(s : P.pos) × (P.dir s → Q.pos)` and directions `(p : P.dir s) × Q.dir (g p)`. -/
@[expose] def containerComp (P : PolynomialFunctor.{u₁, v₁}) (Q : PolynomialFunctor.{u₂, v₂}) :
    PolynomialFunctor.{max u₁ v₁ u₂, max v₁ v₂} where
  pos := (s : P.pos) × (P.dir s → Q.pos)
  dir sg := (p : P.dir sg.1) × Q.dir (sg.2 p)

@[simp] lemma containerComp_pos (P : PolynomialFunctor.{u₁, v₁})
    (Q : PolynomialFunctor.{u₂, v₂}) :
    (containerComp P Q).pos = ((s : P.pos) × (P.dir s → Q.pos)) := rfl

@[simp] lemma containerComp_dir (P : PolynomialFunctor.{u₁, v₁}) (Q : PolynomialFunctor.{u₂, v₂})
    (s : P.pos) (g : P.dir s → Q.pos) :
    (containerComp P Q).dir ⟨s, g⟩ = ((p : P.dir s) × Q.dir (g p)) := rfl

/-- Evaluation of `containerComp P Q` at `X` is canonically equivalent to `P.evalObj (Q.evalObj X)`.
-/
@[expose] def evalObjCompEquiv (P : PolynomialFunctor.{u₁, v₁}) (Q : PolynomialFunctor.{u₂, v₂})
    (X : Type w) : (containerComp P Q).evalObj X ≃ P.evalObj (Q.evalObj X) where
  toFun x := ⟨x.1.1, fun p ↦ ⟨x.1.2 p, fun q ↦ x.2 ⟨p, q⟩⟩⟩
  invFun y := ⟨⟨y.1, fun p ↦ (y.2 p).1⟩, fun pq ↦ (y.2 pq.1).2 pq.2⟩
  left_inv | ⟨⟨_, _⟩, _⟩ => rfl
  right_inv | ⟨_, _⟩ => rfl

@[simp] lemma evalObjCompEquiv_apply (P : PolynomialFunctor.{u₁, v₁})
    (Q : PolynomialFunctor.{u₂, v₂}) (X : Type w) (x : (containerComp P Q).evalObj X) :
    evalObjCompEquiv P Q X x = ⟨x.1.1, fun p ↦ ⟨x.1.2 p, fun q ↦ x.2 ⟨p, q⟩⟩⟩ := rfl

@[simp] lemma evalObjCompEquiv_symm_apply (P : PolynomialFunctor.{u₁, v₁})
    (Q : PolynomialFunctor.{u₂, v₂}) (X : Type w) (y : P.evalObj (Q.evalObj X)) :
    (evalObjCompEquiv P Q X).symm y = ⟨⟨y.1, fun p ↦ (y.2 p).1⟩, fun pq ↦ (y.2 pq.1).2 pq.2⟩ :=
  rfl

/-- Natural isomorphism `(containerComp P Q).eval ≅ Q.eval ⋙ P.eval` on `Type w`. -/
def evalCompNatIso (P : PolynomialFunctor.{u₁, v₁}) (Q : PolynomialFunctor.{u₂, v₂}) :
    eval.{max u₁ v₁ u₂, max v₁ v₂, w} (containerComp P Q) ≅
      eval.{u₂, v₂, w} Q ⋙ eval.{u₁, v₁, max u₂ v₂ w} P :=
  NatIso.ofComponents (fun X ↦ (evalObjCompEquiv P Q X).toIso) fun _ ↦ rfl

/-- Horizontal composition `containerCompMap φ ψ : containerComp P₁ Q₁ ⟶ containerComp P₂ Q₂`. -/
@[expose] def containerCompMap {P₁ P₂ : PolynomialFunctor.{u₁, v₁}}
    {Q₁ Q₂ : PolynomialFunctor.{u₂, v₂}} (φ : P₁ ⟶ P₂) (ψ : Q₁ ⟶ Q₂) :
    containerComp P₁ Q₁ ⟶ containerComp P₂ Q₂ where
  onPos sg := ⟨φ.onPos sg.1, fun p₂ ↦ ψ.onPos (sg.2 (φ.onDir sg.1 p₂))⟩
  onDir sg pq := ⟨φ.onDir sg.1 pq.1, ψ.onDir (sg.2 (φ.onDir sg.1 pq.1)) pq.2⟩

@[simp] lemma containerCompMap_onPos {P₁ P₂ : PolynomialFunctor.{u₁, v₁}}
    {Q₁ Q₂ : PolynomialFunctor.{u₂, v₂}} (φ : P₁ ⟶ P₂) (ψ : Q₁ ⟶ Q₂)
    (s : P₁.pos) (g : P₁.dir s → Q₁.pos) :
    (containerCompMap φ ψ).onPos ⟨s, g⟩ = ⟨φ.onPos s, fun p₂ ↦ ψ.onPos (g (φ.onDir s p₂))⟩ := rfl

@[simp] lemma containerCompMap_onDir {P₁ P₂ : PolynomialFunctor.{u₁, v₁}}
    {Q₁ Q₂ : PolynomialFunctor.{u₂, v₂}} (φ : P₁ ⟶ P₂) (ψ : Q₁ ⟶ Q₂)
    (s : P₁.pos) (g : P₁.dir s → Q₁.pos)
    (p₂ : P₂.dir (φ.onPos s)) (q₂ : Q₂.dir (ψ.onPos (g (φ.onDir s p₂)))) :
    (containerCompMap φ ψ).onDir ⟨s, g⟩ ⟨p₂, q₂⟩ =
      ⟨φ.onDir s p₂, ψ.onDir (g (φ.onDir s p₂)) q₂⟩ := rfl

@[simp] theorem containerCompMap_id (P : PolynomialFunctor.{u₁, v₁})
    (Q : PolynomialFunctor.{u₂, v₂}) :
    containerCompMap (𝟙 P) (𝟙 Q) = 𝟙 (containerComp P Q) :=
  hom_ext' (fun ⟨_, _⟩ ↦ rfl) fun ⟨_, _⟩ ⟨_, _⟩ ↦ rfl

/-- Horizontal composition distributes over morphism composition. -/
theorem containerCompMap_comp {P₁ P₂ P₃ : PolynomialFunctor.{u₁, v₁}}
    {Q₁ Q₂ Q₃ : PolynomialFunctor.{u₂, v₂}}
    (φ₁ : P₁ ⟶ P₂) (φ₂ : P₂ ⟶ P₃) (ψ₁ : Q₁ ⟶ Q₂) (ψ₂ : Q₂ ⟶ Q₃) :
    containerCompMap (φ₁ ≫ φ₂) (ψ₁ ≫ ψ₂) = containerCompMap φ₁ ψ₁ ≫ containerCompMap φ₂ ψ₂ :=
  hom_ext' (fun ⟨_, _⟩ ↦ rfl) fun ⟨_, _⟩ ⟨_, _⟩ ↦ rfl

/-- Left unit isomorphism `yon.{0, 0} ∘ P ≅ P` for container composition. -/
def containerCompLeftUnitIso (P : PolynomialFunctor.{u, v}) : containerComp yon.{0, 0} P ≅ P :=
  isoMk ⟨fun ⟨_, g⟩ ↦ g PUnit.unit, fun p ↦ ⟨PUnit.unit, fun _ ↦ p⟩,
      fun ⟨⟨⟩, _⟩ ↦ Sigma.ext rfl (heq_of_eq (funext fun ⟨⟩ ↦ rfl)), fun _ ↦ rfl⟩
    fun ⟨_, _⟩ ↦ ⟨fun q ↦ ⟨PUnit.unit, q⟩, fun ⟨⟨⟩, q⟩ ↦ q, fun _ ↦ rfl, fun ⟨⟨⟩, _⟩ ↦ rfl⟩

/-- Right unit isomorphism `P ∘ yon.{0, 0} ≅ liftPos P`. -/
def containerCompRightUnitIso (P : PolynomialFunctor.{u, v}) :
    containerComp P yon.{0, 0} ≅ liftPos.{u, v, v} P :=
  isoMk ⟨fun ⟨s, _⟩ ↦ ULift.up s, fun s ↦ ⟨s.down, fun _ ↦ PUnit.unit⟩,
      fun ⟨_, _⟩ ↦ Sigma.ext rfl (heq_of_eq (funext fun _ ↦ rfl)), fun _ ↦ rfl⟩
    fun ⟨_, _⟩ ↦ ⟨fun p ↦ ⟨p, PUnit.unit⟩, fun ⟨p, _⟩ ↦ p, fun _ ↦ rfl, fun ⟨_, ⟨⟩⟩ ↦ rfl⟩

/-- Right unit isomorphism `P ∘ yon.{u, u} ≅ P` in `UnaryContainer.{u}`. -/
def containerCompRightUnitIsoSameUniv (P : UnaryContainer.{u}) : containerComp P yon.{u, u} ≅ P :=
  isoMk ⟨fun ⟨s, _⟩ ↦ s, fun s ↦ ⟨s, fun _ ↦ PUnit.unit⟩,
      fun ⟨_, _⟩ ↦ Sigma.ext rfl (heq_of_eq (funext fun _ ↦ rfl)), fun _ ↦ rfl⟩
    fun ⟨_, _⟩ ↦ ⟨fun p ↦ ⟨p, PUnit.unit⟩, fun ⟨p, _⟩ ↦ p, fun _ ↦ rfl, fun ⟨_, ⟨⟩⟩ ↦ rfl⟩

/-- Associativity isomorphism `(P ∘ Q) ∘ R ≅ P ∘ (Q ∘ R)` for container composition. -/
def containerCompAssocIso (P : PolynomialFunctor.{u₁, v₁}) (Q : PolynomialFunctor.{u₂, v₂})
    (R : PolynomialFunctor.{u₃, v₃}) :
    containerComp (containerComp P Q) R ≅ containerComp P (containerComp Q R) :=
  isoMk
    ⟨fun ⟨⟨s, g⟩, h⟩ ↦ ⟨s, fun p ↦ ⟨g p, fun q ↦ h ⟨p, q⟩⟩⟩,
     fun ⟨s, k⟩ ↦ ⟨⟨s, fun p ↦ (k p).1⟩, fun ⟨p, q⟩ ↦ (k p).2 q⟩,
     fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    fun ⟨⟨_, _⟩, _⟩ ↦
      ⟨fun ⟨p, qr⟩ ↦ ⟨⟨p, qr.1⟩, qr.2⟩, fun ⟨⟨p, q⟩, r⟩ ↦ ⟨p, ⟨q, r⟩⟩,
       fun ⟨_, ⟨_, _⟩⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩

/-! ### 6. One-Hole Zipper Derivative (`containerDeriv`) and Leibniz Rules -/

/-- McBride one-hole zipper derivative `∂P` of a unary container `P`, whose positions pick a
distinguished hole `(s : P.pos) × P.dir s` and whose directions are `{ p : P.dir s // p ≠ p₀ }`.
-/
@[expose] def containerDeriv (P : PolynomialFunctor.{u, v}) : PolynomialFunctor.{max u v, v} where
  pos := (s : P.pos) × P.dir s
  dir sp := { p : P.dir sp.1 // p ≠ sp.2 }

@[simp] lemma containerDeriv_pos (P : PolynomialFunctor.{u, v}) :
    (containerDeriv P).pos = ((s : P.pos) × P.dir s) := rfl

@[simp] lemma containerDeriv_dir (P : PolynomialFunctor.{u, v}) (s : P.pos) (p₀ : P.dir s) :
    (containerDeriv P).dir ⟨s, p₀⟩ = { p : P.dir s // p ≠ p₀ } := rfl

/-- Constant rule: `∂(const A) ≅ 0`. -/
def containerDerivConstIso (A : Type u) :
    containerDeriv (const.{u, v} A) ≅ init.{max u v, v} :=
  isoMk ⟨fun ⟨_, e⟩ ↦ e.elim, fun e ↦ e.elim, fun ⟨_, e⟩ ↦ e.elim, fun e ↦ e.elim⟩
    fun ⟨_, e⟩ ↦ e.elim

/-- Identity rule: `∂y ≅ 1`. -/
def containerDerivYonIso : containerDeriv yon.{u, v} ≅ term.{max u v, v} :=
  isoMk ⟨fun _ ↦ PUnit.unit, fun _ ↦ ⟨PUnit.unit, PUnit.unit⟩,
      fun ⟨⟨⟩, ⟨⟩⟩ ↦ rfl, fun ⟨⟩ ↦ rfl⟩
    fun ⟨⟨⟩, ⟨⟩⟩ ↦
      { toFun := PEmpty.elim, invFun := fun ⟨⟨⟩, hp⟩ ↦ False.elim (hp rfl)
        left_inv := fun e ↦ e.elim, right_inv := fun ⟨⟨⟩, hp⟩ ↦ False.elim (hp rfl) }

/-- Linear rule: `∂(linear A) ≅ const (ULift A)`. -/
def containerDerivLinearIso (A : Type u) :
    containerDeriv (linear.{u, v} A) ≅ const.{max u v, v} (ULift.{v} A) :=
  isoMk ⟨fun ⟨a, _⟩ ↦ ULift.up a, fun a ↦ ⟨a.down, PUnit.unit⟩, fun ⟨_, ⟨⟩⟩ ↦ rfl, fun _ ↦ rfl⟩
    fun ⟨_, ⟨⟩⟩ ↦
      { toFun := PEmpty.elim, invFun := fun ⟨⟨⟩, hp⟩ ↦ False.elim (hp rfl)
        left_inv := fun e ↦ e.elim, right_inv := fun ⟨⟨⟩, hp⟩ ↦ False.elim (hp rfl) }

/-- Leibniz sum rule: `∂(P ⨿ Q) ≅ ∂P ⨿ ∂Q`. -/
@[expose] def containerDerivCoprodIso (P Q : PolynomialFunctor.{u, v}) :
    containerDeriv (P.coprod Q) ≅ (containerDeriv P).coprod (containerDeriv Q) :=
  isoMk (Equiv.sumSigmaDistrib (fun c ↦ (P.coprod Q).dir c)) fun c ↦ by
    rcases c with ⟨p | q, d⟩ <;> exact Equiv.refl _

/-- Leibniz product rule on `PolynomialFunctor.{max u v, v}`:
`∂(P ⨯ Q) ≅ (∂P ⨯ Q) ⨿ (P ⨯ ∂Q)`. -/
@[expose] def containerDerivProdIso (P Q : PolynomialFunctor.{max u v, v}) :
    containerDeriv (P.prod Q) ≅
      ((containerDeriv P).prod Q).coprod (P.prod (containerDeriv Q)) :=
  isoMk
    { toFun := fun | ⟨(p, q), Sum.inl p₀⟩ => Sum.inl (⟨p, p₀⟩, q)
                   | ⟨(p, q), Sum.inr q₀⟩ => Sum.inr (p, ⟨q, q₀⟩)
      invFun := fun | Sum.inl (⟨p, p₀⟩, q) => ⟨(p, q), Sum.inl p₀⟩
                    | Sum.inr (p, ⟨q, q₀⟩) => ⟨(p, q), Sum.inr q₀⟩
      left_inv := fun | ⟨(_, _), Sum.inl _⟩ => rfl | ⟨(_, _), Sum.inr _⟩ => rfl
      right_inv := fun | Sum.inl (⟨_, _⟩, _) => rfl | Sum.inr (_, ⟨_, _⟩) => rfl }
    fun c ↦ by
      rcases c with ⟨⟨p, q⟩, p₀ | q₀⟩
      · exact
          { toFun := fun | Sum.inl ⟨dp, hp⟩ => ⟨Sum.inl dp, fun h ↦ hp (Sum.inl.inj h)⟩
                         | Sum.inr dq => ⟨Sum.inr dq, fun h ↦ by cases h⟩
            invFun := fun | ⟨Sum.inl dp, h⟩ => Sum.inl ⟨dp, fun hp ↦ h (congrArg Sum.inl hp)⟩
                          | ⟨Sum.inr dq, _⟩ => Sum.inr dq
            left_inv := fun | Sum.inl ⟨_, _⟩ => rfl | Sum.inr _ => rfl
            right_inv := fun | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr _, _⟩ => rfl }
      · exact
          { toFun := fun | Sum.inl dp => ⟨Sum.inl dp, fun h ↦ by cases h⟩
                         | Sum.inr ⟨dq, hq⟩ => ⟨Sum.inr dq, fun h ↦ hq (Sum.inr.inj h)⟩
            invFun := fun | ⟨Sum.inl dp, _⟩ => Sum.inl dp
                          | ⟨Sum.inr dq, h⟩ => Sum.inr ⟨dq, fun hq ↦ h (congrArg Sum.inr hq)⟩
            left_inv := fun | Sum.inl _ => rfl | Sum.inr ⟨_, _⟩ => rfl
            right_inv := fun | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr _, _⟩ => rfl }

/-- Leibniz product rule lifted to `PolynomialFunctor.{max u v, v}` for `P Q`. -/
def containerDerivProdLiftIso (P Q : PolynomialFunctor.{u, v}) :
    containerDeriv ((liftPos.{u, v, v} P).prod (liftPos.{u, v, v} Q)) ≅
      ((containerDeriv (liftPos.{u, v, v} P)).prod (liftPos.{u, v, v} Q)).coprod
        ((liftPos.{u, v, v} P).prod (containerDeriv (liftPos.{u, v, v} Q))) :=
  containerDerivProdIso (liftPos.{u, v, v} P) (liftPos.{u, v, v} Q)

private noncomputable def derivCompPosEquiv (P Q : PolynomialFunctor.{u, v}) :
    (containerDeriv (containerComp P Q)).pos ≃
      ((containerComp (containerDeriv P) Q).prod (containerDeriv Q)).pos := by
  classical
  refine
    { toFun := fun ⟨⟨s, g⟩, ⟨p₀, q₀⟩⟩ ↦ (⟨⟨s, p₀⟩, fun p' ↦ g p'.1⟩, ⟨g p₀, q₀⟩)
      invFun := fun (⟨⟨s, p₀⟩, g'⟩, ⟨t₀, q₀⟩) ↦
        let g : P.dir s → Q.pos := fun p ↦ if h : p = p₀ then t₀ else g' ⟨p, h⟩
        ⟨⟨s, g⟩, ⟨p₀, cast (congrArg Q.dir (dite_eq_left (rfl : p₀ = p₀)).symm) q₀⟩⟩
      left_inv := fun ⟨⟨s, g⟩, ⟨p₀, q₀⟩⟩ ↦ by
        dsimp only
        have hg : (fun p : P.dir s ↦ if _ : p = p₀ then g p₀ else g p) = g := by
          funext p; split_ifs with h <;> [subst h; skip] <;> rfl
        refine Sigma.ext (Sigma.ext rfl (heq_of_eq hg)) ?_
        have h1 : ∀ (g₁ : P.dir s → Q.pos) (_e : g₁ = g) (he : g₁ p₀ = g p₀),
            HEq (⟨p₀, cast (congrArg Q.dir he.symm) q₀⟩ : (p : P.dir s) × Q.dir (g₁ p))
              (⟨p₀, q₀⟩ : (p : P.dir s) × Q.dir (g p)) := by intro g₁ _e _; cases _e; rfl
        exact h1 _ hg (dite_eq_left rfl)
      right_inv := fun (⟨⟨s, p₀⟩, g'⟩, ⟨t₀, q₀⟩) ↦ by
        dsimp only
        have hg' : (fun p' : { p : P.dir s // p ≠ p₀ } ↦
            if h : p'.1 = p₀ then t₀ else g' ⟨p'.1, h⟩) = g' := funext fun p' ↦ dite_eq_right p'.2
        refine Prod.ext (Sigma.ext rfl (heq_of_eq hg')) (Sigma.ext (dite_eq_left rfl) ?_)
        have hcast : ∀ {t₁ : Q.pos} (he : t₁ = t₀), HEq (cast (congrArg Q.dir he.symm) q₀) q₀ :=
          fun he ↦ by cases he; rfl
        exact hcast (dite_eq_left rfl) }

private noncomputable def derivCompDirEquiv (P Q : PolynomialFunctor.{u, v})
    (c : (containerDeriv (containerComp P Q)).pos) :
    ((containerComp (containerDeriv P) Q).prod (containerDeriv Q)).dir
        (derivCompPosEquiv P Q c) ≃ (containerDeriv (containerComp P Q)).dir c := by
  classical
  rcases c with ⟨⟨s, g⟩, ⟨p₀, q₀⟩⟩
  refine
    { toFun := fun
        | Sum.inl ⟨⟨p, hp⟩, q⟩ => ⟨⟨p, q⟩, fun heq ↦ hp (congrArg Sigma.fst heq)⟩
        | Sum.inr ⟨q, hq⟩ => ⟨⟨p₀, q⟩, fun heq ↦ hq (eq_of_heq (Sigma.ext_iff.mp heq).2)⟩
      invFun := fun ⟨⟨p, q⟩, hpq⟩ ↦
        if h : p = p₀ then
          Sum.inr ⟨cast (congrArg (fun x ↦ Q.dir (g x)) h) q, fun heq ↦ by
            apply hpq; cases h; exact congrArg (Sigma.mk p₀) heq⟩
        else Sum.inl ⟨⟨p, h⟩, q⟩
      left_inv := fun d ↦ by
        rcases d with ⟨⟨p, hp⟩, q⟩ | ⟨q, hq⟩
        · exact dite_eq_right hp
        · exact dite_eq_left rfl
      right_inv := fun ⟨⟨p, q⟩, hpq⟩ ↦ by
        by_cases h : p = p₀
        · cases h; refine Subtype.ext ?_; simp; rfl
        · exact Subtype.ext (by simp [h]) }

/-- Leibniz chain rule: `∂(P ∘ Q) ≅ (∂P ∘ Q) ⨯ ∂Q`. -/
noncomputable def containerDerivCompIso (P Q : PolynomialFunctor.{u, v}) :
    containerDeriv (containerComp P Q) ≅
      (containerComp (containerDeriv P) Q).prod (containerDeriv Q) :=
  isoMk (derivCompPosEquiv P Q) (derivCompDirEquiv P Q)

/-- Master bundle theorem: `PolynomialFunctor.{u, v}` is closed under coproducts, products,
composition (landing in `{max u v, v}`), and `containerDeriv`, with evaluation equivalences,
distributivity, Leibniz sum/product/chain isomorphisms, and `W`-type Lambek equivalence. -/
theorem containerSumProdComp_closed_derivative
    (P Q R : PolynomialFunctor.{u, v}) (X : Type w) :
    Nonempty ((P.coprod Q).evalObj X ≃ P.evalObj X ⊕ Q.evalObj X) ∧
    Nonempty ((P.prod Q).evalObj X ≃ P.evalObj X × Q.evalObj X) ∧
    Nonempty (P.prod (Q.coprod R) ≅ (P.prod Q).coprod (P.prod R)) ∧
    Nonempty ((containerComp P Q).evalObj X ≃ P.evalObj (Q.evalObj X)) ∧
    Nonempty (containerDeriv (P.coprod Q) ≅ (containerDeriv P).coprod (containerDeriv Q)) ∧
    Nonempty (containerDeriv ((liftPos.{u, v, v} P).prod (liftPos.{u, v, v} Q)) ≅
      ((containerDeriv (liftPos.{u, v, v} P)).prod (liftPos.{u, v, v} Q)).coprod
        ((liftPos.{u, v, v} P).prod (containerDeriv (liftPos.{u, v, v} Q)))) ∧
    Nonempty (containerDeriv (containerComp P Q) ≅
      (containerComp (containerDeriv P) Q).prod (containerDeriv Q)) ∧
    Nonempty (_root_.WType P.dir ≃ P.evalObj (_root_.WType P.dir)) :=
  ⟨⟨evalObjCoprodEquiv P Q X⟩, ⟨evalObjProdEquiv P Q X⟩, ⟨containerProdDistribCoprodIso P Q R⟩,
   ⟨evalObjCompEquiv P Q X⟩, ⟨containerDerivCoprodIso P Q⟩, ⟨containerDerivProdLiftIso P Q⟩,
   ⟨containerDerivCompIso P Q⟩, ⟨_root_.WType.equivSigma P.dir⟩⟩

/-- Same-universe specialization of `containerSumProdComp_closed_derivative` on
`UnaryContainer.{u}` where `containerComp` and `containerDeriv` stay strictly inside
`UnaryContainer.{u}` with no universe lifting. -/
theorem containerSumProdComp_closed_derivative_sameUniv (P Q R : UnaryContainer.{u}) :
    Nonempty (P.prod (Q.coprod R) ≅ (P.prod Q).coprod (P.prod R)) ∧
    Nonempty (containerDeriv (P.coprod Q) ≅ (containerDeriv P).coprod (containerDeriv Q)) ∧
    Nonempty (containerDeriv (P.prod Q) ≅
      ((containerDeriv P).prod Q).coprod (P.prod (containerDeriv Q))) ∧
    Nonempty (containerDeriv (containerComp P Q) ≅
      (containerComp (containerDeriv P) Q).prod (containerDeriv Q)) :=
  ⟨⟨containerProdDistribCoprodIso P Q R⟩, ⟨containerDerivCoprodIso P Q⟩,
   ⟨containerDerivProdIso P Q⟩, ⟨containerDerivCompIso P Q⟩⟩

/-! ### 7. W-Type Semantics and Lambek Initial Algebra Equivalence -/

/-- Well-founded tree semantics (`W`-type) associated to a unary polynomial container `P`. -/
abbrev ContainerWType (P : PolynomialFunctor.{u, v}) : Type (max u v) := _root_.WType P.dir

/-- Lambek fixed-point equivalence `ContainerWType P ≃ P.evalObj (ContainerWType P)`. -/
@[expose] def containerWTypeLambekEquiv (P : PolynomialFunctor.{u, v}) :
    ContainerWType P ≃ P.evalObj (ContainerWType P) := _root_.WType.equivSigma P.dir

@[simp] lemma containerWTypeLambekEquiv_apply (P : PolynomialFunctor.{u, v})
    (s : P.pos) (f : P.dir s → ContainerWType P) :
    containerWTypeLambekEquiv P (WType.mk s f) = ⟨s, f⟩ := rfl

@[simp] lemma containerWTypeLambekEquiv_symm_apply (P : PolynomialFunctor.{u, v})
    (s : P.pos) (f : P.dir s → ContainerWType P) :
    (containerWTypeLambekEquiv P).symm ⟨s, f⟩ = WType.mk s f := rfl

/-- Functorial action of container morphisms on `ContainerWType` via `WType.map`. -/
@[expose] def containerWTypeMap {P Q : PolynomialFunctor.{u, v}} (φ : P ⟶ Q) :
    ContainerWType P → ContainerWType Q := WType.map φ.onPos φ.onDir

@[simp] lemma containerWTypeMap_mk {P Q : PolynomialFunctor.{u, v}} (φ : P ⟶ Q)
    (s : P.pos) (f : P.dir s → ContainerWType P) :
    containerWTypeMap φ (WType.mk s f) =
      WType.mk (φ.onPos s) (fun d ↦ containerWTypeMap φ (f (φ.onDir s d))) := rfl

@[simp] theorem containerWTypeMap_id (P : PolynomialFunctor.{u, v}) (w : ContainerWType P) :
    containerWTypeMap (𝟙 P) w = w := WType.map_id w

/-- Composition functoriality of `containerWTypeMap`. -/
theorem containerWTypeMap_comp {P Q R : PolynomialFunctor.{u, v}}
    (φ : P ⟶ Q) (ψ : Q ⟶ R) (w : ContainerWType P) :
    containerWTypeMap (φ ≫ ψ) w = containerWTypeMap ψ (containerWTypeMap φ w) :=
  (WType.map_comp ψ.onPos ψ.onDir φ.onPos φ.onDir w).symm

/-- Functor `PolynomialFunctor.{u, v} ⥤ Type (max u v)` sending `P` to `ContainerWType P`. -/
def containerWTypeFunctor : PolynomialFunctor.{u, v} ⥤ Type (max u v) where
  obj P := ContainerWType P
  map φ := ↾(containerWTypeMap φ)
  map_id P := by ext w; exact containerWTypeMap_id P w
  map_comp φ ψ := by ext w; exact containerWTypeMap_comp φ ψ w

/-- Naturality of `containerWTypeLambekEquiv` with respect to container morphisms `φ : P ⟶ Q`. -/
theorem containerWTypeLambek_natural {P Q : PolynomialFunctor.{u, v}} (φ : P ⟶ Q)
    (w : ContainerWType P) :
    containerWTypeLambekEquiv Q (containerWTypeMap φ w) =
      (((evalFunctor.{u, v, max u v}).map φ).app (ContainerWType Q))
        ((eval P).map (TypeCat.ofHom (containerWTypeMap φ)) (containerWTypeLambekEquiv P w)) := by
  cases w; rfl

/-- Isomorphic containers induce equivalent `W`-types via `WType.mapEquiv`. -/
def containerWTypeEquivOfIso {P Q : PolynomialFunctor.{u, v}} (e : P ≅ Q) :
    ContainerWType P ≃ ContainerWType Q :=
  WType.mapEquiv (posEquivOfIso e) (fun c ↦ (dirEquivOfIso e c).symm)

/-- Structural recursion (catamorphism / initial-algebra fold) out of `ContainerWType P`. -/
@[expose] def containerWTypeFold (P : PolynomialFunctor.{u, v}) {X : Type w}
    (alg : P.evalObj X → X) : ContainerWType P → X := WType.elim X alg

/-- Computation rule for `containerWTypeFold` against the inverse Lambek equivalence. -/
theorem containerWTypeFold_lambek (P : PolynomialFunctor.{u, v}) {X : Type w}
    (alg : P.evalObj X → X) (s : P.pos) (f : P.dir s → ContainerWType P) :
    containerWTypeFold P alg ((containerWTypeLambekEquiv P).symm ⟨s, f⟩) =
      alg ⟨s, fun d ↦ containerWTypeFold P alg (f d)⟩ := rfl

/-- Uniqueness of the initial-algebra catamorphism out of `ContainerWType P`. -/
theorem containerWTypeFold_unique (P : PolynomialFunctor.{u, v}) {X : Type w}
    (alg : P.evalObj X → X) (h : ContainerWType P → X)
    (hh : ∀ x : P.evalObj (ContainerWType P),
      h ((containerWTypeLambekEquiv P).symm x) = alg ⟨x.1, fun d ↦ h (x.2 d)⟩) :
    h = containerWTypeFold P alg := by
  funext w; induction w with
  | mk s f ih =>
    have h1 := hh ⟨s, f⟩; simp only [containerWTypeLambekEquiv_symm_apply] at h1
    rw [h1]; congr 1; exact Sigma.ext rfl (heq_of_eq (funext ih))

/-! ### 8. Concrete Positive and Negative Non-Vacuity Witnesses -/

/-- The `Maybe` (`1 + y`) unary container on `Type 0`. -/
@[expose] def maybeContainer : UnaryContainer.{0} := term.{0, 0}.coprod yon.{0, 0}

/-- Evaluation of `maybeContainer` at `X` is canonically equivalent to `Option X`. -/
def maybeContainerEvalEquiv (X : Type w) : maybeContainer.evalObj X ≃ Option X where
  toFun | ⟨Sum.inl _, _⟩ => none | ⟨Sum.inr _, f⟩ => some (f PUnit.unit)
  invFun | none => ⟨Sum.inl PUnit.unit, PEmpty.elim⟩ | some x => ⟨Sum.inr PUnit.unit, fun _ ↦ x⟩
  left_inv
    | ⟨Sum.inl ⟨⟩, _⟩ => Sigma.ext rfl (heq_of_eq (funext fun e ↦ e.elim))
    | ⟨Sum.inr ⟨⟩, _⟩ => Sigma.ext rfl (heq_of_eq (funext fun ⟨⟩ ↦ rfl))
  right_inv | none => rfl | some _ => rfl

/-- Positive witness: `∂(1 + y) ≅ 1` in `UnaryContainer.{0}`. -/
def derivMaybeContainerIso : containerDeriv maybeContainer ≅ term.{0, 0} :=
  isoMk
    ⟨fun _ ↦ PUnit.unit, fun _ ↦ ⟨Sum.inr PUnit.unit, PUnit.unit⟩,
     fun | ⟨Sum.inl _, e⟩ => e.elim | ⟨Sum.inr ⟨⟩, ⟨⟩⟩ => rfl, fun ⟨⟩ ↦ rfl⟩
    fun
      | ⟨Sum.inl _, e⟩ => e.elim
      | ⟨Sum.inr ⟨⟩, ⟨⟩⟩ =>
        { toFun := PEmpty.elim, invFun := fun ⟨⟨⟩, hp⟩ ↦ False.elim (hp rfl)
          left_inv := fun e ↦ e.elim, right_inv := fun ⟨⟨⟩, hp⟩ ↦ False.elim (hp rfl) }

/-- The `List` unary container `Σ n : ℕ, y^n` on `Type 0`. -/
@[expose] def listContainer : UnaryContainer.{0} := ⟨ℕ, Fin⟩

/-- Evaluation of `listContainer` at `X` is canonically equivalent to `List X`. -/
def listContainerEvalEquiv (X : Type w) : listContainer.evalObj X ≃ List X :=
  (List.equivSigmaTuple (α := X)).symm

/-- Binary-tree polynomial container `1 + y × y` on `Type 0`. -/
@[expose] def binaryTreeContainer : UnaryContainer.{0} :=
  term.{0, 0}.coprod (yon.{0, 0}.prod yon.{0, 0})

/-- Leaf element in `ContainerWType binaryTreeContainer`. -/
@[expose] def binaryTreeLeaf : ContainerWType binaryTreeContainer :=
  WType.mk (Sum.inl PUnit.unit) PEmpty.elim

/-- Internal binary node constructor in `ContainerWType binaryTreeContainer`. -/
@[expose] def binaryTreeNode (l r : ContainerWType binaryTreeContainer) :
    ContainerWType binaryTreeContainer :=
  WType.mk (Sum.inr (PUnit.unit, PUnit.unit)) (Sum.elim (fun _ ↦ l) (fun _ ↦ r))

/-- Nonemptiness witness for the binary-tree `W`-type. -/
theorem nonempty_containerWType_binaryTree : Nonempty (ContainerWType binaryTreeContainer) :=
  ⟨binaryTreeNode binaryTreeLeaf binaryTreeLeaf⟩

/-- Positive witness: `∂(y × y) ≅ y + y` in `UnaryContainer.{0}`. -/
def derivYonProdYonIso :
    containerDeriv (yon.{0, 0}.prod yon.{0, 0}) ≅ yon.{0, 0}.coprod yon.{0, 0} :=
  let hprod := containerDerivProdIso yon.{0, 0} yon.{0, 0}
  let hrhs :
      ((containerDeriv yon.{0, 0}).prod yon.{0, 0}).coprod
          (yon.{0, 0}.prod (containerDeriv yon.{0, 0})) ≅ yon.{0, 0}.coprod yon.{0, 0} :=
    isoMk
      { toFun := fun | Sum.inl _ => Sum.inl PUnit.unit | Sum.inr _ => Sum.inr PUnit.unit
        invFun := fun
          | Sum.inl _ => Sum.inl (⟨PUnit.unit, PUnit.unit⟩, PUnit.unit)
          | Sum.inr _ => Sum.inr (PUnit.unit, ⟨PUnit.unit, PUnit.unit⟩)
        left_inv := fun | Sum.inl (⟨⟨⟩, ⟨⟩⟩, ⟨⟩) => rfl | Sum.inr (⟨⟩, ⟨⟨⟩, ⟨⟩⟩) => rfl
        right_inv := fun | Sum.inl ⟨⟩ => rfl | Sum.inr ⟨⟩ => rfl }
      fun c ↦ by
        rcases c with ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩ | ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩ <;> simp only [Equiv.coe_fn_mk]
        · exact
            { toFun := fun _ ↦ Sum.inr PUnit.unit
              invFun := fun | Sum.inl ⟨⟨⟩, hp⟩ => False.elim (hp rfl) | Sum.inr ⟨⟩ => PUnit.unit
              left_inv := fun ⟨⟩ ↦ rfl
              right_inv := fun | Sum.inl ⟨⟨⟩, hp⟩ => False.elim (hp rfl) | Sum.inr ⟨⟩ => rfl }
        · exact
            { toFun := fun _ ↦ Sum.inl PUnit.unit
              invFun := fun | Sum.inl ⟨⟩ => PUnit.unit | Sum.inr ⟨⟨⟩, hq⟩ => False.elim (hq rfl)
              left_inv := fun ⟨⟩ ↦ rfl
              right_inv := fun | Sum.inl ⟨⟩ => rfl | Sum.inr ⟨⟨⟩, hq⟩ => False.elim (hq rfl) }
  hprod ≪≫ hrhs

/-- Positive witness: `∂(1 + y × y) ≅ y + y` (one-hole zipper context for binary trees). -/
def derivBinaryTreeIso :
    containerDeriv binaryTreeContainer ≅ yon.{0, 0}.coprod yon.{0, 0} :=
  let hsum := containerDerivCoprodIso term.{0, 0} (yon.{0, 0}.prod yon.{0, 0})
  let hinit : (containerDeriv term.{0, 0}).coprod
        (containerDeriv (yon.{0, 0}.prod yon.{0, 0})) ≅
      containerDeriv (yon.{0, 0}.prod yon.{0, 0}) :=
    isoMk
      ⟨fun | Sum.inl ⟨_, e⟩ => e.elim | Sum.inr x => x, Sum.inr,
       fun | Sum.inl ⟨_, e⟩ => e.elim | Sum.inr _ => rfl, fun _ ↦ rfl⟩
      fun | Sum.inl ⟨_, e⟩ => e.elim | Sum.inr _ => Equiv.refl _
  hsum ≪≫ hinit ≪≫ derivYonProdYonIso

/-- Negative `W`-type witness: the identity container `yon` has an empty `W`-type. -/
theorem isEmpty_containerWType_yon : IsEmpty (ContainerWType yon.{0, 0}) :=
  ⟨fun w ↦ WType.recOn w fun _ _ ih ↦ ih PUnit.unit⟩

/-- Negative witness: `∂y ≇ 0`. -/
theorem not_nonempty_iso_deriv_yon_init : ¬ Nonempty (containerDeriv yon.{0, 0} ≅ init.{0, 0}) := by
  rintro ⟨e⟩; exact ((posEquivOfIso e) ⟨PUnit.unit, PUnit.unit⟩).elim

/-- Negative witness: `∂(y × y) ≇ y`. -/
theorem not_nonempty_iso_deriv_square_yon :
    ¬ Nonempty (containerDeriv (yon.{0, 0}.prod yon.{0, 0}) ≅ yon.{0, 0}) := by
  rintro ⟨e⟩
  let f := posEquivOfIso (derivYonProdYonIso.symm ≪≫ e)
  have h : (Sum.inl PUnit.unit : (yon.{0, 0}.coprod yon.{0, 0}).pos) = Sum.inr PUnit.unit :=
    f.injective (PUnit.ext _ _)
  cases h

/-- Negative witness: `listContainer ≇ binaryTreeContainer`. -/
theorem not_nonempty_iso_listContainer_binaryTreeContainer :
    ¬ Nonempty (listContainer ≅ binaryTreeContainer) := by
  rintro ⟨e⟩; let f := posEquivOfIso e
  rcases h0 : f (0 : ℕ) with ⟨⟩ | ⟨⟨⟩, ⟨⟩⟩ <;> rcases h1 : f (1 : ℕ) with ⟨⟩ | ⟨⟨⟩, ⟨⟩⟩ <;>
  rcases h2 : f (2 : ℕ) with ⟨⟩ | ⟨⟨⟩, ⟨⟩⟩
  all_goals first
    | exact absurd (f.injective (h0.trans h1.symm)) (by decide : (0 : ℕ) ≠ 1)
    | exact absurd (f.injective (h0.trans h2.symm)) (by decide : (0 : ℕ) ≠ 2)
    | exact absurd (f.injective (h1.trans h2.symm)) (by decide : (1 : ℕ) ≠ 2)

/-- The 5-element modular non-distributive diamond lattice `M₃`, serving as a negative witness for
`IsDistributiveCategory` that still satisfies initial annihilation `⊥_ ≅ X ⨯ ⊥_`. -/
inductive Diamond5 : Type | bot | a | b | c | top deriving DecidableEq

namespace Diamond5

/-- Order relation on `Diamond5`. -/
@[expose] def leBool : Diamond5 → Diamond5 → Bool
  | .bot, _ => true | _, .top => true | .a, .a => true | .b, .b => true | .c, .c => true
  | _, _ => false

/-- Meet (infimum) operation on `Diamond5`. -/
@[expose] def infOp : Diamond5 → Diamond5 → Diamond5
  | .top, y => y | x, .top => x | .a, .a => .a | .b, .b => .b | .c, .c => .c | _, _ => .bot

/-- Join (supremum) operation on `Diamond5`. -/
@[expose] def supOp : Diamond5 → Diamond5 → Diamond5
  | .bot, y => y | x, .bot => x | .a, .a => .a | .b, .b => .b | .c, .c => .c | _, _ => .top

/-- Thin category structure on `Diamond5` with morphisms given by `leBool x y = true`. -/
instance instCategory : Category.{0} Diamond5 where
  Hom x y := PLift (leBool x y = true)
  id x := ⟨by cases x <;> rfl⟩
  comp {x y z} f g := ⟨by cases x <;> cases y <;> cases z <;> cases f.down <;> cases g.down <;> rfl⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private lemma hom_subsingleton {x y : Diamond5} : Subsingleton (x ⟶ y) := ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩

private def infLimitCone (x y : Diamond5) : LimitCone (pair x y) where
  cone := BinaryFan.mk (⟨by cases x <;> cases y <;> rfl⟩ : infOp x y ⟶ x)
    (⟨by cases x <;> cases y <;> rfl⟩ : infOp x y ⟶ y)
  isLimit := BinaryFan.IsLimit.mk _
    (fun {T} f g ↦ ⟨by cases T <;> cases x <;> cases y <;> cases f.down <;> cases g.down <;> rfl⟩)
    (fun _ _ ↦ hom_subsingleton.elim _ _) (fun _ _ ↦ hom_subsingleton.elim _ _)
    (fun _ _ _ _ _ ↦ hom_subsingleton.elim _ _)

private def supColimitCocone (x y : Diamond5) : ColimitCocone (pair x y) where
  cocone := BinaryCofan.mk (⟨by cases x <;> cases y <;> rfl⟩ : x ⟶ supOp x y)
    (⟨by cases x <;> cases y <;> rfl⟩ : y ⟶ supOp x y)
  isColimit := BinaryCofan.IsColimit.mk _
    (fun {T} f g ↦ ⟨by cases T <;> cases x <;> cases y <;> cases f.down <;> cases g.down <;> rfl⟩)
    (fun _ _ ↦ hom_subsingleton.elim _ _) (fun _ _ ↦ hom_subsingleton.elim _ _)
    (fun _ _ _ _ _ ↦ hom_subsingleton.elim _ _)

/-- `Diamond5` has finite products given by `infOp` and `top`. -/
instance instHasFiniteProducts : HasFiniteProducts Diamond5 := by
  have : HasTerminal Diamond5 := @hasTerminal_of_unique Diamond5 _ .top
    (fun x ↦ ⟨⟨by cases x <;> rfl⟩⟩) fun _ ↦ hom_subsingleton
  have : HasBinaryProducts Diamond5 :=
    have : ∀ x y : Diamond5, HasLimit (pair x y) := fun x y ↦ HasLimit.mk (infLimitCone x y)
    hasBinaryProducts_of_hasLimit_pair Diamond5
  exact hasFiniteProducts_of_has_binary_and_terminal

/-- `Diamond5` has finite coproducts given by `supOp` and `bot`. -/
instance instHasFiniteCoproducts : HasFiniteCoproducts Diamond5 := by
  have : HasInitial Diamond5 := @hasInitial_of_unique Diamond5 _ .bot
    (fun x ↦ ⟨⟨by cases x <;> rfl⟩⟩) fun _ ↦ hom_subsingleton
  have : HasBinaryCoproducts Diamond5 :=
    have : ∀ x y : Diamond5, HasColimit (pair x y) := fun x y ↦ HasColimit.mk (supColimitCocone x y)
    hasBinaryCoproducts_of_hasColimit_pair Diamond5
  exact hasFiniteCoproducts_of_has_binary_and_initial

/-- In `Diamond5`, initial annihilation `initialProdComparison` IS an isomorphism for every object,
separating the two axioms of `IsDistributiveCategory`. -/
theorem isIso_initialProdComparison (x : Diamond5) : IsIso (initialProdComparison x) :=
  ⟨⟨Limits.prod.snd, hom_subsingleton.elim _ _, hom_subsingleton.elim _ _⟩⟩

end Diamond5

/-- Negative witness: `Diamond5` is NOT a distributive category because `a ⊓ (b ⊔ c) = a ≠ bot =
(a ⊓ b) ⊔ (a ⊓ c)`. -/
theorem not_isDistributiveCategory_diamond5 : ¬ IsDistributiveCategory Diamond5 := by
  intro h; have hiso := h.isIso_distribLeftComparison Diamond5.a Diamond5.b Diamond5.c
  let ebc := (colimit.isColimit (pair Diamond5.b Diamond5.c)).coconePointUniqueUpToIso
    (Diamond5.supColimitCocone Diamond5.b Diamond5.c).isColimit
  let eab := (limit.isLimit (pair Diamond5.a Diamond5.b)).conePointUniqueUpToIso
    (Diamond5.infLimitCone Diamond5.a Diamond5.b).isLimit
  let eac := (limit.isLimit (pair Diamond5.a Diamond5.c)).conePointUniqueUpToIso
    (Diamond5.infLimitCone Diamond5.a Diamond5.c).isLimit
  let f : Diamond5.a ⟶ Diamond5.a ⨯ (Diamond5.b ⨿ Diamond5.c) :=
    Limits.prod.lift (𝟙 Diamond5.a) (⟨rfl⟩ ≫ ebc.inv)
  let g := Limits.coprod.desc eab.hom eac.hom
  exact Bool.false_ne_true
    (f ≫ inv (distribLeftComparison Diamond5.a Diamond5.b Diamond5.c) ≫ g).down

/-- General negative criterion: any category with finite products and coproducts admitting a
morphism `⊤_ C ⟶ ⊥_ C` (hence a zero object) and a pair of distinct morphisms `f ≠ g : X ⟶ Y`
fails `IsDistributiveCategory` (violating `isIso_initialProdComparison`). -/
theorem not_isDistributiveCategory_of_zero_nontrivial {C : Type u} [Category.{v} C]
    [HasFiniteProducts C] [HasFiniteCoproducts C]
    (t : ⊤_ C ⟶ ⊥_ C) {X Y : C} (f g : X ⟶ Y) (hfg : f ≠ g) : ¬ IsDistributiveCategory C := by
  intro h
  have := h.isIso_initialProdComparison X
  have e0 : ⊥_ C ≅ ⊤_ C :=
    { hom := Limits.initial.to (⊤_ C), inv := t, hom_inv_id := Limits.initial.hom_ext _ _,
      inv_hom_id := Limits.terminal.hom_ext _ _ }
  have eX : ⊥_ C ≅ X :=
    asIso (initialProdComparison X) ≪≫ Limits.prod.mapIso (Iso.refl X) e0 ≪≫
      Limits.prod.rightUnitor X
  exact hfg ((Limits.initialIsInitial.ofIso eX).hom_ext f g)

end PaperLib.Data.ContainerLeviKostka
