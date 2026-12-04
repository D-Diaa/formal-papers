module

public import PaperLib.CategoryTheory.Bicategory.ColaxAdjunction

/-!
# Pseudomonads, 2-Monads, and Colax Algebras

This module develops pseudomonads and strict 2-monads on bicategories and strict 2-categories
(Street 1972; Marmolejo 1997; Lack 2000), their colax, normal, pseudo, and strict algebras, their
lax, colax, pseudo, and strict algebra morphisms, algebra 2-cells, and the induced algebra
bicategory `ColaxAlgLaxCat P` (`Colax-P-Alg_l`) and strict 2-category `StrictAlgStrictCat M`
(`M-Alg_s`), together with a concrete non-degenerate colax algebra witness in `Cat.{0, 0}`.

## Main declarations

* `CategoryTheory.Bicategory.Pseudomonad`: pseudomonads `(T, mul, unit, mu, beta, eta)` on a
  bicategory `K` with modification naturality and associativity/unit coherence.
* `CategoryTheory.Bicategory.TwoMonad`, `CategoryTheory.Bicategory.TwoMonad.id`,
  `CategoryTheory.Bicategory.TwoMonad.toPseudomonad`: strict 2-monads on a strict 2-category `K`,
  the identity 2-monad, and the canonical embedding into pseudomonads.
* `CategoryTheory.Bicategory.Pseudomonad.ColaxAlgebra`,
  `CategoryTheory.Bicategory.Pseudomonad.ColaxAlgebra.IsNormal`,
  `CategoryTheory.Bicategory.Pseudomonad.ColaxAlgebra.IsPseudo`: colax algebras `(A, a, γ, ι)` for a
  pseudomonad and the predicates for normal and pseudo algebras.
* `CategoryTheory.Bicategory.Pseudomonad.LaxAlgebraHom`,
  `CategoryTheory.Bicategory.Pseudomonad.LaxAlgebraHom.IsPseudo`,
  `CategoryTheory.Bicategory.Pseudomonad.ColaxAlgebraHom`,
  `CategoryTheory.Bicategory.Pseudomonad.AlgebraTwoCell`: lax, pseudo, and colax morphisms between
  colax algebras, and algebra 2-cells.
* `CategoryTheory.Bicategory.Pseudomonad.LaxAlgebraHom.id`,
  `CategoryTheory.Bicategory.Pseudomonad.LaxAlgebraHom.comp`,
  `CategoryTheory.Bicategory.Pseudomonad.ColaxAlgLaxCat`,
  `CategoryTheory.Bicategory.Pseudomonad.ColaxAlgLaxCat.instBicategory`,
  `CategoryTheory.Bicategory.Pseudomonad.ColaxAlgLaxCat.instStrict`: identity and composition of
  lax algebra morphisms and the bicategory `Colax-P-Alg_l` (strict whenever `K` is strict).
* `CategoryTheory.Bicategory.TwoMonad.StrictAlgebra`,
  `CategoryTheory.Bicategory.TwoMonad.StrictAlgebra.toColaxAlgebra`,
  `CategoryTheory.Bicategory.TwoMonad.StrictAlgebra.free`,
  `CategoryTheory.Bicategory.TwoMonad.StrictAlgebraHom`,
  `CategoryTheory.Bicategory.TwoMonad.StrictAlgStrictCat`,
  `CategoryTheory.Bicategory.TwoMonad.StrictAlgStrictCat.instBicategory`,
  `CategoryTheory.Bicategory.TwoMonad.StrictAlgStrictCat.instStrict`: strict algebras, free strict
  algebras, strict morphisms, and the strict 2-category `M-Alg_s`.
* `CategoryTheory.Bicategory.exists_nontrivial_colaxAlgebra`: concrete colax algebra on `Cat.{0, 0}`
  with non-invertible counitor.
-/

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Category CategoryTheory.Bicategory
open scoped Bicategory

namespace CategoryTheory.Bicategory

/-! ### Pseudomonads -/

section Pseudomonad

/-- A *pseudomonad* `(T, mul, unit, mu, beta, eta)` on a bicategory `K` (Marmolejo 1997; Lack 2000)
consists of an endopseudofunctor `T : K ⥤ᵖ K`, strong transformations `mul : T.comp T ⟶ T` and
`unit : id K ⟶ T`, and invertible modification components `mu`, `beta`, `eta` satisfying
modification naturality and the associativity and unit coherence axioms. -/
structure Pseudomonad (K : Type u) [Bicategory.{w, v} K] where
  /-- Underlying endopseudofunctor `T : K ⥤ᵖ K`. -/
  T : K ⥤ᵖ K
  /-- Multiplication strong transformation `m : T ∘ T ⇒ T`. -/
  mul : Pseudofunctor.StrongTrans (T.comp T) T
  /-- Unit strong transformation `i : Id_K ⇒ T`. -/
  unit : Pseudofunctor.StrongTrans (Pseudofunctor.id K) T
  /-- Associator 2-isomorphism `μ_A : T(m_A) ≫ m_A ≅ m_{TA} ≫ m_A`. -/
  mu (A : K) :
    T.map (mul.app A : T.obj (T.obj A) ⟶ T.obj A) ≫ (mul.app A : T.obj (T.obj A) ⟶ T.obj A) ≅
      (mul.app (T.obj A) : T.obj (T.obj (T.obj A)) ⟶ T.obj (T.obj A)) ≫
        (mul.app A : T.obj (T.obj A) ⟶ T.obj A)
  /-- Modification naturality of `μ` in `f : A ⟶ B`. -/
  mu_naturality {A B : K} (f : A ⟶ B) :
    (α_ (T.map (T.map (T.map f)))
        (T.map (mul.app B : T.obj (T.obj B) ⟶ T.obj B))
        (mul.app B : T.obj (T.obj B) ⟶ T.obj B)).inv ≫
      ((T.mapComp (T.map (T.map f)) (mul.app B : T.obj (T.obj B) ⟶ T.obj B)).inv ≫
          T.map₂ (mul.naturality f).hom ≫
          (T.mapComp (mul.app A : T.obj (T.obj A) ⟶ T.obj A) (T.map f)).hom) ▷
        (mul.app B : T.obj (T.obj B) ⟶ T.obj B) ≫
      (α_ (T.map (mul.app A : T.obj (T.obj A) ⟶ T.obj A)) (T.map (T.map f))
        (mul.app B : T.obj (T.obj B) ⟶ T.obj B)).hom ≫
      T.map (mul.app A : T.obj (T.obj A) ⟶ T.obj A) ◁ (mul.naturality f).hom ≫
      (α_ (T.map (mul.app A : T.obj (T.obj A) ⟶ T.obj A))
        (mul.app A : T.obj (T.obj A) ⟶ T.obj A) (T.map f)).inv ≫
      (mu A).hom ▷ T.map f =
    T.map (T.map (T.map f)) ◁ (mu B).hom ≫
      (α_ (T.map (T.map (T.map f)))
        (mul.app (T.obj B) : T.obj (T.obj (T.obj B)) ⟶ T.obj (T.obj B))
        (mul.app B : T.obj (T.obj B) ⟶ T.obj B)).inv ≫
      (mul.naturality (T.map f)).hom ▷ (mul.app B : T.obj (T.obj B) ⟶ T.obj B) ≫
      (α_ (mul.app (T.obj A) : T.obj (T.obj (T.obj A)) ⟶ T.obj (T.obj A))
        (T.map (T.map f)) (mul.app B : T.obj (T.obj B) ⟶ T.obj B)).hom ≫
      (mul.app (T.obj A) : T.obj (T.obj (T.obj A)) ⟶ T.obj (T.obj A)) ◁
        (mul.naturality f).hom ≫
      (α_ (mul.app (T.obj A) : T.obj (T.obj (T.obj A)) ⟶ T.obj (T.obj A))
        (mul.app A : T.obj (T.obj A) ⟶ T.obj A) (T.map f)).inv := by cat_disch
  /-- Left unit 2-isomorphism `β_A : i_{TA} ≫ m_A ≅ 𝟙_{TA}`. -/
  beta (A : K) :
    (unit.app (T.obj A) : T.obj A ⟶ T.obj (T.obj A)) ≫
      (mul.app A : T.obj (T.obj A) ⟶ T.obj A) ≅ 𝟙 (T.obj A)
  /-- Modification naturality of `β` in `f : A ⟶ B`. -/
  beta_naturality {A B : K} (f : A ⟶ B) :
    (α_ (T.map f) (unit.app (T.obj B) : T.obj B ⟶ T.obj (T.obj B))
        (mul.app B : T.obj (T.obj B) ⟶ T.obj B)).inv ≫
      (unit.naturality (T.map f)).hom ▷ (mul.app B : T.obj (T.obj B) ⟶ T.obj B) ≫
      (α_ (unit.app (T.obj A) : T.obj A ⟶ T.obj (T.obj A)) (T.map (T.map f))
        (mul.app B : T.obj (T.obj B) ⟶ T.obj B)).hom ≫
      (unit.app (T.obj A) : T.obj A ⟶ T.obj (T.obj A)) ◁ (mul.naturality f).hom ≫
      (α_ (unit.app (T.obj A) : T.obj A ⟶ T.obj (T.obj A))
        (mul.app A : T.obj (T.obj A) ⟶ T.obj A) (T.map f)).inv ≫
      (beta A).hom ▷ T.map f ≫ (λ_ (T.map f)).hom =
    T.map f ◁ (beta B).hom ≫ (ρ_ (T.map f)).hom := by cat_disch
  /-- Right unit 2-isomorphism `η_A : 𝟙_{TA} ≅ T(i_A) ≫ m_A`. -/
  eta (A : K) :
    𝟙 (T.obj A) ≅
      T.map (unit.app A : A ⟶ T.obj A) ≫ (mul.app A : T.obj (T.obj A) ⟶ T.obj A)
  /-- Modification naturality of `η` in `f : A ⟶ B`. -/
  eta_naturality {A B : K} (f : A ⟶ B) :
    (ρ_ (T.map f)).inv ≫ T.map f ◁ (eta B).hom ≫
      (α_ (T.map f) (T.map (unit.app B : B ⟶ T.obj B))
        (mul.app B : T.obj (T.obj B) ⟶ T.obj B)).inv ≫
      ((T.mapComp f (unit.app B : B ⟶ T.obj B)).inv ≫
          T.map₂ (unit.naturality f).hom ≫
          (T.mapComp (unit.app A : A ⟶ T.obj A) (T.map f)).hom) ▷
        (mul.app B : T.obj (T.obj B) ⟶ T.obj B) ≫
      (α_ (T.map (unit.app A : A ⟶ T.obj A)) (T.map (T.map f))
        (mul.app B : T.obj (T.obj B) ⟶ T.obj B)).hom ≫
      T.map (unit.app A : A ⟶ T.obj A) ◁ (mul.naturality f).hom =
    (λ_ (T.map f)).inv ≫ (eta A).hom ▷ T.map f ≫
      (α_ (T.map (unit.app A : A ⟶ T.obj A))
        (mul.app A : T.obj (T.obj A) ⟶ T.obj A) (T.map f)).hom := by cat_disch
  /-- Associativity coherence pentagon on `T^4 A ⟶ T A`. -/
  assoc_coherence (A : K) :
    ((T.mapComp (T.map (mul.app A : T.obj (T.obj A) ⟶ T.obj A))
          (mul.app A : T.obj (T.obj A) ⟶ T.obj A)).inv ≫
        T.map₂ (mu A).hom ≫
        (T.mapComp (mul.app (T.obj A) : T.obj (T.obj (T.obj A)) ⟶ T.obj (T.obj A))
          (mul.app A : T.obj (T.obj A) ⟶ T.obj A)).hom) ▷
      (mul.app A : T.obj (T.obj A) ⟶ T.obj A) ≫
      (α_ (T.map (mul.app (T.obj A) : T.obj (T.obj (T.obj A)) ⟶ T.obj (T.obj A)))
        (T.map (mul.app A : T.obj (T.obj A) ⟶ T.obj A))
        (mul.app A : T.obj (T.obj A) ⟶ T.obj A)).hom ≫
      T.map (mul.app (T.obj A) : T.obj (T.obj (T.obj A)) ⟶ T.obj (T.obj A)) ◁ (mu A).hom ≫
      (α_ (T.map (mul.app (T.obj A) : T.obj (T.obj (T.obj A)) ⟶ T.obj (T.obj A)))
        (mul.app (T.obj A) : T.obj (T.obj (T.obj A)) ⟶ T.obj (T.obj A))
        (mul.app A : T.obj (T.obj A) ⟶ T.obj A)).inv ≫
      (mu (T.obj A)).hom ▷ (mul.app A : T.obj (T.obj A) ⟶ T.obj A) =
    (α_ (T.map (T.map (mul.app A : T.obj (T.obj A) ⟶ T.obj A)))
        (T.map (mul.app A : T.obj (T.obj A) ⟶ T.obj A))
        (mul.app A : T.obj (T.obj A) ⟶ T.obj A)).hom ≫
      T.map (T.map (mul.app A : T.obj (T.obj A) ⟶ T.obj A)) ◁ (mu A).hom ≫
      (α_ (T.map (T.map (mul.app A : T.obj (T.obj A) ⟶ T.obj A)))
        (mul.app (T.obj A) : T.obj (T.obj (T.obj A)) ⟶ T.obj (T.obj A))
        (mul.app A : T.obj (T.obj A) ⟶ T.obj A)).inv ≫
      (mul.naturality (mul.app A : T.obj (T.obj A) ⟶ T.obj A)).hom ▷
        (mul.app A : T.obj (T.obj A) ⟶ T.obj A) ≫
      (α_ (mul.app (T.obj (T.obj A)) :
          T.obj (T.obj (T.obj (T.obj A))) ⟶ T.obj (T.obj (T.obj A)))
        (T.map (mul.app A : T.obj (T.obj A) ⟶ T.obj A))
        (mul.app A : T.obj (T.obj A) ⟶ T.obj A)).hom ≫
      (mul.app (T.obj (T.obj A)) :
          T.obj (T.obj (T.obj (T.obj A))) ⟶ T.obj (T.obj (T.obj A))) ◁ (mu A).hom ≫
      (α_ (mul.app (T.obj (T.obj A)) :
          T.obj (T.obj (T.obj (T.obj A))) ⟶ T.obj (T.obj (T.obj A)))
        (mul.app (T.obj A) : T.obj (T.obj (T.obj A)) ⟶ T.obj (T.obj A))
        (mul.app A : T.obj (T.obj A) ⟶ T.obj A)).inv := by cat_disch
  /-- Unit coherence identity on `T^2 A ⟶ T A`. -/
  unit_coherence (A : K) :
    (α_ (T.map (unit.app (T.obj A) : T.obj A ⟶ T.obj (T.obj A)))
        (T.map (mul.app A : T.obj (T.obj A) ⟶ T.obj A))
        (mul.app A : T.obj (T.obj A) ⟶ T.obj A)).hom ≫
      T.map (unit.app (T.obj A) : T.obj A ⟶ T.obj (T.obj A)) ◁ (mu A).hom ≫
      (α_ (T.map (unit.app (T.obj A) : T.obj A ⟶ T.obj (T.obj A)))
        (mul.app (T.obj A) : T.obj (T.obj (T.obj A)) ⟶ T.obj (T.obj A))
        (mul.app A : T.obj (T.obj A) ⟶ T.obj A)).inv =
    ((T.mapComp (unit.app (T.obj A) : T.obj A ⟶ T.obj (T.obj A))
          (mul.app A : T.obj (T.obj A) ⟶ T.obj A)).inv ≫
        T.map₂ (beta A).hom ≫ (T.mapId (T.obj A)).hom ≫ (eta (T.obj A)).hom) ▷
      (mul.app A : T.obj (T.obj A) ⟶ T.obj A) := by cat_disch

namespace Pseudomonad

variable {K : Type u} [Bicategory.{w, v} K] (P : Pseudomonad K)

/-- Reducible multiplication component `P.T.obj (P.T.obj A) ⟶ P.T.obj A`. -/
abbrev mulApp (A : K) : P.T.obj (P.T.obj A) ⟶ P.T.obj A := P.mul.app A

/-- Reducible unit component `A ⟶ P.T.obj A`. -/
abbrev unitApp (A : K) : A ⟶ P.T.obj A := P.unit.app A

/-- Reducible multiplication naturality 2-isomorphism `T(T(f)) ≫ m_B ≅ m_A ≫ T(f)`. -/
abbrev mulNat {A B : K} (f : A ⟶ B) :
    P.T.map (P.T.map f) ≫ P.mulApp B ≅ P.mulApp A ≫ P.T.map f :=
  P.mul.naturality f

/-- Reducible unit naturality 2-isomorphism `f ≫ i_B ≅ i_A ≫ T(f)`. -/
abbrev unitNat {A B : K} (f : A ⟶ B) :
    f ≫ P.unitApp B ≅ P.unitApp A ≫ P.T.map f :=
  P.unit.naturality f

/-! ### Colax Algebras, Morphisms, and Algebra 2-Cells -/

/-- A *colax algebra* `(A, a, γ, ι)` for a pseudomonad `P` consists of a carrier `A : K`, an
action 1-morphism `act : P.T.obj A ⟶ A`, a coassociator `coassoc : m_A ≫ a ⟶ T(a) ≫ a`, and a
counitor `counitor : i_A ≫ a ⟶ 𝟙 A` satisfying coassociativity and left/right counitality. -/
structure ColaxAlgebra where
  /-- Underlying object `A : K`. -/
  carrier : K
  /-- Structure 1-morphism `a : T A ⟶ A`. -/
  act : P.T.obj carrier ⟶ carrier
  /-- Coassociator 2-cell `γ : m_A ≫ a ⟶ T(a) ≫ a`. -/
  coassoc : P.mulApp carrier ≫ act ⟶ P.T.map act ≫ act
  /-- Counitor 2-cell `ι : i_A ≫ a ⟶ 𝟙 A`. -/
  counitor : P.unitApp carrier ≫ act ⟶ 𝟙 carrier
  /-- Coassociativity coherence identity on `(T^3 A ⟶ A)`. -/
  coassoc_coherence :
    (P.mu carrier).inv ▷ act ≫
        (α_ (P.T.map (P.mulApp carrier)) (P.mulApp carrier) act).hom ≫
        P.T.map (P.mulApp carrier) ◁ coassoc ≫
        (α_ (P.T.map (P.mulApp carrier)) (P.T.map act) act).inv ≫
        ((P.T.mapComp (P.mulApp carrier) act).inv ≫ P.T.map₂ coassoc ≫
          (P.T.mapComp (P.T.map act) act).hom) ▷ act =
      (α_ (P.mulApp (P.T.obj carrier)) (P.mulApp carrier) act).hom ≫
        P.mulApp (P.T.obj carrier) ◁ coassoc ≫
        (α_ (P.mulApp (P.T.obj carrier)) (P.T.map act) act).inv ≫
        (P.mulNat act).inv ▷ act ≫
        (α_ (P.T.map (P.T.map act)) (P.mulApp carrier) act).hom ≫
        P.T.map (P.T.map act) ◁ coassoc ≫
        (α_ (P.T.map (P.T.map act)) (P.T.map act) act).inv := by cat_disch
  /-- Left counitality identity on `T A ⟶ A`. -/
  left_counit :
    (λ_ act).inv ≫ (P.eta carrier).hom ▷ act ≫
        (α_ (P.T.map (P.unitApp carrier)) (P.mulApp carrier) act).hom ≫
        P.T.map (P.unitApp carrier) ◁ coassoc ≫
        (α_ (P.T.map (P.unitApp carrier)) (P.T.map act) act).inv ≫
        ((P.T.mapComp (P.unitApp carrier) act).inv ≫ P.T.map₂ counitor ≫
          (P.T.mapId carrier).hom) ▷ act ≫
        (λ_ act).hom = 𝟙 act := by cat_disch
  /-- Right counitality identity on `T A ⟶ A`. -/
  right_counit :
    (λ_ act).inv ≫ (P.beta carrier).inv ▷ act ≫
        (α_ (P.unitApp (P.T.obj carrier)) (P.mulApp carrier) act).hom ≫
        P.unitApp (P.T.obj carrier) ◁ coassoc ≫
        (α_ (P.unitApp (P.T.obj carrier)) (P.T.map act) act).inv ≫
        (P.unitNat act).inv ▷ act ≫
        (α_ act (P.unitApp carrier) act).hom ≫
        act ◁ counitor ≫ (ρ_ act).hom = 𝟙 act := by cat_disch

namespace ColaxAlgebra

variable {P}

/-- A colax algebra is *normal* if its counitor `ι` is an isomorphism. -/
def IsNormal (A : P.ColaxAlgebra) : Prop :=
  IsIso A.counitor

/-- A colax algebra is a *pseudo algebra* if both `γ` and `ι` are isomorphisms. -/
def IsPseudo (A : P.ColaxAlgebra) : Prop :=
  IsIso A.coassoc ∧ IsIso A.counitor

@[simp]
lemma isNormal_iff (A : P.ColaxAlgebra) : A.IsNormal ↔ IsIso A.counitor := Iff.rfl

@[simp]
lemma isPseudo_iff (A : P.ColaxAlgebra) : A.IsPseudo ↔ IsIso A.coassoc ∧ IsIso A.counitor :=
  Iff.rfl

end ColaxAlgebra

/-- A *lax morphism* `(f, f̄) : A ⇝ B` between colax `P`-algebras consists of
`hom : A.carrier ⟶ B.carrier` and `cell : P.T.map hom ≫ B.act ⟶ A.act ≫ hom` compatible with
multiplication and unit. -/
structure LaxAlgebraHom (A B : P.ColaxAlgebra) where
  /-- Underlying 1-morphism `f : A ⟶ B` in `K`. -/
  hom : A.carrier ⟶ B.carrier
  /-- Lax structure 2-cell `f̄ : T(f) ≫ b ⟶ a ≫ f`. -/
  cell : P.T.map hom ≫ B.act ⟶ A.act ≫ hom
  /-- Compatibility with multiplication (`EQD_laxmor_assoc`). -/
  mul_comm :
    (P.mulNat hom).hom ▷ B.act ≫
        (α_ (P.mulApp A.carrier) (P.T.map hom) B.act).hom ≫
        P.mulApp A.carrier ◁ cell ≫
        (α_ (P.mulApp A.carrier) A.act hom).inv ≫
        A.coassoc ▷ hom =
      (α_ (P.T.map (P.T.map hom)) (P.mulApp B.carrier) B.act).hom ≫
        P.T.map (P.T.map hom) ◁ B.coassoc ≫
        (α_ (P.T.map (P.T.map hom)) (P.T.map B.act) B.act).inv ≫
        ((P.T.mapComp (P.T.map hom) B.act).inv ≫ P.T.map₂ cell ≫
          (P.T.mapComp A.act hom).hom) ▷ B.act ≫
        (α_ (P.T.map A.act) (P.T.map hom) B.act).hom ≫
        P.T.map A.act ◁ cell ≫
        (α_ (P.T.map A.act) A.act hom).inv := by cat_disch
  /-- Compatibility with unit (`EQD_laxmor_unit`). -/
  unit_comm :
    (P.unitNat hom).hom ▷ B.act ≫
        (α_ (P.unitApp A.carrier) (P.T.map hom) B.act).hom ≫
        P.unitApp A.carrier ◁ cell ≫
        (α_ (P.unitApp A.carrier) A.act hom).inv ≫
        A.counitor ▷ hom ≫ (λ_ hom).hom =
      (α_ hom (P.unitApp B.carrier) B.act).hom ≫
        hom ◁ B.counitor ≫ (ρ_ hom).hom := by cat_disch

namespace LaxAlgebraHom

variable {P}

/-- A lax algebra morphism `(f, f̄)` is a *pseudo morphism* if `f̄` is an isomorphism. -/
def IsPseudo {A B : P.ColaxAlgebra} (f : P.LaxAlgebraHom A B) : Prop :=
  IsIso f.cell

@[simp]
lemma isPseudo_iff {A B : P.ColaxAlgebra} (f : P.LaxAlgebraHom A B) :
    f.IsPseudo ↔ IsIso f.cell := Iff.rfl

/-- Identity lax morphism on a colax `P`-algebra `A`. -/
abbrev id (A : P.ColaxAlgebra) : P.LaxAlgebraHom A A where
  hom := 𝟙 A.carrier
  cell := (P.T.mapId A.carrier).hom ▷ A.act ≫ (λ_ A.act).hom ≫ (ρ_ A.act).inv
  mul_comm := by
    have hnat :
        (P.mulNat (𝟙 A.carrier)).hom ≫ P.mulApp A.carrier ◁ (P.T.mapId A.carrier).hom =
          (P.T.map₂ (P.T.mapId A.carrier).hom ≫ (P.T.mapId (P.T.obj A.carrier)).hom) ▷
            P.mulApp A.carrier ≫
            (λ_ (P.mulApp A.carrier)).hom ≫ (ρ_ (P.mulApp A.carrier)).inv :=
      P.mul.naturality_id A.carrier
    let θ := P.T.map₂ (P.T.mapId A.carrier).hom ≫ (P.T.mapId (P.T.obj A.carrier)).hom
    calc
      _ = 𝟙 _ ⊗≫ ((P.mulNat (𝟙 A.carrier)).hom ≫
              P.mulApp A.carrier ◁ (P.T.mapId A.carrier).hom) ▷ A.act ⊗≫
            A.coassoc ▷ 𝟙 A.carrier ⊗≫ 𝟙 _ := by
            simp only [whiskerLeft_comp, comp_whiskerRight]
            bicategory
      _ = 𝟙 _ ⊗≫ (θ ▷ (P.mulApp A.carrier ≫ A.act) ≫
              𝟙 (P.T.obj (P.T.obj A.carrier)) ◁ A.coassoc) ▷ 𝟙 A.carrier ⊗≫ 𝟙 _ := by
            rw [hnat]
            simp only [θ, comp_whiskerRight]
            bicategory
      _ = 𝟙 _ ⊗≫ (P.T.map (P.T.map (𝟙 A.carrier)) ◁ A.coassoc ≫
              θ ▷ (P.T.map A.act ≫ A.act)) ▷ 𝟙 A.carrier ⊗≫ 𝟙 _ := by
            rw [whisker_exchange]
      _ = _ := by
            simp only [θ, PrelaxFunctor.map₂_comp, P.T.map₂_whisker_right, P.T.map₂_left_unitor,
              P.T.map₂_rightUnitor_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc,
              Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc]
            simp only [associator_naturality_middle_assoc, whiskerLeft_inv_hom_whiskerRight_assoc]
            bicategory
  unit_comm := by
    have hnat :
        (P.unitNat (𝟙 A.carrier)).hom ≫ P.unitApp A.carrier ◁ (P.T.mapId A.carrier).hom =
          𝟙 (𝟙 A.carrier) ▷ P.unitApp A.carrier ≫
            (λ_ (P.unitApp A.carrier)).hom ≫ (ρ_ (P.unitApp A.carrier)).inv :=
      P.unit.naturality_id A.carrier
    calc
      _ = 𝟙 _ ⊗≫ ((P.unitNat (𝟙 A.carrier)).hom ≫
              P.unitApp A.carrier ◁ (P.T.mapId A.carrier).hom) ▷ A.act ⊗≫
            A.counitor ▷ 𝟙 A.carrier ⊗≫ 𝟙 _ := by
            simp only [whiskerLeft_comp, comp_whiskerRight]
            bicategory
      _ = _ := by
            rw [hnat]
            simp only [comp_whiskerRight, id_whiskerRight]
            bicategory

/-- Composition of lax morphisms `(f, f̄) : A ⇝ B` and `(g, ḡ) : B ⇝ C`. -/
abbrev comp {A B C : P.ColaxAlgebra} (f : P.LaxAlgebraHom A B) (g : P.LaxAlgebraHom B C) :
    P.LaxAlgebraHom A C where
  hom := f.hom ≫ g.hom
  cell :=
    (P.T.mapComp f.hom g.hom).hom ▷ C.act ≫
      (α_ (P.T.map f.hom) (P.T.map g.hom) C.act).hom ≫
      P.T.map f.hom ◁ g.cell ≫
      (α_ (P.T.map f.hom) B.act g.hom).inv ≫
      f.cell ▷ g.hom ≫
      (α_ A.act f.hom g.hom).hom
  mul_comm := by
    have hmnat :
        (P.mulNat (f.hom ≫ g.hom)).hom ≫
            P.mulApp A.carrier ◁ (P.T.mapComp f.hom g.hom).hom =
          (P.T.map₂ (P.T.mapComp f.hom g.hom).hom ≫
              (P.T.mapComp (P.T.map f.hom) (P.T.map g.hom)).hom) ▷ P.mulApp C.carrier ≫
            (α_ (P.T.map (P.T.map f.hom)) (P.T.map (P.T.map g.hom)) (P.mulApp C.carrier)).hom ≫
            P.T.map (P.T.map f.hom) ◁ (P.mulNat g.hom).hom ≫
            (α_ (P.T.map (P.T.map f.hom)) (P.mulApp B.carrier) (P.T.map g.hom)).inv ≫
            (P.mulNat f.hom).hom ▷ P.T.map g.hom ≫
            (α_ (P.mulApp A.carrier) (P.T.map f.hom) (P.T.map g.hom)).hom :=
      P.mul.naturality_comp f.hom g.hom
    have hf := f.mul_comm
    have hg := g.mul_comm
    let φf := (P.T.mapComp (P.T.map f.hom) B.act).inv ≫ P.T.map₂ f.cell ≫
      (P.T.mapComp A.act f.hom).hom
    let φg := (P.T.mapComp (P.T.map g.hom) C.act).inv ≫ P.T.map₂ g.cell ≫
      (P.T.mapComp B.act g.hom).hom
    calc
      _ = 𝟙 _ ⊗≫ ((P.mulNat (f.hom ≫ g.hom)).hom ≫
              P.mulApp A.carrier ◁ (P.T.mapComp f.hom g.hom).hom) ▷ C.act ⊗≫
            P.mulApp A.carrier ◁ P.T.map f.hom ◁ g.cell ⊗≫
            P.mulApp A.carrier ◁ f.cell ▷ g.hom ⊗≫
            A.coassoc ▷ f.hom ▷ g.hom ⊗≫ 𝟙 _ := by
            simp only [whiskerLeft_comp, whiskerRight_comp, comp_whiskerRight]
            bicategory
      _ = 𝟙 _ ⊗≫ P.T.map₂ (P.T.mapComp f.hom g.hom).hom ▷ P.mulApp C.carrier ▷ C.act ⊗≫
            (P.T.mapComp (P.T.map f.hom) (P.T.map g.hom)).hom ▷ P.mulApp C.carrier ▷ C.act ⊗≫
            P.T.map (P.T.map f.hom) ◁ ((P.mulNat g.hom).hom ▷ C.act) ⊗≫
            ((P.mulNat f.hom).hom ▷ (P.T.map g.hom ≫ C.act) ≫
              (P.mulApp A.carrier ≫ P.T.map f.hom) ◁ g.cell) ⊗≫
            P.mulApp A.carrier ◁ f.cell ▷ g.hom ⊗≫
            A.coassoc ▷ f.hom ▷ g.hom ⊗≫ 𝟙 _ := by
            rw [hmnat]
            simp only [comp_whiskerRight]
            bicategory
      _ = 𝟙 _ ⊗≫ P.T.map₂ (P.T.mapComp f.hom g.hom).hom ▷ P.mulApp C.carrier ▷ C.act ⊗≫
            (P.T.mapComp (P.T.map f.hom) (P.T.map g.hom)).hom ▷ P.mulApp C.carrier ▷ C.act ⊗≫
            P.T.map (P.T.map f.hom) ◁ ((P.mulNat g.hom).hom ▷ C.act) ⊗≫
            P.T.map (P.T.map f.hom) ◁ P.mulApp B.carrier ◁ g.cell ⊗≫
            ((P.mulNat f.hom).hom ▷ B.act ≫
              (α_ (P.mulApp A.carrier) (P.T.map f.hom) B.act).hom ≫
              P.mulApp A.carrier ◁ f.cell ≫
              (α_ (P.mulApp A.carrier) A.act f.hom).inv ≫
              A.coassoc ▷ f.hom) ▷ g.hom ⊗≫ 𝟙 _ := by
            rw [← whisker_exchange]
            simp only [comp_whiskerRight]
            bicategory
      _ = 𝟙 _ ⊗≫ P.T.map₂ (P.T.mapComp f.hom g.hom).hom ▷ P.mulApp C.carrier ▷ C.act ⊗≫
            (P.T.mapComp (P.T.map f.hom) (P.T.map g.hom)).hom ▷ P.mulApp C.carrier ▷ C.act ⊗≫
            P.T.map (P.T.map f.hom) ◁
              ((P.mulNat g.hom).hom ▷ C.act ≫
                (α_ (P.mulApp B.carrier) (P.T.map g.hom) C.act).hom ≫
                P.mulApp B.carrier ◁ g.cell ≫
                (α_ (P.mulApp B.carrier) B.act g.hom).inv ≫
                B.coassoc ▷ g.hom) ⊗≫
            φf ▷ B.act ▷ g.hom ⊗≫
            P.T.map A.act ◁ f.cell ▷ g.hom ⊗≫ 𝟙 _ := by
            rw [hf]
            simp only [φf, whiskerLeft_comp, comp_whiskerRight]
            bicategory
      _ = 𝟙 _ ⊗≫ ((P.T.map₂ (P.T.mapComp f.hom g.hom).hom ≫
                (P.T.mapComp (P.T.map f.hom) (P.T.map g.hom)).hom) ▷
                  (P.mulApp C.carrier ≫ C.act) ≫
              (P.T.map (P.T.map f.hom) ≫ P.T.map (P.T.map g.hom)) ◁ C.coassoc) ⊗≫
            P.T.map (P.T.map f.hom) ◁ φg ▷ C.act ⊗≫
            ((P.T.map (P.T.map f.hom) ≫ P.T.map B.act) ◁ g.cell ≫
              φf ▷ (B.act ≫ g.hom)) ⊗≫
            P.T.map A.act ◁ f.cell ▷ g.hom ⊗≫ 𝟙 _ := by
            rw [hg]
            simp only [φg, whiskerLeft_comp, comp_whiskerRight, whiskerRight_comp]
            bicategory
      _ = 𝟙 _ ⊗≫ P.T.map (P.T.map (f.hom ≫ g.hom)) ◁ C.coassoc ⊗≫
            (P.T.map₂ (P.T.mapComp f.hom g.hom).hom ≫
              (P.T.mapComp (P.T.map f.hom) (P.T.map g.hom)).hom) ▷
              (P.T.map C.act ≫ C.act) ⊗≫
            P.T.map (P.T.map f.hom) ◁ φg ▷ C.act ⊗≫
            φf ▷ (P.T.map g.hom ≫ C.act) ⊗≫
            (P.T.map A.act ≫ P.T.map f.hom) ◁ g.cell ⊗≫
            P.T.map A.act ◁ f.cell ▷ g.hom ⊗≫ 𝟙 _ := by
            rw [whisker_exchange, ← whisker_exchange]
            bicategory
      _ = _ := by
            simp only [φf, φg, PrelaxFunctor.map₂_comp, P.T.map₂_whisker_right,
              P.T.map₂_associator, P.T.map₂_whisker_left, P.T.map₂_associator_inv,
              comp_whiskerRight, whiskerLeft_comp, whiskerRight_comp, Category.assoc,
              Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc]
            simp only [associator_naturality_middle_assoc, whiskerLeft_inv_hom_whiskerRight_assoc]
            bicategory
  unit_comm := by
    have hunat :
        (P.unitNat (f.hom ≫ g.hom)).hom ≫
            P.unitApp A.carrier ◁ (P.T.mapComp f.hom g.hom).hom =
          𝟙 (f.hom ≫ g.hom) ▷ P.unitApp C.carrier ≫
            (α_ f.hom g.hom (P.unitApp C.carrier)).hom ≫
            f.hom ◁ (P.unitNat g.hom).hom ≫
            (α_ f.hom (P.unitApp B.carrier) (P.T.map g.hom)).inv ≫
            (P.unitNat f.hom).hom ▷ P.T.map g.hom ≫
            (α_ (P.unitApp A.carrier) (P.T.map f.hom) (P.T.map g.hom)).hom :=
      P.unit.naturality_comp f.hom g.hom
    have hf := f.unit_comm
    have hg := g.unit_comm
    calc
      _ = 𝟙 _ ⊗≫ ((P.unitNat (f.hom ≫ g.hom)).hom ≫
              P.unitApp A.carrier ◁ (P.T.mapComp f.hom g.hom).hom) ▷ C.act ⊗≫
            P.unitApp A.carrier ◁ P.T.map f.hom ◁ g.cell ⊗≫
            P.unitApp A.carrier ◁ f.cell ▷ g.hom ⊗≫
            A.counitor ▷ f.hom ▷ g.hom ⊗≫ 𝟙 _ := by
            simp only [whiskerLeft_comp, whiskerRight_comp, comp_whiskerRight]
            bicategory
      _ = 𝟙 _ ⊗≫ f.hom ◁ ((P.unitNat g.hom).hom ▷ C.act) ⊗≫
            ((P.unitNat f.hom).hom ▷ (P.T.map g.hom ≫ C.act) ≫
              (P.unitApp A.carrier ≫ P.T.map f.hom) ◁ g.cell) ⊗≫
            P.unitApp A.carrier ◁ f.cell ▷ g.hom ⊗≫
            A.counitor ▷ f.hom ▷ g.hom ⊗≫ 𝟙 _ := by
            rw [hunat]
            simp only [comp_whiskerRight, id_whiskerRight]
            bicategory
      _ = 𝟙 _ ⊗≫ f.hom ◁ ((P.unitNat g.hom).hom ▷ C.act) ⊗≫
            f.hom ◁ P.unitApp B.carrier ◁ g.cell ⊗≫
            ((P.unitNat f.hom).hom ▷ B.act ≫
              (α_ (P.unitApp A.carrier) (P.T.map f.hom) B.act).hom ≫
              P.unitApp A.carrier ◁ f.cell ≫
              (α_ (P.unitApp A.carrier) A.act f.hom).inv ≫
              A.counitor ▷ f.hom ≫ (λ_ f.hom).hom) ▷ g.hom ⊗≫ 𝟙 _ := by
            rw [← whisker_exchange]
            simp only [comp_whiskerRight]
            bicategory
      _ = 𝟙 _ ⊗≫ f.hom ◁
            ((P.unitNat g.hom).hom ▷ C.act ≫
              (α_ (P.unitApp B.carrier) (P.T.map g.hom) C.act).hom ≫
              P.unitApp B.carrier ◁ g.cell ≫
              (α_ (P.unitApp B.carrier) B.act g.hom).inv ≫
              B.counitor ▷ g.hom ≫ (λ_ g.hom).hom) ⊗≫ 𝟙 _ := by
            rw [hf]
            simp only [whiskerLeft_comp, comp_whiskerRight]
            bicategory
      _ = _ := by
            rw [hg]
            simp only [whiskerLeft_comp]
            bicategory

end LaxAlgebraHom

/-- A *colax morphism* `(f, f̄)` between colax `P`-algebras reverses the direction of the structure
2-cell (`A.act ≫ hom ⟶ P.T.map hom ≫ B.act`). -/
structure ColaxAlgebraHom (A B : P.ColaxAlgebra) where
  /-- Underlying 1-morphism `f : A ⟶ B` in `K`. -/
  hom : A.carrier ⟶ B.carrier
  /-- Colax structure 2-cell `f̄ : a ≫ f ⟶ T(f) ≫ b`. -/
  cell : A.act ≫ hom ⟶ P.T.map hom ≫ B.act
  /-- Compatibility with multiplication. -/
  mul_comm :
    A.coassoc ▷ hom ≫ (α_ (P.T.map A.act) A.act hom).hom ≫
        P.T.map A.act ◁ cell ≫
        (α_ (P.T.map A.act) (P.T.map hom) B.act).inv ≫
        ((P.T.mapComp A.act hom).inv ≫ P.T.map₂ cell ≫
          (P.T.mapComp (P.T.map hom) B.act).hom) ▷ B.act ≫
        (α_ (P.T.map (P.T.map hom)) (P.T.map B.act) B.act).hom =
      (α_ (P.mulApp A.carrier) A.act hom).hom ≫
        P.mulApp A.carrier ◁ cell ≫
        (α_ (P.mulApp A.carrier) (P.T.map hom) B.act).inv ≫
        (P.mulNat hom).inv ▷ B.act ≫
        (α_ (P.T.map (P.T.map hom)) (P.mulApp B.carrier) B.act).hom ≫
        P.T.map (P.T.map hom) ◁ B.coassoc := by cat_disch
  /-- Compatibility with unit. -/
  unit_comm :
    (α_ (P.unitApp A.carrier) A.act hom).hom ≫
        P.unitApp A.carrier ◁ cell ≫
        (α_ (P.unitApp A.carrier) (P.T.map hom) B.act).inv ≫
        (P.unitNat hom).inv ▷ B.act ≫
        (α_ hom (P.unitApp B.carrier) B.act).hom ≫
        hom ◁ B.counitor ≫ (ρ_ hom).hom =
      A.counitor ▷ hom ≫ (λ_ hom).hom := by cat_disch

/-- An *algebra 2-cell* `α : f ⟹ g` between lax morphisms `f g : LaxAlgebraHom A B` is a 2-morphism
`cell₂ : f.hom ⟶ g.hom` in `K` satisfying `(T(α) ▷ b) ≫ g.cell = f.cell ≫ (a ◁ α)`. -/
@[ext]
structure AlgebraTwoCell {A B : P.ColaxAlgebra} (f g : P.LaxAlgebraHom A B) where
  /-- Underlying 2-morphism `f.hom ⟶ g.hom` in `K`. -/
  cell₂ : f.hom ⟶ g.hom
  /-- Compatibility with the lax structure 2-cells `f.cell` and `g.cell`. -/
  comm : P.T.map₂ cell₂ ▷ B.act ≫ g.cell = f.cell ≫ A.act ◁ cell₂ := by cat_disch

/-! ### Bicategory `ColaxAlgLaxCat P` (`Colax-P-Alg_l`) -/

/-- Object wrapper for the bicategory `ColaxAlgLaxCat P` (`Colax-P-Alg_l`) of colax `P`-algebras,
lax algebra morphisms, and algebra 2-cells. -/
@[ext]
structure ColaxAlgLaxCat where
  /-- Wrap a colax `P`-algebra. -/
  of ::
  /-- Underlying colax `P`-algebra. -/
  as : P.ColaxAlgebra

namespace ColaxAlgLaxCat

variable {P}

/-- `CategoryStruct` on `ColaxAlgLaxCat P`. -/
instance instCategoryStruct : CategoryStruct (ColaxAlgLaxCat P) where
  Hom A B := P.LaxAlgebraHom A.as B.as
  id A := LaxAlgebraHom.id A.as
  comp f g := f.comp g

@[simp]
lemma id_hom (A : ColaxAlgLaxCat P) : (𝟙 A : A ⟶ A).hom = 𝟙 A.as.carrier := rfl

@[simp]
lemma id_cell (A : ColaxAlgLaxCat P) :
    (𝟙 A : A ⟶ A).cell =
      (P.T.mapId A.as.carrier).hom ▷ A.as.act ≫ (λ_ A.as.act).hom ≫ (ρ_ A.as.act).inv := rfl

@[simp]
lemma comp_hom {A B C : ColaxAlgLaxCat P} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

@[simp]
lemma comp_cell {A B C : ColaxAlgLaxCat P} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).cell =
      (P.T.mapComp f.hom g.hom).hom ▷ C.as.act ≫
        (α_ (P.T.map f.hom) (P.T.map g.hom) C.as.act).hom ≫
        P.T.map f.hom ◁ g.cell ≫
        (α_ (P.T.map f.hom) B.as.act g.hom).inv ≫
        f.cell ▷ g.hom ≫
        (α_ A.as.act f.hom g.hom).hom := rfl

/-- Hom-category structure on `ColaxAlgLaxCat P`. -/
instance instCategoryHom (A B : ColaxAlgLaxCat P) : Category.{w} (A ⟶ B) where
  Hom f g := P.AlgebraTwoCell f g
  id f :=
    { cell₂ := 𝟙 f.hom
      comm := by rw [PrelaxFunctor.map₂_id, id_whiskerRight, whiskerLeft_id, id_comp, comp_id] }
  comp α β :=
    { cell₂ := α.cell₂ ≫ β.cell₂
      comm := by
        rw [PrelaxFunctor.map₂_comp, comp_whiskerRight, Category.assoc, β.comm,
          ← Category.assoc, α.comm, Category.assoc, whiskerLeft_comp] }
  id_comp α := AlgebraTwoCell.ext (Category.id_comp α.cell₂)
  comp_id α := AlgebraTwoCell.ext (Category.comp_id α.cell₂)
  assoc α β γ := AlgebraTwoCell.ext (Category.assoc α.cell₂ β.cell₂ γ.cell₂)

@[simp]
lemma id₂_cell₂ {A B : ColaxAlgLaxCat P} (f : A ⟶ B) :
    (𝟙 f : f ⟶ f).cell₂ = 𝟙 f.hom := rfl

@[simp]
lemma comp₂_cell₂ {A B : ColaxAlgLaxCat P} {f g h : A ⟶ B} (α : f ⟶ g) (β : g ⟶ h) :
    (α ≫ β).cell₂ = α.cell₂ ≫ β.cell₂ := rfl

lemma iso_inv_comm {A B : P.ColaxAlgebra} (f₁ f₂ : P.LaxAlgebraHom A B)
    (e : f₁.hom ≅ f₂.hom)
    (h : P.T.map₂ e.hom ▷ B.act ≫ f₂.cell = f₁.cell ≫ A.act ◁ e.hom) :
    P.T.map₂ e.inv ▷ B.act ≫ f₁.cell = f₂.cell ≫ A.act ◁ e.inv := by
  rw [← cancel_mono (A.act ◁ e.hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  rw [← h, ← Category.assoc, ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp, e.inv_hom_id,
    PrelaxFunctor.map₂_id, id_whiskerRight, Category.id_comp]

lemma associator_hom_comm {A B C D : ColaxAlgLaxCat P} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) :
    P.T.map₂ (α_ f.hom g.hom h.hom).hom ▷ D.as.act ≫ (f ≫ (g ≫ h)).cell =
      ((f ≫ g) ≫ h).cell ≫ A.as.act ◁ (α_ f.hom g.hom h.hom).hom := by
  calc
    _ = 𝟙 _ ⊗≫ (P.T.mapComp (f.hom ≫ g.hom) h.hom).hom ▷ D.as.act ⊗≫
          ((P.T.mapComp f.hom g.hom).hom ▷ (P.T.map h.hom ≫ D.as.act) ≫
            (P.T.map f.hom ≫ P.T.map g.hom) ◁ h.cell) ⊗≫
          P.T.map f.hom ◁ g.cell ▷ h.hom ⊗≫
          f.cell ▷ g.hom ▷ h.hom ⊗≫ 𝟙 _ := by
          simp only [comp_cell, comp_hom, P.T.map₂_associator, comp_whiskerRight,
            whiskerLeft_comp, whiskerRight_comp, Category.assoc, inv_hom_whiskerRight_assoc]
          simp only [associator_naturality_middle_assoc, whiskerLeft_inv_hom_whiskerRight_assoc]
          bicategory
    _ = _ := by
          rw [← whisker_exchange]
          simp only [comp_cell, comp_hom, comp_whiskerRight, whiskerRight_comp]
          bicategory

lemma leftUnitor_hom_comm {A B : ColaxAlgLaxCat P} (f : A ⟶ B) :
    P.T.map₂ (λ_ f.hom).hom ▷ B.as.act ≫ f.cell =
      (𝟙 A ≫ f).cell ≫ A.as.act ◁ (λ_ f.hom).hom := by
  calc
    _ = 𝟙 _ ⊗≫ (P.T.mapComp (𝟙 A.as.carrier) f.hom).hom ▷ B.as.act ⊗≫
          ((P.T.mapId A.as.carrier).hom ▷ (P.T.map f.hom ≫ B.as.act) ≫
            𝟙 (P.T.obj A.as.carrier) ◁ f.cell) ⊗≫ 𝟙 _ := by
          simp only [P.T.map₂_left_unitor, comp_whiskerRight]
          bicategory
    _ = _ := by
          rw [← whisker_exchange]
          simp only [comp_cell, id_cell, id_hom, comp_whiskerRight]
          bicategory

lemma rightUnitor_hom_comm {A B : ColaxAlgLaxCat P} (f : A ⟶ B) :
    P.T.map₂ (ρ_ f.hom).hom ▷ B.as.act ≫ f.cell =
      (f ≫ 𝟙 B).cell ≫ A.as.act ◁ (ρ_ f.hom).hom := by
  simp only [comp_cell, id_cell, id_hom, P.T.map₂_right_unitor,
    comp_whiskerRight, whiskerLeft_comp]
  bicategory

/-- Bicategory structure on `ColaxAlgLaxCat P` (`Colax-P-Alg_l`). -/
instance instBicategory : Bicategory (ColaxAlgLaxCat P) where
  toCategoryStruct := instCategoryStruct
  homCategory := instCategoryHom
  whiskerLeft {A B C} f {g₁ g₂} α :=
    { cell₂ := f.hom ◁ α.cell₂
      comm := by
        have hcomp :
            P.T.map₂ (f.hom ◁ α.cell₂) ≫ (P.T.mapComp f.hom g₂.hom).hom =
              (P.T.mapComp f.hom g₁.hom).hom ≫ P.T.map f.hom ◁ P.T.map₂ α.cell₂ :=
          P.T.toOplax.mapComp_naturality_right f.hom α.cell₂
        calc
          _ = (P.T.map₂ (f.hom ◁ α.cell₂) ≫ (P.T.mapComp f.hom g₂.hom).hom) ▷ C.as.act ≫
                (α_ (P.T.map f.hom) (P.T.map g₂.hom) C.as.act).hom ≫
                P.T.map f.hom ◁ g₂.cell ≫
                (α_ (P.T.map f.hom) B.as.act g₂.hom).inv ≫
                f.cell ▷ g₂.hom ≫ (α_ A.as.act f.hom g₂.hom).hom := by
                simp only [comp_cell, comp_whiskerRight, Category.assoc]
          _ = ((P.T.mapComp f.hom g₁.hom).hom ≫
                  P.T.map f.hom ◁ P.T.map₂ α.cell₂) ▷ C.as.act ≫
                (α_ (P.T.map f.hom) (P.T.map g₂.hom) C.as.act).hom ≫
                P.T.map f.hom ◁ g₂.cell ≫
                (α_ (P.T.map f.hom) B.as.act g₂.hom).inv ≫
                f.cell ▷ g₂.hom ≫ (α_ A.as.act f.hom g₂.hom).hom := by
                rw [hcomp]
          _ = (P.T.mapComp f.hom g₁.hom).hom ▷ C.as.act ≫
                (α_ (P.T.map f.hom) (P.T.map g₁.hom) C.as.act).hom ≫
                P.T.map f.hom ◁ (P.T.map₂ α.cell₂ ▷ C.as.act ≫ g₂.cell) ≫
                (α_ (P.T.map f.hom) B.as.act g₂.hom).inv ≫
                f.cell ▷ g₂.hom ≫ (α_ A.as.act f.hom g₂.hom).hom := by
                simp only [comp_whiskerRight, Category.assoc,
                  associator_naturality_middle_assoc, whiskerLeft_comp]
          _ = _ := by
                rw [α.comm]
                simp only [comp_cell, whiskerLeft_comp, Category.assoc,
                  associator_inv_naturality_right_assoc]
                rw [whisker_exchange_assoc]
                simp only [associator_naturality_right] }
  whiskerRight {A B C} {f₁ f₂} α g :=
    { cell₂ := α.cell₂ ▷ g.hom
      comm := by
        have hcomp :
            P.T.map₂ (α.cell₂ ▷ g.hom) ≫ (P.T.mapComp f₂.hom g.hom).hom =
              (P.T.mapComp f₁.hom g.hom).hom ≫ P.T.map₂ α.cell₂ ▷ P.T.map g.hom :=
          P.T.toOplax.mapComp_naturality_left α.cell₂ g.hom
        calc
          _ = (P.T.map₂ (α.cell₂ ▷ g.hom) ≫ (P.T.mapComp f₂.hom g.hom).hom) ▷ C.as.act ≫
                (α_ (P.T.map f₂.hom) (P.T.map g.hom) C.as.act).hom ≫
                P.T.map f₂.hom ◁ g.cell ≫
                (α_ (P.T.map f₂.hom) B.as.act g.hom).inv ≫
                f₂.cell ▷ g.hom ≫ (α_ A.as.act f₂.hom g.hom).hom := by
                simp only [comp_cell, comp_whiskerRight, Category.assoc]
          _ = ((P.T.mapComp f₁.hom g.hom).hom ≫
                  P.T.map₂ α.cell₂ ▷ P.T.map g.hom) ▷ C.as.act ≫
                (α_ (P.T.map f₂.hom) (P.T.map g.hom) C.as.act).hom ≫
                P.T.map f₂.hom ◁ g.cell ≫
                (α_ (P.T.map f₂.hom) B.as.act g.hom).inv ≫
                f₂.cell ▷ g.hom ≫ (α_ A.as.act f₂.hom g.hom).hom := by
                rw [hcomp]
          _ = (P.T.mapComp f₁.hom g.hom).hom ▷ C.as.act ≫
                (α_ (P.T.map f₁.hom) (P.T.map g.hom) C.as.act).hom ≫
                (P.T.map₂ α.cell₂ ▷ (P.T.map g.hom ≫ C.as.act) ≫
                  P.T.map f₂.hom ◁ g.cell) ≫
                (α_ (P.T.map f₂.hom) B.as.act g.hom).inv ≫
                f₂.cell ▷ g.hom ≫ (α_ A.as.act f₂.hom g.hom).hom := by
                simp only [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc]
          _ = (P.T.mapComp f₁.hom g.hom).hom ▷ C.as.act ≫
                (α_ (P.T.map f₁.hom) (P.T.map g.hom) C.as.act).hom ≫
                P.T.map f₁.hom ◁ g.cell ≫
                (α_ (P.T.map f₁.hom) B.as.act g.hom).inv ≫
                (P.T.map₂ α.cell₂ ▷ B.as.act ≫ f₂.cell) ▷ g.hom ≫
                (α_ A.as.act f₂.hom g.hom).hom := by
                rw [← whisker_exchange]
                simp only [Category.assoc, associator_inv_naturality_left_assoc, comp_whiskerRight]
          _ = _ := by
                rw [α.comm]
                simp only [comp_cell, comp_whiskerRight, Category.assoc,
                  associator_naturality_middle] }
  associator {_ _ _ _} f g h :=
    { hom := { cell₂ := (α_ f.hom g.hom h.hom).hom, comm := associator_hom_comm f g h }
      inv :=
        { cell₂ := (α_ f.hom g.hom h.hom).inv
          comm := iso_inv_comm ((f ≫ g) ≫ h) (f ≫ (g ≫ h)) (α_ f.hom g.hom h.hom)
            (associator_hom_comm f g h) }
      hom_inv_id := AlgebraTwoCell.ext (Iso.hom_inv_id _)
      inv_hom_id := AlgebraTwoCell.ext (Iso.inv_hom_id _) }
  leftUnitor {_ _} f :=
    { hom := { cell₂ := (λ_ f.hom).hom, comm := leftUnitor_hom_comm f }
      inv :=
        { cell₂ := (λ_ f.hom).inv
          comm := iso_inv_comm (𝟙 _ ≫ f) f (λ_ f.hom) (leftUnitor_hom_comm f) }
      hom_inv_id := AlgebraTwoCell.ext (Iso.hom_inv_id _)
      inv_hom_id := AlgebraTwoCell.ext (Iso.inv_hom_id _) }
  rightUnitor {_ _} f :=
    { hom := { cell₂ := (ρ_ f.hom).hom, comm := rightUnitor_hom_comm f }
      inv :=
        { cell₂ := (ρ_ f.hom).inv
          comm := iso_inv_comm (f ≫ 𝟙 _) f (ρ_ f.hom) (rightUnitor_hom_comm f) }
      hom_inv_id := AlgebraTwoCell.ext (Iso.hom_inv_id _)
      inv_hom_id := AlgebraTwoCell.ext (Iso.inv_hom_id _) }
  whiskerLeft_id {_ _ _} f g := AlgebraTwoCell.ext (whiskerLeft_id f.hom g.hom)
  whiskerLeft_comp {_ _ _} f {_ _ _} α β :=
    AlgebraTwoCell.ext (whiskerLeft_comp f.hom α.cell₂ β.cell₂)
  id_whiskerLeft {_ _} {_ _} α := AlgebraTwoCell.ext (id_whiskerLeft α.cell₂)
  comp_whiskerLeft {_ _ _ _} f g {_ _} α :=
    AlgebraTwoCell.ext (comp_whiskerLeft f.hom g.hom α.cell₂)
  id_whiskerRight {_ _ _} f g := AlgebraTwoCell.ext (id_whiskerRight f.hom g.hom)
  comp_whiskerRight {_ _ _} {_ _ _} α β g :=
    AlgebraTwoCell.ext (comp_whiskerRight α.cell₂ β.cell₂ g.hom)
  whiskerRight_id {_ _} {_ _} α := AlgebraTwoCell.ext (whiskerRight_id α.cell₂)
  whiskerRight_comp {_ _ _ _} {_ _} α f g :=
    AlgebraTwoCell.ext (whiskerRight_comp α.cell₂ f.hom g.hom)
  whisker_assoc {_ _ _ _} f {_ _} α g := AlgebraTwoCell.ext (whisker_assoc f.hom α.cell₂ g.hom)
  whisker_exchange {_ _ _} {_ _} {_ _} α β := AlgebraTwoCell.ext (whisker_exchange α.cell₂ β.cell₂)
  pentagon {_ _ _ _ _} f g h k := AlgebraTwoCell.ext (pentagon f.hom g.hom h.hom k.hom)
  triangle {_ _ _} f g := AlgebraTwoCell.ext (triangle f.hom g.hom)

@[simp]
lemma eqToHom_cell₂ {A B : ColaxAlgLaxCat P} {f g : A ⟶ B} (h : f = g) :
    (eqToHom h : f ⟶ g).cell₂ = eqToHom (congrArg LaxAlgebraHom.hom h) := by
  cases h; rfl

lemma laxAlgebraHom_eq {A B : P.ColaxAlgebra} {f₁ f₂ : P.LaxAlgebraHom A B}
    (hhom : f₁.hom = f₂.hom)
    (hcell : P.T.map₂ (eqToHom hhom) ▷ B.act ≫ f₂.cell = f₁.cell ≫ A.act ◁ eqToHom hhom) :
    f₁ = f₂ := by
  cases f₁ with | mk hom₁ cell₁ _ _ =>
  cases f₂ with | mk hom₂ cell₂ _ _ =>
  dsimp at hhom hcell
  subst hhom
  simp only [eqToHom_refl, PrelaxFunctor.map₂_id, id_whiskerRight, whiskerLeft_id,
    Category.id_comp, Category.comp_id] at hcell
  subst hcell; rfl

/-- `ColaxAlgLaxCat P` (`Colax-P-Alg_l`) is a strict 2-category whenever `K` is strict. -/
instance instStrict [Bicategory.Strict K] : Bicategory.Strict (ColaxAlgLaxCat P) where
  id_comp {_ _} f := laxAlgebraHom_eq (Strict.id_comp f.hom) <| by
    have h := leftUnitor_hom_comm f
    rwa [Strict.leftUnitor_eqToIso, eqToIso.hom] at h
  comp_id {_ _} f := laxAlgebraHom_eq (Strict.comp_id f.hom) <| by
    have h := rightUnitor_hom_comm f
    rwa [Strict.rightUnitor_eqToIso, eqToIso.hom] at h
  assoc {_ _ _ _} f g h := laxAlgebraHom_eq (Strict.assoc f.hom g.hom h.hom) <| by
    have h₀ := associator_hom_comm f g h
    rwa [Strict.associator_eqToIso, eqToIso.hom] at h₀
  leftUnitor_eqToIso {_ _} f := Iso.ext <| AlgebraTwoCell.ext <| by
    rw [eqToIso.hom, eqToHom_cell₂]
    exact congrArg Iso.hom (Strict.leftUnitor_eqToIso f.hom)
  rightUnitor_eqToIso {_ _} f := Iso.ext <| AlgebraTwoCell.ext <| by
    rw [eqToIso.hom, eqToHom_cell₂]
    exact congrArg Iso.hom (Strict.rightUnitor_eqToIso f.hom)
  associator_eqToIso {_ _ _ _} f g h := Iso.ext <| AlgebraTwoCell.ext <| by
    rw [eqToIso.hom, eqToHom_cell₂]
    exact congrArg Iso.hom (Strict.associator_eqToIso f.hom g.hom h.hom)

end ColaxAlgLaxCat

end Pseudomonad

end Pseudomonad

/-! ### Strict 2-Monads and Strict Algebras -/

section TwoMonad

/-- A *strict 2-monad* `(T, mul, unit)` on a strict 2-category `K` consists of a strict 2-functor
`T : StrictPseudofunctor K K` and strict 2-natural transformations `mul : T.comp T ⟶ T` and
`unit : id K ⟶ T` satisfying associativity and left/right unitality strictly. -/
structure TwoMonad (K : Type u) [Bicategory.{w, v} K] [Bicategory.Strict K] where
  /-- Underlying strict 2-functor `T : K → K`. -/
  T : StrictPseudofunctor K K
  /-- Strict 2-natural multiplication `m : T ∘ T ⇒ T`. -/
  mul : StrictPseudofunctor.TwoNatTrans (T.comp T) T
  /-- Strict 2-natural unit `i : Id_K ⇒ T`. -/
  unit : StrictPseudofunctor.TwoNatTrans (StrictPseudofunctor.id K) T
  /-- Strict associativity `T(m_A) ≫ m_A = m_{TA} ≫ m_A`. -/
  mul_assoc (A : K) : T.map (mul.app A) ≫ mul.app A = mul.app (T.obj A) ≫ mul.app A
  /-- Strict left unit law `i_{TA} ≫ m_A = 𝟙_{TA}`. -/
  left_unit (A : K) : unit.app (T.obj A) ≫ mul.app A = 𝟙 (T.obj A)
  /-- Strict right unit law `T(i_A) ≫ m_A = 𝟙_{TA}`. -/
  right_unit (A : K) : T.map (unit.app A) ≫ mul.app A = 𝟙 (T.obj A)

namespace TwoMonad

/-- Identity strict 2-monad on `K`. -/
abbrev id (K : Type u) [Bicategory.{w, v} K] [Bicategory.Strict K] : TwoMonad K where
  T := StrictPseudofunctor.id K
  mul :=
    { app := fun A ↦ 𝟙 A
      naturality₁ := fun f ↦ (Strict.comp_id f).trans (Strict.id_comp f).symm
      naturality₂ := fun {a b f g} η ↦ by
        have h :
            (η ▷ 𝟙 b) ≫ eqToHom ((Strict.comp_id g).trans (Strict.id_comp g).symm) =
              eqToHom ((Strict.comp_id f).trans (Strict.id_comp f).symm) ≫ (𝟙 a ◁ η) := by
          rw [Bicategory.id_whiskerLeft, Bicategory.whiskerRight_id]
          simp [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]
        exact h }
  unit := StrictPseudofunctor.TwoNatTrans.id (StrictPseudofunctor.id K)
  mul_assoc A := rfl
  left_unit A := Strict.id_comp (𝟙 A)
  right_unit A := Strict.id_comp (𝟙 A)

variable {K : Type u} [Bicategory.{w, v} K] [Bicategory.Strict K]

/-- Canonical embedding of a strict 2-monad into a pseudomonad. -/
def toPseudomonad (M : TwoMonad K) : Pseudomonad K where
  T := M.T.toPseudofunctor
  mul :=
    { app := fun A ↦ M.mul.app A
      naturality := fun f ↦ eqToIso (M.mul.naturality₁ f)
      naturality_naturality := fun η ↦ M.mul.naturality₂ η
      naturality_id := fun A ↦ by
        let mA : M.T.obj (M.T.obj A) ⟶ M.T.obj A := M.mul.app A
        have hm : M.T.map (M.T.map (𝟙 A)) ≫ mA = mA ≫ M.T.map (𝟙 A) := M.mul.naturality₁ (𝟙 A)
        have h :
            eqToHom hm ≫ mA ◁ (M.T.mapId A).hom =
              (M.T.map₂ (M.T.mapId A).hom ≫ (M.T.mapId (M.T.obj A)).hom) ▷ mA ≫
                (λ_ mA).hom ≫ (ρ_ mA).inv := by
          simp [StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, Strict.leftUnitor_eqToIso,
            Strict.rightUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom]
        exact h
      naturality_comp := fun {A B C} f g ↦ by
        let mA : M.T.obj (M.T.obj A) ⟶ M.T.obj A := M.mul.app A
        let mB : M.T.obj (M.T.obj B) ⟶ M.T.obj B := M.mul.app B
        let mC : M.T.obj (M.T.obj C) ⟶ M.T.obj C := M.mul.app C
        have hfg : M.T.map (M.T.map (f ≫ g)) ≫ mC = mA ≫ M.T.map (f ≫ g) :=
          M.mul.naturality₁ (f ≫ g)
        have hf : M.T.map (M.T.map f) ≫ mB = mA ≫ M.T.map f := M.mul.naturality₁ f
        have hg : M.T.map (M.T.map g) ≫ mC = mB ≫ M.T.map g := M.mul.naturality₁ g
        have h :
            eqToHom hfg ≫ mA ◁ (M.T.mapComp f g).hom =
              (M.T.map₂ (M.T.mapComp f g).hom ≫
                  (M.T.mapComp (M.T.map f) (M.T.map g)).hom) ▷ mC ≫
                (α_ (M.T.map (M.T.map f)) (M.T.map (M.T.map g)) mC).hom ≫
                M.T.map (M.T.map f) ◁ eqToHom hg ≫
                (α_ (M.T.map (M.T.map f)) mB (M.T.map g)).inv ≫
                eqToHom hf ▷ M.T.map g ≫
                (α_ mA (M.T.map f) (M.T.map g)).hom := by
          simp [StrictPseudofunctor.mapComp_eq_eqToIso, Strict.associator_eqToIso,
            PrelaxFunctor.map₂_eqToHom]
        exact h }
  unit :=
    { app := fun A ↦ M.unit.app A
      naturality := fun f ↦ eqToIso (M.unit.naturality₁ f)
      naturality_naturality := fun η ↦ M.unit.naturality₂ η
      naturality_id := fun A ↦ by
        let iA : A ⟶ M.T.obj A := M.unit.app A
        have hi : 𝟙 A ≫ iA = iA ≫ M.T.map (𝟙 A) := M.unit.naturality₁ (𝟙 A)
        have h :
            eqToHom hi ≫ iA ◁ (M.T.mapId A).hom =
              𝟙 (𝟙 A) ▷ iA ≫ (λ_ iA).hom ≫ (ρ_ iA).inv := by
          simp [StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, Strict.leftUnitor_eqToIso,
            Strict.rightUnitor_eqToIso]
        exact h
      naturality_comp := fun {A B C} f g ↦ by
        let iA : A ⟶ M.T.obj A := M.unit.app A
        let iB : B ⟶ M.T.obj B := M.unit.app B
        let iC : C ⟶ M.T.obj C := M.unit.app C
        have hfg : (f ≫ g) ≫ iC = iA ≫ M.T.map (f ≫ g) := M.unit.naturality₁ (f ≫ g)
        have hf : f ≫ iB = iA ≫ M.T.map f := M.unit.naturality₁ f
        have hg : g ≫ iC = iB ≫ M.T.map g := M.unit.naturality₁ g
        have h :
            eqToHom hfg ≫ iA ◁ (M.T.mapComp f g).hom =
              𝟙 (f ≫ g) ▷ iC ≫ (α_ f g iC).hom ≫ f ◁ eqToHom hg ≫
                (α_ f iB (M.T.map g)).inv ≫ eqToHom hf ▷ M.T.map g ≫
                (α_ iA (M.T.map f) (M.T.map g)).hom := by
          simp [StrictPseudofunctor.mapComp_eq_eqToIso, Strict.associator_eqToIso]
        exact h }
  mu A := eqToIso (M.mul_assoc A)
  mu_naturality {A B} f := by
    let mA : M.T.obj (M.T.obj A) ⟶ M.T.obj A := M.mul.app A
    let mB : M.T.obj (M.T.obj B) ⟶ M.T.obj B := M.mul.app B
    let mTA : M.T.obj (M.T.obj (M.T.obj A)) ⟶ M.T.obj (M.T.obj A) := M.mul.app (M.T.obj A)
    let mTB : M.T.obj (M.T.obj (M.T.obj B)) ⟶ M.T.obj (M.T.obj B) := M.mul.app (M.T.obj B)
    have hf : M.T.map (M.T.map f) ≫ mB = mA ≫ M.T.map f := M.mul.naturality₁ f
    have hTf : M.T.map (M.T.map (M.T.map f)) ≫ mTB = mTA ≫ M.T.map (M.T.map f) :=
      M.mul.naturality₁ (M.T.map f)
    have hμA : M.T.map mA ≫ mA = mTA ≫ mA := M.mul_assoc A
    have hμB : M.T.map mB ≫ mB = mTB ≫ mB := M.mul_assoc B
    have h :
        (α_ (M.T.map (M.T.map (M.T.map f))) (M.T.map mB) mB).inv ≫
            ((M.T.mapComp (M.T.map (M.T.map f)) mB).inv ≫ M.T.map₂ (eqToHom hf) ≫
              (M.T.mapComp mA (M.T.map f)).hom) ▷ mB ≫
            (α_ (M.T.map mA) (M.T.map (M.T.map f)) mB).hom ≫
            M.T.map mA ◁ eqToHom hf ≫
            (α_ (M.T.map mA) mA (M.T.map f)).inv ≫
            eqToHom hμA ▷ M.T.map f =
          M.T.map (M.T.map (M.T.map f)) ◁ eqToHom hμB ≫
            (α_ (M.T.map (M.T.map (M.T.map f))) mTB mB).inv ≫
            eqToHom hTf ▷ mB ≫
            (α_ mTA (M.T.map (M.T.map f)) mB).hom ≫
            mTA ◁ eqToHom hf ≫
            (α_ mTA mA (M.T.map f)).inv := by
      simp [StrictPseudofunctor.mapComp_eq_eqToIso, PrelaxFunctor.map₂_eqToHom,
        Strict.associator_eqToIso]
    exact h
  beta A := eqToIso (M.left_unit A)
  beta_naturality {A B} f := by
    let mA : M.T.obj (M.T.obj A) ⟶ M.T.obj A := M.mul.app A
    let mB : M.T.obj (M.T.obj B) ⟶ M.T.obj B := M.mul.app B
    let iTA : M.T.obj A ⟶ M.T.obj (M.T.obj A) := M.unit.app (M.T.obj A)
    let iTB : M.T.obj B ⟶ M.T.obj (M.T.obj B) := M.unit.app (M.T.obj B)
    have hi : M.T.map f ≫ iTB = iTA ≫ M.T.map (M.T.map f) := M.unit.naturality₁ (M.T.map f)
    have hm : M.T.map (M.T.map f) ≫ mB = mA ≫ M.T.map f := M.mul.naturality₁ f
    have hβA : iTA ≫ mA = 𝟙 (M.T.obj A) := M.left_unit A
    have hβB : iTB ≫ mB = 𝟙 (M.T.obj B) := M.left_unit B
    have h :
        (α_ (M.T.map f) iTB mB).inv ≫ eqToHom hi ▷ mB ≫
            (α_ iTA (M.T.map (M.T.map f)) mB).hom ≫ iTA ◁ eqToHom hm ≫
            (α_ iTA mA (M.T.map f)).inv ≫ eqToHom hβA ▷ M.T.map f ≫ (λ_ (M.T.map f)).hom =
          M.T.map f ◁ eqToHom hβB ≫ (ρ_ (M.T.map f)).hom := by
      simp [Strict.associator_eqToIso, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]
    exact h
  eta A := eqToIso (M.right_unit A).symm
  eta_naturality {A B} f := by
    let mA : M.T.obj (M.T.obj A) ⟶ M.T.obj A := M.mul.app A
    let mB : M.T.obj (M.T.obj B) ⟶ M.T.obj B := M.mul.app B
    let iA : A ⟶ M.T.obj A := M.unit.app A
    let iB : B ⟶ M.T.obj B := M.unit.app B
    have hi : f ≫ iB = iA ≫ M.T.map f := M.unit.naturality₁ f
    have hm : M.T.map (M.T.map f) ≫ mB = mA ≫ M.T.map f := M.mul.naturality₁ f
    have hηA : 𝟙 (M.T.obj A) = M.T.map iA ≫ mA := (M.right_unit A).symm
    have hηB : 𝟙 (M.T.obj B) = M.T.map iB ≫ mB := (M.right_unit B).symm
    have h :
        (ρ_ (M.T.map f)).inv ≫ M.T.map f ◁ eqToHom hηB ≫
            (α_ (M.T.map f) (M.T.map iB) mB).inv ≫
            ((M.T.mapComp f iB).inv ≫ M.T.map₂ (eqToHom hi) ≫
              (M.T.mapComp iA (M.T.map f)).hom) ▷ mB ≫
            (α_ (M.T.map iA) (M.T.map (M.T.map f)) mB).hom ≫
            M.T.map iA ◁ eqToHom hm =
          (λ_ (M.T.map f)).inv ≫ eqToHom hηA ▷ M.T.map f ≫
            (α_ (M.T.map iA) mA (M.T.map f)).hom := by
      simp [StrictPseudofunctor.mapComp_eq_eqToIso, PrelaxFunctor.map₂_eqToHom,
        Strict.associator_eqToIso, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]
    exact h
  assoc_coherence A := by
    let mA : M.T.obj (M.T.obj A) ⟶ M.T.obj A := M.mul.app A
    let mTA : M.T.obj (M.T.obj (M.T.obj A)) ⟶ M.T.obj (M.T.obj A) := M.mul.app (M.T.obj A)
    let mT2A :
      M.T.obj (M.T.obj (M.T.obj (M.T.obj A))) ⟶ M.T.obj (M.T.obj (M.T.obj A)) :=
      M.mul.app (M.T.obj (M.T.obj A))
    have hμA : M.T.map mA ≫ mA = mTA ≫ mA := M.mul_assoc A
    have hμTA : M.T.map mTA ≫ mTA = mT2A ≫ mTA := M.mul_assoc (M.T.obj A)
    have hmm : M.T.map (M.T.map mA) ≫ mTA = mT2A ≫ M.T.map mA := M.mul.naturality₁ mA
    have h :
        ((M.T.mapComp (M.T.map mA) mA).inv ≫ M.T.map₂ (eqToHom hμA) ≫
            (M.T.mapComp mTA mA).hom) ▷ mA ≫
            (α_ (M.T.map mTA) (M.T.map mA) mA).hom ≫
            M.T.map mTA ◁ eqToHom hμA ≫
            (α_ (M.T.map mTA) mTA mA).inv ≫ eqToHom hμTA ▷ mA =
          (α_ (M.T.map (M.T.map mA)) (M.T.map mA) mA).hom ≫
            M.T.map (M.T.map mA) ◁ eqToHom hμA ≫
            (α_ (M.T.map (M.T.map mA)) mTA mA).inv ≫
            eqToHom hmm ▷ mA ≫
            (α_ mT2A (M.T.map mA) mA).hom ≫
            mT2A ◁ eqToHom hμA ≫
            (α_ mT2A mTA mA).inv := by
      simp [StrictPseudofunctor.mapComp_eq_eqToIso, PrelaxFunctor.map₂_eqToHom,
        Strict.associator_eqToIso]
    exact h
  unit_coherence A := by
    let mA : M.T.obj (M.T.obj A) ⟶ M.T.obj A := M.mul.app A
    let mTA : M.T.obj (M.T.obj (M.T.obj A)) ⟶ M.T.obj (M.T.obj A) := M.mul.app (M.T.obj A)
    let iTA : M.T.obj A ⟶ M.T.obj (M.T.obj A) := M.unit.app (M.T.obj A)
    have hμA : M.T.map mA ≫ mA = mTA ≫ mA := M.mul_assoc A
    have hβA : iTA ≫ mA = 𝟙 (M.T.obj A) := M.left_unit A
    have hηTA : 𝟙 (M.T.obj (M.T.obj A)) = M.T.map iTA ≫ mTA := (M.right_unit (M.T.obj A)).symm
    have h :
        (α_ (M.T.map iTA) (M.T.map mA) mA).hom ≫ M.T.map iTA ◁ eqToHom hμA ≫
            (α_ (M.T.map iTA) mTA mA).inv =
          ((M.T.mapComp iTA mA).inv ≫ M.T.map₂ (eqToHom hβA) ≫
            (M.T.mapId (M.T.obj A)).hom ≫ eqToHom hηTA) ▷ mA := by
      simp [StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso,
        StrictPseudofunctor.mapComp_eq_eqToIso, PrelaxFunctor.map₂_eqToHom,
        Strict.associator_eqToIso]
    exact h

/-- A *strict algebra* `(A, a)` for a strict 2-monad `M` satisfies `m_A ≫ a = T(a) ≫ a` and
`i_A ≫ a = 𝟙 A` strictly. -/
structure StrictAlgebra (M : TwoMonad K) where
  /-- Carrier object `A : K`. -/
  carrier : K
  /-- Action 1-morphism `a : T A ⟶ A`. -/
  act : M.T.obj carrier ⟶ carrier
  /-- Strict associativity `m_A ≫ a = T(a) ≫ a`. -/
  mul_act : M.mul.app carrier ≫ act = M.T.map act ≫ act
  /-- Strict unitality `i_A ≫ a = 𝟙 A`. -/
  unit_act : M.unit.app carrier ≫ act = 𝟙 carrier

namespace StrictAlgebra

/-- Canonical embedding of a strict `M`-algebra into a colax `M.toPseudomonad`-algebra. -/
def toColaxAlgebra {M : TwoMonad K} (A : M.StrictAlgebra) : M.toPseudomonad.ColaxAlgebra where
  carrier := A.carrier
  act := A.act
  coassoc := eqToHom A.mul_act
  counitor := eqToHom A.unit_act
  coassoc_coherence := by
    let mA : M.T.obj (M.T.obj A.carrier) ⟶ M.T.obj A.carrier := M.mul.app A.carrier
    let mTA : M.T.obj (M.T.obj (M.T.obj A.carrier)) ⟶ M.T.obj (M.T.obj A.carrier) :=
      M.mul.app (M.T.obj A.carrier)
    have hμ : mTA ≫ mA = M.T.map mA ≫ mA := (M.mul_assoc A.carrier).symm
    have hma : mTA ≫ M.T.map A.act = M.T.map (M.T.map A.act) ≫ mA :=
      (M.mul.naturality₁ A.act).symm
    have hγ : mA ≫ A.act = M.T.map A.act ≫ A.act := A.mul_act
    have h :
        eqToHom hμ ▷ A.act ≫ (α_ (M.T.map mA) mA A.act).hom ≫
            M.T.map mA ◁ eqToHom hγ ≫
            (α_ (M.T.map mA) (M.T.map A.act) A.act).inv ≫
            ((M.T.mapComp mA A.act).inv ≫ M.T.map₂ (eqToHom hγ) ≫
              (M.T.mapComp (M.T.map A.act) A.act).hom) ▷ A.act =
          (α_ mTA mA A.act).hom ≫ mTA ◁ eqToHom hγ ≫
            (α_ mTA (M.T.map A.act) A.act).inv ≫ eqToHom hma ▷ A.act ≫
            (α_ (M.T.map (M.T.map A.act)) mA A.act).hom ≫
            M.T.map (M.T.map A.act) ◁ eqToHom hγ ≫
            (α_ (M.T.map (M.T.map A.act)) (M.T.map A.act) A.act).inv := by
      simp [StrictPseudofunctor.mapComp_eq_eqToIso, PrelaxFunctor.map₂_eqToHom,
        Strict.associator_eqToIso]
    exact h
  left_counit := by
    let mA : M.T.obj (M.T.obj A.carrier) ⟶ M.T.obj A.carrier := M.mul.app A.carrier
    let iA : A.carrier ⟶ M.T.obj A.carrier := M.unit.app A.carrier
    have hη : 𝟙 (M.T.obj A.carrier) = M.T.map iA ≫ mA := (M.right_unit A.carrier).symm
    have hγ : mA ≫ A.act = M.T.map A.act ≫ A.act := A.mul_act
    have hι : iA ≫ A.act = 𝟙 A.carrier := A.unit_act
    have h :
        (λ_ A.act).inv ≫ eqToHom hη ▷ A.act ≫ (α_ (M.T.map iA) mA A.act).hom ≫
            M.T.map iA ◁ eqToHom hγ ≫ (α_ (M.T.map iA) (M.T.map A.act) A.act).inv ≫
            ((M.T.mapComp iA A.act).inv ≫ M.T.map₂ (eqToHom hι) ≫
              (M.T.mapId A.carrier).hom) ▷ A.act ≫
            (λ_ A.act).hom = 𝟙 A.act := by
      simp [StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso,
        StrictPseudofunctor.mapComp_eq_eqToIso, PrelaxFunctor.map₂_eqToHom,
        Strict.associator_eqToIso, Strict.leftUnitor_eqToIso]
    exact h
  right_counit := by
    let mA : M.T.obj (M.T.obj A.carrier) ⟶ M.T.obj A.carrier := M.mul.app A.carrier
    let iA : A.carrier ⟶ M.T.obj A.carrier := M.unit.app A.carrier
    let iTA : M.T.obj A.carrier ⟶ M.T.obj (M.T.obj A.carrier) := M.unit.app (M.T.obj A.carrier)
    have hβ : 𝟙 (M.T.obj A.carrier) = iTA ≫ mA := (M.left_unit A.carrier).symm
    have hia : iTA ≫ M.T.map A.act = A.act ≫ iA := (M.unit.naturality₁ A.act).symm
    have hγ : mA ≫ A.act = M.T.map A.act ≫ A.act := A.mul_act
    have hι : iA ≫ A.act = 𝟙 A.carrier := A.unit_act
    have h :
        (λ_ A.act).inv ≫ eqToHom hβ ▷ A.act ≫ (α_ iTA mA A.act).hom ≫
            iTA ◁ eqToHom hγ ≫ (α_ iTA (M.T.map A.act) A.act).inv ≫
            eqToHom hia ▷ A.act ≫ (α_ A.act iA A.act).hom ≫
            A.act ◁ eqToHom hι ≫ (ρ_ A.act).hom = 𝟙 A.act := by
      simp [Strict.associator_eqToIso, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]
    exact h

/-- Free strict `M`-algebra `(T A, m_A)` on an object `A : K`. -/
def free (M : TwoMonad K) (A : K) : M.StrictAlgebra where
  carrier := M.T.obj A
  act := M.mul.app A
  mul_act := (M.mul_assoc A).symm
  unit_act := M.left_unit A

end StrictAlgebra

/-- A *strict morphism* `f : A ⟶ B` between strict `M`-algebras satisfies
`M.T.map f ≫ B.act = A.act ≫ f` strictly. -/
@[ext]
structure StrictAlgebraHom {M : TwoMonad K} (A B : M.StrictAlgebra) where
  /-- Underlying 1-morphism `A.carrier ⟶ B.carrier` in `K`. -/
  hom : A.carrier ⟶ B.carrier
  /-- Strict equivariance `T(f) ≫ b = a ≫ f`. -/
  comm : M.T.map hom ≫ B.act = A.act ≫ hom := by cat_disch

namespace StrictAlgebraHom

/-- Identity strict algebra morphism. -/
abbrev id {M : TwoMonad K} (A : M.StrictAlgebra) : StrictAlgebraHom A A where
  hom := 𝟙 A.carrier
  comm := by rw [M.T.map_id, Strict.id_comp, Strict.comp_id]

/-- Composition of strict algebra morphisms. -/
abbrev comp {M : TwoMonad K} {A B C : M.StrictAlgebra} (f : StrictAlgebraHom A B)
    (g : StrictAlgebraHom B C) : StrictAlgebraHom A C where
  hom := f.hom ≫ g.hom
  comm := by rw [M.T.map_comp, Strict.assoc, g.comm, ← Strict.assoc, f.comm, Strict.assoc]

end StrictAlgebraHom

/-- Object wrapper for the strict 2-category `StrictAlgStrictCat M` (`M-Alg_s`) of strict
`M`-algebras, strict morphisms, and algebra 2-cells. -/
@[ext]
structure StrictAlgStrictCat (M : TwoMonad K) where
  /-- Wrap a strict `M`-algebra. -/
  of ::
  /-- Underlying strict `M`-algebra. -/
  as : M.StrictAlgebra

namespace StrictAlgStrictCat

variable {M : TwoMonad K}

/-- 2-morphisms between strict morphisms `f g : StrictAlgebraHom A B`. -/
@[ext]
structure Hom₂ {A B : StrictAlgStrictCat M} (f g : StrictAlgebraHom A.as B.as) where
  /-- Underlying 2-morphism `f.hom ⟶ g.hom` in `K`. -/
  cell₂ : f.hom ⟶ g.hom
  /-- Compatibility with strict algebra actions. -/
  comm₂ :
    (M.T.map₂ cell₂ ▷ B.as.act) ≫ eqToHom g.comm =
      eqToHom f.comm ≫ (A.as.act ◁ cell₂) := by cat_disch

/-- `CategoryStruct` on `StrictAlgStrictCat M` (`M-Alg_s`). -/
instance instCategoryStruct : CategoryStruct (StrictAlgStrictCat M) where
  Hom A B := StrictAlgebraHom A.as B.as
  id A := StrictAlgebraHom.id A.as
  comp f g := f.comp g

@[simp]
lemma id_hom (A : StrictAlgStrictCat M) : (𝟙 A : A ⟶ A).hom = 𝟙 A.as.carrier := rfl

@[simp]
lemma comp_hom {A B C : StrictAlgStrictCat M} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

lemma id_comp_hom {A B : StrictAlgStrictCat M} (f : A ⟶ B) : 𝟙 A ≫ f = f :=
  StrictAlgebraHom.ext (Strict.id_comp f.hom)

lemma comp_id_hom {A B : StrictAlgStrictCat M} (f : A ⟶ B) : f ≫ 𝟙 B = f :=
  StrictAlgebraHom.ext (Strict.comp_id f.hom)

lemma assoc_hom {A B C D : StrictAlgStrictCat M} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) :
    (f ≫ g) ≫ h = f ≫ (g ≫ h) :=
  StrictAlgebraHom.ext (Strict.assoc f.hom g.hom h.hom)

/-- Hom-category structure on `StrictAlgStrictCat M`. -/
instance instCategoryHom (A B : StrictAlgStrictCat M) : Category.{w} (A ⟶ B) where
  Hom f g := Hom₂ f g
  id f :=
    { cell₂ := 𝟙 f.hom
      comm₂ := by rw [PrelaxFunctor.map₂_id, id_whiskerRight, whiskerLeft_id, id_comp, comp_id] }
  comp α β :=
    { cell₂ := α.cell₂ ≫ β.cell₂
      comm₂ := by
        rw [PrelaxFunctor.map₂_comp, comp_whiskerRight, Category.assoc, β.comm₂,
          ← Category.assoc, α.comm₂, Category.assoc, whiskerLeft_comp] }
  id_comp α := Hom₂.ext (Category.id_comp α.cell₂)
  comp_id α := Hom₂.ext (Category.comp_id α.cell₂)
  assoc α β γ := Hom₂.ext (Category.assoc α.cell₂ β.cell₂ γ.cell₂)

@[simp]
lemma hom₂_id_cell₂ {A B : StrictAlgStrictCat M} (f : A ⟶ B) :
    (𝟙 f : f ⟶ f).cell₂ = 𝟙 f.hom := rfl

@[simp]
lemma hom₂_comp_cell₂ {A B : StrictAlgStrictCat M} {f g h : A ⟶ B} (α : f ⟶ g) (β : g ⟶ h) :
    (α ≫ β).cell₂ = α.cell₂ ≫ β.cell₂ := rfl

@[simp]
lemma hom₂_eqToHom_cell₂ {A B : StrictAlgStrictCat M} {f g : A ⟶ B} (h : f = g) :
    (eqToHom h : f ⟶ g).cell₂ = eqToHom (congrArg StrictAlgebraHom.hom h) := by
  cases h; rfl

lemma whiskerRight_whiskerLeft_strict {w x y z : K} (p : w ⟶ x)
    {q r : x ⟶ y} (θ : q ⟶ r) (s : y ⟶ z) :
    (p ◁ θ) ▷ s =
      eqToHom (Strict.assoc p q s) ≫ (p ◁ (θ ▷ s)) ≫ eqToHom (Strict.assoc p r s).symm := by
  rw [StrictPseudofunctor.TwoNatTrans.whiskerLeft_whiskerRight_strict p θ s]
  simp [Category.assoc]

lemma comp_whiskerLeft_strict {w x y z : K} (p : w ⟶ x) (q : x ⟶ y)
    {r s : y ⟶ z} (θ : r ⟶ s) :
    (p ≫ q) ◁ θ =
      eqToHom (Strict.assoc p q r) ≫ (p ◁ (q ◁ θ)) ≫ eqToHom (Strict.assoc p q s).symm := by
  rw [StrictPseudofunctor.TwoNatTrans.whiskerLeft_whiskerLeft_strict p q θ]
  simp [Category.assoc]

lemma whiskerRight_comp_strict {w x y z : K} {p q : w ⟶ x} (θ : p ⟶ q)
    (r : x ⟶ y) (s : y ⟶ z) :
    θ ▷ (r ≫ s) =
      eqToHom (Strict.assoc p r s).symm ≫ ((θ ▷ r) ▷ s) ≫ eqToHom (Strict.assoc q r s) := by
  rw [StrictPseudofunctor.TwoNatTrans.whiskerRight_whiskerRight_strict θ r s]
  simp [Category.assoc]

/-- Left whiskering of `Hom₂` by a strict algebra morphism `f`. -/
def whiskerLeftHom₂ {A B C : StrictAlgStrictCat M} (f : A ⟶ B) {g₁ g₂ : B ⟶ C}
    (α : g₁ ⟶ g₂) : f ≫ g₁ ⟶ f ≫ g₂ where
  cell₂ := f.hom ◁ α.cell₂
  comm₂ := by
    have hg₁ : M.T.map (f.hom ≫ g₁.hom) ≫ C.as.act = A.as.act ≫ (f.hom ≫ g₁.hom) :=
      (f ≫ g₁).comm
    have hg₂ : M.T.map (f.hom ≫ g₂.hom) ≫ C.as.act = A.as.act ≫ (f.hom ≫ g₂.hom) :=
      (f ≫ g₂).comm
    have hmap :
        M.T.map₂ (f.hom ◁ α.cell₂) =
          eqToHom (M.T.map_comp f.hom g₁.hom) ≫
            (M.T.map f.hom ◁ M.T.map₂ α.cell₂) ≫
            eqToHom (M.T.map_comp f.hom g₂.hom).symm := by
      simp [StrictPseudofunctor.mapComp_eq_eqToIso]
    calc
      (M.T.map₂ (f.hom ◁ α.cell₂) ▷ C.as.act) ≫ eqToHom hg₂
        = eqToHom (by rw [M.T.map_comp, Strict.assoc]) ≫
            (M.T.map f.hom ◁ ((M.T.map₂ α.cell₂ ▷ C.as.act) ≫ eqToHom g₂.comm)) ≫
            eqToHom (by rw [← Strict.assoc, f.comm, Strict.assoc]) := by
          rw [hmap, Bicategory.comp_whiskerRight, Bicategory.comp_whiskerRight,
            whiskerRight_whiskerLeft_strict, Bicategory.whiskerLeft_comp]
          simp [Category.assoc]
      _ = eqToHom (by rw [M.T.map_comp, Strict.assoc]) ≫
            (M.T.map f.hom ◁ (eqToHom g₁.comm ≫ (B.as.act ◁ α.cell₂))) ≫
            eqToHom (by rw [← Strict.assoc, f.comm, Strict.assoc]) := by
          rw [α.comm₂]
      _ = eqToHom hg₁ ≫ (A.as.act ◁ (f.hom ◁ α.cell₂)) := by
          rw [Bicategory.whiskerLeft_comp,
            StrictPseudofunctor.TwoNatTrans.whiskerLeft_whiskerLeft_strict,
            StrictPseudofunctor.TwoNatTrans.whiskerLeft_congr_left f.comm α.cell₂,
            comp_whiskerLeft_strict]
          simp [Category.assoc]

/-- Right whiskering of `Hom₂` by a strict algebra morphism `g`. -/
def whiskerRightHom₂ {A B C : StrictAlgStrictCat M} {f₁ f₂ : A ⟶ B}
    (α : f₁ ⟶ f₂) (g : B ⟶ C) : f₁ ≫ g ⟶ f₂ ≫ g where
  cell₂ := α.cell₂ ▷ g.hom
  comm₂ := by
    have hf₁ : M.T.map (f₁.hom ≫ g.hom) ≫ C.as.act = A.as.act ≫ (f₁.hom ≫ g.hom) :=
      (f₁ ≫ g).comm
    have hf₂ : M.T.map (f₂.hom ≫ g.hom) ≫ C.as.act = A.as.act ≫ (f₂.hom ≫ g.hom) :=
      (f₂ ≫ g).comm
    have hmap :
        M.T.map₂ (α.cell₂ ▷ g.hom) =
          eqToHom (M.T.map_comp f₁.hom g.hom) ≫
            (M.T.map₂ α.cell₂ ▷ M.T.map g.hom) ≫
            eqToHom (M.T.map_comp f₂.hom g.hom).symm := by
      simp [StrictPseudofunctor.mapComp_eq_eqToIso]
    calc
      (M.T.map₂ (α.cell₂ ▷ g.hom) ▷ C.as.act) ≫ eqToHom hf₂
        = eqToHom (by rw [M.T.map_comp, Strict.assoc, g.comm, ← Strict.assoc]) ≫
            (((M.T.map₂ α.cell₂ ▷ B.as.act) ≫ eqToHom f₂.comm) ▷ g.hom) ≫
            eqToHom (Strict.assoc _ _ _) := by
          rw [hmap, Bicategory.comp_whiskerRight, Bicategory.comp_whiskerRight,
            StrictPseudofunctor.TwoNatTrans.whiskerRight_whiskerRight_strict,
            StrictPseudofunctor.TwoNatTrans.whiskerRight_congr_right (M.T.map₂ α.cell₂) g.comm,
            whiskerRight_comp_strict, Bicategory.comp_whiskerRight]
          simp [Category.assoc]
      _ = eqToHom (by rw [M.T.map_comp, Strict.assoc, g.comm, ← Strict.assoc]) ≫
            ((eqToHom f₁.comm ≫ (A.as.act ◁ α.cell₂)) ▷ g.hom) ≫
            eqToHom (Strict.assoc _ _ _) := by
          rw [α.comm₂]
      _ = eqToHom hf₁ ≫ (A.as.act ◁ (α.cell₂ ▷ g.hom)) := by
          rw [Bicategory.comp_whiskerRight, whiskerRight_whiskerLeft_strict]
          simp [Category.assoc]

/-- Bicategory structure on `StrictAlgStrictCat M` (`M-Alg_s`). -/
instance instBicategory : Bicategory (StrictAlgStrictCat M) where
  toCategoryStruct := instCategoryStruct
  homCategory := instCategoryHom
  whiskerLeft {_ _ _} f {_ _} α := whiskerLeftHom₂ f α
  whiskerRight {_ _ _} {_ _} α g := whiskerRightHom₂ α g
  associator {_ _ _ _} f g h := eqToIso (assoc_hom f g h)
  leftUnitor {_ _} f := eqToIso (id_comp_hom f)
  rightUnitor {_ _} f := eqToIso (comp_id_hom f)
  whiskerLeft_id {_ _ _} f g := Hom₂.ext (Bicategory.whiskerLeft_id f.hom g.hom)
  whiskerLeft_comp {_ _ _} f {_ _ _} α β :=
    Hom₂.ext (Bicategory.whiskerLeft_comp f.hom α.cell₂ β.cell₂)
  id_whiskerLeft {_ _} {_ _} α := Hom₂.ext <| by
    dsimp [whiskerLeftHom₂]; simp [Strict.leftUnitor_eqToIso]
  comp_whiskerLeft {_ _ _ _} f g {_ _} α := Hom₂.ext <| by
    dsimp [whiskerLeftHom₂]; simp [Strict.associator_eqToIso]
  id_whiskerRight {_ _ _} f g := Hom₂.ext (Bicategory.id_whiskerRight f.hom g.hom)
  comp_whiskerRight {_ _ _} {_ _ _} α β g :=
    Hom₂.ext (Bicategory.comp_whiskerRight α.cell₂ β.cell₂ g.hom)
  whiskerRight_id {_ _} {_ _} α := Hom₂.ext <| by
    dsimp [whiskerRightHom₂]; simp [Strict.rightUnitor_eqToIso]
  whiskerRight_comp {_ _ _ _} {_ _} α f g := Hom₂.ext <| by
    dsimp [whiskerRightHom₂]; simp [Strict.associator_eqToIso]
  whisker_assoc {_ _ _ _} f {_ _} α g := Hom₂.ext <| by
    dsimp [whiskerLeftHom₂, whiskerRightHom₂]; simp [Strict.associator_eqToIso]
  whisker_exchange {_ _ _} {_ _} {_ _} α β := Hom₂.ext (Bicategory.whisker_exchange α.cell₂ β.cell₂)
  pentagon {_ _ _ _ _} f g h k := Hom₂.ext <| by
    have h₁ : (eqToHom (assoc_hom f g h) : (f ≫ g) ≫ h ⟶ f ≫ (g ≫ h)).cell₂ =
        eqToHom (Strict.assoc f.hom g.hom h.hom) := hom₂_eqToHom_cell₂ _
    have h₂ : (eqToHom (assoc_hom f (g ≫ h) k) : (f ≫ (g ≫ h)) ≫ k ⟶ f ≫ ((g ≫ h) ≫ k)).cell₂ =
        eqToHom (Strict.assoc f.hom (g.hom ≫ h.hom) k.hom) := hom₂_eqToHom_cell₂ _
    have h₃ : (eqToHom (assoc_hom g h k) : (g ≫ h) ≫ k ⟶ g ≫ (h ≫ k)).cell₂ =
        eqToHom (Strict.assoc g.hom h.hom k.hom) := hom₂_eqToHom_cell₂ _
    have h₄ : (eqToHom (assoc_hom (f ≫ g) h k) : ((f ≫ g) ≫ h) ≫ k ⟶ (f ≫ g) ≫ (h ≫ k)).cell₂ =
        eqToHom (Strict.assoc (f.hom ≫ g.hom) h.hom k.hom) := hom₂_eqToHom_cell₂ _
    have h₅ : (eqToHom (assoc_hom f g (h ≫ k)) : (f ≫ g) ≫ (h ≫ k) ⟶ f ≫ (g ≫ (h ≫ k))).cell₂ =
        eqToHom (Strict.assoc f.hom g.hom (h.hom ≫ k.hom)) := hom₂_eqToHom_cell₂ _
    dsimp only [whiskerLeftHom₂, whiskerRightHom₂, hom₂_comp_cell₂, eqToIso.hom]
    rw [h₁, h₂, h₃, h₄, h₅, Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom,
      eqToHom_trans_assoc, eqToHom_trans, eqToHom_trans]
  triangle {_ _ _} f g := Hom₂.ext <| by
    have h₁ : (eqToHom (assoc_hom f (𝟙 _) g) : (f ≫ 𝟙 _) ≫ g ⟶ f ≫ (𝟙 _ ≫ g)).cell₂ =
        eqToHom (Strict.assoc f.hom (𝟙 _) g.hom) := by
      rw [hom₂_eqToHom_cell₂]
    have h₂ : (eqToHom (id_comp_hom g) : 𝟙 _ ≫ g ⟶ g).cell₂ =
        eqToHom (Strict.id_comp g.hom) := by
      rw [hom₂_eqToHom_cell₂]
    have h₃ : (eqToHom (comp_id_hom f) : f ≫ 𝟙 _ ⟶ f).cell₂ =
        eqToHom (Strict.comp_id f.hom) := by
      rw [hom₂_eqToHom_cell₂]
    dsimp only [whiskerLeftHom₂, whiskerRightHom₂, hom₂_comp_cell₂, eqToIso.hom]
    rw [h₁, h₂, h₃, Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight, eqToHom_trans]

/-- `StrictAlgStrictCat M` (`M-Alg_s`) is a strict 2-category. -/
instance instStrict : Bicategory.Strict (StrictAlgStrictCat M) where
  id_comp := id_comp_hom
  comp_id := comp_id_hom
  assoc := assoc_hom
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

end StrictAlgStrictCat

end TwoMonad

end TwoMonad

/-! ### Non-Degenerate Colax Algebra Witness on `Cat.{0, 0}` -/

section CatWitness

lemma fin2_hom_subsingleton_alg (x y : Fin 2) : Subsingleton (x ⟶ y) :=
  inferInstance

/-- Constant-at-`0` functor `Fin 2 ⥤ Fin 2`. -/
def constZeroFin2 : Fin 2 ⥤ Fin 2 :=
  (Functor.const (Fin 2)).obj (0 : Fin 2)

/-- Counitor natural transformation `constZeroFin2 ⟶ 𝟭 (Fin 2)` with component `0 ≤ x`. -/
def constZeroCounitor : constZeroFin2 ⟶ 𝟭 (Fin 2) where
  app x := homOfLE (Fin.zero_le x)
  naturality {_ _} _ := (fin2_hom_subsingleton_alg _ _).elim _ _

/-- Colax algebra on `Cat.of (Fin 2)` for the identity 2-monad on `Cat.{0, 0}` whose counitor is
`constZeroCounitor` (`0 ⟶ x`), which is non-invertible at `x = 1`. -/
abbrev fin2ConstZeroColaxAlgebra :
    (TwoMonad.id Cat.{0, 0}).toPseudomonad.ColaxAlgebra where
  carrier := Cat.of (Fin 2)
  act := (constZeroFin2.toCatHom : Cat.of (Fin 2) ⟶ Cat.of (Fin 2))
  coassoc := eqToHom (by
    dsimp [TwoMonad.toPseudomonad, TwoMonad.id]
    apply Cat.Hom.ext
    exact Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ (fin2_hom_subsingleton_alg _ _).elim _ _))
  counitor := by
    dsimp [TwoMonad.toPseudomonad, TwoMonad.id]
    exact eqToHom (Strict.id_comp _) ≫ constZeroCounitor.toCatHom₂
  coassoc_coherence := by
    dsimp [TwoMonad.toPseudomonad, TwoMonad.id]; ext x
    exact (fin2_hom_subsingleton_alg _ _).elim _ _
  left_counit := by
    dsimp [TwoMonad.toPseudomonad, TwoMonad.id]; ext x
    exact (fin2_hom_subsingleton_alg _ _).elim _ _
  right_counit := by
    dsimp [TwoMonad.toPseudomonad, TwoMonad.id]; ext x
    exact (fin2_hom_subsingleton_alg _ _).elim _ _

/-- On `Cat.{0, 0}`, there exists a strict 2-monad and a colax algebra for it whose counitor is not
an isomorphism (so it is neither normal nor a pseudo algebra). -/
theorem exists_nontrivial_colaxAlgebra :
    ∃ (M : TwoMonad Cat.{0, 0}) (A : M.toPseudomonad.ColaxAlgebra), ¬ A.IsNormal := by
  refine ⟨TwoMonad.id Cat.{0, 0}, fin2ConstZeroColaxAlgebra, ?_⟩
  rw [Pseudomonad.ColaxAlgebra.isNormal_iff]
  rintro ⟨⟨invHom, _, _⟩⟩
  have h10 : (1 : Fin 2) ⟶ (0 : Fin 2) := invHom.toNatTrans.app (1 : Fin 2)
  exact Nat.not_succ_le_zero 0 (leOfHom h10)

end CatWitness

end CategoryTheory.Bicategory
