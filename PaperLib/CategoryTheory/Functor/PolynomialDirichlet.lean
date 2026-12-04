module

public import PaperLib.CategoryTheory.Functor.PolynomialFunctor.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Dirichlet Symmetric Monoidal Closed Structure on Polynomial Functors

This module equips `PaperLib.CategoryTheory.PolynomialFunctor.{u, u}` with the Dirichlet tensor
product $P \otimes Q$, its symmetric monoidal category structure with unit $y = \mathrm{yon}$, and
its monoidal closed internal hom $[P, Q]$ satisfying $(P \otimes A \longrightarrow Q) \simeq
(A \longrightarrow [P, Q])$.

On objects, the Dirichlet tensor product multiplies both positions and direction fibers:
$$(P \otimes Q).\mathrm{pos} = P.\mathrm{pos} \times Q.\mathrm{pos}, \qquad
  (P \otimes Q).\mathrm{dir}(p, q) = P.\mathrm{dir}(p) \times Q.\mathrm{dir}(q).$$
The internal hom $[P, Q]$ has polynomial morphisms $P \longrightarrow Q$ as positions and dependent
pairs $(i : P.\mathrm{pos}) \times Q.\mathrm{dir}(\varphi.\mathrm{onPos}(i))$ as directions at
$\varphi : P \longrightarrow Q$.

## Main declarations

* `PolynomialFunctor.dirichletTensorObj`, `PolynomialFunctor.dirichletTensorHom`,
  `PolynomialFunctor.dirichletWhiskerLeft`, `PolynomialFunctor.dirichletWhiskerRight`,
  `PolynomialFunctor.dirichletAssociator`, `PolynomialFunctor.dirichletLeftUnitor`,
  `PolynomialFunctor.dirichletRightUnitor`, `PolynomialFunctor.instMonoidalCategory`:
  the Dirichlet monoidal category structure on `PolynomialFunctor.{u, u}` with unit `yon.{u, u}`.
* `PolynomialFunctor.dirichletBraiding`, `PolynomialFunctor.instBraidedCategory`,
  `PolynomialFunctor.instSymmetricCategory`: symmetric braiding swapping both positions and
  directions.
* `PolynomialFunctor.dirichletIHomObj`, `PolynomialFunctor.dirichletIHomMap`,
  `PolynomialFunctor.dirichletIHomFunctor`, `PolynomialFunctor.dirichletCoev`,
  `PolynomialFunctor.dirichletEv`, `PolynomialFunctor.dirichletLeftHomEquiv`,
  `PolynomialFunctor.dirichletHomEquiv`, `PolynomialFunctor.dirichletAdjunction`,
  `PolynomialFunctor.instClosed`, `PolynomialFunctor.instMonoidalClosed`:
  internal hom functor, evaluation, coevaluation, currying equivalences, and monoidal closed
  structure on `PolynomialFunctor.{u, u}`.
* `PolynomialFunctor.ihomPosEquivHom`, `PolynomialFunctor.ihomYonIso`:
  canonical identification of internal-hom positions with polynomial morphisms and unit
  isomorphism $[y, P] \cong P$.
* `PolynomialFunctor.linearTensorLinearIso`, `PolynomialFunctor.reprTensorReprIso`,
  `PolynomialFunctor.constTensorConstIso`,
  `PolynomialFunctor.instNontrivialIHomLinearBoolPos`,
  `PolynomialFunctor.instNontrivialIHomLinearBoolDir`,
  `PolynomialFunctor.instNontrivialIHomReprBoolLinearBoolPos`,
  `PolynomialFunctor.not_nonempty_iso_dirichletTensor_prod_linear_bool`:
  structural isomorphisms and non-degenerate separation witnesses on `PolynomialFunctor.{0, 0}`.

## Axioms

All results in this module are proved under standard Lean axioms.
-/

open CategoryTheory
open MonoidalCategory BraidedCategory

public section

universe u

namespace PaperLib.CategoryTheory

namespace PolynomialFunctor

/-! ### Dirichlet Tensor Product and Monoidal Category Structure -/

/-- The Dirichlet tensor product $P \otimes Q$ of two polynomial functors, multiplying positions
`P.pos × Q.pos` and direction fibers `P.dir c.1 × Q.dir c.2`. -/
@[expose] def dirichletTensorObj (P Q : PolynomialFunctor.{u, u}) : PolynomialFunctor.{u, u} :=
  ⟨P.pos × Q.pos, fun c ↦ P.dir c.1 × Q.dir c.2⟩

/-- Definitional unfolding of `dirichletTensorObj`. -/
lemma dirichletTensorObj_def (P Q : PolynomialFunctor.{u, u}) :
    dirichletTensorObj P Q = ⟨P.pos × Q.pos, fun c ↦ P.dir c.1 × Q.dir c.2⟩ := rfl

@[simp, grind =] lemma dirichletTensorObj_pos (P Q : PolynomialFunctor.{u, u}) :
    (dirichletTensorObj P Q).pos = (P.pos × Q.pos) := rfl

@[simp, grind =] lemma dirichletTensorObj_dir (P Q : PolynomialFunctor.{u, u})
    (c : (dirichletTensorObj P Q).pos) :
    (dirichletTensorObj P Q).dir c = (P.dir c.1 × Q.dir c.2) := rfl

/-- Left whiskering `P ◁ g : dirichletTensorObj P Q₁ ⟶ dirichletTensorObj P Q₂` for the Dirichlet
tensor product. -/
@[expose] def dirichletWhiskerLeft (P : PolynomialFunctor.{u, u}) {Q₁ Q₂ : PolynomialFunctor.{u, u}}
    (g : Q₁ ⟶ Q₂) : dirichletTensorObj P Q₁ ⟶ dirichletTensorObj P Q₂ where
  onPos c := (c.1, g.onPos c.2)
  onDir c d := (d.1, g.onDir c.2 d.2)

/-- Definitional unfolding of `dirichletWhiskerLeft`. -/
lemma dirichletWhiskerLeft_def (P : PolynomialFunctor.{u, u}) {Q₁ Q₂ : PolynomialFunctor.{u, u}}
    (g : Q₁ ⟶ Q₂) :
    dirichletWhiskerLeft P g =
      ⟨fun c ↦ (c.1, g.onPos c.2), fun c d ↦ (d.1, g.onDir c.2 d.2)⟩ := rfl

@[simp, grind =] lemma dirichletWhiskerLeft_onPos (P : PolynomialFunctor.{u, u})
    {Q₁ Q₂ : PolynomialFunctor.{u, u}} (g : Q₁ ⟶ Q₂) (c : (dirichletTensorObj P Q₁).pos) :
    (dirichletWhiskerLeft P g).onPos c = (c.1, g.onPos c.2) := rfl

@[simp, grind =] lemma dirichletWhiskerLeft_onDir (P : PolynomialFunctor.{u, u})
    {Q₁ Q₂ : PolynomialFunctor.{u, u}} (g : Q₁ ⟶ Q₂) (c : (dirichletTensorObj P Q₁).pos)
    (d : P.dir c.1 × Q₂.dir (g.onPos c.2)) :
    (dirichletWhiskerLeft P g).onDir c d = (d.1, g.onDir c.2 d.2) := rfl

/-- Right whiskering `f ▷ Q : dirichletTensorObj P₁ Q ⟶ dirichletTensorObj P₂ Q` for the Dirichlet
tensor product. -/
@[expose] def dirichletWhiskerRight {P₁ P₂ : PolynomialFunctor.{u, u}} (f : P₁ ⟶ P₂)
    (Q : PolynomialFunctor.{u, u}) : dirichletTensorObj P₁ Q ⟶ dirichletTensorObj P₂ Q where
  onPos c := (f.onPos c.1, c.2)
  onDir c d := (f.onDir c.1 d.1, d.2)

/-- Definitional unfolding of `dirichletWhiskerRight`. -/
lemma dirichletWhiskerRight_def {P₁ P₂ : PolynomialFunctor.{u, u}} (f : P₁ ⟶ P₂)
    (Q : PolynomialFunctor.{u, u}) :
    dirichletWhiskerRight f Q =
      ⟨fun c ↦ (f.onPos c.1, c.2), fun c d ↦ (f.onDir c.1 d.1, d.2)⟩ := rfl

@[simp, grind =] lemma dirichletWhiskerRight_onPos {P₁ P₂ : PolynomialFunctor.{u, u}}
    (f : P₁ ⟶ P₂) (Q : PolynomialFunctor.{u, u}) (c : (dirichletTensorObj P₁ Q).pos) :
    (dirichletWhiskerRight f Q).onPos c = (f.onPos c.1, c.2) := rfl

@[simp, grind =] lemma dirichletWhiskerRight_onDir {P₁ P₂ : PolynomialFunctor.{u, u}}
    (f : P₁ ⟶ P₂) (Q : PolynomialFunctor.{u, u}) (c : (dirichletTensorObj P₁ Q).pos)
    (d : P₂.dir (f.onPos c.1) × Q.dir c.2) :
    (dirichletWhiskerRight f Q).onDir c d = (f.onDir c.1 d.1, d.2) := rfl

/-- Dirichlet tensor product of morphisms `f ⊗ₘ g`. -/
@[expose] def dirichletTensorHom {P₁ Q₁ P₂ Q₂ : PolynomialFunctor.{u, u}}
    (f : P₁ ⟶ Q₁) (g : P₂ ⟶ Q₂) :
    dirichletTensorObj P₁ P₂ ⟶ dirichletTensorObj Q₁ Q₂ where
  onPos c := (f.onPos c.1, g.onPos c.2)
  onDir c d := (f.onDir c.1 d.1, g.onDir c.2 d.2)

/-- Definitional unfolding of `dirichletTensorHom`. -/
lemma dirichletTensorHom_def {P₁ Q₁ P₂ Q₂ : PolynomialFunctor.{u, u}} (f : P₁ ⟶ Q₁) (g : P₂ ⟶ Q₂) :
    dirichletTensorHom f g =
      ⟨fun c ↦ (f.onPos c.1, g.onPos c.2), fun c d ↦ (f.onDir c.1 d.1, g.onDir c.2 d.2)⟩ := rfl

@[simp, grind =] lemma dirichletTensorHom_onPos {P₁ Q₁ P₂ Q₂ : PolynomialFunctor.{u, u}}
    (f : P₁ ⟶ Q₁) (g : P₂ ⟶ Q₂) (c : (dirichletTensorObj P₁ P₂).pos) :
    (dirichletTensorHom f g).onPos c = (f.onPos c.1, g.onPos c.2) := rfl

@[simp, grind =] lemma dirichletTensorHom_onDir {P₁ Q₁ P₂ Q₂ : PolynomialFunctor.{u, u}}
    (f : P₁ ⟶ Q₁) (g : P₂ ⟶ Q₂) (c : (dirichletTensorObj P₁ P₂).pos)
    (d : Q₁.dir (f.onPos c.1) × Q₂.dir (g.onPos c.2)) :
    (dirichletTensorHom f g).onDir c d = (f.onDir c.1 d.1, g.onDir c.2 d.2) := rfl

/-- Associator isomorphism for the Dirichlet tensor product on `PolynomialFunctor.{u, u}`. -/
@[expose] def dirichletAssociator (P Q R : PolynomialFunctor.{u, u}) :
    dirichletTensorObj (dirichletTensorObj P Q) R ≅
      dirichletTensorObj P (dirichletTensorObj Q R) where
  hom := ⟨fun c ↦ (c.1.1, (c.1.2, c.2)), fun _ d ↦ ((d.1, d.2.1), d.2.2)⟩
  inv := ⟨fun c ↦ ((c.1, c.2.1), c.2.2), fun _ d ↦ (d.1.1, (d.1.2, d.2))⟩
  hom_inv_id := hom_ext rfl HEq.rfl
  inv_hom_id := hom_ext rfl HEq.rfl

@[simp, grind =] lemma dirichletAssociator_hom_onPos (P Q R : PolynomialFunctor.{u, u})
    (c : (dirichletTensorObj (dirichletTensorObj P Q) R).pos) :
    (dirichletAssociator P Q R).hom.onPos c = (c.1.1, (c.1.2, c.2)) := rfl

@[simp, grind =] lemma dirichletAssociator_hom_onDir (P Q R : PolynomialFunctor.{u, u})
    (c : (dirichletTensorObj (dirichletTensorObj P Q) R).pos)
    (d : P.dir c.1.1 × (Q.dir c.1.2 × R.dir c.2)) :
    (dirichletAssociator P Q R).hom.onDir c d = ((d.1, d.2.1), d.2.2) := rfl

@[simp, grind =] lemma dirichletAssociator_inv_onPos (P Q R : PolynomialFunctor.{u, u})
    (c : (dirichletTensorObj P (dirichletTensorObj Q R)).pos) :
    (dirichletAssociator P Q R).inv.onPos c = ((c.1, c.2.1), c.2.2) := rfl

@[simp, grind =] lemma dirichletAssociator_inv_onDir (P Q R : PolynomialFunctor.{u, u})
    (c : (dirichletTensorObj P (dirichletTensorObj Q R)).pos)
    (d : (P.dir c.1 × Q.dir c.2.1) × R.dir c.2.2) :
    (dirichletAssociator P Q R).inv.onDir c d = (d.1.1, (d.1.2, d.2)) := rfl

/-- Left unitor isomorphism `yon ⊗ P ≅ P` for the Dirichlet tensor product. -/
@[expose] def dirichletLeftUnitor (P : PolynomialFunctor.{u, u}) :
    dirichletTensorObj yon.{u, u} P ≅ P where
  hom := ⟨fun c ↦ c.2, fun _ d ↦ (PUnit.unit, d)⟩
  inv := ⟨fun p ↦ (PUnit.unit, p), fun _ d ↦ d.2⟩
  hom_inv_id := hom_ext' (fun ⟨⟨⟩, _⟩ ↦ rfl) fun ⟨⟨⟩, _⟩ ⟨⟨⟩, _⟩ ↦ rfl
  inv_hom_id := hom_ext rfl HEq.rfl

@[simp, grind =] lemma dirichletLeftUnitor_hom_onPos (P : PolynomialFunctor.{u, u})
    (c : (dirichletTensorObj yon.{u, u} P).pos) :
    (dirichletLeftUnitor P).hom.onPos c = c.2 := rfl

@[simp, grind =] lemma dirichletLeftUnitor_hom_onDir (P : PolynomialFunctor.{u, u})
    (c : (dirichletTensorObj yon.{u, u} P).pos) (d : P.dir c.2) :
    (dirichletLeftUnitor P).hom.onDir c d = (PUnit.unit, d) := rfl

@[simp, grind =] lemma dirichletLeftUnitor_inv_onPos (P : PolynomialFunctor.{u, u}) (p : P.pos) :
    (dirichletLeftUnitor P).inv.onPos p = (PUnit.unit, p) := rfl

@[simp, grind =] lemma dirichletLeftUnitor_inv_onDir (P : PolynomialFunctor.{u, u}) (p : P.pos)
    (d : PUnit.{u + 1} × P.dir p) :
    (dirichletLeftUnitor P).inv.onDir p d = d.2 := rfl

/-- Right unitor isomorphism `P ⊗ yon ≅ P` for the Dirichlet tensor product. -/
@[expose] def dirichletRightUnitor (P : PolynomialFunctor.{u, u}) :
    dirichletTensorObj P yon.{u, u} ≅ P where
  hom := ⟨fun c ↦ c.1, fun _ d ↦ (d, PUnit.unit)⟩
  inv := ⟨fun p ↦ (p, PUnit.unit), fun _ d ↦ d.1⟩
  hom_inv_id := hom_ext' (fun ⟨_, ⟨⟩⟩ ↦ rfl) fun ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ ↦ rfl
  inv_hom_id := hom_ext rfl HEq.rfl

@[simp, grind =] lemma dirichletRightUnitor_hom_onPos (P : PolynomialFunctor.{u, u})
    (c : (dirichletTensorObj P yon.{u, u}).pos) :
    (dirichletRightUnitor P).hom.onPos c = c.1 := rfl

@[simp, grind =] lemma dirichletRightUnitor_hom_onDir (P : PolynomialFunctor.{u, u})
    (c : (dirichletTensorObj P yon.{u, u}).pos) (d : P.dir c.1) :
    (dirichletRightUnitor P).hom.onDir c d = (d, PUnit.unit) := rfl

@[simp, grind =] lemma dirichletRightUnitor_inv_onPos (P : PolynomialFunctor.{u, u}) (p : P.pos) :
    (dirichletRightUnitor P).inv.onPos p = (p, PUnit.unit) := rfl

@[simp, grind =] lemma dirichletRightUnitor_inv_onDir (P : PolynomialFunctor.{u, u}) (p : P.pos)
    (d : P.dir p × PUnit.{u + 1}) :
    (dirichletRightUnitor P).inv.onDir p d = d.1 := rfl

/-- Dirichlet monoidal category structure on `PolynomialFunctor.{u, u}` with tensor product
`dirichletTensorObj` and unit `yon.{u, u}`. -/
instance instMonoidalCategory : MonoidalCategory.{u} PolynomialFunctor.{u, u} where
  tensorObj := dirichletTensorObj
  whiskerLeft := dirichletWhiskerLeft
  whiskerRight := dirichletWhiskerRight
  tensorHom := dirichletTensorHom
  tensorUnit := yon.{u, u}
  associator := dirichletAssociator
  leftUnitor := dirichletLeftUnitor
  rightUnitor := dirichletRightUnitor
  tensorHom_def _ _ := hom_ext rfl HEq.rfl
  id_tensorHom_id _ _ := hom_ext rfl HEq.rfl
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext rfl HEq.rfl
  whiskerLeft_id _ _ := hom_ext rfl HEq.rfl
  id_whiskerRight _ _ := hom_ext rfl HEq.rfl
  associator_naturality _ _ _ := hom_ext rfl HEq.rfl
  leftUnitor_naturality _ := hom_ext' (fun _ ↦ rfl) fun _ _ ↦ rfl
  rightUnitor_naturality _ := hom_ext' (fun _ ↦ rfl) fun _ _ ↦ rfl
  pentagon _ _ _ _ := hom_ext rfl HEq.rfl
  triangle _ _ := hom_ext' (fun ⟨⟨_, ⟨⟩⟩, _⟩ ↦ rfl) fun ⟨⟨_, ⟨⟩⟩, _⟩ ⟨_, _⟩ ↦ rfl

/-- Definitional identification of `P ⊗ Q` with `dirichletTensorObj P Q`. -/
lemma tensorObj_def (P Q : PolynomialFunctor.{u, u}) : P ⊗ Q = dirichletTensorObj P Q := rfl

/-- Definitional identification of `𝟙_ PolynomialFunctor.{u, u}` with `yon.{u, u}`. -/
lemma tensorUnit_def : (𝟙_ PolynomialFunctor.{u, u}) = yon.{u, u} := rfl

@[simp, grind =] lemma tensorObj_pos (P Q : PolynomialFunctor.{u, u}) :
    (P ⊗ Q).pos = (P.pos × Q.pos) := rfl

@[simp, grind =] lemma tensorObj_dir (P Q : PolynomialFunctor.{u, u}) (c : (P ⊗ Q).pos) :
    (P ⊗ Q).dir c = (P.dir c.1 × Q.dir c.2) := rfl

@[simp, grind =] lemma tensorUnit_pos :
    (𝟙_ PolynomialFunctor.{u, u}).pos = PUnit.{u + 1} := rfl

@[simp, grind =] lemma tensorUnit_dir (c : (𝟙_ PolynomialFunctor.{u, u}).pos) :
    (𝟙_ PolynomialFunctor.{u, u}).dir c = PUnit.{u + 1} := rfl

@[simp, grind =] lemma tensorHom_onPos {P₁ Q₁ P₂ Q₂ : PolynomialFunctor.{u, u}}
    (f : P₁ ⟶ Q₁) (g : P₂ ⟶ Q₂) (c : (P₁ ⊗ P₂).pos) :
    (f ⊗ₘ g).onPos c = (f.onPos c.1, g.onPos c.2) := rfl

@[simp, grind =] lemma tensorHom_onDir {P₁ Q₁ P₂ Q₂ : PolynomialFunctor.{u, u}}
    (f : P₁ ⟶ Q₁) (g : P₂ ⟶ Q₂) (c : (P₁ ⊗ P₂).pos)
    (d : Q₁.dir (f.onPos c.1) × Q₂.dir (g.onPos c.2)) :
    (f ⊗ₘ g).onDir c d = (f.onDir c.1 d.1, g.onDir c.2 d.2) := rfl

@[simp, grind =] lemma whiskerLeft_onPos (P : PolynomialFunctor.{u, u})
    {Q₁ Q₂ : PolynomialFunctor.{u, u}} (g : Q₁ ⟶ Q₂) (c : (P ⊗ Q₁).pos) :
    (P ◁ g).onPos c = (c.1, g.onPos c.2) := rfl

@[simp, grind =] lemma whiskerLeft_onDir (P : PolynomialFunctor.{u, u})
    {Q₁ Q₂ : PolynomialFunctor.{u, u}} (g : Q₁ ⟶ Q₂) (c : (P ⊗ Q₁).pos)
    (d : P.dir c.1 × Q₂.dir (g.onPos c.2)) :
    (P ◁ g).onDir c d = (d.1, g.onDir c.2 d.2) := rfl

@[simp, grind =] lemma whiskerRight_onPos {P₁ P₂ : PolynomialFunctor.{u, u}}
    (f : P₁ ⟶ P₂) (Q : PolynomialFunctor.{u, u}) (c : (P₁ ⊗ Q).pos) :
    (f ▷ Q).onPos c = (f.onPos c.1, c.2) := rfl

@[simp, grind =] lemma whiskerRight_onDir {P₁ P₂ : PolynomialFunctor.{u, u}}
    (f : P₁ ⟶ P₂) (Q : PolynomialFunctor.{u, u}) (c : (P₁ ⊗ Q).pos)
    (d : P₂.dir (f.onPos c.1) × Q.dir c.2) :
    (f ▷ Q).onDir c d = (f.onDir c.1 d.1, d.2) := rfl

@[simp, grind =] lemma associator_hom_onPos (P Q R : PolynomialFunctor.{u, u})
    (c : ((P ⊗ Q) ⊗ R).pos) :
    (α_ P Q R).hom.onPos c = (c.1.1, (c.1.2, c.2)) := rfl

@[simp, grind =] lemma associator_hom_onDir (P Q R : PolynomialFunctor.{u, u})
    (c : ((P ⊗ Q) ⊗ R).pos) (d : P.dir c.1.1 × (Q.dir c.1.2 × R.dir c.2)) :
    (α_ P Q R).hom.onDir c d = ((d.1, d.2.1), d.2.2) := rfl

@[simp, grind =] lemma associator_inv_onPos (P Q R : PolynomialFunctor.{u, u})
    (c : (P ⊗ (Q ⊗ R)).pos) :
    (α_ P Q R).inv.onPos c = ((c.1, c.2.1), c.2.2) := rfl

@[simp, grind =] lemma associator_inv_onDir (P Q R : PolynomialFunctor.{u, u})
    (c : (P ⊗ (Q ⊗ R)).pos) (d : (P.dir c.1 × Q.dir c.2.1) × R.dir c.2.2) :
    (α_ P Q R).inv.onDir c d = (d.1.1, (d.1.2, d.2)) := rfl

@[simp, grind =] lemma leftUnitor_hom_onPos (P : PolynomialFunctor.{u, u})
    (c : ((𝟙_ PolynomialFunctor.{u, u}) ⊗ P).pos) :
    (λ_ P).hom.onPos c = c.2 := rfl

@[simp, grind =] lemma leftUnitor_hom_onDir (P : PolynomialFunctor.{u, u})
    (c : ((𝟙_ PolynomialFunctor.{u, u}) ⊗ P).pos) (d : P.dir c.2) :
    (λ_ P).hom.onDir c d = (PUnit.unit, d) := rfl

@[simp, grind =] lemma leftUnitor_inv_onPos (P : PolynomialFunctor.{u, u}) (p : P.pos) :
    (λ_ P).inv.onPos p = (PUnit.unit, p) := rfl

@[simp, grind =] lemma leftUnitor_inv_onDir (P : PolynomialFunctor.{u, u}) (p : P.pos)
    (d : PUnit.{u + 1} × P.dir p) :
    (λ_ P).inv.onDir p d = d.2 := rfl

@[simp, grind =] lemma rightUnitor_hom_onPos (P : PolynomialFunctor.{u, u})
    (c : (P ⊗ (𝟙_ PolynomialFunctor.{u, u})).pos) :
    (ρ_ P).hom.onPos c = c.1 := rfl

@[simp, grind =] lemma rightUnitor_hom_onDir (P : PolynomialFunctor.{u, u})
    (c : (P ⊗ (𝟙_ PolynomialFunctor.{u, u})).pos) (d : P.dir c.1) :
    (ρ_ P).hom.onDir c d = (d, PUnit.unit) := rfl

@[simp, grind =] lemma rightUnitor_inv_onPos (P : PolynomialFunctor.{u, u}) (p : P.pos) :
    (ρ_ P).inv.onPos p = (p, PUnit.unit) := rfl

@[simp, grind =] lemma rightUnitor_inv_onDir (P : PolynomialFunctor.{u, u}) (p : P.pos)
    (d : P.dir p × PUnit.{u + 1}) :
    (ρ_ P).inv.onDir p d = d.1 := rfl

/-! ### Braiding and Symmetric Monoidal Category Structure -/

/-- Symmetry braiding isomorphism `P ⊗ Q ≅ Q ⊗ P` swapping both positions and direction pairs. -/
@[expose] def dirichletBraiding (P Q : PolynomialFunctor.{u, u}) : P ⊗ Q ≅ Q ⊗ P where
  hom := ⟨fun c ↦ (c.2, c.1), fun _ d ↦ (d.2, d.1)⟩
  inv := ⟨fun c ↦ (c.2, c.1), fun _ d ↦ (d.2, d.1)⟩
  hom_inv_id := hom_ext rfl HEq.rfl
  inv_hom_id := hom_ext rfl HEq.rfl

@[simp, grind =] lemma dirichletBraiding_hom_onPos (P Q : PolynomialFunctor.{u, u})
    (c : (P ⊗ Q).pos) : (dirichletBraiding P Q).hom.onPos c = (c.2, c.1) := rfl

@[simp, grind =] lemma dirichletBraiding_hom_onDir (P Q : PolynomialFunctor.{u, u})
    (c : (P ⊗ Q).pos) (d : Q.dir c.2 × P.dir c.1) :
    (dirichletBraiding P Q).hom.onDir c d = (d.2, d.1) := rfl

@[simp, grind =] lemma dirichletBraiding_inv_onPos (P Q : PolynomialFunctor.{u, u})
    (c : (Q ⊗ P).pos) : (dirichletBraiding P Q).inv.onPos c = (c.2, c.1) := rfl

@[simp, grind =] lemma dirichletBraiding_inv_onDir (P Q : PolynomialFunctor.{u, u})
    (c : (Q ⊗ P).pos) (d : P.dir c.2 × Q.dir c.1) :
    (dirichletBraiding P Q).inv.onDir c d = (d.2, d.1) := rfl

/-- Braided monoidal category structure on `PolynomialFunctor.{u, u}` for the Dirichlet tensor
product. -/
instance instBraidedCategory : BraidedCategory.{u} PolynomialFunctor.{u, u} where
  braiding := dirichletBraiding
  braiding_naturality_right _ {_ _} _ := hom_ext rfl HEq.rfl
  braiding_naturality_left {_ _} _ _ := hom_ext rfl HEq.rfl
  hexagon_forward _ _ _ := hom_ext rfl HEq.rfl
  hexagon_reverse _ _ _ := hom_ext rfl HEq.rfl

/-- Symmetric monoidal category structure on `PolynomialFunctor.{u, u}` for the Dirichlet tensor
product. -/
instance instSymmetricCategory : SymmetricCategory.{u} PolynomialFunctor.{u, u} where
  symmetry _ _ := hom_ext rfl HEq.rfl

@[simp, grind =] lemma braiding_hom_onPos (P Q : PolynomialFunctor.{u, u}) (c : (P ⊗ Q).pos) :
    (β_ P Q).hom.onPos c = (c.2, c.1) := rfl

@[simp, grind =] lemma braiding_hom_onDir (P Q : PolynomialFunctor.{u, u}) (c : (P ⊗ Q).pos)
    (d : Q.dir c.2 × P.dir c.1) :
    (β_ P Q).hom.onDir c d = (d.2, d.1) := rfl

@[simp, grind =] lemma braiding_inv_onPos (P Q : PolynomialFunctor.{u, u}) (c : (Q ⊗ P).pos) :
    (β_ P Q).inv.onPos c = (c.2, c.1) := rfl

@[simp, grind =] lemma braiding_inv_onDir (P Q : PolynomialFunctor.{u, u}) (c : (Q ⊗ P).pos)
    (d : P.dir c.2 × Q.dir c.1) :
    (β_ P Q).inv.onDir c d = (d.2, d.1) := rfl

/-! ### Dirichlet Internal Hom and Monoidal Closed Structure -/

/-- The Dirichlet internal hom object `[P, Q]` of two polynomial functors: its positions are
morphisms `φ : P ⟶ Q`, and its direction fiber at `φ` is the dependent sum
`(i : P.pos) × Q.dir (φ.onPos i)`. -/
@[expose] def dirichletIHomObj (P Q : PolynomialFunctor.{u, u}) : PolynomialFunctor.{u, u} :=
  ⟨P ⟶ Q, fun φ ↦ (i : P.pos) × Q.dir (φ.onPos i)⟩

/-- Definitional unfolding of `dirichletIHomObj`. -/
lemma dirichletIHomObj_def (P Q : PolynomialFunctor.{u, u}) :
    dirichletIHomObj P Q = ⟨P ⟶ Q, fun φ ↦ (i : P.pos) × Q.dir (φ.onPos i)⟩ := rfl

@[simp, grind =] lemma dirichletIHomObj_pos (P Q : PolynomialFunctor.{u, u}) :
    (dirichletIHomObj P Q).pos = (P ⟶ Q) := rfl

@[simp, grind =] lemma dirichletIHomObj_dir (P Q : PolynomialFunctor.{u, u})
    (φ : (dirichletIHomObj P Q).pos) :
    (dirichletIHomObj P Q).dir φ = ((i : P.pos) × Q.dir (φ.onPos i)) := rfl

/-- Covariant action of the Dirichlet internal hom `[P, -]` on a morphism `g : Q ⟶ R`. -/
@[expose] def dirichletIHomMap (P : PolynomialFunctor.{u, u}) {Q R : PolynomialFunctor.{u, u}}
    (g : Q ⟶ R) : dirichletIHomObj P Q ⟶ dirichletIHomObj P R where
  onPos φ := φ ≫ g
  onDir φ d := ⟨d.1, g.onDir (φ.onPos d.1) d.2⟩

/-- Definitional unfolding of `dirichletIHomMap`. -/
lemma dirichletIHomMap_def (P : PolynomialFunctor.{u, u}) {Q R : PolynomialFunctor.{u, u}}
    (g : Q ⟶ R) :
    dirichletIHomMap P g =
      ⟨fun φ ↦ φ ≫ g, fun φ d ↦ ⟨d.1, g.onDir (φ.onPos d.1) d.2⟩⟩ := rfl

@[simp, grind =] lemma dirichletIHomMap_onPos (P : PolynomialFunctor.{u, u})
    {Q R : PolynomialFunctor.{u, u}} (g : Q ⟶ R) (φ : (dirichletIHomObj P Q).pos) :
    (dirichletIHomMap P g).onPos φ = φ ≫ g := rfl

@[simp, grind =] lemma dirichletIHomMap_onDir (P : PolynomialFunctor.{u, u})
    {Q R : PolynomialFunctor.{u, u}} (g : Q ⟶ R) (φ : (dirichletIHomObj P Q).pos)
    (d : (i : P.pos) × R.dir (g.onPos (φ.onPos i))) :
    (dirichletIHomMap P g).onDir φ d = ⟨d.1, g.onDir (φ.onPos d.1) d.2⟩ := rfl

/-- The covariant Dirichlet internal hom functor `[P, -] : PolynomialFunctor ⥤ PolynomialFunctor`.
-/
@[expose] def dirichletIHomFunctor (P : PolynomialFunctor.{u, u}) :
    PolynomialFunctor.{u, u} ⥤ PolynomialFunctor.{u, u} where
  obj := dirichletIHomObj P
  map := dirichletIHomMap P
  map_id _ := hom_ext rfl HEq.rfl
  map_comp _ _ := hom_ext rfl HEq.rfl

@[simp, grind =] lemma dirichletIHomFunctor_obj (P Q : PolynomialFunctor.{u, u}) :
    (dirichletIHomFunctor P).obj Q = dirichletIHomObj P Q := rfl

@[simp, grind =] lemma dirichletIHomFunctor_map (P : PolynomialFunctor.{u, u})
    {Q R : PolynomialFunctor.{u, u}} (g : Q ⟶ R) :
    (dirichletIHomFunctor P).map g = dirichletIHomMap P g := rfl

/-- Coevaluation (unit) morphism `A ⟶ [P, P ⊗ A]` of the Dirichlet tensor-hom adjunction. -/
@[expose] def dirichletCoev (P A : PolynomialFunctor.{u, u}) :
    A ⟶ dirichletIHomObj P (P ⊗ A) where
  onPos a := ⟨fun p ↦ (p, a), fun _ d ↦ d.1⟩
  onDir _ d := d.2.2

/-- Definitional unfolding of `dirichletCoev`. -/
lemma dirichletCoev_def (P A : PolynomialFunctor.{u, u}) :
    dirichletCoev P A = ⟨fun a ↦ ⟨fun p ↦ (p, a), fun _ d ↦ d.1⟩, fun _ d ↦ d.2.2⟩ := rfl

@[simp, grind =] lemma dirichletCoev_onPos (P A : PolynomialFunctor.{u, u}) (a : A.pos) :
    (dirichletCoev P A).onPos a = ⟨fun p ↦ (p, a), fun _ d ↦ d.1⟩ := rfl

@[simp, grind =] lemma dirichletCoev_onDir (P A : PolynomialFunctor.{u, u}) (a : A.pos)
    (d : (i : P.pos) × (P.dir i × A.dir a)) :
    (dirichletCoev P A).onDir a d = d.2.2 := rfl

/-- Evaluation (counit) morphism `P ⊗ [P, Q] ⟶ Q` of the Dirichlet tensor-hom adjunction. -/
@[expose] def dirichletEv (P Q : PolynomialFunctor.{u, u}) : P ⊗ dirichletIHomObj P Q ⟶ Q where
  onPos c := c.2.onPos c.1
  onDir c dq := (c.2.onDir c.1 dq, ⟨c.1, dq⟩)

/-- Definitional unfolding of `dirichletEv`. -/
lemma dirichletEv_def (P Q : PolynomialFunctor.{u, u}) :
    dirichletEv P Q = ⟨fun c ↦ c.2.onPos c.1, fun c dq ↦ (c.2.onDir c.1 dq, ⟨c.1, dq⟩)⟩ := rfl

@[simp, grind =] lemma dirichletEv_onPos (P Q : PolynomialFunctor.{u, u})
    (c : (P ⊗ dirichletIHomObj P Q).pos) :
    (dirichletEv P Q).onPos c = c.2.onPos c.1 := rfl

@[simp, grind =] lemma dirichletEv_onDir (P Q : PolynomialFunctor.{u, u})
    (c : (P ⊗ dirichletIHomObj P Q).pos) (dq : Q.dir (c.2.onPos c.1)) :
    (dirichletEv P Q).onDir c dq = (c.2.onDir c.1 dq, ⟨c.1, dq⟩) := rfl

/-- Explicit left-tensor currying equivalence `(P ⊗ A ⟶ Q) ≃ (A ⟶ [P, Q])` matching Mathlib's
convention `tensorLeft P ⊣ ihom P`. -/
@[expose] def dirichletLeftHomEquiv (A P Q : PolynomialFunctor.{u, u}) :
    (P ⊗ A ⟶ Q) ≃ (A ⟶ dirichletIHomObj P Q) where
  toFun f :=
    { onPos := fun a ↦ ⟨fun p ↦ f.onPos (p, a), fun p dq ↦ (f.onDir (p, a) dq).1⟩
      onDir := fun a d ↦ (f.onDir (d.1, a) d.2).2 }
  invFun h :=
    { onPos := fun c ↦ (h.onPos c.2).onPos c.1
      onDir := fun c dq ↦ ((h.onPos c.2).onDir c.1 dq, h.onDir c.2 ⟨c.1, dq⟩) }
  left_inv _ := hom_ext rfl HEq.rfl
  right_inv _ := hom_ext rfl HEq.rfl

@[simp, grind =] lemma dirichletLeftHomEquiv_apply_onPos (A P Q : PolynomialFunctor.{u, u})
    (f : P ⊗ A ⟶ Q) (a : A.pos) :
    (dirichletLeftHomEquiv A P Q f).onPos a =
      ⟨fun p ↦ f.onPos (p, a), fun p dq ↦ (f.onDir (p, a) dq).1⟩ := rfl

@[simp, grind =] lemma dirichletLeftHomEquiv_apply_onDir (A P Q : PolynomialFunctor.{u, u})
    (f : P ⊗ A ⟶ Q) (a : A.pos) (d : (i : P.pos) × Q.dir (f.onPos (i, a))) :
    (dirichletLeftHomEquiv A P Q f).onDir a d = (f.onDir (d.1, a) d.2).2 := rfl

@[simp, grind =] lemma dirichletLeftHomEquiv_symm_onPos (A P Q : PolynomialFunctor.{u, u})
    (h : A ⟶ dirichletIHomObj P Q) (c : (P ⊗ A).pos) :
    ((dirichletLeftHomEquiv A P Q).symm h).onPos c = (h.onPos c.2).onPos c.1 := rfl

@[simp, grind =] lemma dirichletLeftHomEquiv_symm_onDir (A P Q : PolynomialFunctor.{u, u})
    (h : A ⟶ dirichletIHomObj P Q) (c : (P ⊗ A).pos) (dq : Q.dir ((h.onPos c.2).onPos c.1)) :
    ((dirichletLeftHomEquiv A P Q).symm h).onDir c dq =
      ((h.onPos c.2).onDir c.1 dq, h.onDir c.2 ⟨c.1, dq⟩) := rfl

/-- Explicit right-tensor currying equivalence `(A ⊗ P ⟶ Q) ≃ (A ⟶ [P, Q])` for the Dirichlet
tensor product and internal hom. -/
@[expose] def dirichletHomEquiv (A P Q : PolynomialFunctor.{u, u}) :
    (A ⊗ P ⟶ Q) ≃ (A ⟶ dirichletIHomObj P Q) where
  toFun f :=
    { onPos := fun a ↦ ⟨fun p ↦ f.onPos (a, p), fun p dq ↦ (f.onDir (a, p) dq).2⟩
      onDir := fun a d ↦ (f.onDir (a, d.1) d.2).1 }
  invFun h :=
    { onPos := fun c ↦ (h.onPos c.1).onPos c.2
      onDir := fun c dq ↦ (h.onDir c.1 ⟨c.2, dq⟩, (h.onPos c.1).onDir c.2 dq) }
  left_inv _ := hom_ext rfl HEq.rfl
  right_inv _ := hom_ext rfl HEq.rfl

@[simp, grind =] lemma dirichletHomEquiv_apply_onPos (A P Q : PolynomialFunctor.{u, u})
    (f : A ⊗ P ⟶ Q) (a : A.pos) :
    (dirichletHomEquiv A P Q f).onPos a =
      ⟨fun p ↦ f.onPos (a, p), fun p dq ↦ (f.onDir (a, p) dq).2⟩ := rfl

@[simp, grind =] lemma dirichletHomEquiv_apply_onDir (A P Q : PolynomialFunctor.{u, u})
    (f : A ⊗ P ⟶ Q) (a : A.pos) (d : (i : P.pos) × Q.dir (f.onPos (a, i))) :
    (dirichletHomEquiv A P Q f).onDir a d = (f.onDir (a, d.1) d.2).1 := rfl

@[simp, grind =] lemma dirichletHomEquiv_symm_onPos (A P Q : PolynomialFunctor.{u, u})
    (h : A ⟶ dirichletIHomObj P Q) (c : (A ⊗ P).pos) :
    ((dirichletHomEquiv A P Q).symm h).onPos c = (h.onPos c.1).onPos c.2 := rfl

@[simp, grind =] lemma dirichletHomEquiv_symm_onDir (A P Q : PolynomialFunctor.{u, u})
    (h : A ⟶ dirichletIHomObj P Q) (c : (A ⊗ P).pos) (dq : Q.dir ((h.onPos c.1).onPos c.2)) :
    ((dirichletHomEquiv A P Q).symm h).onDir c dq =
      (h.onDir c.1 ⟨c.2, dq⟩, (h.onPos c.1).onDir c.2 dq) := rfl

/-- The right-tensor and left-tensor currying equivalences agree via precomposition with the
symmetric braiding `β_ P A`. -/
lemma dirichletHomEquiv_eq_braiding_comp (A P Q : PolynomialFunctor.{u, u}) (f : A ⊗ P ⟶ Q) :
    dirichletHomEquiv A P Q f = dirichletLeftHomEquiv A P Q ((β_ P A).hom ≫ f) :=
  hom_ext rfl HEq.rfl

/-- The tensor-hom adjunction `tensorLeft P ⊣ dirichletIHomFunctor P` on
`PolynomialFunctor.{u, u}`. -/
@[expose] def dirichletAdjunction (P : PolynomialFunctor.{u, u}) :
    MonoidalCategory.tensorLeft P ⊣ dirichletIHomFunctor P where
  unit :=
    { app := dirichletCoev P
      naturality := fun _ _ _ ↦ hom_ext rfl HEq.rfl }
  counit :=
    { app := dirichletEv P
      naturality := fun _ _ _ ↦ hom_ext rfl HEq.rfl }
  left_triangle_components _ := hom_ext rfl HEq.rfl
  right_triangle_components _ := hom_ext rfl HEq.rfl

/-- Every polynomial functor `P : PolynomialFunctor.{u, u}` is closed with respect to the Dirichlet
tensor product. -/
instance instClosed (P : PolynomialFunctor.{u, u}) : Closed P where
  rightAdj := dirichletIHomFunctor P
  adj := dirichletAdjunction P

/-- `PolynomialFunctor.{u, u}` is a monoidal closed category under the Dirichlet tensor product. -/
instance instMonoidalClosed : MonoidalClosed PolynomialFunctor.{u, u} where
  closed := instClosed

/-- Definitional identification of `(ihom P).obj Q` with `dirichletIHomObj P Q`. -/
lemma ihom_obj_def (P Q : PolynomialFunctor.{u, u}) :
    (ihom P).obj Q = dirichletIHomObj P Q := rfl

/-- Definitional identification of `(ihom P).map g` with `dirichletIHomMap P g`. -/
lemma ihom_map_def (P : PolynomialFunctor.{u, u}) {Q R : PolynomialFunctor.{u, u}} (g : Q ⟶ R) :
    (ihom P).map g = dirichletIHomMap P g := rfl

@[simp, grind =] lemma ihom_obj_pos (P Q : PolynomialFunctor.{u, u}) :
    ((ihom P).obj Q).pos = (P ⟶ Q) := rfl

@[simp, grind =] lemma ihom_obj_dir (P Q : PolynomialFunctor.{u, u}) (φ : ((ihom P).obj Q).pos) :
    ((ihom P).obj Q).dir φ = ((i : P.pos) × Q.dir (φ.onPos i)) := rfl

@[simp, grind =] lemma ihom_map_onPos (P : PolynomialFunctor.{u, u})
    {Q R : PolynomialFunctor.{u, u}} (g : Q ⟶ R) (φ : ((ihom P).obj Q).pos) :
    ((ihom P).map g).onPos φ = φ ≫ g := rfl

@[simp, grind =] lemma ihom_map_onDir (P : PolynomialFunctor.{u, u})
    {Q R : PolynomialFunctor.{u, u}} (g : Q ⟶ R) (φ : ((ihom P).obj Q).pos)
    (d : (i : P.pos) × R.dir (g.onPos (φ.onPos i))) :
    ((ihom P).map g).onDir φ d = ⟨d.1, g.onDir (φ.onPos d.1) d.2⟩ := rfl

@[simp, grind =] lemma ev_app_onPos (P Q : PolynomialFunctor.{u, u})
    (c : (P ⊗ (ihom P).obj Q).pos) :
    ((ihom.ev P).app Q).onPos c = c.2.onPos c.1 := rfl

@[simp, grind =] lemma ev_app_onDir (P Q : PolynomialFunctor.{u, u})
    (c : (P ⊗ (ihom P).obj Q).pos) (dq : Q.dir (c.2.onPos c.1)) :
    ((ihom.ev P).app Q).onDir c dq = (c.2.onDir c.1 dq, ⟨c.1, dq⟩) := rfl

@[simp, grind =] lemma coev_app_onPos (P A : PolynomialFunctor.{u, u}) (a : A.pos) :
    ((ihom.coev P).app A).onPos a = ⟨fun p ↦ (p, a), fun _ d ↦ d.1⟩ := rfl

@[simp, grind =] lemma coev_app_onDir (P A : PolynomialFunctor.{u, u}) (a : A.pos)
    (d : (i : P.pos) × (P.dir i × A.dir a)) :
    ((ihom.coev P).app A).onDir a d = d.2.2 := rfl

/-- Identification of `MonoidalClosed.curry` with `dirichletLeftHomEquiv`. -/
lemma curry_eq_dirichletLeftHomEquiv {P A Q : PolynomialFunctor.{u, u}} (f : P ⊗ A ⟶ Q) :
    MonoidalClosed.curry f = dirichletLeftHomEquiv A P Q f := rfl

/-- Identification of `MonoidalClosed.uncurry` with `(dirichletLeftHomEquiv).symm`. -/
lemma uncurry_eq_dirichletLeftHomEquiv_symm {P A Q : PolynomialFunctor.{u, u}}
    (h : A ⟶ (ihom P).obj Q) :
    MonoidalClosed.uncurry h = (dirichletLeftHomEquiv A P Q).symm h := rfl

@[simp, grind =] lemma curry_onPos {P A Q : PolynomialFunctor.{u, u}} (f : P ⊗ A ⟶ Q) (a : A.pos) :
    (MonoidalClosed.curry f).onPos a =
      ⟨fun p ↦ f.onPos (p, a), fun p dq ↦ (f.onDir (p, a) dq).1⟩ := rfl

@[simp, grind =] lemma curry_onDir {P A Q : PolynomialFunctor.{u, u}} (f : P ⊗ A ⟶ Q) (a : A.pos)
    (d : (i : P.pos) × Q.dir (f.onPos (i, a))) :
    (MonoidalClosed.curry f).onDir a d = (f.onDir (d.1, a) d.2).2 := rfl

@[simp, grind =] lemma uncurry_onPos {P A Q : PolynomialFunctor.{u, u}}
    (h : A ⟶ (ihom P).obj Q) (c : (P ⊗ A).pos) :
    (MonoidalClosed.uncurry h).onPos c = (h.onPos c.2).onPos c.1 := rfl

@[simp, grind =] lemma uncurry_onDir {P A Q : PolynomialFunctor.{u, u}}
    (h : A ⟶ (ihom P).obj Q) (c : (P ⊗ A).pos) (dq : Q.dir ((h.onPos c.2).onPos c.1)) :
    (MonoidalClosed.uncurry h).onDir c dq =
      ((h.onPos c.2).onDir c.1 dq, h.onDir c.2 ⟨c.1, dq⟩) := rfl

/-- Canonical equivalence identifying the position type of `(ihom P).obj Q` with the hom-type
`P ⟶ Q`. -/
@[expose] def ihomPosEquivHom (P Q : PolynomialFunctor.{u, u}) : ((ihom P).obj Q).pos ≃ (P ⟶ Q) :=
  Equiv.refl (P ⟶ Q)

/-- Definitional unfolding of `ihomPosEquivHom`. -/
lemma ihomPosEquivHom_def (P Q : PolynomialFunctor.{u, u}) :
    ihomPosEquivHom P Q = Equiv.refl (P ⟶ Q) := rfl

/-- Evaluation of `ihomPosEquivHom` on a position of `(ihom P).obj Q`. -/
@[grind =] lemma ihomPosEquivHom_apply (P Q : PolynomialFunctor.{u, u})
    (φ : ((ihom P).obj Q).pos) : ihomPosEquivHom P Q φ = φ := rfl

/-- Evaluation of `(ihomPosEquivHom P Q).symm` on a polynomial morphism `φ : P ⟶ Q`. -/
@[grind =] lemma ihomPosEquivHom_symm_apply (P Q : PolynomialFunctor.{u, u}) (φ : P ⟶ Q) :
    (ihomPosEquivHom P Q).symm φ = φ := rfl

/-- Canonical isomorphism `[yon, P] ≅ P` identifying the internal hom out of the monoidal unit
`yon` with `P`. -/
@[expose] def ihomYonIso (P : PolynomialFunctor.{u, u}) : (ihom yon.{u, u}).obj P ≅ P where
  hom := ⟨fun φ ↦ φ.onPos PUnit.unit, fun _ d ↦ ⟨PUnit.unit, d⟩⟩
  inv := ⟨fun p ↦ ⟨fun _ ↦ p, fun _ _ ↦ PUnit.unit⟩, fun _ d ↦ d.2⟩
  hom_inv_id := by
    refine hom_ext' (fun φ ↦ hom_ext' (fun ⟨⟩ ↦ rfl) fun ⟨⟩ _ ↦ rfl) fun φ ⟨⟨⟩, dp⟩ ↦ ?_
    obtain ⟨f, g⟩ := φ
    have hf : (fun _ : PUnit.{u + 1} ↦ f PUnit.unit) = f := funext fun ⟨⟩ ↦ rfl
    have hg : HEq (fun (_ : PUnit.{u + 1}) (_ : P.dir (f PUnit.unit)) ↦
        (PUnit.unit : PUnit.{u + 1})) g := by
      cases hf
      exact heq_of_eq (funext fun ⟨⟩ ↦ funext fun _ ↦ rfl)
    generalize f PUnit.unit = q at hf hg dp ⊢
    subst hf
    have hge : (fun (_ : PUnit.{u + 1}) (_ : P.dir q) ↦ (PUnit.unit : PUnit.{u + 1})) = g :=
      eq_of_heq hg
    subst hge
    rfl
  inv_hom_id := hom_ext rfl HEq.rfl

@[simp, grind =] lemma ihomYonIso_hom_onPos (P : PolynomialFunctor.{u, u})
    (φ : ((ihom yon.{u, u}).obj P).pos) :
    (ihomYonIso P).hom.onPos φ = φ.onPos PUnit.unit := rfl

@[simp, grind =] lemma ihomYonIso_hom_onDir (P : PolynomialFunctor.{u, u})
    (φ : ((ihom yon.{u, u}).obj P).pos) (d : P.dir (φ.onPos PUnit.unit)) :
    (ihomYonIso P).hom.onDir φ d = ⟨PUnit.unit, d⟩ := rfl

@[simp, grind =] lemma ihomYonIso_inv_onPos (P : PolynomialFunctor.{u, u}) (p : P.pos) :
    (ihomYonIso P).inv.onPos p = ⟨fun _ ↦ p, fun _ _ ↦ PUnit.unit⟩ := rfl

@[simp, grind =] lemma ihomYonIso_inv_onDir (P : PolynomialFunctor.{u, u}) (p : P.pos)
    (d : (_ : PUnit.{u + 1}) × P.dir p) :
    (ihomYonIso P).inv.onDir p d = d.2 := rfl

/-! ### Structural Isomorphisms and Non-Degenerate Witnesses -/

/-- The Dirichlet tensor product of linear polynomial functors multiplies their position types:
`linear A ⊗ linear B ≅ linear (A × B)`. -/
@[expose] def linearTensorLinearIso (A B : Type u) :
    linear.{u, u} A ⊗ linear.{u, u} B ≅ linear.{u, u} (A × B) where
  hom := ⟨_root_.id, fun _ _ ↦ (PUnit.unit, PUnit.unit)⟩
  inv := ⟨_root_.id, fun _ _ ↦ PUnit.unit⟩
  hom_inv_id := hom_ext' (fun _ ↦ rfl) fun _ ⟨⟨⟩, ⟨⟩⟩ ↦ rfl
  inv_hom_id := hom_ext' (fun _ ↦ rfl) fun _ ⟨⟩ ↦ rfl

@[simp, grind =] lemma linearTensorLinearIso_hom_onPos (A B : Type u) (c : A × B) :
    (linearTensorLinearIso A B).hom.onPos c = c := rfl

@[simp, grind =] lemma linearTensorLinearIso_hom_onDir (A B : Type u) (c : A × B)
    (d : PUnit.{u + 1}) :
    (linearTensorLinearIso A B).hom.onDir c d = (PUnit.unit, PUnit.unit) := rfl

@[simp, grind =] lemma linearTensorLinearIso_inv_onPos (A B : Type u) (c : A × B) :
    (linearTensorLinearIso A B).inv.onPos c = c := rfl

@[simp, grind =] lemma linearTensorLinearIso_inv_onDir (A B : Type u) (c : A × B)
    (d : PUnit.{u + 1} × PUnit.{u + 1}) :
    (linearTensorLinearIso A B).inv.onDir c d = PUnit.unit := rfl

/-- The Dirichlet tensor product of representable polynomial functors multiplies their exponents:
`repr S ⊗ repr T ≅ repr (S × T)`. -/
@[expose] def reprTensorReprIso (S T : Type u) :
    repr.{u, u} S ⊗ repr.{u, u} T ≅ repr.{u, u} (S × T) where
  hom := ⟨fun _ ↦ PUnit.unit, fun _ d ↦ d⟩
  inv := ⟨fun _ ↦ (PUnit.unit, PUnit.unit), fun _ d ↦ d⟩
  hom_inv_id := hom_ext' (fun ⟨⟨⟩, ⟨⟩⟩ ↦ rfl) fun ⟨⟨⟩, ⟨⟩⟩ _ ↦ rfl
  inv_hom_id := hom_ext' (fun ⟨⟩ ↦ rfl) fun ⟨⟩ _ ↦ rfl

@[simp, grind =] lemma reprTensorReprIso_hom_onPos (S T : Type u)
    (c : PUnit.{u + 1} × PUnit.{u + 1}) :
    (reprTensorReprIso S T).hom.onPos c = PUnit.unit := rfl

@[simp, grind =] lemma reprTensorReprIso_hom_onDir (S T : Type u)
    (c : PUnit.{u + 1} × PUnit.{u + 1}) (d : S × T) :
    (reprTensorReprIso S T).hom.onDir c d = d := rfl

@[simp, grind =] lemma reprTensorReprIso_inv_onPos (S T : Type u) (c : PUnit.{u + 1}) :
    (reprTensorReprIso S T).inv.onPos c = (PUnit.unit, PUnit.unit) := rfl

@[simp, grind =] lemma reprTensorReprIso_inv_onDir (S T : Type u) (c : PUnit.{u + 1}) (d : S × T) :
    (reprTensorReprIso S T).inv.onDir c d = d := rfl

/-- The Dirichlet tensor product of constant polynomial functors multiplies their position types:
`const A ⊗ const B ≅ const (A × B)`. -/
@[expose] def constTensorConstIso (A B : Type u) :
    const.{u, u} A ⊗ const.{u, u} B ≅ const.{u, u} (A × B) where
  hom := ⟨_root_.id, fun _ d ↦ d.elim⟩
  inv := ⟨_root_.id, fun _ d ↦ d.1.elim⟩
  hom_inv_id := hom_ext' (fun _ ↦ rfl) fun _ d ↦ d.1.elim
  inv_hom_id := hom_ext' (fun _ ↦ rfl) fun _ d ↦ d.elim

@[simp, grind =] lemma constTensorConstIso_hom_onPos (A B : Type u) (c : A × B) :
    (constTensorConstIso A B).hom.onPos c = c := rfl

@[simp, grind =] lemma constTensorConstIso_inv_onPos (A B : Type u) (c : A × B) :
    (constTensorConstIso A B).inv.onPos c = c := rfl

/-- Non-triviality witness on `PolynomialFunctor.{0, 0}`: the position type of
`[linear Bool, linear Bool]` contains distinct endomorphisms of `linear Bool`. -/
instance instNontrivialIHomLinearBoolPos :
    Nontrivial (((ihom (linear.{0, 0} Bool)).obj (linear.{0, 0} Bool)).pos) where
  exists_pair_ne :=
    ⟨𝟙 (linear.{0, 0} Bool), ⟨fun b ↦ !b, fun _ _ ↦ PUnit.unit⟩,
      fun h ↦ Bool.false_ne_true (congrArg (fun φ ↦ φ.onPos false) h)⟩

/-- Non-triviality witness on `PolynomialFunctor.{0, 0}`: every direction fiber of
`[linear Bool, linear Bool]` contains distinct directions indexed by `false` and `true`. -/
instance instNontrivialIHomLinearBoolDir
    (φ : ((ihom (linear.{0, 0} Bool)).obj (linear.{0, 0} Bool)).pos) :
    Nontrivial (((ihom (linear.{0, 0} Bool)).obj (linear.{0, 0} Bool)).dir φ) where
  exists_pair_ne :=
    ⟨⟨false, PUnit.unit⟩, ⟨true, PUnit.unit⟩,
      fun h ↦ Bool.false_ne_true (congrArg Sigma.fst h)⟩

/-- Non-triviality witness on `PolynomialFunctor.{0, 0}`: the position type of
`dirichletIHomObj (repr Bool) (linear Bool)` contains distinct morphisms `repr Bool ⟶ linear Bool`.
-/
instance instNontrivialIHomReprBoolLinearBoolPos :
    Nontrivial ((dirichletIHomObj (repr.{0, 0} Bool) (linear.{0, 0} Bool)).pos) where
  exists_pair_ne :=
    ⟨⟨fun _ ↦ false, fun _ _ ↦ false⟩, ⟨fun _ ↦ true, fun _ _ ↦ false⟩,
      fun h ↦ Bool.false_ne_true (congrArg (fun φ ↦ φ.onPos PUnit.unit) h)⟩

/-- Non-Cartesian separation witness on `PolynomialFunctor.{0, 0}`: the Dirichlet tensor product
`linear Bool ⊗ linear Bool` is not isomorphic to the categorical product
`prod (linear Bool) (linear Bool)`, since its direction fibers are subsingletons while the
categorical product has two-element direction fibers. -/
theorem not_nonempty_iso_dirichletTensor_prod_linear_bool :
    ¬ Nonempty ((linear.{0, 0} Bool ⊗ linear.{0, 0} Bool) ≅
      prod (linear.{0, 0} Bool) (linear.{0, 0} Bool)) := by
  rintro ⟨e⟩
  have h := (dirEquivOfIso e (false, false)).injective
    (show (dirEquivOfIso e (false, false)) (Sum.inl PUnit.unit) =
        (dirEquivOfIso e (false, false)) (Sum.inr PUnit.unit) from
      Prod.ext (PUnit.ext _ _) (PUnit.ext _ _))
  exact Sum.inl_ne_inr h

end PolynomialFunctor

end PaperLib.CategoryTheory
