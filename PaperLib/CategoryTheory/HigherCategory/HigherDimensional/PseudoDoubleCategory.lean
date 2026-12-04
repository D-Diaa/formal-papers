/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.HigherDimensional.DoubleCategory
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Pseudo Double Categories and Symmetric Monoidal Double Categories

This module develops pseudo (weak) double categories, the canonical embedding of strict double
categories into pseudo double categories, and symmetric monoidal double categories in the sense of
Grandis–Paré and Shulman under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Pseudo double categories and canonical strict-to-pseudo embedding**:
   `PaperLib.CategoryTheory.PseudoDoubleCategory` relaxes the strict horizontal associativity and
   unit laws of `CategoryTheory.StrictDoubleCategory` to coherent globular horizontal
   2-isomorphisms `hAssoc`, `hLeftUnitor`, and `hRightUnitor`
   (`PaperLib.CategoryTheory.PseudoDoubleCategory.GlobularHorIso`) satisfying naturality with
   respect to squares together with Mac Lane's triangle and pentagon identities. Every
   `StrictDoubleCategory D` canonically induces a `PseudoDoubleCategory D`
   (`PaperLib.CategoryTheory.StrictDoubleCategory.toPseudoDoubleCategory`).
2. **Symmetric monoidal double categories**:
   `PaperLib.CategoryTheory.SymmetricMonoidalDoubleCategory` extends a pseudo double category with a
   functorial tensor product and monoidal unit on objects, vertical 1-morphisms, horizontal
   proarrows, and squares (with horizontal unit proarrow `hId tensorUnit`), giving `D` full
   symmetric monoidal category axioms on the vertical category (`toMonoidalCategory`,
   `toSymmetricCategory`), vertically invertible, natural, and coherent proarrow comparison squares
   (`associatorSq`, `leftUnitorSq`, `rightUnitorSq`, `braidingSq`), and globular
   horizontal-monoidal interchange and unit comparison 2-isomorphisms (`tensorHCompIso`,
   `tensorHIdIso`) satisfying Shulman's pseudo double functor and vertical transformation coherence
   laws.

## Main definitions

- `PaperLib.CategoryTheory.PseudoDoubleCategory`,
  `PaperLib.CategoryTheory.PseudoDoubleCategory.GlobularHorSq`,
  `PaperLib.CategoryTheory.PseudoDoubleCategory.GlobularHorIso`,
  `PaperLib.CategoryTheory.PseudoDoubleCategory.hAssoc`,
  `PaperLib.CategoryTheory.PseudoDoubleCategory.hLeftUnitor`,
  `PaperLib.CategoryTheory.PseudoDoubleCategory.hRightUnitor`:
  pseudo double categories, globular horizontal 2-cells and 2-isomorphisms, and horizontal
  coherence isomorphisms.
- `PaperLib.CategoryTheory.StrictDoubleCategory.toPseudoDoubleCategory`:
  canonical embedding of strict double categories into pseudo double categories.
- `PaperLib.CategoryTheory.SymmetricMonoidalDoubleCategory`,
  `PaperLib.CategoryTheory.SymmetricMonoidalDoubleCategory.braidingInvSq`,
  `PaperLib.CategoryTheory.SymmetricMonoidalDoubleCategory.toMonoidalCategory`,
  `PaperLib.CategoryTheory.SymmetricMonoidalDoubleCategory.toSymmetricCategory`:
  symmetric monoidal double categories and the induced vertical symmetric monoidal category.

## Main results

- `PaperLib.CategoryTheory.PseudoDoubleCategory.triangle_globular`,
  `PaperLib.CategoryTheory.PseudoDoubleCategory.pentagon_globular`:
  Mac Lane's triangle and pentagon identities in the globular horizontal 2-cell categories.
- `PaperLib.CategoryTheory.SymmetricMonoidalDoubleCategory.braiding_inv_eq_hom`,
  `PaperLib.CategoryTheory.SymmetricMonoidalDoubleCategory.braidingSq_hom_inv_id`,
  `PaperLib.CategoryTheory.SymmetricMonoidalDoubleCategory.braidingSq_inv_hom_id`:
  involution and invertibility of the symmetry braiding on vertical morphisms and proarrows.

## References

* M. Grandis and R. Paré, *Limits in double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **40** (1999), no. 3, 162–220.
* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738, DOI: 10.70930/tac/2m83wy59.
* J. C. Baez and K. Courser, *Structured cospans*, Theory and Applications of Categories **35**
  (2020), no. 48, 1771–1822, DOI: 10.48550/arxiv.1911.04630.

## Tags

pseudo double category, symmetric monoidal double category, globular 2-cell, coherence
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open _root_.CategoryTheory.StrictDoubleCategory

universe w v₁ v₂ u

/-- A pseudo double category (or weak double category) on a type `D` of objects extends a vertical
`Category` structure on `D` by horizontal proarrows `Pro a b`, horizontal unit proarrows `hId a`,
horizontal composition `hComp M N`, and squares `Sq M u v M'` equipped with vertical and horizontal
identities and compositions, the middle-four interchange law, and natural globular horizontal
associator and left/right unitor 2-isomorphisms satisfying Mac Lane's triangle and pentagon
coherence laws. -/
class PseudoDoubleCategory (D : Type u) extends Category.{v₁} D where
  /-- Type of horizontal proarrows `M : a ↛ b` from `a` to `b`. -/
  Pro : D → D → Type v₂
  /-- Horizontal unit proarrow `U_a : Pro a a` on an object `a`. -/
  hId (a : D) : Pro a a
  /-- Diagrammatic horizontal composition `M ⊙ N : Pro a c` of `M : Pro a b` and `N : Pro b c`. -/
  hComp {a b c : D} : Pro a b → Pro b c → Pro a c
  /-- Type of squares with top proarrow `M`, left vertical morphism `u`, right vertical morphism
  `v`, and bottom proarrow `M'`. -/
  Sq {a b a' b' : D} (M : Pro a b) (u : a ⟶ a') (v : b ⟶ b') (M' : Pro a' b') : Type w
  /-- Vertical identity square `id^v_M` on a proarrow `M : Pro a b`. -/
  vIdSq {a b : D} (M : Pro a b) : Sq M (𝟙 a) (𝟙 b) M
  /-- Vertical composition `α ⋆_v β` of vertically composable squares. -/
  vCompSq {a b a' b' a'' b'' : D} {M : Pro a b} {M' : Pro a' b'} {M'' : Pro a'' b''}
    {u : a ⟶ a'} {v : b ⟶ b'} {u' : a' ⟶ a''} {v' : b' ⟶ b''} :
    Sq M u v M' → Sq M' u' v' M'' → Sq M (u ≫ u') (v ≫ v') M''
  /-- Left unit law for vertical composition of squares. -/
  vIdSq_vCompSq {a b a' b' : D} {M : Pro a b} {M' : Pro a' b'} {u : a ⟶ a'} {v : b ⟶ b'}
    (α : Sq M u v M') : HEq (vCompSq (vIdSq M) α) α
  /-- Right unit law for vertical composition of squares. -/
  vCompSq_vIdSq {a b a' b' : D} {M : Pro a b} {M' : Pro a' b'} {u : a ⟶ a'} {v : b ⟶ b'}
    (α : Sq M u v M') : HEq (vCompSq α (vIdSq M')) α
  /-- Associativity law for vertical composition of squares. -/
  vCompSq_assoc {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : D}
    {M₀ : Pro a₀ b₀} {M₁ : Pro a₁ b₁} {M₂ : Pro a₂ b₂} {M₃ : Pro a₃ b₃}
    {u₀ : a₀ ⟶ a₁} {v₀ : b₀ ⟶ b₁} {u₁ : a₁ ⟶ a₂} {v₁ : b₁ ⟶ b₂}
    {u₂ : a₂ ⟶ a₃} {v₂ : b₂ ⟶ b₃}
    (α : Sq M₀ u₀ v₀ M₁) (β : Sq M₁ u₁ v₁ M₂) (γ : Sq M₂ u₂ v₂ M₃) :
    HEq (vCompSq (vCompSq α β) γ) (vCompSq α (vCompSq β γ))
  /-- Horizontal identity square `U_u` on a vertical morphism `u : a ⟶ a'`. -/
  hIdSq {a a' : D} (u : a ⟶ a') : Sq (hId a) u u (hId a')
  /-- Horizontal identity square on a vertical identity `𝟙 a` equals `vIdSq (hId a)`. -/
  hIdSq_id (a : D) : hIdSq (𝟙 a) = vIdSq (hId a)
  /-- Vertical functoriality `U_{u ≫ u'} = U_u ⋆_v U_{u'}` of horizontal identity squares. -/
  hIdSq_comp {a a' a'' : D} (u : a ⟶ a') (u' : a' ⟶ a'') :
    hIdSq (u ≫ u') = vCompSq (hIdSq u) (hIdSq u')
  /-- Horizontal composition `α ⋆_h γ` of squares sharing a middle vertical morphism `v`. -/
  hCompSq {a b c a' b' c' : D} {M : Pro a b} {N : Pro b c} {M' : Pro a' b'} {N' : Pro b' c'}
    {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'} :
    Sq M u v M' → Sq N v w N' → Sq (hComp M N) u w (hComp M' N')
  /-- Horizontal composition of vertical identity squares is the vertical identity square. -/
  hCompSq_vIdSq {a b c : D} (M : Pro a b) (N : Pro b c) :
    hCompSq (vIdSq M) (vIdSq N) = vIdSq (hComp M N)
  /-- Middle-four interchange law `(α₁ ⋆_v α₂) ⋆_h (γ₁ ⋆_v γ₂) = (α₁ ⋆_h γ₁) ⋆_v (α₂ ⋆_h γ₂)`. -/
  interchange {a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ : D}
    {M₀ : Pro a₀ b₀} {M₁ : Pro a₁ b₁} {M₂ : Pro a₂ b₂}
    {N₀ : Pro b₀ c₀} {N₁ : Pro b₁ c₁} {N₂ : Pro b₂ c₂}
    {u₁ : a₀ ⟶ a₁} {v₁ : b₀ ⟶ b₁} {w₁ : c₀ ⟶ c₁}
    {u₂ : a₁ ⟶ a₂} {v₂ : b₁ ⟶ b₂} {w₂ : c₁ ⟶ c₂}
    (α₁ : Sq M₀ u₁ v₁ M₁) (α₂ : Sq M₁ u₂ v₂ M₂)
    (γ₁ : Sq N₀ v₁ w₁ N₁) (γ₂ : Sq N₁ v₂ w₂ N₂) :
    hCompSq (vCompSq α₁ α₂) (vCompSq γ₁ γ₂) =
      vCompSq (hCompSq α₁ γ₁) (hCompSq α₂ γ₂)
  /-- Forward globular square of the horizontal associator `(M ⊙ N) ⊙ P ⟹ M ⊙ (N ⊙ P)`. -/
  hAssocHom {a b c d : D} (M : Pro a b) (N : Pro b c) (P : Pro c d) :
    Sq (hComp (hComp M N) P) (𝟙 a) (𝟙 d) (hComp M (hComp N P))
  /-- Inverse globular square of the horizontal associator `M ⊙ (N ⊙ P) ⟹ (M ⊙ N) ⊙ P`. -/
  hAssocInv {a b c d : D} (M : Pro a b) (N : Pro b c) (P : Pro c d) :
    Sq (hComp M (hComp N P)) (𝟙 a) (𝟙 d) (hComp (hComp M N) P)
  /-- Forward-inverse cancellation for the horizontal associator. -/
  hAssoc_hom_inv_id {a b c d : D} (M : Pro a b) (N : Pro b c) (P : Pro c d) :
    HEq (vCompSq (hAssocHom M N P) (hAssocInv M N P)) (vIdSq (hComp (hComp M N) P))
  /-- Inverse-forward cancellation for the horizontal associator. -/
  hAssoc_inv_hom_id {a b c d : D} (M : Pro a b) (N : Pro b c) (P : Pro c d) :
    HEq (vCompSq (hAssocInv M N P) (hAssocHom M N P)) (vIdSq (hComp M (hComp N P)))
  /-- Forward globular square of the horizontal left unitor `U_a ⊙ M ⟹ M`. -/
  hLeftUnitorHom {a b : D} (M : Pro a b) : Sq (hComp (hId a) M) (𝟙 a) (𝟙 b) M
  /-- Inverse globular square of the horizontal left unitor `M ⟹ U_a ⊙ M`. -/
  hLeftUnitorInv {a b : D} (M : Pro a b) : Sq M (𝟙 a) (𝟙 b) (hComp (hId a) M)
  /-- Forward-inverse cancellation for the horizontal left unitor. -/
  hLeftUnitor_hom_inv_id {a b : D} (M : Pro a b) :
    HEq (vCompSq (hLeftUnitorHom M) (hLeftUnitorInv M)) (vIdSq (hComp (hId a) M))
  /-- Inverse-forward cancellation for the horizontal left unitor. -/
  hLeftUnitor_inv_hom_id {a b : D} (M : Pro a b) :
    HEq (vCompSq (hLeftUnitorInv M) (hLeftUnitorHom M)) (vIdSq M)
  /-- Forward globular square of the horizontal right unitor `M ⊙ U_b ⟹ M`. -/
  hRightUnitorHom {a b : D} (M : Pro a b) : Sq (hComp M (hId b)) (𝟙 a) (𝟙 b) M
  /-- Inverse globular square of the horizontal right unitor `M ⟹ M ⊙ U_b`. -/
  hRightUnitorInv {a b : D} (M : Pro a b) : Sq M (𝟙 a) (𝟙 b) (hComp M (hId b))
  /-- Forward-inverse cancellation for the horizontal right unitor. -/
  hRightUnitor_hom_inv_id {a b : D} (M : Pro a b) :
    HEq (vCompSq (hRightUnitorHom M) (hRightUnitorInv M)) (vIdSq (hComp M (hId b)))
  /-- Inverse-forward cancellation for the horizontal right unitor. -/
  hRightUnitor_inv_hom_id {a b : D} (M : Pro a b) :
    HEq (vCompSq (hRightUnitorInv M) (hRightUnitorHom M)) (vIdSq M)
  /-- Naturality of the horizontal associator with respect to squares. -/
  hAssoc_naturality {a b c d a' b' c' d' : D}
    {M : Pro a b} {N : Pro b c} {P : Pro c d}
    {M' : Pro a' b'} {N' : Pro b' c'} {P' : Pro c' d'}
    {u : a ⟶ a'} {v : b ⟶ b'} {x : c ⟶ c'} {y : d ⟶ d'}
    (α : Sq M u v M') (β : Sq N v x N') (γ : Sq P x y P') :
    HEq (vCompSq (hCompSq (hCompSq α β) γ) (hAssocHom M' N' P'))
      (vCompSq (hAssocHom M N P) (hCompSq α (hCompSq β γ)))
  /-- Naturality of the horizontal left unitor with respect to squares. -/
  hLeftUnitor_naturality {a b a' b' : D} {M : Pro a b} {M' : Pro a' b'}
    {u : a ⟶ a'} {v : b ⟶ b'} (α : Sq M u v M') :
    HEq (vCompSq (hCompSq (hIdSq u) α) (hLeftUnitorHom M'))
      (vCompSq (hLeftUnitorHom M) α)
  /-- Naturality of the horizontal right unitor with respect to squares. -/
  hRightUnitor_naturality {a b a' b' : D} {M : Pro a b} {M' : Pro a' b'}
    {u : a ⟶ a'} {v : b ⟶ b'} (α : Sq M u v M') :
    HEq (vCompSq (hCompSq α (hIdSq v)) (hRightUnitorHom M'))
      (vCompSq (hRightUnitorHom M) α)
  /-- Mac Lane's triangle coherence identity for horizontal composition of proarrows. -/
  triangle {a b c : D} (M : Pro a b) (N : Pro b c) :
    HEq (vCompSq (hAssocHom M (hId b) N) (hCompSq (vIdSq M) (hLeftUnitorHom N)))
      (hCompSq (hRightUnitorHom M) (vIdSq N))
  /-- Mac Lane's pentagon coherence identity for horizontal composition of proarrows. -/
  pentagon {a b c d e : D} (M : Pro a b) (N : Pro b c) (P : Pro c d) (Q : Pro d e) :
    HEq (vCompSq
        (vCompSq (hCompSq (hAssocHom M N P) (vIdSq Q)) (hAssocHom M (hComp N P) Q))
        (hCompSq (vIdSq M) (hAssocHom N P Q)))
      (vCompSq (hAssocHom (hComp M N) P Q) (hAssocHom M N (hComp P Q)))

namespace PseudoDoubleCategory

attribute [simp] hIdSq_id hCompSq_vIdSq

variable {D : Type u} [PseudoDoubleCategory.{w, v₁, v₂} D]

/-- A globular horizontal 2-cell `α : M ⟹ M'` in a pseudo double category is a square whose left
and right vertical boundaries are vertical identities `𝟙 a` and `𝟙 b`. -/
abbrev GlobularHorSq {a b : D} (M M' : Pro a b) : Type w :=
  Sq M (𝟙 a) (𝟙 b) M'

/-- Transport a square in a pseudo double category along equalities of its four boundary 1-cells. -/
@[expose]
def castSq {a b a' b' : D} {M₁ M₂ : Pro a b} {u₁ u₂ : a ⟶ a'} {v₁ v₂ : b ⟶ b'}
    {M₁' M₂' : Pro a' b'} (hM : M₁ = M₂) (hu : u₁ = u₂) (hv : v₁ = v₂) (hM' : M₁' = M₂')
    (α : Sq M₁ u₁ v₁ M₁') : Sq M₂ u₂ v₂ M₂' :=
  hM ▸ hu ▸ hv ▸ hM' ▸ α

@[simp]
lemma castSq_rfl {a b a' b' : D} {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'}
    (α : Sq M u v M') : castSq rfl rfl rfl rfl α = α := rfl

/-- `castSq` is heterogeneously equal to its input square. -/
lemma castSq_heq {a b a' b' : D} {M₁ M₂ : Pro a b} {u₁ u₂ : a ⟶ a'} {v₁ v₂ : b ⟶ b'}
    {M₁' M₂' : Pro a' b'} (hM : M₁ = M₂) (hu : u₁ = u₂) (hv : v₁ = v₂) (hM' : M₁' = M₂')
    (α : Sq M₁ u₁ v₁ M₁') : HEq (castSq hM hu hv hM' α) α := by
  subst hM hu hv hM'; rfl

/-- Heterogeneous congruence for vertical composition of squares `vCompSq` in a pseudo double
category. -/
lemma vCompSq_heq {a b a' b' a'' b'' : D}
    {M₁ M₂ : Pro a b} {N₁ N₂ : Pro a' b'} {P₁ P₂ : Pro a'' b''}
    {u₁ u₂ : a ⟶ a'} {v₁ v₂ : b ⟶ b'} {u₁' u₂' : a' ⟶ a''} {v₁' v₂' : b' ⟶ b''}
    (hM : M₁ = M₂) (hN : N₁ = N₂) (hP : P₁ = P₂)
    (hu : u₁ = u₂) (hv : v₁ = v₂) (hu' : u₁' = u₂') (hv' : v₁' = v₂')
    {α₁ : Sq M₁ u₁ v₁ N₁} {α₂ : Sq M₂ u₂ v₂ N₂}
    {β₁ : Sq N₁ u₁' v₁' P₁} {β₂ : Sq N₂ u₂' v₂' P₂}
    (hα : HEq α₁ α₂) (hβ : HEq β₁ β₂) :
    HEq (vCompSq α₁ β₁) (vCompSq α₂ β₂) := by
  subst hM hN hP hu hv hu' hv'
  cases hα; cases hβ; rfl

/-- Heterogeneous congruence for horizontal composition of squares `hCompSq` in a pseudo double
category. -/
lemma hCompSq_heq {a b c a' b' c' : D}
    {M₁ M₂ : Pro a b} {N₁ N₂ : Pro b c} {M₁' M₂' : Pro a' b'} {N₁' N₂' : Pro b' c'}
    {u₁ u₂ : a ⟶ a'} {v₁ v₂ : b ⟶ b'} {w₁ w₂ : c ⟶ c'}
    (hM : M₁ = M₂) (hN : N₁ = N₂) (hM' : M₁' = M₂') (hN' : N₁' = N₂')
    (hu : u₁ = u₂) (hv : v₁ = v₂) (hw : w₁ = w₂)
    {α₁ : Sq M₁ u₁ v₁ M₁'} {α₂ : Sq M₂ u₂ v₂ M₂'}
    {γ₁ : Sq N₁ v₁ w₁ N₁'} {γ₂ : Sq N₂ v₂ w₂ N₂'}
    (hα : HEq α₁ α₂) (hγ : HEq γ₁ γ₂) :
    HEq (hCompSq α₁ γ₁) (hCompSq α₂ γ₂) := by
  subst hM hN hM' hN' hu hv hw
  cases hα; cases hγ; rfl

/-- Vertical composition of globular horizontal 2-cells, transported along `𝟙 a ≫ 𝟙 a = 𝟙 a` and
`𝟙 b ≫ 𝟙 b = 𝟙 b`. -/
@[expose]
def vCompGlobular {a b : D} {M₁ M₂ M₃ : Pro a b}
    (α : GlobularHorSq M₁ M₂) (β : GlobularHorSq M₂ M₃) : GlobularHorSq M₁ M₃ :=
  castSq rfl (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)) rfl (vCompSq α β)

/-- `vCompGlobular α β` is heterogeneously equal to `vCompSq α β`. -/
lemma vCompGlobular_heq {a b : D} {M₁ M₂ M₃ : Pro a b}
    (α : GlobularHorSq M₁ M₂) (β : GlobularHorSq M₂ M₃) :
    HEq (vCompGlobular α β) (vCompSq α β) :=
  castSq_heq _ _ _ _ _

/-- Iterated `vCompGlobular` is heterogeneously equal to iterated `vCompSq`. -/
lemma vCompGlobular_vCompGlobular_heq {a b : D} {M₁ M₂ M₃ M₄ : Pro a b}
    (α : GlobularHorSq M₁ M₂) (β : GlobularHorSq M₂ M₃) (γ : GlobularHorSq M₃ M₄) :
    HEq (vCompGlobular (vCompGlobular α β) γ) (vCompSq (vCompSq α β) γ) :=
  (vCompGlobular_heq (vCompGlobular α β) γ).trans
    (vCompSq_heq rfl rfl rfl (Category.id_comp (𝟙 a)).symm (Category.id_comp (𝟙 b)).symm
      rfl rfl (vCompGlobular_heq α β) (HEq.refl γ))

/-- Category structure on horizontal proarrows `Pro a b` in a pseudo double category, with globular
horizontal 2-cells as morphisms and vertical square composition. -/
instance instCategoryPro (a b : D) : Category.{w} (Pro a b) where
  Hom M M' := GlobularHorSq M M'
  id M := vIdSq M
  comp α β := vCompGlobular α β
  id_comp α := eq_of_heq ((vCompGlobular_heq _ _).trans (vIdSq_vCompSq α))
  comp_id α := eq_of_heq ((vCompGlobular_heq _ _).trans (vCompSq_vIdSq α))
  assoc α β γ := by
    refine eq_of_heq ?_
    have s1 := vCompGlobular_vCompGlobular_heq α β γ
    have s2 := vCompSq_assoc α β γ
    have s3 := vCompSq_heq rfl rfl rfl rfl rfl (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b))
      (HEq.refl α) (vCompGlobular_heq β γ).symm
    have s4 := (vCompGlobular_heq α (vCompGlobular β γ)).symm
    exact s1.trans (s2.trans (s3.trans s4))

/-- A globular horizontal 2-isomorphism `M ≅ M'` between proarrows `M, M' : Pro a b` in a pseudo
double category. -/
@[ext]
structure GlobularHorIso {a b : D} (M M' : Pro a b) where
  /-- Forward globular horizontal 2-cell `M ⟹ M'`. -/
  hom : GlobularHorSq M M'
  /-- Inverse globular horizontal 2-cell `M' ⟹ M`. -/
  inv : GlobularHorSq M' M
  /-- Forward-inverse cancellation `hom ⋆_v inv = id^v_M`. -/
  hom_inv_id : vCompGlobular hom inv = vIdSq M
  /-- Inverse-forward cancellation `inv ⋆_v hom = id^v_{M'}`. -/
  inv_hom_id : vCompGlobular inv hom = vIdSq M'

namespace GlobularHorIso

attribute [simp] hom_inv_id inv_hom_id

/-- View a `GlobularHorIso M M'` as an isomorphism `M ≅ M'` in the category `Pro a b`. -/
@[expose, simps]
def toIso {a b : D} {M M' : Pro a b} (e : GlobularHorIso M M') : M ≅ M' where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

/-- Construct a `GlobularHorIso M M'` from an isomorphism `M ≅ M'` in the category `Pro a b`. -/
@[expose, simps]
def ofIso {a b : D} {M M' : Pro a b} (e : M ≅ M') : GlobularHorIso M M' where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

/-- Reflexive globular horizontal 2-isomorphism on a proarrow `M : Pro a b`. -/
@[expose, simps!]
def refl {a b : D} (M : Pro a b) : GlobularHorIso M M :=
  ofIso (Iso.refl M)

/-- Symmetry of globular horizontal 2-isomorphisms. -/
@[expose, simps!]
def symm {a b : D} {M M' : Pro a b} (e : GlobularHorIso M M') : GlobularHorIso M' M :=
  ofIso e.toIso.symm

/-- Transitivity of globular horizontal 2-isomorphisms. -/
@[expose, simps!]
def trans {a b : D} {M₁ M₂ M₃ : Pro a b}
    (e₁ : GlobularHorIso M₁ M₂) (e₂ : GlobularHorIso M₂ M₃) : GlobularHorIso M₁ M₃ :=
  ofIso (e₁.toIso ≪≫ e₂.toIso)

end GlobularHorIso

/-- Construct a `GlobularHorIso M M'` from forward and inverse globular squares whose `vCompSq` is
heterogeneously equal to `vIdSq`. -/
@[expose]
def GlobularHorIso.mkOfHEq {a b : D} {M M' : Pro a b}
    (hom : GlobularHorSq M M') (inv : GlobularHorSq M' M)
    (hom_inv : HEq (vCompSq hom inv) (vIdSq M))
    (inv_hom : HEq (vCompSq inv hom) (vIdSq M')) : GlobularHorIso M M' where
  hom := hom
  inv := inv
  hom_inv_id := eq_of_heq ((vCompGlobular_heq hom inv).trans hom_inv)
  inv_hom_id := eq_of_heq ((vCompGlobular_heq inv hom).trans inv_hom)

/-- The horizontal associator globular 2-isomorphism `(M ⊙ N) ⊙ P ≅ M ⊙ (N ⊙ P)` in a pseudo
double category. -/
@[expose, simps! hom inv]
def hAssoc {a b c d : D} (M : Pro a b) (N : Pro b c) (P : Pro c d) :
    GlobularHorIso (hComp (hComp M N) P) (hComp M (hComp N P)) :=
  GlobularHorIso.mkOfHEq (hAssocHom M N P) (hAssocInv M N P)
    (hAssoc_hom_inv_id M N P) (hAssoc_inv_hom_id M N P)

/-- The horizontal left unitor globular 2-isomorphism `U_a ⊙ M ≅ M` in a pseudo double category. -/
@[expose, simps! hom inv]
def hLeftUnitor {a b : D} (M : Pro a b) : GlobularHorIso (hComp (hId a) M) M :=
  GlobularHorIso.mkOfHEq (hLeftUnitorHom M) (hLeftUnitorInv M)
    (hLeftUnitor_hom_inv_id M) (hLeftUnitor_inv_hom_id M)

/-- The horizontal right unitor globular 2-isomorphism `M ⊙ U_b ≅ M` in a pseudo double
category. -/
@[expose, simps! hom inv]
def hRightUnitor {a b : D} (M : Pro a b) : GlobularHorIso (hComp M (hId b)) M :=
  GlobularHorIso.mkOfHEq (hRightUnitorHom M) (hRightUnitorInv M)
    (hRightUnitor_hom_inv_id M) (hRightUnitor_inv_hom_id M)

/-- Mac Lane's triangle identity in `Pro a c` expressed via `vCompGlobular`. -/
lemma triangle_globular {a b c : D} (M : Pro a b) (N : Pro b c) :
    vCompGlobular (hAssoc M (hId b) N).hom (hCompSq (vIdSq M) (hLeftUnitor N).hom) =
      hCompSq (hRightUnitor M).hom (vIdSq N) :=
  eq_of_heq ((vCompGlobular_heq _ _).trans (triangle M N))

/-- Mac Lane's pentagon identity in `Pro a e` expressed via `vCompGlobular`. -/
lemma pentagon_globular {a b c d e : D} (M : Pro a b) (N : Pro b c) (P : Pro c d) (Q : Pro d e) :
    vCompGlobular
      (vCompGlobular (hCompSq (hAssoc M N P).hom (vIdSq Q)) (hAssoc M (hComp N P) Q).hom)
      (hCompSq (vIdSq M) (hAssoc N P Q).hom) =
    vCompGlobular (hAssoc (hComp M N) P Q).hom (hAssoc M N (hComp P Q)).hom :=
  eq_of_heq ((vCompGlobular_vCompGlobular_heq _ _ _).trans
    ((pentagon M N P Q).trans (vCompGlobular_heq _ _).symm))

end PseudoDoubleCategory

namespace StrictDoubleCategory

variable {D : Type u} [_root_.CategoryTheory.StrictDoubleCategory.{w, v₁, v₂} D]

variable (D) in
/-- Every strict double category canonically forms a pseudo double category whose horizontal
associator and unitors are obtained by transporting vertical identity squares along the strict
horizontal associativity and unit equalities. -/
@[expose, instance_reducible]
def toPseudoDoubleCategory : PseudoDoubleCategory.{w, v₁, v₂} D where
  Pro := Pro
  hId := hId
  hComp := hComp
  Sq := Sq
  vIdSq := vIdSq
  vCompSq := vCompSq
  vIdSq_vCompSq := vIdSq_vCompSq
  vCompSq_vIdSq := vCompSq_vIdSq
  vCompSq_assoc := vCompSq_assoc
  hIdSq := hIdSq
  hIdSq_id := hIdSq_id
  hIdSq_comp := hIdSq_comp
  hCompSq := hCompSq
  hCompSq_vIdSq := hCompSq_vIdSq
  interchange := interchange
  hAssocHom M N P := castSq rfl rfl rfl (hComp_assoc M N P) (vIdSq (hComp (hComp M N) P))
  hAssocInv M N P := castSq rfl rfl rfl (hComp_assoc M N P).symm (vIdSq (hComp M (hComp N P)))
  hAssoc_hom_inv_id {a b c d} M N P := by
    have aux : ∀ {X Y : Pro a d} (h : X = Y),
        HEq (vCompSq (castSq rfl rfl rfl h (vIdSq X))
          (castSq rfl rfl rfl h.symm (vIdSq Y))) (vIdSq X) := by
      rintro X _ rfl; exact vIdSq_vCompSq (vIdSq X)
    exact aux (hComp_assoc M N P)
  hAssoc_inv_hom_id {a b c d} M N P := by
    have aux : ∀ {X Y : Pro a d} (h : X = Y),
        HEq (vCompSq (castSq rfl rfl rfl h (vIdSq X))
          (castSq rfl rfl rfl h.symm (vIdSq Y))) (vIdSq X) := by
      rintro X _ rfl; exact vIdSq_vCompSq (vIdSq X)
    exact aux (hComp_assoc M N P).symm
  hLeftUnitorHom M := castSq rfl rfl rfl (hId_hComp M) (vIdSq (hComp (hId _) M))
  hLeftUnitorInv M := castSq rfl rfl rfl (hId_hComp M).symm (vIdSq M)
  hLeftUnitor_hom_inv_id {a b} M := by
    have aux : ∀ {X Y : Pro a b} (h : X = Y),
        HEq (vCompSq (castSq rfl rfl rfl h (vIdSq X))
          (castSq rfl rfl rfl h.symm (vIdSq Y))) (vIdSq X) := by
      rintro X _ rfl; exact vIdSq_vCompSq (vIdSq X)
    exact aux (hId_hComp M)
  hLeftUnitor_inv_hom_id {a b} M := by
    have aux : ∀ {X Y : Pro a b} (h : X = Y),
        HEq (vCompSq (castSq rfl rfl rfl h (vIdSq X))
          (castSq rfl rfl rfl h.symm (vIdSq Y))) (vIdSq X) := by
      rintro X _ rfl; exact vIdSq_vCompSq (vIdSq X)
    exact aux (hId_hComp M).symm
  hRightUnitorHom M := castSq rfl rfl rfl (hComp_hId M) (vIdSq (hComp M (hId _)))
  hRightUnitorInv M := castSq rfl rfl rfl (hComp_hId M).symm (vIdSq M)
  hRightUnitor_hom_inv_id {a b} M := by
    have aux : ∀ {X Y : Pro a b} (h : X = Y),
        HEq (vCompSq (castSq rfl rfl rfl h (vIdSq X))
          (castSq rfl rfl rfl h.symm (vIdSq Y))) (vIdSq X) := by
      rintro X _ rfl; exact vIdSq_vCompSq (vIdSq X)
    exact aux (hComp_hId M)
  hRightUnitor_inv_hom_id {a b} M := by
    have aux : ∀ {X Y : Pro a b} (h : X = Y),
        HEq (vCompSq (castSq rfl rfl rfl h (vIdSq X))
          (castSq rfl rfl rfl h.symm (vIdSq Y))) (vIdSq X) := by
      rintro X _ rfl; exact vIdSq_vCompSq (vIdSq X)
    exact aux (hComp_hId M).symm
  hAssoc_naturality {a b c d a' b' c' d'} {M N P M' N' P'} {u v x y} α β γ := by
    have aux : ∀ {X₁ X₂ : Pro a d} {Y₁ Y₂ : Pro a' d'} (h : X₁ = X₂) (h' : Y₁ = Y₂)
        (s₁ : Sq X₁ u y Y₁) (s₂ : Sq X₂ u y Y₂), HEq s₁ s₂ →
        HEq (vCompSq s₁ (castSq rfl rfl rfl h' (vIdSq Y₁)))
          (vCompSq (castSq rfl rfl rfl h (vIdSq X₁)) s₂) := by
      rintro X₁ _ Y₁ _ rfl rfl s₁ s₂ hs; cases hs
      exact (vCompSq_vIdSq s₁).trans (vIdSq_vCompSq s₁).symm
    exact aux (hComp_assoc M N P) (hComp_assoc M' N' P') _ _ (hCompSq_assoc α β γ)
  hLeftUnitor_naturality {a b a' b'} {M M'} {u v} α := by
    have aux : ∀ {X₁ X₂ : Pro a b} {Y₁ Y₂ : Pro a' b'} (h : X₁ = X₂) (h' : Y₁ = Y₂)
        (s₁ : Sq X₁ u v Y₁) (s₂ : Sq X₂ u v Y₂), HEq s₁ s₂ →
        HEq (vCompSq s₁ (castSq rfl rfl rfl h' (vIdSq Y₁)))
          (vCompSq (castSq rfl rfl rfl h (vIdSq X₁)) s₂) := by
      rintro X₁ _ Y₁ _ rfl rfl s₁ s₂ hs; cases hs
      exact (vCompSq_vIdSq s₁).trans (vIdSq_vCompSq s₁).symm
    exact aux (hId_hComp M) (hId_hComp M') _ _ (hIdSq_hCompSq α)
  hRightUnitor_naturality {a b a' b'} {M M'} {u v} α := by
    have aux : ∀ {X₁ X₂ : Pro a b} {Y₁ Y₂ : Pro a' b'} (h : X₁ = X₂) (h' : Y₁ = Y₂)
        (s₁ : Sq X₁ u v Y₁) (s₂ : Sq X₂ u v Y₂), HEq s₁ s₂ →
        HEq (vCompSq s₁ (castSq rfl rfl rfl h' (vIdSq Y₁)))
          (vCompSq (castSq rfl rfl rfl h (vIdSq X₁)) s₂) := by
      rintro X₁ _ Y₁ _ rfl rfl s₁ s₂ hs; cases hs
      exact (vCompSq_vIdSq s₁).trans (vIdSq_vCompSq s₁).symm
    exact aux (hComp_hId M) (hComp_hId M') _ _ (hCompSq_hIdSq α)
  triangle {a b c} M N := by
    have hc1 : ∀ {X₁ X₂ : Pro a c} (h : X₁ = X₂),
        HEq (castSq rfl rfl rfl h (vIdSq X₁)) (vIdSq X₂) := by rintro _ _ rfl; rfl
    have hc2 : ∀ {N₁ N₂ : Pro b c} (h : N₁ = N₂),
        HEq (hCompSq (vIdSq M) (castSq rfl rfl rfl h (vIdSq N₁))) (vIdSq (hComp M N₂)) := by
      rintro _ _ rfl; exact heq_of_eq (hCompSq_vIdSq M _)
    have hc3 : ∀ {M₁ M₂ : Pro a b} (h : M₁ = M₂),
        HEq (hCompSq (castSq rfl rfl rfl h (vIdSq M₁)) (vIdSq N)) (vIdSq (hComp M₂ N)) := by
      rintro _ _ rfl; exact heq_of_eq (hCompSq_vIdSq _ N)
    have hvc : ∀ {X₁ X₂ X₃ : Pro a c} (h₁₂ : X₁ = X₂) (h₂₃ : X₂ = X₃)
        {s₁ : Sq X₁ (𝟙 a) (𝟙 c) X₂} {s₂ : Sq X₂ (𝟙 a) (𝟙 c) X₃},
        HEq s₁ (vIdSq X₂) → HEq s₂ (vIdSq X₃) → HEq (vCompSq s₁ s₂) (vIdSq X₃) := by
      rintro X₁ _ _ rfl rfl s₁ s₂ h1 h2; cases h1; cases h2; exact vIdSq_vCompSq (vIdSq X₁)
    exact (hvc (hComp_assoc M (hId b) N) (congrArg (hComp M) (hId_hComp N))
      (hc1 (hComp_assoc M (hId b) N)) (hc2 (hId_hComp N))).trans
      (hc3 (hComp_hId M)).symm
  pentagon {a b c d e} M N P Q := by
    have hc1 : ∀ {X₁ X₂ : Pro a e} (h : X₁ = X₂),
        HEq (castSq rfl rfl rfl h (vIdSq X₁)) (vIdSq X₂) := by rintro _ _ rfl; rfl
    have hcL : ∀ {X₁ X₂ : Pro a d} (h : X₁ = X₂),
        HEq (hCompSq (castSq rfl rfl rfl h (vIdSq X₁)) (vIdSq Q)) (vIdSq (hComp X₂ Q)) := by
      rintro _ _ rfl; exact heq_of_eq (hCompSq_vIdSq _ Q)
    have hcR : ∀ {X₁ X₂ : Pro b e} (h : X₁ = X₂),
        HEq (hCompSq (vIdSq M) (castSq rfl rfl rfl h (vIdSq X₁))) (vIdSq (hComp M X₂)) := by
      rintro _ _ rfl; exact heq_of_eq (hCompSq_vIdSq M _)
    have hvc2 : ∀ {X₁ X₂ X₃ : Pro a e} (h₁₂ : X₁ = X₂) (h₂₃ : X₂ = X₃)
        {s₁ : Sq X₁ (𝟙 a) (𝟙 e) X₂} {s₂ : Sq X₂ (𝟙 a) (𝟙 e) X₃},
        HEq s₁ (vIdSq X₂) → HEq s₂ (vIdSq X₃) → HEq (vCompSq s₁ s₂) (vIdSq X₃) := by
      rintro X₁ _ _ rfl rfl s₁ s₂ h1 h2; cases h1; cases h2; exact vIdSq_vCompSq (vIdSq X₁)
    have hvc3 : ∀ {X₁ X₂ X₃ X₄ : Pro a e} (h₁₂ : X₁ = X₂) (h₂₃ : X₂ = X₃) (h₃₄ : X₃ = X₄)
        {s₁ : Sq X₁ (𝟙 a) (𝟙 e) X₂} {s₂ : Sq X₂ (𝟙 a) (𝟙 e) X₃} {s₃ : Sq X₃ (𝟙 a) (𝟙 e) X₄},
        HEq s₁ (vIdSq X₂) → HEq s₂ (vIdSq X₃) → HEq s₃ (vIdSq X₄) →
        HEq (vCompSq (vCompSq s₁ s₂) s₃) (vIdSq X₄) := by
      rintro X₁ _ _ _ rfl rfl rfl s₁ s₂ s₃ h1 h2 h3
      cases h1; cases h2; cases h3
      exact (vCompSq_heq rfl rfl rfl (Category.id_comp _) (Category.id_comp _) rfl rfl
        (vIdSq_vCompSq (vIdSq X₁)) (HEq.refl _)).trans (vIdSq_vCompSq (vIdSq X₁))
    have hL := hvc3 (congrArg (fun X ↦ hComp X Q) (hComp_assoc M N P))
      (hComp_assoc M (hComp N P) Q) (congrArg (hComp M) (hComp_assoc N P Q))
      (hcL (hComp_assoc M N P)) (hc1 (hComp_assoc M (hComp N P) Q)) (hcR (hComp_assoc N P Q))
    have hR := hvc2 (hComp_assoc (hComp M N) P Q) (hComp_assoc M N (hComp P Q))
      (hc1 (hComp_assoc (hComp M N) P Q)) (hc1 (hComp_assoc M N (hComp P Q)))
    exact hL.trans hR.symm

end StrictDoubleCategory

/-- A symmetric monoidal double category extends a pseudo double category `D` by a vertical
functorial tensor product and monoidal unit on objects, vertical 1-morphisms, horizontal proarrows,
and squares (with unit proarrow `hId tensorUnit`), giving `D` a vertical symmetric monoidal
category structure together with invertible, natural, and coherent proarrow comparison squares and
globular horizontal-monoidal interchange and unit comparison 2-isomorphisms satisfying Shulman's
pseudo double functor and vertical transformation coherence laws. -/
class SymmetricMonoidalDoubleCategory (D : Type u) extends
    PseudoDoubleCategory.{w, v₁, v₂} D where
  /-- Monoidal tensor product `a₁ ⊗ a₂` on objects of `D`. -/
  tensorObj : D → D → D
  /-- Monoidal tensor product `u₁ ⊗ u₂` on vertical 1-morphisms of `D`. -/
  tensorHom {a₁ a₁' a₂ a₂' : D} :
    (a₁ ⟶ a₁') → (a₂ ⟶ a₂') → (tensorObj a₁ a₂ ⟶ tensorObj a₁' a₂')
  /-- Monoidal unit object `I : D`. -/
  tensorUnit : D
  /-- Monoidal tensor product `M₁ ⊗ M₂` on horizontal proarrows of `D`. -/
  tensorPro {a₁ b₁ a₂ b₂ : D} :
    Pro a₁ b₁ → Pro a₂ b₂ → Pro (tensorObj a₁ a₂) (tensorObj b₁ b₂)
  /-- Monoidal tensor product `α₁ ⊗ α₂` on squares of `D`. -/
  tensorSq {a₁ b₁ a₁' b₁' a₂ b₂ a₂' b₂' : D}
    {M₁ : Pro a₁ b₁} {M₁' : Pro a₁' b₁'} {M₂ : Pro a₂ b₂} {M₂' : Pro a₂' b₂'}
    {u₁ : a₁ ⟶ a₁'} {v₁ : b₁ ⟶ b₁'} {u₂ : a₂ ⟶ a₂'} {v₂ : b₂ ⟶ b₂'} :
    Sq M₁ u₁ v₁ M₁' → Sq M₂ u₂ v₂ M₂' →
      Sq (tensorPro M₁ M₂) (tensorHom u₁ u₂) (tensorHom v₁ v₂) (tensorPro M₁' M₂')
  /-- Preservation of vertical identity morphisms by `tensorHom`. -/
  tensorHom_id (a₁ a₂ : D) : tensorHom (𝟙 a₁) (𝟙 a₂) = 𝟙 (tensorObj a₁ a₂)
  /-- Preservation of vertical morphism composition by `tensorHom`. -/
  tensorHom_comp {a₁ a₁' a₁'' a₂ a₂' a₂'' : D}
    (u₁ : a₁ ⟶ a₁') (u₁' : a₁' ⟶ a₁'') (u₂ : a₂ ⟶ a₂') (u₂' : a₂' ⟶ a₂'') :
    tensorHom (u₁ ≫ u₁') (u₂ ≫ u₂') = tensorHom u₁ u₂ ≫ tensorHom u₁' u₂'
  /-- Preservation of vertical identity squares by `tensorSq`. -/
  tensorSq_vIdSq {a₁ b₁ a₂ b₂ : D} (M₁ : Pro a₁ b₁) (M₂ : Pro a₂ b₂) :
    HEq (tensorSq (vIdSq M₁) (vIdSq M₂)) (vIdSq (tensorPro M₁ M₂))
  /-- Vertical middle-four interchange for `tensorSq` and `vCompSq`. -/
  tensorSq_vCompSq {a₁ b₁ a₁' b₁' a₁'' b₁'' a₂ b₂ a₂' b₂' a₂'' b₂'' : D}
    {M₁ : Pro a₁ b₁} {M₁' : Pro a₁' b₁'} {M₁'' : Pro a₁'' b₁''}
    {M₂ : Pro a₂ b₂} {M₂' : Pro a₂' b₂'} {M₂'' : Pro a₂'' b₂''}
    {u₁ : a₁ ⟶ a₁'} {v₁ : b₁ ⟶ b₁'} {u₁' : a₁' ⟶ a₁''} {v₁' : b₁' ⟶ b₁''}
    {u₂ : a₂ ⟶ a₂'} {v₂ : b₂ ⟶ b₂'} {u₂' : a₂' ⟶ a₂''} {v₂' : b₂' ⟶ b₂''}
    (α₁ : Sq M₁ u₁ v₁ M₁') (β₁ : Sq M₁' u₁' v₁' M₁'')
    (α₂ : Sq M₂ u₂ v₂ M₂') (β₂ : Sq M₂' u₂' v₂' M₂'') :
    HEq (tensorSq (vCompSq α₁ β₁) (vCompSq α₂ β₂))
      (vCompSq (tensorSq α₁ α₂) (tensorSq β₁ β₂))
  /-- Monoidal associator vertical isomorphism `(a₁ ⊗ a₂) ⊗ a₃ ≅ a₁ ⊗ (a₂ ⊗ a₃)`. -/
  associator (a₁ a₂ a₃ : D) :
    tensorObj (tensorObj a₁ a₂) a₃ ≅ tensorObj a₁ (tensorObj a₂ a₃)
  /-- Monoidal left unitor vertical isomorphism `I ⊗ a ≅ a`. -/
  leftUnitor (a : D) : tensorObj tensorUnit a ≅ a
  /-- Monoidal right unitor vertical isomorphism `a ⊗ I ≅ a`. -/
  rightUnitor (a : D) : tensorObj a tensorUnit ≅ a
  /-- Symmetry braiding vertical isomorphism `a₁ ⊗ a₂ ≅ a₂ ⊗ a₁`. -/
  braiding (a₁ a₂ : D) : tensorObj a₁ a₂ ≅ tensorObj a₂ a₁
  /-- Naturality of the vertical associator. -/
  associator_naturality {a₁ a₂ a₃ b₁ b₂ b₃ : D}
    (u₁ : a₁ ⟶ b₁) (u₂ : a₂ ⟶ b₂) (u₃ : a₃ ⟶ b₃) :
    tensorHom (tensorHom u₁ u₂) u₃ ≫ (associator b₁ b₂ b₃).hom =
      (associator a₁ a₂ a₃).hom ≫ tensorHom u₁ (tensorHom u₂ u₃)
  /-- Naturality of the vertical left unitor. -/
  leftUnitor_naturality {a b : D} (u : a ⟶ b) :
    tensorHom (𝟙 tensorUnit) u ≫ (leftUnitor b).hom = (leftUnitor a).hom ≫ u
  /-- Naturality of the vertical right unitor. -/
  rightUnitor_naturality {a b : D} (u : a ⟶ b) :
    tensorHom u (𝟙 tensorUnit) ≫ (rightUnitor b).hom = (rightUnitor a).hom ≫ u
  /-- Naturality of the vertical symmetry braiding. -/
  braiding_naturality {a₁ a₂ b₁ b₂ : D} (u₁ : a₁ ⟶ b₁) (u₂ : a₂ ⟶ b₂) :
    tensorHom u₁ u₂ ≫ (braiding b₁ b₂).hom = (braiding a₁ a₂).hom ≫ tensorHom u₂ u₁
  /-- Mac Lane's pentagon identity on objects and vertical morphisms. -/
  monoidal_pentagon (a₁ a₂ a₃ a₄ : D) :
    tensorHom (associator a₁ a₂ a₃).hom (𝟙 a₄) ≫
      (associator a₁ (tensorObj a₂ a₃) a₄).hom ≫
      tensorHom (𝟙 a₁) (associator a₂ a₃ a₄).hom =
      (associator (tensorObj a₁ a₂) a₃ a₄).hom ≫
        (associator a₁ a₂ (tensorObj a₃ a₄)).hom
  /-- Mac Lane's triangle identity on objects and vertical morphisms. -/
  monoidal_triangle (a₁ a₂ : D) :
    (associator a₁ tensorUnit a₂).hom ≫ tensorHom (𝟙 a₁) (leftUnitor a₂).hom =
      tensorHom (rightUnitor a₁).hom (𝟙 a₂)
  /-- Joyal–Street forward hexagon identity on objects and vertical morphisms. -/
  braiding_hexagon_forward (a₁ a₂ a₃ : D) :
    (associator a₁ a₂ a₃).hom ≫ (braiding a₁ (tensorObj a₂ a₃)).hom ≫
      (associator a₂ a₃ a₁).hom =
      tensorHom (braiding a₁ a₂).hom (𝟙 a₃) ≫ (associator a₂ a₁ a₃).hom ≫
        tensorHom (𝟙 a₂) (braiding a₁ a₃).hom
  /-- Joyal–Street reverse hexagon identity on objects and vertical morphisms. -/
  braiding_hexagon_reverse (a₁ a₂ a₃ : D) :
    (associator a₁ a₂ a₃).inv ≫ (braiding (tensorObj a₁ a₂) a₃).hom ≫
      (associator a₃ a₁ a₂).inv =
      tensorHom (𝟙 a₁) (braiding a₂ a₃).hom ≫ (associator a₁ a₃ a₂).inv ≫
        tensorHom (braiding a₁ a₃).hom (𝟙 a₂)
  /-- Involutive symmetry law `β_{a₁, a₂} ≫ β_{a₂, a₁} = 𝟙 (a₁ ⊗ a₂)` on objects. -/
  braiding_symm (a₁ a₂ : D) :
    (braiding a₁ a₂).hom ≫ (braiding a₂ a₁).hom = 𝟙 (tensorObj a₁ a₂)
  /-- Monoidal associator comparison square on proarrows. -/
  associatorSq {a₁ b₁ a₂ b₂ a₃ b₃ : D}
    (M₁ : Pro a₁ b₁) (M₂ : Pro a₂ b₂) (M₃ : Pro a₃ b₃) :
    Sq (tensorPro (tensorPro M₁ M₂) M₃)
      (associator a₁ a₂ a₃).hom (associator b₁ b₂ b₃).hom
      (tensorPro M₁ (tensorPro M₂ M₃))
  /-- Inverse monoidal associator comparison square on proarrows. -/
  associatorInvSq {a₁ b₁ a₂ b₂ a₃ b₃ : D}
    (M₁ : Pro a₁ b₁) (M₂ : Pro a₂ b₂) (M₃ : Pro a₃ b₃) :
    Sq (tensorPro M₁ (tensorPro M₂ M₃))
      (associator a₁ a₂ a₃).inv (associator b₁ b₂ b₃).inv
      (tensorPro (tensorPro M₁ M₂) M₃)
  /-- Forward-inverse vertical cancellation for `associatorSq`. -/
  associatorSq_hom_inv_id {a₁ b₁ a₂ b₂ a₃ b₃ : D}
    (M₁ : Pro a₁ b₁) (M₂ : Pro a₂ b₂) (M₃ : Pro a₃ b₃) :
    HEq (vCompSq (associatorSq M₁ M₂ M₃) (associatorInvSq M₁ M₂ M₃))
      (vIdSq (tensorPro (tensorPro M₁ M₂) M₃))
  /-- Inverse-forward vertical cancellation for `associatorSq`. -/
  associatorSq_inv_hom_id {a₁ b₁ a₂ b₂ a₃ b₃ : D}
    (M₁ : Pro a₁ b₁) (M₂ : Pro a₂ b₂) (M₃ : Pro a₃ b₃) :
    HEq (vCompSq (associatorInvSq M₁ M₂ M₃) (associatorSq M₁ M₂ M₃))
      (vIdSq (tensorPro M₁ (tensorPro M₂ M₃)))
  /-- Monoidal left unitor comparison square on proarrows. -/
  leftUnitorSq {a b : D} (M : Pro a b) :
    Sq (tensorPro (hId tensorUnit) M) (leftUnitor a).hom (leftUnitor b).hom M
  /-- Inverse monoidal left unitor comparison square on proarrows. -/
  leftUnitorInvSq {a b : D} (M : Pro a b) :
    Sq M (leftUnitor a).inv (leftUnitor b).inv (tensorPro (hId tensorUnit) M)
  /-- Forward-inverse vertical cancellation for `leftUnitorSq`. -/
  leftUnitorSq_hom_inv_id {a b : D} (M : Pro a b) :
    HEq (vCompSq (leftUnitorSq M) (leftUnitorInvSq M)) (vIdSq (tensorPro (hId tensorUnit) M))
  /-- Inverse-forward vertical cancellation for `leftUnitorSq`. -/
  leftUnitorSq_inv_hom_id {a b : D} (M : Pro a b) :
    HEq (vCompSq (leftUnitorInvSq M) (leftUnitorSq M)) (vIdSq M)
  /-- Monoidal right unitor comparison square on proarrows. -/
  rightUnitorSq {a b : D} (M : Pro a b) :
    Sq (tensorPro M (hId tensorUnit)) (rightUnitor a).hom (rightUnitor b).hom M
  /-- Inverse monoidal right unitor comparison square on proarrows. -/
  rightUnitorInvSq {a b : D} (M : Pro a b) :
    Sq M (rightUnitor a).inv (rightUnitor b).inv (tensorPro M (hId tensorUnit))
  /-- Forward-inverse vertical cancellation for `rightUnitorSq`. -/
  rightUnitorSq_hom_inv_id {a b : D} (M : Pro a b) :
    HEq (vCompSq (rightUnitorSq M) (rightUnitorInvSq M)) (vIdSq (tensorPro M (hId tensorUnit)))
  /-- Inverse-forward vertical cancellation for `rightUnitorSq`. -/
  rightUnitorSq_inv_hom_id {a b : D} (M : Pro a b) :
    HEq (vCompSq (rightUnitorInvSq M) (rightUnitorSq M)) (vIdSq M)
  /-- Symmetry braiding comparison square on proarrows. -/
  braidingSq {a₁ b₁ a₂ b₂ : D} (M₁ : Pro a₁ b₁) (M₂ : Pro a₂ b₂) :
    Sq (tensorPro M₁ M₂) (braiding a₁ a₂).hom (braiding b₁ b₂).hom (tensorPro M₂ M₁)
  /-- Involutive symmetry law for `braidingSq`. -/
  braidingSq_symm {a₁ b₁ a₂ b₂ : D} (M₁ : Pro a₁ b₁) (M₂ : Pro a₂ b₂) :
    HEq (vCompSq (braidingSq M₁ M₂) (braidingSq M₂ M₁)) (vIdSq (tensorPro M₁ M₂))
  /-- Naturality of `associatorSq` with respect to squares. -/
  associatorSq_naturality {a₁ b₁ a₁' b₁' a₂ b₂ a₂' b₂' a₃ b₃ a₃' b₃' : D}
    {M₁ : Pro a₁ b₁} {M₁' : Pro a₁' b₁'} {M₂ : Pro a₂ b₂} {M₂' : Pro a₂' b₂'}
    {M₃ : Pro a₃ b₃} {M₃' : Pro a₃' b₃'}
    {u₁ : a₁ ⟶ a₁'} {v₁ : b₁ ⟶ b₁'} {u₂ : a₂ ⟶ a₂'} {v₂ : b₂ ⟶ b₂'}
    {u₃ : a₃ ⟶ a₃'} {v₃ : b₃ ⟶ b₃'}
    (α₁ : Sq M₁ u₁ v₁ M₁') (α₂ : Sq M₂ u₂ v₂ M₂') (α₃ : Sq M₃ u₃ v₃ M₃') :
    HEq (vCompSq (tensorSq (tensorSq α₁ α₂) α₃) (associatorSq M₁' M₂' M₃'))
      (vCompSq (associatorSq M₁ M₂ M₃) (tensorSq α₁ (tensorSq α₂ α₃)))
  /-- Naturality of `leftUnitorSq` with respect to squares. -/
  leftUnitorSq_naturality {a b a' b' : D} {M : Pro a b} {M' : Pro a' b'}
    {u : a ⟶ a'} {v : b ⟶ b'} (α : Sq M u v M') :
    HEq (vCompSq (tensorSq (vIdSq (hId tensorUnit)) α) (leftUnitorSq M'))
      (vCompSq (leftUnitorSq M) α)
  /-- Naturality of `rightUnitorSq` with respect to squares. -/
  rightUnitorSq_naturality {a b a' b' : D} {M : Pro a b} {M' : Pro a' b'}
    {u : a ⟶ a'} {v : b ⟶ b'} (α : Sq M u v M') :
    HEq (vCompSq (tensorSq α (vIdSq (hId tensorUnit))) (rightUnitorSq M'))
      (vCompSq (rightUnitorSq M) α)
  /-- Naturality of `braidingSq` with respect to squares. -/
  braidingSq_naturality {a₁ b₁ a₁' b₁' a₂ b₂ a₂' b₂' : D}
    {M₁ : Pro a₁ b₁} {M₁' : Pro a₁' b₁'} {M₂ : Pro a₂ b₂} {M₂' : Pro a₂' b₂'}
    {u₁ : a₁ ⟶ a₁'} {v₁ : b₁ ⟶ b₁'} {u₂ : a₂ ⟶ a₂'} {v₂ : b₂ ⟶ b₂'}
    (α₁ : Sq M₁ u₁ v₁ M₁') (α₂ : Sq M₂ u₂ v₂ M₂') :
    HEq (vCompSq (tensorSq α₁ α₂) (braidingSq M₁' M₂'))
      (vCompSq (braidingSq M₁ M₂) (tensorSq α₂ α₁))
  /-- Mac Lane's pentagon identity for `associatorSq` on proarrows. -/
  associatorSq_pentagon {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : D}
    (M₁ : Pro a₁ b₁) (M₂ : Pro a₂ b₂) (M₃ : Pro a₃ b₃) (M₄ : Pro a₄ b₄) :
    HEq (vCompSq
        (vCompSq (tensorSq (associatorSq M₁ M₂ M₃) (vIdSq M₄))
          (associatorSq M₁ (tensorPro M₂ M₃) M₄))
        (tensorSq (vIdSq M₁) (associatorSq M₂ M₃ M₄)))
      (vCompSq (associatorSq (tensorPro M₁ M₂) M₃ M₄)
        (associatorSq M₁ M₂ (tensorPro M₃ M₄)))
  /-- Mac Lane's triangle identity for `associatorSq`, `leftUnitorSq`, and `rightUnitorSq`. -/
  associatorSq_triangle {a₁ b₁ a₂ b₂ : D} (M₁ : Pro a₁ b₁) (M₂ : Pro a₂ b₂) :
    HEq (vCompSq (associatorSq M₁ (hId tensorUnit) M₂) (tensorSq (vIdSq M₁) (leftUnitorSq M₂)))
      (tensorSq (rightUnitorSq M₁) (vIdSq M₂))
  /-- Joyal–Street forward hexagon identity for `braidingSq` and `associatorSq` on proarrows. -/
  braidingSq_hexagon_forward {a₁ b₁ a₂ b₂ a₃ b₃ : D}
    (M₁ : Pro a₁ b₁) (M₂ : Pro a₂ b₂) (M₃ : Pro a₃ b₃) :
    HEq (vCompSq (vCompSq (associatorSq M₁ M₂ M₃) (braidingSq M₁ (tensorPro M₂ M₃)))
        (associatorSq M₂ M₃ M₁))
      (vCompSq (vCompSq (tensorSq (braidingSq M₁ M₂) (vIdSq M₃)) (associatorSq M₂ M₁ M₃))
        (tensorSq (vIdSq M₂) (braidingSq M₁ M₃)))
  /-- Joyal–Street reverse hexagon identity for `braidingSq` and `associatorInvSq` on proarrows. -/
  braidingSq_hexagon_reverse {a₁ b₁ a₂ b₂ a₃ b₃ : D}
    (M₁ : Pro a₁ b₁) (M₂ : Pro a₂ b₂) (M₃ : Pro a₃ b₃) :
    HEq (vCompSq (vCompSq (associatorInvSq M₁ M₂ M₃) (braidingSq (tensorPro M₁ M₂) M₃))
        (associatorInvSq M₃ M₁ M₂))
      (vCompSq (vCompSq (tensorSq (vIdSq M₁) (braidingSq M₂ M₃)) (associatorInvSq M₁ M₃ M₂))
        (tensorSq (braidingSq M₁ M₃) (vIdSq M₂)))
  /-- Horizontal-monoidal interchange globular 2-isomorphism
  `(M₁ ⊙ N₁) ⊗ (M₂ ⊙ N₂) ≅ (M₁ ⊗ M₂) ⊙ (N₁ ⊗ N₂)`. -/
  tensorHCompIso {a₁ b₁ c₁ a₂ b₂ c₂ : D}
    (M₁ : Pro a₁ b₁) (N₁ : Pro b₁ c₁) (M₂ : Pro a₂ b₂) (N₂ : Pro b₂ c₂) :
    @PseudoDoubleCategory.GlobularHorIso D toPseudoDoubleCategory _ _
      (tensorPro (hComp M₁ N₁) (hComp M₂ N₂))
      (hComp (tensorPro M₁ M₂) (tensorPro N₁ N₂))
  /-- Horizontal-unit monoidal comparison globular 2-isomorphism
  `U_{a₁ ⊗ a₂} ≅ U_{a₁} ⊗ U_{a₂}`. -/
  tensorHIdIso (a₁ a₂ : D) :
    @PseudoDoubleCategory.GlobularHorIso D toPseudoDoubleCategory _ _
      (hId (tensorObj a₁ a₂)) (tensorPro (hId a₁) (hId a₂))
  /-- Naturality of `tensorHCompIso` with respect to squares. -/
  tensorHComp_naturality {a₁ b₁ c₁ a₁' b₁' c₁' a₂ b₂ c₂ a₂' b₂' c₂' : D}
    {M₁ : Pro a₁ b₁} {N₁ : Pro b₁ c₁} {M₁' : Pro a₁' b₁'} {N₁' : Pro b₁' c₁'}
    {M₂ : Pro a₂ b₂} {N₂ : Pro b₂ c₂} {M₂' : Pro a₂' b₂'} {N₂' : Pro b₂' c₂'}
    {u₁ : a₁ ⟶ a₁'} {v₁ : b₁ ⟶ b₁'} {w₁ : c₁ ⟶ c₁'}
    {u₂ : a₂ ⟶ a₂'} {v₂ : b₂ ⟶ b₂'} {w₂ : c₂ ⟶ c₂'}
    (α₁ : Sq M₁ u₁ v₁ M₁') (γ₁ : Sq N₁ v₁ w₁ N₁')
    (α₂ : Sq M₂ u₂ v₂ M₂') (γ₂ : Sq N₂ v₂ w₂ N₂') :
    HEq (vCompSq (tensorSq (hCompSq α₁ γ₁) (hCompSq α₂ γ₂))
        (tensorHCompIso M₁' N₁' M₂' N₂').hom)
      (vCompSq (tensorHCompIso M₁ N₁ M₂ N₂).hom
        (hCompSq (tensorSq α₁ α₂) (tensorSq γ₁ γ₂)))
  /-- Naturality of `tensorHIdIso` with respect to vertical morphisms. -/
  tensorHId_naturality {a₁ a₁' a₂ a₂' : D} (u₁ : a₁ ⟶ a₁') (u₂ : a₂ ⟶ a₂') :
    HEq (vCompSq (hIdSq (tensorHom u₁ u₂)) (tensorHIdIso a₁' a₂').hom)
      (vCompSq (tensorHIdIso a₁ a₂).hom (tensorSq (hIdSq u₁) (hIdSq u₂)))
  /-- Shulman's horizontal associativity coherence for `tensorHCompIso` and `hAssoc`. -/
  tensorHComp_assoc {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : D}
    (M₁ : Pro a₁ b₁) (N₁ : Pro b₁ c₁) (P₁ : Pro c₁ d₁)
    (M₂ : Pro a₂ b₂) (N₂ : Pro b₂ c₂) (P₂ : Pro c₂ d₂) :
    HEq (vCompSq (vCompSq (tensorSq (hAssocHom M₁ N₁ P₁) (hAssocHom M₂ N₂ P₂))
          (tensorHCompIso M₁ (hComp N₁ P₁) M₂ (hComp N₂ P₂)).hom)
        (hCompSq (vIdSq (tensorPro M₁ M₂)) (tensorHCompIso N₁ P₁ N₂ P₂).hom))
      (vCompSq (vCompSq (tensorHCompIso (hComp M₁ N₁) P₁ (hComp M₂ N₂) P₂).hom
          (hCompSq (tensorHCompIso M₁ N₁ M₂ N₂).hom (vIdSq (tensorPro P₁ P₂))))
        (hAssocHom (tensorPro M₁ M₂) (tensorPro N₁ N₂) (tensorPro P₁ P₂)))
  /-- Shulman's horizontal left-unitality coherence for `tensorHCompIso` and `tensorHIdIso`. -/
  tensorHComp_leftUnitor {a₁ b₁ a₂ b₂ : D} (M₁ : Pro a₁ b₁) (M₂ : Pro a₂ b₂) :
    HEq (vCompSq (vCompSq (hCompSq (tensorHIdIso a₁ a₂).hom (vIdSq (tensorPro M₁ M₂)))
          (tensorHCompIso (hId a₁) M₁ (hId a₂) M₂).inv)
        (tensorSq (hLeftUnitorHom M₁) (hLeftUnitorHom M₂)))
      (hLeftUnitorHom (tensorPro M₁ M₂))
  /-- Shulman's horizontal right-unitality coherence for `tensorHCompIso` and `tensorHIdIso`. -/
  tensorHComp_rightUnitor {a₁ b₁ a₂ b₂ : D} (M₁ : Pro a₁ b₁) (M₂ : Pro a₂ b₂) :
    HEq (vCompSq (vCompSq (hCompSq (vIdSq (tensorPro M₁ M₂)) (tensorHIdIso b₁ b₂).hom)
          (tensorHCompIso M₁ (hId b₁) M₂ (hId b₂)).inv)
        (tensorSq (hRightUnitorHom M₁) (hRightUnitorHom M₂)))
      (hRightUnitorHom (tensorPro M₁ M₂))
  /-- Compatibility of `associatorSq` with horizontal unit proarrows and `tensorHIdIso`. -/
  associatorSq_hId (a₁ a₂ a₃ : D) :
    HEq (vCompSq (vCompSq (hIdSq (associator a₁ a₂ a₃).hom)
          (tensorHIdIso a₁ (tensorObj a₂ a₃)).hom)
        (tensorSq (vIdSq (hId a₁)) (tensorHIdIso a₂ a₃).hom))
      (vCompSq (vCompSq (tensorHIdIso (tensorObj a₁ a₂) a₃).hom
          (tensorSq (tensorHIdIso a₁ a₂).hom (vIdSq (hId a₃))))
        (associatorSq (hId a₁) (hId a₂) (hId a₃)))
  /-- Compatibility of `associatorSq` with horizontal composition and `tensorHCompIso`. -/
  associatorSq_hComp {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : D}
    (M₁ : Pro a₁ b₁) (N₁ : Pro b₁ c₁)
    (M₂ : Pro a₂ b₂) (N₂ : Pro b₂ c₂)
    (M₃ : Pro a₃ b₃) (N₃ : Pro b₃ c₃) :
    HEq (vCompSq (vCompSq (tensorSq (tensorHCompIso M₁ N₁ M₂ N₂).hom (vIdSq (hComp M₃ N₃)))
          (tensorHCompIso (tensorPro M₁ M₂) (tensorPro N₁ N₂) M₃ N₃).hom)
        (hCompSq (associatorSq M₁ M₂ M₃) (associatorSq N₁ N₂ N₃)))
      (vCompSq (vCompSq (associatorSq (hComp M₁ N₁) (hComp M₂ N₂) (hComp M₃ N₃))
          (tensorSq (vIdSq (hComp M₁ N₁)) (tensorHCompIso M₂ N₂ M₃ N₃).hom))
        (tensorHCompIso M₁ N₁ (tensorPro M₂ M₃) (tensorPro N₂ N₃)).hom)
  /-- Compatibility of `leftUnitorSq` with horizontal unit proarrows and `tensorHIdIso`. -/
  leftUnitorSq_hId (a : D) :
    HEq (vCompSq (tensorHIdIso tensorUnit a).hom (leftUnitorSq (hId a)))
      (hIdSq (leftUnitor a).hom)
  /-- Compatibility of `leftUnitorSq` with horizontal composition and `tensorHCompIso`. -/
  leftUnitorSq_hComp {a b c : D} (M : Pro a b) (N : Pro b c) :
    HEq (vCompSq (vCompSq (tensorSq (hLeftUnitorInv (hId tensorUnit)) (vIdSq (hComp M N)))
          (tensorHCompIso (hId tensorUnit) (hId tensorUnit) M N).hom)
        (hCompSq (leftUnitorSq M) (leftUnitorSq N)))
      (leftUnitorSq (hComp M N))
  /-- Compatibility of `rightUnitorSq` with horizontal unit proarrows and `tensorHIdIso`. -/
  rightUnitorSq_hId (a : D) :
    HEq (vCompSq (tensorHIdIso a tensorUnit).hom (rightUnitorSq (hId a)))
      (hIdSq (rightUnitor a).hom)
  /-- Compatibility of `rightUnitorSq` with horizontal composition and `tensorHCompIso`. -/
  rightUnitorSq_hComp {a b c : D} (M : Pro a b) (N : Pro b c) :
    HEq (vCompSq (vCompSq (tensorSq (vIdSq (hComp M N)) (hRightUnitorInv (hId tensorUnit)))
          (tensorHCompIso M N (hId tensorUnit) (hId tensorUnit)).hom)
        (hCompSq (rightUnitorSq M) (rightUnitorSq N)))
      (rightUnitorSq (hComp M N))
  /-- Compatibility of `braidingSq` with horizontal unit proarrows and `tensorHIdIso`. -/
  braidingSq_hId (a₁ a₂ : D) :
    HEq (vCompSq (tensorHIdIso a₁ a₂).hom (braidingSq (hId a₁) (hId a₂)))
      (vCompSq (hIdSq (braiding a₁ a₂).hom) (tensorHIdIso a₂ a₁).hom)
  /-- Compatibility of `braidingSq` with horizontal composition and `tensorHCompIso`. -/
  braidingSq_hComp {a₁ b₁ c₁ a₂ b₂ c₂ : D}
    (M₁ : Pro a₁ b₁) (N₁ : Pro b₁ c₁) (M₂ : Pro a₂ b₂) (N₂ : Pro b₂ c₂) :
    HEq (vCompSq (braidingSq (hComp M₁ N₁) (hComp M₂ N₂))
        (tensorHCompIso M₂ N₂ M₁ N₁).hom)
      (vCompSq (tensorHCompIso M₁ N₁ M₂ N₂).hom
        (hCompSq (braidingSq M₁ M₂) (braidingSq N₁ N₂)))

namespace SymmetricMonoidalDoubleCategory

attribute [simp] tensorHom_id braiding_symm

section API

variable {D : Type u} [SymmetricMonoidalDoubleCategory.{w, v₁, v₂} D]

/-- The inverse of the vertical symmetry braiding `β_{a₁, a₂}` equals `β_{a₂, a₁}`. -/
lemma braiding_inv_eq_hom (a₁ a₂ : D) :
    (braiding a₁ a₂).inv = (braiding a₂ a₁).hom := by
  calc
    (braiding a₁ a₂).inv
        = (braiding a₁ a₂).inv ≫ 𝟙 (tensorObj a₁ a₂) := (Category.comp_id _).symm
    _ = (braiding a₁ a₂).inv ≫ ((braiding a₁ a₂).hom ≫ (braiding a₂ a₁).hom) := by
          rw [braiding_symm]
    _ = ((braiding a₁ a₂).inv ≫ (braiding a₁ a₂).hom) ≫ (braiding a₂ a₁).hom := by
          rw [Category.assoc]
    _ = 𝟙 (tensorObj a₂ a₁) ≫ (braiding a₂ a₁).hom := by rw [(braiding a₁ a₂).inv_hom_id]
    _ = (braiding a₂ a₁).hom := Category.id_comp _

/-- Inverse braiding comparison square on proarrows induced by `braidingSq M₂ M₁`. -/
@[expose]
def braidingInvSq {a₁ b₁ a₂ b₂ : D}
    (M₁ : PseudoDoubleCategory.Pro a₁ b₁) (M₂ : PseudoDoubleCategory.Pro a₂ b₂) :
    PseudoDoubleCategory.Sq (tensorPro M₂ M₁) (braiding a₁ a₂).inv (braiding b₁ b₂).inv
      (tensorPro M₁ M₂) :=
  PseudoDoubleCategory.castSq rfl (braiding_inv_eq_hom a₁ a₂).symm
    (braiding_inv_eq_hom b₁ b₂).symm rfl (braidingSq M₂ M₁)

/-- Forward-inverse cancellation for `braidingSq` and `braidingInvSq`. -/
lemma braidingSq_hom_inv_id {a₁ b₁ a₂ b₂ : D}
    (M₁ : PseudoDoubleCategory.Pro a₁ b₁) (M₂ : PseudoDoubleCategory.Pro a₂ b₂) :
    HEq (PseudoDoubleCategory.vCompSq (braidingSq M₁ M₂) (braidingInvSq M₁ M₂))
      (PseudoDoubleCategory.vIdSq (tensorPro M₁ M₂)) := by
  refine (PseudoDoubleCategory.vCompSq_heq rfl rfl rfl rfl rfl
    (braiding_inv_eq_hom a₁ a₂) (braiding_inv_eq_hom b₁ b₂)
    (HEq.refl _) (PseudoDoubleCategory.castSq_heq _ _ _ _ _)).trans ?_
  exact braidingSq_symm M₁ M₂

/-- Inverse-forward cancellation for `braidingSq` and `braidingInvSq`. -/
lemma braidingSq_inv_hom_id {a₁ b₁ a₂ b₂ : D}
    (M₁ : PseudoDoubleCategory.Pro a₁ b₁) (M₂ : PseudoDoubleCategory.Pro a₂ b₂) :
    HEq (PseudoDoubleCategory.vCompSq (braidingInvSq M₁ M₂) (braidingSq M₁ M₂))
      (PseudoDoubleCategory.vIdSq (tensorPro M₂ M₁)) := by
  refine (PseudoDoubleCategory.vCompSq_heq rfl rfl rfl
    (braiding_inv_eq_hom a₁ a₂) (braiding_inv_eq_hom b₁ b₂) rfl rfl
    (PseudoDoubleCategory.castSq_heq _ _ _ _ _) (HEq.refl _)).trans ?_
  exact braidingSq_symm M₂ M₁

end API

section VerticalMonoidal

variable (D : Type u) [SymmetricMonoidalDoubleCategory.{w, v₁, v₂} D]

/-- The vertical category of a symmetric monoidal double category carries a canonical
`CategoryTheory.MonoidalCategory` structure. -/
@[expose, instance_reducible]
def toMonoidalCategory : _root_.CategoryTheory.MonoidalCategory D :=
  let _ : _root_.CategoryTheory.MonoidalCategoryStruct D :=
    { tensorObj := tensorObj
      whiskerLeft := fun a₁ _ _ u₂ ↦ tensorHom (𝟙 a₁) u₂
      whiskerRight := fun u₁ a₂ ↦ tensorHom u₁ (𝟙 a₂)
      tensorHom := tensorHom
      tensorUnit := tensorUnit
      associator := associator
      leftUnitor := leftUnitor
      rightUnitor := rightUnitor }
  _root_.CategoryTheory.MonoidalCategory.mk
    (tensorHom_def := fun f g ↦ by
      change tensorHom f g = tensorHom f (𝟙 _) ≫ tensorHom (𝟙 _) g
      rw [← tensorHom_comp, Category.comp_id, Category.id_comp])
    (id_tensorHom_id := tensorHom_id)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦ (tensorHom_comp f₁ g₁ f₂ g₂).symm)
    (whiskerLeft_id := fun a₁ a₂ ↦ tensorHom_id a₁ a₂)
    (id_whiskerRight := fun a₁ a₂ ↦ tensorHom_id a₁ a₂)
    (associator_naturality := associator_naturality)
    (leftUnitor_naturality := leftUnitor_naturality)
    (rightUnitor_naturality := rightUnitor_naturality)
    (pentagon := monoidal_pentagon)
    (triangle := monoidal_triangle)

/-- The vertical category of a symmetric monoidal double category carries a canonical
`CategoryTheory.SymmetricCategory` structure. -/
@[expose, instance_reducible]
def toSymmetricCategory :
    let _ := toMonoidalCategory D
    _root_.CategoryTheory.SymmetricCategory D :=
  let _ := toMonoidalCategory D
  let _ : _root_.CategoryTheory.BraidedCategory D :=
    { braiding := braiding
      braiding_naturality_right := fun X {_ _} f ↦ by
        change tensorHom (𝟙 X) f ≫ (braiding X _).hom = (braiding X _).hom ≫ tensorHom f (𝟙 X)
        exact braiding_naturality (𝟙 X) f
      braiding_naturality_left := fun {_ _} f Z ↦ by
        change tensorHom f (𝟙 Z) ≫ (braiding _ Z).hom = (braiding _ Z).hom ≫ tensorHom (𝟙 Z) f
        exact braiding_naturality f (𝟙 Z)
      hexagon_forward := braiding_hexagon_forward
      hexagon_reverse := braiding_hexagon_reverse }
  _root_.CategoryTheory.SymmetricCategory.mk
    (symmetry := fun X Y ↦ by
      change (braiding X Y).hom ≫ (braiding Y X).hom = 𝟙 (tensorObj X Y)
      exact braiding_symm X Y)

end VerticalMonoidal

end SymmetricMonoidalDoubleCategory

private example {C : Type u} [Category.{v₁} C] :
    PseudoDoubleCategory (SquareDouble C) :=
  StrictDoubleCategory.toPseudoDoubleCategory (SquareDouble C)

end PaperLib.CategoryTheory
