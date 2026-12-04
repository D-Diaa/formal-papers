module

public import PaperLib.Topology.DomainTopology.DirectedDetermined
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Widesubcategory

import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.Order.CompleteLattice.Basic

/-!
# Parameterised Initial Algebras, $\omega$-Cocontinuous Functors, and Embedding-Projection Pairs

This module develops paper-independent category-theoretic foundations for fixed-point semantics
and domain-theoretic recursion under standard Lean axioms:

1. **$\omega$-chains and $\omega$-cocontinuous functors** (`CategoryTheory.OmegaChain`,
   `CategoryTheory.IsOmegaCocontinuous`): preservation of colimits of shape `ℕ` (as a preorder
   category), closure under identity, composition, natural isomorphism, constant functors,
   binary products, and indexed product (`Pi`) categories.
2. **Parameterised initial algebras** (`CategoryTheory.Endofunctor.ParameterisedInitialAlgebra`):
   following Fiore (1994), a parameterised initial algebra for `T : P × C ⥤ C` consists of a
   carrier functor `carrier : P ⥤ C` and a natural structure morphism whose fibre components
   are initial `T(p, -)`-algebras. We establish the parameterised Lambek natural isomorphism
   (`strIso`), uniqueness up to canonical natural isomorphism (`uniqueNatIso`), lifting of
   pointwise initial algebras (`ofPointwise`), and constant-in-second-argument examples
   (`ofConstSecond`).
3. **Order-enriched categories and embedding-projection pairs**
   (`CategoryTheory.OrderEnrichedCategory`, `CategoryTheory.EmbeddingPair`,
   `CategoryTheory.EmbeddingSubcat`): following Smyth and Plotkin (1982), we formalize
   partial-order enrichment on hom-sets, embedding-projection pairs (in diagrammatic composition
   order: `e ≫ p = 𝟙 X` and `HomLE (p ≫ e) (𝟙 Y)`), uniqueness of the adjoint projection and
   embedding, closure under identities and composition, the wide subcategory of embeddings, and
   the canonical order-enrichment of `Order.DcpoCat` with a strict (non-isomorphism) witness.

## References

- Marcelo P. Fiore, *Axiomatic Domain Theory in Categories of Partial Maps*, PhD thesis,
  University of Edinburgh (1994), Chapter 6.
- Michael B. Smyth and Gordon D. Plotkin, *The category-theoretic solution of recursive domain
  equations*, SIAM Journal on Computing 11(4) (1982), 761–783.
-/

public section

universe u u₁ u₂ u₃ u₄ v v₁ v₂ v₃ v₄ w

namespace CategoryTheory

open CategoryTheory.Prod

/-! ## $\omega$-Chains and $\omega$-Cocontinuous Functors -/

section OmegaCocontinuous

/-- An $\omega$-chain in a category `C` is a diagram indexed by the preorder category `ℕ`. -/
abbrev OmegaChain (C : Type u) [Category.{v} C] :=
  ℕ ⥤ C

/-- A functor `F : C ⥤ D` is *$\omega$-cocontinuous* if it preserves all colimits of shape `ℕ`
(viewed as a preorder category). -/
def IsOmegaCocontinuous {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) : Prop :=
  Limits.PreservesColimitsOfShape ℕ F

theorem isOmegaCocontinuous_def {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) : IsOmegaCocontinuous F = Limits.PreservesColimitsOfShape ℕ F := by
  rfl

@[simp]
theorem isOmegaCocontinuous_iff {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) : IsOmegaCocontinuous F ↔ Limits.PreservesColimitsOfShape ℕ F := by
  exact Iff.rfl

/-- Extract the `Limits.PreservesColimitsOfShape ℕ F` instance from `IsOmegaCocontinuous F`. -/
theorem IsOmegaCocontinuous.preservesColimitsOfShape {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {F : C ⥤ D} (hF : IsOmegaCocontinuous F) :
    Limits.PreservesColimitsOfShape ℕ F :=
  hF

/-- Build `IsOmegaCocontinuous F` from a `Limits.PreservesColimitsOfShape ℕ F` instance. -/
theorem isOmegaCocontinuous_of_preservesColimitsOfShape {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) [h : Limits.PreservesColimitsOfShape ℕ F] :
    IsOmegaCocontinuous F :=
  h

/-- The identity functor on any category is $\omega$-cocontinuous. -/
theorem isOmegaCocontinuous_id (C : Type u) [Category.{v} C] : IsOmegaCocontinuous (𝟭 C) := by
  rw [isOmegaCocontinuous_iff]
  infer_instance

/-- The composition of two $\omega$-cocontinuous functors is $\omega$-cocontinuous. -/
theorem IsOmegaCocontinuous.comp {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] {F : C ⥤ D} {G : D ⥤ E}
    (hF : IsOmegaCocontinuous F) (hG : IsOmegaCocontinuous G) :
    IsOmegaCocontinuous (F ⋙ G) := by
  have := hF.preservesColimitsOfShape
  have := hG.preservesColimitsOfShape
  rw [isOmegaCocontinuous_iff]
  infer_instance

/-- $\omega$-cocontinuity is invariant under natural isomorphism. -/
theorem IsOmegaCocontinuous.of_natIso {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D} (e : F ≅ G) (hF : IsOmegaCocontinuous F) :
    IsOmegaCocontinuous G := by
  have := hF.preservesColimitsOfShape
  exact Limits.preservesColimitsOfShape_of_natIso e

private lemma isConnected_nat : IsConnected ℕ :=
  isConnected_of_zigzag fun m n ↦
    ⟨[0, n],
      List.IsChain.cons_cons (Or.inr ⟨homOfLE (Nat.zero_le m)⟩)
        (List.IsChain.cons_cons (Or.inl ⟨homOfLE (Nat.zero_le n)⟩) (List.IsChain.singleton n)),
      by simp⟩

/-- Every constant functor `(Functor.const C).obj d : C ⥤ D` is $\omega$-cocontinuous, because
the shape category `ℕ` is connected. -/
theorem isOmegaCocontinuous_const (C : Type u₁) [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (d : D) :
    IsOmegaCocontinuous ((Functor.const C).obj d) := by
  have : IsConnected ℕ := isConnected_nat
  rw [isOmegaCocontinuous_iff]
  refine ⟨fun {K} ↦ ⟨fun {c} _ ↦ ⟨?_⟩⟩⟩
  refine Limits.IsColimit.ofIsoColimit (Limits.isColimitConstCocone ℕ d) ?_
  exact Limits.Cocone.ext (Iso.refl d) (fun _ ↦ by simp)

private def prodCoconeMk {J : Type w} [Category.{v} J]
    {P : Type u₁} [Category.{v₁} P] {C : Type u₂} [Category.{v₂} C] {K : J ⥤ P × C}
    (s₁ : Limits.Cocone (K ⋙ CategoryTheory.Prod.fst P C))
    (s₂ : Limits.Cocone (K ⋙ CategoryTheory.Prod.snd P C)) : Limits.Cocone K where
  pt := (s₁.pt, s₂.pt)
  ι :=
    { app := fun j ↦ (s₁.ι.app j ×ₘ s₂.ι.app j)
      naturality := fun _ _ f ↦ by
        ext
        · simpa using s₁.ι.naturality f
        · simpa using s₂.ι.naturality f }

private lemma preservesColimitsOfShape_fst {J : Type w} [Category.{v} J]
    (P : Type u₁) [Category.{v₁} P] (C : Type u₂) [Category.{v₂} C] :
    Limits.PreservesColimitsOfShape J (CategoryTheory.Prod.fst P C) := by
  refine ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
  refine
    { desc := fun s ↦ (hc.desc (prodCoconeMk s ((CategoryTheory.Prod.snd P C).mapCocone c))).1
      fac := fun s j ↦
        congrArg (fun x : K.obj j ⟶ (s.pt, c.pt.2) ↦ x.1)
          (hc.fac (prodCoconeMk s ((CategoryTheory.Prod.snd P C).mapCocone c)) j)
      uniq := fun s m hm ↦ by
        have huniq := hc.uniq (prodCoconeMk s ((CategoryTheory.Prod.snd P C).mapCocone c))
          (m ×ₘ 𝟙 c.pt.2) fun j ↦ by
            ext
            · simpa [prodCoconeMk] using hm j
            · simp [prodCoconeMk]
        exact congrArg (fun x : c.pt ⟶ (s.pt, c.pt.2) ↦ x.1) huniq }

private lemma preservesColimitsOfShape_snd {J : Type w} [Category.{v} J]
    (P : Type u₁) [Category.{v₁} P] (C : Type u₂) [Category.{v₂} C] :
    Limits.PreservesColimitsOfShape J (CategoryTheory.Prod.snd P C) := by
  refine ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
  refine
    { desc := fun s ↦ (hc.desc (prodCoconeMk ((CategoryTheory.Prod.fst P C).mapCocone c) s)).2
      fac := fun s j ↦
        congrArg (fun x : K.obj j ⟶ (c.pt.1, s.pt) ↦ x.2)
          (hc.fac (prodCoconeMk ((CategoryTheory.Prod.fst P C).mapCocone c) s) j)
      uniq := fun s m hm ↦ by
        have huniq := hc.uniq (prodCoconeMk ((CategoryTheory.Prod.fst P C).mapCocone c) s)
          (𝟙 c.pt.1 ×ₘ m) fun j ↦ by
            ext
            · simp [prodCoconeMk]
            · simpa [prodCoconeMk] using hm j
        exact congrArg (fun x : c.pt ⟶ (c.pt.1, s.pt) ↦ x.2) huniq }

private noncomputable def isColimitProdOfProjections {J : Type w} [Category.{v} J]
    {P : Type u₁} [Category.{v₁} P] {C : Type u₂} [Category.{v₂} C]
    {K : J ⥤ P × C} {c : Limits.Cocone K}
    (h₁ : Limits.IsColimit ((CategoryTheory.Prod.fst P C).mapCocone c))
    (h₂ : Limits.IsColimit ((CategoryTheory.Prod.snd P C).mapCocone c)) :
    Limits.IsColimit c where
  desc s := (h₁.desc ((CategoryTheory.Prod.fst P C).mapCocone s) ×ₘ
    h₂.desc ((CategoryTheory.Prod.snd P C).mapCocone s))
  fac s j := by
    ext
    · simpa using h₁.fac ((CategoryTheory.Prod.fst P C).mapCocone s) j
    · simpa using h₂.fac ((CategoryTheory.Prod.snd P C).mapCocone s) j
  uniq s m hm := by
    ext
    · exact h₁.uniq ((CategoryTheory.Prod.fst P C).mapCocone s) m.1
        (fun j ↦ by simpa using congrArg (fun x : K.obj j ⟶ s.pt ↦ x.1) (hm j))
    · exact h₂.uniq ((CategoryTheory.Prod.snd P C).mapCocone s) m.2
        (fun j ↦ by simpa using congrArg (fun x : K.obj j ⟶ s.pt ↦ x.2) (hm j))

/-- The first projection `P × C ⥤ P` from a product category is $\omega$-cocontinuous. -/
theorem isOmegaCocontinuous_fst (P : Type u₁) [Category.{v₁} P]
    (C : Type u₂) [Category.{v₂} C] :
    IsOmegaCocontinuous (CategoryTheory.Prod.fst P C) :=
  preservesColimitsOfShape_fst P C

/-- The second projection `P × C ⥤ C` from a product category is $\omega$-cocontinuous. -/
theorem isOmegaCocontinuous_snd (P : Type u₁) [Category.{v₁} P]
    (C : Type u₂) [Category.{v₂} C] :
    IsOmegaCocontinuous (CategoryTheory.Prod.snd P C) :=
  preservesColimitsOfShape_snd P C

/-- Pairing two $\omega$-cocontinuous functors `F : D ⥤ P` and `G : D ⥤ C` into `P × C`
yields an $\omega$-cocontinuous functor `F.prod' G : D ⥤ P × C`. -/
theorem IsOmegaCocontinuous.prod' {D : Type u₃} [Category.{v₃} D]
    {P : Type u₁} [Category.{v₁} P] {C : Type u₂} [Category.{v₂} C]
    {F : D ⥤ P} {G : D ⥤ C}
    (hF : IsOmegaCocontinuous F) (hG : IsOmegaCocontinuous G) :
    IsOmegaCocontinuous (F.prod' G) := by
  have := hF.preservesColimitsOfShape
  have := hG.preservesColimitsOfShape
  rw [isOmegaCocontinuous_iff]
  refine ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
  exact isColimitProdOfProjections (Limits.isColimitOfPreserves F hc)
    (Limits.isColimitOfPreserves G hc)

/-- The product `F.prod G : A × C ⥤ B × D` of two $\omega$-cocontinuous functors is
$\omega$-cocontinuous. -/
theorem IsOmegaCocontinuous.prod {A : Type u₁} [Category.{v₁} A]
    {B : Type u₂} [Category.{v₂} B] {C : Type u₃} [Category.{v₃} C]
    {D : Type u₄} [Category.{v₄} D] {F : A ⥤ B} {G : C ⥤ D}
    (hF : IsOmegaCocontinuous F) (hG : IsOmegaCocontinuous G) :
    IsOmegaCocontinuous (F.prod G) := by
  have h1 := ((isOmegaCocontinuous_fst A C).comp hF).prod'
    ((isOmegaCocontinuous_snd A C).comp hG)
  exact h1.of_natIso (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp))

private noncomputable def piCoconeReplace {I : Type w} {C : I → Type u₁}
    [∀ i, Category.{v₁} (C i)] {K : ℕ ⥤ ∀ i, C i} (c : Limits.Cocone K) (i : I)
    (s : Limits.Cocone (K ⋙ Pi.eval C i)) : Limits.Cocone K := by
  classical
  let pt : ∀ j, C j := Function.update c.pt i s.pt
  refine
    { pt := pt
      ι :=
        { app := fun k j ↦
            if h : j = i then
              by
                subst h
                exact s.ι.app k ≫ eqToHom (Function.update_self j s.pt c.pt).symm
            else
              c.ι.app k j ≫ eqToHom (Function.update_of_ne h s.pt c.pt).symm
          naturality := fun {k₁ k₂} f ↦ by
            ext j
            by_cases h : j = i
            · subst h
              have hnat : K.map f j ≫ s.ι.app k₂ = s.ι.app k₁ :=
                (s.ι.naturality f).trans (Category.comp_id _)
              simp only [Functor.const_obj_obj, Pi.comp_apply, Functor.const_obj_map,
                dite_true]
              let e : s.pt ⟶ pt j := eqToHom (Function.update_self j s.pt c.pt).symm
              change K.map f j ≫ (s.ι.app k₂ ≫ e) = (s.ι.app k₁ ≫ e) ≫ 𝟙 (pt j)
              exact (Category.assoc _ _ _).symm.trans <|
                (congrArg (· ≫ e) hnat).trans (Category.comp_id _).symm
            · have hnat : K.map f j ≫ c.ι.app k₂ j = c.ι.app k₁ j :=
                (congrFun (c.ι.naturality f) j).trans (Category.comp_id _)
              simp only [Functor.const_obj_obj, Pi.comp_apply, Functor.const_obj_map, h,
                dite_false]
              let e : c.pt j ⟶ pt j := eqToHom (Function.update_of_ne h s.pt c.pt).symm
              change K.map f j ≫ (c.ι.app k₂ j ≫ e) = (c.ι.app k₁ j ≫ e) ≫ 𝟙 (pt j)
              exact (Category.assoc _ _ _).symm.trans <|
                (congrArg (· ≫ e) hnat).trans (Category.comp_id _).symm } }

/-- Each evaluation projection `Pi.eval C i : (∀ j, C j) ⥤ C i` out of an indexed product
category (including finite product categories `Fin n → C`) is $\omega$-cocontinuous. -/
theorem isOmegaCocontinuous_piEval {I : Type w} (C : I → Type u₁) [∀ i, Category.{v₁} (C i)]
    (i : I) : IsOmegaCocontinuous (Pi.eval C i) := by
  classical
  rw [isOmegaCocontinuous_iff]
  refine ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
  have hptEq : ∀ s : Limits.Cocone (K ⋙ Pi.eval C i),
      (piCoconeReplace c i s).pt i = s.pt := fun s ↦ by
    dsimp [piCoconeReplace]
    exact Function.update_self i s.pt c.pt
  have hptNe : ∀ (s : Limits.Cocone (K ⋙ Pi.eval C i)) {j : I}, j ≠ i →
      (piCoconeReplace c i s).pt j = c.pt j := fun s {j} h ↦ by
    dsimp [piCoconeReplace]
    exact Function.update_of_ne h s.pt c.pt
  refine
    { desc := fun s ↦ (hc.desc (piCoconeReplace c i s)) i ≫ eqToHom (hptEq s)
      fac := fun s k ↦ by
        have h := congrFun (hc.fac (piCoconeReplace c i s) k) i
        have hι : (piCoconeReplace c i s).ι.app k i = s.ι.app k ≫ eqToHom (hptEq s).symm := by
          dsimp [piCoconeReplace]
          simp only [dite_true]
          rfl
        have hfac : c.ι.app k i ≫ (hc.desc (piCoconeReplace c i s)) i =
            s.ι.app k ≫ eqToHom (hptEq s).symm :=
          h.trans hι
        have h' := congrArg (· ≫ eqToHom (hptEq s)) hfac
        exact (Category.assoc _ _ _).symm.trans <| h'.trans <|
          (Category.assoc _ _ _).trans <|
          (congrArg (s.ι.app k ≫ ·) (eqToHom_trans (hptEq s).symm (hptEq s))).trans
            (Category.comp_id _)
      uniq := fun s m hm ↦ by
        let s' := piCoconeReplace c i s
        let m' : c.pt ⟶ s'.pt := fun j ↦
          if h : j = i then
            by
              subst h
              exact m ≫ eqToHom (hptEq s).symm
          else
            eqToHom (hptNe s h).symm
        have huniq := hc.uniq s' m' fun k ↦ by
          ext j
          by_cases h : j = i
          · subst h
            have hmk : c.ι.app k j ≫ m = s.ι.app k := hm k
            simp only [s', m', piCoconeReplace, Pi.comp_apply, dite_true]
            exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ eqToHom (hptEq s).symm) hmk)
          · dsimp [s', m', piCoconeReplace]
            simp [h]
        have huniq_i : m ≫ eqToHom (hptEq s).symm = hc.desc s' i := by
          have h0 := congrFun huniq i
          simp only [m', dite_true] at h0
          exact h0
        have h' := congrArg (· ≫ eqToHom (hptEq s)) huniq_i
        exact (Category.comp_id m).symm.trans <|
          (congrArg (m ≫ ·) (eqToHom_trans (hptEq s).symm (hptEq s)).symm).trans <|
          (Category.assoc _ _ _).symm.trans h' }

/-- A tuple functor `Functor.pi' F : D ⥤ ∀ i, C i` into an indexed product category is
$\omega$-cocontinuous whenever every coordinate functor `F i : D ⥤ C i` is
$\omega$-cocontinuous. -/
theorem IsOmegaCocontinuous.pi' {I : Type w} {D : Type u₂} [Category.{v₂} D]
    {C : I → Type u₁} [∀ i, Category.{v₁} (C i)]
    (F : ∀ i, D ⥤ C i) (hF : ∀ i, IsOmegaCocontinuous (F i)) :
    IsOmegaCocontinuous (Functor.pi' F) := by
  rw [isOmegaCocontinuous_iff]
  refine ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
  have hcoord : ∀ i, Limits.IsColimit ((F i).mapCocone c) := fun i ↦ by
    have := (hF i).preservesColimitsOfShape
    exact Limits.isColimitOfPreserves (F i) hc
  refine
    { desc := fun s i ↦ (hcoord i).desc ((Pi.eval C i).mapCocone s)
      fac := fun s k ↦ by
        ext i
        exact (hcoord i).fac ((Pi.eval C i).mapCocone s) k
      uniq := fun s m hm ↦ by
        ext i
        exact (hcoord i).uniq ((Pi.eval C i).mapCocone s) (m i)
          (fun k ↦ congrFun (hm k) i) }

end OmegaCocontinuous

/-! ## Parameterised Initial Algebras -/

namespace Functor

/-- Pair the identity functor on `P` with a functor `F : P ⥤ C`, yielding `p ↦ (p, F.obj p)`. -/
@[expose]
def pairWith {P : Type u₁} [Category.{v₁} P] {C : Type u₂} [Category.{v₂} C]
    (F : P ⥤ C) : P ⥤ P × C :=
  (𝟭 P).prod' F

theorem pairWith_def {P : Type u₁} [Category.{v₁} P] {C : Type u₂} [Category.{v₂} C]
    (F : P ⥤ C) : F.pairWith = (𝟭 P).prod' F := by
  rfl

@[simp]
theorem pairWith_obj {P : Type u₁} [Category.{v₁} P] {C : Type u₂} [Category.{v₂} C]
    (F : P ⥤ C) (p : P) : F.pairWith.obj p = (p, F.obj p) := by
  rfl

@[simp]
theorem pairWith_map {P : Type u₁} [Category.{v₁} P] {C : Type u₂} [Category.{v₂} C]
    (F : P ⥤ C) {p q : P} (f : p ⟶ q) : F.pairWith.map f = (f ×ₘ F.map f) := by
  rfl

/-- If `F : P ⥤ C` is $\omega$-cocontinuous, then `F.pairWith : P ⥤ P × C` is
$\omega$-cocontinuous. -/
theorem isOmegaCocontinuous_pairWith {P : Type u₁} [Category.{v₁} P]
    {C : Type u₂} [Category.{v₂} C] {F : P ⥤ C} (hF : IsOmegaCocontinuous F) :
    IsOmegaCocontinuous F.pairWith :=
  (isOmegaCocontinuous_id P).prod' hF

end Functor

namespace Endofunctor

section ParameterisedInitialAlgebra

variable {P : Type u₁} [Category.{v₁} P] {C : Type u₂} [Category.{v₂} C]

/-- The fibre endofunctor `c ↦ T(p, c)` obtained by fixing a parameter `p : P` in a functor
`T : P × C ⥤ C`. -/
@[expose]
def paramEndofunctor (T : P × C ⥤ C) (p : P) : C ⥤ C :=
  (Functor.curryObj T).obj p

theorem paramEndofunctor_def (T : P × C ⥤ C) (p : P) :
    paramEndofunctor T p = (Functor.curryObj T).obj p := by
  rfl

@[simp]
theorem paramEndofunctor_obj (T : P × C ⥤ C) (p : P) (c : C) :
    (paramEndofunctor T p).obj c = T.obj (p, c) := by
  rfl

@[simp]
theorem paramEndofunctor_map (T : P × C ⥤ C) (p : P) {c₁ c₂ : C} (g : c₁ ⟶ c₂) :
    (paramEndofunctor T p).map g = T.map (𝟙 p ×ₘ g) := by
  rfl

/-- The natural transformation `paramEndofunctor T p ⟶ paramEndofunctor T q` induced by a
parameter morphism `f : p ⟶ q`. -/
@[expose]
def paramEndofunctorMap (T : P × C ⥤ C) {p q : P} (f : p ⟶ q) :
    paramEndofunctor T p ⟶ paramEndofunctor T q :=
  (Functor.curryObj T).map f

theorem paramEndofunctorMap_def (T : P × C ⥤ C) {p q : P} (f : p ⟶ q) :
    paramEndofunctorMap T f = (Functor.curryObj T).map f := by
  rfl

@[simp]
theorem paramEndofunctorMap_app (T : P × C ⥤ C) {p q : P} (f : p ⟶ q) (c : C) :
    (paramEndofunctorMap T f).app c = T.map (f ×ₘ 𝟙 c) := by
  rfl

/-- A *parameterised initial algebra* for a functor `T : P × C ⥤ C` (Fiore 1994, §6.1) consists
of a carrier functor `carrier : P ⥤ C` (denoted $T^\sharp$) and a natural structure morphism
`str : carrier.pairWith ⋙ T ⟶ carrier` such that at every parameter `p : P`, the component
`(carrier.obj p, str.app p)` is an initial algebra of the fibre endofunctor `T(p, -)`. -/
structure ParameterisedInitialAlgebra (T : P × C ⥤ C) where
  /-- The parameterised carrier functor $T^\sharp : P \to C$. -/
  carrier : P ⥤ C
  /-- The natural structure transformation $\iota^T : T(-, T^\sharp(-)) \Rightarrow T^\sharp$. -/
  str : carrier.pairWith ⋙ T ⟶ carrier
  /-- At every parameter `p`, the fibre `(carrier.obj p, str.app p)` is an initial
  `paramEndofunctor T p`-algebra. -/
  isInitial (p : P) :
    Limits.IsInitial (Algebra.mk (F := paramEndofunctor T p) (carrier.obj p) (str.app p))

namespace ParameterisedInitialAlgebra

variable {T : P × C ⥤ C}

/-- The fibre `paramEndofunctor T p`-algebra associated to a parameterised initial algebra at
parameter `p : P`. -/
@[expose]
def algebraAt (I : ParameterisedInitialAlgebra T) (p : P) : Algebra (paramEndofunctor T p) :=
  Algebra.mk (I.carrier.obj p) (I.str.app p)

theorem algebraAt_def (I : ParameterisedInitialAlgebra T) (p : P) :
    I.algebraAt p = Algebra.mk (I.carrier.obj p) (I.str.app p) := by
  rfl

@[simp]
theorem algebraAt_a (I : ParameterisedInitialAlgebra T) (p : P) :
    (I.algebraAt p).a = I.carrier.obj p := by
  rfl

@[simp]
theorem algebraAt_str (I : ParameterisedInitialAlgebra T) (p : P) :
    (I.algebraAt p).str = I.str.app p := by
  rfl

/-- The unique algebra homomorphism (catamorphism) from `I.algebraAt p` to any
`paramEndofunctor T p`-algebra `A`. -/
@[expose]
def fold (I : ParameterisedInitialAlgebra T) {p : P} (A : Algebra (paramEndofunctor T p)) :
    I.algebraAt p ⟶ A :=
  (I.isInitial p).to A

theorem fold_def (I : ParameterisedInitialAlgebra T) {p : P}
    (A : Algebra (paramEndofunctor T p)) :
    I.fold A = (I.isInitial p).to A := by
  rfl

/-- Uniqueness of morphisms out of `I.algebraAt p`. -/
theorem fold_unique (I : ParameterisedInitialAlgebra T) {p : P}
    (A : Algebra (paramEndofunctor T p)) (φ : I.algebraAt p ⟶ A) :
    φ = I.fold A :=
  (I.isInitial p).hom_ext φ (I.fold A)

/-- Commutation law for the catamorphism `I.fold A`. -/
@[reassoc]
theorem fold_comm (I : ParameterisedInitialAlgebra T) {p : P}
    (A : Algebra (paramEndofunctor T p)) :
    T.map (𝟙 p ×ₘ (I.fold A).f) ≫ A.str = I.str.app p ≫ (I.fold A).f :=
  (I.fold A).h

/-- By Lambek's lemma, every component `I.str.app p` of a parameterised initial algebra is an
isomorphism in `C`. -/
instance isIso_str_app (I : ParameterisedInitialAlgebra T) (p : P) :
    IsIso (I.str.app p) :=
  Algebra.Initial.str_isIso (I.isInitial p)

/-- Parameterised Lambek's lemma: the natural structure morphism `I.str` is a natural
isomorphism. -/
instance isIso_str (I : ParameterisedInitialAlgebra T) : IsIso I.str :=
  NatIso.isIso_of_isIso_app I.str

/-- The canonical natural isomorphism `I.carrier.pairWith ⋙ T ≅ I.carrier` provided by
parameterised Lambek's lemma. -/
@[expose]
noncomputable def strIso (I : ParameterisedInitialAlgebra T) :
    I.carrier.pairWith ⋙ T ≅ I.carrier :=
  asIso I.str

theorem strIso_def (I : ParameterisedInitialAlgebra T) :
    I.strIso = asIso I.str := by
  rfl

@[simp]
theorem strIso_hom (I : ParameterisedInitialAlgebra T) :
    I.strIso.hom = I.str := by
  rfl

theorem strIso_app_hom (I : ParameterisedInitialAlgebra T) (p : P) :
    (I.strIso.app p).hom = I.str.app p := by
  rfl

/-- The action of `I.carrier` on a parameter morphism `f : p ⟶ q` is uniquely determined as
the catamorphism into the pulled-back fibre algebra at `q`. -/
theorem carrier_map_eq_fold (I : ParameterisedInitialAlgebra T) {p q : P} (f : p ⟶ q) :
    I.carrier.map f =
      (I.fold ((Algebra.functorOfNatTrans (paramEndofunctorMap T f)).obj (I.algebraAt q))).f := by
  let ψ : I.algebraAt p ⟶
      (Algebra.functorOfNatTrans (paramEndofunctorMap T f)).obj (I.algebraAt q) :=
    { f := I.carrier.map f
      h := by
        change T.map (𝟙 p ×ₘ I.carrier.map f) ≫
            (T.map (f ×ₘ 𝟙 (I.carrier.obj q)) ≫ I.str.app q) =
          I.str.app p ≫ I.carrier.map f
        have hcomp : (𝟙 p ×ₘ I.carrier.map f) ≫ (f ×ₘ 𝟙 (I.carrier.obj q)) =
            (f ×ₘ I.carrier.map f) := by
          ext <;> simp
        have hnat : T.map (f ×ₘ I.carrier.map f) ≫ I.str.app q =
            I.str.app p ≫ I.carrier.map f := I.str.naturality f
        exact (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ I.str.app q) ((T.map_comp _ _).symm.trans (congrArg T.map hcomp))).trans
            hnat }
  exact congrArg Algebra.Hom.f (I.fold_unique _ ψ)

/-- Any two parameterised initial algebras for the same functor `T : P × C ⥤ C` have
canonically naturally isomorphic carrier functors. -/
@[expose]
def uniqueNatIso (I J : ParameterisedInitialAlgebra T) : I.carrier ≅ J.carrier :=
  NatIso.ofComponents
    (fun p ↦ (Algebra.forget (paramEndofunctor T p)).mapIso
      ((I.isInitial p).uniqueUpToIso (J.isInitial p)))
    (fun {p q} f ↦ by
      let B := (Algebra.functorOfNatTrans (paramEndofunctorMap T f)).obj (J.algebraAt q)
      let gq : I.algebraAt q ⟶ J.algebraAt q := (I.isInitial q).to (J.algebraAt q)
      let gp : I.algebraAt p ⟶ J.algebraAt p := (I.isInitial p).to (J.algebraAt p)
      let gqf : I.carrier.obj q ⟶ J.carrier.obj q := gq.f
      let gpf : I.carrier.obj p ⟶ J.carrier.obj p := gp.f
      let lhsHom : I.algebraAt p ⟶ B :=
        { f := I.carrier.map f ≫ gqf
          h := by
            have hstep :
                T.map (𝟙 p ×ₘ (I.carrier.map f ≫ gqf)) ≫
                  T.map (f ×ₘ 𝟙 (J.carrier.obj q)) =
                T.map (f ×ₘ I.carrier.map f) ≫ T.map (𝟙 q ×ₘ gqf) := by
              rw [← T.map_comp, ← T.map_comp]
              congr 1; ext
              · simp
              · simp
            have hq : T.map (𝟙 q ×ₘ gqf) ≫ J.str.app q = I.str.app q ≫ gqf := gq.h
            have hnat : T.map (f ×ₘ I.carrier.map f) ≫ I.str.app q =
                I.str.app p ≫ I.carrier.map f := I.str.naturality f
            change T.map (𝟙 p ×ₘ (I.carrier.map f ≫ gqf)) ≫
                (T.map (f ×ₘ 𝟙 (J.carrier.obj q)) ≫ J.str.app q) =
              I.str.app p ≫ (I.carrier.map f ≫ gqf)
            exact (Category.assoc _ _ _).symm.trans <|
              (congrArg (· ≫ J.str.app q) hstep).trans <|
              (Category.assoc _ _ _).trans <|
              (congrArg (T.map (f ×ₘ I.carrier.map f) ≫ ·) hq).trans <|
              (Category.assoc _ _ _).symm.trans <|
              (congrArg (· ≫ gqf) hnat).trans (Category.assoc _ _ _) }
      let rhsHom : I.algebraAt p ⟶ B :=
        { f := gpf ≫ J.carrier.map f
          h := by
            have hstep :
                T.map (𝟙 p ×ₘ (gpf ≫ J.carrier.map f)) ≫
                  T.map (f ×ₘ 𝟙 (J.carrier.obj q)) =
                T.map (𝟙 p ×ₘ gpf) ≫ T.map (f ×ₘ J.carrier.map f) := by
              rw [← T.map_comp, ← T.map_comp]
              congr 1; ext
              · simp
              · simp
            have hnat : T.map (f ×ₘ J.carrier.map f) ≫ J.str.app q =
                J.str.app p ≫ J.carrier.map f := J.str.naturality f
            have hp : T.map (𝟙 p ×ₘ gpf) ≫ J.str.app p = I.str.app p ≫ gpf := gp.h
            change T.map (𝟙 p ×ₘ (gpf ≫ J.carrier.map f)) ≫
                (T.map (f ×ₘ 𝟙 (J.carrier.obj q)) ≫ J.str.app q) =
              I.str.app p ≫ (gpf ≫ J.carrier.map f)
            exact (Category.assoc _ _ _).symm.trans <|
              (congrArg (· ≫ J.str.app q) hstep).trans <|
              (Category.assoc _ _ _).trans <|
              (congrArg (T.map (𝟙 p ×ₘ gpf) ≫ ·) hnat).trans <|
              (Category.assoc _ _ _).symm.trans <|
              (congrArg (· ≫ J.carrier.map f) hp).trans (Category.assoc _ _ _) }
      exact congrArg Algebra.Hom.f ((I.isInitial p).hom_ext lhsHom rhsHom))

theorem uniqueNatIso_hom_app (I J : ParameterisedInitialAlgebra T) (p : P) :
    (uniqueNatIso I J).hom.app p = (I.fold (J.algebraAt p)).f := by
  rfl

theorem uniqueNatIso_inv_app (I J : ParameterisedInitialAlgebra T) (p : P) :
    (uniqueNatIso I J).inv.app p = (J.fold (I.algebraAt p)).f := by
  rfl

/-- The canonical natural isomorphism `uniqueNatIso I J` commutes with the algebra structure
morphisms at every parameter `p : P`. -/
@[reassoc]
theorem uniqueNatIso_hom_str (I J : ParameterisedInitialAlgebra T) (p : P) :
    T.map (𝟙 p ×ₘ (uniqueNatIso I J).hom.app p) ≫ J.str.app p =
      I.str.app p ≫ (uniqueNatIso I J).hom.app p :=
  (I.fold (J.algebraAt p)).h

/-- Any natural transformation `α : I.carrier ⟶ J.carrier` commuting with the algebra
structure morphisms coincides with `(uniqueNatIso I J).hom`. -/
theorem uniqueNatTrans_eq (I J : ParameterisedInitialAlgebra T) (α : I.carrier ⟶ J.carrier)
    (hα : ∀ p : P, T.map (𝟙 p ×ₘ α.app p) ≫ J.str.app p = I.str.app p ≫ α.app p) :
    α = (uniqueNatIso I J).hom := by
  ext p
  let φ : I.algebraAt p ⟶ J.algebraAt p := { f := α.app p, h := hα p }
  exact congrArg Algebra.Hom.f (I.fold_unique (J.algebraAt p) φ)

/-- Pointwise existence of initial `T(p, -)`-algebras lifts canonically to a
parameterised initial algebra for `T : P × C ⥤ C` (Fiore 1994, Proposition 6.1.3). -/
@[expose]
noncomputable def ofPointwise (T : P × C ⥤ C)
    (A : ∀ p : P, Algebra (paramEndofunctor T p))
    (hInit : ∀ p : P, Limits.IsInitial (A p)) :
    ParameterisedInitialAlgebra T where
  carrier :=
    { obj := fun p ↦ (A p).a
      map := fun {p q} f ↦
        ((hInit p).to ((Algebra.functorOfNatTrans (paramEndofunctorMap T f)).obj (A q))).f
      map_id := fun p ↦ by
        let idAlg : A p ⟶ (Algebra.functorOfNatTrans (paramEndofunctorMap T (𝟙 p))).obj (A p) :=
          { f := 𝟙 (A p).a
            h := by
              have h1 : (𝟙 p ×ₘ 𝟙 (A p).a) ≫ (𝟙 p ×ₘ 𝟙 (A p).a) = 𝟙 (p, (A p).a) := by
                ext <;> simp
              have hcomp : T.map (𝟙 p ×ₘ 𝟙 (A p).a) ≫ T.map (𝟙 p ×ₘ 𝟙 (A p).a) =
                  𝟙 (T.obj (p, (A p).a)) :=
                (T.map_comp _ _).symm.trans <| (congrArg T.map h1).trans (T.map_id _)
              change T.map (𝟙 p ×ₘ 𝟙 (A p).a) ≫
                  (T.map (𝟙 p ×ₘ 𝟙 (A p).a) ≫ (A p).str) = (A p).str ≫ 𝟙 (A p).a
              exact (Category.assoc _ _ _).symm.trans <|
                (congrArg (· ≫ (A p).str) hcomp).trans <|
                (Category.id_comp _).trans (Category.comp_id _).symm }
        exact congrArg Algebra.Hom.f ((hInit p).hom_ext _ idAlg)
      map_comp := fun {p q r} f g ↦ by
        let mf : (A p).a ⟶ (A q).a :=
          ((hInit p).to ((Algebra.functorOfNatTrans (paramEndofunctorMap T f)).obj (A q))).f
        let mg : (A q).a ⟶ (A r).a :=
          ((hInit q).to ((Algebra.functorOfNatTrans (paramEndofunctorMap T g)).obj (A r))).f
        have hf' : T.map (𝟙 p ×ₘ mf) ≫ (T.map (f ×ₘ 𝟙 (A q).a) ≫ (A q).str) =
            (A p).str ≫ mf :=
          ((hInit p).to ((Algebra.functorOfNatTrans (paramEndofunctorMap T f)).obj (A q))).h
        have hg' : T.map (𝟙 q ×ₘ mg) ≫ (T.map (g ×ₘ 𝟙 (A r).a) ≫ (A r).str) =
            (A q).str ≫ mg :=
          ((hInit q).to ((Algebra.functorOfNatTrans (paramEndofunctorMap T g)).obj (A r))).h
        let compAlg : A p ⟶
            (Algebra.functorOfNatTrans (paramEndofunctorMap T (f ≫ g))).obj (A r) :=
          { f := mf ≫ mg
            h := by
              have hstep : T.map (𝟙 p ×ₘ (mf ≫ mg)) ≫ T.map ((f ≫ g) ×ₘ 𝟙 (A r).a) =
                  (T.map (𝟙 p ×ₘ mf) ≫ T.map (f ×ₘ 𝟙 (A q).a)) ≫
                    (T.map (𝟙 q ×ₘ mg) ≫ T.map (g ×ₘ 𝟙 (A r).a)) := by
                simp only [← T.map_comp]; congr 1; ext <;> simp
              change T.map (𝟙 p ×ₘ (mf ≫ mg)) ≫ (T.map ((f ≫ g) ×ₘ 𝟙 (A r).a) ≫ (A r).str) =
                (A p).str ≫ (mf ≫ mg)
              exact (Category.assoc _ _ _).symm.trans <|
                (congrArg (· ≫ (A r).str) hstep).trans <|
                (Category.assoc _ _ _).trans <|
                (congrArg ((T.map (𝟙 p ×ₘ mf) ≫ T.map (f ×ₘ 𝟙 (A q).a)) ≫ ·)
                  ((Category.assoc _ _ _).trans hg')).trans <|
                (Category.assoc _ _ _).symm.trans <|
                (congrArg (· ≫ mg) ((Category.assoc _ _ _).trans hf')).trans
                  (Category.assoc _ _ _) }
        exact congrArg Algebra.Hom.f ((hInit p).hom_ext _ compAlg) }
  str :=
    { app := fun p ↦ (A p).str
      naturality := fun {p q} f ↦ by
        let mf : (A p).a ⟶ (A q).a :=
          ((hInit p).to ((Algebra.functorOfNatTrans (paramEndofunctorMap T f)).obj (A q))).f
        have hcomp : (f ×ₘ mf) = (𝟙 p ×ₘ mf) ≫ (f ×ₘ 𝟙 (A q).a) := by
          ext <;> simp
        have hf' : T.map (𝟙 p ×ₘ mf) ≫ (T.map (f ×ₘ 𝟙 (A q).a) ≫ (A q).str) =
            (A p).str ≫ mf :=
          ((hInit p).to ((Algebra.functorOfNatTrans (paramEndofunctorMap T f)).obj (A q))).h
        change T.map (f ×ₘ mf) ≫ (A q).str = (A p).str ≫ mf
        exact (congrArg (· ≫ (A q).str) ((congrArg T.map hcomp).trans (T.map_comp _ _))).trans <|
          (Category.assoc _ _ _).trans hf' }
  isInitial := hInit

@[simp]
theorem ofPointwise_carrier_obj (T : P × C ⥤ C)
    (A : ∀ p : P, Algebra (paramEndofunctor T p))
    (hInit : ∀ p : P, Limits.IsInitial (A p)) (p : P) :
    (ofPointwise T A hInit).carrier.obj p = (A p).a := by
  rfl

@[simp]
theorem ofPointwise_algebraAt (T : P × C ⥤ C)
    (A : ∀ p : P, Algebra (paramEndofunctor T p))
    (hInit : ∀ p : P, Limits.IsInitial (A p)) (p : P) :
    (ofPointwise T A hInit).algebraAt p = A p := by
  rfl

/-- Canonical example: for any functor `F : P ⥤ C`, the parameterised functor
`(p, c) ↦ F(p)` (`CategoryTheory.Prod.fst P C ⋙ F`) admits a parameterised initial algebra
with carrier `F` and identity structure morphism. -/
@[expose]
def ofConstSecond (F : P ⥤ C) :
    ParameterisedInitialAlgebra (CategoryTheory.Prod.fst P C ⋙ F) where
  carrier := F
  str :=
    { app := fun p ↦ 𝟙 (F.obj p)
      naturality := fun {p q} f ↦ by
        have hgoal : F.map f ≫ 𝟙 (F.obj q) = 𝟙 (F.obj p) ≫ F.map f := by
          rw [Category.comp_id, Category.id_comp]
        exact hgoal }
  isInitial p :=
    Limits.IsInitial.ofUniqueHom
      (fun B ↦
        { f := B.str
          h := by
            have hid : F.map (𝟙 p) = 𝟙 (F.obj p) := F.map_id p
            change F.map (𝟙 p) ≫ B.str = 𝟙 (F.obj p) ≫ B.str
            exact congrArg (· ≫ B.str) hid })
      (fun B φ ↦ by
        ext
        have h : F.map (𝟙 p) ≫ B.str = 𝟙 (F.obj p) ≫ φ.f := φ.h
        have h1 : B.str = 𝟙 (F.obj p) ≫ φ.f :=
          (Category.id_comp B.str).symm.trans <|
            (congrArg (· ≫ B.str) (F.map_id p).symm).trans h
        exact (h1.trans (Category.id_comp φ.f)).symm)

@[simp]
theorem ofConstSecond_carrier (F : P ⥤ C) :
    (ofConstSecond F).carrier = F := by
  rfl

@[simp]
theorem ofConstSecond_str_app (F : P ⥤ C) (p : P) :
    (ofConstSecond F).str.app p = 𝟙 (F.obj p) := by
  rfl

/-- Non-vacuity witness: `ParameterisedInitialAlgebra` is inhabited for `Prod.fst C C ⋙ 𝟭 C`
on any category `C`. -/
theorem nonempty_ofConstSecond_id (C : Type u) [Category.{v} C] :
    Nonempty (ParameterisedInitialAlgebra (CategoryTheory.Prod.fst C C ⋙ 𝟭 C)) :=
  ⟨ofConstSecond (𝟭 C)⟩

end ParameterisedInitialAlgebra

end ParameterisedInitialAlgebra

end Endofunctor

/-! ## Order-Enriched Categories and Embedding-Projection Pairs -/

section OrderEnriched

/-- A category enriched over partially ordered sets (`Poset`): each hom-set carries a
`PartialOrder` for which composition is monotone in both arguments. -/
class OrderEnrichedCategory (C : Type u) [Category.{v} C] where
  /-- The partial order on each hom-set `X ⟶ Y`. -/
  homOrder (X Y : C) : PartialOrder (X ⟶ Y)
  /-- Postcomposition is monotone in the first argument (diagrammatic `≫`). -/
  comp_mono_left {X Y Z : C} {f₁ f₂ : X ⟶ Y} (g : Y ⟶ Z) :
    (homOrder X Y).le f₁ f₂ → (homOrder X Z).le (f₁ ≫ g) (f₂ ≫ g)
  /-- Precomposition is monotone in the second argument (diagrammatic `≫`). -/
  comp_mono_right {X Y Z : C} (f : X ⟶ Y) {g₁ g₂ : Y ⟶ Z} :
    (homOrder Y Z).le g₁ g₂ → (homOrder X Z).le (f ≫ g₁) (f ≫ g₂)

/-- The enrichment partial order relation `f ≤ g` on parallel morphisms `f g : X ⟶ Y` in an
order-enriched category `C`. -/
@[expose]
def HomLE {C : Type u} [Category.{v} C] [OrderEnrichedCategory C] {X Y : C}
    (f g : X ⟶ Y) : Prop :=
  (OrderEnrichedCategory.homOrder X Y).le f g

theorem homLE_def {C : Type u} [Category.{v} C] [OrderEnrichedCategory C] {X Y : C}
    (f g : X ⟶ Y) :
    HomLE f g = (OrderEnrichedCategory.homOrder X Y).le f g := by
  rfl

@[simp]
theorem homLE_refl {C : Type u} [Category.{v} C] [OrderEnrichedCategory C] {X Y : C}
    (f : X ⟶ Y) : HomLE f f :=
  (OrderEnrichedCategory.homOrder X Y).le_refl f

theorem homLE_trans {C : Type u} [Category.{v} C] [OrderEnrichedCategory C] {X Y : C}
    {f g h : X ⟶ Y} (h₁ : HomLE f g) (h₂ : HomLE g h) : HomLE f h :=
  (OrderEnrichedCategory.homOrder X Y).le_trans f g h h₁ h₂

theorem homLE_antisymm {C : Type u} [Category.{v} C] [OrderEnrichedCategory C] {X Y : C}
    {f g : X ⟶ Y} (h₁ : HomLE f g) (h₂ : HomLE g f) : f = g :=
  (OrderEnrichedCategory.homOrder X Y).le_antisymm f g h₁ h₂

theorem homLE_comp_left {C : Type u} [Category.{v} C] [OrderEnrichedCategory C]
    {X Y Z : C} {f₁ f₂ : X ⟶ Y} (g : Y ⟶ Z) (h : HomLE f₁ f₂) :
    HomLE (f₁ ≫ g) (f₂ ≫ g) :=
  OrderEnrichedCategory.comp_mono_left g h

theorem homLE_comp_right {C : Type u} [Category.{v} C] [OrderEnrichedCategory C]
    {X Y Z : C} (f : X ⟶ Y) {g₁ g₂ : Y ⟶ Z} (h : HomLE g₁ g₂) :
    HomLE (f ≫ g₁) (f ≫ g₂) :=
  OrderEnrichedCategory.comp_mono_right f h

theorem homLE_comp_mono {C : Type u} [Category.{v} C] [OrderEnrichedCategory C]
    {X Y Z : C} {f₁ f₂ : X ⟶ Y} {g₁ g₂ : Y ⟶ Z}
    (hf : HomLE f₁ f₂) (hg : HomLE g₁ g₂) :
    HomLE (f₁ ≫ g₁) (f₂ ≫ g₂) :=
  homLE_trans (homLE_comp_left g₁ hf) (homLE_comp_right f₂ hg)

/-- An *embedding-projection pair* (Smyth–Plotkin 1982) between objects `X` and `Y` of an
order-enriched category `C`.

In applicative composition order `∘`, an embedding-projection pair `(e, p)` satisfies
`p ∘ e = id_X` and `e ∘ p ≤ id_Y`. In Mathlib's diagrammatic composition order `≫`
(`f ≫ g` means "`f` followed by `g`"), these equations read:
- `emb ≫ proj = 𝟙 X`
- `HomLE (proj ≫ emb) (𝟙 Y)`. -/
structure EmbeddingPair {C : Type u} [Category.{v} C] [OrderEnrichedCategory C] (X Y : C) where
  /-- The embedding morphism `e : X ⟶ Y`. -/
  emb : X ⟶ Y
  /-- The adjoint projection morphism `p : Y ⟶ X`. -/
  proj : Y ⟶ X
  /-- Section-retraction law (`p ∘ e = id_X` in diagrammatic order). -/
  emb_comp_proj : emb ≫ proj = 𝟙 X
  /-- Deflation law (`e ∘ p ≤ id_Y` in diagrammatic order). -/
  proj_comp_emb : HomLE (proj ≫ emb) (𝟙 Y)

/-- A morphism `e : X ⟶ Y` in an order-enriched category is an *embedding* if there exists a
projection `p : Y ⟶ X` with `e ≫ p = 𝟙 X` and `HomLE (p ≫ e) (𝟙 Y)`. -/
@[expose]
def IsEmbedding {C : Type u} [Category.{v} C] [OrderEnrichedCategory C] {X Y : C}
    (e : X ⟶ Y) : Prop :=
  ∃ p : Y ⟶ X, e ≫ p = 𝟙 X ∧ HomLE (p ≫ e) (𝟙 Y)

theorem isEmbedding_def {C : Type u} [Category.{v} C] [OrderEnrichedCategory C] {X Y : C}
    (e : X ⟶ Y) :
    IsEmbedding e = (∃ p : Y ⟶ X, e ≫ p = 𝟙 X ∧ HomLE (p ≫ e) (𝟙 Y)) := by
  rfl

@[simp]
theorem isEmbedding_iff {C : Type u} [Category.{v} C] [OrderEnrichedCategory C] {X Y : C}
    (e : X ⟶ Y) :
    IsEmbedding e ↔ ∃ p : Y ⟶ X, e ≫ p = 𝟙 X ∧ HomLE (p ≫ e) (𝟙 Y) := by
  exact Iff.rfl

/-- A morphism `p : Y ⟶ X` in an order-enriched category is a *projection* if there exists an
embedding `e : X ⟶ Y` with `e ≫ p = 𝟙 X` and `HomLE (p ≫ e) (𝟙 Y)`. -/
@[expose]
def IsProjection {C : Type u} [Category.{v} C] [OrderEnrichedCategory C] {X Y : C}
    (p : Y ⟶ X) : Prop :=
  ∃ e : X ⟶ Y, e ≫ p = 𝟙 X ∧ HomLE (p ≫ e) (𝟙 Y)

theorem isProjection_def {C : Type u} [Category.{v} C] [OrderEnrichedCategory C] {X Y : C}
    (p : Y ⟶ X) :
    IsProjection p = (∃ e : X ⟶ Y, e ≫ p = 𝟙 X ∧ HomLE (p ≫ e) (𝟙 Y)) := by
  rfl

@[simp]
theorem isProjection_iff {C : Type u} [Category.{v} C] [OrderEnrichedCategory C] {X Y : C}
    (p : Y ⟶ X) :
    IsProjection p ↔ ∃ e : X ⟶ Y, e ≫ p = 𝟙 X ∧ HomLE (p ≫ e) (𝟙 Y) := by
  exact Iff.rfl

/-- Uniqueness of the adjoint projection of an embedding: if `p₁` and `p₂` both form an
embedding-projection pair with `e : X ⟶ Y`, then `p₁ = p₂`. -/
theorem projection_unique {C : Type u} [Category.{v} C] [OrderEnrichedCategory C] {X Y : C}
    {e : X ⟶ Y} {p₁ p₂ : Y ⟶ X}
    (h₁ : e ≫ p₁ = 𝟙 X) (h₁' : HomLE (p₁ ≫ e) (𝟙 Y))
    (h₂ : e ≫ p₂ = 𝟙 X) (h₂' : HomLE (p₂ ≫ e) (𝟙 Y)) :
    p₁ = p₂ := by
  have hle : ∀ {q₁ q₂ : Y ⟶ X},
      e ≫ q₂ = 𝟙 X → HomLE (q₁ ≫ e) (𝟙 Y) → HomLE q₁ q₂ := fun {q₁ q₂} hq₂ hq₁' ↦ by
    simpa [Category.assoc, hq₂] using homLE_comp_left q₂ hq₁'
  exact homLE_antisymm (hle h₂ h₁') (hle h₁ h₂')

/-- Dual uniqueness of the adjoint embedding of a projection: if `e₁` and `e₂` both form an
embedding-projection pair with `p : Y ⟶ X`, then `e₁ = e₂`. -/
theorem embedding_unique {C : Type u} [Category.{v} C] [OrderEnrichedCategory C] {X Y : C}
    {e₁ e₂ : X ⟶ Y} {p : Y ⟶ X}
    (h₁ : e₁ ≫ p = 𝟙 X) (h₁' : HomLE (p ≫ e₁) (𝟙 Y))
    (h₂ : e₂ ≫ p = 𝟙 X) (h₂' : HomLE (p ≫ e₂) (𝟙 Y)) :
    e₁ = e₂ := by
  have hle : ∀ {f₁ f₂ : X ⟶ Y},
      f₂ ≫ p = 𝟙 X → HomLE (p ≫ f₁) (𝟙 Y) → HomLE f₁ f₂ := fun {f₁ f₂} hf₂ hf₁' ↦ by
    simpa [← Category.assoc, hf₂] using homLE_comp_right f₂ hf₁'
  exact homLE_antisymm (hle h₂ h₁') (hle h₁ h₂')

namespace EmbeddingPair

variable {C : Type u} [Category.{v} C] [OrderEnrichedCategory C]

/-- Uniqueness of the projection component of an `EmbeddingPair`. -/
theorem projection_unique {X Y : C} (ep₁ ep₂ : EmbeddingPair X Y) (h : ep₁.emb = ep₂.emb) :
    ep₁.proj = ep₂.proj :=
  CategoryTheory.projection_unique ep₁.emb_comp_proj ep₁.proj_comp_emb
    (h ▸ ep₂.emb_comp_proj) (h ▸ ep₂.proj_comp_emb)

/-- Two embedding-projection pairs with the same embedding morphism are equal. -/
theorem ext_emb {X Y : C} {ep₁ ep₂ : EmbeddingPair X Y} (h : ep₁.emb = ep₂.emb) :
    ep₁ = ep₂ := by
  rcases ep₁ with ⟨e₁, p₁, h₁a, h₁b⟩
  rcases ep₂ with ⟨e₂, p₂, h₂a, h₂b⟩
  simp only at h
  subst h
  have hp : p₁ = p₂ := CategoryTheory.projection_unique h₁a h₁b h₂a h₂b
  subst hp
  rfl

/-- Two embedding-projection pairs with the same projection morphism are equal. -/
theorem ext_proj {X Y : C} {ep₁ ep₂ : EmbeddingPair X Y} (h : ep₁.proj = ep₂.proj) :
    ep₁ = ep₂ := by
  rcases ep₁ with ⟨e₁, p₁, h₁a, h₁b⟩
  rcases ep₂ with ⟨e₂, p₂, h₂a, h₂b⟩
  simp only at h
  subst h
  have he : e₁ = e₂ := CategoryTheory.embedding_unique h₁a h₁b h₂a h₂b
  subst he
  rfl

/-- The identity embedding-projection pair `(𝟙 X, 𝟙 X)`. -/
@[expose]
def id (X : C) : EmbeddingPair X X where
  emb := 𝟙 X
  proj := 𝟙 X
  emb_comp_proj := by simp
  proj_comp_emb := by simp

@[simp]
theorem id_emb (X : C) : (EmbeddingPair.id X).emb = 𝟙 X := by
  rfl

@[simp]
theorem id_proj (X : C) : (EmbeddingPair.id X).proj = 𝟙 X := by
  rfl

/-- Composition of embedding-projection pairs: embeddings compose covariantly
(`ep₁.emb ≫ ep₂.emb`) while projections compose contravariantly (`ep₂.proj ≫ ep₁.proj`). -/
@[expose]
def comp {X Y Z : C} (ep₁ : EmbeddingPair X Y) (ep₂ : EmbeddingPair Y Z) :
    EmbeddingPair X Z where
  emb := ep₁.emb ≫ ep₂.emb
  proj := ep₂.proj ≫ ep₁.proj
  emb_comp_proj := by
    rw [Category.assoc, ← Category.assoc ep₂.emb, ep₂.emb_comp_proj, Category.id_comp,
      ep₁.emb_comp_proj]
  proj_comp_emb := by
    have h1 := homLE_comp_right ep₂.proj (homLE_comp_left ep₂.emb ep₁.proj_comp_emb)
    have h2 : HomLE ((ep₂.proj ≫ ep₁.proj) ≫ (ep₁.emb ≫ ep₂.emb)) (ep₂.proj ≫ ep₂.emb) := by
      simpa [Category.assoc] using h1
    exact homLE_trans h2 ep₂.proj_comp_emb

@[simp]
theorem comp_emb {X Y Z : C} (ep₁ : EmbeddingPair X Y) (ep₂ : EmbeddingPair Y Z) :
    (ep₁.comp ep₂).emb = ep₁.emb ≫ ep₂.emb := by
  rfl

@[simp]
theorem comp_proj {X Y Z : C} (ep₁ : EmbeddingPair X Y) (ep₂ : EmbeddingPair Y Z) :
    (ep₁.comp ep₂).proj = ep₂.proj ≫ ep₁.proj := by
  rfl

/-- The embedding component of an `EmbeddingPair` satisfies `IsEmbedding`. -/
theorem isEmbedding {X Y : C} (ep : EmbeddingPair X Y) : IsEmbedding ep.emb :=
  ⟨ep.proj, ep.emb_comp_proj, ep.proj_comp_emb⟩

/-- The projection component of an `EmbeddingPair` satisfies `IsProjection`. -/
theorem isProjection {X Y : C} (ep : EmbeddingPair X Y) : IsProjection ep.proj :=
  ⟨ep.emb, ep.emb_comp_proj, ep.proj_comp_emb⟩

end EmbeddingPair

/-- Every identity morphism in an order-enriched category is an embedding. -/
theorem isEmbedding_id {C : Type u} [Category.{v} C] [OrderEnrichedCategory C] (X : C) :
    IsEmbedding (𝟙 X) :=
  (EmbeddingPair.id X).isEmbedding

/-- Embeddings in an order-enriched category are closed under composition. -/
theorem IsEmbedding.comp {C : Type u} [Category.{v} C] [OrderEnrichedCategory C]
    {X Y Z : C} {e₁ : X ⟶ Y} {e₂ : Y ⟶ Z}
    (h₁ : IsEmbedding e₁) (h₂ : IsEmbedding e₂) :
    IsEmbedding (e₁ ≫ e₂) := by
  rcases h₁ with ⟨p₁, h₁a, h₁b⟩
  rcases h₂ with ⟨p₂, h₂a, h₂b⟩
  exact (EmbeddingPair.comp ⟨e₁, p₁, h₁a, h₁b⟩ ⟨e₂, p₂, h₂a, h₂b⟩).isEmbedding

/-- Every isomorphism in an order-enriched category is an embedding (with projection `inv f`). -/
theorem isEmbedding_of_isIso {C : Type u} [Category.{v} C] [OrderEnrichedCategory C]
    {X Y : C} (f : X ⟶ Y) [IsIso f] :
    IsEmbedding f :=
  ⟨inv f, by simp, by simp⟩

/-- Every embedding in an order-enriched category is a monomorphism. -/
theorem IsEmbedding.mono {C : Type u} [Category.{v} C] [OrderEnrichedCategory C]
    {X Y : C} {e : X ⟶ Y} (he : IsEmbedding e) : Mono e := by
  rcases he with ⟨p, hp, _⟩
  refine ⟨fun {Z} g₁ g₂ h ↦ ?_⟩
  have := congrArg (· ≫ p) h
  simpa [Category.assoc, hp] using this

/-- The morphism property cutting out embeddings in an order-enriched category `C`. -/
@[expose]
def embeddingMorphismProperty (C : Type u) [Category.{v} C] [OrderEnrichedCategory C] :
    MorphismProperty C :=
  fun _ _ f ↦ IsEmbedding f

theorem embeddingMorphismProperty_def (C : Type u) [Category.{v} C] [OrderEnrichedCategory C] :
    embeddingMorphismProperty C = fun _ _ f ↦ IsEmbedding f := by
  rfl

@[simp]
theorem embeddingMorphismProperty_apply (C : Type u) [Category.{v} C] [OrderEnrichedCategory C]
    {X Y : C} (f : X ⟶ Y) :
    embeddingMorphismProperty C f ↔ IsEmbedding f := by
  exact Iff.rfl

instance instIsMultiplicativeEmbeddingMorphismProperty
    (C : Type u) [Category.{v} C] [OrderEnrichedCategory C] :
    (embeddingMorphismProperty C).IsMultiplicative where
  id_mem X := isEmbedding_id X
  comp_mem _ _ hf hg := hf.comp hg

/-- The wide subcategory `C^e` of an order-enriched category `C` whose morphisms are
embeddings. -/
abbrev EmbeddingSubcat (C : Type u) [Category.{v} C] [OrderEnrichedCategory C] :=
  WideSubcategory (embeddingMorphismProperty C)

/-- The faithful forgetful functor from the wide subcategory of embeddings `EmbeddingSubcat C`
back into `C`. -/
abbrev embeddingSubcatInclusion (C : Type u) [Category.{v} C] [OrderEnrichedCategory C] :
    EmbeddingSubcat C ⥤ C :=
  wideSubcategoryInclusion (embeddingMorphismProperty C)

namespace EmbeddingSubcat

variable {C : Type u} [Category.{v} C] [OrderEnrichedCategory C]

/-- Promote an `EmbeddingPair X Y` to a morphism `⟨X⟩ ⟶ ⟨Y⟩` in `EmbeddingSubcat C`. -/
@[expose]
def homMk {X Y : C} (ep : EmbeddingPair X Y) :
    (⟨X⟩ : EmbeddingSubcat C) ⟶ ⟨Y⟩ :=
  ⟨ep.emb, ep.isEmbedding⟩

@[simp]
theorem homMk_hom {X Y : C} (ep : EmbeddingPair X Y) :
    (homMk ep).hom = ep.emb := by
  rfl

/-- Extract the uniquely determined `EmbeddingPair` underlying a morphism in
`EmbeddingSubcat C`. -/
@[expose]
noncomputable def toEmbeddingPair {X Y : EmbeddingSubcat C} (f : X ⟶ Y) :
    EmbeddingPair X.obj Y.obj :=
  ⟨f.hom, Classical.choose f.property,
    (Classical.choose_spec f.property).1, (Classical.choose_spec f.property).2⟩

@[simp]
theorem toEmbeddingPair_emb {X Y : EmbeddingSubcat C} (f : X ⟶ Y) :
    (toEmbeddingPair f).emb = f.hom := by
  rfl

end EmbeddingSubcat

/-! ## Canonical Order Enrichment on `Order.DcpoCat` -/

/-- `Order.DcpoCat` is canonically order-enriched by the pointwise partial order on
Scott-continuous maps. -/
instance instOrderEnrichedCategoryDcpoCat : OrderEnrichedCategory Order.DcpoCat.{u} where
  homOrder P Q :=
    { le := fun f g ↦ ∀ x : P, f x ≤ g x
      le_refl := fun _ _ ↦ le_rfl
      le_trans := fun _ _ _ h₁ h₂ x ↦ le_trans (h₁ x) (h₂ x)
      le_antisymm := fun _ _ h₁ h₂ ↦ Order.DcpoCat.hom_ext fun x ↦ le_antisymm (h₁ x) (h₂ x) }
  comp_mono_left := fun g h x ↦ g.hom.monotone (h x)
  comp_mono_right := fun f _ _ h x ↦ h (f x)

@[simp]
theorem dcpoCat_homLE_iff {P Q : Order.DcpoCat.{u}} (f g : P ⟶ Q) :
    HomLE f g ↔ ∀ x : P, f x ≤ g x := by
  exact Iff.rfl

/-- Bundle any complete lattice `α` as an object of `Order.DcpoCat`. -/
@[expose]
noncomputable def dcpoCatOfCompleteLattice (α : Type u) [CompleteLattice α] :
    Order.DcpoCat.{u} :=
  Order.DcpoCat.of α (directedComplete := ⟨fun D _ _ ↦ ⟨sSup D, isLUB_sSup D⟩⟩)

/-- Every constant map between preorders is Scott-continuous. -/
private theorem scottContinuous_const {α β : Type*} [Preorder α] [Preorder β] (b : β) :
    ScottContinuous (fun _ : α ↦ b) := by
  intro D hDne _ _ _
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rcases hy with ⟨_, _, rfl⟩
    exact le_rfl
  · rcases hDne with ⟨a, ha⟩
    exact hy ⟨a, ha, rfl⟩

/-- Concrete strict (non-isomorphism) embedding-projection pair in `Order.DcpoCat.{0}`:
embedding `PUnit` at `false : Bool` with the unique constant projection `Bool → PUnit`. -/
@[expose]
noncomputable def dcpoCatPUnitBoolEmbeddingPair :
    EmbeddingPair (dcpoCatOfCompleteLattice PUnit) (dcpoCatOfCompleteLattice Bool) where
  emb := Order.DcpoCat.ofHom ⟨fun _ ↦ false, by exact scottContinuous_const false⟩
  proj := Order.DcpoCat.ofHom ⟨fun _ ↦ PUnit.unit, by exact scottContinuous_const PUnit.unit⟩
  emb_comp_proj := Order.DcpoCat.hom_ext fun _ ↦ rfl
  proj_comp_emb := by
    rw [dcpoCat_homLE_iff]
    intro b
    exact Bool.false_le b

/-- The embedding-projection pair `dcpoCatPUnitBoolEmbeddingPair` is strict: `proj ≫ emb ≠ 𝟙`. -/
theorem dcpoCatPUnitBoolEmbeddingPair_proj_comp_emb_ne_id :
    dcpoCatPUnitBoolEmbeddingPair.proj ≫ dcpoCatPUnitBoolEmbeddingPair.emb ≠
      𝟙 (dcpoCatOfCompleteLattice Bool) := by
  intro h
  have htrue := congrArg (fun f :
      dcpoCatOfCompleteLattice Bool ⟶ dcpoCatOfCompleteLattice Bool ↦ f true) h
  change false = true at htrue
  exact Bool.false_ne_true htrue

end OrderEnriched

end CategoryTheory
