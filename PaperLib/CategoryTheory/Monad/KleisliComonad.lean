module

public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Monad.Algebra
public import Mathlib.CategoryTheory.Monad.Basic
public import Mathlib.CategoryTheory.Monad.Kleisli
public import Mathlib.CategoryTheory.Monad.Products

import PaperLib.CategoryTheory.Monad.Kleisli

/-!
# Kleisli Presentation of Comonads and Comonadic Equivalence Relations

This module develops the extension-form (co-Kleisli triple) presentation of comonads on an
arbitrary category `C`, establishes its strict equivalence with `CategoryTheory.Comonad C`,
and studies the two canonical comonadic equivalence relations on objects of `C`: mutual
co-Kleisli morphism existence (`Comonad.HomEquiv`) and co-Kleisli isomorphism
(`Comonad.CokleisliIso`).

All results are proved under standard Lean axioms.

## Main declarations

- `CategoryTheory.KleisliComonad`: extension-form presentation `(obj, counit, coext)` of a comonad
  on `C`, together with `KleisliComonad.ext` and `KleisliComonad.id`.
- `CategoryTheory.KleisliComonad.toComonad`, `CategoryTheory.Comonad.toKleisliComonad`,
  `CategoryTheory.KleisliComonad.toComonad_toKleisliComonad`,
  `CategoryTheory.Comonad.toKleisliComonad_toComonad`,
  `CategoryTheory.KleisliComonad.equivComonad`: strict bijection between extension-form comonads
  and endofunctor-form comonads.
- `CategoryTheory.Comonad.HomEquiv`, `CategoryTheory.Comonad.homEquiv_equivalence`,
  `CategoryTheory.Comonad.homEquiv_iff_cokleisli`, `CategoryTheory.Comonad.homEquiv_iff_cofree`:
  the mutual co-Kleisli reachability equivalence relation and its characterization via cofree
  coalgebras.
- `CategoryTheory.Comonad.CokleisliIso`, `CategoryTheory.Comonad.cokleisliIso_equivalence`,
  `CategoryTheory.Comonad.CokleisliIso.homEquiv`,
  `CategoryTheory.Comonad.cokleisliIso_iff_exists_coext_inv`,
  `CategoryTheory.Comonad.cokleisliIso_iff_cofree`,
  `CategoryTheory.Comonad.cokleisliIso_of_iso`: the co-Kleisli isomorphism equivalence relation
  and its characterization via cofree coalgebras.
- `CategoryTheory.Comonad.prodComonad_bool_homEquiv_punit_bool`,
  `CategoryTheory.Comonad.prodComonad_bool_not_cokleisliIso_punit_bool`,
  `CategoryTheory.Comonad.exists_homEquiv_not_cokleisliIso`,
  `CategoryTheory.Comonad.prodComonad_bool_toKleisliComonad_ne_id`: non-degenerate witnesses on
  `Type 0` separating `Comonad.HomEquiv` from `Comonad.CokleisliIso`.
-/

@[expose] public section

namespace CategoryTheory

universe v u

/-- A comonad on `C` in Kleisli (coextension) form: an object map `obj : C → C`, a family of
counit morphisms `counit A : obj A ⟶ A`, and a coextension operator
`coext : (obj A ⟶ B) → (obj A ⟶ obj B)` satisfying the three co-Kleisli triple identities. -/
structure KleisliComonad (C : Type u) [Category.{v} C] where
  /-- Action of the underlying comonad on objects of `C`. -/
  obj : C → C
  /-- Counit component at each object `A : C`. -/
  counit (A : C) : obj A ⟶ A
  /-- Coextension lifting a morphism `obj A ⟶ B` to `obj A ⟶ obj B`. -/
  coext {A B : C} : (obj A ⟶ B) → (obj A ⟶ obj B)
  /-- Coextending the counit yields the identity morphism on `obj A`. -/
  coext_counit (A : C) : coext (counit A) = 𝟙 (obj A)
  /-- Postcomposing a coextension with the counit recovers the original morphism. -/
  coext_comp_counit {A B : C} (f : obj A ⟶ B) : coext f ≫ counit B = f
  /-- Coextension distributes over co-Kleisli composition. -/
  coext_comp {A B D : C} (f : obj A ⟶ B) (g : obj B ⟶ D) :
    coext (coext f ≫ g) = coext f ≫ coext g

attribute [simp, grind =] KleisliComonad.coext_counit
attribute [reassoc (attr := simp), grind =] KleisliComonad.coext_comp_counit
attribute [simp, grind =] KleisliComonad.coext_comp

namespace KleisliComonad

variable {C : Type u} [Category.{v} C]

/-- Extensionality for `KleisliComonad C`: two Kleisli comonads with the same object action,
compatible counits, and compatible coextension operators are equal. -/
@[ext (iff := false)]
theorem ext {K₁ K₂ : KleisliComonad C} (hobj : K₁.obj = K₂.obj)
    (hcounit : ∀ A : C, eqToHom (congrFun hobj A).symm ≫ K₁.counit A = K₂.counit A)
    (hcoext : ∀ {A B : C} (f : K₁.obj A ⟶ B),
      eqToHom (congrFun hobj A).symm ≫ K₁.coext f ≫ eqToHom (congrFun hobj B) =
        K₂.coext (eqToHom (congrFun hobj A).symm ≫ f)) : K₁ = K₂ := by
  cases K₁ with
  | mk obj₁ counit₁ coext₁ hc₁ hcc₁ hcomp₁ =>
    cases K₂ with
    | mk obj₂ counit₂ coext₂ hc₂ hcc₂ hcomp₂ =>
      dsimp at hobj
      subst hobj
      have hε : counit₁ = counit₂ := by
        funext A
        simpa using hcounit A
      have hκ : @coext₁ = @coext₂ := by
        funext A B f
        simpa using hcoext f
      subst hε
      subst hκ
      rfl

/-- The identity Kleisli comonad on `C`. -/
def id (C : Type u) [Category.{v} C] : KleisliComonad C where
  obj A := A
  counit A := 𝟙 A
  coext f := f
  coext_counit _ := rfl
  coext_comp_counit _ := Category.comp_id _
  coext_comp _ _ := rfl

/-- Object action of `KleisliComonad.id C`. -/
@[simp, grind =]
lemma id_obj (A : C) : (KleisliComonad.id C).obj A = A := rfl

/-- Counit component of `KleisliComonad.id C`. -/
@[simp, grind =]
lemma id_counit (A : C) : (KleisliComonad.id C).counit A = 𝟙 A := rfl

/-- Coextension action of `KleisliComonad.id C`. -/
@[simp, grind =]
lemma id_coext {A B : C} (f : A ⟶ B) : (KleisliComonad.id C).coext f = f := rfl

instance : Inhabited (KleisliComonad C) := ⟨KleisliComonad.id C⟩

/-- The endofunctor-form `Comonad C` associated to a `KleisliComonad C`. -/
def toComonad (K : KleisliComonad C) : Comonad C where
  obj := K.obj
  map {A _} f := K.coext (K.counit A ≫ f)
  map_id A := by rw [Category.comp_id, K.coext_counit]
  map_comp f g := by rw [← K.coext_comp, ← Category.assoc, K.coext_comp_counit_assoc]
  ε :=
    { app := K.counit
      naturality := fun _ _ f ↦ K.coext_comp_counit (K.counit _ ≫ f) }
  δ :=
    { app := fun A ↦ K.coext (𝟙 (K.obj A))
      naturality := fun _ _ f ↦ by
        dsimp
        rw [← K.coext_comp, ← K.coext_comp, Category.comp_id, ← Category.assoc,
          K.coext_comp_counit, Category.id_comp] }
  coassoc A := by
    dsimp
    rw [← K.coext_comp, ← K.coext_comp, Category.comp_id, ← Category.assoc,
      K.coext_comp_counit, Category.id_comp]
  left_counit A := K.coext_comp_counit (𝟙 (K.obj A))
  right_counit A := by
    dsimp
    rw [← K.coext_comp, ← Category.assoc, K.coext_comp_counit, Category.id_comp, K.coext_counit]

/-- Explicit formula for `KleisliComonad.toComonad`. -/
theorem toComonad_def (K : KleisliComonad C) :
    K.toComonad =
      { obj := K.obj
        map := fun {A _} f ↦ K.coext (K.counit A ≫ f)
        map_id := K.toComonad.map_id
        map_comp := K.toComonad.map_comp
        ε := K.toComonad.ε
        δ := K.toComonad.δ
        coassoc := K.toComonad.coassoc
        left_counit := K.toComonad.left_counit
        right_counit := K.toComonad.right_counit } := rfl

/-- Object action of `K.toComonad`. -/
@[simp, grind =]
lemma toComonad_obj (K : KleisliComonad C) (A : C) : K.toComonad.obj A = K.obj A := rfl

/-- Morphism action of `K.toComonad`. -/
@[simp, grind =]
lemma toComonad_map (K : KleisliComonad C) {A B : C} (f : A ⟶ B) :
    K.toComonad.map f = K.coext (K.counit A ≫ f) := rfl

/-- Counit component of `K.toComonad`. -/
@[simp, grind =]
lemma toComonad_ε_app (K : KleisliComonad C) (A : C) : K.toComonad.ε.app A = K.counit A := rfl

/-- Comultiplication component of `K.toComonad`. -/
@[simp, grind =]
lemma toComonad_δ_app (K : KleisliComonad C) (A : C) :
    K.toComonad.δ.app A = K.coext (𝟙 (K.obj A)) := rfl

/-- Recovering `K.coext` from the comultiplication and functor action of `K.toComonad`. -/
theorem toComonad_coext_eq (K : KleisliComonad C) {A B : C} (f : K.obj A ⟶ B) :
    K.coext f = K.toComonad.δ.app A ≫ K.toComonad.map f := by
  change K.coext f = K.coext (𝟙 (K.obj A)) ≫ K.coext (K.counit (K.obj A) ≫ f)
  rw [← K.coext_comp, ← Category.assoc, K.coext_comp_counit, Category.id_comp]

end KleisliComonad

namespace Comonad

variable {C : Type u} [Category.{v} C]

/-- The Kleisli (coextension-form) comonad associated to `G : Comonad C`. -/
def toKleisliComonad (G : Comonad C) : KleisliComonad C where
  obj := G.obj
  counit := G.ε.app
  coext {A _} f := G.δ.app A ≫ G.map f
  coext_counit A := G.right_counit A
  coext_comp_counit {_ _} f := by
    rw [Category.assoc, G.counit_naturality, G.left_counit_assoc]
  coext_comp f g := by
    rw [Category.assoc, G.map_comp, G.map_comp, ← Category.assoc, G.coassoc,
      Category.assoc, Category.assoc, ← G.delta_naturality_assoc]

/-- Explicit formula for `Comonad.toKleisliComonad`. -/
theorem toKleisliComonad_def (G : Comonad C) :
    G.toKleisliComonad =
      { obj := G.obj
        counit := G.ε.app
        coext := fun {A _} f ↦ G.δ.app A ≫ G.map f
        coext_counit := G.toKleisliComonad.coext_counit
        coext_comp_counit := G.toKleisliComonad.coext_comp_counit
        coext_comp := G.toKleisliComonad.coext_comp } := rfl

/-- Object action of `G.toKleisliComonad`. -/
@[simp, grind =]
lemma toKleisliComonad_obj (G : Comonad C) (A : C) : G.toKleisliComonad.obj A = G.obj A := rfl

/-- Counit component of `G.toKleisliComonad`. -/
@[simp, grind =]
lemma toKleisliComonad_counit (G : Comonad C) (A : C) :
    G.toKleisliComonad.counit A = G.ε.app A := rfl

/-- Coextension action of `G.toKleisliComonad`. -/
@[simp, grind =]
lemma toKleisliComonad_coext (G : Comonad C) {A B : C} (f : G.obj A ⟶ B) :
    G.toKleisliComonad.coext f = G.δ.app A ≫ G.map f := rfl

end Comonad

namespace KleisliComonad

variable {C : Type u} [Category.{v} C]

/-- Round-trip identity: converting a `KleisliComonad C` to `Comonad C` and back recovers it
strictly. -/
@[simp, grind =]
theorem toComonad_toKleisliComonad (K : KleisliComonad C) :
    K.toComonad.toKleisliComonad = K := by
  refine KleisliComonad.ext rfl (fun A ↦ ?_) (fun {A B} f ↦ ?_)
  · exact Category.id_comp (K.counit A)
  · refine (Category.id_comp _).trans ?_
    refine (Category.comp_id _).trans ?_
    exact (K.toComonad_coext_eq f).symm.trans (congrArg K.coext (Category.id_comp f).symm)

end KleisliComonad

namespace Comonad

variable {C : Type u} [Category.{v} C]

private lemma comonad_eq_of_eq {G₁ G₂ : Comonad C}
    (hF : G₁.toFunctor = G₂.toFunctor)
    (hε : ∀ A : C,
      eqToHom (congrArg (fun F : C ⥤ C ↦ F.obj A) hF).symm ≫ G₁.ε.app A = G₂.ε.app A)
    (hδ : ∀ A : C,
      eqToHom (congrArg (fun F : C ⥤ C ↦ F.obj A) hF).symm ≫ G₁.δ.app A ≫
        eqToHom (congrArg (fun F : C ⥤ C ↦ F.obj (F.obj A)) hF) = G₂.δ.app A) :
    G₁ = G₂ := by
  cases G₁ with
  | mk F₁ ε₁ δ₁ _ _ _ =>
    cases G₂ with
    | mk F₂ ε₂ δ₂ _ _ _ =>
      dsimp at hF
      subst hF
      have hε' : ε₁ = ε₂ := NatTrans.ext (funext fun A ↦ by simpa using hε A)
      have hδ' : δ₁ = δ₂ := NatTrans.ext (funext fun A ↦ by simpa using hδ A)
      subst hε'
      subst hδ'
      rfl

/-- Round-trip identity: converting a `Comonad C` to `KleisliComonad C` and back recovers it
strictly. -/
@[simp, grind =]
theorem toKleisliComonad_toComonad (G : Comonad C) :
    G.toKleisliComonad.toComonad = G := by
  have hF : G.toKleisliComonad.toComonad.toFunctor = G.toFunctor :=
    Functor.ext (fun _ ↦ rfl) fun A B f ↦ by
      change G.δ.app A ≫ G.map (G.ε.app A ≫ f) = 𝟙 (G.obj A) ≫ G.map f ≫ 𝟙 (G.obj B)
      rw [Category.id_comp, Category.comp_id, G.map_comp, ← Category.assoc, G.right_counit,
        Category.id_comp]
  refine comonad_eq_of_eq hF (fun A ↦ ?_) (fun A ↦ ?_)
  · exact Category.id_comp (G.ε.app A)
  · refine (Category.id_comp _).trans ?_
    refine (Category.comp_id _).trans ?_
    exact (congrArg (G.δ.app A ≫ ·) (G.map_id (G.obj A))).trans (Category.comp_id (G.δ.app A))

end Comonad

namespace KleisliComonad

/-- Strict equivalence between Kleisli (coextension-form) comonads and endofunctor-form comonads
on `C`. -/
def equivComonad (C : Type u) [Category.{v} C] : KleisliComonad C ≃ Comonad C where
  toFun := KleisliComonad.toComonad
  invFun := Comonad.toKleisliComonad
  left_inv := KleisliComonad.toComonad_toKleisliComonad
  right_inv := Comonad.toKleisliComonad_toComonad

/-- Forward evaluation of `KleisliComonad.equivComonad C`. -/
@[simp, grind =]
lemma equivComonad_apply {C : Type u} [Category.{v} C] (K : KleisliComonad C) :
    equivComonad C K = K.toComonad := rfl

/-- Inverse evaluation of `KleisliComonad.equivComonad C`. -/
@[simp, grind =]
lemma equivComonad_symm_apply {C : Type u} [Category.{v} C] (G : Comonad C) :
    (equivComonad C).symm G = G.toKleisliComonad := rfl

end KleisliComonad

namespace Comonad

section ObjectEquivalence

variable {C : Type u} [Category.{v} C]

/-- Two objects `A, B : C` are `G`-hom-equivalent if there exist morphisms `G.obj A ⟶ B` and
`G.obj B ⟶ A` in `C`, i.e., co-Kleisli morphisms in both directions. -/
def HomEquiv (G : Comonad C) (A B : C) : Prop :=
  Nonempty (G.obj A ⟶ B) ∧ Nonempty (G.obj B ⟶ A)

/-- Explicit characterization of `Comonad.HomEquiv`. -/
theorem homEquiv_def (G : Comonad C) :
    G.HomEquiv = fun A B ↦ Nonempty (G.obj A ⟶ B) ∧ Nonempty (G.obj B ⟶ A) := rfl

/-- Unfolding `Comonad.HomEquiv` at objects `A` and `B`. -/
@[simp, grind =]
theorem homEquiv_iff (G : Comonad C) (A B : C) :
    G.HomEquiv A B ↔ Nonempty (G.obj A ⟶ B) ∧ Nonempty (G.obj B ⟶ A) := Iff.rfl

/-- `Comonad.HomEquiv` is reflexive, witnessed by the counit `G.ε.app A`. -/
theorem HomEquiv.refl (G : Comonad C) (A : C) : G.HomEquiv A A :=
  ⟨⟨G.ε.app A⟩, ⟨G.ε.app A⟩⟩

/-- `Comonad.HomEquiv` is symmetric. -/
theorem HomEquiv.symm {G : Comonad C} {A B : C} (h : G.HomEquiv A B) : G.HomEquiv B A :=
  ⟨h.2, h.1⟩

/-- `Comonad.HomEquiv` is transitive, via co-Kleisli composition `G.δ.app _ ≫ G.map f ≫ g`. -/
theorem HomEquiv.trans {G : Comonad C} {A B D : C}
    (h₁ : G.HomEquiv A B) (h₂ : G.HomEquiv B D) : G.HomEquiv A D := by
  rcases h₁ with ⟨⟨f₁⟩, ⟨g₁⟩⟩
  rcases h₂ with ⟨⟨f₂⟩, ⟨g₂⟩⟩
  exact ⟨⟨G.δ.app A ≫ G.map f₁ ≫ f₂⟩, ⟨G.δ.app D ≫ G.map g₂ ≫ g₁⟩⟩

/-- `Comonad.HomEquiv G` is an equivalence relation on the objects of `C`. -/
theorem homEquiv_equivalence (G : Comonad C) : _root_.Equivalence G.HomEquiv where
  refl := HomEquiv.refl G
  symm := HomEquiv.symm
  trans := HomEquiv.trans

/-- `G.HomEquiv A B` holds if and only if there exist morphisms between `Cokleisli.mk G A` and
`Cokleisli.mk G B` in both directions. -/
theorem homEquiv_iff_cokleisli (G : Comonad C) (A B : C) :
    G.HomEquiv A B ↔
      Nonempty (Cokleisli.mk G A ⟶ Cokleisli.mk G B) ∧
        Nonempty (Cokleisli.mk G B ⟶ Cokleisli.mk G A) :=
  ⟨fun ⟨⟨f⟩, ⟨g⟩⟩ ↦ ⟨⟨⟨f⟩⟩, ⟨⟨g⟩⟩⟩, fun ⟨⟨f⟩, ⟨g⟩⟩ ↦ ⟨⟨f.of⟩, ⟨g.of⟩⟩⟩

/-- `G.HomEquiv A B` holds if and only if the cofree `G`-coalgebras `G.cofree.obj A` and
`G.cofree.obj B` admit coalgebra homomorphisms in both directions. -/
theorem homEquiv_iff_cofree (G : Comonad C) (A B : C) :
    G.HomEquiv A B ↔
      Nonempty (G.cofree.obj A ⟶ G.cofree.obj B) ∧
        Nonempty (G.cofree.obj B ⟶ G.cofree.obj A) := by
  have eAB : (G.obj A ⟶ B) ≃ (G.cofree.obj A ⟶ G.cofree.obj B) :=
    G.adj.homEquiv (G.cofree.obj A) B
  have eBA : (G.obj B ⟶ A) ≃ (G.cofree.obj B ⟶ G.cofree.obj A) :=
    G.adj.homEquiv (G.cofree.obj B) A
  exact and_congr eAB.nonempty_congr eBA.nonempty_congr

/-- Two objects `A, B : C` are `G`-co-Kleisli isomorphic if `Cokleisli.mk G A` and
`Cokleisli.mk G B` are isomorphic in `Cokleisli G`. -/
def CokleisliIso (G : Comonad C) (A B : C) : Prop :=
  Nonempty (Cokleisli.mk G A ≅ Cokleisli.mk G B)

/-- Explicit characterization of `Comonad.CokleisliIso`. -/
theorem cokleisliIso_def (G : Comonad C) :
    G.CokleisliIso = fun A B ↦ Nonempty (Cokleisli.mk G A ≅ Cokleisli.mk G B) := rfl

/-- Unfolding `Comonad.CokleisliIso` at objects `A` and `B`. -/
@[simp, grind =]
theorem cokleisliIso_iff (G : Comonad C) (A B : C) :
    G.CokleisliIso A B ↔ Nonempty (Cokleisli.mk G A ≅ Cokleisli.mk G B) := Iff.rfl

/-- `Comonad.CokleisliIso` is reflexive. -/
theorem CokleisliIso.refl (G : Comonad C) (A : C) : G.CokleisliIso A A :=
  ⟨Iso.refl _⟩

/-- `Comonad.CokleisliIso` is symmetric. -/
theorem CokleisliIso.symm {G : Comonad C} {A B : C} (h : G.CokleisliIso A B) :
    G.CokleisliIso B A :=
  h.map Iso.symm

/-- `Comonad.CokleisliIso` is transitive. -/
theorem CokleisliIso.trans {G : Comonad C} {A B D : C}
    (h₁ : G.CokleisliIso A B) (h₂ : G.CokleisliIso B D) : G.CokleisliIso A D := by
  rcases h₁ with ⟨e₁⟩
  rcases h₂ with ⟨e₂⟩
  exact ⟨e₁ ≪≫ e₂⟩

/-- `Comonad.CokleisliIso G` is an equivalence relation on the objects of `C`. -/
theorem cokleisliIso_equivalence (G : Comonad C) : _root_.Equivalence G.CokleisliIso where
  refl := CokleisliIso.refl G
  symm := CokleisliIso.symm
  trans := CokleisliIso.trans

/-- Co-Kleisli isomorphism implies `Comonad.HomEquiv`. -/
theorem CokleisliIso.homEquiv {G : Comonad C} {A B : C} (h : G.CokleisliIso A B) :
    G.HomEquiv A B := by
  rcases h with ⟨e⟩
  exact ⟨⟨e.hom.of⟩, ⟨e.inv.of⟩⟩

/-- Isomorphic objects of `C` are co-Kleisli isomorphic for every comonad `G`. -/
theorem cokleisliIso_of_iso (G : Comonad C) {A B : C} (e : A ≅ B) : G.CokleisliIso A B :=
  ⟨(Cokleisli.Adjunction.toCokleisli G).mapIso e⟩

/-- Elementary coextension characterization of `Comonad.CokleisliIso`. -/
theorem cokleisliIso_iff_exists_coext_inv (G : Comonad C) (A B : C) :
    G.CokleisliIso A B ↔
      ∃ (f : G.obj A ⟶ B) (g : G.obj B ⟶ A),
        G.δ.app A ≫ G.map f ≫ g = G.ε.app A ∧
          G.δ.app B ≫ G.map g ≫ f = G.ε.app B := by
  constructor
  · rintro ⟨e⟩
    refine ⟨e.hom.of, e.inv.of, ?_, ?_⟩
    · have h := congrArg Cokleisli.Hom.of e.hom_inv_id
      simpa only [Cokleisli.category_comp_of, Cokleisli.category_id_of, Category.assoc] using h
    · have h := congrArg Cokleisli.Hom.of e.inv_hom_id
      simpa only [Cokleisli.category_comp_of, Cokleisli.category_id_of, Category.assoc] using h
  · rintro ⟨f, g, hfg, hgf⟩
    refine ⟨{ hom := ⟨f⟩, inv := ⟨g⟩, hom_inv_id := ?_, inv_hom_id := ?_ }⟩
    · apply Cokleisli.hom_ext
      simpa only [Cokleisli.category_comp_of, Cokleisli.category_id_of, Category.assoc] using hfg
    · apply Cokleisli.hom_ext
      simpa only [Cokleisli.category_comp_of, Cokleisli.category_id_of, Category.assoc] using hgf

/-- Two objects `A, B : C` are co-Kleisli isomorphic if and only if their cofree `G`-coalgebras
`G.cofree.obj A` and `G.cofree.obj B` are isomorphic in `G.Coalgebra`. -/
theorem cokleisliIso_iff_cofree (G : Comonad C) (A B : C) :
    G.CokleisliIso A B ↔ Nonempty (G.cofree.obj A ≅ G.cofree.obj B) :=
  ⟨fun ⟨e⟩ ↦ ⟨(Cokleisli.toCoalgebra G).mapIso e⟩,
    fun ⟨e⟩ ↦ ⟨(Cokleisli.fullyFaithfulToCoalgebra G).preimageIso e⟩⟩

end ObjectEquivalence

section Witnesses

open Limits

/-- Positive witness on `Type 0`: `PUnit` and `Bool` are `(prodComonad Bool).HomEquiv`-equivalent
since both types are nonempty. -/
theorem prodComonad_bool_homEquiv_punit_bool :
    (prodComonad Bool).HomEquiv PUnit Bool :=
  ⟨⟨↾fun _ ↦ true⟩, ⟨↾fun _ ↦ PUnit.unit⟩⟩

/-- Negative witness on `Type 0`: `PUnit` and `Bool` are not co-Kleisli isomorphic for
`prodComonad Bool`, because their cofree coalgebra carriers `Bool × PUnit` (2 elements) and
`Bool × Bool` (4 elements) are not equipotent. -/
theorem prodComonad_bool_not_cokleisliIso_punit_bool :
    ¬ (prodComonad Bool).CokleisliIso PUnit Bool := by
  intro h
  rcases (cokleisliIso_iff_cofree (prodComonad Bool) PUnit Bool).mp h with ⟨e⟩
  let isoProd : Bool × PUnit ≅ Bool × Bool :=
    (Types.binaryProductIso Bool PUnit).symm ≪≫
      (prodComonad Bool).forget.mapIso e ≪≫ Types.binaryProductIso Bool Bool
  let invFun : Bool × Bool → Bool × PUnit := isoProd.inv
  have hinj : Function.Injective invFun := isoProd.symm.toEquiv.injective
  have hPair : ∀ {x y : Bool × Bool}, (invFun x).1 = (invFun y).1 → x = y := fun hxy ↦
    hinj (_root_.Prod.ext hxy rfl)
  cases hb1 : (invFun (true, true)).1 <;>
    cases hb2 : (invFun (true, false)).1 <;>
    cases hb3 : (invFun (false, true)).1
  all_goals first
    | exact Bool.noConfusion (congrArg _root_.Prod.snd (hPair (hb1.trans hb2.symm)))
    | exact Bool.noConfusion (congrArg _root_.Prod.fst (hPair (hb1.trans hb3.symm)))
    | exact Bool.noConfusion (congrArg _root_.Prod.fst (hPair (hb2.trans hb3.symm)))

/-- Strict separation witness: `Comonad.HomEquiv` is strictly coarser than `Comonad.CokleisliIso`
on `Type 0`. -/
theorem exists_homEquiv_not_cokleisliIso :
    ∃ (G : Comonad (Type 0)) (A B : Type 0), G.HomEquiv A B ∧ ¬ G.CokleisliIso A B :=
  ⟨prodComonad Bool, PUnit, Bool,
    prodComonad_bool_homEquiv_punit_bool, prodComonad_bool_not_cokleisliIso_punit_bool⟩

/-- Non-degeneracy witness: `(prodComonad Bool).toKleisliComonad` is distinct from the identity
Kleisli comonad on `Type 0`. -/
theorem prodComonad_bool_toKleisliComonad_ne_id :
    (prodComonad Bool).toKleisliComonad ≠ KleisliComonad.id (Type 0) := by
  intro h
  have hobj : (prodComonad Bool).obj PUnit = PUnit :=
    congrFun (congrArg KleisliComonad.obj h) PUnit
  let iso : Bool × PUnit ≅ PUnit :=
    (Types.binaryProductIso Bool PUnit).symm ≪≫ eqToIso hobj
  have hEq : iso.hom (true, PUnit.unit) = iso.hom (false, PUnit.unit) := Subsingleton.elim _ _
  exact Bool.noConfusion (congrArg _root_.Prod.fst (iso.toEquiv.injective hEq))

end Witnesses

end Comonad

end CategoryTheory
