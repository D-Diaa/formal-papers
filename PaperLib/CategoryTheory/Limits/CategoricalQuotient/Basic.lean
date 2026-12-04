module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.CategoryTheory.Types.Basic

import Mathlib.Algebra.Ring.Int.Units

/-!
# Invariant Morphisms and Universal Categorical Quotients

This module develops the categorical theory of $G$-invariant morphisms
(`PaperLib.CategoryTheory.IsGInvariantHom`) and universal categorical quotients
(`PaperLib.CategoryTheory.IsCategoricalQuotient`) of an object in an arbitrary category equipped
with an action by endomorphisms. We establish closure properties of $G$-invariant morphisms under
postcomposition, monomorphisms, isomorphisms, reindexing, and functors; universal descent and the
induced hom-set equivalence (`PaperLib.CategoryTheory.IsCategoricalQuotient.homEquiv`); the
epimorphism property (`PaperLib.CategoryTheory.IsCategoricalQuotient.epi`); uniqueness of
categorical quotients up to unique isomorphism
(`PaperLib.CategoryTheory.IsCategoricalQuotient.uniqueUpToIso`,
`PaperLib.CategoryTheory.IsCategoricalQuotient.existsUnique_iso`); functoriality along equivariant
morphisms (`PaperLib.CategoryTheory.IsCategoricalQuotient.map`); and concrete `[Nontrivial]`
witnesses for the sign action of $\mathbb{Z}^\times$ on $\mathbb{Z}$. Note that upstream
`CategoryTheory.Quotient` constructs quotient *categories* by `HomRel` congruences on morphisms,
whereas `PaperLib.CategoryTheory.IsCategoricalQuotient` expresses the universal categorical
quotient of an object inside an ambient category.

## Main definitions

- `PaperLib.CategoryTheory.IsGInvariantHom`, `PaperLib.CategoryTheory.IsCategoricalQuotient`:
  $G$-invariance and the universal categorical quotient property of a morphism $\pi : X \to Y$.
- `PaperLib.CategoryTheory.IsCategoricalQuotient.desc`,
  `PaperLib.CategoryTheory.IsCategoricalQuotient.homEquiv`: universal descent of $G$-invariant
  morphisms and the canonical bijection
  $\mathrm{Hom}(Y, Z) \simeq \{f : X \to Z \mid f \text{ is } G\text{-invariant}\}$.
- `PaperLib.CategoryTheory.IsCategoricalQuotient.uniqueUpToIso`: canonical comparison isomorphism
  between two categorical quotients of the same action.
- `PaperLib.CategoryTheory.IsCategoricalQuotient.map`: functorial morphism induced between
  categorical quotients by an equivariant morphism.
- `PaperLib.CategoryTheory.intUnitsSignAct`, `PaperLib.CategoryTheory.natAbsTypeHom`: the sign
  action of $\mathbb{Z}^\times$ on $\mathbb{Z}$ and the absolute value map
  $\mathbb{Z} \to \mathbb{N}$ in the category of types.

## Main results

- `PaperLib.CategoryTheory.IsGInvariantHom.comp`,
  `PaperLib.CategoryTheory.isGInvariantHom_comp_iff_of_mono`,
  `PaperLib.CategoryTheory.IsGInvariantHom.reindex`, `PaperLib.CategoryTheory.IsGInvariantHom.map`:
  closure properties of $G$-invariant morphisms under postcomposition, monomorphisms, isomorphisms,
  reindexing, and functors.
- `PaperLib.CategoryTheory.IsCategoricalQuotient.epi`,
  `PaperLib.CategoryTheory.IsCategoricalQuotient.existsUnique_iso`,
  `PaperLib.CategoryTheory.IsCategoricalQuotient.uniqueUpToIso_refl`,
  `PaperLib.CategoryTheory.IsCategoricalQuotient.uniqueUpToIso_symm`,
  `PaperLib.CategoryTheory.IsCategoricalQuotient.uniqueUpToIso_trans`: epimorphism property,
  uniqueness of categorical quotients up to unique isomorphism, and coherence.
- `PaperLib.CategoryTheory.IsCategoricalQuotient.fac_map`,
  `PaperLib.CategoryTheory.IsCategoricalQuotient.map_id`,
  `PaperLib.CategoryTheory.IsCategoricalQuotient.map_comp`: functoriality laws for categorical
  quotients along equivariant morphisms.
- `PaperLib.CategoryTheory.isCategoricalQuotient_natAbsTypeHom`,
  `PaperLib.CategoryTheory.isGInvariantHom_constZero`,
  `PaperLib.CategoryTheory.not_isCategoricalQuotient_constZero`: positive and negative
  `[Nontrivial]` witnesses on $\mathbb{Z}$ and $\mathbb{N}$.

## References

- Saunders Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in
  Mathematics 5, Springer-Verlag, New York, 1998, doi:10.1007/978-1-4757-4721-8.
- Francis Borceux, *Handbook of Categorical Algebra*, Vol. 1, Basic Category Theory, Encyclopedia
  of Mathematics and its Applications 50, Cambridge University Press, 1994,
  doi:10.1017/cbo9780511525858.
- David Mumford, John Fogarty, and Frances Kirwan, *Geometric Invariant Theory*, 3rd ed.,
  Ergebnisse der Mathematik und ihrer Grenzgebiete 34, Springer-Verlag, Berlin, 1994,
  doi:10.1007/978-3-642-57916-5.
-/

public section

universe v u

namespace PaperLib

open _root_.CategoryTheory

namespace CategoryTheory

section General

variable {C : Type u} [Category.{v} C] {G : Type*} {X Y Z W : C}

/-- Let $\mathcal{C}$ be a category and let $G$ act on an object $X \in \mathcal{C}$ via a family
of endomorphisms $\mathrm{act} : G \to \mathrm{Hom}_{\mathcal{C}}(X, X)$. A morphism
$f : X \to Z$ is $G$-invariant (`IsGInvariantHom act f`) if $\mathrm{act}(g) \gg f = f$ for every
$g \in G$. -/
def IsGInvariantHom (act : G → (X ⟶ X)) (f : X ⟶ Z) : Prop :=
  ∀ g : G, act g ≫ f = f

/-- Definitional equality for `PaperLib.CategoryTheory.IsGInvariantHom`. -/
lemma isGInvariantHom_def (act : G → (X ⟶ X)) (f : X ⟶ Z) :
    IsGInvariantHom act f = (∀ g : G, act g ≫ f = f) := by
  rfl

/-- Defining equivalence for `PaperLib.CategoryTheory.IsGInvariantHom`. -/
@[grind =]
lemma isGInvariantHom_iff (act : G → (X ⟶ X)) (f : X ⟶ Z) :
    IsGInvariantHom act f ↔ ∀ g : G, act g ≫ f = f :=
  Iff.rfl

/-- Postcomposing a $G$-invariant morphism $f : X \to Y$ with any morphism $h : Y \to Z$ yields a
$G$-invariant morphism $f \gg h : X \to Z$. -/
lemma IsGInvariantHom.comp {act : G → (X ⟶ X)} {f : X ⟶ Y} (hf : IsGInvariantHom act f)
    (h : Y ⟶ Z) : IsGInvariantHom act (f ≫ h) := fun g ↦ by
  rw [← Category.assoc, hf g]

/-- Postcomposing $f : X \to Y$ with a monomorphism $m : Y \to Z$ preserves and reflects
$G$-invariance. -/
lemma isGInvariantHom_comp_iff_of_mono {act : G → (X ⟶ X)} (f : X ⟶ Y) (m : Y ⟶ Z) [Mono m] :
    IsGInvariantHom act (f ≫ m) ↔ IsGInvariantHom act f :=
  ⟨fun h g ↦ (cancel_mono m).mp ((Category.assoc (act g) f m).trans (h g)), fun hf ↦ hf.comp m⟩

/-- Postcomposing $f : X \to Y$ with the forward morphism of an isomorphism $e : Y \cong Z$
preserves and reflects $G$-invariance. -/
lemma isGInvariantHom_comp_iso_hom_iff {act : G → (X ⟶ X)} (f : X ⟶ Y) (e : Y ≅ Z) :
    IsGInvariantHom act (f ≫ e.hom) ↔ IsGInvariantHom act f :=
  isGInvariantHom_comp_iff_of_mono f e.hom

/-- Postcomposing $f : X \to Z$ with the inverse morphism of an isomorphism $e : Y \cong Z$
preserves and reflects $G$-invariance. -/
lemma isGInvariantHom_comp_iso_inv_iff {act : G → (X ⟶ X)} (f : X ⟶ Z) (e : Y ≅ Z) :
    IsGInvariantHom act (f ≫ e.inv) ↔ IsGInvariantHom act f :=
  isGInvariantHom_comp_iff_of_mono f e.inv

/-- The identity morphism $\mathbb{1}_X$ is $G$-invariant if and only if every $g \in G$ acts as
$\mathbb{1}_X$. -/
lemma isGInvariantHom_id_iff (act : G → (X ⟶ X)) :
    IsGInvariantHom act (𝟙 X) ↔ ∀ g : G, act g = 𝟙 X :=
  forall_congr' fun g ↦ by rw [Category.comp_id]

/-- Reindexing the acting parameter type along $\sigma : H \to G$ preserves invariance of a
morphism $f : X \to Z$. -/
lemma IsGInvariantHom.reindex {act : G → (X ⟶ X)} {f : X ⟶ Z} (hf : IsGInvariantHom act f)
    {H : Type*} (σ : H → G) : IsGInvariantHom (act ∘ σ) f :=
  fun h ↦ hf (σ h)

/-- Reindexing the acting parameter type along a surjective map $\sigma : H \to G$ preserves and
reflects invariance of $f : X \to Z$. -/
lemma isGInvariantHom_reindex_iff_of_surjective (act : G → (X ⟶ X)) (f : X ⟶ Z) {H : Type*}
    {σ : H → G} (hσ : Function.Surjective σ) :
    IsGInvariantHom (act ∘ σ) f ↔ IsGInvariantHom act f :=
  ⟨fun h g ↦ by obtain ⟨x, rfl⟩ := hσ g; exact h x, fun hf ↦ hf.reindex σ⟩

/-- Applying any functor $F : \mathcal{C} \to \mathcal{D}$ sends a $G$-invariant morphism
$f : X \to Z$ to a $G$-invariant morphism $F(f) : F(X) \to F(Z)$ for the induced action
$g \mapsto F(\mathrm{act}(g))$. -/
lemma IsGInvariantHom.map {D : Type*} [Category* D] {act : G → (X ⟶ X)} {f : X ⟶ Z}
    (hf : IsGInvariantHom act f) (F : C ⥤ D) :
    IsGInvariantHom (fun g ↦ F.map (act g)) (F.map f) := fun g ↦ by
  rw [← F.map_comp, hf g]

/-- A faithful functor $F : \mathcal{C} \to \mathcal{D}$ preserves and reflects $G$-invariance of
morphisms. -/
lemma isGInvariantHom_map_iff {D : Type*} [Category* D] (act : G → (X ⟶ X)) (f : X ⟶ Z)
    (F : C ⥤ D) [F.Faithful] :
    IsGInvariantHom (fun g ↦ F.map (act g)) (F.map f) ↔ IsGInvariantHom act f :=
  ⟨fun h g ↦ F.map_injective (by rw [F.map_comp, h g]), fun hf ↦ hf.map F⟩

/-- Let $\mathcal{C}$ be a category and let $G$ act on $X \in \mathcal{C}$ via
$\mathrm{act} : G \to \mathrm{Hom}_{\mathcal{C}}(X, X)$. A morphism $\pi : X \to Y$ is a
*categorical quotient* (`IsCategoricalQuotient act π`) if $\pi$ is $G$-invariant and every
$G$-invariant morphism $f : X \to Z$ in $\mathcal{C}$ factors uniquely through $\pi$. -/
def IsCategoricalQuotient (act : G → (X ⟶ X)) (π : X ⟶ Y) : Prop :=
  IsGInvariantHom act π ∧
    ∀ ⦃Z : C⦄ (f : X ⟶ Z), IsGInvariantHom act f → ∃! fBar : Y ⟶ Z, π ≫ fBar = f

/-- Definitional equality for `PaperLib.CategoryTheory.IsCategoricalQuotient`. -/
lemma isCategoricalQuotient_def (act : G → (X ⟶ X)) (π : X ⟶ Y) :
    IsCategoricalQuotient act π =
      (IsGInvariantHom act π ∧
        ∀ ⦃Z : C⦄ (f : X ⟶ Z), IsGInvariantHom act f → ∃! fBar : Y ⟶ Z, π ≫ fBar = f) := by
  rfl

/-- Defining equivalence for `PaperLib.CategoryTheory.IsCategoricalQuotient`. -/
@[grind =]
lemma isCategoricalQuotient_iff (act : G → (X ⟶ X)) (π : X ⟶ Y) :
    IsCategoricalQuotient act π ↔
      IsGInvariantHom act π ∧
        ∀ ⦃Z : C⦄ (f : X ⟶ Z), IsGInvariantHom act f → ∃! fBar : Y ⟶ Z, π ≫ fBar = f :=
  Iff.rfl

namespace IsCategoricalQuotient

variable {act : G → (X ⟶ X)} {π : X ⟶ Y}

/-- A categorical quotient morphism $\pi : X \to Y$ is $G$-invariant. -/
lemma isGInvariantHom (hπ : IsCategoricalQuotient act π) : IsGInvariantHom act π :=
  hπ.1

/-- Universal factorization property of a categorical quotient $\pi : X \to Y$: every $G$-invariant
morphism $f : X \to Z$ factors uniquely through $\pi$. -/
theorem existsUnique_desc (hπ : IsCategoricalQuotient act π) {f : X ⟶ Z}
    (hf : IsGInvariantHom act f) : ∃! fBar : Y ⟶ Z, π ≫ fBar = f :=
  hπ.2 f hf

/-- The canonical descended morphism $\bar{f} : Y \to Z$ induced by a $G$-invariant morphism
$f : X \to Z$ across a categorical quotient $\pi : X \to Y$. -/
noncomputable def desc (hπ : IsCategoricalQuotient act π) {f : X ⟶ Z}
    (hf : IsGInvariantHom act f) : Y ⟶ Z :=
  (hπ.existsUnique_desc hf).choose

/-- Composing the categorical quotient $\pi : X \to Y$ with the descended morphism `hπ.desc hf`
recovers $f$. -/
@[simp, reassoc]
lemma fac (hπ : IsCategoricalQuotient act π) {f : X ⟶ Z} (hf : IsGInvariantHom act f) :
    π ≫ hπ.desc hf = f :=
  (hπ.existsUnique_desc hf).choose_spec.1

/-- Uniqueness of the descended morphism: any morphism $h : Y \to Z$ satisfying $\pi \gg h = f$
equals `hπ.desc hf`. -/
lemma desc_eq_of_fac (hπ : IsCategoricalQuotient act π) {f : X ⟶ Z}
    (hf : IsGInvariantHom act f) {h : Y ⟶ Z} (hh : π ≫ h = f) :
    h = hπ.desc hf :=
  (hπ.existsUnique_desc hf).choose_spec.2 h hh

/-- Any categorical quotient $\pi : X \to Y$ cancels on the left: two morphisms $h_1, h_2 : Y \to Z$
satisfying $\pi \gg h_1 = \pi \gg h_2$ are equal. -/
theorem hom_ext (hπ : IsCategoricalQuotient act π) {h₁ h₂ : Y ⟶ Z}
    (h : π ≫ h₁ = π ≫ h₂) : h₁ = h₂ := by
  have hinv : IsGInvariantHom act (π ≫ h₂) := hπ.isGInvariantHom.comp h₂
  exact (hπ.desc_eq_of_fac hinv h).trans (hπ.desc_eq_of_fac hinv rfl).symm

/-- Every categorical quotient morphism $\pi : X \to Y$ is an epimorphism (`CategoryTheory.Epi`) in
$\mathcal{C}$. -/
theorem epi (hπ : IsCategoricalQuotient act π) : Epi π :=
  ⟨fun _ _ ↦ hπ.hom_ext⟩

/-- Descending the categorical quotient morphism $\pi : X \to Y$ along itself yields the identity
morphism $\mathbb{1}_Y$. -/
@[simp]
lemma desc_self (hπ : IsCategoricalQuotient act π) :
    hπ.desc hπ.isGInvariantHom = 𝟙 Y :=
  (hπ.desc_eq_of_fac hπ.isGInvariantHom (Category.comp_id π)).symm

/-- Descending a composite $\pi \gg h : X \to Z$ across $\pi : X \to Y$ recovers $h$. -/
@[simp]
lemma desc_comp_self (hπ : IsCategoricalQuotient act π) (h : Y ⟶ Z) :
    hπ.desc (hπ.isGInvariantHom.comp h) = h :=
  (hπ.desc_eq_of_fac (hπ.isGInvariantHom.comp h) rfl).symm

/-- Functoriality of `IsCategoricalQuotient.desc` with respect to postcomposition by a morphism
$k : Z \to W$. -/
lemma desc_comp (hπ : IsCategoricalQuotient act π) {f : X ⟶ Z} (hf : IsGInvariantHom act f)
    (k : Z ⟶ W) :
    hπ.desc (hf.comp k) = hπ.desc hf ≫ k := by
  symm
  apply hπ.desc_eq_of_fac
  rw [← Category.assoc, hπ.fac]

/-- The universal property of a categorical quotient $\pi : X \to Y$ as an explicit bijection
between morphisms $Y \to Z$ and $G$-invariant morphisms $X \to Z$. -/
noncomputable def homEquiv (hπ : IsCategoricalQuotient act π) (Z : C) :
    (Y ⟶ Z) ≃ { f : X ⟶ Z // IsGInvariantHom act f } where
  toFun h := ⟨π ≫ h, hπ.isGInvariantHom.comp h⟩
  invFun f := hπ.desc f.2
  left_inv h := hπ.desc_comp_self h
  right_inv f := Subtype.ext (hπ.fac f.2)

/-- Evaluating `IsCategoricalQuotient.homEquiv` precomposes with $\pi : X \to Y$. -/
@[simp]
lemma homEquiv_apply (hπ : IsCategoricalQuotient act π) (Z : C) (h : Y ⟶ Z) :
    (hπ.homEquiv Z h : X ⟶ Z) = π ≫ h := by
  rfl

/-- Evaluating the inverse of `IsCategoricalQuotient.homEquiv` descends a $G$-invariant morphism
across $\pi : X \to Y$. -/
@[simp]
lemma homEquiv_symm_apply (hπ : IsCategoricalQuotient act π) (Z : C)
    (f : { f : X ⟶ Z // IsGInvariantHom act f }) :
    (hπ.homEquiv Z).symm f = hπ.desc f.2 := by
  rfl

/-- Given two categorical quotients $\pi_1 : X \to Y_1$ and $\pi_2 : X \to Y_2$ of the same action
on $X$, `uniqueUpToIso h₁ h₂` is the canonical isomorphism $Y_1 \cong Y_2$ commuting with $\pi_1$
and $\pi_2$. -/
noncomputable def uniqueUpToIso {Y₁ Y₂ : C} {π₁ : X ⟶ Y₁} {π₂ : X ⟶ Y₂}
    (h₁ : IsCategoricalQuotient act π₁) (h₂ : IsCategoricalQuotient act π₂) : Y₁ ≅ Y₂ where
  hom := h₁.desc h₂.isGInvariantHom
  inv := h₂.desc h₁.isGInvariantHom
  hom_inv_id := h₁.hom_ext (by rw [← Category.assoc, h₁.fac, h₂.fac, Category.comp_id])
  inv_hom_id := h₂.hom_ext (by rw [← Category.assoc, h₂.fac, h₁.fac, Category.comp_id])

/-- The forward morphism of `IsCategoricalQuotient.uniqueUpToIso` is universal descent of $\pi_2$
across $\pi_1$. -/
@[simp]
lemma uniqueUpToIso_hom {Y₁ Y₂ : C} {π₁ : X ⟶ Y₁} {π₂ : X ⟶ Y₂}
    (h₁ : IsCategoricalQuotient act π₁) (h₂ : IsCategoricalQuotient act π₂) :
    (h₁.uniqueUpToIso h₂).hom = h₁.desc h₂.isGInvariantHom := by
  rfl

/-- The inverse morphism of `IsCategoricalQuotient.uniqueUpToIso` is universal descent of $\pi_1$
across $\pi_2$. -/
@[simp]
lemma uniqueUpToIso_inv {Y₁ Y₂ : C} {π₁ : X ⟶ Y₁} {π₂ : X ⟶ Y₂}
    (h₁ : IsCategoricalQuotient act π₁) (h₂ : IsCategoricalQuotient act π₂) :
    (h₁.uniqueUpToIso h₂).inv = h₂.desc h₁.isGInvariantHom := by
  rfl

/-- Compatibility of `(h₁.uniqueUpToIso h₂).hom` with the categorical quotient morphisms $\pi_1$
and $\pi_2$. -/
@[reassoc]
lemma comp_uniqueUpToIso_hom {Y₁ Y₂ : C} {π₁ : X ⟶ Y₁} {π₂ : X ⟶ Y₂}
    (h₁ : IsCategoricalQuotient act π₁) (h₂ : IsCategoricalQuotient act π₂) :
    π₁ ≫ (h₁.uniqueUpToIso h₂).hom = π₂ :=
  h₁.fac h₂.isGInvariantHom

/-- Compatibility of `(h₁.uniqueUpToIso h₂).inv` with the categorical quotient morphisms $\pi_2$
and $\pi_1$. -/
@[reassoc]
lemma comp_uniqueUpToIso_inv {Y₁ Y₂ : C} {π₁ : X ⟶ Y₁} {π₂ : X ⟶ Y₂}
    (h₁ : IsCategoricalQuotient act π₁) (h₂ : IsCategoricalQuotient act π₂) :
    π₂ ≫ (h₁.uniqueUpToIso h₂).inv = π₁ :=
  h₂.fac h₁.isGInvariantHom

/-- The canonical comparison isomorphism from a categorical quotient $\pi : X \to Y$ to itself is
the identity isomorphism `Iso.refl Y`. -/
@[simp]
lemma uniqueUpToIso_refl (h : IsCategoricalQuotient act π) :
    h.uniqueUpToIso h = Iso.refl Y :=
  Iso.ext h.desc_self

/-- Symmetry of the canonical comparison isomorphism `IsCategoricalQuotient.uniqueUpToIso`. -/
@[simp]
lemma uniqueUpToIso_symm {Y₁ Y₂ : C} {π₁ : X ⟶ Y₁} {π₂ : X ⟶ Y₂}
    (h₁ : IsCategoricalQuotient act π₁) (h₂ : IsCategoricalQuotient act π₂) :
    (h₁.uniqueUpToIso h₂).symm = h₂.uniqueUpToIso h₁ := by
  rfl

/-- Transitivity of the canonical comparison isomorphism `IsCategoricalQuotient.uniqueUpToIso`
across three categorical quotients of the same action. -/
@[simp]
lemma uniqueUpToIso_trans {Y₁ Y₂ Y₃ : C} {π₁ : X ⟶ Y₁} {π₂ : X ⟶ Y₂} {π₃ : X ⟶ Y₃}
    (h₁ : IsCategoricalQuotient act π₁) (h₂ : IsCategoricalQuotient act π₂)
    (h₃ : IsCategoricalQuotient act π₃) :
    (h₁.uniqueUpToIso h₂) ≪≫ (h₂.uniqueUpToIso h₃) = h₁.uniqueUpToIso h₃ :=
  Iso.ext <| h₁.hom_ext <| by
    rw [Iso.trans_hom, comp_uniqueUpToIso_hom_assoc, comp_uniqueUpToIso_hom,
      comp_uniqueUpToIso_hom]

/-- Uniqueness of the categorical quotient up to unique isomorphism: for any two categorical
quotients $\pi_1 : X \to Y_1$ and $\pi_2 : X \to Y_2$ of the same action, there exists a unique
isomorphism $e : Y_1 \cong Y_2$ such that $\pi_1 \gg e.\mathrm{hom} = \pi_2$. -/
theorem existsUnique_iso {Y₁ Y₂ : C} {π₁ : X ⟶ Y₁} {π₂ : X ⟶ Y₂}
    (h₁ : IsCategoricalQuotient act π₁) (h₂ : IsCategoricalQuotient act π₂) :
    ∃! e : Y₁ ≅ Y₂, π₁ ≫ e.hom = π₂ := by
  refine ⟨h₁.uniqueUpToIso h₂, h₁.comp_uniqueUpToIso_hom h₂, fun e he ↦ ?_⟩
  ext
  exact h₁.desc_eq_of_fac h₂.isGInvariantHom he

/-- Invariance of `IsCategoricalQuotient` under postcomposition with an isomorphism
$e : Y \cong Z$. -/
theorem of_iso (hπ : IsCategoricalQuotient act π) (e : Y ≅ Z) :
    IsCategoricalQuotient act (π ≫ e.hom) := by
  refine ⟨hπ.isGInvariantHom.comp e.hom, fun W f hf ↦ ?_⟩
  refine ⟨e.inv ≫ hπ.desc hf, by simp, fun g hg ↦ ?_⟩
  have hg' : π ≫ (e.hom ≫ g) = f := (Category.assoc π e.hom g).symm.trans hg
  have heq := hπ.desc_eq_of_fac hf hg'
  calc
    g = 𝟙 Z ≫ g := (Category.id_comp g).symm
    _ = (e.inv ≫ e.hom) ≫ g := by rw [Iso.inv_hom_id]
    _ = e.inv ≫ (e.hom ≫ g) := Category.assoc _ _ _
    _ = e.inv ≫ hπ.desc hf := by rw [heq]

/-- Postcomposing a morphism $\pi : X \to Y$ with an isomorphism $e : Y \cong Z$ preserves and
reflects the categorical quotient property. -/
theorem iff_of_iso (e : Y ≅ Z) :
    IsCategoricalQuotient act (π ≫ e.hom) ↔ IsCategoricalQuotient act π :=
  ⟨fun h ↦ by
    have h' := h.of_iso e.symm
    rwa [Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id] at h',
    fun h ↦ h.of_iso e⟩

/-- Reindexing an action along a surjective map $\sigma : H \to G$ preserves the categorical
quotient property. -/
theorem reindex_of_surjective (hπ : IsCategoricalQuotient act π) {H : Type*} {σ : H → G}
    (hσ : Function.Surjective σ) : IsCategoricalQuotient (act ∘ σ) π :=
  ⟨hπ.isGInvariantHom.reindex σ, fun _ f hf ↦
    hπ.existsUnique_desc ((isGInvariantHom_reindex_iff_of_surjective act f hσ).mp hf)⟩

/-- If $\varphi : X_1 \to X_2$ is equivariant along $\sigma : G \to H$ and $\pi_2 : X_2 \to Y_2$ is
a categorical quotient for the $H$-action on $X_2$, then $\varphi \gg \pi_2 : X_1 \to Y_2$ is
$G$-invariant. -/
lemma isGInvariantHom_comp_of_equivariant {H : Type*} {X₁ X₂ Y₂ : C}
    {act₁ : G → (X₁ ⟶ X₁)} {act₂ : H → (X₂ ⟶ X₂)} {π₂ : X₂ ⟶ Y₂}
    (hπ₂ : IsCategoricalQuotient act₂ π₂) (σ : G → H) (φ : X₁ ⟶ X₂)
    (hφ : ∀ g : G, act₁ g ≫ φ = φ ≫ act₂ (σ g)) :
    IsGInvariantHom act₁ (φ ≫ π₂) := fun g ↦ by
  rw [← Category.assoc, hφ g, Category.assoc, hπ₂.isGInvariantHom (σ g)]

/-- Functoriality of categorical quotients: an equivariant morphism $\varphi : X_1 \to X_2$ along
$\sigma : G \to H$ induces a canonical morphism $\bar{\varphi} : Y_1 \to Y_2$ between categorical
quotients $\pi_1 : X_1 \to Y_1$ and $\pi_2 : X_2 \to Y_2$. -/
noncomputable def map {H : Type*} {X₁ Y₁ X₂ Y₂ : C}
    {act₁ : G → (X₁ ⟶ X₁)} {act₂ : H → (X₂ ⟶ X₂)} {π₁ : X₁ ⟶ Y₁} {π₂ : X₂ ⟶ Y₂}
    (hπ₁ : IsCategoricalQuotient act₁ π₁) (hπ₂ : IsCategoricalQuotient act₂ π₂)
    (σ : G → H) (φ : X₁ ⟶ X₂) (hφ : ∀ g : G, act₁ g ≫ φ = φ ≫ act₂ (σ g)) :
    Y₁ ⟶ Y₂ :=
  hπ₁.desc (hπ₂.isGInvariantHom_comp_of_equivariant σ φ hφ)

/-- The morphism `IsCategoricalQuotient.map` makes the quotient square
$\pi_1 \gg \bar{\varphi} = \varphi \gg \pi_2$ commute. -/
@[simp, reassoc]
lemma fac_map {H : Type*} {X₁ Y₁ X₂ Y₂ : C}
    {act₁ : G → (X₁ ⟶ X₁)} {act₂ : H → (X₂ ⟶ X₂)} {π₁ : X₁ ⟶ Y₁} {π₂ : X₂ ⟶ Y₂}
    (hπ₁ : IsCategoricalQuotient act₁ π₁) (hπ₂ : IsCategoricalQuotient act₂ π₂)
    (σ : G → H) (φ : X₁ ⟶ X₂) (hφ : ∀ g : G, act₁ g ≫ φ = φ ≫ act₂ (σ g)) :
    π₁ ≫ map hπ₁ hπ₂ σ φ hφ = φ ≫ π₂ :=
  hπ₁.fac (hπ₂.isGInvariantHom_comp_of_equivariant σ φ hφ)

/-- Uniqueness of the morphism induced between categorical quotients by an equivariant morphism
$\varphi : X_1 \to X_2$. -/
lemma map_eq_of_fac {H : Type*} {X₁ Y₁ X₂ Y₂ : C}
    {act₁ : G → (X₁ ⟶ X₁)} {act₂ : H → (X₂ ⟶ X₂)} {π₁ : X₁ ⟶ Y₁} {π₂ : X₂ ⟶ Y₂}
    (hπ₁ : IsCategoricalQuotient act₁ π₁) (hπ₂ : IsCategoricalQuotient act₂ π₂)
    (σ : G → H) (φ : X₁ ⟶ X₂) (hφ : ∀ g : G, act₁ g ≫ φ = φ ≫ act₂ (σ g))
    {ψ : Y₁ ⟶ Y₂} (hψ : π₁ ≫ ψ = φ ≫ π₂) :
    ψ = map hπ₁ hπ₂ σ φ hφ :=
  hπ₁.desc_eq_of_fac (hπ₂.isGInvariantHom_comp_of_equivariant σ φ hφ) hψ

/-- Every equivariant morphism $\varphi : X_1 \to X_2$ induces a unique morphism
$\psi : Y_1 \to Y_2$ between categorical quotients satisfying
$\pi_1 \gg \psi = \varphi \gg \pi_2$. -/
theorem existsUnique_map {H : Type*} {X₁ Y₁ X₂ Y₂ : C}
    {act₁ : G → (X₁ ⟶ X₁)} {act₂ : H → (X₂ ⟶ X₂)} {π₁ : X₁ ⟶ Y₁} {π₂ : X₂ ⟶ Y₂}
    (hπ₁ : IsCategoricalQuotient act₁ π₁) (hπ₂ : IsCategoricalQuotient act₂ π₂)
    (σ : G → H) (φ : X₁ ⟶ X₂) (hφ : ∀ g : G, act₁ g ≫ φ = φ ≫ act₂ (σ g)) :
    ∃! ψ : Y₁ ⟶ Y₂, π₁ ≫ ψ = φ ≫ π₂ :=
  hπ₁.existsUnique_desc (hπ₂.isGInvariantHom_comp_of_equivariant σ φ hφ)

/-- The identity morphism $\mathbb{1}_X$ induces the identity morphism $\mathbb{1}_Y$ on a
categorical quotient $\pi : X \to Y$. -/
@[simp]
lemma map_id (hπ : IsCategoricalQuotient act π) :
    map hπ hπ id (𝟙 X)
      (fun g ↦ (Category.comp_id (act g)).trans (Category.id_comp (act g)).symm) = 𝟙 Y :=
  (map_eq_of_fac hπ hπ id (𝟙 X) _ (by rw [Category.comp_id, Category.id_comp])).symm

/-- Composition of equivariant morphisms induces the composite morphism on categorical quotients. -/
lemma map_comp {H K : Type*} {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C}
    {act₁ : G → (X₁ ⟶ X₁)} {act₂ : H → (X₂ ⟶ X₂)} {act₃ : K → (X₃ ⟶ X₃)}
    {π₁ : X₁ ⟶ Y₁} {π₂ : X₂ ⟶ Y₂} {π₃ : X₃ ⟶ Y₃}
    (hπ₁ : IsCategoricalQuotient act₁ π₁) (hπ₂ : IsCategoricalQuotient act₂ π₂)
    (hπ₃ : IsCategoricalQuotient act₃ π₃)
    (σ₁ : G → H) (σ₂ : H → K) (φ₁ : X₁ ⟶ X₂) (φ₂ : X₂ ⟶ X₃)
    (hφ₁ : ∀ g : G, act₁ g ≫ φ₁ = φ₁ ≫ act₂ (σ₁ g))
    (hφ₂ : ∀ h : H, act₂ h ≫ φ₂ = φ₂ ≫ act₃ (σ₂ h)) :
    map hπ₁ hπ₂ σ₁ φ₁ hφ₁ ≫ map hπ₂ hπ₃ σ₂ φ₂ hφ₂ =
      map hπ₁ hπ₃ (σ₂ ∘ σ₁) (φ₁ ≫ φ₂) (fun g ↦ by
        rw [← Category.assoc, hφ₁ g, Category.assoc, hφ₂ (σ₁ g), Category.assoc]; rfl) := by
  apply map_eq_of_fac
  calc
    π₁ ≫ (map hπ₁ hπ₂ σ₁ φ₁ hφ₁ ≫ map hπ₂ hπ₃ σ₂ φ₂ hφ₂)
      = (π₁ ≫ map hπ₁ hπ₂ σ₁ φ₁ hφ₁) ≫ map hπ₂ hπ₃ σ₂ φ₂ hφ₂ := (Category.assoc _ _ _).symm
    _ = (φ₁ ≫ π₂) ≫ map hπ₂ hπ₃ σ₂ φ₂ hφ₂ := by rw [fac_map]
    _ = φ₁ ≫ (π₂ ≫ map hπ₂ hπ₃ σ₂ φ₂ hφ₂) := Category.assoc _ _ _
    _ = φ₁ ≫ (φ₂ ≫ π₃) := by rw [fac_map]
    _ = (φ₁ ≫ φ₂) ≫ π₃ := (Category.assoc _ _ _).symm

end IsCategoricalQuotient

/-- The identity morphism $\mathbb{1}_X$ is a categorical quotient of $X$ by $\mathrm{act}$ if and
only if every $g \in G$ acts as $\mathbb{1}_X$. -/
theorem isCategoricalQuotient_id_iff (act : G → (X ⟶ X)) :
    IsCategoricalQuotient act (𝟙 X) ↔ ∀ g : G, act g = 𝟙 X :=
  ⟨fun h ↦ (isGInvariantHom_id_iff act).mp h.isGInvariantHom, fun h ↦
    ⟨(isGInvariantHom_id_iff act).mpr h,
      fun _ f _ ↦ ⟨f, Category.id_comp f, fun g hg ↦ (Category.id_comp g).symm.trans hg⟩⟩⟩

/-- Reindexing an action along a surjective map $\sigma : H \to G$ preserves and reflects the
categorical quotient property of $\pi : X \to Y$. -/
theorem isCategoricalQuotient_reindex_iff_of_surjective (act : G → (X ⟶ X)) (π : X ⟶ Y) {H : Type*}
    {σ : H → G} (hσ : Function.Surjective σ) :
    IsCategoricalQuotient (act ∘ σ) π ↔ IsCategoricalQuotient act π :=
  ⟨fun h ↦ ⟨(isGInvariantHom_reindex_iff_of_surjective act π hσ).mp h.isGInvariantHom,
    fun _ _ hf ↦ h.existsUnique_desc (hf.reindex σ)⟩,
    fun h ↦ h.reindex_of_surjective hσ⟩

end General

section SignActionWitnesses

/-- The sign action of $\mathbb{Z}^\times = \{\pm 1\}$ on $\mathbb{Z}$ as a family of endomorphisms
in the category of types. -/
def intUnitsSignAct (u : ℤˣ) : (ℤ : Type) ⟶ (ℤ : Type) :=
  TypeCat.ofHom (fun x : ℤ ↦ (u : ℤ) * x)

/-- Definitional equality for `PaperLib.CategoryTheory.intUnitsSignAct`. -/
lemma intUnitsSignAct_def (u : ℤˣ) :
    intUnitsSignAct u = TypeCat.ofHom (fun x : ℤ ↦ (u : ℤ) * x) := by
  rfl

/-- Evaluating `intUnitsSignAct` on an integer is multiplication by the sign. -/
@[simp, grind =]
lemma intUnitsSignAct_apply (u : ℤˣ) (x : ℤ) : intUnitsSignAct u x = (u : ℤ) * x := by
  rfl

/-- The absolute value map $\mathrm{natAbs} : \mathbb{Z} \to \mathbb{N}$ viewed as a morphism in the
category of types. -/
def natAbsTypeHom : (ℤ : Type) ⟶ (ℕ : Type) :=
  TypeCat.ofHom Int.natAbs

/-- Definitional equality for `PaperLib.CategoryTheory.natAbsTypeHom`. -/
lemma natAbsTypeHom_def : natAbsTypeHom = TypeCat.ofHom Int.natAbs := by
  rfl

/-- Evaluating `natAbsTypeHom` on an integer gives its natural absolute value. -/
@[simp, grind =]
lemma natAbsTypeHom_apply (x : ℤ) : natAbsTypeHom x = x.natAbs := by
  rfl

/-- The absolute value morphism $\mathrm{natAbs} : \mathbb{Z} \to \mathbb{N}$ is invariant under the
sign action of $\mathbb{Z}^\times$ on $\mathbb{Z}$. -/
theorem isGInvariantHom_natAbsTypeHom :
    IsGInvariantHom intUnitsSignAct natAbsTypeHom := fun u ↦
  ConcreteCategory.hom_ext _ _ fun x ↦ by
    rw [types_comp_apply, intUnitsSignAct_apply, natAbsTypeHom_apply, natAbsTypeHom_apply,
      Int.natAbs_mul, Int.units_natAbs, one_mul]

/-- Non-tautology witness for `IsGInvariantHom`: the identity morphism on $\mathbb{Z}$ is not
invariant under the sign action of $\mathbb{Z}^\times$. -/
theorem not_isGInvariantHom_id_intUnitsSignAct :
    ¬ IsGInvariantHom intUnitsSignAct (𝟙 (ℤ : Type)) := by
  intro h
  have h1 := ConcreteCategory.congr_hom ((Category.comp_id _).symm.trans (h (-1))) (1 : ℤ)
  rw [intUnitsSignAct_apply, types_id_apply, Units.val_neg, Units.val_one, neg_mul, one_mul] at h1
  omega

/-- The absolute value morphism $\mathrm{natAbs} : \mathbb{Z} \to \mathbb{N}$ is a categorical
quotient of $\mathbb{Z}$ by the sign action of $\mathbb{Z}^\times$ in the category of types. -/
theorem isCategoricalQuotient_natAbsTypeHom :
    IsCategoricalQuotient intUnitsSignAct natAbsTypeHom := by
  refine ⟨isGInvariantHom_natAbsTypeHom, fun Z f hf ↦ ?_⟩
  refine ⟨TypeCat.ofHom (fun n : ℕ ↦ f (n : ℤ)), ?_, fun g hg ↦ ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    rw [types_comp_apply, natAbsTypeHom_apply, TypeCat.ofHom_apply]
    rcases Int.natAbs_eq x with hx | hx
    · exact congr_arg f hx.symm
    · have hneg := ConcreteCategory.congr_hom (hf (-1)) (x.natAbs : ℤ)
      rw [types_comp_apply, intUnitsSignAct_apply, Units.val_neg, Units.val_one, neg_mul,
        one_mul] at hneg
      exact hneg.symm.trans (congr_arg f hx.symm)
  · refine ConcreteCategory.hom_ext _ _ fun n ↦ ?_
    have hn := ConcreteCategory.congr_hom hg (n : ℤ)
    rw [types_comp_apply, natAbsTypeHom_apply, Int.natAbs_natCast] at hn
    rw [TypeCat.ofHom_apply]
    exact hn

/-- The constant zero morphism $\mathbb{Z} \to \mathbb{N}$ in the category of types is invariant
under the sign action of $\mathbb{Z}^\times$ on $\mathbb{Z}$. -/
theorem isGInvariantHom_constZero :
    IsGInvariantHom intUnitsSignAct (TypeCat.ofHom (Function.const ℤ (0 : ℕ))) := fun _ ↦
  ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- Non-tautology witness for `IsCategoricalQuotient` (see
`PaperLib.CategoryTheory.isGInvariantHom_constZero` for $\mathbb{Z}^\times$-invariance): the
constant zero morphism $\mathbb{Z} \to \mathbb{N}$ in the category of types is not a categorical
quotient of $\mathbb{Z}$ by the sign action of $\mathbb{Z}^\times$. -/
theorem not_isCategoricalQuotient_constZero :
    ¬ IsCategoricalQuotient intUnitsSignAct (TypeCat.ofHom (Function.const ℤ (0 : ℕ))) := by
  intro hcat
  obtain ⟨g, hg, _⟩ := hcat.existsUnique_desc isGInvariantHom_natAbsTypeHom
  have h0 := ConcreteCategory.congr_hom hg (0 : ℤ)
  have h1 := ConcreteCategory.congr_hom hg (1 : ℤ)
  rw [types_comp_apply, TypeCat.ofHom_apply, Function.const_apply, natAbsTypeHom_apply,
    Int.natAbs_zero] at h0
  rw [types_comp_apply, TypeCat.ofHom_apply, Function.const_apply, natAbsTypeHom_apply,
    Int.natAbs_one] at h1
  omega

end SignActionWitnesses

end CategoryTheory

end PaperLib
