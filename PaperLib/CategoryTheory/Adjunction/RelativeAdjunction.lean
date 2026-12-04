/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
public import Mathlib.CategoryTheory.Comma.Basic

import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Relative Adjunctions, Absolute Left Lifting Diagrams, and LARI Adjunctions

This module develops Ulmer's theory of relative left adjunctions for cospans of functors,
bicategorical absolute left lifting diagrams, and left-adjoint-right-inverse (LARI) adjunctions
in arbitrary bicategories. All results are proved under standard Lean axioms.

## Main definitions

* `CategoryTheory.RelativeAdjunction`, `CategoryTheory.RelativeAdjunction.unit`: transposing
  relative left adjunctions `L : C ⥤ B` of `F : B ⥤ A` relative to `G : C ⥤ A` and their
  relative unit `G ⟶ L ⋙ F`.
* `CategoryTheory.relativeUnitTranspose`, `CategoryTheory.IsRelativeUnit`: unit transposition map
  and the bijectivity predicate characterizing relative units.
* `CategoryTheory.RelativeAdjunction.ofIsRelativeUnit`,
  `CategoryTheory.relativeAdjunctionEquivUnit`: construction of a relative adjunction from a
  relative unit and the resulting equivalence.
* `CategoryTheory.RelativeAdjunction.commaFunctor`,
  `CategoryTheory.RelativeAdjunction.commaInverse`,
  `CategoryTheory.RelativeAdjunction.commaEquivalence`: induced equivalence of comma categories
  `Comma L (𝟭 B) ≌ Comma G F`.
* `CategoryTheory.RelativeAdjunction.leftAdjointUniqIso`: canonical isomorphism between any two
  `G`-relative left adjoints of `F`.
* `CategoryTheory.RelativeAdjunction.ofAdjunction`,
  `CategoryTheory.RelativeAdjunction.toAdjunction`: identification of `(𝟭 A)`-relative left
  adjunctions with ordinary adjunctions `L₀ ⊣ F₀`.
* `CategoryTheory.Bicategory.pasteLeftLifting`,
  `CategoryTheory.Bicategory.IsAbsoluteLeftLifting`,
  `CategoryTheory.Bicategory.IsAbsoluteLeftLifting.homEquiv`,
  `CategoryTheory.Bicategory.IsAbsoluteLeftLifting.baseEquiv`,
  `CategoryTheory.Bicategory.IsAbsoluteLeftLifting.uniqueIso`: bicategorical left-lifting pasting
  map, absolute left lifting diagrams, induced equivalences, and uniqueness up to canonical
  `2`-isomorphism.
* `CategoryTheory.Bicategory.Adjunction.IsLARI`,
  `CategoryTheory.Bicategory.HasLARIAdjoint`: internal adjunctions with invertible unit (LARI)
  and morphisms admitting a LARI adjoint.

## Main results

* `CategoryTheory.RelativeAdjunction.homEquiv_apply_eq`,
  `CategoryTheory.RelativeAdjunction.isRelativeUnit_unit`,
  `CategoryTheory.RelativeAdjunction.unit_comp_leftAdjointUniqIso_hom`: factorization of
  transposition through the relative unit, unit characterization, and compatibility of canonical
  uniqueness isomorphisms with relative units.
* `CategoryTheory.Bicategory.IsAbsoluteLeftLifting.paste_uniqueIso_hom`,
  `CategoryTheory.Bicategory.IsAbsoluteLeftLifting.eq_uniqueIso_hom`: pasting and uniqueness
  identities for the canonical `2`-isomorphism between absolute left liftings.
* `CategoryTheory.Bicategory.Adjunction.isAbsoluteLeftLifting_unit`,
  `CategoryTheory.isAbsoluteLeftLifting_cat_iff_isRelativeUnit`: every internal adjunction gives
  an absolute left lifting diagram of the identity, and in `Cat` absolute left liftings coincide
  with Ulmer relative units.
* `CategoryTheory.Bicategory.Adjunction.isLARI_id`,
  `CategoryTheory.Bicategory.Adjunction.isLARI_comp`,
  `CategoryTheory.Bicategory.hasLARIAdjoint_id`,
  `CategoryTheory.Bicategory.HasLARIAdjoint.comp`: closure of LARI adjunctions and LARI-admitting
  morphisms under identity and composition.
* `CategoryTheory.exists_nontrivial_relativeAdjunction_without_leftAdjoint`: nontrivial witness
  showing that relative left adjunctions strictly generalize global left adjunctions.

## References

* F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*, Encyclopedia of
  Mathematics **50**, Cambridge University Press, 1994, `doi:10.1017/cbo9780511525858`,
  ISBN `0-521-44178-1`.
* E. Riehl and D. Verity, *Elements of ∞-Category Theory*, Cambridge Studies in Advanced
  Mathematics **194**, Cambridge University Press, 2022, `doi:10.1017/9781108936880`.
* R. Street, *The formal theory of monads*, J. Pure Appl. Algebra **2** (1972), 149–168,
  `doi:10.1016/0022-4049(72)90019-9`.
* F. Ulmer, *Properties of dense and relative adjoint functors*, J. Algebra **8** (1968), 77–95,
  `doi:10.1016/0021-8693(68)90036-7`.

## Tags

relative adjunction, absolute left lifting, LARI, bicategory, comma category
-/

public section

universe w₁ v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

section CatRelativeAdjunction

variable {C : Type u₁} [Category.{v₁} C]
variable {A : Type u₂} [Category.{v₂} A]
variable {B : Type u₃} [Category.{v₃} B]

/-- A transposing left relative adjunction of `L : C ⥤ B` to `F : B ⥤ A` relative to `G : C ⥤ A`
consists of natural hom-set equivalences `(L.obj c ⟶ b) ≃ (G.obj c ⟶ F.obj b)`. -/
@[ext]
structure RelativeAdjunction (G : C ⥤ A) (F : B ⥤ A) (L : C ⥤ B) where
  /-- The natural transposition equivalence `(L.obj c ⟶ b) ≃ (G.obj c ⟶ F.obj b)`. -/
  homEquiv : ∀ (c : C) (b : B), (L.obj c ⟶ b) ≃ (G.obj c ⟶ F.obj b)
  /-- Contravariant naturality of `homEquiv` in `c : C`. -/
  homEquiv_naturality_left :
    ∀ {c' c : C} (h : c' ⟶ c) (b : B) (k : L.obj c ⟶ b),
      homEquiv c' b (L.map h ≫ k) = G.map h ≫ homEquiv c b k := by cat_disch
  /-- Covariant naturality of `homEquiv` in `b : B`. -/
  homEquiv_naturality_right :
    ∀ (c : C) {b b' : B} (k : L.obj c ⟶ b) (m : b ⟶ b'),
      homEquiv c b' (k ≫ m) = homEquiv c b k ≫ F.map m := by cat_disch

/-- The transposition map `(L.obj c ⟶ b) → (G.obj c ⟶ F.obj b)` induced by a candidate relative
unit `η : G ⟶ L ⋙ F`, sending `k` to `η.app c ≫ F.map k`. -/
def relativeUnitTranspose {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B} (η : G ⟶ L ⋙ F)
    (c : C) (b : B) (k : L.obj c ⟶ b) : G.obj c ⟶ F.obj b :=
  η.app c ≫ F.map k

/-- Definitional expansion of `relativeUnitTranspose η c b` as `fun k ↦ η.app c ≫ F.map k`. -/
lemma relativeUnitTranspose_def {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B} (η : G ⟶ L ⋙ F)
    (c : C) (b : B) :
    relativeUnitTranspose η c b = fun k ↦ η.app c ≫ F.map k := by
  rfl

/-- Evaluation of `relativeUnitTranspose η c b k`. -/
@[simp]
lemma relativeUnitTranspose_apply {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B} (η : G ⟶ L ⋙ F)
    (c : C) (b : B) (k : L.obj c ⟶ b) :
    relativeUnitTranspose η c b k = η.app c ≫ F.map k := by
  rfl

/-- A natural transformation `η : G ⟶ L ⋙ F` is a relative unit making `L` left adjoint to `F`
relative to `G` if the transposition map `relativeUnitTranspose η c b` is bijective for all
`c : C` and `b : B`. -/
def IsRelativeUnit (G : C ⥤ A) (F : B ⥤ A) (L : C ⥤ B) (η : G ⟶ L ⋙ F) : Prop :=
  ∀ (c : C) (b : B), Function.Bijective (relativeUnitTranspose η c b)

/-- Definitional expansion of `IsRelativeUnit G F L η`. -/
lemma isRelativeUnit_def (G : C ⥤ A) (F : B ⥤ A) (L : C ⥤ B) (η : G ⟶ L ⋙ F) :
    IsRelativeUnit G F L η =
      ∀ (c : C) (b : B), Function.Bijective (relativeUnitTranspose η c b) := by
  rfl

/-- Unfolded characterization of `IsRelativeUnit G F L η`. -/
@[simp]
lemma isRelativeUnit_iff {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B} {η : G ⟶ L ⋙ F} :
    IsRelativeUnit G F L η ↔
      ∀ (c : C) (b : B), Function.Bijective (fun k : L.obj c ⟶ b ↦ η.app c ≫ F.map k) := by
  rfl

namespace RelativeAdjunction

variable {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}

/-- The relative unit `η : G ⟶ L ⋙ F` of a transposing relative left adjunction. -/
def unit (r : RelativeAdjunction G F L) : G ⟶ L ⋙ F where
  app c := r.homEquiv c (L.obj c) (𝟙 (L.obj c))
  naturality {c' c} h := by
    dsimp
    have h₁ := r.homEquiv_naturality_left h (L.obj c) (𝟙 (L.obj c))
    have h₂ := r.homEquiv_naturality_right c' (𝟙 (L.obj c')) (L.map h)
    simp only [Category.comp_id, Category.id_comp] at h₁ h₂
    exact h₁.symm.trans h₂

/-- Component formula for `r.unit.app c`. -/
@[simp]
lemma unit_app (r : RelativeAdjunction G F L) (c : C) :
    r.unit.app c = r.homEquiv c (L.obj c) (𝟙 (L.obj c)) := by
  rfl

/-- Every transposition evaluation `r.homEquiv c b k` factors through `r.unit.app c`. -/
theorem homEquiv_apply_eq (r : RelativeAdjunction G F L) (c : C) (b : B) (k : L.obj c ⟶ b) :
    r.homEquiv c b k = r.unit.app c ≫ F.map k := by
  have h := r.homEquiv_naturality_right c (𝟙 (L.obj c)) k
  simpa [Category.id_comp] using h

/-- The relative unit of any `RelativeAdjunction` satisfies `IsRelativeUnit`. -/
theorem isRelativeUnit_unit (r : RelativeAdjunction G F L) :
    IsRelativeUnit G F L r.unit := by
  intro c b
  have heq : relativeUnitTranspose r.unit c b = r.homEquiv c b := by
    funext k
    exact (r.homEquiv_apply_eq c b k).symm
  rw [heq]
  exact (r.homEquiv c b).bijective

/-- Constructs a `RelativeAdjunction` from a relative unit `η : G ⟶ L ⋙ F` whose transposition
maps are bijective. -/
noncomputable def ofIsRelativeUnit {η : G ⟶ L ⋙ F} (hη : IsRelativeUnit G F L η) :
    RelativeAdjunction G F L where
  homEquiv c b := Equiv.ofBijective (relativeUnitTranspose η c b) (hη c b)
  homEquiv_naturality_left {c' c} h b k := by
    change η.app c' ≫ F.map (L.map h ≫ k) = G.map h ≫ η.app c ≫ F.map k
    have hn : G.map h ≫ η.app c = η.app c' ≫ F.map (L.map h) := η.naturality h
    rw [F.map_comp, ← Category.assoc, ← hn, Category.assoc]
  homEquiv_naturality_right c {b b'} k m := by
    change η.app c ≫ F.map (k ≫ m) = (η.app c ≫ F.map k) ≫ F.map m
    rw [F.map_comp, Category.assoc]

/-- The relative unit of `ofIsRelativeUnit hη` recovers `η`. -/
@[simp]
lemma ofIsRelativeUnit_unit {η : G ⟶ L ⋙ F} (hη : IsRelativeUnit G F L η) :
    (ofIsRelativeUnit hη).unit = η := by
  ext c
  change η.app c ≫ F.map (𝟙 (L.obj c)) = η.app c
  rw [F.map_id]
  exact Category.comp_id (η.app c)

/-- Forward functor `Comma L (𝟭 B) ⥤ Comma G F` induced by a relative left adjunction. -/
def commaFunctor (r : RelativeAdjunction G F L) : Comma L (𝟭 B) ⥤ Comma G F where
  obj x :=
    { left := x.left
      right := x.right
      hom := r.homEquiv x.left x.right x.hom }
  map {x y} φ :=
    { left := φ.left
      right := φ.right
      w := by
        dsimp
        rw [← r.homEquiv_naturality_left, ← r.homEquiv_naturality_right]
        exact congrArg (r.homEquiv x.left y.right) φ.w }

/-- Inverse functor `Comma G F ⥤ Comma L (𝟭 B)` induced by a relative left adjunction. -/
def commaInverse (r : RelativeAdjunction G F L) : Comma G F ⥤ Comma L (𝟭 B) where
  obj x :=
    { left := x.left
      right := x.right
      hom := (r.homEquiv x.left x.right).symm x.hom }
  map {x y} φ :=
    { left := φ.left
      right := φ.right
      w := by
        apply (r.homEquiv x.left y.right).injective
        dsimp
        rw [r.homEquiv_naturality_left, r.homEquiv_naturality_right]
        simp [φ.w] }

/-- A relative left adjunction induces an equivalence of comma categories
`Comma L (𝟭 B) ≌ Comma G F`. -/
def commaEquivalence (r : RelativeAdjunction G F L) : Comma L (𝟭 B) ≌ Comma G F where
  functor := r.commaFunctor
  inverse := r.commaInverse
  unitIso := NatIso.ofComponents
    (fun x ↦ Comma.isoMk (Iso.refl x.left) (Iso.refl x.right)
      (by simp [commaFunctor, commaInverse]))
    (fun φ ↦ by
      ext
      · change φ.left ≫ 𝟙 _ = 𝟙 _ ≫ φ.left
        rw [Category.comp_id, Category.id_comp]
      · change φ.right ≫ 𝟙 _ = 𝟙 _ ≫ φ.right
        rw [Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents
    (fun x ↦ Comma.isoMk (Iso.refl x.left) (Iso.refl x.right)
      (by simp [commaFunctor, commaInverse]))
    (fun φ ↦ by
      ext
      · change φ.left ≫ 𝟙 _ = 𝟙 _ ≫ φ.left
        rw [Category.comp_id, Category.id_comp]
      · change φ.right ≫ 𝟙 _ = 𝟙 _ ≫ φ.right
        rw [Category.comp_id, Category.id_comp])
  functor_unitIso_comp X := by
    ext
    · change 𝟙 X.left ≫ 𝟙 X.left = 𝟙 X.left
      exact Category.comp_id _
    · change 𝟙 X.right ≫ 𝟙 X.right = 𝟙 X.right
      exact Category.comp_id _

private lemma leftAdjointUniqComponent_cancel {L₁ L₂ : C ⥤ B}
    (r₁ : RelativeAdjunction G F L₁) (r₂ : RelativeAdjunction G F L₂) (c : C) :
    (r₁.homEquiv c (L₂.obj c)).symm (r₂.unit.app c) ≫
      (r₂.homEquiv c (L₁.obj c)).symm (r₁.unit.app c) = 𝟙 (L₁.obj c) := by
  apply (r₁.homEquiv c (L₁.obj c)).injective
  rw [r₁.homEquiv_apply_eq, F.map_comp, ← Category.assoc, ← r₁.homEquiv_apply_eq,
    Equiv.apply_symm_apply, ← r₂.homEquiv_apply_eq, Equiv.apply_symm_apply, r₁.unit_app]

private def leftAdjointUniqComponent {L₁ L₂ : C ⥤ B}
    (r₁ : RelativeAdjunction G F L₁) (r₂ : RelativeAdjunction G F L₂) (c : C) :
    L₁.obj c ≅ L₂.obj c where
  hom := (r₁.homEquiv c (L₂.obj c)).symm (r₂.unit.app c)
  inv := (r₂.homEquiv c (L₁.obj c)).symm (r₁.unit.app c)
  hom_inv_id := leftAdjointUniqComponent_cancel r₁ r₂ c
  inv_hom_id := leftAdjointUniqComponent_cancel r₂ r₁ c

/-- Any two `G`-relative left adjoints `L₁, L₂ : C ⥤ B` of `F : B ⥤ A` are canonically
naturally isomorphic. -/
def leftAdjointUniqIso {L₁ L₂ : C ⥤ B}
    (r₁ : RelativeAdjunction G F L₁) (r₂ : RelativeAdjunction G F L₂) : L₁ ≅ L₂ :=
  NatIso.ofComponents (leftAdjointUniqComponent r₁ r₂)
    (fun {c' c} h ↦ by
      apply (r₁.homEquiv c' (L₂.obj c)).injective
      dsimp [leftAdjointUniqComponent]
      rw [r₁.homEquiv_naturality_left, r₁.homEquiv_naturality_right]
      simp only [Equiv.apply_symm_apply]
      exact r₂.unit.naturality h)

/-- The canonical isomorphism `leftAdjointUniqIso r₁ r₂` intertwines the relative units `r₁.unit`
and `r₂.unit`. -/
theorem unit_comp_leftAdjointUniqIso_hom {L₁ L₂ : C ⥤ B}
    (r₁ : RelativeAdjunction G F L₁) (r₂ : RelativeAdjunction G F L₂) (c : C) :
    r₁.unit.app c ≫ F.map ((leftAdjointUniqIso r₁ r₂).hom.app c) = r₂.unit.app c := by
  dsimp [leftAdjointUniqIso, leftAdjointUniqComponent]
  rw [← r₁.homEquiv_apply_eq, Equiv.apply_symm_apply]

end RelativeAdjunction

/-- An ordinary adjunction `L₀ ⊣ F₀` is a relative left adjunction relative to `𝟭 A`. -/
def RelativeAdjunction.ofAdjunction {F₀ : B ⥤ A} {L₀ : A ⥤ B} (adj : L₀ ⊣ F₀) :
    RelativeAdjunction (𝟭 A) F₀ L₀ where
  homEquiv c b := adj.homEquiv c b
  homEquiv_naturality_left {c' c} h b k := by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, F₀.map_comp, Functor.id_map]
    have hn : h ≫ adj.unit.app c = adj.unit.app c' ≫ F₀.map (L₀.map h) :=
      adj.unit.naturality h
    rw [← Category.assoc, ← hn, Category.assoc]
  homEquiv_naturality_right c {b b'} k m := by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, F₀.map_comp, Category.assoc]

/-- A relative left adjunction relative to `𝟭 A` yields an ordinary adjunction `L₀ ⊣ F₀`. -/
def RelativeAdjunction.toAdjunction {F₀ : B ⥤ A} {L₀ : A ⥤ B}
    (r : RelativeAdjunction (𝟭 A) F₀ L₀) : L₀ ⊣ F₀ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := r.homEquiv
      homEquiv_naturality_left_symm {c' c b} h g := by
        apply (r.homEquiv c' b).injective
        simp [r.homEquiv_naturality_left]
      homEquiv_naturality_right {c b b'} k m := r.homEquiv_naturality_right c k m }

/-- Equivalence between transposing `RelativeAdjunction G F L` structures and relative units
`{ η : G ⟶ L ⋙ F // IsRelativeUnit G F L η }`. -/
noncomputable def relativeAdjunctionEquivUnit (G : C ⥤ A) (F : B ⥤ A) (L : C ⥤ B) :
    RelativeAdjunction G F L ≃ { η : G ⟶ L ⋙ F // IsRelativeUnit G F L η } where
  toFun r := ⟨r.unit, r.isRelativeUnit_unit⟩
  invFun η := RelativeAdjunction.ofIsRelativeUnit η.property
  left_inv r := by
    ext c b k
    change r.unit.app c ≫ F.map k = r.homEquiv c b k
    exact (r.homEquiv_apply_eq c b k).symm
  right_inv η := by
    ext1
    exact RelativeAdjunction.ofIsRelativeUnit_unit η.property

end CatRelativeAdjunction

namespace Bicategory

variable {B₀ : Type u₁} [Bicategory.{w₁, v₁} B₀]

/-- Pasting map `(γ ≫ l ⟶ β) → (γ ≫ g ⟶ β ≫ f)` associated to a `2`-cell `η : g ⟶ l ≫ f`
in a bicategory. -/
def pasteLeftLifting {c a b : B₀} (g : c ⟶ a) (f : b ⟶ a) (l : c ⟶ b) (η : g ⟶ l ≫ f)
    {x : B₀} (γ : x ⟶ c) (β : x ⟶ b) (μ' : γ ≫ l ⟶ β) : γ ≫ g ⟶ β ≫ f :=
  (γ ◁ η) ≫ (α_ γ l f).inv ≫ (μ' ▷ f)

/-- Definitional expansion of `pasteLeftLifting g f l η γ β`. -/
lemma pasteLeftLifting_def {c a b : B₀} (g : c ⟶ a) (f : b ⟶ a) (l : c ⟶ b) (η : g ⟶ l ≫ f)
    {x : B₀} (γ : x ⟶ c) (β : x ⟶ b) :
    pasteLeftLifting g f l η γ β = fun μ' ↦ (γ ◁ η) ≫ (α_ γ l f).inv ≫ (μ' ▷ f) := by
  rfl

/-- Evaluation of `pasteLeftLifting g f l η γ β μ'`. -/
@[simp]
lemma pasteLeftLifting_apply {c a b : B₀} (g : c ⟶ a) (f : b ⟶ a) (l : c ⟶ b) (η : g ⟶ l ≫ f)
    {x : B₀} (γ : x ⟶ c) (β : x ⟶ b) (μ' : γ ≫ l ⟶ β) :
    pasteLeftLifting g f l η γ β μ' = (γ ◁ η) ≫ (α_ γ l f).inv ≫ (μ' ▷ f) := by
  rfl

/-- A `2`-cell `η : g ⟶ l ≫ f` in a bicategory exhibits `(l, η)` as an absolute left lifting
diagram of `g : c ⟶ a` through `f : b ⟶ a` if `pasteLeftLifting g f l η γ β` is bijective for
every test object `x` and `1`-morphisms `γ : x ⟶ c`, `β : x ⟶ b`. -/
def IsAbsoluteLeftLifting {c a b : B₀} (g : c ⟶ a) (f : b ⟶ a) (l : c ⟶ b)
    (η : g ⟶ l ≫ f) : Prop :=
  ∀ ⦃x : B₀⦄ (γ : x ⟶ c) (β : x ⟶ b), Function.Bijective (pasteLeftLifting g f l η γ β)

/-- Definitional expansion of `IsAbsoluteLeftLifting g f l η`. -/
lemma isAbsoluteLeftLifting_def {c a b : B₀} (g : c ⟶ a) (f : b ⟶ a) (l : c ⟶ b)
    (η : g ⟶ l ≫ f) :
    IsAbsoluteLeftLifting g f l η =
      ∀ ⦃x : B₀⦄ (γ : x ⟶ c) (β : x ⟶ b), Function.Bijective (pasteLeftLifting g f l η γ β) := by
  rfl

/-- Unfolded characterization of `IsAbsoluteLeftLifting g f l η`. -/
@[simp]
lemma isAbsoluteLeftLifting_iff {c a b : B₀} {g : c ⟶ a} {f : b ⟶ a} {l : c ⟶ b}
    {η : g ⟶ l ≫ f} :
    IsAbsoluteLeftLifting g f l η ↔
      ∀ ⦃x : B₀⦄ (γ : x ⟶ c) (β : x ⟶ b), Function.Bijective (pasteLeftLifting g f l η γ β) := by
  rfl

namespace IsAbsoluteLeftLifting

variable {c a b : B₀} {g : c ⟶ a} {f : b ⟶ a} {l : c ⟶ b} {η : g ⟶ l ≫ f}

/-- Equivalence `(γ ≫ l ⟶ β) ≃ (γ ≫ g ⟶ β ≫ f)` induced by an absolute left lifting diagram. -/
noncomputable def homEquiv (h : IsAbsoluteLeftLifting g f l η) {x : B₀} (γ : x ⟶ c) (β : x ⟶ b) :
    (γ ≫ l ⟶ β) ≃ (γ ≫ g ⟶ β ≫ f) :=
  Equiv.ofBijective (pasteLeftLifting g f l η γ β) (h γ β)

/-- Unwhiskered equivalence `(l ⟶ β) ≃ (g ⟶ β ≫ f)` obtained by specializing `γ = 𝟙 c`. -/
noncomputable def baseEquiv (h : IsAbsoluteLeftLifting g f l η) (β : c ⟶ b) :
    (l ⟶ β) ≃ (g ⟶ β ≫ f) where
  toFun σ := η ≫ (σ ▷ f)
  invFun τ := (λ_ l).inv ≫ (h.homEquiv (𝟙 c) β).symm ((λ_ g).hom ≫ τ)
  left_inv σ := by
    dsimp only
    suffices h1 : (h.homEquiv (𝟙 c) β) ((λ_ l).hom ≫ σ) = (λ_ g).hom ≫ η ≫ (σ ▷ f) by
      have h2 : (h.homEquiv (𝟙 c) β).symm ((λ_ g).hom ≫ η ≫ (σ ▷ f)) = (λ_ l).hom ≫ σ :=
        (Equiv.symm_apply_eq _).mpr h1.symm
      rw [h2, Iso.inv_hom_id_assoc]
    change (𝟙 c ◁ η) ≫ (α_ (𝟙 c) l f).inv ≫ (((λ_ l).hom ≫ σ) ▷ f) =
      (λ_ g).hom ≫ η ≫ (σ ▷ f)
    bicategory
  right_inv τ := by
    dsimp only
    set μ' := (h.homEquiv (𝟙 c) β).symm ((λ_ g).hom ≫ τ)
    have hμ : (𝟙 c ◁ η) ≫ (α_ (𝟙 c) l f).inv ≫ (μ' ▷ f) = (λ_ g).hom ≫ τ :=
      (h.homEquiv (𝟙 c) β).apply_symm_apply ((λ_ g).hom ≫ τ)
    have hcoh : (λ_ g).hom ≫ η ≫ (((λ_ l).inv ≫ μ') ▷ f) =
        (𝟙 c ◁ η) ≫ (α_ (𝟙 c) l f).inv ≫ (μ' ▷ f) := by
      bicategory
    exact (cancel_epi (λ_ g).hom).mp (hcoh.trans hμ)

/-- Evaluation of `h.baseEquiv β σ`. -/
@[simp]
lemma baseEquiv_apply (h : IsAbsoluteLeftLifting g f l η) (β : c ⟶ b) (σ : l ⟶ β) :
    h.baseEquiv β σ = η ≫ (σ ▷ f) := by
  rfl

private lemma uniqueIso_paste_cancel {l₁ l₂ : c ⟶ b} {η₁ : g ⟶ l₁ ≫ f} {η₂ : g ⟶ l₂ ≫ f}
    (h₁ : IsAbsoluteLeftLifting g f l₁ η₁) (h₂ : IsAbsoluteLeftLifting g f l₂ η₂) :
    η₁ ≫ ((((h₁.baseEquiv l₂).symm η₂) ≫ ((h₂.baseEquiv l₁).symm η₁)) ▷ f) = η₁ := by
  have e₁ : η₁ ≫ ((h₁.baseEquiv l₂).symm η₂ ▷ f) = η₂ :=
    (h₁.baseEquiv l₂).apply_symm_apply η₂
  have e₂ : η₂ ≫ ((h₂.baseEquiv l₁).symm η₁ ▷ f) = η₁ :=
    (h₂.baseEquiv l₁).apply_symm_apply η₁
  rw [comp_whiskerRight, ← Category.assoc, e₁, e₂]

/-- Any two absolute left liftings `(l₁, η₁)` and `(l₂, η₂)` of `g` through `f` are canonically
`2`-isomorphic. -/
noncomputable def uniqueIso {l₁ l₂ : c ⟶ b} {η₁ : g ⟶ l₁ ≫ f} {η₂ : g ⟶ l₂ ≫ f}
    (h₁ : IsAbsoluteLeftLifting g f l₁ η₁) (h₂ : IsAbsoluteLeftLifting g f l₂ η₂) :
    l₁ ≅ l₂ where
  hom := (h₁.baseEquiv l₂).symm η₂
  inv := (h₂.baseEquiv l₁).symm η₁
  hom_inv_id := (h₁.baseEquiv l₁).injective <| by
    simpa [baseEquiv_apply] using uniqueIso_paste_cancel h₁ h₂
  inv_hom_id := (h₂.baseEquiv l₂).injective <| by
    simpa [baseEquiv_apply] using uniqueIso_paste_cancel h₂ h₁

/-- The canonical `2`-isomorphism `uniqueIso h₁ h₂` intertwines `η₁` and `η₂`. -/
theorem paste_uniqueIso_hom {l₁ l₂ : c ⟶ b} {η₁ : g ⟶ l₁ ≫ f} {η₂ : g ⟶ l₂ ≫ f}
    (h₁ : IsAbsoluteLeftLifting g f l₁ η₁) (h₂ : IsAbsoluteLeftLifting g f l₂ η₂) :
    η₁ ≫ ((uniqueIso h₁ h₂).hom ▷ f) = η₂ :=
  (h₁.baseEquiv l₂).apply_symm_apply η₂

/-- Uniqueness of the `2`-morphism `σ : l₁ ⟶ l₂` intertwining `η₁` and `η₂`. -/
theorem eq_uniqueIso_hom {l₁ l₂ : c ⟶ b} {η₁ : g ⟶ l₁ ≫ f} {η₂ : g ⟶ l₂ ≫ f}
    (h₁ : IsAbsoluteLeftLifting g f l₁ η₁) (h₂ : IsAbsoluteLeftLifting g f l₂ η₂)
    {σ : l₁ ⟶ l₂} (hσ : η₁ ≫ (σ ▷ f) = η₂) :
    σ = (uniqueIso h₁ h₂).hom :=
  (h₁.baseEquiv l₂).injective (hσ.trans (paste_uniqueIso_hom h₁ h₂).symm)

end IsAbsoluteLeftLifting

/-- Every internal adjunction `adj : l ⊣ f` in a bicategory makes `(l, adj.unit)` an absolute
left lifting diagram of `𝟙 c` through `f`. -/
theorem Adjunction.isAbsoluteLeftLifting_unit {c b : B₀} {l : c ⟶ b} {f : b ⟶ c} (adj : l ⊣ f) :
    IsAbsoluteLeftLifting (𝟙 c) f l adj.unit := by
  intro x γ β
  let e : (γ ≫ l ⟶ β) ≃ (γ ≫ 𝟙 c ⟶ β ≫ f) :=
    (adj.homEquiv₂ (g := γ) (h := β)).trans
      (Iso.homCongr (ρ_ γ).symm (Iso.refl (β ≫ f)))
  suffices heq : pasteLeftLifting (𝟙 c) f l adj.unit γ β = e by
    rw [heq]; exact e.bijective
  funext μ'
  change (γ ◁ adj.unit) ≫ (α_ γ l f).inv ≫ (μ' ▷ f) =
    (ρ_ γ).hom ≫ ((ρ_ γ).inv ≫ (γ ◁ adj.unit) ≫ (α_ γ l f).inv ≫ (μ' ▷ f)) ≫ 𝟙 (β ≫ f)
  bicategory

/-- An internal adjunction `adj : l ⊣ r` in a bicategory is a left-adjoint-right-inverse (LARI)
adjunction if its unit `adj.unit` is an isomorphism. -/
def Adjunction.IsLARI {c b : B₀} {l : c ⟶ b} {r : b ⟶ c} (adj : l ⊣ r) : Prop :=
  IsIso adj.unit

/-- Unfolded characterization of `adj.IsLARI`. -/
@[simp]
lemma Adjunction.isLARI_iff {c b : B₀} {l : c ⟶ b} {r : b ⟶ c} {adj : l ⊣ r} :
    adj.IsLARI ↔ IsIso adj.unit := by
  rfl

/-- A `1`-morphism `r : b ⟶ c` in a bicategory has a LARI (left adjoint right inverse) if there
exists a left adjoint `l : c ⟶ b` and an adjunction `adj : l ⊣ r` with invertible unit. -/
def HasLARIAdjoint {c b : B₀} (r : b ⟶ c) : Prop :=
  ∃ (l : c ⟶ b) (adj : l ⊣ r), adj.IsLARI

/-- Unfolded characterization of `HasLARIAdjoint r`. -/
@[simp]
lemma hasLARIAdjoint_iff {c b : B₀} {r : b ⟶ c} :
    HasLARIAdjoint r ↔ ∃ (l : c ⟶ b) (adj : l ⊣ r), IsIso adj.unit := by
  rfl

/-- The identity adjunction `𝟙 c ⊣ 𝟙 c` is a LARI adjunction. -/
theorem Adjunction.isLARI_id (c : B₀) : (Adjunction.id c).IsLARI := by
  rw [Adjunction.isLARI_iff]
  dsimp [Adjunction.id]
  infer_instance

/-- LARI adjunctions are closed under composition of internal adjunctions. -/
theorem Adjunction.isLARI_comp {a b c : B₀} {l₁ : a ⟶ b} {r₁ : b ⟶ a}
    {l₂ : b ⟶ c} {r₂ : c ⟶ b} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (h₁ : adj₁.IsLARI) (h₂ : adj₂.IsLARI) :
    (adj₁.comp adj₂).IsLARI := by
  rw [Adjunction.isLARI_iff] at h₁ h₂ ⊢
  let iso : 𝟙 a ≅ (l₁ ≫ l₂) ≫ r₂ ≫ r₁ :=
    asIso adj₁.unit ≪⊗≫
      whiskerLeftIso l₁ (whiskerRightIso (asIso adj₂.unit) r₁) ≪⊗≫ Iso.refl _
  have heq : (adj₁.comp adj₂).unit = iso.hom := by
    dsimp [iso, Adjunction.comp, Adjunction.compUnit]
    simp [bicategoricalComp, bicategoricalIsoComp]
  rw [heq]
  infer_instance

/-- Every identity `1`-morphism has a LARI adjoint. -/
theorem hasLARIAdjoint_id (c : B₀) : HasLARIAdjoint (𝟙 c) :=
  ⟨𝟙 c, Adjunction.id c, Adjunction.isLARI_id c⟩

/-- Morphisms admitting a LARI adjoint are closed under composition. -/
theorem HasLARIAdjoint.comp {a b c : B₀} {r₂ : c ⟶ b} {r₁ : b ⟶ a}
    (h₂ : HasLARIAdjoint r₂) (h₁ : HasLARIAdjoint r₁) :
    HasLARIAdjoint (r₂ ≫ r₁) := by
  rcases h₁ with ⟨l₁, adj₁, hl₁⟩
  rcases h₂ with ⟨l₂, adj₂, hl₂⟩
  exact ⟨l₁ ≫ l₂, adj₁.comp adj₂, Adjunction.isLARI_comp adj₁ adj₂ hl₁ hl₂⟩

end Bicategory

section CatBridgeAndWitness

/-- In the strict bicategory `Cat`, `(L, η)` is an absolute left lifting diagram of `G` through
`F` if and only if `η` satisfies `IsRelativeUnit G F L η`. -/
theorem isAbsoluteLeftLifting_cat_iff_isRelativeUnit
    {C A B : Type u₁} [Category.{u₁} C] [Category.{u₁} A] [Category.{u₁} B]
    (G : C ⥤ A) (F : B ⥤ A) (L : C ⥤ B) (η : G ⟶ L ⋙ F) :
    Bicategory.IsAbsoluteLeftLifting (B₀ := Cat.{u₁, u₁})
      G.toCatHom F.toCatHom L.toCatHom (Cat.Hom₂.ofNatTrans η) ↔
      IsRelativeUnit G F L η := by
  let η₂ : G.toCatHom ⟶ L.toCatHom ≫ F.toCatHom := Cat.Hom₂.ofNatTrans η
  change Bicategory.IsAbsoluteLeftLifting G.toCatHom F.toCatHom L.toCatHom η₂ ↔
    IsRelativeUnit G F L η
  constructor
  · -- Step 1: Test `IsAbsoluteLeftLifting` against constant functors from `Discrete (ULift PUnit)`.
    intro h c b
    let X : Cat.{u₁, u₁} := Cat.of (Discrete (ULift.{u₁} PUnit))
    let γ : X ⟶ Cat.of C := ((Functor.const _).obj c).toCatHom
    let β : X ⟶ Cat.of B := ((Functor.const _).obj b).toCatHom
    have hbij := h γ β
    constructor
    · intro k₁ k₂ hk
      let nat₁ : γ.toFunctor ⋙ L ⟶ β.toFunctor :=
        { app _ := k₁, naturality _ _ _ := by simp [γ, β] }
      let nat₂ : γ.toFunctor ⋙ L ⟶ β.toFunctor :=
        { app _ := k₂, naturality _ _ _ := by simp [γ, β] }
      let μ₁ : γ ≫ L.toCatHom ⟶ β := Cat.Hom₂.ofNatTrans nat₁
      let μ₂ : γ ≫ L.toCatHom ⟶ β := Cat.Hom₂.ofNatTrans nat₂
      have hpaste : Bicategory.pasteLeftLifting G.toCatHom F.toCatHom
          L.toCatHom η₂ γ β μ₁ =
          Bicategory.pasteLeftLifting G.toCatHom F.toCatHom
          L.toCatHom η₂ γ β μ₂ := by
        ext ⟨⟨⟨⟩⟩⟩
        simpa [γ, β, η₂, μ₁, μ₂, nat₁, nat₂, Bicategory.pasteLeftLifting,
          relativeUnitTranspose] using hk
      have hμ := hbij.injective hpaste
      exact congrArg
        (fun τ : γ ≫ L.toCatHom ⟶ β ↦ τ.toNatTrans.app ⟨ULift.up PUnit.unit⟩) hμ
    · intro m
      let natτ : γ.toFunctor ⋙ G ⟶ β.toFunctor ⋙ F :=
        { app _ := m, naturality _ _ _ := by simp [γ, β] }
      let τ : γ ≫ G.toCatHom ⟶ β ≫ F.toCatHom := Cat.Hom₂.ofNatTrans natτ
      obtain ⟨μ', hμ'⟩ := hbij.surjective τ
      refine ⟨μ'.toNatTrans.app ⟨ULift.up PUnit.unit⟩, ?_⟩
      have happ := congrArg
        (fun σ : γ ≫ G.toCatHom ⟶ β ≫ F.toCatHom ↦
          σ.toNatTrans.app ⟨ULift.up PUnit.unit⟩) hμ'
      simpa [γ, β, η₂, τ, natτ, Bicategory.pasteLeftLifting, relativeUnitTranspose] using happ
  · -- Step 2: Conversely, construct natural pasted preimages pointwise via `Equiv.ofBijective`.
    intro h X γ β
    let e := fun (x₁ x₂ : X) ↦ Equiv.ofBijective
      (relativeUnitTranspose η (γ.toFunctor.obj x₁) (β.toFunctor.obj x₂))
      (h (γ.toFunctor.obj x₁) (β.toFunctor.obj x₂))
    constructor
    · intro μ₁ μ₂ hμ
      ext x
      apply (e x x).injective
      have happ := congrArg
        (fun σ : γ ≫ G.toCatHom ⟶ β ≫ F.toCatHom ↦ σ.toNatTrans.app x) hμ
      change relativeUnitTranspose η _ _ (μ₁.toNatTrans.app x) =
        relativeUnitTranspose η _ _ (μ₂.toNatTrans.app x)
      simpa [η₂, Bicategory.pasteLeftLifting, relativeUnitTranspose] using happ
    · intro τ
      let natμ : γ.toFunctor ⋙ L ⟶ β.toFunctor :=
        { app x := (e x x).symm (τ.toNatTrans.app x)
          naturality {x₁ x₂} u := by
            apply (e x₁ x₂).injective
            change η.app (γ.toFunctor.obj x₁) ≫
                F.map (L.map (γ.toFunctor.map u) ≫ (e x₂ x₂).symm (τ.toNatTrans.app x₂)) =
              η.app (γ.toFunctor.obj x₁) ≫
                F.map ((e x₁ x₁).symm (τ.toNatTrans.app x₁) ≫ β.toFunctor.map u)
            have hn : G.map (γ.toFunctor.map u) ≫ η.app (γ.toFunctor.obj x₂) =
                η.app (γ.toFunctor.obj x₁) ≫ F.map (L.map (γ.toFunctor.map u)) :=
              η.naturality (γ.toFunctor.map u)
            have h1 : η.app (γ.toFunctor.obj x₁) ≫
                F.map (L.map (γ.toFunctor.map u) ≫ (e x₂ x₂).symm (τ.toNatTrans.app x₂)) =
                G.map (γ.toFunctor.map u) ≫ τ.toNatTrans.app x₂ := by
              rw [F.map_comp, ← Category.assoc, ← hn, Category.assoc]
              exact congrArg (G.map (γ.toFunctor.map u) ≫ ·)
                ((e x₂ x₂).apply_symm_apply (τ.toNatTrans.app x₂))
            have h2 : η.app (γ.toFunctor.obj x₁) ≫
                F.map ((e x₁ x₁).symm (τ.toNatTrans.app x₁) ≫ β.toFunctor.map u) =
                τ.toNatTrans.app x₁ ≫ F.map (β.toFunctor.map u) := by
              rw [F.map_comp, ← Category.assoc]
              exact congrArg (· ≫ F.map (β.toFunctor.map u))
                ((e x₁ x₁).apply_symm_apply (τ.toNatTrans.app x₁))
            have hτ : G.map (γ.toFunctor.map u) ≫ τ.toNatTrans.app x₂ =
                τ.toNatTrans.app x₁ ≫ F.map (β.toFunctor.map u) :=
              τ.toNatTrans.naturality u
            exact h1.trans (hτ.trans h2.symm) }
      refine ⟨Cat.Hom₂.ofNatTrans natμ, ?_⟩
      ext x
      have hsymm : relativeUnitTranspose η (γ.toFunctor.obj x) (β.toFunctor.obj x)
          ((e x x).symm (τ.toNatTrans.app x)) = τ.toNatTrans.app x :=
        (e x x).apply_symm_apply (τ.toNatTrans.app x)
      simpa [η₂, natμ, Bicategory.pasteLeftLifting, relativeUnitTranspose] using hsymm

/-- Nontrivial witness demonstrating that a functor `F : B ⥤ A` into a nontrivial category `A`
can admit a `G`-relative left adjoint `L : C ⥤ B` while admitting no global left adjoint
`A ⥤ B`. -/
theorem exists_nontrivial_relativeAdjunction_without_leftAdjoint :
    ∃ (C A B : Type u₁) (_ : Category.{u₁} C) (_ : Category.{u₁} A) (_ : Category.{u₁} B)
      (_ : Nontrivial A) (G : C ⥤ A) (F : B ⥤ A) (L : C ⥤ B),
      Nonempty (RelativeAdjunction G F L) ∧ IsEmpty (Σ L₀ : A ⥤ B, L₀ ⊣ F) := by
  let C := Discrete (ULift.{u₁} PUnit)
  let A := Discrete (ULift.{u₁} Bool)
  let B := Discrete (ULift.{u₁} PUnit)
  let G : C ⥤ A := (Functor.const C).obj ⟨ULift.up true⟩
  let F : B ⥤ A := (Functor.const B).obj ⟨ULift.up true⟩
  let L : C ⥤ B := 𝟭 C
  have hnt : Nontrivial A :=
    ⟨⟨ULift.up true⟩, ⟨ULift.up false⟩, fun h ↦ by cases h⟩
  refine ⟨C, A, B, inferInstance, inferInstance, inferInstance, hnt, G, F, L, ⟨?_⟩, ?_⟩
  · refine
      { homEquiv c b :=
          { toFun _ := 𝟙 (⟨ULift.up true⟩ : A)
            invFun _ := eqToHom (Discrete.ext (ULift.ext (Subsingleton.elim _ _)))
            left_inv k := Subsingleton.elim _ k
            right_inv m := Subsingleton.elim _ m }
        homEquiv_naturality_left _ _ _ := Subsingleton.elim _ _
        homEquiv_naturality_right := fun _ {_ _} _ _ ↦ Subsingleton.elim _ _ }
  · refine ⟨fun ⟨L₀, adj⟩ ↦ ?_⟩
    let m := adj.homEquiv ⟨ULift.up false⟩ ⟨ULift.up PUnit.unit⟩
      (𝟙 (L₀.obj ⟨ULift.up false⟩))
    exact Bool.false_ne_true (congrArg ULift.down (Discrete.eq_of_hom m))

end CatBridgeAndWitness

end CategoryTheory
