module

public import PaperLib.CategoryTheory.Adjunction.RelativeAdjunction
public import Mathlib.CategoryTheory.Functor.KanExtension.Dense
public import Mathlib.CategoryTheory.Yoneda
public import TauCeti.CategoryTheory.Monoidal.Envelope.Quotient.Basic

import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Whiskering
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Quotient
import Mathlib.CategoryTheory.Quotient.Linear
import Mathlib.CategoryTheory.Quotient.Preadditive
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import TauCeti.CategoryTheory.Monoidal.Preadditive
import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Basic
import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Functor
import TauCeti.CategoryTheory.Quotient.Monoidal

/-!
# Relative Adjunction Unit Transpositions, Kan-Extension Bridges, and Monoidal Quotient Descent

This module extends the core theory of `CategoryTheory.RelativeAdjunction` and
`CategoryTheory.IsRelativeUnit` across four parts:

1. **Naturality, structured-arrow initiality, and pasting operations**:
   bifunctorial naturality of `relativeUnitTranspose`, initiality of `StructuredArrow.mk (η.app c)`
   (`isRelativeUnit_iff_isInitial_structuredArrow`), universal factorization
   `structuredArrowDescOfIsRelativeUnit`, precomposition (`relativeAdjunctionPrecomp`), and
   pasting with ordinary adjunctions (`relativeAdjunctionCompRightAdj`, `relativeUnitCompAdj`,
   `relativeAdjunctionCompLeftAdjEquiv`).
2. **Yoneda presheaf bridges and Ulmer's Kan-extension globalization**:
   natural presheaf isomorphism `relativeAdjunctionYonedaNatIso` and Ulmer's criterion
   (`relativeAdjunctionToAdjunctionOfDenseKan`) showing that a pointwise left Kan extension of a
   `G`-relative left adjoint along a dense functor `G` is a global left adjoint.
3. **Descent across `TauCeti.MonoidalQuotient`**:
   codomain quotient descent (`monoidalQuotientDescFunctor`, `monoidalQuotientDescNatTrans`,
   `isRelativeUnit_monoidalQuotient_desc_iff`, `isRelativeUnit_monoidalQuotient_desc`,
   `relativeAdjunctionMonoidalQuotientDesc`, `structuredArrowDesc_monoidalQuotient_map`) governed
   by ideal reflection, together with domain quotient descent across `I : TauCeti.MonoidalIdeal C`
   (`isRelativeUnit_monoidalQuotient_domain_iff`, `relativeAdjunctionMonoidalQuotientDomainDesc`,
   `structuredArrowDesc_monoidalQuotient_domain`).
4. **Concrete finite-module witnesses**:
   a positive nontrivial witness over `ZMod 8 →+* ZMod 4` with strictly intermediate `2`-torsion
   monoidal ideals (`exists_nontrivial_relativeUnit_monoidalQuotient_witness`) and a negative
   sharpness witness over `ZMod 4 →+* ZMod 2` showing descent fails when ideal reflection fails
   (`exists_relativeUnit_monoidalQuotient_desc_failure_witness`).

All results are proved under standard Lean axioms.
-/

public section

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.AInfMonoidalRelAdjInterop

section NaturalityAndUniversal

variable {C : Type u₁} [Category.{v₁} C]
variable {A : Type u₂} [Category.{v₂} A]
variable {B : Type u₃} [Category.{v₃} B]

/-- Contravariant naturality of `relativeUnitTranspose` in the first object variable. -/
theorem relativeUnitTranspose_naturality_left {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    (η : G ⟶ L ⋙ F) {c' c : C} (h : c' ⟶ c) (b : B) (k : L.obj c ⟶ b) :
    relativeUnitTranspose η c' b (L.map h ≫ k) = G.map h ≫ relativeUnitTranspose η c b k := by
  simp only [relativeUnitTranspose_apply, F.map_comp, ← Category.assoc]
  have hn : G.map h ≫ η.app c = η.app c' ≫ F.map (L.map h) := η.naturality h
  rw [← hn, Category.assoc]

/-- Covariant naturality of `relativeUnitTranspose` in the second object variable. -/
theorem relativeUnitTranspose_naturality_right {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    (η : G ⟶ L ⋙ F) (c : C) {b b' : B} (k : L.obj c ⟶ b) (m : b ⟶ b') :
    relativeUnitTranspose η c b' (k ≫ m) = relativeUnitTranspose η c b k ≫ F.map m := by
  simp only [relativeUnitTranspose_apply, F.map_comp, Category.assoc]

/-- Joint bifunctorial naturality of `relativeUnitTranspose`. -/
theorem relativeUnitTranspose_naturality {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    (η : G ⟶ L ⋙ F) {c' c : C} (h : c' ⟶ c) {b b' : B} (k : L.obj c ⟶ b) (m : b ⟶ b') :
    relativeUnitTranspose η c' b' (L.map h ≫ k ≫ m) =
      G.map h ≫ relativeUnitTranspose η c b k ≫ F.map m := by
  rw [relativeUnitTranspose_naturality_left, relativeUnitTranspose_naturality_right]

/-- Joint naturality of unit transposition for the unit of a `RelativeAdjunction`. -/
theorem relativeAdjunction_unitTranspose_naturality {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    (r : RelativeAdjunction G F L) {c' c : C} (h : c' ⟶ c) {b b' : B}
    (k : L.obj c ⟶ b) (m : b ⟶ b') :
    relativeUnitTranspose r.unit c' b' (L.map h ≫ k ≫ m) =
      G.map h ≫ relativeUnitTranspose r.unit c b k ≫ F.map m :=
  relativeUnitTranspose_naturality r.unit h k m

/-- Transposing with `r.unit` agrees with `r.homEquiv`. -/
theorem relativeAdjunction_unitTranspose_eq_homEquiv {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    (r : RelativeAdjunction G F L) (c : C) (b : B) (k : L.obj c ⟶ b) :
    relativeUnitTranspose r.unit c b k = r.homEquiv c b k := by
  rw [relativeUnitTranspose_apply, ← r.homEquiv_apply_eq]

/-- Joint bifunctorial naturality of the inverse transposition equivalence
`(r.homEquiv c b).symm`. -/
theorem relativeAdjunction_homEquiv_symm_naturality {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    (r : RelativeAdjunction G F L) {c' c : C} (h : c' ⟶ c) {b b' : B}
    (g : G.obj c ⟶ F.obj b) (m : b ⟶ b') :
    (r.homEquiv c' b').symm (G.map h ≫ g ≫ F.map m) = L.map h ≫ (r.homEquiv c b).symm g ≫ m := by
  apply (r.homEquiv c' b').injective
  rw [Equiv.apply_symm_apply, r.homEquiv_naturality_left, r.homEquiv_naturality_right,
    Equiv.apply_symm_apply]

/-- A relative unit `η : G ⟶ L ⋙ F` exhibits `StructuredArrow.mk (η.app c)` as an initial object
in the category of `F`-structured arrows out of `G.obj c`. -/
noncomputable def isInitialStructuredArrowOfIsRelativeUnit {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    {η : G ⟶ L ⋙ F} (hη : IsRelativeUnit G F L η) (c : C) :
    Limits.IsInitial (StructuredArrow.mk (T := F) (η.app c)) :=
  have hη' : ∀ (c' : C) (b' : B), Function.Bijective (relativeUnitTranspose η c' b') :=
    isRelativeUnit_def G F L η ▸ hη
  Limits.IsInitial.ofUniqueHom
    (fun s ↦ StructuredArrow.homMk
      ((Equiv.ofBijective (relativeUnitTranspose η c s.right) (hη' c s.right)).symm s.hom)
      (by
        dsimp
        rw [← relativeUnitTranspose_apply]
        exact (Equiv.ofBijective (relativeUnitTranspose η c s.right)
          (hη' c s.right)).apply_symm_apply s.hom))
    (fun s m ↦ by
      apply StructuredArrow.ext
      apply (hη' c s.right).1
      rw [relativeUnitTranspose_apply, relativeUnitTranspose_apply]
      have h1 : η.app c ≫ F.map m.right = s.hom := StructuredArrow.w m
      have h2 : η.app c ≫ F.map
          ((Equiv.ofBijective (relativeUnitTranspose η c s.right) (hη' c s.right)).symm s.hom) =
          s.hom := by
        rw [← relativeUnitTranspose_apply]
        exact (Equiv.ofBijective (relativeUnitTranspose η c s.right)
          (hη' c s.right)).apply_symm_apply s.hom
      exact h1.trans h2.symm)

/-- A natural transformation `η : G ⟶ L ⋙ F` is a relative unit if and only if each component
`η.app c` is initial in `StructuredArrow (G.obj c) F`. -/
theorem isRelativeUnit_iff_isInitial_structuredArrow {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    (η : G ⟶ L ⋙ F) :
    IsRelativeUnit G F L η ↔
      ∀ c : C, Nonempty (Limits.IsInitial (StructuredArrow.mk (T := F) (η.app c))) := by
  constructor
  · intro hη c
    exact ⟨isInitialStructuredArrowOfIsRelativeUnit hη c⟩
  · intro h
    rw [isRelativeUnit_iff]
    intro c b
    obtain ⟨hc⟩ := h c
    refine ⟨fun k₁ k₂ hk ↦ ?_, fun g ↦ ?_⟩
    · let s : StructuredArrow (G.obj c) F := StructuredArrow.mk (η.app c ≫ F.map k₁)
      let φ₁ : StructuredArrow.mk (T := F) (η.app c) ⟶ s := StructuredArrow.homMk k₁ rfl
      let φ₂ : StructuredArrow.mk (T := F) (η.app c) ⟶ s :=
        StructuredArrow.homMk k₂ (by dsimp [s]; exact hk.symm)
      exact congrArg CommaMorphism.right (hc.hom_ext φ₁ φ₂)
    · let φ := hc.to (StructuredArrow.mk g)
      exact ⟨φ.right, StructuredArrow.w φ⟩

/-- Universal factorization map `L.obj c ⟶ b` induced by `g : G.obj c ⟶ F.obj b` from a relative
unit `η`. -/
noncomputable def structuredArrowDescOfIsRelativeUnit {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    {η : G ⟶ L ⋙ F} (hη : IsRelativeUnit G F L η) (c : C) (b : B)
    (g : G.obj c ⟶ F.obj b) : L.obj c ⟶ b :=
  ((isInitialStructuredArrowOfIsRelativeUnit hη c).to (StructuredArrow.mk g)).right

/-- Definitional equation for `structuredArrowDescOfIsRelativeUnit`. -/
theorem structuredArrowDescOfIsRelativeUnit_def {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    {η : G ⟶ L ⋙ F} (hη : IsRelativeUnit G F L η) (c : C) (b : B)
    (g : G.obj c ⟶ F.obj b) :
    structuredArrowDescOfIsRelativeUnit hη c b g =
      ((isInitialStructuredArrowOfIsRelativeUnit hη c).to (StructuredArrow.mk g)).right := by
  rfl

/-- Factorization identity for `structuredArrowDescOfIsRelativeUnit`. -/
@[reassoc (attr := simp)]
theorem structuredArrowDescOfIsRelativeUnit_fac {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    {η : G ⟶ L ⋙ F} (hη : IsRelativeUnit G F L η) (c : C) (b : B)
    (g : G.obj c ⟶ F.obj b) :
    η.app c ≫ F.map (structuredArrowDescOfIsRelativeUnit hη c b g) = g :=
  StructuredArrow.w ((isInitialStructuredArrowOfIsRelativeUnit hη c).to (StructuredArrow.mk g))

/-- Uniqueness of morphisms `L.obj c ⟶ b` factoring through the relative unit `η.app c`. -/
theorem structuredArrow_hom_ext_of_isRelativeUnit {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    {η : G ⟶ L ⋙ F} (hη : IsRelativeUnit G F L η) {c : C} {b : B} {k₁ k₂ : L.obj c ⟶ b}
    (hk : η.app c ≫ F.map k₁ = η.app c ≫ F.map k₂) : k₁ = k₂ := by
  rw [isRelativeUnit_iff] at hη
  exact (hη c b).1 hk

/-- Precomposing a `G`-relative left adjunction `L` with a functor `H : D ⥤ C` yields an
`(H ⋙ G)`-relative left adjunction `H ⋙ L`. -/
def relativeAdjunctionPrecomp {D : Type u₄} [Category.{v₄} D] (H : D ⥤ C)
    {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B} (r : RelativeAdjunction G F L) :
    RelativeAdjunction (H ⋙ G) F (H ⋙ L) where
  homEquiv d b := r.homEquiv (H.obj d) b
  homEquiv_naturality_left {_ _} h b k := r.homEquiv_naturality_left (H.map h) b k
  homEquiv_naturality_right d {_ _} k m := r.homEquiv_naturality_right (H.obj d) k m

theorem relativeAdjunctionPrecomp_homEquiv_apply {D : Type u₄} [Category.{v₄} D] (H : D ⥤ C)
    {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B} (r : RelativeAdjunction G F L) (d : D) (b : B)
    (k : (H ⋙ L).obj d ⟶ b) :
    (relativeAdjunctionPrecomp H r).homEquiv d b k = r.homEquiv (H.obj d) b k := by
  dsimp [relativeAdjunctionPrecomp]

theorem relativeAdjunctionPrecomp_unit_app {D : Type u₄} [Category.{v₄} D] (H : D ⥤ C)
    {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B} (r : RelativeAdjunction G F L) (d : D) :
    (relativeAdjunctionPrecomp H r).unit.app d = r.unit.app (H.obj d) := by
  rw [RelativeAdjunction.unit_app, RelativeAdjunction.unit_app]
  rfl

/-- Left whiskering preserves the property of being a relative unit. -/
theorem isRelativeUnit_whiskerLeft {D : Type u₄} [Category.{v₄} D] (H : D ⥤ C)
    {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B} {η : G ⟶ L ⋙ F} (hη : IsRelativeUnit G F L η) :
    IsRelativeUnit (H ⋙ G) F (H ⋙ L)
      (Functor.whiskerLeft H η ≫ (Functor.associator H L F).inv) := by
  rw [isRelativeUnit_iff] at hη ⊢
  intro d b
  simpa using hη (H.obj d) b

/-- Composing a `G`-relative left adjunction `r : RelativeAdjunction G F L` with an ordinary
adjunction `adj : L₁ ⊣ R₁` on the right yields a `G`-relative left adjunction of `L ⋙ L₁` to
`R₁ ⋙ F`. -/
def relativeAdjunctionCompRightAdj {B' : Type u₄} [Category.{v₄} B']
    {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B} {L₁ : B ⥤ B'} {R₁ : B' ⥤ B}
    (r : RelativeAdjunction G F L) (adj : L₁ ⊣ R₁) :
    RelativeAdjunction G (R₁ ⋙ F) (L ⋙ L₁) where
  homEquiv c b' := (adj.homEquiv (L.obj c) b').trans (r.homEquiv c (R₁.obj b'))
  homEquiv_naturality_left {c' c} h b' k := by
    dsimp [Equiv.trans_apply]
    rw [adj.homEquiv_naturality_left, r.homEquiv_naturality_left]
  homEquiv_naturality_right c {b' b''} k m := by
    dsimp [Equiv.trans_apply]
    rw [adj.homEquiv_naturality_right, r.homEquiv_naturality_right]

theorem relativeAdjunctionCompRightAdj_homEquiv_apply {B' : Type u₄} [Category.{v₄} B']
    {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B} {L₁ : B ⥤ B'} {R₁ : B' ⥤ B}
    (r : RelativeAdjunction G F L) (adj : L₁ ⊣ R₁) (c : C) (b' : B')
    (k : (L ⋙ L₁).obj c ⟶ b') :
    (relativeAdjunctionCompRightAdj r adj).homEquiv c b' k =
      r.homEquiv c (R₁.obj b') (adj.homEquiv (L.obj c) b' k) := by
  dsimp [relativeAdjunctionCompRightAdj]

/-- Pasted candidate relative unit `G ⟶ (L ⋙ L₁) ⋙ (R₁ ⋙ F)` obtained from `η : G ⟶ L ⋙ F` and
an ordinary adjunction `adj : L₁ ⊣ R₁`. -/
def relativeUnitCompAdj {B' : Type u₄} [Category.{v₄} B']
    {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B} {L₁ : B ⥤ B'} {R₁ : B' ⥤ B}
    (η : G ⟶ L ⋙ F) (adj : L₁ ⊣ R₁) : G ⟶ (L ⋙ L₁) ⋙ (R₁ ⋙ F) :=
  η ≫ Functor.whiskerLeft L (F.leftUnitor.inv ≫ Functor.whiskerRight adj.unit F) ≫
    (Functor.associator L (L₁ ⋙ R₁) F).inv ≫ (Functor.associator (L ⋙ L₁) R₁ F).hom

@[simp]
theorem relativeUnitCompAdj_app {B' : Type u₄} [Category.{v₄} B']
    {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B} {L₁ : B ⥤ B'} {R₁ : B' ⥤ B}
    (η : G ⟶ L ⋙ F) (adj : L₁ ⊣ R₁) (c : C) :
    (relativeUnitCompAdj η adj).app c = η.app c ≫ F.map (adj.unit.app (L.obj c)) := by
  simp [relativeUnitCompAdj]

/-- Pasting a relative unit `η` with the unit of an ordinary adjunction `adj : L₁ ⊣ R₁` preserves
the relative-unit property. -/
theorem isRelativeUnit_comp_adjunction {B' : Type u₄} [Category.{v₄} B']
    {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B} {L₁ : B ⥤ B'} {R₁ : B' ⥤ B}
    {η : G ⟶ L ⋙ F} (hη : IsRelativeUnit G F L η) (adj : L₁ ⊣ R₁) :
    IsRelativeUnit G (R₁ ⋙ F) (L ⋙ L₁) (relativeUnitCompAdj η adj) := by
  rw [isRelativeUnit_def] at hη ⊢
  intro c b'
  have hcomp : relativeUnitTranspose (relativeUnitCompAdj η adj) c b' =
      (relativeUnitTranspose η c (R₁.obj b')) ∘ (adj.homEquiv (L.obj c) b') := by
    funext k
    simp [relativeUnitTranspose_apply, Adjunction.homEquiv_unit]
  rw [hcomp]
  exact (hη c (R₁.obj b')).comp (adj.homEquiv (L.obj c) b').bijective

/-- Mate equivalence between `G`-relative left adjunctions to `F ⋙ R₀` and `(G ⋙ L₀)`-relative
left adjunctions to `F` for an ordinary adjunction `adj : L₀ ⊣ R₀`. -/
def relativeAdjunctionCompLeftAdjEquiv {D : Type u₄} [Category.{v₄} D]
    {G : C ⥤ A} {F : B ⥤ D} {L : C ⥤ B} {L₀ : A ⥤ D} {R₀ : D ⥤ A} (adj : L₀ ⊣ R₀) :
    RelativeAdjunction G (F ⋙ R₀) L ≃ RelativeAdjunction (G ⋙ L₀) F L where
  toFun r :=
    { homEquiv c b := (r.homEquiv c b).trans (adj.homEquiv (G.obj c) (F.obj b)).symm
      homEquiv_naturality_left {c' c} h b k := by
        dsimp [Equiv.trans_apply]
        rw [r.homEquiv_naturality_left, adj.homEquiv_naturality_left_symm]
      homEquiv_naturality_right c {b b'} k m := by
        dsimp [Equiv.trans_apply]
        erw [r.homEquiv_naturality_right, adj.homEquiv_naturality_right_symm] }
  invFun r :=
    { homEquiv c b := (r.homEquiv c b).trans (adj.homEquiv (G.obj c) (F.obj b))
      homEquiv_naturality_left {c' c} h b k := by
        dsimp [Equiv.trans_apply]
        erw [r.homEquiv_naturality_left, adj.homEquiv_naturality_left]
      homEquiv_naturality_right c {b b'} k m := by
        dsimp [Equiv.trans_apply]
        rw [r.homEquiv_naturality_right, adj.homEquiv_naturality_right] }
  left_inv r := by ext c b k; simp
  right_inv r := by ext c b k; simp

theorem relativeAdjunctionCompLeftAdjEquiv_unit_app {D : Type u₄} [Category.{v₄} D]
    {G : C ⥤ A} {F : B ⥤ D} {L : C ⥤ B} {L₀ : A ⥤ D} {R₀ : D ⥤ A} (adj : L₀ ⊣ R₀)
    (r : RelativeAdjunction G (F ⋙ R₀) L) (c : C) :
    (relativeAdjunctionCompLeftAdjEquiv adj r).unit.app c =
      L₀.map (r.unit.app c) ≫ adj.counit.app (F.obj (L.obj c)) := by
  rw [RelativeAdjunction.unit_app, RelativeAdjunction.unit_app]
  dsimp [relativeAdjunctionCompLeftAdjEquiv]
  rw [Adjunction.homEquiv_counit]

/-- The relative unit of `relativeAdjunctionCompLeftAdjEquiv adj r` matches the mate under
`mateEquiv Adjunction.id adj`. -/
theorem relativeAdjunctionCompLeftAdjEquiv_unit_eq_mateEquiv {D : Type u₄} [Category.{v₄} D]
    {G : C ⥤ A} {F : B ⥤ D} {L : C ⥤ B} {L₀ : A ⥤ D} {R₀ : D ⥤ A} (adj : L₀ ⊣ R₀)
    (r : RelativeAdjunction G (F ⋙ R₀) L) (c : C) :
    (relativeAdjunctionCompLeftAdjEquiv adj r).unit.app c =
      ((mateEquiv (Adjunction.id (C := C)) adj).symm
        ((Functor.leftUnitor G).hom ≫ r.unit ≫ (Functor.associator L F R₀).inv)).app c := by
  have hm := mateEquiv_counit_symm (Adjunction.id (C := C)) adj
    ((Functor.leftUnitor G).hom ≫ r.unit ≫ (Functor.associator L F R₀).inv) c
  simp only [Functor.id_obj, Functor.comp_obj, Adjunction.id_counit, NatTrans.id_app,
    Functor.map_id, Category.comp_id, NatTrans.comp_app, Functor.leftUnitor_hom_app,
    Functor.associator_inv_app, Category.id_comp] at hm
  rw [relativeAdjunctionCompLeftAdjEquiv_unit_app, hm]

end NaturalityAndUniversal

section KanAndYoneda

/-- Presheaf representation isomorphism `L.op ⋙ yoneda.obj b ≅ G.op ⋙ yoneda.obj (F.obj b)`
induced by a relative left adjunction `r : RelativeAdjunction G F L`. -/
def relativeAdjunctionOpCompYonedaIso
    {C : Type u₁} [Category.{v₁} C] {A : Type u₂} [Category.{v₂} A]
    {B : Type u₃} [Category.{v₂} B] {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    (r : RelativeAdjunction G F L) (b : B) :
    L.op ⋙ yoneda.obj b ≅ G.op ⋙ yoneda.obj (F.obj b) :=
  NatIso.ofComponents
    (fun c ↦ (r.homEquiv c.unop b).toIso)
    (fun {c c'} f ↦ by
      ext k
      exact r.homEquiv_naturality_left f.unop b k)

theorem relativeAdjunctionOpCompYonedaIso_hom_app
    {C : Type u₁} [Category.{v₁} C] {A : Type u₂} [Category.{v₂} A]
    {B : Type u₃} [Category.{v₂} B] {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    (r : RelativeAdjunction G F L) (b : B) (c : Cᵒᵖ) (k : L.obj c.unop ⟶ b) :
    (relativeAdjunctionOpCompYonedaIso r b).hom.app c k = r.homEquiv c.unop b k := by
  simp [relativeAdjunctionOpCompYonedaIso]

theorem relativeAdjunctionOpCompYonedaIso_inv_app
    {C : Type u₁} [Category.{v₁} C] {A : Type u₂} [Category.{v₂} A]
    {B : Type u₃} [Category.{v₂} B] {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    (r : RelativeAdjunction G F L) (b : B) (c : Cᵒᵖ) (g : G.obj c.unop ⟶ F.obj b) :
    (relativeAdjunctionOpCompYonedaIso r b).inv.app c g = (r.homEquiv c.unop b).symm g := by
  simp [relativeAdjunctionOpCompYonedaIso]

/-- Naturality of `relativeAdjunctionOpCompYonedaIso` in `b : B`. -/
theorem relativeAdjunctionOpCompYonedaIso_naturality
    {C : Type u₁} [Category.{v₁} C] {A : Type u₂} [Category.{v₂} A]
    {B : Type u₃} [Category.{v₂} B] {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    (r : RelativeAdjunction G F L) {b b' : B} (m : b ⟶ b') :
    Functor.whiskerLeft L.op (yoneda.map m) ≫
        (relativeAdjunctionOpCompYonedaIso r b').hom =
      (relativeAdjunctionOpCompYonedaIso r b).hom ≫
        Functor.whiskerLeft G.op (yoneda.map (F.map m)) := by
  ext c k
  dsimp [relativeAdjunctionOpCompYonedaIso]
  exact r.homEquiv_naturality_right c.unop k m

/-- Functorial packaging of `relativeAdjunctionOpCompYonedaIso` as a natural isomorphism
in `B ⥤ Cᵒᵖ ⥤ Type v₂`. -/
def relativeAdjunctionYonedaNatIso
    {C : Type u₁} [Category.{v₁} C] {A : Type u₂} [Category.{v₂} A]
    {B : Type u₃} [Category.{v₂} B] {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    (r : RelativeAdjunction G F L) :
    yoneda ⋙ (Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (Type v₂)).obj L.op ≅
      F ⋙ yoneda ⋙ (Functor.whiskeringLeft Cᵒᵖ Aᵒᵖ (Type v₂)).obj G.op :=
  NatIso.ofComponents (relativeAdjunctionOpCompYonedaIso r)
    (fun m ↦ relativeAdjunctionOpCompYonedaIso_naturality r m)

private def ulmerToCocone
    {C : Type u₁} [Category.{v₁} C] {A : Type u₂} [Category.{v₂} A]
    {B : Type u₃} [Category.{v₃} B] {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    (r : RelativeAdjunction G F L) {L₀ : A ⥤ B} (α : L ⟶ G ⋙ L₀)
    (a : A) (b : B) (k : L₀.obj a ⟶ b) :
    Limits.Cocone (CostructuredArrow.proj G a ⋙ G) where
  pt := F.obj b
  ι :=
    { app := fun j ↦ r.homEquiv j.left b (α.app j.left ≫ L₀.map j.hom ≫ k)
      naturality := fun j₁ j₂ u ↦ by
        dsimp
        rw [Category.comp_id, ← r.homEquiv_naturality_left]
        congr 1
        have hnat := α.naturality u.left
        dsimp at hnat
        rw [← Category.assoc, hnat, Category.assoc, ← L₀.map_comp_assoc,
          CostructuredArrow.w u] }

private def ulmerFromCocone
    {C : Type u₁} [Category.{v₁} C] {A : Type u₂} [Category.{v₂} A]
    {B : Type u₃} [Category.{v₃} B] {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    (r : RelativeAdjunction G F L) (a : A) (b : B) (g : a ⟶ F.obj b) :
    Limits.Cocone (CostructuredArrow.proj G a ⋙ L) where
  pt := b
  ι :=
    { app := fun j ↦ (r.homEquiv j.left b).symm (j.hom ≫ g)
      naturality := fun j₁ j₂ u ↦ by
        dsimp
        rw [Category.comp_id]
        apply (r.homEquiv j₁.left b).injective
        rw [Equiv.apply_symm_apply, r.homEquiv_naturality_left, Equiv.apply_symm_apply,
          ← Category.assoc, CostructuredArrow.w u] }

private noncomputable def ulmerHomEquiv
    {C : Type u₁} [Category.{v₁} C] {A : Type u₂} [Category.{v₂} A]
    {B : Type u₃} [Category.{v₃} B] {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    (r : RelativeAdjunction G F L) [G.IsDense]
    {L₀ : A ⥤ B} {α : L ⟶ G ⋙ L₀}
    (hL₀ : (Functor.LeftExtension.mk L₀ α).IsPointwiseLeftKanExtension)
    (a : A) (b : B) : (L₀.obj a ⟶ b) ≃ (a ⟶ F.obj b) where
  toFun k := (G.denseAt a).desc (ulmerToCocone r α a b k)
  invFun g := (hL₀ a).desc (ulmerFromCocone r a b g)
  left_inv k := by
    apply (hL₀ a).hom_ext'
    intro c f
    have hfac := (hL₀ a).fac (ulmerFromCocone r a b ((G.denseAt a).desc (ulmerToCocone r α a b k)))
      (CostructuredArrow.mk f)
    have hfacG := (G.denseAt a).fac (ulmerToCocone r α a b k) (CostructuredArrow.mk f)
    dsimp [ulmerFromCocone, ulmerToCocone] at hfac hfacG ⊢
    rw [Category.id_comp] at hfacG
    rw [← Category.assoc, hfac, hfacG, Equiv.symm_apply_apply]
  right_inv g := by
    apply (G.denseAt a).hom_ext'
    intro c f
    have hfacG := (G.denseAt a).fac (ulmerToCocone r α a b ((hL₀ a).desc (ulmerFromCocone r a b g)))
      (CostructuredArrow.mk f)
    have hfacL := (hL₀ a).fac (ulmerFromCocone r a b g) (CostructuredArrow.mk f)
    dsimp [ulmerToCocone, ulmerFromCocone] at hfacG hfacL ⊢
    simp only [Category.id_comp] at hfacG ⊢
    rw [hfacG, ← Category.assoc, hfacL, Equiv.apply_symm_apply]

private lemma ulmerHomEquiv_apply
    {C : Type u₁} [Category.{v₁} C] {A : Type u₂} [Category.{v₂} A]
    {B : Type u₃} [Category.{v₃} B] {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    (r : RelativeAdjunction G F L) [G.IsDense]
    {L₀ : A ⥤ B} {α : L ⟶ G ⋙ L₀}
    (hL₀ : (Functor.LeftExtension.mk L₀ α).IsPointwiseLeftKanExtension)
    (a : A) (b : B) (k : L₀.obj a ⟶ b) :
    ulmerHomEquiv r hL₀ a b k = (G.denseAt a).desc (ulmerToCocone r α a b k) :=
  rfl

private lemma ulmerHomEquiv_symm_apply
    {C : Type u₁} [Category.{v₁} C] {A : Type u₂} [Category.{v₂} A]
    {B : Type u₃} [Category.{v₃} B] {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    (r : RelativeAdjunction G F L) [G.IsDense]
    {L₀ : A ⥤ B} {α : L ⟶ G ⋙ L₀}
    (hL₀ : (Functor.LeftExtension.mk L₀ α).IsPointwiseLeftKanExtension)
    (a : A) (b : B) (g : a ⟶ F.obj b) :
    (ulmerHomEquiv r hL₀ a b).symm g = (hL₀ a).desc (ulmerFromCocone r a b g) :=
  rfl

/-- Ulmer's theorem: if `G : C ⥤ A` is dense, `r : RelativeAdjunction G F L`, and
`(L₀, α)` is a pointwise left Kan extension of `L` along `G`, then `L₀` is globally left
adjoint to `F`. -/
noncomputable def relativeAdjunctionToAdjunctionOfDenseKan
    {C : Type u₁} [Category.{v₁} C] {A : Type u₂} [Category.{v₂} A]
    {B : Type u₃} [Category.{v₃} B] {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    (r : RelativeAdjunction G F L) [G.IsDense]
    {L₀ : A ⥤ B} (α : L ⟶ G ⋙ L₀)
    (hL₀ : (Functor.LeftExtension.mk L₀ α).IsPointwiseLeftKanExtension) :
    L₀ ⊣ F :=
  Adjunction.mkOfHomEquiv
    { homEquiv := ulmerHomEquiv r hL₀
      homEquiv_naturality_left_symm {a' a b} h g := by
        apply (hL₀ a').hom_ext'
        intro c f'
        have hL1 := (hL₀ a').fac (ulmerFromCocone r a' b (h ≫ g)) (CostructuredArrow.mk f')
        have hL2 := (hL₀ a).fac (ulmerFromCocone r a b g) (CostructuredArrow.mk (f' ≫ h))
        rw [ulmerHomEquiv_symm_apply, ulmerHomEquiv_symm_apply]
        dsimp [ulmerFromCocone] at hL1 hL2 ⊢
        rw [← Category.assoc, hL1, ← L₀.map_comp_assoc, ← Category.assoc (α.app c), hL2,
          Category.assoc]
      homEquiv_naturality_right {a b b'} k m := by
        apply (G.denseAt a).hom_ext'
        intro c f
        have hG1 := (G.denseAt a).fac (ulmerToCocone r α a b' (k ≫ m)) (CostructuredArrow.mk f)
        have hG2 := (G.denseAt a).fac (ulmerToCocone r α a b k) (CostructuredArrow.mk f)
        rw [ulmerHomEquiv_apply, ulmerHomEquiv_apply]
        dsimp [ulmerToCocone] at hG1 hG2 ⊢
        simp only [Category.id_comp] at hG1 hG2 ⊢
        rw [hG1, ← Category.assoc f, hG2, ← r.homEquiv_naturality_right]
        simp only [Category.assoc] }

/-- Unit compatibility of Ulmer's global adjunction at `G.obj c`: evaluating the unit at `G.obj c`
factors `r.unit.app c` through `F.map (α.app c)`. -/
theorem relativeAdjunctionToAdjunctionOfDenseKan_unit_app
    {C : Type u₁} [Category.{v₁} C] {A : Type u₂} [Category.{v₂} A]
    {B : Type u₃} [Category.{v₃} B] {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    (r : RelativeAdjunction G F L) [G.IsDense]
    {L₀ : A ⥤ B} (α : L ⟶ G ⋙ L₀)
    (hL₀ : (Functor.LeftExtension.mk L₀ α).IsPointwiseLeftKanExtension) (c : C) :
    (relativeAdjunctionToAdjunctionOfDenseKan r α hL₀).unit.app (G.obj c) =
      r.unit.app c ≫ F.map (α.app c) := by
  let adj := relativeAdjunctionToAdjunctionOfDenseKan r α hL₀
  have hunit : adj.unit.app (G.obj c) = ulmerHomEquiv r hL₀ (G.obj c) (L₀.obj (G.obj c))
      (𝟙 (L₀.obj (G.obj c))) := by
    simp [adj, relativeAdjunctionToAdjunctionOfDenseKan]
  rw [hunit, ulmerHomEquiv_apply]
  have hfac := (G.denseAt (G.obj c)).fac
    (ulmerToCocone r α (G.obj c) (L₀.obj (G.obj c)) (𝟙 (L₀.obj (G.obj c))))
    (CostructuredArrow.mk (𝟙 (G.obj c)))
  dsimp [ulmerToCocone] at hfac ⊢
  simp only [Category.id_comp] at hfac
  rw [hfac, L₀.map_id, Category.comp_id, Category.comp_id, ← r.homEquiv_apply_eq]

/-- Natural transformation version of unit compatibility for Ulmer's global adjunction. -/
theorem relativeAdjunctionToAdjunctionOfDenseKan_whiskerLeft_unit
    {C : Type u₁} [Category.{v₁} C] {A : Type u₂} [Category.{v₂} A]
    {B : Type u₃} [Category.{v₃} B] {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    (r : RelativeAdjunction G F L) [G.IsDense]
    {L₀ : A ⥤ B} (α : L ⟶ G ⋙ L₀)
    (hL₀ : (Functor.LeftExtension.mk L₀ α).IsPointwiseLeftKanExtension) :
    Functor.whiskerLeft G (relativeAdjunctionToAdjunctionOfDenseKan r α hL₀).unit =
      r.unit ≫ Functor.whiskerRight α F ≫ (Functor.associator G L₀ F).hom := by
  ext c
  simpa using relativeAdjunctionToAdjunctionOfDenseKan_unit_app r α hL₀ c

/-- Specialization of Ulmer's theorem to the chosen left Kan extension `G.leftKanExtension L`
when `[G.HasPointwiseLeftKanExtension L]`. -/
noncomputable def relativeAdjunctionLeftKanToAdjunction
    {C : Type u₁} [Category.{v₁} C] {A : Type u₂} [Category.{v₂} A]
    {B : Type u₃} [Category.{v₃} B] {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    (r : RelativeAdjunction G F L) [G.IsDense]
    [G.HasPointwiseLeftKanExtension L] :
    G.leftKanExtension L ⊣ F :=
  relativeAdjunctionToAdjunctionOfDenseKan r
    (G.leftKanExtensionUnit L)
    (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit G L)

/-- Any other left adjoint `L₀' ⊣ F` is canonically isomorphic to Ulmer's extension `L₀`. -/
noncomputable def relativeAdjunctionToAdjunctionLeftAdjointUniq
    {C : Type u₁} [Category.{v₁} C] {A : Type u₂} [Category.{v₂} A]
    {B : Type u₃} [Category.{v₃} B] {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    (r : RelativeAdjunction G F L) [G.IsDense]
    {L₀ : A ⥤ B} (α : L ⟶ G ⋙ L₀)
    (hL₀ : (Functor.LeftExtension.mk L₀ α).IsPointwiseLeftKanExtension)
    {L₀' : A ⥤ B} (adj' : L₀' ⊣ F) : L₀ ≅ L₀' :=
  Adjunction.leftAdjointUniq
    (relativeAdjunctionToAdjunctionOfDenseKan r α hL₀) adj'

end KanAndYoneda

section MonoidalQuotientDescent

variable {C : Type u₁} [Category.{v₁} C]
variable {A : Type u₂} [Category.{v₂} A]
variable {B : Type u₃} [Category.{v₃} B]

section CodomainDescent

variable [Preadditive A] [MonoidalCategory.{v₂} A]
variable [Preadditive B] [MonoidalCategory.{v₃} B]

/-- Descended functor `TauCeti.MonoidalQuotient J ⥤ TauCeti.MonoidalQuotient K` induced by an
additive functor `F : B ⥤ A` sending `J` into `K`. -/
@[expose, implicit_reducible]
def monoidalQuotientDescFunctor
    (J : TauCeti.MonoidalIdeal B) (K : TauCeti.MonoidalIdeal A)
    (F : B ⥤ A) [F.Additive]
    (hF : ∀ {X Y : B} {f : X ⟶ Y}, f ∈ J.hom X Y → F.map f ∈ K.hom (F.obj X) (F.obj Y)) :
    TauCeti.MonoidalQuotient J ⥤ TauCeti.MonoidalQuotient K :=
  CategoryTheory.Quotient.lift J.rel (F ⋙ TauCeti.toMonoidalQuotient K) fun _ _ _ _ hf ↦ by
    rw [Functor.comp_map, Functor.comp_map,
      TauCeti.MorphismIdeal.quotientFunctor_map_eq_iff, ← F.map_sub]
    exact hF (J.rel_iff.mp hf)

/-- Object action of `monoidalQuotientDescFunctor` on quotient classes. -/
@[simp]
theorem monoidalQuotientDescFunctor_obj
    (J : TauCeti.MonoidalIdeal B) (K : TauCeti.MonoidalIdeal A)
    (F : B ⥤ A) [F.Additive]
    (hF : ∀ {X Y : B} {f : X ⟶ Y}, f ∈ J.hom X Y → F.map f ∈ K.hom (F.obj X) (F.obj Y))
    (b : B) :
    (monoidalQuotientDescFunctor J K F hF).obj ((TauCeti.toMonoidalQuotient J).obj b) =
      (TauCeti.toMonoidalQuotient K).obj (F.obj b) :=
  rfl

/-- Morphism action of `monoidalQuotientDescFunctor` on quotient classes. -/
@[simp]
theorem monoidalQuotientDescFunctor_map
    (J : TauCeti.MonoidalIdeal B) (K : TauCeti.MonoidalIdeal A)
    (F : B ⥤ A) [F.Additive]
    (hF : ∀ {X Y : B} {f : X ⟶ Y}, f ∈ J.hom X Y → F.map f ∈ K.hom (F.obj X) (F.obj Y))
    {X Y : B} (f : X ⟶ Y) :
    (monoidalQuotientDescFunctor J K F hF).map ((TauCeti.toMonoidalQuotient J).map f) =
      (TauCeti.toMonoidalQuotient K).map (F.map f) :=
  rfl

/-- Functorial factorization of `F ⋙ TauCeti.toMonoidalQuotient K` through
`TauCeti.toMonoidalQuotient J`. -/
theorem monoidalQuotientDescFunctor_comp
    (J : TauCeti.MonoidalIdeal B) (K : TauCeti.MonoidalIdeal A)
    (F : B ⥤ A) [F.Additive]
    (hF : ∀ {X Y : B} {f : X ⟶ Y}, f ∈ J.hom X Y → F.map f ∈ K.hom (F.obj X) (F.obj Y)) :
    TauCeti.toMonoidalQuotient J ⋙ monoidalQuotientDescFunctor J K F hF =
      F ⋙ TauCeti.toMonoidalQuotient K :=
  CategoryTheory.Quotient.lift_spec _ _ _

/-- `monoidalQuotientDescFunctor` is additive. -/
scoped instance instAdditiveMonoidalQuotientDescFunctor
    (J : TauCeti.MonoidalIdeal B) (K : TauCeti.MonoidalIdeal A)
    (F : B ⥤ A) [F.Additive]
    (hF : ∀ {X Y : B} {f : X ⟶ Y}, f ∈ J.hom X Y → F.map f ∈ K.hom (F.obj X) (F.obj Y)) :
    (monoidalQuotientDescFunctor J K F hF).Additive where
  map_add {X Y} f g := by
    cases X with | mk X =>
    cases Y with | mk Y =>
    obtain ⟨f, rfl⟩ := (TauCeti.toMonoidalQuotient J).map_surjective f
    obtain ⟨g, rfl⟩ := (TauCeti.toMonoidalQuotient J).map_surjective g
    rw [← Functor.map_add, monoidalQuotientDescFunctor_map, monoidalQuotientDescFunctor_map,
      monoidalQuotientDescFunctor_map, F.map_add, Functor.map_add]

/-- When `A` and `B` are `R`-linear and `F` is `R`-linear, `monoidalQuotientDescFunctor` is
`R`-linear. -/
scoped instance instLinearMonoidalQuotientDescFunctor
    (R : Type*) [Semiring R] [Linear R A] [Linear R B]
    (J : TauCeti.MonoidalIdeal B) (K : TauCeti.MonoidalIdeal A)
    (F : B ⥤ A) [F.Additive] [F.Linear R]
    (hF : ∀ {X Y : B} {f : X ⟶ Y}, f ∈ J.hom X Y → F.map f ∈ K.hom (F.obj X) (F.obj Y)) :
    (monoidalQuotientDescFunctor J K F hF).Linear R where
  map_smul {X Y} f r := by
    cases X with | mk X =>
    cases Y with | mk Y =>
    obtain ⟨f, rfl⟩ := (TauCeti.toMonoidalQuotient J).map_surjective f
    rw [← Functor.map_smul, monoidalQuotientDescFunctor_map, monoidalQuotientDescFunctor_map,
      F.map_smul, Functor.map_smul]

/-- When `A` and `B` are monoidal preadditive and `F` is strong monoidal,
`monoidalQuotientDescFunctor` is strong monoidal. -/
noncomputable scoped instance instMonoidalMonoidalQuotientDescFunctor
    [MonoidalPreadditive A] [MonoidalPreadditive B]
    (J : TauCeti.MonoidalIdeal B) (K : TauCeti.MonoidalIdeal A)
    (F : B ⥤ A) [F.Additive] [F.Monoidal]
    (hF : ∀ {X Y : B} {f : X ⟶ Y}, f ∈ J.hom X Y → F.map f ∈ K.hom (F.obj X) (F.obj Y)) :
    (monoidalQuotientDescFunctor J K F hF).Monoidal := by
  unfold monoidalQuotientDescFunctor
  infer_instance

/-- Descended natural transformation
`G ⋙ TauCeti.toMonoidalQuotient K ⟶ (L ⋙ TauCeti.toMonoidalQuotient J) ⋙ F̄`
induced by `η : G ⟶ L ⋙ F`. -/
@[expose, implicit_reducible]
def monoidalQuotientDescNatTrans {G : C ⥤ A} {L : C ⥤ B} {F : B ⥤ A} [F.Additive]
    (J : TauCeti.MonoidalIdeal B) (K : TauCeti.MonoidalIdeal A)
    (hF : ∀ {X Y : B} {f : X ⟶ Y}, f ∈ J.hom X Y → F.map f ∈ K.hom (F.obj X) (F.obj Y))
    (η : G ⟶ L ⋙ F) :
    G ⋙ TauCeti.toMonoidalQuotient K ⟶
      (L ⋙ TauCeti.toMonoidalQuotient J) ⋙ monoidalQuotientDescFunctor J K F hF where
  app c := (TauCeti.toMonoidalQuotient K).map (η.app c)
  naturality {c' c} h := by
    have hnat := congrArg (TauCeti.toMonoidalQuotient K).map (η.naturality h)
    simpa only [Functor.comp_map, Functor.map_comp, monoidalQuotientDescFunctor_map] using hnat

/-- Component formula for `monoidalQuotientDescNatTrans`. -/
@[simp]
theorem monoidalQuotientDescNatTrans_app {G : C ⥤ A} {L : C ⥤ B} {F : B ⥤ A} [F.Additive]
    (J : TauCeti.MonoidalIdeal B) (K : TauCeti.MonoidalIdeal A)
    (hF : ∀ {X Y : B} {f : X ⟶ Y}, f ∈ J.hom X Y → F.map f ∈ K.hom (F.obj X) (F.obj Y))
    (η : G ⟶ L ⋙ F) (c : C) :
    (monoidalQuotientDescNatTrans J K hF η).app c =
      (TauCeti.toMonoidalQuotient K).map (η.app c) :=
  rfl

/-- Exact criterion for descending a relative unit across monoidal ideal quotients on the right
leg `F : B ⥤ A`: given `IsRelativeUnit G F L η`, the descended transformation `η_quot` is a
relative unit if and only if `η.app c ≫ F.map -` reflects membership from `K` back to `J`. -/
theorem isRelativeUnit_monoidalQuotient_desc_iff
    {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B} [F.Additive]
    (J : TauCeti.MonoidalIdeal B) (K : TauCeti.MonoidalIdeal A)
    (hF : ∀ {X Y : B} {f : X ⟶ Y}, f ∈ J.hom X Y → F.map f ∈ K.hom (F.obj X) (F.obj Y))
    {η : G ⟶ L ⋙ F} (hη : IsRelativeUnit G F L η) :
    IsRelativeUnit (G ⋙ TauCeti.toMonoidalQuotient K)
        (monoidalQuotientDescFunctor J K F hF)
        (L ⋙ TauCeti.toMonoidalQuotient J)
        (monoidalQuotientDescNatTrans J K hF η) ↔
      ∀ (c : C) (b : B) (k : L.obj c ⟶ b),
        η.app c ≫ F.map k ∈ K.hom (G.obj c) (F.obj b) → k ∈ J.hom (L.obj c) b := by
  constructor
  · intro hquot c b k hk
    rw [isRelativeUnit_iff] at hquot
    have hinj := (hquot c ((TauCeti.toMonoidalQuotient J).obj b)).1
    have heq : (monoidalQuotientDescNatTrans J K hF η).app c ≫
          (monoidalQuotientDescFunctor J K F hF).map ((TauCeti.toMonoidalQuotient J).map k) =
        (monoidalQuotientDescNatTrans J K hF η).app c ≫
          (monoidalQuotientDescFunctor J K F hF).map ((TauCeti.toMonoidalQuotient J).map 0) := by
      simp only [monoidalQuotientDescNatTrans_app, monoidalQuotientDescFunctor_map,
        Functor.map_zero]
      rw [← Functor.map_comp, Limits.comp_zero,
        (TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff K.toMorphismIdeal).mpr hk]
    have hmap : (TauCeti.toMonoidalQuotient J).map k =
        (TauCeti.toMonoidalQuotient J).map (0 : L.obj c ⟶ b) := hinj heq
    rw [Functor.map_zero, TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff
      J.toMorphismIdeal] at hmap
    exact hmap
  · intro hReflect
    rw [isRelativeUnit_iff] at hη ⊢
    intro c bQ
    obtain ⟨b⟩ := bQ
    change Function.Bijective
      (fun kQ : (TauCeti.toMonoidalQuotient J).obj (L.obj c) ⟶
          (TauCeti.toMonoidalQuotient J).obj b ↦
        (monoidalQuotientDescNatTrans J K hF η).app c ≫
          (monoidalQuotientDescFunctor J K F hF).map kQ)
    constructor
    · intro kQ₁ kQ₂ hk
      obtain ⟨k₁, rfl⟩ := (TauCeti.toMonoidalQuotient J).map_surjective kQ₁
      obtain ⟨k₂, rfl⟩ := (TauCeti.toMonoidalQuotient J).map_surjective kQ₂
      simp only [monoidalQuotientDescNatTrans_app, monoidalQuotientDescFunctor_map,
        ← Functor.map_comp] at hk
      rw [TauCeti.MorphismIdeal.quotientFunctor_map_eq_iff K.toMorphismIdeal] at hk
      have hksub : η.app c ≫ F.map (k₁ - k₂) ∈ K.hom (G.obj c) (F.obj b) := by
        simpa only [F.map_sub, Preadditive.comp_sub] using hk
      have hJ : k₁ - k₂ ∈ J.hom (L.obj c) b := hReflect c b (k₁ - k₂) hksub
      exact (TauCeti.MorphismIdeal.quotientFunctor_map_eq_iff J.toMorphismIdeal).mpr hJ
    · intro gQ
      obtain ⟨g, rfl⟩ := (TauCeti.toMonoidalQuotient K).map_surjective gQ
      obtain ⟨k, hk⟩ := (hη c b).2 g
      refine ⟨(TauCeti.toMonoidalQuotient J).map k, ?_⟩
      simp only [monoidalQuotientDescNatTrans_app, monoidalQuotientDescFunctor_map,
        ← Functor.map_comp, hk]

/-- Forward descent theorem: a relative unit `η : G ⟶ L ⋙ F` descends across monoidal ideal
quotients `J` and `K` whenever `F` carries `J` into `K` and `η.app c ≫ F.map -` reflects
`K` back to `J`. -/
theorem isRelativeUnit_monoidalQuotient_desc
    {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B} [F.Additive]
    (J : TauCeti.MonoidalIdeal B) (K : TauCeti.MonoidalIdeal A)
    (hF : ∀ {X Y : B} {f : X ⟶ Y}, f ∈ J.hom X Y → F.map f ∈ K.hom (F.obj X) (F.obj Y))
    {η : G ⟶ L ⋙ F} (hη : IsRelativeUnit G F L η)
    (hReflect : ∀ (c : C) (b : B) (k : L.obj c ⟶ b),
      η.app c ≫ F.map k ∈ K.hom (G.obj c) (F.obj b) → k ∈ J.hom (L.obj c) b) :
    IsRelativeUnit (G ⋙ TauCeti.toMonoidalQuotient K)
      (monoidalQuotientDescFunctor J K F hF)
      (L ⋙ TauCeti.toMonoidalQuotient J)
      (monoidalQuotientDescNatTrans J K hF η) :=
  (isRelativeUnit_monoidalQuotient_desc_iff J K hF hη).mpr hReflect

/-- Descends a transposing `RelativeAdjunction G F L` across monoidal ideal quotients `J` and `K`
under ideal compatibility of `F` and reflection of `K` back to `J`. -/
noncomputable def relativeAdjunctionMonoidalQuotientDesc
    {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B} [F.Additive]
    (J : TauCeti.MonoidalIdeal B) (K : TauCeti.MonoidalIdeal A)
    (r : RelativeAdjunction G F L)
    (hF : ∀ {X Y : B} {f : X ⟶ Y}, f ∈ J.hom X Y → F.map f ∈ K.hom (F.obj X) (F.obj Y))
    (hReflect : ∀ (c : C) (b : B) (k : L.obj c ⟶ b),
      r.homEquiv c b k ∈ K.hom (G.obj c) (F.obj b) → k ∈ J.hom (L.obj c) b) :
    RelativeAdjunction (G ⋙ TauCeti.toMonoidalQuotient K)
      (monoidalQuotientDescFunctor J K F hF)
      (L ⋙ TauCeti.toMonoidalQuotient J) :=
  RelativeAdjunction.ofIsRelativeUnit <|
    isRelativeUnit_monoidalQuotient_desc J K hF r.isRelativeUnit_unit fun c b k hk ↦
      hReflect c b k (by rwa [r.homEquiv_apply_eq])

/-- The unit of `relativeAdjunctionMonoidalQuotientDesc` is the descended relative unit. -/
@[simp]
theorem relativeAdjunctionMonoidalQuotientDesc_unit
    {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B} [F.Additive]
    (J : TauCeti.MonoidalIdeal B) (K : TauCeti.MonoidalIdeal A)
    (r : RelativeAdjunction G F L)
    (hF : ∀ {X Y : B} {f : X ⟶ Y}, f ∈ J.hom X Y → F.map f ∈ K.hom (F.obj X) (F.obj Y))
    (hReflect : ∀ (c : C) (b : B) (k : L.obj c ⟶ b),
      r.homEquiv c b k ∈ K.hom (G.obj c) (F.obj b) → k ∈ J.hom (L.obj c) b) :
    (relativeAdjunctionMonoidalQuotientDesc J K r hF hReflect).unit =
      monoidalQuotientDescNatTrans J K hF r.unit :=
  RelativeAdjunction.ofIsRelativeUnit_unit _

/-- On quotient morphisms, the transposition equivalence of
`relativeAdjunctionMonoidalQuotientDesc` matches `r.homEquiv`. -/
theorem relativeAdjunctionMonoidalQuotientDesc_homEquiv_map
    {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B} [F.Additive]
    (J : TauCeti.MonoidalIdeal B) (K : TauCeti.MonoidalIdeal A)
    (r : RelativeAdjunction G F L)
    (hF : ∀ {X Y : B} {f : X ⟶ Y}, f ∈ J.hom X Y → F.map f ∈ K.hom (F.obj X) (F.obj Y))
    (hReflect : ∀ (c : C) (b : B) (k : L.obj c ⟶ b),
      r.homEquiv c b k ∈ K.hom (G.obj c) (F.obj b) → k ∈ J.hom (L.obj c) b)
    (c : C) (b : B) (k : L.obj c ⟶ b) :
    (relativeAdjunctionMonoidalQuotientDesc J K r hF hReflect).homEquiv
        c ((TauCeti.toMonoidalQuotient J).obj b) ((TauCeti.toMonoidalQuotient J).map k) =
      (TauCeti.toMonoidalQuotient K).map (r.homEquiv c b k) := by
  rw [RelativeAdjunction.homEquiv_apply_eq, relativeAdjunctionMonoidalQuotientDesc_unit,
    monoidalQuotientDescNatTrans_app, monoidalQuotientDescFunctor_map]
  rw [← Functor.map_comp, ← r.homEquiv_apply_eq]

/-- Pointwise universal arrows for a descended relative unit factor through
`TauCeti.toMonoidalQuotient J`. -/
theorem structuredArrowDesc_monoidalQuotient_map
    {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B} [F.Additive]
    (J : TauCeti.MonoidalIdeal B) (K : TauCeti.MonoidalIdeal A)
    (hF : ∀ {X Y : B} {f : X ⟶ Y}, f ∈ J.hom X Y → F.map f ∈ K.hom (F.obj X) (F.obj Y))
    {η : G ⟶ L ⋙ F} (hη : IsRelativeUnit G F L η)
    (hη_quot : IsRelativeUnit (G ⋙ TauCeti.toMonoidalQuotient K)
      (monoidalQuotientDescFunctor J K F hF)
      (L ⋙ TauCeti.toMonoidalQuotient J)
      (monoidalQuotientDescNatTrans J K hF η))
    (c : C) (b : B) (g : G.obj c ⟶ F.obj b) :
    structuredArrowDescOfIsRelativeUnit hη_quot c
        ((TauCeti.toMonoidalQuotient J).obj b) ((TauCeti.toMonoidalQuotient K).map g) =
      (TauCeti.toMonoidalQuotient J).map (structuredArrowDescOfIsRelativeUnit hη c b g) := by
  apply structuredArrow_hom_ext_of_isRelativeUnit hη_quot
  have h1 := structuredArrowDescOfIsRelativeUnit_fac hη_quot c
    ((TauCeti.toMonoidalQuotient J).obj b) ((TauCeti.toMonoidalQuotient K).map g)
  have h2 := structuredArrowDescOfIsRelativeUnit_fac hη c b g
  rw [h1]
  change (TauCeti.toMonoidalQuotient K).map g =
    (TauCeti.toMonoidalQuotient K).map (η.app c) ≫
      (TauCeti.toMonoidalQuotient K).map (F.map (structuredArrowDescOfIsRelativeUnit hη c b g))
  rw [← Functor.map_comp, h2]

end CodomainDescent

section DomainDescent

/-- If `η` is a relative unit, then `L` identifies any parallel pair identified by `G`. -/
theorem isRelativeUnit_map_eq_of_rel
    {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B} {η : G ⟶ L ⋙ F}
    (hη : IsRelativeUnit G F L η) {c' c : C} {h₁ h₂ : c' ⟶ c}
    (hG : G.map h₁ = G.map h₂) :
    L.map h₁ = L.map h₂ := by
  apply structuredArrow_hom_ext_of_isRelativeUnit hη
  have hn₁ : G.map h₁ ≫ η.app c = η.app c' ≫ F.map (L.map h₁) := η.naturality h₁
  have hn₂ : G.map h₂ ≫ η.app c = η.app c' ≫ F.map (L.map h₂) := η.naturality h₂
  rw [← hn₁, ← hn₂, hG]

variable [Preadditive C] [MonoidalCategory.{v₁} C]

/-- An additive functor `H : C ⥤ D` killing a tensor ideal `I : TauCeti.MonoidalIdeal C` sends
`I.rel`-equivalent morphisms to equal morphisms. -/
theorem monoidalQuotient_rel_map_eq_of_mem_ideal
    (I : TauCeti.MonoidalIdeal C) {D : Type u₄} [Category.{v₄} D] [Preadditive D]
    (H : C ⥤ D) [H.Additive]
    (hH : ∀ {X Y : C} {f : X ⟶ Y}, f ∈ I.hom X Y → H.map f = 0)
    (x y : C) (f₁ f₂ : x ⟶ y) (hf : I.rel f₁ f₂) :
    H.map f₁ = H.map f₂ := by
  rw [← sub_eq_zero, ← H.map_sub]
  exact hH (I.rel_iff.mp hf)

/-- Domain descent characterization: descending `G`, `L`, and `η` along a tensor ideal
`I : TauCeti.MonoidalIdeal C` yields a relative unit on `TauCeti.MonoidalQuotient I` if and only
if `η` is a relative unit on `C`. -/
theorem isRelativeUnit_monoidalQuotient_domain_iff
    (I : TauCeti.MonoidalIdeal C)
    {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    (hG : ∀ (x y : C) (f₁ f₂ : x ⟶ y), I.rel f₁ f₂ → G.map f₁ = G.map f₂)
    (hL : ∀ (x y : C) (f₁ f₂ : x ⟶ y), I.rel f₁ f₂ → L.map f₁ = L.map f₂)
    (η : G ⟶ L ⋙ F) :
    IsRelativeUnit (CategoryTheory.Quotient.lift I.rel G hG) F
        (CategoryTheory.Quotient.lift I.rel L hL)
        (CategoryTheory.Quotient.natTransLift I.rel
          (F := CategoryTheory.Quotient.lift I.rel G hG)
          (G := CategoryTheory.Quotient.lift I.rel L hL ⋙ F) η) ↔
      IsRelativeUnit G F L η := by
  rw [isRelativeUnit_iff, isRelativeUnit_iff]
  constructor
  · intro h c b
    exact h ((TauCeti.toMonoidalQuotient I).obj c) b
  · intro h cQ b
    obtain ⟨c⟩ := cQ
    exact h c b

/-- Constructs a `RelativeAdjunction` with domain `TauCeti.MonoidalQuotient I` from a
`RelativeAdjunction G F L` when `G` and `L` respect congruence modulo `I`. -/
@[expose, implicit_reducible]
def relativeAdjunctionMonoidalQuotientDomainDesc
    (I : TauCeti.MonoidalIdeal C)
    {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    (r : RelativeAdjunction G F L)
    (hG : ∀ (x y : C) (f₁ f₂ : x ⟶ y), I.rel f₁ f₂ → G.map f₁ = G.map f₂)
    (hL : ∀ (x y : C) (f₁ f₂ : x ⟶ y), I.rel f₁ f₂ → L.map f₁ = L.map f₂) :
    RelativeAdjunction (CategoryTheory.Quotient.lift I.rel G hG) F
      (CategoryTheory.Quotient.lift I.rel L hL) where
  homEquiv cQ b := r.homEquiv cQ.as b
  homEquiv_naturality_left {c' c} h b k := by
    obtain ⟨c'⟩ := c'
    obtain ⟨c⟩ := c
    obtain ⟨h, rfl⟩ := (TauCeti.toMonoidalQuotient I).map_surjective h
    exact r.homEquiv_naturality_left h b k
  homEquiv_naturality_right cQ {b b'} k m :=
    r.homEquiv_naturality_right cQ.as k m

/-- The unit of `relativeAdjunctionMonoidalQuotientDomainDesc` is
`natTransLift I.rel r.unit`. -/
@[simp]
theorem relativeAdjunctionMonoidalQuotientDomainDesc_unit
    (I : TauCeti.MonoidalIdeal C)
    {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    (r : RelativeAdjunction G F L)
    (hG : ∀ (x y : C) (f₁ f₂ : x ⟶ y), I.rel f₁ f₂ → G.map f₁ = G.map f₂)
    (hL : ∀ (x y : C) (f₁ f₂ : x ⟶ y), I.rel f₁ f₂ → L.map f₁ = L.map f₂) :
    (relativeAdjunctionMonoidalQuotientDomainDesc I r hG hL).unit =
      CategoryTheory.Quotient.natTransLift I.rel
        (F := CategoryTheory.Quotient.lift I.rel G hG)
        (G := CategoryTheory.Quotient.lift I.rel L hL ⋙ F) r.unit := by
  ext cQ
  obtain ⟨c⟩ := cQ
  rw [RelativeAdjunction.unit_app]
  change r.homEquiv c (L.obj c) (𝟙 (L.obj c)) = r.unit.app c
  rw [RelativeAdjunction.unit_app]

/-- Evaluation of `homEquiv` for `relativeAdjunctionMonoidalQuotientDomainDesc` on quotient
objects. -/
@[simp]
theorem relativeAdjunctionMonoidalQuotientDomainDesc_homEquiv
    (I : TauCeti.MonoidalIdeal C)
    {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    (r : RelativeAdjunction G F L)
    (hG : ∀ (x y : C) (f₁ f₂ : x ⟶ y), I.rel f₁ f₂ → G.map f₁ = G.map f₂)
    (hL : ∀ (x y : C) (f₁ f₂ : x ⟶ y), I.rel f₁ f₂ → L.map f₁ = L.map f₂)
    (c : C) (b : B) (k : L.obj c ⟶ b) :
    (relativeAdjunctionMonoidalQuotientDomainDesc I r hG hL).homEquiv
        ((TauCeti.toMonoidalQuotient I).obj c) b k =
      r.homEquiv c b k := by
  rw [RelativeAdjunction.homEquiv_apply_eq, relativeAdjunctionMonoidalQuotientDomainDesc_unit,
    CategoryTheory.Quotient.natTransLift_app, ← r.homEquiv_apply_eq]

/-- Pointwise universal arrows are invariant under domain descent along
`TauCeti.toMonoidalQuotient I`. -/
theorem structuredArrowDesc_monoidalQuotient_domain
    (I : TauCeti.MonoidalIdeal C)
    {G : C ⥤ A} {F : B ⥤ A} {L : C ⥤ B}
    (hG : ∀ (x y : C) (f₁ f₂ : x ⟶ y), I.rel f₁ f₂ → G.map f₁ = G.map f₂)
    (hL : ∀ (x y : C) (f₁ f₂ : x ⟶ y), I.rel f₁ f₂ → L.map f₁ = L.map f₂)
    {η : G ⟶ L ⋙ F} (hη : IsRelativeUnit G F L η)
    (hη_dom : IsRelativeUnit (CategoryTheory.Quotient.lift I.rel G hG) F
      (CategoryTheory.Quotient.lift I.rel L hL)
      (CategoryTheory.Quotient.natTransLift I.rel
        (F := CategoryTheory.Quotient.lift I.rel G hG)
        (G := CategoryTheory.Quotient.lift I.rel L hL ⋙ F) η))
    (c : C) (b : B) (g : G.obj c ⟶ F.obj b) :
    structuredArrowDescOfIsRelativeUnit hη_dom
        ((TauCeti.toMonoidalQuotient I).obj c) b g =
      structuredArrowDescOfIsRelativeUnit hη c b g := by
  apply structuredArrow_hom_ext_of_isRelativeUnit hη
  have hfac := structuredArrowDescOfIsRelativeUnit_fac hη_dom
    ((TauCeti.toMonoidalQuotient I).obj c) b g
  have hfac' := structuredArrowDescOfIsRelativeUnit_fac hη c b g
  exact hfac.trans hfac'.symm

end DomainDescent

end MonoidalQuotientDescent

section ConcreteWitnesses

private def twoTorsionMonoidalIdeal {R : Type} [CommRing R] (r : R) :
    TauCeti.MonoidalIdeal (ModuleCat.{0} R) where
  hom X Y :=
    { carrier := { f : X ⟶ Y | r • f = 0 }
      zero_mem' := smul_zero r
      add_mem' := fun {f g} hf hg ↦ by
        change r • (f + g) = 0
        change r • f = 0 at hf
        change r • g = 0 at hg
        rw [smul_add, hf, hg, add_zero]
      neg_mem' := fun {f} hf ↦ by
        change r • (-f) = 0
        change r • f = 0 at hf
        rw [smul_neg, hf, neg_zero] }
  comp_mem_left {X Y Z} f {g} hg := by
    change r • (f ≫ g) = 0
    change r • g = 0 at hg
    rw [← Linear.comp_smul, hg, Limits.comp_zero]
  comp_mem_right {X Y Z} {f} g hf := by
    change r • (f ≫ g) = 0
    change r • f = 0 at hf
    rw [← Linear.smul_comp, hf, Limits.zero_comp]
  whiskerLeft_mem W {X Y} {f} hf := by
    change r • (MonoidalCategory.whiskerLeft W f) = 0
    change r • f = 0 at hf
    rw [← MonoidalLinear.whiskerLeft_smul, hf, MonoidalPreadditive.whiskerLeft_zero]
  whiskerRight_mem {X Y} {f} W hf := by
    change r • (MonoidalCategory.whiskerRight f W) = 0
    change r • f = 0 at hf
    rw [← MonoidalLinear.smul_whiskerRight, hf, MonoidalPreadditive.zero_whiskerRight]

@[simp]
private lemma mem_twoTorsionMonoidalIdeal {R : Type} [CommRing R] (r : R)
    {X Y : ModuleCat.{0} R} {f : X ⟶ Y} :
    f ∈ (twoTorsionMonoidalIdeal r).hom X Y ↔ r • f = 0 :=
  Iff.rfl

/-- Positive nontrivial witness: extending and restricting scalars along `ZMod 8 →+* ZMod 4`
descends `IsRelativeUnit` across strictly intermediate `2`-torsion monoidal ideals `⊥ < K < ⊤`
and `⊥ < J < ⊤`, with nontrivial `2`-torsion quotient objects and factoring universal arrows. -/
theorem exists_nontrivial_relativeUnit_monoidalQuotient_witness :
    ∃ (C A B : Type 1)
      (_ : Category.{0} C) (_ : Category.{0} A) (_ : Category.{0} B)
      (_ : Preadditive A) (_ : MonoidalCategory.{0} A)
      (_ : Preadditive B) (_ : MonoidalCategory.{0} B)
      (G : C ⥤ A) (F : B ⥤ A) (L : C ⥤ B)
      (_ : F.Additive)
      (J : TauCeti.MonoidalIdeal B) (K : TauCeti.MonoidalIdeal A)
      (hF : ∀ {X Y : B} {f : X ⟶ Y}, f ∈ J.hom X Y → F.map f ∈ K.hom (F.obj X) (F.obj Y))
      (η : G ⟶ L ⋙ F)
      (hη : IsRelativeUnit G F L η),
      ⊥ < J.toMorphismIdeal ∧ J.toMorphismIdeal < ⊤ ∧
      ⊥ < K.toMorphismIdeal ∧ K.toMorphismIdeal < ⊤ ∧
        ∃ hη_quot : IsRelativeUnit (G ⋙ TauCeti.toMonoidalQuotient K)
            (monoidalQuotientDescFunctor J K F hF)
            (L ⋙ TauCeti.toMonoidalQuotient J)
            (monoidalQuotientDescNatTrans J K hF η),
          ∃ (c : C) (b : B),
            𝟙 ((TauCeti.toMonoidalQuotient K).obj (G.obj c)) ≠ 0 ∧
            (2 : ℕ) • 𝟙 ((TauCeti.toMonoidalQuotient K).obj (G.obj c)) = 0 ∧
            𝟙 ((TauCeti.toMonoidalQuotient J).obj b) ≠ 0 ∧
            (2 : ℕ) • 𝟙 ((TauCeti.toMonoidalQuotient J).obj b) = 0 ∧
            (∀ (g : G.obj c ⟶ F.obj b),
              structuredArrowDescOfIsRelativeUnit hη_quot c
                  ((TauCeti.toMonoidalQuotient J).obj b)
                  ((TauCeti.toMonoidalQuotient K).map g) =
                (TauCeti.toMonoidalQuotient J).map
                  (structuredArrowDescOfIsRelativeUnit hη c b g)) ∧
            (∃ (g : G.obj c ⟶ F.obj b),
              (TauCeti.toMonoidalQuotient J).map
                (structuredArrowDescOfIsRelativeUnit hη c b g) ≠ 0) := by
  let π : ZMod 8 →+* ZMod 4 := ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)
  let A := ModuleCat.{0} (ZMod 8)
  let B := ModuleCat.{0} (ZMod 4)
  let F : B ⥤ A := ModuleCat.restrictScalars.{0} π
  let L : A ⥤ B := ModuleCat.extendScalars.{0, 0, 0} π
  let G : A ⥤ A := 𝟭 A
  let adj := ModuleCat.extendRestrictScalarsAdj.{0, 0, 0} π
  let η : G ⟶ L ⋙ F := adj.unit
  have hη : IsRelativeUnit G F L η := by
    rw [isRelativeUnit_iff]
    intro x b
    have heq : (fun k : L.obj x ⟶ b ↦ η.app x ≫ F.map k) = adj.homEquiv x b := by
      funext k
      exact (adj.homEquiv_unit (X := x) (Y := b) (f := k)).symm
    rw [heq]
    exact (adj.homEquiv x b).bijective
  let K : TauCeti.MonoidalIdeal A := twoTorsionMonoidalIdeal (2 : ZMod 8)
  let J : TauCeti.MonoidalIdeal B := twoTorsionMonoidalIdeal (2 : ZMod 4)
  have hF : ∀ {X Y : B} {f : X ⟶ Y}, f ∈ J.hom X Y → F.map f ∈ K.hom (F.obj X) (F.obj Y) := by
    intro X Y f hf
    rw [mem_twoTorsionMonoidalIdeal] at hf ⊢
    ext x
    have hsm : ((2 : ZMod 8) • F.map f) x = ((2 : ZMod 4) • f) x := by
      change (π 2) • f x = (2 : ZMod 4) • f x
      have h2 : π 2 = (2 : ZMod 4) := by decide
      rw [h2]
    have hf0 := congrArg (fun φ : X ⟶ Y ↦ φ x) hf
    change ((2 : ZMod 4) • f) x = 0 at hf0
    exact hsm.trans hf0
  let M4 : B := ModuleCat.of (ZMod 4) (ZMod 4)
  have hidJ_not_mem : 𝟙 M4 ∉ J.hom M4 M4 := by
    intro h
    rw [mem_twoTorsionMonoidalIdeal] at h
    have h1 := congrArg (fun φ : M4 ⟶ M4 ↦ φ (1 : ZMod 4)) h
    change (2 : ZMod 4) = 0 at h1
    exact (by decide : (2 : ZMod 4) ≠ 0) h1
  have h2idJ_mem : (2 : ZMod 4) • 𝟙 M4 ∈ J.hom M4 M4 := by
    rw [mem_twoTorsionMonoidalIdeal, smul_smul]
    have h4 : (2 : ZMod 4) * 2 = 0 := by decide
    rw [h4, zero_smul]
  have h2idJ_ne : (2 : ZMod 4) • 𝟙 M4 ≠ 0 := by
    intro h
    have h1 := congrArg (fun φ : M4 ⟶ M4 ↦ φ (1 : ZMod 4)) h
    change (2 : ZMod 4) = 0 at h1
    exact (by decide : (2 : ZMod 4) ≠ 0) h1
  have hBotLtJ : (⊥ : TauCeti.MorphismIdeal B) < J.toMorphismIdeal := by
    refine lt_of_le_of_ne bot_le ?_
    intro hEq
    have hmem : (2 : ZMod 4) • 𝟙 M4 ∈ (⊥ : TauCeti.MorphismIdeal B).hom M4 M4 := by
      rw [hEq]
      exact h2idJ_mem
    exact h2idJ_ne (TauCeti.MorphismIdeal.mem_bot.mp hmem)
  have hJLtTop : J.toMorphismIdeal < (⊤ : TauCeti.MorphismIdeal B) := by
    refine lt_of_le_of_ne le_top ?_
    intro hEq
    have hmem : 𝟙 M4 ∈ J.hom M4 M4 := by
      rw [hEq]
      exact TauCeti.MorphismIdeal.mem_top (𝟙 M4)
    exact hidJ_not_mem hmem
  let c : A := F.obj M4
  have hidK_not_mem : 𝟙 c ∉ K.hom c c := by
    intro h
    rw [mem_twoTorsionMonoidalIdeal] at h
    have h1 := congrArg (fun φ : c ⟶ c ↦ φ (1 : ZMod 4)) h
    have hsm : ((2 : ZMod 8) • 𝟙 c) (1 : ZMod 4) = (2 : ZMod 4) := by
      change π 2 * (1 : ZMod 4) = (2 : ZMod 4)
      decide
    rw [hsm] at h1
    exact (by decide : (2 : ZMod 4) ≠ 0) h1
  have h2idK_mem : (2 : ℕ) • 𝟙 c ∈ K.hom c c := by
    rw [mem_twoTorsionMonoidalIdeal, ← Nat.cast_smul_eq_nsmul (ZMod 8) 2 (𝟙 c), smul_smul]
    have h4 : (2 : ZMod 8) * ((2 : ℕ) : ZMod 8) = 4 := by decide
    rw [h4]
    ext x
    change (4 : ZMod 8) • x = 0
    rw [ModuleCat.restrictScalars.smul_def (f := π)]
    have hπ4 : π 4 = 0 := by decide
    rw [hπ4, zero_smul]
    rfl
  have h2idK_ne : (2 : ℕ) • 𝟙 c ≠ 0 := by
    intro h
    have h1 := congrArg (fun φ : c ⟶ c ↦ φ (1 : ZMod 4)) h
    change (2 : ℕ) • (1 : ZMod 4) = 0 at h1
    exact (by decide : (2 : ℕ) • (1 : ZMod 4) ≠ 0) h1
  have hBotLtK : (⊥ : TauCeti.MorphismIdeal A) < K.toMorphismIdeal := by
    refine lt_of_le_of_ne bot_le ?_
    intro hEq
    have hmem : (2 : ℕ) • 𝟙 c ∈ (⊥ : TauCeti.MorphismIdeal A).hom c c := by
      rw [hEq]
      exact h2idK_mem
    exact h2idK_ne (TauCeti.MorphismIdeal.mem_bot.mp hmem)
  have hKLtTop : K.toMorphismIdeal < (⊤ : TauCeti.MorphismIdeal A) := by
    refine lt_of_le_of_ne le_top ?_
    intro hEq
    have hmem : 𝟙 c ∈ K.hom c c := by
      rw [hEq]
      exact TauCeti.MorphismIdeal.mem_top (𝟙 c)
    exact hidK_not_mem hmem
  have hReflect : ∀ (x : A) (b : B) (k : L.obj x ⟶ b),
      η.app x ≫ F.map k ∈ K.hom (G.obj x) (F.obj b) → k ∈ J.hom (L.obj x) b := by
    intro x b k hk
    rw [mem_twoTorsionMonoidalIdeal] at hk ⊢
    let _ := π.toAlgebra
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    have hkm := congrArg (fun φ : x ⟶ F.obj b ↦ φ m) hk
    have hηm : η.app x m = (1 : ZMod 4) ⊗ₜ[ZMod 8] m :=
      ModuleCat.extendRestrictScalarsAdj_unit_app_apply π x m
    have hlhs : ((2 : ZMod 8) • (η.app x ≫ F.map k)) m =
        ((2 : ZMod 4) • k) ((1 : ZMod 4) ⊗ₜ[ZMod 8] m) := by
      change (2 : ZMod 8) • ((F.map k) (η.app x m)) =
        (2 : ZMod 4) • k ((1 : ZMod 4) ⊗ₜ[ZMod 8] m)
      rw [ModuleCat.restrictScalars.smul_def (f := π), hηm]
      have h2 : π 2 = (2 : ZMod 4) := by decide
      rw [h2]
      rfl
    rw [hlhs] at hkm
    exact hkm
  have hη_quot := isRelativeUnit_monoidalQuotient_desc J K hF hη hReflect
  have hidQK : 𝟙 ((TauCeti.toMonoidalQuotient K).obj (G.obj c)) ≠ 0 := by
    intro h
    rw [← Functor.map_id,
      TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff K.toMorphismIdeal] at h
    exact hidK_not_mem h
  have h2idQK : (2 : ℕ) • 𝟙 ((TauCeti.toMonoidalQuotient K).obj (G.obj c)) = 0 := by
    rw [← Functor.map_id, ← Functor.map_nsmul,
      TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff K.toMorphismIdeal]
    exact h2idK_mem
  have hidQJ : 𝟙 ((TauCeti.toMonoidalQuotient J).obj M4) ≠ 0 := by
    intro h
    rw [← Functor.map_id,
      TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff J.toMorphismIdeal] at h
    exact hidJ_not_mem h
  have h2idQJ : (2 : ℕ) • 𝟙 ((TauCeti.toMonoidalQuotient J).obj M4) = 0 := by
    rw [← Functor.map_id, ← Functor.map_nsmul,
      TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff J.toMorphismIdeal]
    rw [← Nat.cast_smul_eq_nsmul (ZMod 4) 2 (𝟙 M4)]
    exact h2idJ_mem
  have hfacAll : ∀ (g : G.obj c ⟶ F.obj M4),
      structuredArrowDescOfIsRelativeUnit hη_quot c
          ((TauCeti.toMonoidalQuotient J).obj M4) ((TauCeti.toMonoidalQuotient K).map g) =
        (TauCeti.toMonoidalQuotient J).map (structuredArrowDescOfIsRelativeUnit hη c M4 g) :=
    fun g ↦ structuredArrowDesc_monoidalQuotient_map J K hF hη hη_quot c M4 g
  have hnonzeroDesc :
      (TauCeti.toMonoidalQuotient J).map
        (structuredArrowDescOfIsRelativeUnit hη c M4 (𝟙 c)) ≠ 0 := by
    intro hzero
    rw [TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff J.toMorphismIdeal] at hzero
    have hmem : η.app c ≫ F.map (structuredArrowDescOfIsRelativeUnit hη c M4 (𝟙 c)) ∈
        K.hom (G.obj c) (F.obj M4) := K.comp_mem_left (η.app c) (hF hzero)
    exact hidK_not_mem (by rwa [structuredArrowDescOfIsRelativeUnit_fac] at hmem)
  exact ⟨A, A, B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, G, F, L, inferInstance, J, K, hF, η, hη,
    hBotLtJ, hJLtTop, hBotLtK, hKLtTop, hη_quot, c, M4,
    hidQK, h2idQK, hidQJ, h2idQJ, hfacAll, ⟨𝟙 c, hnonzeroDesc⟩⟩

/-- Negative sharpness witness: along `ZMod 4 →+* ZMod 2`, taking `K' = 2`-torsion on
`ModuleCat.{0} (ZMod 4)` (`⊥ < K' < ⊤`) and `J' = ⊥` on `ModuleCat.{0} (ZMod 2)`, ideal
compatibility holds, yet ideal reflection fails and `IsRelativeUnit` fails to descend. -/
theorem exists_relativeUnit_monoidalQuotient_desc_failure_witness :
    ∃ (C A B : Type 1)
      (_ : Category.{0} C) (_ : Category.{0} A) (_ : Category.{0} B)
      (_ : Preadditive A) (_ : MonoidalCategory.{0} A)
      (_ : Preadditive B) (_ : MonoidalCategory.{0} B)
      (G : C ⥤ A) (F : B ⥤ A) (L : C ⥤ B)
      (_ : F.Additive)
      (J : TauCeti.MonoidalIdeal B) (K : TauCeti.MonoidalIdeal A)
      (hF : ∀ {X Y : B} {f : X ⟶ Y}, f ∈ J.hom X Y → F.map f ∈ K.hom (F.obj X) (F.obj Y))
      (η : G ⟶ L ⋙ F),
      IsRelativeUnit G F L η ∧
      ⊥ < K.toMorphismIdeal ∧ K.toMorphismIdeal < ⊤ ∧
      (∃ (c : C) (b : B) (k : L.obj c ⟶ b),
        η.app c ≫ F.map k ∈ K.hom (G.obj c) (F.obj b) ∧ k ∉ J.hom (L.obj c) b) ∧
      ¬ IsRelativeUnit (G ⋙ TauCeti.toMonoidalQuotient K)
          (monoidalQuotientDescFunctor J K F hF)
          (L ⋙ TauCeti.toMonoidalQuotient J)
          (monoidalQuotientDescNatTrans J K hF η) := by
  let π' : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
  let A' := ModuleCat.{0} (ZMod 4)
  let B' := ModuleCat.{0} (ZMod 2)
  let F' : B' ⥤ A' := ModuleCat.restrictScalars.{0} π'
  let L' : A' ⥤ B' := ModuleCat.extendScalars.{0, 0, 0} π'
  let G' : A' ⥤ A' := 𝟭 A'
  let adj' := ModuleCat.extendRestrictScalarsAdj.{0, 0, 0} π'
  let η' : G' ⟶ L' ⋙ F' := adj'.unit
  have hη' : IsRelativeUnit G' F' L' η' := by
    rw [isRelativeUnit_iff]
    intro x b
    have heq : (fun k : L'.obj x ⟶ b ↦ η'.app x ≫ F'.map k) = adj'.homEquiv x b := by
      funext k
      exact (adj'.homEquiv_unit (X := x) (Y := b) (f := k)).symm
    rw [heq]
    exact (adj'.homEquiv x b).bijective
  let K' : TauCeti.MonoidalIdeal A' := twoTorsionMonoidalIdeal (2 : ZMod 4)
  let J' : TauCeti.MonoidalIdeal B' :=
    { toMorphismIdeal := ⊥
      whiskerLeft_mem := fun W {X Y f} hf ↦ by
        rw [TauCeti.MorphismIdeal.mem_bot] at hf ⊢
        rw [hf, MonoidalPreadditive.whiskerLeft_zero]
      whiskerRight_mem := fun {X Y f} W hf ↦ by
        rw [TauCeti.MorphismIdeal.mem_bot] at hf ⊢
        rw [hf, MonoidalPreadditive.zero_whiskerRight] }
  have hF' : ∀ {X Y : B'} {f : X ⟶ Y},
      f ∈ J'.hom X Y → F'.map f ∈ K'.hom (F'.obj X) (F'.obj Y) := by
    intro X Y f hf
    have hf0 : f = 0 := TauCeti.MorphismIdeal.mem_bot.mp hf
    rw [hf0, F'.map_zero]
    exact zero_mem _
  let M4 : A' := ModuleCat.of (ZMod 4) (ZMod 4)
  have hidK'_not_mem : 𝟙 M4 ∉ K'.hom M4 M4 := by
    intro h
    rw [mem_twoTorsionMonoidalIdeal] at h
    have h1 := congrArg (fun φ : M4 ⟶ M4 ↦ φ (1 : ZMod 4)) h
    change (2 : ZMod 4) = 0 at h1
    exact (by decide : (2 : ZMod 4) ≠ 0) h1
  have h2idK'_mem : (2 : ZMod 4) • 𝟙 M4 ∈ K'.hom M4 M4 := by
    rw [mem_twoTorsionMonoidalIdeal, smul_smul]
    have h4 : (2 : ZMod 4) * 2 = 0 := by decide
    rw [h4, zero_smul]
  have h2idK'_ne : (2 : ZMod 4) • 𝟙 M4 ≠ 0 := by
    intro h
    have h1 := congrArg (fun φ : M4 ⟶ M4 ↦ φ (1 : ZMod 4)) h
    change (2 : ZMod 4) = 0 at h1
    exact (by decide : (2 : ZMod 4) ≠ 0) h1
  have hBotLtK' : (⊥ : TauCeti.MorphismIdeal A') < K'.toMorphismIdeal := by
    refine lt_of_le_of_ne bot_le ?_
    intro hEq
    have hmem : (2 : ZMod 4) • 𝟙 M4 ∈ (⊥ : TauCeti.MorphismIdeal A').hom M4 M4 := by
      rw [hEq]
      exact h2idK'_mem
    exact h2idK'_ne (TauCeti.MorphismIdeal.mem_bot.mp hmem)
  have hK'LtTop : K'.toMorphismIdeal < (⊤ : TauCeti.MorphismIdeal A') := by
    refine lt_of_le_of_ne le_top ?_
    intro hEq
    have hmem : 𝟙 M4 ∈ K'.hom M4 M4 := by
      rw [hEq]
      exact TauCeti.MorphismIdeal.mem_top (𝟙 M4)
    exact hidK'_not_mem hmem
  let M2 : B' := ModuleCat.of (ZMod 2) (ZMod 2)
  let p : G'.obj M4 ⟶ F'.obj M2 := ModuleCat.ofHom (Y := F'.obj M2)
    { toFun := fun x ↦ π' x
      map_add' := fun x y ↦ π'.map_add x y
      map_smul' := fun s x ↦ by
        change π' (s * x) = π' s * π' x
        exact π'.map_mul s x }
  let k : L'.obj M4 ⟶ M2 := (adj'.homEquiv M4 M2).symm p
  have hfac : η'.app M4 ≫ F'.map k = p := by
    have h1 : adj'.homEquiv M4 M2 k = η'.app M4 ≫ F'.map k :=
      adj'.homEquiv_unit (X := M4) (Y := M2) (f := k)
    exact h1.symm.trans ((adj'.homEquiv M4 M2).apply_symm_apply p)
  have hp_mem : η'.app M4 ≫ F'.map k ∈ K'.hom (G'.obj M4) (F'.obj M2) := by
    rw [hfac, mem_twoTorsionMonoidalIdeal]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (2 : ZMod 4) • p x = 0
    rw [ModuleCat.restrictScalars.smul_def (f := π')]
    have hπ2 : π' 2 = 0 := by decide
    change π' 2 • p x = 0
    rw [hπ2, zero_smul]
  have hk_not_mem : k ∉ J'.hom (L'.obj M4) M2 := by
    intro hk0
    change k ∈ (⊥ : TauCeti.MorphismIdeal B').hom (L'.obj M4) M2 at hk0
    rw [TauCeti.MorphismIdeal.mem_bot] at hk0
    have hp0 : p = 0 := by
      rw [← hfac, hk0, F'.map_zero, Limits.comp_zero]
    have hp1 := congrArg (fun φ : G'.obj M4 ⟶ F'.obj M2 ↦ φ (1 : ZMod 4)) hp0
    change π' 1 = 0 at hp1
    exact (by decide : π' 1 ≠ 0) hp1
  have hNotRel : ¬ IsRelativeUnit (G' ⋙ TauCeti.toMonoidalQuotient K')
      (monoidalQuotientDescFunctor J' K' F' hF')
      (L' ⋙ TauCeti.toMonoidalQuotient J')
      (monoidalQuotientDescNatTrans J' K' hF' η') := by
    intro hquot
    have hRefl := (isRelativeUnit_monoidalQuotient_desc_iff J' K' hF' hη').mp hquot
    exact hk_not_mem (hRefl M4 M2 k hp_mem)
  exact ⟨A', A', B', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, G', F', L', inferInstance, J', K', hF', η', hη',
    hBotLtK', hK'LtTop, ⟨M4, M2, k, hp_mem, hk_not_mem⟩, hNotRel⟩

end ConcreteWitnesses

end CategoryTheory.AInfMonoidalRelAdjInterop
