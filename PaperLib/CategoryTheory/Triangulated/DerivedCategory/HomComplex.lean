module

public import Mathlib.Algebra.Homology.CochainComplexMinus
public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective

import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
import Mathlib.CategoryTheory.Localization.DerivabilityStructure.OfLocalizedEquivalences

/-!
# Total Hom-Complex Functoriality, Projective Derivability, and $D^-(\mathcal{A})$ Localization

This module develops the homological-algebra infrastructure underlying the derived $\mathrm{RHom}$
bifunctor: the bifunctorial action, bounded-below stability, and quasi-isomorphism invariance of
`CochainComplex.HomComplex`, the opposite-category duality between bounded-above projective
complexes in $\mathcal{A}$ and bounded-below injective complexes in $\mathcal{A}^{\mathrm{op}}$,
the projective left derivability structure and bounded-above projective resolutions on
`CochainComplex.Minus A`, and the localization universal property of `DerivedCategory.Minus A`
(Weibel, *An Introduction to Homological Algebra*, Ch. 10; Kahn–Maltsiniotis,
*Structures de dérivabilité*).

## Main definitions

- `PaperLib.CochainComplex.HomComplex.map`: bifunctorial action of `HomComplex` on morphisms of
  cochain complexes.
- `PaperLib.CategoryTheory.ProjectiveObject`, `PaperLib.CategoryTheory.ProjectiveObject.ι`,
  `PaperLib.CategoryTheory.ProjectiveObject.opEquivalenceInjectiveObject`: full subcategory of
  projective objects and its opposite equivalence with injective objects in
  $\mathcal{A}^{\mathrm{op}}$.
- `PaperLib.CochainComplex.Minus.opEquivalencePlus`,
  `PaperLib.CochainComplex.Minus.localizerMorphism`: opposite duality between bounded-above and
  bounded-below cochain complexes and the projective localizer morphism on `CochainComplex.Minus A`.
- `PaperLib.DerivedCategory.opEquivalence`, `PaperLib.DerivedCategory.opEquivalenceCompQIso`,
  `PaperLib.DerivedCategory.Minus.Q`, `PaperLib.DerivedCategory.Minus.QCompιIso`,
  `PaperLib.DerivedCategory.Minus.opEquivalencePlus`: opposite duality of derived categories and
  the localization functor `CochainComplex.Minus A ⥤ DerivedCategory.Minus A`.

## Main results

- `PaperLib.CochainComplex.HomComplex.map_f_apply`,
  `PaperLib.CochainComplex.HomComplex.map_f_apply_v`,
  `PaperLib.CochainComplex.HomComplex.map_id`, `PaperLib.CochainComplex.HomComplex.map_comp`,
  `PaperLib.CochainComplex.HomComplex.map_zero_left`,
  `PaperLib.CochainComplex.HomComplex.map_zero_right`,
  `PaperLib.CochainComplex.HomComplex.map_add_left`,
  `PaperLib.CochainComplex.HomComplex.map_add_right`,
  `PaperLib.CochainComplex.HomComplex.isStrictlyGE_of_isStrictlyLE_of_isStrictlyGE`,
  `PaperLib.CochainComplex.HomComplex.quasiIso_map`: functoriality, bounded-below stability, and
  quasi-isomorphism invariance of `HomComplex`.
- `PaperLib.CochainComplex.isStrictlyGE_opEquivalence_obj_iff`,
  `PaperLib.CochainComplex.isStrictlyLE_opEquivalence_inverse_obj_iff`,
  `PaperLib.CochainComplex.quasiIso_opEquivalence_map_iff`,
  `PaperLib.CochainComplex.Minus.instIsLeftDerivabilityStructureLocalizerMorphism`,
  `PaperLib.CochainComplex.Minus.exists_quasiIso_projective`: projective left derivability
  structure on `CochainComplex.Minus A` and existence of bounded-above projective resolutions.
- `PaperLib.DerivedCategory.instIsLocalizationOpEquivInvCompQ`,
  `PaperLib.DerivedCategory.isGE_opEquivalence_obj_iff`,
  `PaperLib.DerivedCategory.Minus.instIsLocalizationQ`: localization universal property of
  `DerivedCategory.Minus A`.

## References

- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics **38**, Cambridge University Press, 1994, `doi:10.1017/cbo9781139644136`.
- B. Kahn and G. Maltsiniotis, *Structures de dérivabilité*, Adv. Math. **218** (2008),
  1286–1318, `doi:10.1016/j.aim.2008.03.010`.
- M. Kashiwara and P. Schapira, *Categories and Sheaves*, Grundlehren der mathematischen
  Wissenschaften **332**, Springer, 2006, `doi:10.1007/3-540-27950-4`.
- J.-L. Verdier, *Des catégories dérivées des catégories abéliennes*, Astérisque **239** (1996).
-/

public section

open CategoryTheory Limits Opposite

universe w w' v u

namespace PaperLib

/-! ### Functoriality, Boundedness, and Quasi-Isomorphism Invariance of `HomComplex` -/

namespace CochainComplex

open _root_.CochainComplex

namespace HomComplex

open _root_.CochainComplex.HomComplex

section Preadditive

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- The bifunctorial action of `HomComplex` on morphisms of cochain complexes: precomposition
in the contravariant first variable and postcomposition in the covariant second variable. -/
@[expose]
def map {F₁ F₂ G₁ G₂ : CochainComplex A ℤ} (f : F₂ ⟶ F₁) (g : G₁ ⟶ G₂) :
    HomComplex F₁ G₁ ⟶ HomComplex F₂ G₂ where
  f n := AddCommGrpCat.ofHom
    { toFun := fun z ↦
        ((Cochain.ofHom f).comp z (zero_add n)).comp (Cochain.ofHom g) (add_zero n)
      map_zero' := by simp only [Cochain.comp_zero, Cochain.zero_comp]
      map_add' := fun x y ↦ by
        simp only [Cochain.comp_add, Cochain.add_comp,
          Cochain.comp_assoc_of_first_is_zero_cochain] }
  comm' i j hij := by
    rw [ComplexShape.up_Rel] at hij
    subst hij
    ext z : 2
    dsimp [HomComplex, HomComplex.δ_hom]
    rw [δ_comp_zero_cochain _ _ (i + 1) rfl, δ_zero_cochain_comp _ _ (i + 1) rfl]
    simp only [δ_ofHom, Cochain.comp_zero, Cochain.zero_comp, smul_zero, add_zero,
      Cochain.comp_assoc_of_first_is_zero_cochain, zero_add]

/-- Degree-`n` action of `HomComplex.map f g` on an `n`-cochain `z`. -/
lemma map_f_apply {F₁ F₂ G₁ G₂ : CochainComplex A ℤ} (f : F₂ ⟶ F₁) (g : G₁ ⟶ G₂)
    (n : ℤ) (z : Cochain F₁ G₁ n) :
    ((map f g).f n) z =
      ((Cochain.ofHom f).comp z (zero_add n)).comp (Cochain.ofHom g) (add_zero n) :=
  rfl

/-- Componentwise `(p, q)` formula for `HomComplex.map f g` acting on an `n`-cochain `z`. -/
lemma map_f_apply_v {F₁ F₂ G₁ G₂ : CochainComplex A ℤ} (f : F₂ ⟶ F₁) (g : G₁ ⟶ G₂)
    (n : ℤ) (z : Cochain F₁ G₁ n) (p q : ℤ) (hpq : p + n = q) :
    (((map f g).f n) z).v p q hpq = f.f p ≫ z.v p q hpq ≫ g.f q := by
  rw [map_f_apply, Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v,
    Cochain.ofHom_v, Cochain.ofHom_v, Category.assoc]

/-- Identity law for the bifunctorial action `HomComplex.map`. -/
@[simp]
lemma map_id (F G : CochainComplex A ℤ) : map (𝟙 F) (𝟙 G) = 𝟙 (HomComplex F G) := by
  apply HomologicalComplex.Hom.ext; funext n; apply ConcreteCategory.hom_ext
  intro z; apply Cochain.ext; intro p q hpq; simp [map]

/-- Contravariant-covariant composition law for `HomComplex.map`. -/
lemma map_comp {F₁ F₂ F₃ G₁ G₂ G₃ : CochainComplex A ℤ}
    (f₁ : F₂ ⟶ F₁) (f₂ : F₃ ⟶ F₂) (g₁ : G₁ ⟶ G₂) (g₂ : G₂ ⟶ G₃) :
    map (f₂ ≫ f₁) (g₁ ≫ g₂) = map f₁ g₁ ≫ map f₂ g₂ := by
  apply HomologicalComplex.Hom.ext; funext n; apply ConcreteCategory.hom_ext
  intro z; apply Cochain.ext; intro p q hpq
  simp [map, Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v, Cochain.ofHom_v]

/-- Left zero-preservation law for `HomComplex.map`. -/
@[simp]
lemma map_zero_left {F₁ F₂ G₁ G₂ : CochainComplex A ℤ} (g : G₁ ⟶ G₂) : map (0 : F₂ ⟶ F₁) g = 0 := by
  apply HomologicalComplex.Hom.ext; funext n; apply ConcreteCategory.hom_ext
  intro z; apply Cochain.ext; intro p q hpq; simp [map]

/-- Right zero-preservation law for `HomComplex.map`. -/
@[simp]
lemma map_zero_right {F₁ F₂ G₁ G₂ : CochainComplex A ℤ} (f : F₂ ⟶ F₁) :
    map f (0 : G₁ ⟶ G₂) = 0 := by
  apply HomologicalComplex.Hom.ext; funext n; apply ConcreteCategory.hom_ext
  intro z; apply Cochain.ext; intro p q hpq; simp [map]

/-- Left additivity of `HomComplex.map`. -/
lemma map_add_left {F₁ F₂ G₁ G₂ : CochainComplex A ℤ} (f₁ f₂ : F₂ ⟶ F₁) (g : G₁ ⟶ G₂) :
    map (f₁ + f₂) g = map f₁ g + map f₂ g := by
  apply HomologicalComplex.Hom.ext; funext n; apply ConcreteCategory.hom_ext
  intro z; apply Cochain.ext; intro p q hpq; simp [map]

/-- Right additivity of `HomComplex.map`. -/
lemma map_add_right {F₁ F₂ G₁ G₂ : CochainComplex A ℤ} (f : F₂ ⟶ F₁) (g₁ g₂ : G₁ ⟶ G₂) :
    map f (g₁ + g₂) = map f g₁ + map f g₂ := by
  apply HomologicalComplex.Hom.ext; funext n; apply ConcreteCategory.hom_ext
  intro z; apply Cochain.ext; intro p q hpq; simp [map]

/-- If `K` is bounded above by `N` (`IsStrictlyLE N`) and `L` is bounded below by `M`
(`IsStrictlyGE M`), then `HomComplex K L` is bounded below by `M - N`. -/
scoped instance isStrictlyGE_of_isStrictlyLE_of_isStrictlyGE
    (K L : CochainComplex A ℤ) (N M : ℤ) [K.IsStrictlyLE N] [L.IsStrictlyGE M] :
    (HomComplex K L).IsStrictlyGE (M - N) := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro n hn
  rw [IsZero.iff_id_eq_zero]
  ext z : 2
  apply Cochain.ext
  intro p q hpq
  by_cases hp : N < p
  · exact (K.isZero_of_isStrictlyLE N p hp).eq_of_src _ _
  · exact (L.isZero_of_isStrictlyGE M q (by omega)).eq_of_tgt _ _

end Preadditive

section Abelian

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- If `f : F₂ ⟶ F₁` and `g : G₁ ⟶ G₂` are quasi-isomorphisms and each pair `(F₁, G₁)` and
`(F₂, G₂)` has either a `K`-projective source or a `K`-injective target, then
`HomComplex.map f g : HomComplex F₁ G₁ ⟶ HomComplex F₂ G₂` is a quasi-isomorphism. -/
lemma quasiIso_map {F₁ F₂ G₁ G₂ : CochainComplex A ℤ}
    (f : F₂ ⟶ F₁) (g : G₁ ⟶ G₂) [QuasiIso f] [QuasiIso g]
    (h₁ : CochainComplex.IsKProjective F₁ ∨ CochainComplex.IsKInjective G₁)
    (h₂ : CochainComplex.IsKProjective F₂ ∨ CochainComplex.IsKInjective G₂) :
    QuasiIso (HomComplex.map f g) := by
  let := HasDerivedCategory.standard A
  constructor
  intro n
  rw [quasiIsoAt_iff]
  let L₁ := HomComplex.leftHomologyData F₁ G₁ n
  let L₂ := HomComplex.leftHomologyData F₂ G₂ n
  let φ : (HomComplex F₁ G₁).sc n ⟶ (HomComplex F₂ G₂).sc n :=
    (HomologicalComplex.shortComplexFunctor AddCommGrpCat (ComplexShape.up ℤ) n).map
      (HomComplex.map f g)
  rw [ShortComplex.quasiIso_iff_isIso_leftHomologyMap' φ L₁ L₂]
  apply (ConcreteCategory.isIso_iff_bijective (ShortComplex.leftHomologyMap' φ L₁ L₂)).mpr
  have hQh₁ : Function.Bijective (DerivedCategory.Qh.map :
      ((HomotopyCategory.quotient A (.up ℤ)).obj F₁ ⟶
        (HomotopyCategory.quotient A (.up ℤ)).obj (G₁⟦n⟧)) → _) := by
    rcases h₁ with hF₁ | hG₁
    · exact CochainComplex.IsKProjective.Qh_map_bijective F₁ _
    · exact CochainComplex.IsKInjective.Qh_map_bijective _ (G₁⟦n⟧)
  have hQh₂ : Function.Bijective (DerivedCategory.Qh.map :
      ((HomotopyCategory.quotient A (.up ℤ)).obj F₂ ⟶
        (HomotopyCategory.quotient A (.up ℤ)).obj (G₂⟦n⟧)) → _) := by
    rcases h₂ with hF₂ | hG₂
    · exact CochainComplex.IsKProjective.Qh_map_bijective F₂ _
    · exact CochainComplex.IsKInjective.Qh_map_bijective _ (G₂⟦n⟧)
  have hqf : IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient A (.up ℤ)).map f)) := by
    have : IsIso (DerivedCategory.Q.map f) :=
      Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso A (.up ℤ)) f ‹_›
    exact IsIso.of_isIso_fac_right ((DerivedCategory.quotientCompQhIso A).hom.naturality f)
  have hqg :
      IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient A (.up ℤ)).map (g⟦n⟧'))) := by
    have : QuasiIso (g⟦n⟧') := inferInstance
    have : IsIso (DerivedCategory.Q.map (g⟦n⟧')) :=
      Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso A (.up ℤ)) (g⟦n⟧') ‹_›
    exact IsIso.of_isIso_fac_right ((DerivedCategory.quotientCompQhIso A).hom.naturality (g⟦n⟧'))
  have hfg_bij : Function.Bijective (fun ψ :
      DerivedCategory.Qh.obj ((HomotopyCategory.quotient A (.up ℤ)).obj F₁) ⟶
        DerivedCategory.Qh.obj ((HomotopyCategory.quotient A (.up ℤ)).obj (G₁⟦n⟧)) ↦
      DerivedCategory.Qh.map ((HomotopyCategory.quotient A (.up ℤ)).map f) ≫ ψ ≫
        DerivedCategory.Qh.map ((HomotopyCategory.quotient A (.up ℤ)).map (g⟦n⟧'))) :=
    (Iso.homCongr
      (asIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient A (.up ℤ)).map f))).symm
      (asIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient A (.up ℤ)).map (g⟦n⟧'))))
    ).bijective
  change Function.Bijective (fun x : CohomologyClass F₁ G₁ n ↦
    (ShortComplex.leftHomologyMap' φ L₁ L₂ :
      CohomologyClass F₁ G₁ n → CohomologyClass F₂ G₂ n) x)
  rw [← Function.Bijective.of_comp_iff'
    (hQh₂.comp (CohomologyClass.toHom_bijective F₂ G₂ n))]
  convert hfg_bij.comp (hQh₁.comp (CohomologyClass.toHom_bijective F₁ G₁ n)) using 1
  ext x
  obtain ⟨x, rfl⟩ := x.mk_surjective
  dsimp
  have hcyc : ShortComplex.cyclesMap' φ L₁ L₂ x =
      Cocycle.mk (((Cochain.ofHom f).comp x.1 (zero_add n)).comp (Cochain.ofHom g) (add_zero n))
        (n + 1) rfl (by
          rw [δ_comp_zero_cochain _ _ (n + 1) rfl, δ_zero_cochain_comp _ _ (n + 1) rfl]
          simp only [δ_ofHom, Cochain.comp_zero, Cocycle.δ_eq_zero, Cochain.zero_comp,
            smul_zero, add_zero]) := by
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (ShortComplex.cyclesMap'_i φ L₁ L₂) x
  have hπ : ShortComplex.leftHomologyMap' φ L₁ L₂ (CohomologyClass.mk x) =
      CohomologyClass.mk ((ShortComplex.cyclesMap' φ L₁ L₂) x) :=
    ConcreteCategory.congr_hom (ShortComplex.leftHomologyπ_naturality' φ L₁ L₂) x
  rw [hπ, hcyc, CohomologyClass.toHom_mk, CohomologyClass.toHom_mk,
    ← DerivedCategory.Qh.map_comp, ← DerivedCategory.Qh.map_comp,
    ← (HomotopyCategory.quotient A (.up ℤ)).map_comp,
    ← (HomotopyCategory.quotient A (.up ℤ)).map_comp]
  congr 2
  ext p : 2
  simp only [shiftFunctor_obj_X', Cocycle.equivHomShift,
    Cochain.comp_assoc_of_first_is_zero_cochain, AddEquiv.symm_trans_apply, AddEquiv.symm_symm,
    Cocycle.rightShiftAddEquiv_apply, Cocycle.equivHom_symm_apply, Cocycle.homOf_f,
    Cocycle.rightShift_coe, Cocycle.mk_coe,
    Cochain.rightShift_v _ n 0 (zero_add n) p p (add_zero p) (p + n) rfl,
    Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Cochain.comp_zero_cochain_v,
    shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_inv, Category.comp_id,
    HomologicalComplex.comp_f, shiftFunctor_map_f']

end Abelian

end HomComplex

end CochainComplex

/-! ### Projective Objects, Duality, and Projective Derivability Structure -/

namespace CategoryTheory

open ZeroObject

variable (C : Type u) [Category.{v} C]

/-- The full subcategory of projective objects in a category `C`, dual to `InjectiveObject C`. -/
abbrev ProjectiveObject : Type u := ObjectProperty.FullSubcategory (isProjective C)

namespace ProjectiveObject

/-- Zero objects are projective, so `isProjective C` contains a zero object. -/
scoped instance [HasZeroMorphisms C] [HasZeroObject C] : (isProjective C).ContainsZero where
  exists_zero := ⟨0, by simp [IsZero.iff_id_eq_zero], Projective.zero_projective⟩

/-- The inclusion `ProjectiveObject C ⥤ C` of the full subcategory of projective objects. -/
abbrev ι : ProjectiveObject C ⥤ C := ObjectProperty.ι _

/-- The image of an object of `ProjectiveObject C` under `ProjectiveObject.ι C` is projective. -/
scoped instance (X : ProjectiveObject C) : Projective ((ι C).obj X) := X.2

/-- The underlying object `X.obj` of `X : ProjectiveObject C` is projective in `C`. -/
scoped instance (X : ProjectiveObject C) : Projective X.obj := X.2

/-- The opposite of the full subcategory of projective objects in `C` is canonically equivalent
to the full subcategory of injective objects in `Cᵒᵖ`. -/
@[expose, simps!]
def opEquivalenceInjectiveObject : (ProjectiveObject C)ᵒᵖ ≌ InjectiveObject Cᵒᵖ where
  functor :=
    { obj := fun X ↦ ⟨op X.unop.obj, inferInstance⟩
      map := fun f ↦ ObjectProperty.homMk f.unop.hom.op }
  inverse :=
    { obj := fun Y ↦ op ⟨Y.obj.unop, by have : Injective Y.obj := Y.property; infer_instance⟩
      map := fun f ↦ Quiver.Hom.op (ObjectProperty.homMk f.hom.unop) }
  unitIso := NatIso.ofComponents (fun X ↦ Iso.refl X) (fun _ ↦ by
    apply Quiver.Hom.unop_inj
    ext : 1
    simp)
  counitIso := NatIso.ofComponents (fun Y ↦ Iso.refl Y) (fun _ ↦ by ext : 1; simp)

end ProjectiveObject

end CategoryTheory

namespace CochainComplex

open _root_.CochainComplex PaperLib.CategoryTheory

section OpDuality

variable {C : Type u} [Category.{v} C]

/-- Opposite cochain duality `CochainComplex.opEquivalence C` exchanges strict upper bounds `n`
with strict lower bounds `-n`. -/
lemma isStrictlyGE_opEquivalence_obj_iff [HasZeroMorphisms C] (K : CochainComplex C ℤ) (n : ℤ) :
    ((opEquivalence C).functor.obj (op K)).IsStrictlyGE (-n) ↔ K.IsStrictlyLE n := by
  rw [CochainComplex.isStrictlyGE_iff, CochainComplex.isStrictlyLE_iff]
  constructor
  · intro h i hi
    have h0 : IsZero (op (K.X (-(-i)))) := h (-i) (by omega)
    rw [neg_neg] at h0
    exact h0.unop
  · intro h j hj
    exact (h (-j) (by omega)).op

/-- The inverse of `CochainComplex.opEquivalence C` exchanges strict lower bounds `n` with strict
upper bounds `-n`. -/
lemma isStrictlyLE_opEquivalence_inverse_obj_iff [HasZeroMorphisms C]
    (K : CochainComplex Cᵒᵖ ℤ) (n : ℤ) :
    ((opEquivalence C).inverse.obj K).unop.IsStrictlyLE (-n) ↔ K.IsStrictlyGE n := by
  rw [← isStrictlyGE_opEquivalence_obj_iff, neg_neg]
  have e := (opEquivalence C).counitIso.app K
  exact ⟨fun h ↦ @isStrictlyGE_of_iso _ _ _ _ _ e n h,
    fun h ↦ @isStrictlyGE_of_iso _ _ _ _ _ e.symm n h⟩

/-- In an abelian category, opposite cochain duality `CochainComplex.opEquivalence C` preserves
and reflects quasi-isomorphisms. -/
lemma quasiIso_opEquivalence_map_iff [Abelian C] {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    QuasiIso ((opEquivalence C).functor.map f.op) ↔ QuasiIso f := by
  rw [← HomologicalComplex.quasiIso_opFunctor_map_iff f]
  let e := ComplexShape.embeddingUpIntDownInt
  let g := (HomologicalComplex.opFunctor C (.up ℤ)).map f.op
  change QuasiIso ((e.restrictionFunctor Cᵒᵖ).map g) ↔ QuasiIso g
  have hAt : ∀ j : ℤ, QuasiIsoAt ((e.restrictionFunctor Cᵒᵖ).map g) j ↔ QuasiIsoAt g (-j) := by
    intro j
    have hprev : ((ComplexShape.up ℤ).symm).prev (-j) = -(j - 1) :=
      ComplexShape.prev_eq' _ (show (ComplexShape.up ℤ).Rel (-j) (-(j - 1)) by simp; omega)
    have hnext : ((ComplexShape.up ℤ).symm).next (-j) = -(j + 1) :=
      ComplexShape.next_eq' _ (show (ComplexShape.up ℤ).Rel (-(j + 1)) (-j) by simp)
    rw [quasiIsoAt_iff' _ (j - 1) j (j + 1) (by simp) (by simp),
      quasiIsoAt_iff' _ (-(j - 1)) (-j) (-(j + 1)) hprev hnext]
    refine ShortComplex.quasiIso_iff_of_arrow_mk_iso _ _ ?_
    refine Arrow.isoMk
      (HomologicalComplex.restriction.sc'Iso _ e (j - 1) j (j + 1) rfl rfl rfl hprev hnext)
      (HomologicalComplex.restriction.sc'Iso _ e (j - 1) j (j + 1) rfl rfl rfl hprev hnext) ?_
    refine ShortComplex.Hom.ext ?_ ?_ ?_ <;>
      exact (Category.id_comp (g.f _)).trans (Category.comp_id (g.f _)).symm
  constructor
  · intro h; rw [quasiIso_iff] at h ⊢; intro k; simpa only [neg_neg] using (hAt (-k)).1 (h (-k))
  · intro h; rw [quasiIso_iff] at h ⊢; intro j; exact (hAt j).2 (h (-j))

end OpDuality

namespace Minus

section Equivalence

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C]

/-- The duality equivalence `(CochainComplex.Minus C)ᵒᵖ ≌ CochainComplex.Plus Cᵒᵖ` induced by
`CochainComplex.opEquivalence C`. -/
@[expose, simps!]
noncomputable def opEquivalencePlus : (CochainComplex.Minus C)ᵒᵖ ≌ CochainComplex.Plus Cᵒᵖ where
  functor :=
    { obj := fun K ↦
        ⟨(opEquivalence C).functor.obj (op K.unop.obj), by
          obtain ⟨n, hn⟩ := K.unop.property
          exact ⟨-n, (isStrictlyGE_opEquivalence_obj_iff K.unop.obj n).2 hn⟩⟩
      map := fun f ↦ ObjectProperty.homMk ((opEquivalence C).functor.map f.unop.hom.op)
      map_id := fun _ ↦ by apply ObjectProperty.hom_ext; exact (opEquivalence C).functor.map_id _
      map_comp := fun _ _ ↦ by
        apply ObjectProperty.hom_ext; simp [Functor.map_comp] }
  inverse :=
    { obj := fun K ↦
        op ⟨((opEquivalence C).inverse.obj K.obj).unop, by
          obtain ⟨n, hn⟩ := K.property
          exact ⟨-n, (isStrictlyLE_opEquivalence_inverse_obj_iff K.obj n).2 hn⟩⟩
      map := fun f ↦
        Quiver.Hom.op (ObjectProperty.homMk ((opEquivalence C).inverse.map f.hom).unop)
      map_id := fun _ ↦ by
        apply Quiver.Hom.unop_inj; apply ObjectProperty.hom_ext
        exact congrArg Quiver.Hom.unop ((opEquivalence C).inverse.map_id _)
      map_comp := fun _ _ ↦ by
        apply Quiver.Hom.unop_inj; apply ObjectProperty.hom_ext
        exact congrArg Quiver.Hom.unop ((opEquivalence C).inverse.map_comp _ _) }
  unitIso := NatIso.ofComponents
    (fun K ↦ (ObjectProperty.isoMk _ ((opEquivalence C).unitIso.app (op K.unop.obj)).unop).op)
    (fun f ↦ by
      apply Quiver.Hom.unop_inj; apply ObjectProperty.hom_ext
      exact congrArg Quiver.Hom.unop ((opEquivalence C).unitIso.hom.naturality f.unop.hom.op))
  counitIso := NatIso.ofComponents
    (fun K ↦ ObjectProperty.isoMk _ ((opEquivalence C).counitIso.app K.obj))
    (fun f ↦ by
      apply ObjectProperty.hom_ext; exact (opEquivalence C).counitIso.hom.naturality f.hom)
  functor_unitIso_comp K := by
    apply ObjectProperty.hom_ext
    exact (opEquivalence C).functor_unitIso_comp (op K.unop.obj)

end Equivalence

section Multiplicative

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C] [CategoryWithHomology C]

/-- Quasi-isomorphisms in `CochainComplex.Minus C` form a multiplicative morphism property. -/
scoped instance : (CochainComplex.Minus.quasiIso C).IsMultiplicative := by
  dsimp [CochainComplex.Minus.quasiIso]; infer_instance

/-- Quasi-isomorphisms in `CochainComplex.Plus C` form a multiplicative morphism property. -/
scoped instance : (CochainComplex.Plus.quasiIso C).IsMultiplicative := by
  dsimp [CochainComplex.Plus.quasiIso]; infer_instance

end Multiplicative

section Derivability

open scoped ProjectiveObject

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- The localizer morphism (relative to quasi-isomorphisms) given by the inclusion functor
`CochainComplex.Minus (ProjectiveObject C) ⥤ CochainComplex.Minus C`. -/
@[expose, simps]
def localizerMorphism :
    LocalizerMorphism
      ((CochainComplex.Minus.quasiIso C).inverseImage (ProjectiveObject.ι C).mapCochainComplexMinus)
      (CochainComplex.Minus.quasiIso C) where
  functor := (ProjectiveObject.ι C).mapCochainComplexMinus
  map := by rfl

/-- The morphism property on `CochainComplex.Minus (ProjectiveObject C)` is induced from
`CochainComplex.Minus.quasiIso C` along `localizerMorphism C`. -/
instance : (localizerMorphism C).IsInduced where
  inverseImage_eq := rfl

/-- Every term of a bounded-above complex of projective objects is projective in `C`. -/
instance (K : CochainComplex.Minus (ProjectiveObject C)) (n : ℤ) :
    Projective (((ProjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj K.obj |>.X n) :=
  (K.obj.X n).property

/-- Every bounded-above cochain complex of projective objects in `C` is `K`-projective. -/
instance (K : CochainComplex.Minus (ProjectiveObject C)) :
    CochainComplex.IsKProjective
      (((ProjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj K.obj) := by
  obtain ⟨K, n, hn⟩ := K
  let L := ((ProjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj K
  have : ∀ k : ℤ, Projective (L.X k) := fun k ↦ (K.X k).property
  exact CochainComplex.isKProjective_of_projective L n

private noncomputable def opLocalizerEquiv :
    LocalizerMorphism (CochainComplex.Minus.quasiIso C).op (CochainComplex.Plus.quasiIso Cᵒᵖ) where
  functor := (opEquivalencePlus C).functor
  map _ _ f hf := by
    rw [MorphismProperty.inverseImage_iff, CochainComplex.Plus.quasiIso_iff]
    exact (quasiIso_opEquivalence_map_iff f.unop.hom).2 hf

private instance : (opLocalizerEquiv C).IsInduced where
  inverseImage_eq := by
    ext K L f
    rw [MorphismProperty.inverseImage_iff, CochainComplex.Plus.quasiIso_iff]
    exact quasiIso_opEquivalence_map_iff f.unop.hom

private instance : (opLocalizerEquiv C).functor.IsEquivalence :=
  (opEquivalencePlus C).isEquivalence_functor

private noncomputable def projOpEquiv :
    (CochainComplex.Minus (ProjectiveObject C))ᵒᵖ ≌ CochainComplex.Plus (InjectiveObject Cᵒᵖ) :=
  (opEquivalencePlus (ProjectiveObject C)).trans
    { functor := (ProjectiveObject.opEquivalenceInjectiveObject C).functor.mapCochainComplexPlus
      inverse := (ProjectiveObject.opEquivalenceInjectiveObject C).inverse.mapCochainComplexPlus
      unitIso := NatIso.ofComponents (fun K ↦ ObjectProperty.isoMk _
        (HomologicalComplex.Hom.isoOfComponents
          (fun i ↦ (ProjectiveObject.opEquivalenceInjectiveObject C).unitIso.app (K.obj.X i))
          (fun i j _ ↦ ((ProjectiveObject.opEquivalenceInjectiveObject C).unitIso.hom.naturality
            (K.obj.d i j)).symm)))
        (fun f ↦ by
          apply ObjectProperty.hom_ext; apply HomologicalComplex.Hom.ext; funext i
          exact (ProjectiveObject.opEquivalenceInjectiveObject C).unitIso.hom.naturality
            (f.hom.f i))
      counitIso := NatIso.ofComponents (fun K ↦ ObjectProperty.isoMk _
        (HomologicalComplex.Hom.isoOfComponents
          (fun i ↦ (ProjectiveObject.opEquivalenceInjectiveObject C).counitIso.app (K.obj.X i))
          (fun i j _ ↦ ((ProjectiveObject.opEquivalenceInjectiveObject C).counitIso.hom.naturality
            (K.obj.d i j)).symm)))
        (fun f ↦ by
          apply ObjectProperty.hom_ext; apply HomologicalComplex.Hom.ext; funext i
          exact (ProjectiveObject.opEquivalenceInjectiveObject C).counitIso.hom.naturality
            (f.hom.f i))
      functor_unitIso_comp := fun K ↦ by
        apply ObjectProperty.hom_ext; apply HomologicalComplex.Hom.ext; funext i
        exact (ProjectiveObject.opEquivalenceInjectiveObject C).functor_unitIso_comp (K.obj.X i) }

private noncomputable def projOpEquivSquareIso :
    (localizerMorphism C).op.functor ⋙ (opLocalizerEquiv C).functor ≅
      (projOpEquiv C).functor ⋙ (CochainComplex.Plus.localizerMorphism Cᵒᵖ).functor :=
  NatIso.ofComponents
    (fun _ ↦ ObjectProperty.isoMk _
      { hom :=
          { f := fun _ ↦ eqToHom rfl
            comm' := fun _ _ _ ↦ (Category.id_comp _).trans (Category.comp_id _).symm }
        inv :=
          { f := fun _ ↦ eqToHom rfl
            comm' := fun _ _ _ ↦ (Category.id_comp _).trans (Category.comp_id _).symm }
        hom_inv_id := by apply HomologicalComplex.Hom.ext; funext _; exact Category.id_comp _
        inv_hom_id := by apply HomologicalComplex.Hom.ext; funext _; exact Category.id_comp _ })
    (fun f ↦ by
      apply ObjectProperty.hom_ext; apply HomologicalComplex.Hom.ext; funext i
      exact (Category.comp_id
        ((((localizerMorphism C).op.functor ⋙ (opLocalizerEquiv C).functor).map f).hom.f i)).trans
        (Category.id_comp _).symm)

private noncomputable def projOpLocalizerEquiv :
    LocalizerMorphism
      ((CochainComplex.Minus.quasiIso C).inverseImage
        (ProjectiveObject.ι C).mapCochainComplexMinus).op
      ((CochainComplex.Plus.quasiIso Cᵒᵖ).inverseImage
        (InjectiveObject.ι Cᵒᵖ).mapCochainComplexPlus) where
  functor := (projOpEquiv C).functor
  map K L f hf := by
    rw [MorphismProperty.inverseImage_iff, MorphismProperty.inverseImage_iff]
    have hf' : CochainComplex.Plus.quasiIso Cᵒᵖ
        (((localizerMorphism C).op.functor ⋙ (opLocalizerEquiv C).functor).map f) :=
      (opLocalizerEquiv C).map _ hf
    exact ((CochainComplex.Plus.quasiIso Cᵒᵖ).arrow_mk_iso_iff
      (Arrow.isoOfNatIso (projOpEquivSquareIso C) (Arrow.mk f))).1 hf'

private instance : (projOpLocalizerEquiv C).IsInduced where
  inverseImage_eq := by
    ext K L f
    rw [MorphismProperty.inverseImage_iff, MorphismProperty.inverseImage_iff]
    exact ((CochainComplex.Plus.quasiIso Cᵒᵖ).arrow_mk_iso_iff
      (Arrow.isoOfNatIso (projOpEquivSquareIso C) (Arrow.mk f))).symm.trans (by
        rw [CochainComplex.Plus.quasiIso_iff]
        exact quasiIso_opEquivalence_map_iff
          ((ProjectiveObject.ι C).mapCochainComplexMinus.map f.unop).hom)

private instance : (projOpLocalizerEquiv C).functor.IsEquivalence :=
  (projOpEquiv C).isEquivalence_functor

/-- In an abelian category with enough projectives, the inclusion of bounded-above projective
complexes into `CochainComplex.Minus C` is a left derivability structure. -/
instance instIsLeftDerivabilityStructureLocalizerMorphism [EnoughProjectives C] :
    (localizerMorphism C).IsLeftDerivabilityStructure := by
  rw [LocalizerMorphism.isLeftDerivabilityStructure_iff_op]
  rw [LocalizerMorphism.isRightDerivabilityStructure_iff_of_equivalences
    (T := (localizerMorphism C).op) (B := CochainComplex.Plus.localizerMorphism Cᵒᵖ)
    (L := projOpLocalizerEquiv C) (R := opLocalizerEquiv C) (projOpEquivSquareIso C)]
  infer_instance

variable {C} in
/-- Every bounded-above cochain complex `K` in an abelian category with enough projectives admits
a quasi-isomorphism from a bounded-above cochain complex of projective objects with the same upper
bound. -/
lemma exists_quasiIso_projective [EnoughProjectives C]
    (K : CochainComplex.Minus C) (n : ℤ) [K.obj.IsStrictlyLE n] :
    ∃ (P : CochainComplex.Minus (ProjectiveObject C)) (_ : P.obj.IsStrictlyLE n)
      (p : (ProjectiveObject.ι C).mapCochainComplexMinus.obj P ⟶ K),
        CochainComplex.Minus.quasiIso C p := by
  let K' : CochainComplex.Plus Cᵒᵖ := (opEquivalencePlus C).functor.obj (op K)
  have hK' : K'.obj.IsStrictlyGE (-n) :=
    (isStrictlyGE_opEquivalence_obj_iff K.obj n).2 inferInstance
  obtain ⟨I, hI, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective K' (-n)
  let P : CochainComplex.Minus (ProjectiveObject C) := ((projOpEquiv C).inverse.obj I).unop
  have hP : P.obj.IsStrictlyLE n := by
    let I' : CochainComplex.Plus (ProjectiveObject C)ᵒᵖ :=
      (ProjectiveObject.opEquivalenceInjectiveObject C).inverse.mapCochainComplexPlus.obj I
    have hI' : I'.obj.IsStrictlyGE (-n) :=
      (isStrictlyGE_mapHomologicalComplex_obj_iff I.obj
        (ProjectiveObject.opEquivalenceInjectiveObject C).inverse (-n)).2 hI
    have h1 : ((opEquivalence (ProjectiveObject C)).inverse.obj I'.obj).unop.IsStrictlyLE (-(-n)) :=
      (isStrictlyLE_opEquivalence_inverse_obj_iff I'.obj (-n)).2 hI'
    rw [neg_neg] at h1
    exact h1
  let eI : (opEquivalencePlus C).functor.obj
      (op ((ProjectiveObject.ι C).mapCochainComplexMinus.obj P)) ≅
      (InjectiveObject.ι Cᵒᵖ).mapCochainComplexPlus.obj I :=
    (projOpEquivSquareIso C).app (op P) ≪≫
      (InjectiveObject.ι Cᵒᵖ).mapCochainComplexPlus.mapIso ((projOpEquiv C).counitIso.app I)
  let pOp : op K ⟶ op ((ProjectiveObject.ι C).mapCochainComplexMinus.obj P) :=
    (opEquivalencePlus C).functor.preimage (i ≫ eI.inv)
  refine ⟨P, hP, pOp.unop, ?_⟩
  rw [CochainComplex.Minus.quasiIso_iff, ← quasiIso_opEquivalence_map_iff]
  have hqp : CochainComplex.Plus.quasiIso Cᵒᵖ ((opEquivalencePlus C).functor.map pOp) := by
    rw [Functor.map_preimage]
    exact (CochainComplex.Plus.quasiIso Cᵒᵖ).comp_mem _ _ hi
      ((CochainComplex.Plus.quasiIso Cᵒᵖ).of_isIso eI.inv)
  exact (CochainComplex.Plus.quasiIso_iff _ _).1 hqp

end Derivability

end Minus

end CochainComplex

/-! ### Bounded-Above Derived Category Localization via Duality -/

namespace DerivedCategory

open _root_.DerivedCategory

section OpEquivalence

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- Transporting `DerivedCategory.Q.op` along `(CochainComplex.opEquivalence C).inverse` yields a
localization of `CochainComplex Cᵒᵖ ℤ` at quasi-isomorphisms. -/
scoped instance instIsLocalizationOpEquivInvCompQ [HasDerivedCategory.{w} C] :
    ((CochainComplex.opEquivalence C).inverse ⋙ DerivedCategory.Q.op).IsLocalization
      (HomologicalComplex.quasiIso Cᵒᵖ (.up ℤ)) := by
  refine Functor.IsLocalization.of_equivalence_source
    DerivedCategory.Q.op (HomologicalComplex.quasiIso C (.up ℤ)).op
    ((CochainComplex.opEquivalence C).inverse ⋙ DerivedCategory.Q.op)
    (HomologicalComplex.quasiIso Cᵒᵖ (.up ℤ))
    (CochainComplex.opEquivalence C) ?_ ?_
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (CochainComplex.opEquivalence C).unitIso.symm _ ≪≫
      Functor.leftUnitor _)
  · intro K L f hf
    refine MorphismProperty.le_isoClosure _ _ ?_
    exact (CochainComplex.quasiIso_opEquivalence_map_iff f.unop).2 hf
  · intro K L f hf
    have hf' : HomologicalComplex.quasiIso C (.up ℤ)
        ((CochainComplex.opEquivalence C).inverse.map f).unop := by
      change QuasiIso ((CochainComplex.opEquivalence C).inverse.map f).unop
      rw [← CochainComplex.quasiIso_opEquivalence_map_iff]
      exact ((HomologicalComplex.quasiIso Cᵒᵖ (.up ℤ)).arrow_mk_iso_iff
        (Arrow.isoOfNatIso (CochainComplex.opEquivalence C).counitIso (Arrow.mk f))).2 hf
    have : IsIso (DerivedCategory.Q.map ((CochainComplex.opEquivalence C).inverse.map f).unop) :=
      Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ)) _ hf'
    dsimp
    infer_instance

/-- The duality equivalence `(DerivedCategory C)ᵒᵖ ≌ DerivedCategory Cᵒᵖ` induced by
`CochainComplex.opEquivalence C`. -/
@[expose]
noncomputable def opEquivalence [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} Cᵒᵖ] :
    (DerivedCategory C)ᵒᵖ ≌ DerivedCategory Cᵒᵖ :=
  Localization.uniq ((CochainComplex.opEquivalence C).inverse ⋙ DerivedCategory.Q.op)
    DerivedCategory.Q (HomologicalComplex.quasiIso Cᵒᵖ (.up ℤ))

/-- Compatibility isomorphism relating `DerivedCategory.Q` and `DerivedCategory.opEquivalence C`. -/
@[expose]
noncomputable def opEquivalenceCompQIso [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} Cᵒᵖ] :
    (CochainComplex.opEquivalence C).functor ⋙ DerivedCategory.Q ≅
      DerivedCategory.Q.op ⋙ (opEquivalence C).functor :=
  let h1 : ((CochainComplex.opEquivalence C).inverse ⋙ DerivedCategory.Q.op) ⋙
      (opEquivalence C).functor ≅ DerivedCategory.Q :=
    Localization.compUniqFunctor _ _ (HomologicalComplex.quasiIso Cᵒᵖ (.up ℤ))
  (Functor.isoWhiskerLeft (CochainComplex.opEquivalence C).functor h1.symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (CochainComplex.opEquivalence C).unitIso.symm _ ≪≫
        Functor.leftUnitor _) _

/-- Derived duality `DerivedCategory.opEquivalence C` exchanges the `t`-structure aisles
`IsLE n` in `DerivedCategory C` and `IsGE (-n)` in `DerivedCategory Cᵒᵖ`. -/
lemma isGE_opEquivalence_obj_iff [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} Cᵒᵖ]
    (X : DerivedCategory C) (n : ℤ) :
    ((opEquivalence C).functor.obj (op X)).IsGE (-n) ↔ X.IsLE n := by
  constructor
  · rintro ⟨L, eL, hL⟩
    refine ⟨((CochainComplex.opEquivalence C).inverse.obj L).unop, ?_, ?_⟩
    · have e1 : op X ≅ (opEquivalence C).inverse.obj (DerivedCategory.Q.obj L) :=
        (opEquivalence C).unitIso.app (op X) ≪≫ (opEquivalence C).inverse.mapIso eL
      have hfac := (Localization.compUniqFunctor
        ((CochainComplex.opEquivalence C).inverse ⋙ DerivedCategory.Q.op)
        DerivedCategory.Q (HomologicalComplex.quasiIso Cᵒᵖ (.up ℤ))).app L
      have e2 : (opEquivalence C).inverse.obj (DerivedCategory.Q.obj L) ≅
          DerivedCategory.Q.op.obj ((CochainComplex.opEquivalence C).inverse.obj L) :=
        (opEquivalence C).inverse.mapIso hfac.symm ≪≫ ((opEquivalence C).unitIso.app _).symm
      exact (e1 ≪≫ e2).unop.symm
    · have h1 := (CochainComplex.isStrictlyLE_opEquivalence_inverse_obj_iff L (-n)).2 hL
      simpa only [neg_neg] using h1
  · rintro ⟨K, eK, hK⟩
    refine ⟨(CochainComplex.opEquivalence C).functor.obj (op K), ?_,
      (CochainComplex.isStrictlyGE_opEquivalence_obj_iff K n).2 hK⟩
    exact (opEquivalence C).functor.mapIso eK.symm.op ≪≫ (opEquivalenceCompQIso C).symm.app (op K)

end OpEquivalence

namespace Minus

open _root_.DerivedCategory.Minus

section Localization

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The localization functor `CochainComplex.Minus C ⥤ DerivedCategory.Minus C`. -/
@[expose]
noncomputable def Q : CochainComplex.Minus C ⥤ DerivedCategory.Minus C :=
  ObjectProperty.lift _ (CochainComplex.Minus.ι C ⋙ DerivedCategory.Q)
    (fun ⟨_, n, _⟩ ↦ ⟨n, by dsimp; infer_instance⟩)

variable (C) in
/-- Compatibility isomorphism `DerivedCategory.Minus.Q ⋙ Minus.ι ≅ CochainComplex.Minus.ι C ⋙ Q`. -/
@[expose, simps!]
noncomputable def QCompιIso :
    DerivedCategory.Minus.Q ⋙ _root_.DerivedCategory.Minus.ι ≅
      CochainComplex.Minus.ι C ⋙ DerivedCategory.Q :=
  ObjectProperty.liftCompιIso ..

variable (C) in
/-- The duality equivalence `(DerivedCategory.Minus C)ᵒᵖ ≌ DerivedCategory.Plus Cᵒᵖ`. -/
@[expose, simps!]
noncomputable def opEquivalencePlus [HasDerivedCategory.{w'} Cᵒᵖ] :
    (DerivedCategory.Minus C)ᵒᵖ ≌ DerivedCategory.Plus Cᵒᵖ where
  functor :=
    { obj := fun X ↦
        ⟨(DerivedCategory.opEquivalence C).functor.obj (op X.unop.obj), by
          obtain ⟨n, hn⟩ := X.unop.property
          exact ⟨-n, (isGE_opEquivalence_obj_iff C X.unop.obj n).2 hn⟩⟩
      map := fun f ↦
        ObjectProperty.homMk ((DerivedCategory.opEquivalence C).functor.map f.unop.hom.op)
      map_id := fun _ ↦ by
        apply ObjectProperty.hom_ext; exact (DerivedCategory.opEquivalence C).functor.map_id _
      map_comp := fun _ _ ↦ by apply ObjectProperty.hom_ext; simp [Functor.map_comp] }
  inverse :=
    { obj := fun Y ↦
        op ⟨((DerivedCategory.opEquivalence C).inverse.obj Y.obj).unop, by
          obtain ⟨n, hn⟩ := Y.property
          refine ⟨-n, (isGE_opEquivalence_obj_iff C _ (-n)).1 ?_⟩
          rw [neg_neg]
          have : DerivedCategory.TStructure.t.IsGE ((𝟭 (DerivedCategory Cᵒᵖ)).obj Y.obj) n := hn
          exact DerivedCategory.TStructure.t.isGE_of_iso
            ((DerivedCategory.opEquivalence C).counitIso.app Y.obj).symm n⟩
      map := fun f ↦
        Quiver.Hom.op
          (ObjectProperty.homMk ((DerivedCategory.opEquivalence C).inverse.map f.hom).unop)
      map_id := fun _ ↦ by
        apply Quiver.Hom.unop_inj; apply ObjectProperty.hom_ext
        exact congrArg Quiver.Hom.unop ((DerivedCategory.opEquivalence C).inverse.map_id _)
      map_comp := fun _ _ ↦ by
        apply Quiver.Hom.unop_inj; apply ObjectProperty.hom_ext
        exact congrArg Quiver.Hom.unop ((DerivedCategory.opEquivalence C).inverse.map_comp _ _) }
  unitIso := NatIso.ofComponents
    (fun X ↦ (ObjectProperty.isoMk _
      ((DerivedCategory.opEquivalence C).unitIso.app (op X.unop.obj)).unop).op)
    (fun f ↦ by
      apply Quiver.Hom.unop_inj; apply ObjectProperty.hom_ext
      exact congrArg Quiver.Hom.unop
        ((DerivedCategory.opEquivalence C).unitIso.hom.naturality f.unop.hom.op))
  counitIso := NatIso.ofComponents
    (fun Y ↦ ObjectProperty.isoMk _ ((DerivedCategory.opEquivalence C).counitIso.app Y.obj))
    (fun f ↦ by
      apply ObjectProperty.hom_ext
      exact (DerivedCategory.opEquivalence C).counitIso.hom.naturality f.hom)
  functor_unitIso_comp X := by
    apply ObjectProperty.hom_ext
    exact (DerivedCategory.opEquivalence C).functor_unitIso_comp (op X.unop.obj)

/-- The functor `DerivedCategory.Minus.Q : CochainComplex.Minus C ⥤ DerivedCategory.Minus C` is
a localization functor for `CochainComplex.Minus.quasiIso C`. -/
instance instIsLocalizationQ : (Q (C := C)).IsLocalization (CochainComplex.Minus.quasiIso C) := by
  let := HasDerivedCategory.standard Cᵒᵖ
  rw [← Functor.IsLocalization.op_iff]
  let eC := CochainComplex.Minus.opEquivalencePlus C
  let eD := opEquivalencePlus C
  have h1 : (eC.functor ⋙ DerivedCategory.Plus.Q).IsLocalization
      (CochainComplex.Minus.quasiIso C).op := by
    refine Functor.IsLocalization.of_equivalence_source
      DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso Cᵒᵖ)
      (eC.functor ⋙ DerivedCategory.Plus.Q) (CochainComplex.Minus.quasiIso C).op
      eC.symm ?_ ?_
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eC.counitIso _ ≪≫
        Functor.leftUnitor _)
    · intro K L f hf
      refine MorphismProperty.le_isoClosure _ _ ?_
      change QuasiIso ((CochainComplex.opEquivalence C).inverse.map f.hom).unop
      rw [← CochainComplex.quasiIso_opEquivalence_map_iff]
      exact ((HomologicalComplex.quasiIso Cᵒᵖ (.up ℤ)).arrow_mk_iso_iff
        (Arrow.isoOfNatIso (CochainComplex.opEquivalence C).counitIso (Arrow.mk f.hom))).2 hf
    · intro K L f hf
      have hf' : CochainComplex.Plus.quasiIso Cᵒᵖ (eC.functor.map f) :=
        (CochainComplex.Plus.quasiIso_iff _ _).2
          ((CochainComplex.quasiIso_opEquivalence_map_iff f.unop.hom).2 hf)
      exact Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso Cᵒᵖ) _ hf'
  let iso : eC.functor ⋙ DerivedCategory.Plus.Q ≅ (Q (C := C)).op ⋙ eD.functor :=
    NatIso.ofComponents
      (fun K ↦ ObjectProperty.isoMk _ ((opEquivalenceCompQIso C).app (op K.unop.obj)))
      (fun f ↦ by
        apply ObjectProperty.hom_ext
        exact (opEquivalenceCompQIso C).hom.naturality f.unop.hom.op)
  have h2 : ((Q (C := C)).op ⋙ eD.functor).IsLocalization (CochainComplex.Minus.quasiIso C).op :=
    Functor.IsLocalization.of_iso (CochainComplex.Minus.quasiIso C).op iso
  exact Functor.IsLocalization.of_equivalence_target
    ((Q (C := C)).op ⋙ eD.functor) (CochainComplex.Minus.quasiIso C).op (Q (C := C)).op eD.symm
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (Q (C := C)).op eD.unitIso.symm ≪≫
      Functor.rightUnitor _)

end Localization

end Minus

end DerivedCategory

end PaperLib
