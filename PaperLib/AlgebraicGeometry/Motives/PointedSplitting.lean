module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Discrete
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

/-!
# Spanier--Whitehead Duality, Homotopy Rational Points, and Pointed Biproduct Splittings

This module develops contravariant Spanier--Whitehead duality in closed monoidal categories,
sections up to homotopy (`PaperLib.AlgebraicGeometry.IsRationalPointUpToHomotopy`), and pointed
direct-sum splittings (`PaperLib.AlgebraicGeometry.PointedSplitting`) in preadditive categories
with inline biproduct identities, functoriality under additive functors and left tensoring, and
Spanier--Whitehead dual decompositions. On the geometric side, we instantiate these notions on
canonical `Scheme` and `TauCeti` carriers via neutral sections of group schemes and abelian
varieties, the infinity section and chart evaluation sections on
$\mathbb{P}^1_R = \mathrm{Proj}\,\mathrm{Sym}_R(R^2)$, pointless affine quadratic extensions over
$\mathbb{Q}$, and anti-diagonal pointed splittings in $\mathrm{Mod}_{\Gamma(X, \top)}$.

## Main definitions

* `PaperLib.AlgebraicGeometry.spanierWhiteheadDual`,
  `PaperLib.AlgebraicGeometry.spanierWhiteheadDualObj`,
  `PaperLib.AlgebraicGeometry.spanierWhiteheadDualMap`,
  `PaperLib.AlgebraicGeometry.spanierWhiteheadDualIso`,
  `PaperLib.AlgebraicGeometry.spanierWhiteheadDualUnitIso`,
  `PaperLib.AlgebraicGeometry.spanierWhiteheadDualBiprodIso`,
  `PaperLib.AlgebraicGeometry.instMonoidalClosedDiscreteGroup`: contravariant Spanier--Whitehead
  duality $D(E) = \underline{\mathrm{Hom}}(E, \mathbb{I})$, unit and equivalence identifications,
  biproduct compatibility, and the closed monoidal structure on `Discrete G`.
* `PaperLib.AlgebraicGeometry.IsRationalPointUpToHomotopy`,
  `PaperLib.AlgebraicGeometry.IsRationalPointUpToHomotopy.toSplitEpi`,
  `PaperLib.AlgebraicGeometry.IsRationalPointUpToHomotopy.toRetract`: sections up to homotopy and
  bridges to `CategoryTheory.SplitEpi` and `CategoryTheory.Retract`.
* `PaperLib.AlgebraicGeometry.PointedSplitting`,
  `PaperLib.AlgebraicGeometry.PointedSplitting.splittingIso`,
  `PaperLib.AlgebraicGeometry.PointedSplitting.splittingIsoSymm`,
  `PaperLib.AlgebraicGeometry.PointedSplitting.ofBiprod`,
  `PaperLib.AlgebraicGeometry.PointedSplitting.map`,
  `PaperLib.AlgebraicGeometry.PointedSplitting.tensorLeft`,
  `PaperLib.AlgebraicGeometry.PointedSplitting.spanierWhiteheadDual`,
  `PaperLib.AlgebraicGeometry.PointedSplitting.dualUnitSplittingIso`: pointed biproduct splittings,
  canonical biproduct decompositions, functoriality, and Spanier--Whitehead dual splittings.
* `PaperLib.AlgebraicGeometry.projLinePointSection`,
  `PaperLib.AlgebraicGeometry.schemeGlobalPointedSplitting`: geometric rational-point sections on
  $\mathbb{P}^1_K$ and anti-diagonal pointed splittings in $\mathrm{Mod}_{\Gamma(X, \top)}$.

## Main results

* `PaperLib.AlgebraicGeometry.spanierWhiteheadDualMap_id`,
  `PaperLib.AlgebraicGeometry.spanierWhiteheadDualMap_comp`,
  `PaperLib.AlgebraicGeometry.spanierWhiteheadDualMap_zero`,
  `PaperLib.AlgebraicGeometry.spanierWhiteheadDualMap_add`: contravariant functoriality and
  additivity of Spanier--Whitehead duality.
* `PaperLib.AlgebraicGeometry.exists_isRationalPointUpToHomotopy_iff_isSplitEpi`: equivalence
  between sections up to homotopy and `CategoryTheory.IsSplitEpi`.
* `PaperLib.AlgebraicGeometry.isRationalPointUpToHomotopy_grpObjUnit`,
  `PaperLib.AlgebraicGeometry.isRationalPointUpToHomotopy_abelianVarietyZeroSection`,
  `PaperLib.AlgebraicGeometry.isRationalPointUpToHomotopy_infinitySection`,
  `PaperLib.AlgebraicGeometry.isRationalPointUpToHomotopy_projLinePointSection`,
  `PaperLib.AlgebraicGeometry.not_exists_isRationalPointUpToHomotopy_spec_quad_rat`: canonical
  `Scheme` and `TauCeti` rational-point and obstruction results.
* `PaperLib.AlgebraicGeometry.isRationalPointUpToHomotopy_schemeGlobal`,
  `PaperLib.AlgebraicGeometry.not_isRationalPointUpToHomotopy_schemeGlobalInclReduced`,
  `PaperLib.AlgebraicGeometry.projLineDiagHom_comp_foldHom_ne_zero`: non-degeneracy and
  orthogonality results for global-section module splittings.

## References

* D.-C. Cisinski and F. Déglise, *Triangulated Categories of Mixed Motives*, Springer, 2019.
  DOI: 10.1007/978-3-030-33242-6.
* F. Morel and V. Voevodsky, *$\mathbb{A}^1$-homotopy theory of schemes*,
  Publ. Math. IHÉS 90 (1999), 45--143. DOI: 10.1007/bf02698831.
* M. Hoyois, *The six operations in equivariant motivic homotopy theory*,
  Adv. Math. 305 (2017), 197--279 (published online 2016). DOI: 10.1016/j.aim.2016.09.031.
* M. Kashiwara and P. Schapira, *Categories and Sheaves*, Springer, 2005.
  DOI: 10.1007/3-540-27950-4.
* S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1994.
  DOI: 10.1007/978-1-4612-0927-0.
-/

public section

open AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry

open CategoryTheory MonoidalCategory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry

/-! ### Contravariant Spanier--Whitehead duality -/

section SpanierWhiteheadDuality

variable (C : Type*) [Category* C] [MonoidalCategory C] [MonoidalClosed C]

/-- The contravariant Spanier--Whitehead dual functor
$D : \mathcal{C}^{\mathrm{op}} \to \mathcal{C}$ in a closed monoidal category $\mathcal{C}$,
sending an object $E$ to the internal hom $D(E) := \underline{\mathrm{Hom}}(E, \mathbb{I})$. -/
@[expose]
def spanierWhiteheadDual : Cᵒᵖ ⥤ C :=
  MonoidalClosed.internalHom.flip.obj (𝟙_ C)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.spanierWhiteheadDual` as
`MonoidalClosed.internalHom.flip.obj (𝟙_ C)`. -/
lemma spanierWhiteheadDual_def :
    spanierWhiteheadDual C = MonoidalClosed.internalHom.flip.obj (𝟙_ C) :=
  rfl

variable {C}

/-- The Spanier--Whitehead dual $D(E) := \underline{\mathrm{Hom}}(E, \mathbb{I})$ of an object $E$
in a closed monoidal category $\mathcal{C}$. -/
@[expose]
def spanierWhiteheadDualObj (E : C) : C :=
  (ihom E).obj (𝟙_ C)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.spanierWhiteheadDualObj` as
`(ihom E).obj (𝟙_ C)`. -/
@[grind =]
lemma spanierWhiteheadDualObj_def (E : C) :
    spanierWhiteheadDualObj E = (ihom E).obj (𝟙_ C) :=
  rfl

/-- The contravariant action $D(f) : D(F) \to D(E)$ of Spanier--Whitehead duality on a morphism
$f : E \to F$ in a closed monoidal category $\mathcal{C}$. -/
@[expose]
def spanierWhiteheadDualMap {E F : C} (f : E ⟶ F) :
    spanierWhiteheadDualObj F ⟶ spanierWhiteheadDualObj E :=
  (MonoidalClosed.pre f).app (𝟙_ C)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.spanierWhiteheadDualMap` as
`(MonoidalClosed.pre f).app (𝟙_ C)`. -/
lemma spanierWhiteheadDualMap_def {E F : C} (f : E ⟶ F) :
    spanierWhiteheadDualMap f = (MonoidalClosed.pre f).app (𝟙_ C) :=
  rfl

/-- On objects, `PaperLib.AlgebraicGeometry.spanierWhiteheadDual` sends `op E` to
`PaperLib.AlgebraicGeometry.spanierWhiteheadDualObj E`. -/
@[simp, grind =]
lemma spanierWhiteheadDual_obj (E : C) :
    (spanierWhiteheadDual C).obj (op E) = spanierWhiteheadDualObj E :=
  rfl

/-- On morphisms, `PaperLib.AlgebraicGeometry.spanierWhiteheadDual` sends `f.op` to
`PaperLib.AlgebraicGeometry.spanierWhiteheadDualMap f`. -/
@[simp, grind =]
lemma spanierWhiteheadDual_map {E F : C} (f : E ⟶ F) :
    (spanierWhiteheadDual C).map f.op = spanierWhiteheadDualMap f :=
  rfl

/-- Contravariant Spanier--Whitehead duality preserves identity morphisms:
$D(\mathrm{id}_E) = \mathrm{id}_{D(E)}$. -/
@[simp, grind =]
theorem spanierWhiteheadDualMap_id (E : C) :
    spanierWhiteheadDualMap (𝟙 E) = 𝟙 (spanierWhiteheadDualObj E) := by
  rw [spanierWhiteheadDualMap_def, MonoidalClosed.pre_id, NatTrans.id_app]
  rfl

/-- Contravariant Spanier--Whitehead duality reverses composition: for $f : E \to F$ and
$g : F \to G$, $D(g \circ f) = D(f) \circ D(g)$. -/
@[simp, grind =]
theorem spanierWhiteheadDualMap_comp {E F G : C} (f : E ⟶ F) (g : F ⟶ G) :
    spanierWhiteheadDualMap (f ≫ g) =
      spanierWhiteheadDualMap g ≫ spanierWhiteheadDualMap f := by
  dsimp [spanierWhiteheadDualMap, spanierWhiteheadDualObj]
  rw [MonoidalClosed.pre_map, NatTrans.comp_app]

/-- In a preadditive closed monoidal category (`CategoryTheory.MonoidalPreadditive`),
Spanier--Whitehead duality sends zero morphisms to zero morphisms: $D(0) = 0$. -/
@[simp, grind =]
theorem spanierWhiteheadDualMap_zero [Preadditive C] [MonoidalPreadditive C] (E F : C) :
    spanierWhiteheadDualMap (0 : E ⟶ F) = 0 := by
  suffices (MonoidalClosed.pre (0 : E ⟶ F)).app (𝟙_ C) = 0 from this
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre, MonoidalPreadditive.zero_whiskerRight, zero_comp,
    MonoidalClosed.uncurry_eq, MonoidalPreadditive.whiskerLeft_zero, zero_comp]

/-- In a preadditive closed monoidal category (`CategoryTheory.MonoidalPreadditive`),
Spanier--Whitehead duality is additive on morphisms: $D(f + g) = D(f) + D(g)$. -/
@[simp, grind =]
theorem spanierWhiteheadDualMap_add [Preadditive C] [MonoidalPreadditive C]
    {E F : C} (f g : E ⟶ F) :
    spanierWhiteheadDualMap (f + g) = spanierWhiteheadDualMap f + spanierWhiteheadDualMap g := by
  suffices (MonoidalClosed.pre (f + g)).app (𝟙_ C) =
      (MonoidalClosed.pre f).app (𝟙_ C) + (MonoidalClosed.pre g).app (𝟙_ C) from this
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
    ← MonoidalClosed.uncurry_pre, ← MonoidalClosed.uncurry_pre,
    MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq,
    MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]

/-- Canonical isomorphism $D(F) \cong D(E)$ induced on Spanier--Whitehead duals by an isomorphism
$e : E \cong F$ in a closed monoidal category $\mathcal{C}$. -/
@[expose, simps!]
def spanierWhiteheadDualIso {E F : C} (e : E ≅ F) :
    spanierWhiteheadDualObj F ≅ spanierWhiteheadDualObj E :=
  (spanierWhiteheadDual C).mapIso e.op

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.spanierWhiteheadDualIso`. -/
lemma spanierWhiteheadDualIso_def {E F : C} (e : E ≅ F) :
    spanierWhiteheadDualIso e = (spanierWhiteheadDual C).mapIso e.op :=
  rfl

/-- In any closed monoidal category $\mathcal{C}$, the Spanier--Whitehead dual of the monoidal unit
is canonically isomorphic to the monoidal unit: $D(\mathbb{I}) \cong \mathbb{I}$. -/
@[expose]
def spanierWhiteheadDualUnitIso : spanierWhiteheadDualObj (𝟙_ C) ≅ 𝟙_ C :=
  MonoidalClosed.unitIsoSelf (𝟙_ C)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.spanierWhiteheadDualUnitIso` as
`MonoidalClosed.unitIsoSelf (𝟙_ C)`. -/
lemma spanierWhiteheadDualUnitIso_def :
    (spanierWhiteheadDualUnitIso : spanierWhiteheadDualObj (𝟙_ C) ≅ 𝟙_ C) =
      MonoidalClosed.unitIsoSelf (𝟙_ C) :=
  rfl

/-- If left tensoring with $A$ is an equivalence of categories with quasi-inverse given by left
tensoring with $B$, then $\underline{\mathrm{Hom}}(A, -)$ is naturally isomorphic to
$B \otimes -$. -/
def ihomNatIsoTensorLeftOfEquivalence {A B : C}
    (e : C ≌ C) (heF : e.functor = tensorLeft A) (heG : e.inverse = tensorLeft B) :
    ihom A ≅ tensorLeft B :=
  conjugateIsoEquiv (ihom.adjunction A)
    ((e.toAdjunction.ofNatIsoLeft (eqToIso heF)).ofNatIsoRight (eqToIso heG))
    (Iso.refl (tensorLeft A))

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.ihomNatIsoTensorLeftOfEquivalence`. -/
lemma ihomNatIsoTensorLeftOfEquivalence_def {A B : C}
    (e : C ≌ C) (heF : e.functor = tensorLeft A) (heG : e.inverse = tensorLeft B) :
    ihomNatIsoTensorLeftOfEquivalence e heF heG =
      conjugateIsoEquiv (ihom.adjunction A)
        ((e.toAdjunction.ofNatIsoLeft (eqToIso heF)).ofNatIsoRight (eqToIso heG))
        (Iso.refl (tensorLeft A)) := by
  rfl

/-- If left tensoring with $A$ has quasi-inverse given by left tensoring with $B$, then the
Spanier--Whitehead dual $D(A) = \underline{\mathrm{Hom}}(A, \mathbb{I})$ is canonically isomorphic
to $B$. -/
def spanierWhiteheadDualIsoOfEquivalence {A B : C}
    (e : C ≌ C) (heF : e.functor = tensorLeft A) (heG : e.inverse = tensorLeft B) :
    spanierWhiteheadDualObj A ≅ B :=
  (ihomNatIsoTensorLeftOfEquivalence e heF heG).app (𝟙_ C) ≪≫ ρ_ B

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.spanierWhiteheadDualIsoOfEquivalence`. -/
lemma spanierWhiteheadDualIsoOfEquivalence_def {A B : C}
    (e : C ≌ C) (heF : e.functor = tensorLeft A) (heG : e.inverse = tensorLeft B) :
    spanierWhiteheadDualIsoOfEquivalence e heF heG =
      (ihomNatIsoTensorLeftOfEquivalence e heF heG).app (𝟙_ C) ≪≫ ρ_ B := by
  rfl

private lemma spanierWhiteheadDualBiprod_hom_inv_id [Preadditive C] [MonoidalPreadditive C]
    [HasBinaryBiproducts C] (E F : C) :
    biprod.lift (spanierWhiteheadDualMap (biprod.inl : E ⟶ E ⊞ F))
        (spanierWhiteheadDualMap (biprod.inr : F ⟶ E ⊞ F)) ≫
      biprod.desc (spanierWhiteheadDualMap (biprod.fst : E ⊞ F ⟶ E))
        (spanierWhiteheadDualMap (biprod.snd : E ⊞ F ⟶ F)) =
      𝟙 (spanierWhiteheadDualObj (E ⊞ F)) := by
  rw [biprod.lift_desc, ← spanierWhiteheadDualMap_comp, ← spanierWhiteheadDualMap_comp,
    ← spanierWhiteheadDualMap_add, biprod.total, spanierWhiteheadDualMap_id]

private lemma spanierWhiteheadDualBiprod_inv_hom_id [Preadditive C] [MonoidalPreadditive C]
    [HasBinaryBiproducts C] (E F : C) :
    biprod.desc (spanierWhiteheadDualMap (biprod.fst : E ⊞ F ⟶ E))
        (spanierWhiteheadDualMap (biprod.snd : E ⊞ F ⟶ F)) ≫
      biprod.lift (spanierWhiteheadDualMap (biprod.inl : E ⟶ E ⊞ F))
        (spanierWhiteheadDualMap (biprod.inr : F ⟶ E ⊞ F)) =
      𝟙 (spanierWhiteheadDualObj E ⊞ spanierWhiteheadDualObj F) := by
  apply biprod.hom_ext <;> apply biprod.hom_ext'
  · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_fst, Category.id_comp,
      ← spanierWhiteheadDualMap_comp, biprod.inl_fst, spanierWhiteheadDualMap_id]
  · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_fst, Category.id_comp,
      biprod.inr_fst, ← spanierWhiteheadDualMap_comp, biprod.inl_snd,
      spanierWhiteheadDualMap_zero]
  · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_snd, Category.id_comp,
      biprod.inl_snd, ← spanierWhiteheadDualMap_comp, biprod.inr_fst,
      spanierWhiteheadDualMap_zero]
  · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_snd, Category.id_comp,
      ← spanierWhiteheadDualMap_comp, biprod.inr_snd, spanierWhiteheadDualMap_id]

/-- In a preadditive closed monoidal category with binary biproducts, the Spanier--Whitehead dual of
a binary biproduct $E \oplus F$ is canonically isomorphic to $D(E) \oplus D(F)$. -/
@[expose, simps]
noncomputable def spanierWhiteheadDualBiprodIso [Preadditive C] [MonoidalPreadditive C]
    [HasBinaryBiproducts C] (E F : C) :
    spanierWhiteheadDualObj (E ⊞ F) ≅
      spanierWhiteheadDualObj E ⊞ spanierWhiteheadDualObj F where
  hom := biprod.lift (spanierWhiteheadDualMap biprod.inl) (spanierWhiteheadDualMap biprod.inr)
  inv := biprod.desc (spanierWhiteheadDualMap biprod.fst) (spanierWhiteheadDualMap biprod.snd)
  hom_inv_id := by exact spanierWhiteheadDualBiprod_hom_inv_id E F
  inv_hom_id := by exact spanierWhiteheadDualBiprod_inv_hom_id E F

/-- Closed monoidal structure on the discrete category `Discrete G` of any group $G$, with internal
hom $\underline{\mathrm{Hom}}(x, y) = x^{-1} y$. -/
@[expose, instance_reducible]
def instMonoidalClosedDiscreteGroup (G : Type*) [Group G] :
    MonoidalClosed (Discrete G) where
  closed X :=
    { rightAdj := Discrete.functor fun y ↦ Discrete.mk (X.as⁻¹ * y)
      adj := Adjunction.mkOfUnitCounit
        { unit := { app Y := Discrete.eqToHom (inv_mul_cancel_left X.as Y.as).symm }
          counit := { app Y := Discrete.eqToHom (mul_inv_cancel_left X.as Y.as) } } }

end SpanierWhiteheadDuality

/-! ### Sections up to homotopy -/

section SectionsUpToHomotopy

/-- Predicate stating that $s : I \to X$ is a section up to homotopy (split-epimorphic section) of
$p : X \to I$, i.e. $p \circ s = \mathrm{id}_I$. -/
def IsRationalPointUpToHomotopy {C : Type*} [Category* C] {I X : C}
    (p : X ⟶ I) (s : I ⟶ X) : Prop :=
  s ≫ p = 𝟙 I

/-- Unfolding characterization of `PaperLib.AlgebraicGeometry.IsRationalPointUpToHomotopy`. -/
@[simp, grind =]
lemma isRationalPointUpToHomotopy_iff {C : Type*} [Category* C] {I X : C}
    (p : X ⟶ I) (s : I ⟶ X) :
    IsRationalPointUpToHomotopy p s ↔ s ≫ p = 𝟙 I :=
  Iff.rfl

/-- A section up to homotopy $p \circ s = \mathrm{id}_I$ equips $p : X \to I$ with a
`CategoryTheory.SplitEpi` structure. -/
@[expose, simps]
def IsRationalPointUpToHomotopy.toSplitEpi {C : Type*} [Category* C] {I X : C}
    {p : X ⟶ I} {s : I ⟶ X} (h : IsRationalPointUpToHomotopy p s) : SplitEpi p where
  section_ := s
  id := (isRationalPointUpToHomotopy_iff p s).mp h

/-- The underlying `PaperLib.AlgebraicGeometry.IsRationalPointUpToHomotopy` property of a
`CategoryTheory.SplitEpi` witness. -/
lemma isRationalPointUpToHomotopy_of_splitEpi {C : Type*} [Category* C] {I X : C}
    {p : X ⟶ I} (sp : SplitEpi p) :
    IsRationalPointUpToHomotopy p sp.section_ :=
  sp.id

/-- A morphism $p : X \to I$ admits a section up to homotopy if and only if
`CategoryTheory.IsSplitEpi` holds. -/
theorem exists_isRationalPointUpToHomotopy_iff_isSplitEpi {C : Type*} [Category* C] {I X : C}
    (p : X ⟶ I) :
    (∃ s : I ⟶ X, IsRationalPointUpToHomotopy p s) ↔ IsSplitEpi p :=
  ⟨fun ⟨_, hs⟩ ↦ ⟨⟨hs.toSplitEpi⟩⟩, fun ⟨⟨sp⟩⟩ ↦ ⟨sp.section_, sp.id⟩⟩

/-- A section up to homotopy $p \circ s = \mathrm{id}_I$ exhibits $I$ as a
`CategoryTheory.Retract` of $X$. -/
@[expose, simps]
def IsRationalPointUpToHomotopy.toRetract {C : Type*} [Category* C] {I X : C}
    {p : X ⟶ I} {s : I ⟶ X} (h : IsRationalPointUpToHomotopy p s) : Retract I X where
  i := s
  r := p
  retract := (isRationalPointUpToHomotopy_iff p s).mp h

/-- Every functor preserves sections up to homotopy. -/
lemma IsRationalPointUpToHomotopy.map {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {I X : C} {p : X ⟶ I} {s : I ⟶ X} (h : IsRationalPointUpToHomotopy p s) :
    IsRationalPointUpToHomotopy (F.map p) (F.map s) := by
  rw [isRationalPointUpToHomotopy_iff] at h ⊢
  rw [← F.map_comp, h, CategoryTheory.Functor.map_id]

/-- Contravariant Spanier--Whitehead duality sends a section up to homotopy
$p \circ s = \mathrm{id}_I$ to $D(s) \circ D(p) = \mathrm{id}_{D(I)}$. -/
lemma IsRationalPointUpToHomotopy.spanierWhiteheadDual {C : Type*} [Category* C]
    [MonoidalCategory C] [MonoidalClosed C] {I X : C} {p : X ⟶ I} {s : I ⟶ X}
    (h : IsRationalPointUpToHomotopy p s) :
    IsRationalPointUpToHomotopy (spanierWhiteheadDualMap s) (spanierWhiteheadDualMap p) := by
  rw [isRationalPointUpToHomotopy_iff] at h ⊢
  rw [← spanierWhiteheadDualMap_comp, h, spanierWhiteheadDualMap_id]

end SectionsUpToHomotopy

/-! ### Pointed biproduct splittings -/

section PointedSplittings

variable {C : Type*} [Category* C] [Preadditive C]

/-- Pointed direct-sum splitting of $p : X \to I$ with section $s : I \to X$ in a preadditive
category $\mathcal{C}$, bundling the reduced summand $Y$, the projection $c : X \to Y$, the
inclusion $d : Y \to X$, and the five biproduct identities $c \circ d = \mathrm{id}_Y$,
$p \circ d = 0$, $c \circ s = 0$, $p \circ s = \mathrm{id}_I$, and
$d \circ c + s \circ p = \mathrm{id}_X$. -/
@[ext]
structure PointedSplitting {I X : C} (p : X ⟶ I) (s : I ⟶ X) where
  /-- The reduced summand object $Y \in \mathcal{C}$. -/
  reducedObj : C
  /-- The reduced projection morphism $c : X \to Y$. -/
  projReduced : X ⟶ reducedObj
  /-- The reduced inclusion morphism $d : Y \to X$. -/
  inclReduced : reducedObj ⟶ X
  /-- Splitting identity $c \circ d = \mathrm{id}_Y$ on the reduced summand. -/
  inclReduced_comp_projReduced : inclReduced ≫ projReduced = 𝟙 reducedObj
  /-- Orthogonality $p \circ d = 0$ of the reduced inclusion with the structural projection. -/
  inclReduced_comp_proj : inclReduced ≫ p = 0
  /-- Orthogonality $c \circ s = 0$ of the section with the reduced projection. -/
  section_comp_projReduced : s ≫ projReduced = 0
  /-- Section identity $p \circ s = \mathrm{id}_I$. -/
  section_comp_proj : s ≫ p = 𝟙 I
  /-- Decomposition of the identity $d \circ c + s \circ p = \mathrm{id}_X$. -/
  total : projReduced ≫ inclReduced + p ≫ s = 𝟙 X

attribute [reassoc (attr := simp)] PointedSplitting.inclReduced_comp_projReduced
  PointedSplitting.inclReduced_comp_proj PointedSplitting.section_comp_projReduced
attribute [reassoc] PointedSplitting.section_comp_proj

namespace PointedSplitting

variable {I X : C} {p : X ⟶ I} {s : I ⟶ X}

/-- Every `PaperLib.AlgebraicGeometry.PointedSplitting` witnesses that $s : I \to X$ is a section
up to homotopy of $p : X \to I$. -/
lemma isRationalPointUpToHomotopy (split : PointedSplitting p s) :
    IsRationalPointUpToHomotopy p s :=
  split.section_comp_proj

private lemma symm_total (split : PointedSplitting p s) :
    p ≫ s + split.projReduced ≫ split.inclReduced = 𝟙 X := by
  rw [add_comm]
  exact split.total

/-- The `CategoryTheory.Limits.BinaryBicone` with vertex $X$ exhibiting $X$ as the biproduct
$Y \oplus I$. -/
@[expose, simps]
def toBinaryBicone (split : PointedSplitting p s) : BinaryBicone split.reducedObj I where
  pt := X
  fst := split.projReduced
  snd := p
  inl := split.inclReduced
  inr := s
  inl_fst := split.inclReduced_comp_projReduced
  inl_snd := split.inclReduced_comp_proj
  inr_fst := split.section_comp_projReduced
  inr_snd := split.section_comp_proj

/-- Witness that `PaperLib.AlgebraicGeometry.PointedSplitting.toBinaryBicone` is a bilimit bicone.
-/
@[expose]
def isBilimit (split : PointedSplitting p s) : split.toBinaryBicone.IsBilimit :=
  isBinaryBilimitOfTotal split.toBinaryBicone split.total

/-- The symmetric `CategoryTheory.Limits.BinaryBicone` with vertex $X$ exhibiting $X$ as the
biproduct $I \oplus Y$. -/
@[expose, simps]
def toSymmBinaryBicone (split : PointedSplitting p s) : BinaryBicone I split.reducedObj where
  pt := X
  fst := p
  snd := split.projReduced
  inl := s
  inr := split.inclReduced
  inl_fst := split.section_comp_proj
  inl_snd := split.section_comp_projReduced
  inr_fst := split.inclReduced_comp_proj
  inr_snd := split.inclReduced_comp_projReduced

/-- Witness that `PaperLib.AlgebraicGeometry.PointedSplitting.toSymmBinaryBicone` is a bilimit
bicone. -/
@[expose]
def isSymmBilimit (split : PointedSplitting p s) : split.toSymmBinaryBicone.IsBilimit :=
  isBinaryBilimitOfTotal split.toSymmBinaryBicone (by exact symm_total split)

/-- Canonical biproduct isomorphism $X \cong Y \oplus I$ induced by a pointed splitting. -/
@[expose, simps!]
noncomputable def splittingIso (split : PointedSplitting p s)
    [HasBinaryBiproduct split.reducedObj I] :
    X ≅ split.reducedObj ⊞ I :=
  biprod.uniqueUpToIso split.reducedObj I split.isBilimit

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.PointedSplitting.splittingIso` via
`biprod.uniqueUpToIso`. -/
lemma splittingIso_def (split : PointedSplitting p s)
    [HasBinaryBiproduct split.reducedObj I] :
    split.splittingIso = biprod.uniqueUpToIso split.reducedObj I split.isBilimit :=
  rfl

/-- Canonical symmetric biproduct isomorphism $X \cong I \oplus Y$ induced by a pointed splitting.
-/
@[expose, simps!]
noncomputable def splittingIsoSymm (split : PointedSplitting p s)
    [HasBinaryBiproduct I split.reducedObj] :
    X ≅ I ⊞ split.reducedObj :=
  biprod.uniqueUpToIso I split.reducedObj split.isSymmBilimit

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.PointedSplitting.splittingIsoSymm` via
`biprod.uniqueUpToIso`. -/
lemma splittingIsoSymm_def (split : PointedSplitting p s)
    [HasBinaryBiproduct I split.reducedObj] :
    split.splittingIsoSymm = biprod.uniqueUpToIso I split.reducedObj split.isSymmBilimit :=
  rfl

/-- Canonical `PaperLib.AlgebraicGeometry.PointedSplitting` of a binary biproduct $Y \oplus I$
along the second projection $\pi_2 : Y \oplus I \to I$ and second inclusion
$\iota_2 : I \to Y \oplus I$. -/
@[expose, simps]
noncomputable def ofBiprod [HasBinaryBiproducts C] (Y I : C) :
    PointedSplitting (biprod.snd : Y ⊞ I ⟶ I) (biprod.inr : I ⟶ Y ⊞ I) where
  reducedObj := Y
  projReduced := biprod.fst
  inclReduced := biprod.inl
  inclReduced_comp_projReduced := biprod.inl_fst
  inclReduced_comp_proj := biprod.inl_snd
  section_comp_projReduced := biprod.inr_fst
  section_comp_proj := biprod.inr_snd
  total := biprod.total

/-- Image of a `PaperLib.AlgebraicGeometry.PointedSplitting` under any additive functor
$F : \mathcal{C} \to \mathcal{D}$ between preadditive categories. -/
@[expose, simps]
def map {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive]
    (split : PointedSplitting p s) :
    PointedSplitting (F.map p) (F.map s) where
  reducedObj := F.obj split.reducedObj
  projReduced := F.map split.projReduced
  inclReduced := F.map split.inclReduced
  inclReduced_comp_projReduced := by
    rw [← F.map_comp, split.inclReduced_comp_projReduced, CategoryTheory.Functor.map_id]
  inclReduced_comp_proj := by
    rw [← F.map_comp, split.inclReduced_comp_proj, Functor.map_zero]
  section_comp_projReduced := by
    rw [← F.map_comp, split.section_comp_projReduced, Functor.map_zero]
  section_comp_proj := by
    rw [← F.map_comp, split.section_comp_proj, CategoryTheory.Functor.map_id]
  total := by
    rw [← F.map_comp, ← F.map_comp, ← F.map_add, split.total, CategoryTheory.Functor.map_id]

/-- Left tensoring a `PaperLib.AlgebraicGeometry.PointedSplitting` with an object $A$ in a
preadditive monoidal category (`CategoryTheory.MonoidalPreadditive`). -/
@[expose, simps]
def tensorLeft [MonoidalCategory C] [MonoidalPreadditive C] (A : C)
    (split : PointedSplitting p s) :
    PointedSplitting (A ◁ p) (A ◁ s) where
  reducedObj := A ⊗ split.reducedObj
  projReduced := A ◁ split.projReduced
  inclReduced := A ◁ split.inclReduced
  inclReduced_comp_projReduced := by
    rw [← whiskerLeft_comp, split.inclReduced_comp_projReduced, whiskerLeft_id]
  inclReduced_comp_proj := by
    rw [← whiskerLeft_comp, split.inclReduced_comp_proj, MonoidalPreadditive.whiskerLeft_zero]
  section_comp_projReduced := by
    rw [← whiskerLeft_comp, split.section_comp_projReduced, MonoidalPreadditive.whiskerLeft_zero]
  section_comp_proj := by
    rw [← whiskerLeft_comp, split.section_comp_proj, whiskerLeft_id]
  total := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← MonoidalPreadditive.whiskerLeft_add,
      split.total, whiskerLeft_id]

/-- Dual `PaperLib.AlgebraicGeometry.PointedSplitting` of $D(X)$ with reduced summand $D(Y)$
induced by contravariant Spanier--Whitehead duality in a preadditive closed monoidal category. -/
@[expose, simps]
def spanierWhiteheadDual [MonoidalCategory C] [MonoidalClosed C] [MonoidalPreadditive C]
    (split : PointedSplitting p s) :
    PointedSplitting (spanierWhiteheadDualMap s) (spanierWhiteheadDualMap p) where
  reducedObj := spanierWhiteheadDualObj split.reducedObj
  projReduced := spanierWhiteheadDualMap split.inclReduced
  inclReduced := spanierWhiteheadDualMap split.projReduced
  inclReduced_comp_projReduced := by
    rw [← spanierWhiteheadDualMap_comp, split.inclReduced_comp_projReduced,
      spanierWhiteheadDualMap_id]
  inclReduced_comp_proj := by
    rw [← spanierWhiteheadDualMap_comp, split.section_comp_projReduced,
      spanierWhiteheadDualMap_zero]
  section_comp_projReduced := by
    rw [← spanierWhiteheadDualMap_comp, split.inclReduced_comp_proj,
      spanierWhiteheadDualMap_zero]
  section_comp_proj := by
    rw [← spanierWhiteheadDualMap_comp, split.section_comp_proj, spanierWhiteheadDualMap_id]
  total := by
    rw [← spanierWhiteheadDualMap_comp, ← spanierWhiteheadDualMap_comp,
      ← spanierWhiteheadDualMap_add, split.total, spanierWhiteheadDualMap_id]

/-- Canonical biproduct decomposition $D(X) \cong D(Y) \oplus \mathbb{I}$ induced by a pointed
splitting of $(p : X \to \mathbb{I}, s : \mathbb{I} \to X)$ in a preadditive closed monoidal
category with binary biproducts. -/
@[expose, simps!]
noncomputable def dualUnitSplittingIso [MonoidalCategory C] [MonoidalClosed C]
    [MonoidalPreadditive C] [HasBinaryBiproducts C]
    {X : C} {p : X ⟶ 𝟙_ C} {s : 𝟙_ C ⟶ X} (split : PointedSplitting p s) :
    spanierWhiteheadDualObj X ≅ spanierWhiteheadDualObj split.reducedObj ⊞ 𝟙_ C :=
  split.spanierWhiteheadDual.splittingIso ≪≫
    biprod.mapIso (Iso.refl _) spanierWhiteheadDualUnitIso

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.PointedSplitting.dualUnitSplittingIso`. -/
lemma dualUnitSplittingIso_def [MonoidalCategory C] [MonoidalClosed C]
    [MonoidalPreadditive C] [HasBinaryBiproducts C]
    {X : C} {p : X ⟶ 𝟙_ C} {s : 𝟙_ C ⟶ X} (split : PointedSplitting p s) :
    split.dualUnitSplittingIso =
      split.spanierWhiteheadDual.splittingIso ≪≫
        biprod.mapIso (Iso.refl _) spanierWhiteheadDualUnitIso :=
  rfl

end PointedSplitting

end PointedSplittings

/-! ### Canonical `Scheme` and `TauCeti` rational-point witnesses -/

section SchemeRationalPointWitnesses

/- Explicit universe `u` matches Mathlib's `Scheme.{u}` and `Over S`. -/
universe u

section GroupScheme

open CartesianMonoidalCategory MonObj

/-- For any group scheme $G \to S$ in `Over S`, its neutral section $\eta_G : S \to G$ satisfies
`PaperLib.AlgebraicGeometry.IsRationalPointUpToHomotopy` for $G \to S$ in `Scheme`. -/
theorem isRationalPointUpToHomotopy_grpObjUnit {S : Scheme.{u}} (G : Over S) [GrpObj G] :
    IsRationalPointUpToHomotopy G.hom η[G].left := by
  simpa only [isRationalPointUpToHomotopy_iff, Over.tensorUnit_hom] using η[G].w

end GroupScheme

/-- For any abelian variety $A$ over a field $K$, its zero section $\mathrm{Spec}\,K \to A$
satisfies `PaperLib.AlgebraicGeometry.IsRationalPointUpToHomotopy` for $A \to \mathrm{Spec}\,K$ in
`Scheme`. -/
theorem isRationalPointUpToHomotopy_abelianVarietyZeroSection {K : Type u} [Field K]
    (A : AbelianVariety K) :
    IsRationalPointUpToHomotopy A.toOver.hom A.zeroSection :=
  A.zeroSection_comp_toOver_hom

/-- Over any commutative ring $R$, the infinity section $[0 : 1] : \mathrm{Spec}\,R \to
\mathbb{P}^1_R$ satisfies `PaperLib.AlgebraicGeometry.IsRationalPointUpToHomotopy` for the structure
morphism $\mathbb{P}^1_R \to \mathrm{Spec}\,R$ in `Scheme`. -/
theorem isRationalPointUpToHomotopy_infinitySection (R : Type u) [CommRing R] :
    IsRationalPointUpToHomotopy (projectiveLine R ↘ Spec (.of R))
      (projectiveLine.infinitySection R) :=
  projectiveLine.infinitySection_over R

/-- Standard $K$-rational point section $\mathrm{Spec}\,K \to \mathbb{P}^1_K$ on the $i$-th
polynomial chart $D_+(X_i) \cong \mathrm{Spec}\,K[X]$ evaluated at coordinate $t \in K$. -/
noncomputable def projLinePointSection (K : Type u) [Field K] (i : Fin 2) (t : K) :
    Spec (.of K) ⟶ projectiveLine K :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom t)) ≫ projectiveLine.polynomialChartι K i

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.projLinePointSection` as the composite of
the evaluation morphism at $t$ with the $i$-th polynomial chart immersion on $\mathbb{P}^1_K$. -/
lemma projLinePointSection_def (K : Type u) [Field K] (i : Fin 2) (t : K) :
    projLinePointSection K i t =
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom t)) ≫
        projectiveLine.polynomialChartι K i := by
  rfl

/-- Composing `PaperLib.AlgebraicGeometry.projLinePointSection` with the structure morphism
$\mathbb{P}^1_K \to \mathrm{Spec}\,K$ yields the identity on $\mathrm{Spec}\,K$. -/
@[reassoc (attr := simp), grind =]
theorem projLinePointSection_comp_over (K : Type u) [Field K] (i : Fin 2) (t : K) :
    projLinePointSection K i t ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
  rw [projLinePointSection_def, Category.assoc, projectiveLine.polynomialChartι_over,
    ← Spec.map_comp, ← Spec.map_id (.of K)]
  congr 1
  ext c
  simp

/-- Every chart $K$-rational point `PaperLib.AlgebraicGeometry.projLinePointSection` is a section of
the structure morphism $\mathbb{P}^1_K \to \mathrm{Spec}\,K$ in `Scheme`. -/
theorem isRationalPointUpToHomotopy_projLinePointSection (K : Type u) [Field K]
    (i : Fin 2) (t : K) :
    IsRationalPointUpToHomotopy (projectiveLine K ↘ Spec (.of K))
      (projLinePointSection K i t) :=
  projLinePointSection_comp_over K i t

/-- Negative `Scheme`-level witness: the affine quadratic scheme
$\mathrm{Spec}(\mathbb{Q}[T]/(T^2 + 1)) \to \mathrm{Spec}\,\mathbb{Q}$ admits no section in
`Scheme` because $T^2 + 1 = 0$ has no solution in $\mathbb{Q}$. -/
theorem not_exists_isRationalPointUpToHomotopy_spec_quad_rat :
    ¬ ∃ s : Spec (.of ℚ) ⟶
        Spec (.of (Polynomial ℚ ⧸ Ideal.span ({Polynomial.X ^ 2 + 1} : Set (Polynomial ℚ)))),
      IsRationalPointUpToHomotopy
        (Scheme.Spec.map (CommRingCat.ofHom
          (algebraMap ℚ
            (Polynomial ℚ ⧸ Ideal.span ({Polynomial.X ^ 2 + 1} : Set (Polynomial ℚ))))).op) s := by
  rw [exists_isRationalPointUpToHomotopy_iff_isSplitEpi]
  rintro ⟨⟨sp⟩⟩
  let A := Polynomial ℚ ⧸ Ideal.span ({Polynomial.X ^ 2 + 1} : Set (Polynomial ℚ))
  let φ : CommRingCat.of A ⟶ CommRingCat.of ℚ :=
    (Spec.fullyFaithful.preimage sp.section_).unop
  let i : A := Ideal.Quotient.mk
    (Ideal.span ({Polynomial.X ^ 2 + 1} : Set (Polynomial ℚ))) Polynomial.X
  have hi2 : i ^ 2 + 1 = 0 := by
    change Ideal.Quotient.mk _ (Polynomial.X ^ 2 + 1) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hq : (φ.hom i) ^ 2 + 1 = 0 := by
    rw [← map_pow, ← map_one φ.hom, ← map_add, hi2, map_zero]
  nlinarith [sq_nonneg (φ.hom i)]

end SchemeRationalPointWitnesses

/-! ### Global-section module splittings -/

section SchemeGlobalModuleSplittings

/- Explicit universe `u` matches Mathlib's `Scheme.{u}` and `ModuleCat.{u} Γ(X, ⊤)`. -/
universe u

private lemma id_tensorUnit_moduleCat_global_ne_zero (X : Scheme.{u}) [Nonempty X] :
    (𝟙 (𝟙_ (ModuleCat.{u} Γ(X, ⊤))) :
      𝟙_ (ModuleCat.{u} Γ(X, ⊤)) ⟶ 𝟙_ (ModuleCat.{u} Γ(X, ⊤))) ≠ 0 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have : Nonempty (⊤ : X.Opens) := ⟨⟨x, trivial⟩⟩
  have : Nontrivial Γ(X, ⊤) := X.component_nontrivial ⊤
  intro h
  have h1 := congrArg
    (fun f : ModuleCat.of Γ(X, ⊤) Γ(X, ⊤) ⟶ ModuleCat.of Γ(X, ⊤) Γ(X, ⊤) ↦
      ModuleCat.Hom.hom f 1) h
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply] at h1
  exact one_ne_zero h1

private lemma split_ne_zero_of_comp_eq_id_right {X : Scheme.{u}} [Nonempty X]
    {M : ModuleCat.{u} Γ(X, ⊤)}
    {s : 𝟙_ (ModuleCat.{u} Γ(X, ⊤)) ⟶ M} {p : M ⟶ 𝟙_ (ModuleCat.{u} Γ(X, ⊤))}
    (hsp : s ≫ p = 𝟙 (𝟙_ (ModuleCat.{u} Γ(X, ⊤)))) :
    p ≠ 0 := by
  rintro rfl
  rw [comp_zero] at hsp
  exact id_tensorUnit_moduleCat_global_ne_zero X hsp.symm

private lemma split_ne_zero_of_comp_eq_id_left {X : Scheme.{u}} [Nonempty X]
    {M : ModuleCat.{u} Γ(X, ⊤)}
    {s : 𝟙_ (ModuleCat.{u} Γ(X, ⊤)) ⟶ M} {p : M ⟶ 𝟙_ (ModuleCat.{u} Γ(X, ⊤))}
    (hsp : s ≫ p = 𝟙 (𝟙_ (ModuleCat.{u} Γ(X, ⊤)))) :
    s ≠ 0 := by
  rintro rfl
  rw [zero_comp] at hsp
  exact id_tensorUnit_moduleCat_global_ne_zero X hsp.symm

/-- Fold morphism $p = [\mathrm{id}, \mathrm{id}]$ from $\Gamma(X, \top) \oplus \Gamma(X, \top)$ to
the monoidal unit $\Gamma(X, \top)$ in $\mathrm{Mod}_{\Gamma(X, \top)}$ on a scheme $X$. -/
noncomputable def schemeGlobalFoldHom (X : Scheme.{u}) :
    𝟙_ (ModuleCat.{u} Γ(X, ⊤)) ⊞ 𝟙_ (ModuleCat.{u} Γ(X, ⊤)) ⟶ 𝟙_ (ModuleCat.{u} Γ(X, ⊤)) :=
  biprod.desc (𝟙 _) (𝟙 _)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.schemeGlobalFoldHom` as
`biprod.desc (𝟙 _) (𝟙 _)`. -/
lemma schemeGlobalFoldHom_def (X : Scheme.{u}) :
    schemeGlobalFoldHom X = biprod.desc (𝟙 _) (𝟙 _) := by
  rfl

/-- Second-summand section $s = \mathrm{inr}$ from $\Gamma(X, \top)$ into
$\Gamma(X, \top) \oplus \Gamma(X, \top)$ in $\mathrm{Mod}_{\Gamma(X, \top)}$. -/
noncomputable def schemeGlobalSectionHom (X : Scheme.{u}) :
    𝟙_ (ModuleCat.{u} Γ(X, ⊤)) ⟶ 𝟙_ (ModuleCat.{u} Γ(X, ⊤)) ⊞ 𝟙_ (ModuleCat.{u} Γ(X, ⊤)) :=
  biprod.inr

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.schemeGlobalSectionHom` as
`biprod.inr`. -/
lemma schemeGlobalSectionHom_def (X : Scheme.{u}) :
    schemeGlobalSectionHom X = biprod.inr := by
  rfl

/-- First-summand reduced projection $c = \mathrm{fst}$ on $\Gamma(X, \top) \oplus \Gamma(X, \top)$
in $\mathrm{Mod}_{\Gamma(X, \top)}$. -/
noncomputable def schemeGlobalProjReducedHom (X : Scheme.{u}) :
    𝟙_ (ModuleCat.{u} Γ(X, ⊤)) ⊞ 𝟙_ (ModuleCat.{u} Γ(X, ⊤)) ⟶ 𝟙_ (ModuleCat.{u} Γ(X, ⊤)) :=
  biprod.fst

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.schemeGlobalProjReducedHom` as
`biprod.fst`. -/
lemma schemeGlobalProjReducedHom_def (X : Scheme.{u}) :
    schemeGlobalProjReducedHom X = biprod.fst := by
  rfl

/-- Anti-diagonal reduced inclusion $d = \mathrm{inl} - \mathrm{inr}$ into
$\Gamma(X, \top) \oplus \Gamma(X, \top)$ in $\mathrm{Mod}_{\Gamma(X, \top)}$. -/
noncomputable def schemeGlobalInclReducedHom (X : Scheme.{u}) :
    𝟙_ (ModuleCat.{u} Γ(X, ⊤)) ⟶ 𝟙_ (ModuleCat.{u} Γ(X, ⊤)) ⊞ 𝟙_ (ModuleCat.{u} Γ(X, ⊤)) :=
  biprod.inl - biprod.inr

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.schemeGlobalInclReducedHom` as
`biprod.inl - biprod.inr`. -/
lemma schemeGlobalInclReducedHom_def (X : Scheme.{u}) :
    schemeGlobalInclReducedHom X = biprod.inl - biprod.inr := by
  rfl

/-- Diagonal morphism $\delta = \mathrm{inl} + \mathrm{inr}$ into
$\Gamma(X, \top) \oplus \Gamma(X, \top)$ in $\mathrm{Mod}_{\Gamma(X, \top)}$. -/
noncomputable def schemeGlobalDiagHom (X : Scheme.{u}) :
    𝟙_ (ModuleCat.{u} Γ(X, ⊤)) ⟶ 𝟙_ (ModuleCat.{u} Γ(X, ⊤)) ⊞ 𝟙_ (ModuleCat.{u} Γ(X, ⊤)) :=
  biprod.inl + biprod.inr

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.schemeGlobalDiagHom` as
`biprod.inl + biprod.inr`. -/
lemma schemeGlobalDiagHom_def (X : Scheme.{u}) :
    schemeGlobalDiagHom X = biprod.inl + biprod.inr := by
  rfl

/-- Positive witness of `PaperLib.AlgebraicGeometry.IsRationalPointUpToHomotopy` on
$\Gamma(X, \top) \oplus \Gamma(X, \top) \to \Gamma(X, \top)$ in $\mathrm{Mod}_{\Gamma(X, \top)}$.
-/
theorem isRationalPointUpToHomotopy_schemeGlobal (X : Scheme.{u}) :
    IsRationalPointUpToHomotopy (schemeGlobalFoldHom X) (schemeGlobalSectionHom X) :=
  biprod.inr_desc (𝟙 _) (𝟙 _)

/-- On any nonempty scheme $X$, replacing the section by the anti-diagonal kernel inclusion
$d = \mathrm{inl} - \mathrm{inr}$ violates
`PaperLib.AlgebraicGeometry.IsRationalPointUpToHomotopy`. -/
theorem not_isRationalPointUpToHomotopy_schemeGlobalInclReduced (X : Scheme.{u}) [Nonempty X] :
    ¬ IsRationalPointUpToHomotopy (schemeGlobalFoldHom X) (schemeGlobalInclReducedHom X) := by
  rw [isRationalPointUpToHomotopy_iff]
  intro h
  have hz : schemeGlobalInclReducedHom X ≫ schemeGlobalFoldHom X = 0 := by
    rw [schemeGlobalInclReducedHom_def, schemeGlobalFoldHom_def, Preadditive.sub_comp,
      biprod.inl_desc, biprod.inr_desc, sub_self]
  rw [hz] at h
  exact id_tensorUnit_moduleCat_global_ne_zero X h.symm

/-- Anti-diagonal `PaperLib.AlgebraicGeometry.PointedSplitting` of
$\Gamma(X, \top) \oplus \Gamma(X, \top) \to \Gamma(X, \top)$ in $\mathrm{Mod}_{\Gamma(X, \top)}$ on
any scheme $X$. -/
@[expose, simps]
noncomputable def schemeGlobalPointedSplitting (X : Scheme.{u}) :
    PointedSplitting (schemeGlobalFoldHom X) (schemeGlobalSectionHom X) where
  reducedObj := 𝟙_ (ModuleCat.{u} Γ(X, ⊤))
  projReduced := schemeGlobalProjReducedHom X
  inclReduced := schemeGlobalInclReducedHom X
  inclReduced_comp_projReduced := by
    rw [schemeGlobalInclReducedHom_def, schemeGlobalProjReducedHom_def, Preadditive.sub_comp,
      biprod.inl_fst, biprod.inr_fst, sub_zero]
  inclReduced_comp_proj := by
    rw [schemeGlobalInclReducedHom_def, schemeGlobalFoldHom_def, Preadditive.sub_comp,
      biprod.inl_desc, biprod.inr_desc, sub_self]
  section_comp_projReduced := by
    rw [schemeGlobalSectionHom_def, schemeGlobalProjReducedHom_def]
    exact biprod.inr_fst
  section_comp_proj := by
    rw [schemeGlobalSectionHom_def, schemeGlobalFoldHom_def]
    exact biprod.inr_desc _ _
  total := by
    rw [schemeGlobalProjReducedHom_def, schemeGlobalInclReducedHom_def, schemeGlobalFoldHom_def,
      schemeGlobalSectionHom_def]
    apply biprod.hom_ext'
    · rw [Preadditive.comp_add, Category.comp_id, biprod.inl_fst_assoc, biprod.inl_desc_assoc,
        Category.id_comp]
      abel
    · rw [Preadditive.comp_add, Category.comp_id, biprod.inr_fst_assoc, zero_comp, zero_add,
        biprod.inr_desc_assoc, Category.id_comp]

/-- On any nonempty scheme $X$, `PaperLib.AlgebraicGeometry.schemeGlobalFoldHom` is non-zero. -/
theorem schemeGlobalFoldHom_ne_zero (X : Scheme.{u}) [Nonempty X] :
    schemeGlobalFoldHom X ≠ 0 := by
  exact split_ne_zero_of_comp_eq_id_right (isRationalPointUpToHomotopy_schemeGlobal X)

/-- On any nonempty scheme $X$, `PaperLib.AlgebraicGeometry.schemeGlobalSectionHom` is non-zero. -/
theorem schemeGlobalSectionHom_ne_zero (X : Scheme.{u}) [Nonempty X] :
    schemeGlobalSectionHom X ≠ 0 := by
  exact split_ne_zero_of_comp_eq_id_left (isRationalPointUpToHomotopy_schemeGlobal X)

/-- On any nonempty scheme $X$, `PaperLib.AlgebraicGeometry.schemeGlobalProjReducedHom` is
non-zero. -/
theorem schemeGlobalProjReducedHom_ne_zero (X : Scheme.{u}) [Nonempty X] :
    schemeGlobalProjReducedHom X ≠ 0 := by
  exact split_ne_zero_of_comp_eq_id_right
    (schemeGlobalPointedSplitting X).inclReduced_comp_projReduced

/-- On any nonempty scheme $X$, `PaperLib.AlgebraicGeometry.schemeGlobalInclReducedHom` is
non-zero. -/
theorem schemeGlobalInclReducedHom_ne_zero (X : Scheme.{u}) [Nonempty X] :
    schemeGlobalInclReducedHom X ≠ 0 := by
  exact split_ne_zero_of_comp_eq_id_left
    (schemeGlobalPointedSplitting X).inclReduced_comp_projReduced

/-- Over a characteristic-zero field $K$, the diagonal morphism
$\delta = \mathrm{inl} + \mathrm{inr}$ on $\Gamma(\mathbb{P}^1_K, \top) \oplus
\Gamma(\mathbb{P}^1_K, \top)$ violates the kernel orthogonality condition $p \circ \delta = 0$. -/
theorem projLineDiagHom_comp_foldHom_ne_zero (K : Type u) [Field K] [CharZero K] :
    schemeGlobalDiagHom (projectiveLine K) ≫ schemeGlobalFoldHom (projectiveLine K) ≠ 0 := by
  intro hp0
  have hsum :
      (𝟙 (𝟙_ (ModuleCat.{u} Γ(projectiveLine K, ⊤))) +
        𝟙 (𝟙_ (ModuleCat.{u} Γ(projectiveLine K, ⊤)))) = 0 := by
    rw [schemeGlobalDiagHom_def, schemeGlobalFoldHom_def, Preadditive.add_comp,
      biprod.inl_desc, biprod.inr_desc] at hp0
    exact hp0
  have htwo : (2 : Γ(projectiveLine K, ⊤)) = 0 := by
    let R := Γ(projectiveLine K, ⊤)
    have hsum' : (𝟙 (ModuleCat.of R R) + 𝟙 (ModuleCat.of R R)) = 0 := hsum
    have h1 := congrArg (fun f : ModuleCat.of R R ⟶ ModuleCat.of R R ↦ f.hom 1) hsum'
    simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_id, LinearMap.id_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply, one_add_one_eq_two] at h1
    exact h1
  let ψ : Γ(projectiveLine K, ⊤) →+* K :=
    ((projectiveLine.infinitySection K).appTop ≫ (Scheme.ΓSpecIso (.of K)).hom).hom
  have h2 : (2 : K) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg ψ htwo
  exact two_ne_zero h2

end SchemeGlobalModuleSplittings

end PaperLib.AlgebraicGeometry
