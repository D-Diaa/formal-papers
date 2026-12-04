module

public import PaperLib.Algebra.KTheory.QuillenQ.Core
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.CategoryTheory.Exact.Bicartesian
public import TauCeti.CategoryTheory.Exact.Karoubi

/-!
# Quillen Exact Structures, Admissible Factorizations, and Bicartesian Squares

Given an additive category `C` with a Quillen exact structure `E : TauCeti.ExactStructure C`
(Quillen 1973, §1; Bühler 2010, §§2–10, 13; Srinivas 1996, Ch. 2; Weibel 2013, Ch. II, §7 and
Ch. IV, §6), this module develops the structural foundations of admissible factorizations,
bicartesian squares in conflation ladders, Quillen's obscure axiom, the exact-structure lattice
sandwich, isomorphism classification in `QuillenQ E`, and concrete module-category realizations.

## Main declarations

* `AdmissibleFactorization`: explicit `E`-admissible factorizations `X ↠ img ↣ Y` with constructors
  `AdmissibleFactorization.ofId`, `AdmissibleFactorization.ofZero`,
  `AdmissibleFactorization.ofInflation`, `AdmissibleFactorization.ofDeflation`,
  `AdmissibleFactorization.precompDeflation`, `AdmissibleFactorization.postcompInflation`, and
  `AdmissibleFactorization.biprodMap`.
* `AdmissibleFactorization.imageIso`, `AdmissibleFactorization.existsUnique_imageIso`,
  `isInflation_iff_isAdmissible_and_mono`, `isDeflation_iff_isAdmissible_and_epi`, and
  `isAdmissible_biprodMap`: uniqueness up to unique isomorphism of admissible images, epi-mono
  characterizations of inflations and deflations, and biproduct closure of admissible morphisms.
* `isInflation_biprod_lift_of_left`, `isDeflation_biprod_desc_of_left`,
  `bicartesianSq_left_of_conflation_isIso₃`, and `bicartesianSq_right_of_conflation_isIso₁`:
  biproduct-graph inflations/deflations and bicartesian squares in morphisms of conflations.
* `isInflation_comp_biprod_inl_of_comp_isInflation`,
  `isInflation_of_comp_isInflation_of_hasCokernel`, `isInflation_of_comp_isInflation`, and
  `isInflation_of_isSplitMono` (together with their deflation duals): Quillen's obscure axiom in
  stabilized, cokernel-existence, and idempotent-complete forms.
* `exactStructure_conflation_sandwich`, `inflationHom_iso_hom_eq_deflationHom_iso_inv`,
  `isoOfIso`, `isIso_homMk_iff`, `isIso_inflationHom_iff`, `isIso_deflationHom_iff`, and
  `nonempty_mkObj_iso_iff`: the `split ⊆ E ⊆ abelian` lattice sandwich and complete classification
  of isomorphisms in `QuillenQ E`.
* `finiteProjectiveModulesExactStructure_conflation_iff_splitting`,
  `finiteModulesExactStructure_eq_split_of_divisionRing`, `zmodTwoFG`, `intMulTwoHom`,
  `intModTwoHom`, `intDoublingShortComplex`, `isEmpty_splitting_intDoublingShortComplex`,
  `split_ne_finiteModulesExactStructure_int`, and `nontrivial_exactStructure_fgModuleCat_int`:
  concrete module-category realizations and strict separation of `split` and `abelian` exact
  structures on `FGModuleCat ℤ`.
-/

public section

noncomputable section

namespace PaperLib.Algebra.KTheory.ConflationTheory

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents ZeroObject
open Algebra.KTheory

universe v u

/-! ### Admissible factorizations and canonical image uniqueness -/

section AdmissibleFactorizations

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- An explicit `E`-admissible factorization `X ↠ img ↣ Y` of a morphism `f : X ⟶ Y` in a Quillen
exact structure `E : TauCeti.ExactStructure C`, consisting of an intermediate image object `img`, an
`E`-deflation `defl : X ⟶ img`, and an `E`-inflation `infl : img ⟶ Y` with `defl ≫ infl = f`. -/
structure AdmissibleFactorization (E : TauCeti.ExactStructure C) {X Y : C} (f : X ⟶ Y) :
    Type (max u v) where
  /-- Intermediate image object of the factorization. -/
  img : C
  /-- Deflation leg `X ↠ img`. -/
  defl : X ⟶ img
  /-- Inflation leg `img ↣ Y`. -/
  infl : img ⟶ Y
  /-- Witness that `defl` is an `E`-deflation. -/
  isDeflation_defl : E.IsDeflation defl
  /-- Witness that `infl` is an `E`-inflation. -/
  isInflation_infl : E.IsInflation infl
  /-- Factorization identity `defl ≫ infl = f`. -/
  fac : defl ≫ infl = f

namespace AdmissibleFactorization

variable {E : TauCeti.ExactStructure C}

/-- Tautological admissible factorization `X ↠ X ↣ X` of the identity morphism `𝟙 X`. -/
@[expose, simps]
def ofId (E : TauCeti.ExactStructure C) (X : C) : AdmissibleFactorization E (𝟙 X) where
  img := X
  defl := 𝟙 X
  infl := 𝟙 X
  isDeflation_defl := E.isDeflation_id X
  isInflation_infl := E.isInflation_id X
  fac := Category.id_comp (𝟙 X)

/-- Canonical admissible factorization `X ↠ 0 ↣ Y` of the zero morphism `0 : X ⟶ Y` through the
chosen zero object `0 : C`. -/
@[expose, simps]
def ofZero (E : TauCeti.ExactStructure C) (X Y : C) : AdmissibleFactorization E (0 : X ⟶ Y) where
  img := 0
  defl := 0
  infl := 0
  isDeflation_defl := E.toConflationClass.isDeflation_g (E.conflation_id_zero X)
  isInflation_infl := E.toConflationClass.isInflation_f (E.conflation_zero_id Y)
  fac := Limits.zero_comp

/-- Canonical admissible factorization `X ↠ X ↣ Y` of an `E`-inflation `i : X ⟶ Y`. -/
@[expose, simps]
def ofInflation {X Y : C} (i : X ⟶ Y) (hi : E.IsInflation i) : AdmissibleFactorization E i where
  img := X
  defl := 𝟙 X
  infl := i
  isDeflation_defl := E.isDeflation_id X
  isInflation_infl := hi
  fac := Category.id_comp i

/-- Canonical admissible factorization `X ↠ Y ↣ Y` of an `E`-deflation `p : X ⟶ Y`. -/
@[expose, simps]
def ofDeflation {X Y : C} (p : X ⟶ Y) (hp : E.IsDeflation p) : AdmissibleFactorization E p where
  img := Y
  defl := p
  infl := 𝟙 Y
  isDeflation_defl := hp
  isInflation_infl := E.isInflation_id Y
  fac := Category.comp_id p

/-- Precomposing an admissible factorization `F` of `f : X ⟶ Y` with a deflation `q : W ⟶ X`
produces an admissible factorization of `q ≫ f`. -/
@[expose, simps]
def precompDeflation {W X Y : C} {q : W ⟶ X} {f : X ⟶ Y}
    (hq : E.IsDeflation q) (F : AdmissibleFactorization E f) :
    AdmissibleFactorization E (q ≫ f) where
  img := F.img
  defl := q ≫ F.defl
  infl := F.infl
  isDeflation_defl := E.isDeflation_comp q F.defl hq F.isDeflation_defl
  isInflation_infl := F.isInflation_infl
  fac := by
    rw [Category.assoc, F.fac]

/-- Postcomposing an admissible factorization `F` of `f : X ⟶ Y` with an inflation `j : Y ⟶ Z`
produces an admissible factorization of `f ≫ j`. -/
@[expose, simps]
def postcompInflation {X Y Z : C} {f : X ⟶ Y} {j : Y ⟶ Z}
    (F : AdmissibleFactorization E f) (hj : E.IsInflation j) :
    AdmissibleFactorization E (f ≫ j) where
  img := F.img
  defl := F.defl
  infl := F.infl ≫ j
  isDeflation_defl := F.isDeflation_defl
  isInflation_infl := E.isInflation_comp F.infl j F.isInflation_infl hj
  fac := by
    rw [← Category.assoc, F.fac]

/-- Binary biproduct of two admissible factorizations `F₁` of `f₁` and `F₂` of `f₂`, yielding an
admissible factorization of `biprod.map f₁ f₂`. -/
@[expose, simps]
def biprodMap {X₁ Y₁ X₂ Y₂ : C} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    (F₁ : AdmissibleFactorization E f₁) (F₂ : AdmissibleFactorization E f₂) :
    AdmissibleFactorization E (biprod.map f₁ f₂) where
  img := F₁.img ⊞ F₂.img
  defl := biprod.map F₁.defl F₂.defl
  infl := biprod.map F₁.infl F₂.infl
  isDeflation_defl := E.isDeflation_biprod F₁.isDeflation_defl F₂.isDeflation_defl
  isInflation_infl := E.isInflation_biprod F₁.isInflation_infl F₂.isInflation_infl
  fac := by
    apply biprod.hom_ext
    · apply biprod.hom_ext'
      · simp [F₁.fac]
      · simp
    · apply biprod.hom_ext'
      · simp
      · simp [F₂.fac]

/-- The canonical isomorphism `F₁.img ≅ F₂.img` between the intermediate image objects of any two
admissible factorizations `F₁` and `F₂` of the same morphism `f : X ⟶ Y`. -/
def imageIso {X Y : C} {f : X ⟶ Y}
    (F₁ F₂ : AdmissibleFactorization E f) : F₁.img ≅ F₂.img :=
  (TauCeti.ConflationClass.existsUnique_admissibleFactorization_iso
    F₁.isDeflation_defl F₁.isInflation_infl
    F₂.isDeflation_defl F₂.isInflation_infl
    (F₁.fac.trans F₂.fac.symm)).choose

/-- Compatibility of `imageIso` with the deflation legs:
`F₁.defl ≫ (F₁.imageIso F₂).hom = F₂.defl`. -/
@[simp, reassoc]
theorem defl_imageIso_hom {X Y : C} {f : X ⟶ Y}
    (F₁ F₂ : AdmissibleFactorization E f) :
    F₁.defl ≫ (F₁.imageIso F₂).hom = F₂.defl :=
  (TauCeti.ConflationClass.existsUnique_admissibleFactorization_iso
    F₁.isDeflation_defl F₁.isInflation_infl
    F₂.isDeflation_defl F₂.isInflation_infl
    (F₁.fac.trans F₂.fac.symm)).choose_spec.1.1

/-- Compatibility of `imageIso` with the inflation legs:
`(F₁.imageIso F₂).hom ≫ F₂.infl = F₁.infl`. -/
@[simp, reassoc]
theorem imageIso_hom_infl {X Y : C} {f : X ⟶ Y}
    (F₁ F₂ : AdmissibleFactorization E f) :
    (F₁.imageIso F₂).hom ≫ F₂.infl = F₁.infl :=
  (TauCeti.ConflationClass.existsUnique_admissibleFactorization_iso
    F₁.isDeflation_defl F₁.isInflation_infl
    F₂.isDeflation_defl F₂.isInflation_infl
    (F₁.fac.trans F₂.fac.symm)).choose_spec.1.2

/-- Any isomorphism `e : F₁.img ≅ F₂.img` compatible with the deflation legs equals `imageIso`. -/
theorem eq_imageIso_of_defl_comp {X Y : C} {f : X ⟶ Y}
    (F₁ F₂ : AdmissibleFactorization E f) {e : F₁.img ≅ F₂.img}
    (he : F₁.defl ≫ e.hom = F₂.defl) :
    e = F₁.imageIso F₂ := by
  have hepi : Epi F₁.defl := F₁.isDeflation_defl.epi
  apply CategoryTheory.Iso.ext
  rw [← cancel_epi F₁.defl, he, defl_imageIso_hom]

/-- Any isomorphism `e : F₁.img ≅ F₂.img` compatible with the inflation legs equals `imageIso`. -/
theorem eq_imageIso_of_comp_infl {X Y : C} {f : X ⟶ Y}
    (F₁ F₂ : AdmissibleFactorization E f) {e : F₁.img ≅ F₂.img}
    (he : e.hom ≫ F₂.infl = F₁.infl) :
    e = F₁.imageIso F₂ := by
  have hmono : Mono F₂.infl := F₂.isInflation_infl.mono
  apply CategoryTheory.Iso.ext
  rw [← cancel_mono F₂.infl, he, imageIso_hom_infl]

/-- Uniqueness up to unique isomorphism of admissible image objects for `f : X ⟶ Y`. -/
theorem existsUnique_imageIso {X Y : C} {f : X ⟶ Y}
    (F₁ F₂ : AdmissibleFactorization E f) :
    ∃! e : F₁.img ≅ F₂.img, F₁.defl ≫ e.hom = F₂.defl ∧ e.hom ≫ F₂.infl = F₁.infl :=
  ⟨F₁.imageIso F₂, ⟨F₁.defl_imageIso_hom F₂, F₁.imageIso_hom_infl F₂⟩,
    fun _ h ↦ F₁.eq_imageIso_of_defl_comp F₂ h.1⟩

/-- In any admissible factorization of a monomorphism `f`, the deflation leg is an isomorphism. -/
theorem isIso_defl_of_mono {X Y : C} {f : X ⟶ Y} [Mono f]
    (F : AdmissibleFactorization E f) : IsIso F.defl := by
  have hcomp : Mono (F.defl ≫ F.infl) := F.fac.symm ▸ inferInstance
  have hmono : Mono F.defl := mono_of_mono F.defl F.infl
  have hreg : IsRegularEpi F.defl := F.isDeflation_defl.isRegularEpi
  exact isIso_of_mono_of_strongEpi F.defl

/-- In any admissible factorization of an epimorphism `f`, the inflation leg is an isomorphism. -/
theorem isIso_infl_of_epi {X Y : C} {f : X ⟶ Y} [Epi f]
    (F : AdmissibleFactorization E f) : IsIso F.infl := by
  have hcomp : Epi (F.defl ≫ F.infl) := F.fac.symm ▸ inferInstance
  have hepi : Epi F.infl := epi_of_epi F.defl F.infl
  have hreg : IsRegularMono F.infl := F.isInflation_infl.isRegularMono
  exact isIso_of_epi_of_strongMono F.infl

end AdmissibleFactorization

/-- A morphism `f : X ⟶ Y` is `E`-admissible if and only if `AdmissibleFactorization E f` is
nonempty. -/
theorem nonempty_admissibleFactorization_iff {E : TauCeti.ExactStructure C}
    {X Y : C} (f : X ⟶ Y) :
    Nonempty (AdmissibleFactorization E f) ↔ E.IsAdmissible f := by
  rw [E.isAdmissible_iff]
  constructor
  · rintro ⟨F⟩
    exact ⟨F.img, F.defl, F.infl, F.isDeflation_defl, F.isInflation_infl, F.fac⟩
  · rintro ⟨I, p, i, hp, hi, hfac⟩
    exact ⟨⟨I, p, i, hp, hi, hfac⟩⟩

/-- Inflations are precisely the admissible monomorphisms. -/
theorem isInflation_iff_isAdmissible_and_mono {E : TauCeti.ExactStructure C}
    {X Y : C} (f : X ⟶ Y) :
    E.IsInflation f ↔ E.IsAdmissible f ∧ Mono f := by
  constructor
  · intro hf
    exact ⟨TauCeti.ExactStructure.isAdmissible_of_isInflation hf, hf.mono⟩
  · rintro ⟨hadm, hmono⟩
    exact (TauCeti.ExactStructure.isAdmissible_iff_isInflation f).mp hadm

/-- Deflations are precisely the admissible epimorphisms. -/
theorem isDeflation_iff_isAdmissible_and_epi {E : TauCeti.ExactStructure C}
    {X Y : C} (f : X ⟶ Y) :
    E.IsDeflation f ↔ E.IsAdmissible f ∧ Epi f := by
  constructor
  · intro hf
    exact ⟨TauCeti.ExactStructure.isAdmissible_of_isDeflation hf, hf.epi⟩
  · rintro ⟨hadm, hepi⟩
    exact (TauCeti.ExactStructure.isAdmissible_iff_isDeflation f).mp hadm

/-- Precomposing an admissible morphism with a deflation preserves admissibility. -/
theorem isAdmissible_precomp_deflation {E : TauCeti.ExactStructure C}
    {W X Y : C} {q : W ⟶ X} {f : X ⟶ Y}
    (hq : E.IsDeflation q) (hf : E.IsAdmissible f) :
    E.IsAdmissible (q ≫ f) := by
  obtain ⟨F⟩ := (nonempty_admissibleFactorization_iff f).mpr hf
  exact (nonempty_admissibleFactorization_iff (q ≫ f)).mp ⟨F.precompDeflation hq⟩

/-- Postcomposing an admissible morphism with an inflation preserves admissibility. -/
theorem isAdmissible_postcomp_inflation {E : TauCeti.ExactStructure C}
    {X Y Z : C} {f : X ⟶ Y} {j : Y ⟶ Z}
    (hf : E.IsAdmissible f) (hj : E.IsInflation j) :
    E.IsAdmissible (f ≫ j) := by
  obtain ⟨F⟩ := (nonempty_admissibleFactorization_iff f).mpr hf
  exact (nonempty_admissibleFactorization_iff (f ≫ j)).mp ⟨F.postcompInflation hj⟩

/-- Binary biproducts preserve admissible morphisms: if `f₁` and `f₂` are `E`-admissible, then
`biprod.map f₁ f₂` is `E`-admissible. -/
theorem isAdmissible_biprodMap {E : TauCeti.ExactStructure C}
    {X₁ Y₁ X₂ Y₂ : C} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    (hf₁ : E.IsAdmissible f₁) (hf₂ : E.IsAdmissible f₂) :
    E.IsAdmissible (biprod.map f₁ f₂) := by
  obtain ⟨F₁⟩ := (nonempty_admissibleFactorization_iff f₁).mpr hf₁
  obtain ⟨F₂⟩ := (nonempty_admissibleFactorization_iff f₂).mpr hf₂
  exact (nonempty_admissibleFactorization_iff (biprod.map f₁ f₂)).mp ⟨F₁.biprodMap F₂⟩

end AdmissibleFactorizations

/-! ### Biproduct-graph morphisms and bicartesian squares in conflation ladders -/

section GraphAndBicartesian

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- For any inflation `i : X ⟶ Y` and any morphism `g : X ⟶ Z`, the biproduct lift
`biprod.lift i g : X ⟶ Y ⊞ Z` is an `E`-inflation. -/
theorem isInflation_biprod_lift_of_left {E : TauCeti.ExactStructure C}
    {X Y Z : C} {i : X ⟶ Y} (hi : E.IsInflation i) (g : X ⟶ Z) :
    E.IsInflation (biprod.lift i g) := by
  have hgraph : E.IsInflation (biprod.lift (𝟙 X) g) :=
    E.isInflation_of_split_isInflation
      (TauCeti.ExactStructure.split_isInflation_biprod_lift_id_left g)
  have hmap : E.IsInflation (biprod.map i (𝟙 Z)) := E.isInflation_biprod_id hi Z
  have hfac : biprod.lift (𝟙 X) g ≫ biprod.map i (𝟙 Z) = biprod.lift i g := by
    apply biprod.hom_ext
    · simp
    · simp
  change E.inflations (biprod.lift i g)
  rw [← hfac]
  exact E.isInflation_comp _ _ hgraph hmap

/-- For any morphism `g : X ⟶ Z` and any inflation `i : X ⟶ Y`, the biproduct lift
`biprod.lift g i : X ⟶ Z ⊞ Y` is an `E`-inflation. -/
theorem isInflation_biprod_lift_of_right {E : TauCeti.ExactStructure C}
    {X Y Z : C} (g : X ⟶ Z) {i : X ⟶ Y} (hi : E.IsInflation i) :
    E.IsInflation (biprod.lift g i) := by
  have hleft : E.IsInflation (biprod.lift i g) := isInflation_biprod_lift_of_left hi g
  have hfac : biprod.lift i g ≫ (biprod.braiding Y Z).hom = biprod.lift g i := by
    apply biprod.hom_ext
    · simp
    · simp
  change E.inflations (biprod.lift g i)
  rw [← hfac]
  exact (E.inflations.cancel_right_of_respectsIso (biprod.lift i g) (biprod.braiding Y Z).hom).mpr
    hleft

/-- In every exact structure `E`, the graph morphism `biprod.lift (𝟙 X) g : X ⟶ X ⊞ Z` is an
`E`-inflation. -/
theorem isInflation_biprod_graph (E : TauCeti.ExactStructure C) {X Z : C} (g : X ⟶ Z) :
    E.IsInflation (biprod.lift (𝟙 X) g) :=
  isInflation_biprod_lift_of_left (E.isInflation_id X) g

/-- For any deflation `p : Y ⟶ X` and any morphism `g : Z ⟶ X`, the biproduct descent
`biprod.desc p g : Y ⊞ Z ⟶ X` is an `E`-deflation. -/
theorem isDeflation_biprod_desc_of_left {E : TauCeti.ExactStructure C}
    {X Y Z : C} {p : Y ⟶ X} (hp : E.IsDeflation p) (g : Z ⟶ X) :
    E.IsDeflation (biprod.desc p g) := by
  have hmap : E.IsDeflation (biprod.map p (𝟙 Z)) := E.isDeflation_biprod_id hp Z
  have hcograph : E.IsDeflation (biprod.desc (𝟙 X) g) :=
    E.isDeflation_of_split_isDeflation
      (TauCeti.ExactStructure.split_isDeflation_biprod_desc_id_left g)
  have hfac : biprod.map p (𝟙 Z) ≫ biprod.desc (𝟙 X) g = biprod.desc p g := by
    apply biprod.hom_ext'
    · simp
    · simp
  change E.deflations (biprod.desc p g)
  rw [← hfac]
  exact E.isDeflation_comp _ _ hmap hcograph

/-- For any morphism `g : Z ⟶ X` and any deflation `p : Y ⟶ X`, the biproduct descent
`biprod.desc g p : Z ⊞ Y ⟶ X` is an `E`-deflation. -/
theorem isDeflation_biprod_desc_of_right {E : TauCeti.ExactStructure C}
    {X Y Z : C} (g : Z ⟶ X) {p : Y ⟶ X} (hp : E.IsDeflation p) :
    E.IsDeflation (biprod.desc g p) := by
  have hleft : E.IsDeflation (biprod.desc p g) := isDeflation_biprod_desc_of_left hp g
  have hfac : (biprod.braiding Z Y).hom ≫ biprod.desc p g = biprod.desc g p := by
    apply biprod.hom_ext'
    · simp
    · simp
  change E.deflations (biprod.desc g p)
  rw [← hfac]
  exact (E.deflations.cancel_left_of_respectsIso (biprod.braiding Z Y).hom (biprod.desc p g)).mpr
    hleft

/-- In every exact structure `E`, the codiagonal shear `biprod.desc (𝟙 X) g : X ⊞ Z ⟶ X` is an
`E`-deflation. -/
theorem isDeflation_biprod_cograph (E : TauCeti.ExactStructure C) {X Z : C} (g : Z ⟶ X) :
    E.IsDeflation (biprod.desc (𝟙 X) g) :=
  isDeflation_biprod_desc_of_left (E.isDeflation_id X) g

/-- For a morphism of `E`-conflations `φ : S ⟶ T` whose third component `φ.τ₃` is an isomorphism,
the left commutative square `(S.f, φ.τ₁, φ.τ₂, T.f)` is bicartesian (both pushout and pullback). -/
theorem bicartesianSq_left_of_conflation_isIso₃ (E : TauCeti.ExactStructure C)
    {S T : ShortComplex C} (φ : S ⟶ T) (hS : E.Conflation S) (hT : E.Conflation T)
    [IsIso φ.τ₃] :
    BicartesianSq S.f φ.τ₁ φ.τ₂ T.f :=
  E.bicartesianSq_of_isPushout_of_isInflation
    (E.toConflationClass.isInflation_f hS)
    (E.isPushout_of_conflation_of_isIso₃ φ hS hT)

/-- In a commutative ladder between two `E`-conflations sharing the same third object `Z` with
identity map on `Z`, the left square `(i₁, τ₁, τ₂, i₂)` is bicartesian. -/
theorem bicartesianSq_left_of_conflation_id₃ (E : TauCeti.ExactStructure C)
    {X₁ X₂ Z Y₁ Y₂ : C} {i₁ : X₁ ⟶ X₂} {p₁ : X₂ ⟶ Z} {h₁ : i₁ ≫ p₁ = 0}
    {i₂ : Y₁ ⟶ Y₂} {p₂ : Y₂ ⟶ Z} {h₂ : i₂ ≫ p₂ = 0}
    (hS : E.Conflation (ShortComplex.mk i₁ p₁ h₁))
    (hT : E.Conflation (ShortComplex.mk i₂ p₂ h₂))
    {τ₁ : X₁ ⟶ Y₁} {τ₂ : X₂ ⟶ Y₂}
    (comm₁₂ : τ₁ ≫ i₂ = i₁ ≫ τ₂) (comm₂₃ : τ₂ ≫ p₂ = p₁) :
    BicartesianSq i₁ τ₁ τ₂ i₂ := by
  let φ : ShortComplex.mk i₁ p₁ h₁ ⟶ ShortComplex.mk i₂ p₂ h₂ :=
    { τ₁ := τ₁
      τ₂ := τ₂
      τ₃ := 𝟙 Z
      comm₁₂ := comm₁₂
      comm₂₃ := by simpa using comm₂₃ }
  exact bicartesianSq_left_of_conflation_isIso₃ E φ hS hT

/-- For a morphism of `E`-conflations `φ : S ⟶ T` whose first component `φ.τ₁` is an isomorphism,
the right commutative square `(φ.τ₂, S.g, T.g, φ.τ₃)` is bicartesian (both pullback and pushout). -/
theorem bicartesianSq_right_of_conflation_isIso₁ (E : TauCeti.ExactStructure C)
    {S T : ShortComplex C} (φ : S ⟶ T) (hS : E.Conflation S) (hT : E.Conflation T)
    [IsIso φ.τ₁] :
    BicartesianSq φ.τ₂ S.g T.g φ.τ₃ :=
  E.bicartesianSq_of_isPullback_of_isDeflation
    (E.toConflationClass.isDeflation_g hT)
    (E.isPullback_of_conflation_of_isIso₁ φ hS hT)

/-- In a commutative ladder between two `E`-conflations sharing the same first object `X` with
identity map on `X`, the right square `(τ₂, p₁, p₂, τ₃)` is bicartesian. -/
theorem bicartesianSq_right_of_conflation_id₁ (E : TauCeti.ExactStructure C)
    {X X₂ X₃ Y₂ Y₃ : C} {i₁ : X ⟶ X₂} {p₁ : X₂ ⟶ X₃} {h₁ : i₁ ≫ p₁ = 0}
    {i₂ : X ⟶ Y₂} {p₂ : Y₂ ⟶ Y₃} {h₂ : i₂ ≫ p₂ = 0}
    (hS : E.Conflation (ShortComplex.mk i₁ p₁ h₁))
    (hT : E.Conflation (ShortComplex.mk i₂ p₂ h₂))
    {τ₂ : X₂ ⟶ Y₂} {τ₃ : X₃ ⟶ Y₃}
    (comm₁₂ : i₁ ≫ τ₂ = i₂) (comm₂₃ : τ₂ ≫ p₂ = p₁ ≫ τ₃) :
    BicartesianSq τ₂ p₁ p₂ τ₃ := by
  let φ : ShortComplex.mk i₁ p₁ h₁ ⟶ ShortComplex.mk i₂ p₂ h₂ :=
    { τ₁ := 𝟙 X
      τ₂ := τ₂
      τ₃ := τ₃
      comm₁₂ := by simpa using comm₁₂.symm
      comm₂₃ := comm₂₃ }
  exact bicartesianSq_right_of_conflation_isIso₁ E φ hS hT

end GraphAndBicartesian

/-! ### Quillen's obscure axiom and weakly idempotent-complete refinements -/

section ObscureAxiom

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Core pushout-shear conflation behind Quillen's obscure axiom: whenever `i ≫ g` is an
`E`-inflation and `sq : IsPushout (i ≫ g) i u w`, the stabilized biproduct sequence
`X ⟶ Y ⊞ Z ⟶ P` with maps `i ≫ biprod.inl` and `biprod.desc (w - g ≫ u) u` is an `E`-conflation. -/
private theorem conflation_biprod_of_isPushout_comp_isInflation {E : TauCeti.ExactStructure C}
    {X Y Z P : C} {i : X ⟶ Y} {g : Y ⟶ Z} {u : Z ⟶ P} {w : Y ⟶ P}
    (hig : E.IsInflation (i ≫ g)) (sq : IsPushout (i ≫ g) i u w) :
    E.Conflation (ShortComplex.mk (i ≫ biprod.inl) (biprod.desc (w - g ≫ u) u) (by
      rw [Category.assoc, biprod.inl_desc, Preadditive.comp_sub, ← Category.assoc, ← sq.w,
        Category.assoc, sub_self])) := by
  have hbase : E.Conflation sq.toCommSq.shortComplex :=
    E.conflation_shortComplex_of_isPushout_of_isInflation hig sq
  let e₁ : X ≅ X :=
    { hom := -𝟙 X
      inv := -𝟙 X
      hom_inv_id := by simp
      inv_hom_id := by simp }
  let e₂ : Z ⊞ Y ≅ Y ⊞ Z :=
    { hom := biprod.lift biprod.snd (biprod.fst + biprod.snd ≫ g)
      inv := biprod.lift (biprod.snd - biprod.fst ≫ g) biprod.fst
      hom_inv_id := by
        apply biprod.hom_ext'
        all_goals apply biprod.hom_ext
        all_goals simp
      inv_hom_id := by
        apply biprod.hom_ext'
        all_goals apply biprod.hom_ext
        all_goals simp }
  refine E.toConflationClass.conflation_of_iso
    (ShortComplex.isoMk e₁ e₂ (CategoryTheory.Iso.refl P) ?_ ?_) hbase
  · dsimp [CommSq.shortComplex, e₁, e₂]
    apply biprod.hom_ext
    all_goals simp
  · dsimp [CommSq.shortComplex, e₂]
    apply biprod.hom_ext'
    all_goals simp [Preadditive.add_comp, Category.assoc]

/-- Dual pullback-shear conflation behind Quillen's obscure axiom for deflations: whenever
`f ≫ p` is an `E`-deflation and `sq : IsPullback u w (f ≫ p) p`, the stabilized biproduct sequence
`P ⟶ Y ⊞ X ⟶ Z` with maps `biprod.lift (w - u ≫ f) u` and `biprod.fst ≫ p` is an `E`-conflation. -/
private theorem conflation_biprod_of_isPullback_comp_isDeflation {E : TauCeti.ExactStructure C}
    {X Y Z P : C} {f : X ⟶ Y} {p : Y ⟶ Z} {u : P ⟶ X} {w : P ⟶ Y}
    (hfp : E.IsDeflation (f ≫ p)) (sq : IsPullback u w (f ≫ p) p) :
    E.Conflation (ShortComplex.mk (biprod.lift (w - u ≫ f) u) (biprod.fst ≫ p) (by
      rw [← Category.assoc, biprod.lift_fst, Preadditive.sub_comp, Category.assoc, ← sq.w,
        sub_self])) := by
  have hbase : E.Conflation sq.toCommSq.shortComplex' :=
    E.conflation_shortComplex'_of_isPullback_of_isDeflation hfp sq
  let e₂ : X ⊞ Y ≅ Y ⊞ X :=
    { hom := biprod.lift (biprod.snd - biprod.fst ≫ f) biprod.fst
      inv := biprod.lift biprod.snd (biprod.fst + biprod.snd ≫ f)
      hom_inv_id := by
        apply biprod.hom_ext'
        all_goals apply biprod.hom_ext
        all_goals simp
      inv_hom_id := by
        apply biprod.hom_ext'
        all_goals apply biprod.hom_ext
        all_goals simp }
  let e₃ : Z ≅ Z :=
    { hom := -𝟙 Z
      inv := -𝟙 Z
      hom_inv_id := by simp
      inv_hom_id := by simp }
  refine E.toConflationClass.conflation_of_iso
    (ShortComplex.isoMk (CategoryTheory.Iso.refl P) e₂ e₃ ?_ ?_) hbase
  · dsimp [CommSq.shortComplex', e₂]
    apply biprod.hom_ext
    all_goals simp
  · dsimp [CommSq.shortComplex', e₂, e₃]
    apply biprod.hom_ext'
    · simp [Preadditive.sub_comp, Category.assoc]
    · simp

/-- **Unconditional stabilized obscure axiom for inflations**: in any exact structure `E` (without
assuming idempotent completeness), if `i ≫ g : X ⟶ Z` is an `E`-inflation, then the
biproduct-stabilized arrow `i ≫ biprod.inl : X ⟶ Y ⊞ Z` is an `E`-inflation. -/
theorem isInflation_comp_biprod_inl_of_comp_isInflation {E : TauCeti.ExactStructure C}
    {X Y Z : C} {i : X ⟶ Y} {g : Y ⟶ Z} (hig : E.IsInflation (i ≫ g)) :
    E.IsInflation (i ≫ biprod.inl : X ⟶ Y ⊞ Z) := by
  let _ : HasPushout (i ≫ g) i := E.hasPushouts_inflations.hasPushout i hig
  have sq : IsPushout (i ≫ g) i (pushout.inl (i ≫ g) i) (pushout.inr (i ≫ g) i) :=
    IsPushout.of_hasPushout (i ≫ g) i
  exact E.toConflationClass.isInflation_f (conflation_biprod_of_isPushout_comp_isInflation hig sq)

/-- **Unconditional stabilized obscure axiom for deflations**: in any exact structure `E`, if
`f ≫ p : X ⟶ Z` is an `E`-deflation, then `biprod.fst ≫ p : Y ⊞ X ⟶ Z` is an `E`-deflation. -/
theorem isDeflation_biprod_fst_comp_of_comp_isDeflation {E : TauCeti.ExactStructure C}
    {X Y Z : C} {f : X ⟶ Y} {p : Y ⟶ Z} (hfp : E.IsDeflation (f ≫ p)) :
    E.IsDeflation (biprod.fst ≫ p : Y ⊞ X ⟶ Z) := by
  let _ : HasPullback (f ≫ p) p := E.hasPullbacks_deflations.hasPullback p hfp
  have sq : IsPullback (pullback.fst (f ≫ p) p) (pullback.snd (f ≫ p) p) (f ≫ p) p :=
    IsPullback.of_hasPullback (f ≫ p) p
  exact E.toConflationClass.isDeflation_g (conflation_biprod_of_isPullback_comp_isDeflation hfp sq)

/-- **Obscure axiom conflation under cokernel existence**: if `i : X ⟶ Y` has a cokernel in `C` and
`i ≫ g : X ⟶ Z` is an `E`-inflation for some `g : Y ⟶ Z`, then `X ⟶ Y ⟶ cokernel i` is an
`E`-conflation. -/
theorem conflation_cokernel_of_comp_isInflation {E : TauCeti.ExactStructure C}
    {X Y Z : C} {i : X ⟶ Y} {g : Y ⟶ Z} [HasCokernel i] (hig : E.IsInflation (i ≫ g)) :
    E.Conflation (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)) := by
  let _ : HasPushout (i ≫ g) i := E.hasPushouts_inflations.hasPushout i hig
  let P := pushout (i ≫ g) i
  let u : Z ⟶ P := pushout.inl (i ≫ g) i
  let w : Y ⟶ P := pushout.inr (i ≫ g) i
  have sq : IsPushout (i ≫ g) i u w := IsPushout.of_hasPushout (i ≫ g) i
  have hBiprodConf := conflation_biprod_of_isPushout_comp_isInflation hig sq
  let r : P ⟶ Z := sq.desc (𝟙 Z) g (Category.comp_id (i ≫ g))
  have hur : u ≫ r = 𝟙 Z := sq.inl_desc _ _ _
  have hwr : w ≫ r = g := sq.inr_desc _ _ _
  have hiw : i ≫ (w - g ≫ u) = 0 := by
    rw [Preadditive.comp_sub, ← Category.assoc, ← sq.w, Category.assoc, sub_self]
  let α : cokernel i ⟶ P := cokernel.desc i (w - g ≫ u) hiw
  have hπα : cokernel.π i ≫ α = w - g ≫ u := cokernel.π_desc i (w - g ≫ u) hiw
  have hqcomm : (i ≫ g) ≫ (0 : Z ⟶ cokernel i) = i ≫ cokernel.π i := by
    rw [Limits.comp_zero, cokernel.condition]
  let qP : P ⟶ cokernel i := sq.desc 0 (cokernel.π i) hqcomm
  have huq : u ≫ qP = 0 := sq.inl_desc _ _ _
  have hwq : w ≫ qP = cokernel.π i := sq.inr_desc _ _ _
  have hαq : α ≫ qP = 𝟙 (cokernel i) := by
    apply (cancel_epi (cokernel.π i)).mp
    rw [← Category.assoc, hπα, Preadditive.sub_comp, hwq, Category.assoc, huq, Limits.comp_zero,
      sub_zero, Category.comp_id]
  have hαr : α ≫ r = 0 := by
    apply (cancel_epi (cokernel.π i)).mp
    rw [← Category.assoc, hπα, Preadditive.sub_comp, hwr, Category.assoc, hur, Category.comp_id,
      sub_self, Limits.comp_zero]
  let eP : P ≅ cokernel i ⊞ Z :=
    { hom := biprod.lift qP r
      inv := biprod.desc α u
      hom_inv_id := by
        apply sq.hom_ext
        · rw [Category.comp_id, biprod.lift_desc, Preadditive.comp_add,
            ← Category.assoc u qP α, huq, Limits.zero_comp, zero_add,
            ← Category.assoc u r u, hur, Category.id_comp]
        · rw [Category.comp_id, biprod.lift_desc, Preadditive.comp_add,
            ← Category.assoc w qP α, hwq, hπα, ← Category.assoc w r u, hwr, sub_add_cancel]
      inv_hom_id := by
        apply biprod.hom_ext'
        all_goals apply biprod.hom_ext
        all_goals simp [hαq, hαr, huq, hur] }
  let Tsum : ShortComplex C :=
    ShortComplex.mk (i ≫ biprod.inl) (biprod.map (cokernel.π i) (𝟙 Z)) (by
      apply biprod.hom_ext
      all_goals simp)
  have hSumConf : E.Conflation Tsum := by
    refine E.toConflationClass.conflation_of_iso
      (ShortComplex.isoMk (CategoryTheory.Iso.refl X) (CategoryTheory.Iso.refl (Y ⊞ Z)) eP ?_ ?_)
      hBiprodConf
    · simp [Tsum]
    · dsimp [Tsum, eP]
      apply biprod.hom_ext'
      all_goals apply biprod.hom_ext
      all_goals simp [Preadditive.sub_comp, hwq, huq, hwr, hur]
  have hpbSq : IsPullback (biprod.inl : Y ⟶ Y ⊞ Z) (cokernel.π i)
      Tsum.g (biprod.inl : cokernel i ⟶ cokernel i ⊞ Z) := by
    refine IsPullback.of_isLimit' ⟨by
      dsimp [Tsum]
      apply biprod.hom_ext
      all_goals simp⟩
      (PullbackCone.IsLimit.mk _
        (fun s ↦ s.fst ≫ biprod.fst)
        (fun s ↦ ?_)
        (fun s ↦ ?_)
        (fun s m hm₁ _ ↦ ?_))
    · apply biprod.hom_ext
      · simp
      · have hsnd := congrArg (fun k ↦ k ≫ biprod.snd) s.condition
        simpa [Tsum] using hsnd.symm
    · have hfst := congrArg (fun k ↦ k ≫ biprod.fst) s.condition
      simpa [Tsum] using hfst
    · rw [← hm₁]
      simp
  have hBase := E.conflation_baseChange hSumConf hpbSq
  rw [TauCeti.baseChange_def] at hBase
  have hι : TauCeti.baseChangeι Tsum hpbSq = i := by
    refine (cancel_mono (biprod.inl : Y ⟶ Y ⊞ Z)).mp ?_
    exact TauCeti.baseChangeι_fst Tsum hpbSq
  refine E.toConflationClass.conflation_of_iso
    (ShortComplex.isoMk (CategoryTheory.Iso.refl X) (CategoryTheory.Iso.refl Y)
      (CategoryTheory.Iso.refl (cokernel i)) ?_ ?_) hBase
  · dsimp
    rw [Category.id_comp, Category.comp_id, hι]
  · simp

/-- If `i : X ⟶ Y` admits a cokernel and `i ≫ g : X ⟶ Z` is an `E`-inflation, then `i` is an
`E`-inflation. -/
theorem isInflation_of_comp_isInflation_of_hasCokernel {E : TauCeti.ExactStructure C}
    {X Y Z : C} {i : X ⟶ Y} {g : Y ⟶ Z} [HasCokernel i] (hig : E.IsInflation (i ≫ g)) :
    E.IsInflation i :=
  E.toConflationClass.isInflation_f (conflation_cokernel_of_comp_isInflation hig)

/-- **Obscure axiom conflation under kernel existence**: if `p : Y ⟶ Z` has a kernel in `C` and
`f ≫ p : X ⟶ Z` is an `E`-deflation for some `f : X ⟶ Y`, then `kernel p ⟶ Y ⟶ Z` is an
`E`-conflation. -/
theorem conflation_kernel_of_comp_isDeflation {E : TauCeti.ExactStructure C}
    {X Y Z : C} {f : X ⟶ Y} {p : Y ⟶ Z} [HasKernel p] (hfp : E.IsDeflation (f ≫ p)) :
    E.Conflation (ShortComplex.mk (kernel.ι p) p (kernel.condition p)) := by
  let _ : HasPullback (f ≫ p) p := E.hasPullbacks_deflations.hasPullback p hfp
  let P := pullback (f ≫ p) p
  let u : P ⟶ X := pullback.fst (f ≫ p) p
  let w : P ⟶ Y := pullback.snd (f ≫ p) p
  have sq : IsPullback u w (f ≫ p) p := IsPullback.of_hasPullback (f ≫ p) p
  have hBiprodConf := conflation_biprod_of_isPullback_comp_isDeflation hfp sq
  let s : X ⟶ P := sq.lift (𝟙 X) f (Category.id_comp (f ≫ p))
  have hsu : s ≫ u = 𝟙 X := sq.lift_fst _ _ _
  have hsw : s ≫ w = f := sq.lift_snd _ _ _
  have hwp : (w - u ≫ f) ≫ p = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, ← sq.w, sub_self]
  let qP : P ⟶ kernel p := kernel.lift p (w - u ≫ f) hwp
  have hqι : qP ≫ kernel.ι p = w - u ≫ f := kernel.lift_ι p (w - u ≫ f) hwp
  have hαcomm : (0 : kernel p ⟶ X) ≫ (f ≫ p) = kernel.ι p ≫ p := by
    rw [Limits.zero_comp, kernel.condition]
  let α : kernel p ⟶ P := sq.lift 0 (kernel.ι p) hαcomm
  have hαu : α ≫ u = 0 := sq.lift_fst _ _ _
  have hαw : α ≫ w = kernel.ι p := sq.lift_snd _ _ _
  have hαq : α ≫ qP = 𝟙 (kernel p) := by
    apply (cancel_mono (kernel.ι p)).mp
    rw [Category.assoc, hqι, Preadditive.comp_sub, hαw, ← Category.assoc, hαu, Limits.zero_comp,
      sub_zero, Category.id_comp]
  have hsq : s ≫ qP = 0 := by
    apply (cancel_mono (kernel.ι p)).mp
    rw [Category.assoc, hqι, Preadditive.comp_sub, hsw, ← Category.assoc, hsu, Category.id_comp,
      sub_self, Limits.zero_comp]
  let eP : kernel p ⊞ X ≅ P :=
    { hom := biprod.desc α s
      inv := biprod.lift qP u
      hom_inv_id := by
        apply biprod.hom_ext'
        all_goals apply biprod.hom_ext
        all_goals simp [hαq, hαu, hsq, hsu]
      inv_hom_id := by
        apply sq.hom_ext
        · rw [Category.id_comp, biprod.lift_desc, Preadditive.add_comp,
            Category.assoc qP α u, hαu, Limits.comp_zero,
            zero_add, Category.assoc u s u, hsu, Category.comp_id]
        · rw [Category.id_comp, biprod.lift_desc, Preadditive.add_comp,
            Category.assoc qP α w, hαw, hqι,
            Category.assoc u s w, hsw, sub_add_cancel] }
  let Tsum : ShortComplex C :=
    ShortComplex.mk (biprod.map (kernel.ι p) (𝟙 X)) (biprod.fst ≫ p) (by
      apply biprod.hom_ext'
      all_goals simp)
  have hSumConf : E.Conflation Tsum := by
    refine E.toConflationClass.conflation_of_iso
      (ShortComplex.isoMk eP.symm (CategoryTheory.Iso.refl (Y ⊞ X))
        (CategoryTheory.Iso.refl Z) ?_ ?_) hBiprodConf
    · dsimp [Tsum, eP]
      apply biprod.hom_ext
      · simp [hqι]
      · simp
    · simp [Tsum]
  have hpoSq : IsPushout Tsum.f (biprod.fst : kernel p ⊞ X ⟶ kernel p)
      (biprod.fst : Y ⊞ X ⟶ Y) (kernel.ι p) := by
    refine IsPushout.of_isColimit' ⟨by
      dsimp [Tsum]
      apply biprod.hom_ext'
      all_goals simp⟩
      (PushoutCocone.IsColimit.mk _
        (fun c ↦ biprod.inl ≫ c.inl)
        (fun c ↦ ?_)
        (fun c ↦ ?_)
        (fun c m hm₁ _ ↦ ?_))
    · apply biprod.hom_ext'
      · simp
      · have hinr := congrArg (fun k ↦ biprod.inr ≫ k) c.condition
        simpa [Tsum] using hinr.symm
    · have hinl := congrArg (fun k ↦ biprod.inl ≫ k) c.condition
      simpa [Tsum] using hinl
    · rw [← hm₁]
      simp
  have hCobase := E.conflation_cobaseChange hSumConf hpoSq
  rw [TauCeti.cobaseChange_def] at hCobase
  have hπ : TauCeti.cobaseChangeπ Tsum hpoSq = p := by
    refine (cancel_epi (biprod.fst : Y ⊞ X ⟶ Y)).mp ?_
    exact TauCeti.inl_cobaseChangeπ Tsum hpoSq
  refine E.toConflationClass.conflation_of_iso
    (ShortComplex.isoMk (CategoryTheory.Iso.refl (kernel p)) (CategoryTheory.Iso.refl Y)
      (CategoryTheory.Iso.refl Z) ?_ ?_) hCobase
  · simp
  · dsimp
    rw [Category.id_comp, Category.comp_id, hπ]

/-- If `p : Y ⟶ Z` admits a kernel and `f ≫ p : X ⟶ Z` is an `E`-deflation, then `p` is an
`E`-deflation. -/
theorem isDeflation_of_comp_isDeflation_of_hasKernel {E : TauCeti.ExactStructure C}
    {X Y Z : C} {f : X ⟶ Y} {p : Y ⟶ Z} [HasKernel p] (hfp : E.IsDeflation (f ≫ p)) :
    E.IsDeflation p :=
  E.toConflationClass.isDeflation_g (conflation_kernel_of_comp_isDeflation hfp)

/-- **Quillen's obscure axiom for inflations** in an idempotent-complete exact category: if
`i ≫ g : X ⟶ Z` is an `E`-inflation, then `i : X ⟶ Y` is an `E`-inflation. -/
theorem isInflation_of_comp_isInflation {E : TauCeti.ExactStructure C} [IsIdempotentComplete C]
    {X Y Z : C} {i : X ⟶ Y} {g : Y ⟶ Z} (hig : E.IsInflation (i ≫ g)) :
    E.IsInflation i := by
  let _ : HasPushout (i ≫ g) i := E.hasPushouts_inflations.hasPushout i hig
  let P := pushout (i ≫ g) i
  let u : Z ⟶ P := pushout.inl (i ≫ g) i
  let w : Y ⟶ P := pushout.inr (i ≫ g) i
  have sq : IsPushout (i ≫ g) i u w := IsPushout.of_hasPushout (i ≫ g) i
  let r : P ⟶ Z := sq.desc (𝟙 Z) g (Category.comp_id (i ≫ g))
  have hur : u ≫ r = 𝟙 Z := sq.inl_desc _ _ _
  have hru_idem : (r ≫ u) ≫ (r ≫ u) = r ≫ u := by
    rw [Category.assoc r u (r ≫ u), ← Category.assoc u r u, hur, Category.id_comp]
  have hidem : (𝟙 P - r ≫ u) ≫ (𝟙 P - r ≫ u) = 𝟙 P - r ≫ u := by
    rw [Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub, Category.comp_id, hru_idem,
      sub_self, sub_zero]
  obtain ⟨Q, ιQ, πQ, hιπ, hπι⟩ := IsIdempotentComplete.idempotents_split P (𝟙 P - r ≫ u) hidem
  have huπ : u ≫ πQ = 0 := by
    have h1 : (u ≫ πQ) ≫ ιQ = 0 := by
      rw [Category.assoc, hπι, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hur,
        Category.id_comp, sub_self]
    have h2 := congrArg (fun k ↦ k ≫ πQ) h1
    simpa [Category.assoc, hιπ] using h2
  have hiwπ : i ≫ (w ≫ πQ) = 0 := by
    rw [← Category.assoc, ← sq.w, Category.assoc, huπ, Limits.comp_zero]
  have hepi : Epi (w ≫ πQ) := by
    refine ⟨fun {A} d₁ d₂ hd ↦ ?_⟩
    have hP : πQ ≫ d₁ = πQ ≫ d₂ := by
      apply sq.hom_ext
      · rw [← Category.assoc u πQ d₁, ← Category.assoc u πQ d₂, huπ, Limits.zero_comp,
          Limits.zero_comp]
      · simpa only [Category.assoc] using hd
    calc
      d₁ = (ιQ ≫ πQ) ≫ d₁ := by rw [hιπ, Category.id_comp]
      _ = ιQ ≫ (πQ ≫ d₁) := by rw [Category.assoc]
      _ = ιQ ≫ (πQ ≫ d₂) := by rw [hP]
      _ = (ιQ ≫ πQ) ≫ d₂ := by rw [← Category.assoc]
      _ = d₂ := by rw [hιπ, Category.id_comp]
  have hexists : ∀ (A : C) (t : Y ⟶ A), i ≫ t = 0 → ∃ d : Q ⟶ A, (w ≫ πQ) ≫ d = t := by
    intro A t ht
    have hcomm : (i ≫ g) ≫ (0 : Z ⟶ A) = i ≫ t := by
      rw [Limits.comp_zero, ht]
    let tP : P ⟶ A := sq.desc 0 t hcomm
    have hutP : u ≫ tP = 0 := sq.inl_desc _ _ _
    have hwtP : w ≫ tP = t := sq.inr_desc _ _ _
    refine ⟨ιQ ≫ tP, ?_⟩
    rw [Category.assoc, ← Category.assoc πQ ιQ tP, hπι, Preadditive.sub_comp, Category.id_comp,
      Category.assoc, hutP, Limits.comp_zero, sub_zero, hwtP]
  have hColim : IsColimit (CokernelCofork.ofπ (w ≫ πQ) hiwπ) :=
    CokernelCofork.IsColimit.ofπ' (w ≫ πQ) hiwπ fun {A} t ht ↦
      ⟨(hexists A t ht).choose, (hexists A t ht).choose_spec⟩
  let _ : HasCokernel i := ⟨⟨⟨_, hColim⟩⟩⟩
  exact isInflation_of_comp_isInflation_of_hasCokernel hig

/-- **Quillen's obscure axiom for deflations** in an idempotent-complete exact category: if
`f ≫ p : X ⟶ Z` is an `E`-deflation, then `p : Y ⟶ Z` is an `E`-deflation. -/
theorem isDeflation_of_comp_isDeflation {E : TauCeti.ExactStructure C} [IsIdempotentComplete C]
    {X Y Z : C} {f : X ⟶ Y} {p : Y ⟶ Z} (hfp : E.IsDeflation (f ≫ p)) :
    E.IsDeflation p := by
  let _ : IsIdempotentComplete Cᵒᵖ :=
    ⟨fun X e he ↦ by
      have he' : e.unop ≫ e.unop = e.unop := by
        rw [← unop_comp, he]
      obtain ⟨W, ι, π, h₁, h₂⟩ := IsIdempotentComplete.idempotents_split X.unop e.unop he'
      exact ⟨Opposite.op W, π.op, ι.op,
        by rw [← op_comp, h₁, op_id],
        by rw [← op_comp, h₂, Quiver.Hom.op_unop]⟩⟩
  have hop : E.op.IsInflation (p.op ≫ f.op) := by
    change E.op.IsInflation (f ≫ p).op
    simpa using hfp
  have hpOp : E.op.IsInflation p.op := isInflation_of_comp_isInflation hop
  simpa using hpOp

/-- In an idempotent-complete exact category, every split monomorphism is an `E`-inflation. -/
theorem isInflation_of_isSplitMono (E : TauCeti.ExactStructure C) [IsIdempotentComplete C]
    {X Y : C} (i : X ⟶ Y) [IsSplitMono i] : E.IsInflation i := by
  have hid : E.IsInflation (i ≫ retraction i) := by
    rw [IsSplitMono.id]
    exact E.isInflation_id X
  exact isInflation_of_comp_isInflation hid

/-- In an idempotent-complete exact category, every split epimorphism is an `E`-deflation. -/
theorem isDeflation_of_isSplitEpi (E : TauCeti.ExactStructure C) [IsIdempotentComplete C]
    {X Y : C} (p : X ⟶ Y) [IsSplitEpi p] : E.IsDeflation p := by
  have hid : E.IsDeflation (section_ p ≫ p) := by
    rw [IsSplitEpi.id]
    exact E.isDeflation_id Y
  exact isDeflation_of_comp_isDeflation hid

end ObscureAxiom

/-! ### Exact-structure lattice sandwich and isomorphism classification in `QuillenQ E` -/

section SplitLowerBoundAndQuillenQIso

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Minimality of the split exact structure: every conflation of `ExactStructure.split C` is a
conflation of `E`. -/
theorem split_conflation_imp (E : TauCeti.ExactStructure C) {S : ShortComplex C}
    (hS : (TauCeti.ExactStructure.split C).Conflation S) : E.Conflation S :=
  E.conflation_of_split_conflation hS

/-- Every admissible morphism of `ExactStructure.split C` is admissible in `E`. -/
theorem split_isAdmissible_imp (E : TauCeti.ExactStructure C) {X Y : C} {f : X ⟶ Y}
    (hf : (TauCeti.ExactStructure.split C).IsAdmissible f) : E.IsAdmissible f := by
  obtain ⟨I, p, i, hp, hi, rfl⟩ := ((TauCeti.ExactStructure.split C).isAdmissible_iff f).mp hf
  exact TauCeti.ExactStructure.isAdmissible_comp
    (E.isDeflation_of_split_isDeflation hp)
    (E.isInflation_of_split_isInflation hi)

/-- For every isomorphism `e : X ≅ Y` in `C`, the covariant inflation morphism `(e.hom)_!` and the
contravariant deflation morphism `(e.inv)^!` coincide in `QuillenQ E`. -/
theorem inflationHom_iso_hom_eq_deflationHom_iso_inv (E : TauCeti.ExactStructure C)
    {X Y : C} (e : X ≅ Y) :
    QuillenQ.inflationHom e.hom (E.inflations.of_isIso e.hom) =
      QuillenQ.deflationHom e.inv (E.deflations.of_isIso e.inv) := by
  change QuillenQ.homMk (QuillenRoof.ofInflation e.hom (E.inflations.of_isIso e.hom)) =
    QuillenQ.homMk (QuillenRoof.ofDeflation e.inv (E.deflations.of_isIso e.inv))
  rw [QuillenQ.homMk_eq_homMk_iff]
  exact ⟨{ iso := e, defl_comm := e.hom_inv_id, infl_comm := Category.comp_id e.hom }⟩

/-- Canonical isomorphism `mkObj E X ≅ mkObj E Y` in `QuillenQ E` induced by an isomorphism
`e : X ≅ Y` in `C`. -/
@[expose, simps]
def isoOfIso (E : TauCeti.ExactStructure C) {X Y : C} (e : X ≅ Y) :
    QuillenQ.mkObj E X ≅ QuillenQ.mkObj E Y where
  hom := QuillenQ.inflationHom e.hom (E.inflations.of_isIso e.hom)
  inv := QuillenQ.inflationHom e.inv (E.inflations.of_isIso e.inv)
  hom_inv_id := by
    rw [← QuillenQ.inflationHom_comp]
    simp only [e.hom_inv_id, QuillenQ.inflationHom_id]
  inv_hom_id := by
    rw [← QuillenQ.inflationHom_comp]
    simp only [e.inv_hom_id, QuillenQ.inflationHom_id]

/-- `isoOfIso` sends `Iso.refl X` to `Iso.refl (mkObj E X)`. -/
@[simp]
theorem isoOfIso_refl (E : TauCeti.ExactStructure C) (X : C) :
    isoOfIso E (CategoryTheory.Iso.refl X) = CategoryTheory.Iso.refl (QuillenQ.mkObj E X) := by
  ext
  simp [isoOfIso]

/-- `isoOfIso` is functorial with respect to composition of isomorphisms `e₁ ≪≫ e₂`. -/
theorem isoOfIso_trans (E : TauCeti.ExactStructure C) {X Y Z : C} (e₁ : X ≅ Y) (e₂ : Y ≅ Z) :
    isoOfIso E (e₁ ≪≫ e₂) = isoOfIso E e₁ ≪≫ isoOfIso E e₂ := by
  apply CategoryTheory.Iso.ext
  simp only [isoOfIso_hom, CategoryTheory.Iso.trans_hom]
  exact QuillenQ.inflationHom_comp (E.inflations.of_isIso e₁.hom) (E.inflations.of_isIso e₂.hom)

/-- `isoOfIso` commutes with `.symm`. -/
@[simp]
theorem isoOfIso_symm (E : TauCeti.ExactStructure C) {X Y : C} (e : X ≅ Y) :
    (isoOfIso E e).symm = isoOfIso E e.symm := by
  rfl

/-- For an inflation `i : X ⟶ Y` and a deflation `p : Y ⟶ X`, `i_! = p^!` in `QuillenQ E` if and
only if `i` and `p` are mutually inverse isomorphisms (`i ≫ p = 𝟙 X` and `p ≫ i = 𝟙 Y`). -/
theorem inflationHom_eq_deflationHom_iff {E : TauCeti.ExactStructure C}
    {X Y : C} {i : X ⟶ Y} {p : Y ⟶ X} (hi : E.IsInflation i) (hp : E.IsDeflation p) :
    QuillenQ.inflationHom i hi = QuillenQ.deflationHom p hp ↔
      i ≫ p = 𝟙 X ∧ p ≫ i = 𝟙 Y := by
  change QuillenQ.homMk (QuillenRoof.ofInflation i hi) =
    QuillenQ.homMk (QuillenRoof.ofDeflation p hp) ↔ i ≫ p = 𝟙 X ∧ p ≫ i = 𝟙 Y
  rw [QuillenQ.homMk_eq_homMk_iff]
  constructor
  · rintro ⟨u⟩
    let v : X ≅ Y := u.iso
    have hv_defl : v.hom ≫ p = 𝟙 X := u.defl_comm
    have hv_infl : v.hom ≫ 𝟙 Y = i := u.infl_comm
    rw [Category.comp_id] at hv_infl
    have hip : i ≫ p = 𝟙 X := by
      rw [← hv_infl, hv_defl]
    have hpu : p = v.inv := by
      calc
        p = 𝟙 Y ≫ p := (Category.id_comp p).symm
        _ = (v.inv ≫ v.hom) ≫ p := by rw [v.inv_hom_id]
        _ = v.inv ≫ (v.hom ≫ p) := by rw [Category.assoc]
        _ = v.inv := by rw [hv_defl, Category.comp_id]
    exact ⟨hip, by rw [hpu, ← hv_infl, v.inv_hom_id]⟩
  · rintro ⟨hip, hpi⟩
    let e : X ≅ Y := { hom := i, inv := p, hom_inv_id := hip, inv_hom_id := hpi }
    exact ⟨{ iso := e, defl_comm := hip, infl_comm := Category.comp_id i }⟩

/-- Faithfulness of `QuillenQ.inflationHom` on inflations: `i₁_! = i₂_! ↔ i₁ = i₂`. -/
@[simp]
theorem inflationHom_eq_iff {E : TauCeti.ExactStructure C}
    {X Y : C} {i₁ i₂ : X ⟶ Y} (hi₁ : E.IsInflation i₁) (hi₂ : E.IsInflation i₂) :
    QuillenQ.inflationHom i₁ hi₁ = QuillenQ.inflationHom i₂ hi₂ ↔ i₁ = i₂ := by
  change QuillenQ.homMk (QuillenRoof.ofInflation i₁ hi₁) =
    QuillenQ.homMk (QuillenRoof.ofInflation i₂ hi₂) ↔ i₁ = i₂
  rw [QuillenQ.homMk_eq_homMk_iff]
  constructor
  · rintro ⟨u⟩
    let v : X ≅ X := u.iso
    have hv : v.hom ≫ 𝟙 X = 𝟙 X := u.defl_comm
    rw [Category.comp_id] at hv
    have hi : v.hom ≫ i₂ = i₁ := u.infl_comm
    rw [hv, Category.id_comp] at hi
    exact hi.symm
  · rintro rfl
    exact ⟨QuillenRoof.Iso.refl _⟩

/-- Faithfulness of `QuillenQ.deflationHom` on deflations: `p₁^! = p₂^! ↔ p₁ = p₂`. -/
@[simp]
theorem deflationHom_eq_iff {E : TauCeti.ExactStructure C}
    {X Y : C} {p₁ p₂ : Y ⟶ X} (hp₁ : E.IsDeflation p₁) (hp₂ : E.IsDeflation p₂) :
    QuillenQ.deflationHom p₁ hp₁ = QuillenQ.deflationHom p₂ hp₂ ↔ p₁ = p₂ := by
  change QuillenQ.homMk (QuillenRoof.ofDeflation p₁ hp₁) =
    QuillenQ.homMk (QuillenRoof.ofDeflation p₂ hp₂) ↔ p₁ = p₂
  rw [QuillenQ.homMk_eq_homMk_iff]
  constructor
  · rintro ⟨u⟩
    let v : Y ≅ Y := u.iso
    have hv : v.hom ≫ 𝟙 Y = 𝟙 Y := u.infl_comm
    rw [Category.comp_id] at hv
    have hp : v.hom ≫ p₂ = p₁ := u.defl_comm
    rw [hv, Category.id_comp] at hp
    exact hp.symm
  · rintro rfl
    exact ⟨QuillenRoof.Iso.refl _⟩

/-- **Quillen's classification of isomorphisms in `QuillenQ E`**: a roof class `homMk R` is an
isomorphism in `QuillenQ E` if and only if both `R.defl` and `R.infl` are isomorphisms in `C`. -/
theorem isIso_homMk_iff {E : TauCeti.ExactStructure C}
    {X Y : C} (R : QuillenRoof E X Y) :
    IsIso (QuillenQ.homMk R) ↔ IsIso R.defl ∧ IsIso R.infl := by
  constructor
  · intro hIso
    obtain ⟨g, hfg, hgf⟩ := hIso.out
    refine QuillenQ.hom_induction (motive := fun g' ↦
      QuillenQ.homMk R ≫ g' = 𝟙 (QuillenQ.mkObj E X) →
        g' ≫ QuillenQ.homMk R = 𝟙 (QuillenQ.mkObj E Y) →
          IsIso R.defl ∧ IsIso R.infl) ?_ g hfg hgf
    intro S hRS hSR
    let _ : HasPullback S.defl R.infl :=
      E.hasPullbacks_deflations.hasPullback R.infl S.isDeflation_defl
    let P₁ := pullback S.defl R.infl
    let fst₁ : P₁ ⟶ S.mid := pullback.fst S.defl R.infl
    let snd₁ : P₁ ⟶ R.mid := pullback.snd S.defl R.infl
    have sq₁ : IsPullback fst₁ snd₁ S.defl R.infl := IsPullback.of_hasPullback S.defl R.infl
    rw [QuillenQ.homMk_comp_homMk_of_isPullback R S sq₁] at hRS
    change QuillenQ.homMk (QuillenRoof.compOfPullback R S sq₁) =
      QuillenQ.homMk (QuillenRoof.id E X) at hRS
    obtain ⟨e₁⟩ := (QuillenQ.homMk_eq_homMk_iff _ _).mp hRS
    let v₁ : P₁ ≅ X := e₁.iso
    have hsnd₁p : snd₁ ≫ R.defl = v₁.hom := by
      have h : v₁.hom ≫ 𝟙 X = snd₁ ≫ R.defl := e₁.defl_comm
      rw [Category.comp_id] at h
      exact h.symm
    have hfst₁j : fst₁ ≫ S.infl = v₁.hom := by
      have h : v₁.hom ≫ 𝟙 X = fst₁ ≫ S.infl := e₁.infl_comm
      rw [Category.comp_id] at h
      exact h.symm
    let _ : HasPullback R.defl S.infl :=
      E.hasPullbacks_deflations.hasPullback S.infl R.isDeflation_defl
    let P₂ := pullback R.defl S.infl
    let fst₂ : P₂ ⟶ R.mid := pullback.fst R.defl S.infl
    let snd₂ : P₂ ⟶ S.mid := pullback.snd R.defl S.infl
    have sq₂ : IsPullback fst₂ snd₂ R.defl S.infl := IsPullback.of_hasPullback R.defl S.infl
    rw [QuillenQ.homMk_comp_homMk_of_isPullback S R sq₂] at hSR
    change QuillenQ.homMk (QuillenRoof.compOfPullback S R sq₂) =
      QuillenQ.homMk (QuillenRoof.id E Y) at hSR
    obtain ⟨e₂⟩ := (QuillenQ.homMk_eq_homMk_iff _ _).mp hSR
    let v₂ : P₂ ≅ Y := e₂.iso
    have hsnd₂q : snd₂ ≫ S.defl = v₂.hom := by
      have h : v₂.hom ≫ 𝟙 Y = snd₂ ≫ S.defl := e₂.defl_comm
      rw [Category.comp_id] at h
      exact h.symm
    have hfst₂i : fst₂ ≫ R.infl = v₂.hom := by
      have h : v₂.hom ≫ 𝟙 Y = fst₂ ≫ R.infl := e₂.infl_comm
      rw [Category.comp_id] at h
      exact h.symm
    let sj : X ⟶ S.mid := v₁.inv ≫ fst₁
    have hsj_right : sj ≫ S.infl = 𝟙 X := by
      dsimp [sj]
      rw [Category.assoc, hfst₁j, v₁.inv_hom_id]
    have hMonoI : Mono R.infl := R.isInflation_infl.mono
    let si : Y ⟶ R.mid := v₂.inv ≫ fst₂
    have hsi_right : si ≫ R.infl = 𝟙 Y := by
      dsimp [si]
      rw [Category.assoc, hfst₂i, v₂.inv_hom_id]
    have hsi_left : R.infl ≫ si = 𝟙 R.mid := by
      rw [← cancel_mono R.infl, Category.assoc, hsi_right, Category.comp_id, Category.id_comp]
    have hIsoInfl : IsIso R.infl := ⟨⟨si, hsi_left, hsi_right⟩⟩
    have hIsoV₂ : IsIso v₂.hom := inferInstance
    have hIsoSnd₂Q : IsIso (snd₂ ≫ S.defl) := hsnd₂q.symm ▸ hIsoV₂
    have hMonoSnd₂ : Mono snd₂ := mono_of_mono snd₂ S.defl
    have hMonoP : Mono R.defl := by
      refine ⟨fun {T} a b hab ↦ ?_⟩
      have ha : a ≫ R.defl = (a ≫ R.defl ≫ sj) ≫ S.infl := by
        rw [Category.assoc, Category.assoc, hsj_right, Category.comp_id]
      have hb : b ≫ R.defl = (b ≫ R.defl ≫ sj) ≫ S.infl := by
        rw [Category.assoc, Category.assoc, hsj_right, Category.comp_id]
      let la := sq₂.lift a (a ≫ R.defl ≫ sj) ha
      let lb := sq₂.lift b (b ≫ R.defl ≫ sj) hb
      have hlab : la = lb := by
        rw [← cancel_mono snd₂]
        dsimp [la, lb]
        rw [sq₂.lift_snd, sq₂.lift_snd, ← Category.assoc a R.defl sj,
          ← Category.assoc b R.defl sj, hab]
      calc
        a = la ≫ fst₂ := (sq₂.lift_fst _ _ _).symm
        _ = lb ≫ fst₂ := by rw [hlab]
        _ = b := sq₂.lift_fst _ _ _
    let sp : X ⟶ R.mid := v₁.inv ≫ snd₁
    have hsp_right : sp ≫ R.defl = 𝟙 X := by
      dsimp [sp]
      rw [Category.assoc, hsnd₁p, v₁.inv_hom_id]
    have hsp_left : R.defl ≫ sp = 𝟙 R.mid := by
      rw [← cancel_mono R.defl, Category.assoc, hsp_right, Category.comp_id, Category.id_comp]
    exact ⟨⟨⟨sp, hsp_left, hsp_right⟩⟩, hIsoInfl⟩
  · rintro ⟨hDefl, hInfl⟩
    rw [QuillenQ.homMk_eq_deflationHom_comp_inflationHom]
    have h₁ : QuillenQ.deflationHom R.defl R.isDeflation_defl =
        (isoOfIso E (asIso R.defl).symm).hom := by
      symm
      simpa [isoOfIso] using inflationHom_iso_hom_eq_deflationHom_iso_inv E (asIso R.defl).symm
    have h₂ : QuillenQ.inflationHom R.infl R.isInflation_infl =
        (isoOfIso E (asIso R.infl)).hom := by rfl
    rw [h₁, h₂]
    infer_instance

/-- For any `E`-inflation `i : X ⟶ Y`, `QuillenQ.inflationHom i hi` is an isomorphism in
`QuillenQ E` if and only if `i` is an isomorphism in `C`. -/
theorem isIso_inflationHom_iff {E : TauCeti.ExactStructure C}
    {X Y : C} {i : X ⟶ Y} (hi : E.IsInflation i) :
    IsIso (QuillenQ.inflationHom i hi) ↔ IsIso i := by
  change IsIso (QuillenQ.homMk (QuillenRoof.ofInflation i hi)) ↔ IsIso i
  rw [isIso_homMk_iff]
  have hid : IsIso (QuillenRoof.ofInflation i hi).defl := by
    change IsIso (𝟙 X)
    infer_instance
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hid, h⟩⟩

/-- For any `E`-deflation `p : Y ⟶ X`, `QuillenQ.deflationHom p hp` is an isomorphism in
`QuillenQ E` if and only if `p` is an isomorphism in `C`. -/
theorem isIso_deflationHom_iff {E : TauCeti.ExactStructure C}
    {X Y : C} {p : Y ⟶ X} (hp : E.IsDeflation p) :
    IsIso (QuillenQ.deflationHom p hp) ↔ IsIso p := by
  change IsIso (QuillenQ.homMk (QuillenRoof.ofDeflation p hp)) ↔ IsIso p
  rw [isIso_homMk_iff]
  have hid : IsIso (QuillenRoof.ofDeflation p hp).infl := by
    change IsIso (𝟙 Y)
    infer_instance
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hid⟩⟩

/-- Two objects `X, Y : C` become isomorphic in `QuillenQ E` if and only if they are isomorphic in
`C`. -/
theorem nonempty_mkObj_iso_iff {E : TauCeti.ExactStructure C} (X Y : C) :
    Nonempty (QuillenQ.mkObj E X ≅ QuillenQ.mkObj E Y) ↔ Nonempty (X ≅ Y) := by
  constructor
  · rintro ⟨e⟩
    have hIso : IsIso e.hom := inferInstance
    refine QuillenQ.hom_induction
      (motive := fun f ↦ IsIso f → Nonempty (X ≅ Y)) ?_ e.hom hIso
    intro R hR
    obtain ⟨hDefl, hInfl⟩ := (isIso_homMk_iff R).mp hR
    exact ⟨(asIso R.defl).symm ≪≫ asIso R.infl⟩
  · rintro ⟨e⟩
    exact ⟨isoOfIso E e⟩

end SplitLowerBoundAndQuillenQIso

section AbelianSandwich

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Maximality of the canonical abelian exact structure: on an abelian category `A`, every
conflation of an exact structure `E` is short exact, i.e., a conflation of
`ExactStructure.abelian A`. -/
theorem conflation_imp_abelian_conflation (E : TauCeti.ExactStructure A) {S : ShortComplex A}
    (hS : E.Conflation S) : (TauCeti.ExactStructure.abelian A).Conflation S :=
  (TauCeti.ExactStructure.abelian_conflation_iff_isKernelCokernelPair S).mpr
    (E.isKernelCokernelPair S hS)

/-- **The exact-structure lattice sandwich** on an abelian category `A`: every exact structure `E`
on `A` lies between `ExactStructure.split A` and `ExactStructure.abelian A` on conflations. -/
theorem exactStructure_conflation_sandwich (E : TauCeti.ExactStructure A) (S : ShortComplex A) :
    ((TauCeti.ExactStructure.split A).Conflation S → E.Conflation S) ∧
      (E.Conflation S → (TauCeti.ExactStructure.abelian A).Conflation S) :=
  ⟨split_conflation_imp E, conflation_imp_abelian_conflation E⟩

/-- The exact-structure lattice sandwich on inflations in an abelian category `A`. -/
theorem exactStructure_inflation_sandwich (E : TauCeti.ExactStructure A)
    {X Y : A} (i : X ⟶ Y) :
    ((TauCeti.ExactStructure.split A).IsInflation i → E.IsInflation i) ∧
      (E.IsInflation i → (TauCeti.ExactStructure.abelian A).IsInflation i) :=
  ⟨E.isInflation_of_split_isInflation,
    fun hi ↦ (TauCeti.ExactStructure.abelian_isInflation_iff i).mpr hi.mono⟩

/-- The exact-structure lattice sandwich on deflations in an abelian category `A`. -/
theorem exactStructure_deflation_sandwich (E : TauCeti.ExactStructure A)
    {Y Z : A} (p : Y ⟶ Z) :
    ((TauCeti.ExactStructure.split A).IsDeflation p → E.IsDeflation p) ∧
      (E.IsDeflation p → (TauCeti.ExactStructure.abelian A).IsDeflation p) :=
  ⟨E.isDeflation_of_split_isDeflation,
    fun hp ↦ (TauCeti.ExactStructure.abelian_isDeflation_iff p).mpr hp.epi⟩

end AbelianSandwich

/-! ### Module-category realizations and strict separation over `ℤ` -/

section ModuleCategoryRealizations

/-- On the category of finitely generated projective left `R`-modules, conflations of
`TauCeti.finiteProjectiveModulesExactStructure R` are precisely the short complexes admitting a
splitting. -/
theorem finiteProjectiveModulesExactStructure_conflation_iff_splitting
    (R : Type u) [Ring R]
    (S : ShortComplex (TauCeti.finiteProjectiveModules R).FullSubcategory) :
    (TauCeti.finiteProjectiveModulesExactStructure R).Conflation S ↔ Nonempty S.Splitting := by
  rw [TauCeti.finiteProjectiveModulesExactStructure_eq_split]
  exact TauCeti.ExactStructure.split_conflation S

/-- Every inflation in `TauCeti.finiteProjectiveModulesExactStructure R` is a split monomorphism. -/
theorem isSplitMono_of_finiteProjective_isInflation {R : Type u} [Ring R]
    {X Y : (TauCeti.finiteProjectiveModules R).FullSubcategory} {i : X ⟶ Y}
    (hi : (TauCeti.finiteProjectiveModulesExactStructure R).IsInflation i) :
    IsSplitMono i := by
  rw [TauCeti.finiteProjectiveModulesExactStructure_eq_split] at hi
  exact TauCeti.ExactStructure.isSplitMono_of_split_isInflation hi

/-- Every deflation in `TauCeti.finiteProjectiveModulesExactStructure R` is a split epimorphism. -/
theorem isSplitEpi_of_finiteProjective_isDeflation {R : Type u} [Ring R]
    {Y Z : (TauCeti.finiteProjectiveModules R).FullSubcategory} {p : Y ⟶ Z}
    (hp : (TauCeti.finiteProjectiveModulesExactStructure R).IsDeflation p) :
    IsSplitEpi p := by
  rw [TauCeti.finiteProjectiveModulesExactStructure_eq_split] at hp
  exact TauCeti.ExactStructure.isSplitEpi_of_split_isDeflation hp

/-- Over any division ring `D`, every finitely generated left `D`-module is free and hence
projective, so `TauCeti.finiteModulesExactStructure D` collapses to the split exact structure. -/
theorem finiteModulesExactStructure_eq_split_of_divisionRing (D : Type u) [DivisionRing D] :
    TauCeti.finiteModulesExactStructure D =
      TauCeti.ExactStructure.split (FGModuleCat.{u} D) := by
  apply TauCeti.ExactStructure.ext
  intro S
  constructor
  · intro hS
    rw [TauCeti.finiteModulesExactStructure_conflation_iff] at hS
    have hAbConf : (TauCeti.ExactStructure.abelian (ModuleCat.{u} D)).Conflation
        (S.map (ModuleCat.isFG D).ι) :=
      (TauCeti.ExactStructure.abelian_conflation _).mpr hS
    have hProjMod : Module.Projective D S.X₃.obj := inferInstance
    have hProjCat : Projective ((S.map (ModuleCat.isFG D).ι).X₃) := by
      change Projective S.X₃.obj
      infer_instance
    have hRelProj :
        (TauCeti.ExactStructure.abelian (ModuleCat.{u} D)).isProjective
          ((S.map (ModuleCat.isFG D).ι).X₃) :=
      (TauCeti.ExactStructure.abelian_isProjective_iff _).mpr hProjCat
    let σ := (TauCeti.ExactStructure.abelian (ModuleCat.{u} D)).splittingOfProjective
      hAbConf hRelProj
    rw [TauCeti.ExactStructure.split_conflation]
    exact ⟨{
      r := ObjectProperty.homMk σ.r
      s := ObjectProperty.homMk σ.s
      f_r := ObjectProperty.hom_ext _ σ.f_r
      s_g := ObjectProperty.hom_ext _ σ.s_g
      id := ObjectProperty.hom_ext _ σ.id }⟩
  · exact (TauCeti.finiteModulesExactStructure D).conflation_of_split_conflation

/-- The cyclic group `ℤ/2ℤ` (`ZMod 2`) packaged as an object of `FGModuleCat.{0} ℤ`. -/
abbrev zmodTwoFG : FGModuleCat.{0} ℤ :=
  FGModuleCat.of ℤ (ZMod 2)

/-- Doubling morphism `n ↦ 2 * n` on `FGModuleCat.of ℤ ℤ`. -/
def intMulTwoHom : FGModuleCat.of ℤ ℤ ⟶ FGModuleCat.of ℤ ℤ :=
  FGModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

/-- Reduction modulo `2` (`ℤ ↠ ℤ/2ℤ`) in `FGModuleCat.{0} ℤ`. -/
def intModTwoHom : FGModuleCat.of ℤ ℤ ⟶ zmodTwoFG :=
  FGModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap

/-- The concrete short complex `0 → ℤ →[×2] ℤ → ℤ/2ℤ → 0` in `FGModuleCat.{0} ℤ`. -/
@[expose, simps]
def intDoublingShortComplex : ShortComplex (FGModuleCat.{0} ℤ) :=
  ShortComplex.mk intMulTwoHom intModTwoHom (by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro (n : ℤ)
    change (((2 : ℤ) * n : ℤ) : ZMod 2) = 0
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [Int.cast_mul, Int.cast_two, h2, zero_mul])

/-- The short complex `0 → ℤ →[×2] ℤ → ℤ/2ℤ → 0` is a conflation of
`TauCeti.finiteModulesExactStructure ℤ`. -/
theorem finiteModulesExactStructure_conflation_intDoublingShortComplex :
    (TauCeti.finiteModulesExactStructure ℤ).Conflation intDoublingShortComplex := by
  have hex : Function.Exact
      ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
      (Int.castAddHom (ZMod 2)).toIntLinearMap := by
    intro y
    simp only [AddMonoidHom.coe_toIntLinearMap, Int.coe_castAddHom,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩
  have hinj : Function.Injective ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) := by
    intro a b hab
    change (2 : ℤ) * a = (2 : ℤ) * b at hab
    omega
  have hsurj : Function.Surjective (Int.castAddHom (ZMod 2)).toIntLinearMap := by
    intro x
    refine ⟨(ZMod.val x : ℤ), ?_⟩
    simp
  rw [TauCeti.finiteModulesExactStructure_conflation_iff]
  exact ModuleCat.shortComplex_shortExact _ hex hinj hsurj

/-- Multiplication by `2` on `ℤ` in `FGModuleCat.{0} ℤ` is an inflation of
`TauCeti.finiteModulesExactStructure ℤ`. -/
theorem isInflation_intDoubling_f :
    (TauCeti.finiteModulesExactStructure ℤ).IsInflation intDoublingShortComplex.f :=
  (TauCeti.finiteModulesExactStructure ℤ).toConflationClass.isInflation_f
    finiteModulesExactStructure_conflation_intDoublingShortComplex

/-- Reduction modulo `2` (`ℤ ↠ ℤ/2ℤ`) in `FGModuleCat.{0} ℤ` is a deflation of
`TauCeti.finiteModulesExactStructure ℤ`. -/
theorem isDeflation_intDoubling_g :
    (TauCeti.finiteModulesExactStructure ℤ).IsDeflation intDoublingShortComplex.g :=
  (TauCeti.finiteModulesExactStructure ℤ).toConflationClass.isDeflation_g
    finiteModulesExactStructure_conflation_intDoublingShortComplex

/-- The conflation `0 → ℤ →[×2] ℤ → ℤ/2ℤ → 0` in `FGModuleCat.{0} ℤ` admits no splitting, because
`ℤ/2ℤ` has nonzero `2`-torsion while `ℤ` is torsion-free. -/
theorem isEmpty_splitting_intDoublingShortComplex :
    IsEmpty intDoublingShortComplex.Splitting := by
  refine ⟨fun s ↦ ?_⟩
  let sec : FGModuleCat.of ℤ (ZMod 2) ⟶ FGModuleCat.of ℤ ℤ := s.s
  have hs_g : sec ≫ intModTwoHom = 𝟙 (FGModuleCat.of ℤ (ZMod 2)) := s.s_g
  let σ : ZMod 2 →ₗ[ℤ] ℤ := sec.hom.hom
  have htwo : σ 1 + σ 1 = 0 := by
    rw [← map_add]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, map_zero]
  have hσ1 : σ 1 = 0 := by omega
  have hsec : ((σ 1 : ℤ) : ZMod 2) = 1 :=
    congrArg (fun f : FGModuleCat.of ℤ (ZMod 2) ⟶ FGModuleCat.of ℤ (ZMod 2) ↦ f.hom.hom 1) hs_g
  rw [hσ1, Int.cast_zero] at hsec
  exact zero_ne_one hsec

/-- `intDoublingShortComplex` is not a conflation of the split exact structure on
`FGModuleCat.{0} ℤ`. -/
theorem not_split_conflation_intDoublingShortComplex :
    ¬ (TauCeti.ExactStructure.split (FGModuleCat.{0} ℤ)).Conflation intDoublingShortComplex := by
  rw [TauCeti.ExactStructure.split_conflation]
  exact not_nonempty_iff.mpr isEmpty_splitting_intDoublingShortComplex

/-- The inflation morphism `(×2)_!` in `QuillenQ (TauCeti.finiteModulesExactStructure ℤ)` is not an
isomorphism. -/
theorem not_isIso_inflationHom_intDoubling_f :
    ¬ IsIso (QuillenQ.inflationHom intDoublingShortComplex.f isInflation_intDoubling_f) := by
  rw [isIso_inflationHom_iff]
  intro hIso
  have h : IsIso intMulTwoHom := hIso
  let invMap : ℤ →ₗ[ℤ] ℤ := (inv intMulTwoHom).hom.hom
  have hcomp : (2 : ℤ) * invMap 1 = 1 :=
    congrArg (fun f : FGModuleCat.of ℤ ℤ ⟶ FGModuleCat.of ℤ ℤ ↦ f.hom.hom 1)
      (IsIso.inv_hom_id intMulTwoHom)
  omega

/-- The deflation morphism `(π₂)^!` in `QuillenQ (TauCeti.finiteModulesExactStructure ℤ)` is not an
isomorphism. -/
theorem not_isIso_deflationHom_intDoubling_g :
    ¬ IsIso (QuillenQ.deflationHom intDoublingShortComplex.g isDeflation_intDoubling_g) := by
  rw [isIso_deflationHom_iff]
  intro hIso
  have h : IsIso intModTwoHom := hIso
  let invMap : ZMod 2 →ₗ[ℤ] ℤ := (inv intModTwoHom).hom.hom
  have hcomp : invMap ((2 : ℤ) : ZMod 2) = 2 :=
    congrArg (fun f : FGModuleCat.of ℤ ℤ ⟶ FGModuleCat.of ℤ ℤ ↦ f.hom.hom 2)
      (IsIso.hom_inv_id intModTwoHom)
  have htwo : ((2 : ℤ) : ZMod 2) = 0 := by decide
  rw [htwo, map_zero] at hcomp
  omega

/-- Strict separation of exact structures over `ℤ`: the split exact structure on
`FGModuleCat.{0} ℤ` is strictly smaller than `TauCeti.finiteModulesExactStructure ℤ`. -/
theorem split_ne_finiteModulesExactStructure_int :
    TauCeti.ExactStructure.split (FGModuleCat.{0} ℤ) ≠
      TauCeti.finiteModulesExactStructure ℤ := by
  intro heq
  apply not_split_conflation_intDoublingShortComplex
  rw [heq]
  exact finiteModulesExactStructure_conflation_intDoublingShortComplex

/-- Strict separation between the split exact structure and the canonical abelian exact structure
on `FGModuleCat.{0} ℤ`. -/
theorem split_ne_abelian_fgModuleCat_int :
    TauCeti.ExactStructure.split (FGModuleCat.{0} ℤ) ≠
      TauCeti.ExactStructure.abelian (FGModuleCat.{0} ℤ) := by
  rw [← TauCeti.finiteModulesExactStructure_eq_abelian ℤ]
  exact split_ne_finiteModulesExactStructure_int

/-- `FGModuleCat.{0} ℤ` has at least two distinct objects (`0` and `ℤ`). -/
theorem nontrivial_fgModuleCat_int : Nontrivial (FGModuleCat.{0} ℤ) := by
  refine ⟨FGModuleCat.of ℤ PUnit, FGModuleCat.of ℤ ℤ, fun h ↦ ?_⟩
  have heq : (PUnit : Type) = ℤ := congrArg (fun X : FGModuleCat.{0} ℤ ↦ (X.obj : Type)) h
  have hsub : Subsingleton ℤ := heq ▸ inferInstance
  exact zero_ne_one (Subsingleton.elim (0 : ℤ) (1 : ℤ))

/-- The type of Quillen exact structures on `FGModuleCat.{0} ℤ` is nontrivial, witnessed by
`ExactStructure.split (FGModuleCat.{0} ℤ)` and `TauCeti.finiteModulesExactStructure ℤ`. -/
theorem nontrivial_exactStructure_fgModuleCat_int :
    Nontrivial (TauCeti.ExactStructure (FGModuleCat.{0} ℤ)) :=
  ⟨TauCeti.ExactStructure.split (FGModuleCat.{0} ℤ),
    TauCeti.finiteModulesExactStructure ℤ,
    split_ne_finiteModulesExactStructure_int⟩

end ModuleCategoryRealizations

end PaperLib.Algebra.KTheory.ConflationTheory
