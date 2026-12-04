module

public import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.NormalSheafSections
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.FormalTwistedSections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.PolynomialQuotient
public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

import all PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace

/-!
# Closed Immersions and Chart Base Change for `Proj (A[Z] / J)`

General commutative-ring infrastructure for closed subschemes `Proj (A[Z₀, …, Zᵣ] / J) ↪ ℙʳ_A`,
chart dehomogenization, two-chart `A[T]`-finiteness, flatness, finite presentation, and arbitrary
base change along `R → S`.

## Main declarations

* `quotientFactorGradedHom`, `projClosedImmersion`, `projChartIsoSpec`,
  `projClosedImmersion_resLE_comp_chartIsoSpec`, `projChartRingEquiv`,
  `projClosedImmersion_ker_ideal`: closed immersion `Proj (A[Z] / J) ↪ ℙʳ_A` and exact chart
  dehomogenization comparison over any commutative ring `A`.
* `finite_poly_dehomogenize_of_twoChartCover`: if `D₊(Z₀) ⊔ D₊(Z₁) = ⊤` on `Proj (A[Z] / J)`,
  then both dehomogenized chart rings are finite `A[T]`-modules.
* `flat_proj_of_dehomogenize_flat`, `locallyOfFinitePresentation_proj_of_noetherian`: affine
  chart criteria for flatness and finite presentation of `Proj (R[Z] / J) ⟶ Spec R`.
* `baseChangeHomogIdeal`, `projBaseChangeDehomogenizeEquiv`, `isPullback_proj_baseChange`,
  `projBaseChangeIso`: base change of `Proj (R[Z] / J)` along any `R → S`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace MvPolynomial HomogeneousLocalization
open scoped _root_.AlgebraicGeometry TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TauCeti.AlgebraicGeometry.BrillNoetherModuli

open _root_.AlgebraicGeometry

universe u

/-! ### Section 1: `Proj (A[Z]/J) ↪ ℙʳ_A`, Chart Dehomogenization, and `A[T]`-Finiteness -/

section ProjClosedImmersion

variable {A : Type u} [CommRing A] {r : ℕ}

/-- Canonical surjective graded quotient homomorphism `A[Z]/⊥ →+*ᵍ A[Z]/J`. -/
def quotientFactorGradedHom
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)) :
    (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)).quotientGrading →+*ᵍ
      J.quotientGrading where
  toRingHom := Ideal.Quotient.factor bot_le
  map_mem {d x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hp

lemma quotientFactorGradedHom_mk
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A))
    (p : MvPolynomial (Fin (r + 1)) A) :
    quotientFactorGradedHom J
        (Ideal.Quotient.mk
          (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)).toIdeal p) =
      Ideal.Quotient.mk J.toIdeal p := rfl

lemma quotientFactorGradedHom_surjective
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)) :
    Function.Surjective (quotientFactorGradedHom J) := fun y => by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk
    (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)).toIdeal p, rfl⟩

/-- Canonical closed immersion `Proj (A[Z₀, …, Zᵣ] / J) ↪ projectiveSpace A r`. -/
def projClosedImmersion
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)) :
    Proj J.quotientGrading ⟶ projectiveSpace A r :=
  Proj.map (quotientFactorGradedHom J)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (quotientFactorGradedHom_surjective J))

instance isClosedImmersion_projClosedImmersion
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)) :
    IsClosedImmersion (projClosedImmersion J) :=
  Proj.isClosedImmersion_map _ _ (quotientFactorGradedHom_surjective J)

instance isOver_projClosedImmersion
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)) :
    (projClosedImmersion J).IsOver (Spec (.of A)) where
  comp_over := by
    change Proj.map _ _ ≫ Proj.toSpecCoeff _ = Proj.toSpecCoeff _
    refine Proj.map_toSpecCoeff _ (quotientFactorGradedHom J) _ fun a => Subtype.ext ?_
    change Ideal.Quotient.factor bot_le
        (Ideal.Quotient.mk
          (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)).toIdeal
          (MvPolynomial.C a)) =
      Ideal.Quotient.mk J.toIdeal (MvPolynomial.C a)
    rfl

@[simp]
lemma projClosedImmersion_preimage_basicOpen
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)) (j : Fin (r + 1)) :
    projClosedImmersion J ⁻¹ᵁ projectiveSpaceBasicOpen A r j =
      Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j)) := by
  change Proj.map (quotientFactorGradedHom J) _ ⁻¹ᵁ
      Proj.basicOpen _ (Ideal.Quotient.mk _ (MvPolynomial.X j)) = _
  rw [Proj.map_preimage_basicOpen]
  rfl

/-- Dehomogenization chart isomorphism `D₊(Z_j) ≅ Spec (A[Y] / J|_{Z_j = 1})` on
`Proj (A[Z] / J)`. -/
def projChartIsoSpec
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)) (j : Fin (r + 1)) :
    (Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j)) :
      Scheme.{u}) ≅
      Spec (.of (MvPolynomial (Fin r) A ⧸ J.toIdeal.map (TauCeti.dehomogenize j))) :=
  Proj.basicOpenIsoSpec J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j))
      (J.mk_X_mem_quotientGrading j) Nat.one_pos ≪≫
    Scheme.Spec.mapIso (J.awayEquivDehomogenize j).symm.toRingEquiv.toCommRingCatIso.op

lemma projChartIsoSpec_inv_ι
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)) (j : Fin (r + 1)) :
    (projChartIsoSpec J j).inv ≫
        (Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j))).ι =
      Spec.map (CommRingCat.ofHom (J.awayEquivDehomogenize j).toRingHom) ≫
        Proj.awayι J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j))
          (J.mk_X_mem_quotientGrading j) Nat.one_pos := by
  change (Spec.map (CommRingCat.ofHom (J.awayEquivDehomogenize j).toRingHom) ≫
      (Proj.basicOpenIsoSpec J.quotientGrading _ (J.mk_X_mem_quotientGrading j) Nat.one_pos).inv) ≫
      (Proj.basicOpen J.quotientGrading _).ι = _
  rw [Category.assoc, Proj.basicOpenIsoSpec_inv_ι]

lemma projChartIsoSpec_hom_over
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)) (j : Fin (r + 1)) :
    (projChartIsoSpec J j).inv ≫
        (Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j))).ι ≫
        (Proj J.quotientGrading ↘ Spec (.of A)) =
      Spec.map (CommRingCat.ofHom
        (algebraMap A (MvPolynomial (Fin r) A ⧸ J.toIdeal.map (TauCeti.dehomogenize j)))) := by
  rw [← Category.assoc, projChartIsoSpec_inv_ι, Category.assoc,
    HomogeneousIdeal.over_proj_quotientGrading, Proj.awayι_toSpecCoeff, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext
    (RingHom.ext fun a => (J.awayEquivDehomogenize j).commutes a))

/-- On each standard chart `D₊(Z_j)`, `projClosedImmersion J` is identified with the canonical
quotient morphism `Spec (A[Y] / J|_{Z_j = 1}) ⟶ Spec (A[Y])`. -/
theorem projClosedImmersion_resLE_comp_chartIsoSpec
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)) (j : Fin (r + 1)) :
    (projClosedImmersion J).resLE (projectiveSpaceBasicOpen A r j)
        (Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j)))
        (projClosedImmersion_preimage_basicOpen J j).ge ≫
      (projectiveSpaceChartIsoSpec A r j).hom =
    (projChartIsoSpec J j).hom ≫
      Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (J.toIdeal.map (TauCeti.dehomogenize j)))) := by
  let I₀ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A) := ⊥
  let f := quotientFactorGradedHom J
  let s := Ideal.Quotient.mk I₀.toIdeal (MvPolynomial.X j)
  let sJ := Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j)
  have hs := I₀.mk_X_mem_quotientGrading j
  have hsJ := J.mk_X_mem_quotientGrading j
  let map_f : Away I₀.quotientGrading s →+* Away J.quotientGrading sJ := Away.map f s
  have hring : ∀ z : Away I₀.quotientGrading s,
      (J.awayEquivDehomogenize j) (map_f z) =
        Ideal.Quotient.mk (J.toIdeal.map (TauCeti.dehomogenize j))
          (chartAwayEquivMvPolynomial A r j z) := fun z => by
    obtain ⟨m, a, ha, rfl⟩ := Away.mk_surjective I₀.quotientGrading hs z
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp ha
    have hmap : map_f (Away.mk I₀.quotientGrading hs m _ ha) =
        Away.mk J.quotientGrading hsJ m (Ideal.Quotient.mk J.toIdeal p)
          (Graded.map_mem f ha) :=
      Away.map_mk f s hs m _ ha
    rw [hmap, chartAwayEquivMvPolynomial_mk A r j]
    exact J.awayEquivDehomogenize_mk j _
  let away₀ : Spec (.of (Away I₀.quotientGrading s)) ⟶ projectiveSpace A r :=
    Proj.awayι I₀.quotientGrading s hs Nat.one_pos
  have haway : Proj.awayι J.quotientGrading sJ hsJ Nat.one_pos ≫ projClosedImmersion J =
      Spec.map (CommRingCat.ofHom map_f) ≫ away₀ :=
    Proj.awayι_comp_map f _ Nat.one_pos s hs
  have hinv_ι : (projectiveSpaceChartIsoSpec A r j).inv ≫ (projectiveSpaceBasicOpen A r j).ι =
      Spec.map (CommRingCat.ofHom (chartAwayEquivMvPolynomial A r j).toRingHom) ≫ away₀ := by
    change (Spec.map (CommRingCat.ofHom (chartAwayEquivMvPolynomial A r j).toRingHom) ≫
        (Proj.basicOpenIsoSpec I₀.quotientGrading s hs Nat.one_pos).inv) ≫
        (Proj.basicOpen I₀.quotientGrading s).ι = _
    rw [Category.assoc, Proj.basicOpenIsoSpec_inv_ι]
    rfl
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv,
    ← cancel_mono (projectiveSpaceBasicOpen A r j).ι, Category.assoc, Category.assoc,
    Scheme.Hom.resLE_comp_ι, ← Category.assoc, projChartIsoSpec_inv_ι, Category.assoc,
    haway, hinv_ι, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ away₀) ?_
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hring))

/-- Chart coordinate ring equivalence
`A[Y] / J|_{Z_j = 1} ≃+* Γ(Proj (A[Z]/J), D₊(Z_j))`. -/
def projChartRingEquiv
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)) (j : Fin (r + 1)) :
    (MvPolynomial (Fin r) A ⧸ J.toIdeal.map (TauCeti.dehomogenize j)) ≃+*
      Γ(Proj J.quotientGrading,
        Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j))) :=
  let U := Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j))
  ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin r) A ⧸ J.toIdeal.map (TauCeti.dehomogenize j)))).symm ≪≫
    Scheme.Γ.mapIso (projChartIsoSpec J j).op ≪≫ U.topIso).commRingCatIsoToRingEquiv

/-- On standard chart `D₊(Z_j)`, the ring map of `projClosedImmersion J` intertwines
`projSpaceChartRingEquiv A r j` and `projChartRingEquiv J j` via `Ideal.Quotient.mk`. -/
theorem projClosedImmersion_app_projSpaceChartRingEquiv
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)) (j : Fin (r + 1))
    (p : MvPolynomial (Fin r) A) :
    (Proj J.quotientGrading).presheaf.map
        (eqToHom (projClosedImmersion_preimage_basicOpen J j).symm).op
        ((projClosedImmersion J).app (projectiveSpaceBasicOpen A r j)
          (projSpaceChartRingEquiv A r j p)) =
      projChartRingEquiv J j (Ideal.Quotient.mk (J.toIdeal.map (TauCeti.dehomogenize j)) p) := by
  let V := projectiveSpaceBasicOpen A r j
  let U := Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j))
  have hpre : projClosedImmersion J ⁻¹ᵁ V = U := projClosedImmersion_preimage_basicOpen J j
  have hsq := congrArg (fun f =>
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin r) A))).inv ≫ f.appTop ≫ U.topIso.hom)
    (projClosedImmersion_resLE_comp_chartIsoSpec J j)
  simp only [Scheme.Hom.comp_appTop, Category.assoc] at hsq
  have hresTop : ((projClosedImmersion J).resLE V U hpre.ge).appTop =
      V.topIso.hom ≫ (projClosedImmersion J).appLE V U hpre.ge ≫ U.topIso.inv :=
    Scheme.Hom.resLE_app_top (projClosedImmersion J) hpre.ge
  rw [hresTop] at hsq
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hsq
  have hrhs :
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin r) A))).inv ≫
        (Spec.map (CommRingCat.ofHom
          (Ideal.Quotient.mk (J.toIdeal.map (TauCeti.dehomogenize j))))).appTop =
      CommRingCat.ofHom (Ideal.Quotient.mk (J.toIdeal.map (TauCeti.dehomogenize j))) ≫
        (Scheme.ΓSpecIso (.of (MvPolynomial (Fin r) A ⧸
          J.toIdeal.map (TauCeti.dehomogenize j)))).inv :=
    (Scheme.ΓSpecIso_inv_naturality _).symm
  rw [← Category.assoc _ (Spec.map _).appTop, hrhs, Category.assoc] at hsq
  have h1 := ConcreteCategory.congr_hom hsq p
  have hlhs :
      (Proj J.quotientGrading).presheaf.map (eqToHom hpre.symm).op
          ((projClosedImmersion J).app V (projSpaceChartRingEquiv A r j p)) =
        ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin r) A))).inv ≫
          (projectiveSpaceChartIsoSpec A r j).hom.appTop ≫
          V.topIso.hom ≫ (projClosedImmersion J).appLE V U hpre.ge) p := by
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, Scheme.Hom.appLE]
    have hV :
        V.topIso.hom ((projectiveSpaceChartIsoSpec A r j).hom.appTop
          ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin r) A))).inv p)) =
          projSpaceChartRingEquiv A r j p := rfl
    rw [hV]
    congr 2
  have hrhs_val :
      ((CommRingCat.ofHom (Ideal.Quotient.mk (J.toIdeal.map (TauCeti.dehomogenize j))) ≫
          (Scheme.ΓSpecIso (.of (MvPolynomial (Fin r) A ⧸
            J.toIdeal.map (TauCeti.dehomogenize j)))).inv ≫
          (projChartIsoSpec J j).hom.appTop ≫ U.topIso.hom) p) =
        projChartRingEquiv J j
          (Ideal.Quotient.mk (J.toIdeal.map (TauCeti.dehomogenize j)) p) := rfl
  exact hlhs.trans (h1.trans hrhs_val)

/-- The ideal sheaf of `projClosedImmersion J` on `D₊(Z_j)` is the image of `J|_{Z_j = 1}` under
`projSpaceChartRingEquiv A r j`. -/
theorem projClosedImmersion_ker_ideal
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)) (j : Fin (r + 1)) :
    (projClosedImmersion J).ker.ideal
        ⟨projectiveSpaceBasicOpen A r j, isAffineOpen_projectiveSpaceBasicOpen A r j⟩ =
      (J.toIdeal.map (TauCeti.dehomogenize j)).map (projSpaceChartRingEquiv A r j).toRingHom := by
  let V := projectiveSpaceBasicOpen A r j
  let U := Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j))
  have hpre : projClosedImmersion J ⁻¹ᵁ V = U := projClosedImmersion_preimage_basicOpen J j
  rw [Scheme.Hom.ker_apply]
  ext f
  obtain ⟨p, rfl⟩ := (projSpaceChartRingEquiv A r j).surjective f
  rw [RingHom.mem_ker,
    Ideal.mem_map_iff_of_surjective (projSpaceChartRingEquiv A r j).toRingHom
      (projSpaceChartRingEquiv A r j).surjective]
  constructor
  · intro hf
    refine ⟨p, ?_, rfl⟩
    have h0 := congrArg ((Proj J.quotientGrading).presheaf.map (eqToHom hpre.symm).op) hf
    rw [map_zero, projClosedImmersion_app_projSpaceChartRingEquiv J j p] at h0
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((projChartRingEquiv J j).injective
      (h0.trans (map_zero _).symm))
  · rintro ⟨q, hq, hqp⟩
    have hpeq : q = p := (projSpaceChartRingEquiv A r j).injective hqp
    subst hpeq
    have hq0 : Ideal.Quotient.mk (J.toIdeal.map (TauCeti.dehomogenize j)) q = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hq
    have hzero : projChartRingEquiv J j
        (Ideal.Quotient.mk (J.toIdeal.map (TauCeti.dehomogenize j)) q) = 0 := by
      rw [hq0]; exact (projChartRingEquiv J j).map_zero
    have h1 := (projClosedImmersion_app_projSpaceChartRingEquiv J j q).trans hzero
    have hinj : Function.Injective
        ((Proj J.quotientGrading).presheaf.map (eqToHom hpre.symm).op) :=
      (ConcreteCategory.bijective_of_isIso _).1
    exact hinj (h1.trans
      (map_zero ((Proj J.quotientGrading).presheaf.map (eqToHom hpre.symm).op).hom).symm)

/-- General `[CommRing A]` version of `projectiveSpaceChartHom_eq_app_projSpaceChartRingEquiv`. -/
lemma projectiveSpaceChartHom_eq_app_projSpaceChartRingEquiv_ring
    {X : Scheme.{u}} [X.Over (Spec (.of A))]
    (i : X ⟶ projectiveSpace A r) [i.IsOver (Spec (.of A))] (j : Fin (r + 1)) :
    let Sf := (projectiveSpaceUniversalFamily A r).pullback i
    let V := projectiveSpaceBasicOpen A r j
    let U := Sf.lineBundle.obj.nonvanishingLocus (Sf.sections j)
    have hpre : i ⁻¹ᵁ V = U := by
      have h := Sf.lineBundle.toProjectiveSpace_preimage_basicOpen (R := A)
        Sf.sections Sf.isGeneratingSectionFamily j
      rwa [InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (R := A) (n := r) i] at h
    ∀ p : MvPolynomial (Fin r) A,
      InvertibleSheaf.projectiveSpaceChartHom A Sf.lineBundle Sf.sections j p =
        X.presheaf.map (eqToHom hpre.symm).op (i.app V (projSpaceChartRingEquiv A r j p)) := by
  intro Sf V U hpre p
  let L := Sf.lineBundle
  let s := Sf.sections
  let hs := Sf.isGeneratingSectionFamily
  have hrec := InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (R := A) (n := r) i
  have hres := L.resLE_toProjectiveSpace_comp_chartIsoSpec (R := A) s hs j
  have hres_i : i.resLE V U hpre.ge ≫ (projectiveSpaceChartIsoSpec A r j).hom =
      U.toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (InvertibleSheaf.projectiveSpaceChartHom A L s j)) := by
    have h1 : (L.toProjectiveSpace A s hs).resLE V U
        (L.toProjectiveSpace_preimage_basicOpen s hs j).ge = i.resLE V U hpre.ge := by
      rw [← cancel_mono V.ι, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι, hrec]
    rwa [h1] at hres
  have happ := congrArg (fun f => (Scheme.ΓSpecIso (.of (MvPolynomial (Fin r) A))).inv ≫
      f.appTop ≫ U.topIso.hom) hres_i
  simp only [Scheme.Hom.comp_appTop, Category.assoc] at happ
  have hresTop : (i.resLE V U hpre.ge).appTop =
      V.topIso.hom ≫ i.appLE V U hpre.ge ≫ U.topIso.inv :=
    Scheme.Hom.resLE_app_top i hpre.ge
  rw [hresTop] at happ
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at happ
  rw [U.toSpecΓ_appTop] at happ
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at happ
  have hrhs : (Scheme.ΓSpecIso (.of (MvPolynomial (Fin r) A))).inv ≫
      (Spec.map (CommRingCat.ofHom (InvertibleSheaf.projectiveSpaceChartHom A L s j))).appTop ≫
      (Scheme.ΓSpecIso Γ(X, U)).hom =
      CommRingCat.ofHom (InvertibleSheaf.projectiveSpaceChartHom A L s j) := by
    rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
    change CommRingCat.ofHom _ ≫ (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (Scheme.ΓSpecIso Γ(X, U)).hom = _
    rw [Iso.inv_hom_id, Category.comp_id]
  rw [hrhs] at happ
  refine (ConcreteCategory.congr_hom happ p).symm.trans ?_
  change X.presheaf.map (homOfLE hpre.ge).op (i.app V (projSpaceChartRingEquiv A r j p)) = _
  congr 2

/-- Homogeneity transition identity on a projective scheme `i : X ⟶ projectiveSpace A r`:
on `U_l ⊓ U_j`, the `l`-th and `j`-th dehomogenizations of a degree-`d` homogeneous polynomial `F`
differ by `(s_j / s_l) ^ d`. -/
lemma projectiveSpaceChartHom_dehomogenize_overlap
    {X : Scheme.{u}} [X.Over (Spec (.of A))]
    (i : X ⟶ projectiveSpace A r)
    (l j : Fin (r + 1)) {d : ℕ} {F : MvPolynomial (Fin (r + 1)) A} (hF : F.IsHomogeneous d) :
    let Sf := (projectiveSpaceUniversalFamily A r).pullback i
    let L := Sf.lineBundle
    let s := Sf.sections
    let Ul := L.obj.nonvanishingLocus (s l)
    let Uj := L.obj.nonvanishingLocus (s j)
    X.presheaf.map (homOfLE (inf_le_left : Ul ⊓ Uj ≤ Ul)).op
        (InvertibleSheaf.projectiveSpaceChartHom A L s l (TauCeti.dehomogenize l F)) =
      (L.sectionRatio (s l) (s j) inf_le_left) ^ d *
        X.presheaf.map (homOfLE (inf_le_right : Ul ⊓ Uj ≤ Uj)).op
          (InvertibleSheaf.projectiveSpaceChartHom A L s j (TauCeti.dehomogenize j F)) := by
  intro Sf L s Ul Uj
  let res_l : Γ(X, Ul) →+* Γ(X, Ul ⊓ Uj) := (X.presheaf.map (homOfLE inf_le_left).op).hom
  let res_j : Γ(X, Uj) →+* Γ(X, Ul ⊓ Uj) := (X.presheaf.map (homOfLE inf_le_right).op).hom
  let π_l := InvertibleSheaf.projectiveSpaceChartHom A L s l
  let π_j := InvertibleSheaf.projectiveSpaceChartHom A L s j
  have hcoord : ∀ (a : Fin (r + 1)) (m : Fin (r + 1)),
      InvertibleSheaf.projectiveSpaceChartHom A L s a
          (TauCeti.dehomogenize a (MvPolynomial.X m)) =
        L.sectionRatio (s a) (s m) le_rfl := by
    intro a m
    by_cases h : m = a
    · subst h
      rw [TauCeti.dehomogenize_X, Fin.insertNth_apply_same, map_one]
      exact L.eq_sectionRatio_of_smul_eq (s m) (s m) le_rfl (one_smul _ _)
    · obtain ⟨idx, rfl⟩ := Fin.exists_succAbove_eq h
      rw [TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove,
        InvertibleSheaf.projectiveSpaceChartHom_X]
  have hratio_mul : ∀ m : Fin (r + 1),
      L.sectionRatio (s l) (s j) inf_le_left *
        res_j (L.sectionRatio (s j) (s m) le_rfl) =
      res_l (L.sectionRatio (s l) (s m) le_rfl) := fun m => by
    have h1 := InvertibleSheaf.sectionRatio_res L (s j) (s m) le_rfl
      (homOfLE (inf_le_right : Ul ⊓ Uj ≤ Uj))
    have h2 := InvertibleSheaf.sectionRatio_res L (s l) (s m) le_rfl
      (homOfLE (inf_le_left : Ul ⊓ Uj ≤ Ul))
    change L.sectionRatio (s l) (s j) inf_le_left *
        X.presheaf.map (homOfLE inf_le_right).op (L.sectionRatio (s j) (s m) le_rfl) =
      X.presheaf.map (homOfLE inf_le_left).op (L.sectionRatio (s l) (s m) le_rfl)
    rw [h1, h2]
    refine L.eq_sectionRatio_of_smul_eq (s l) (s m) inf_le_left ?_
    rw [mul_comm, mul_smul, InvertibleSheaf.sectionRatio_smul, InvertibleSheaf.sectionRatio_smul]
  have hmono : ∀ (t : Fin (r + 1) →₀ ℕ) (c : A), t.degree = d →
      res_l (π_l (TauCeti.dehomogenize l (MvPolynomial.monomial t c))) =
        (L.sectionRatio (s l) (s j) inf_le_left) ^ d *
          res_j (π_j (TauCeti.dehomogenize j (MvPolynomial.monomial t c))) := by
    intro t c ht
    have hdehom_eq : ∀ a : Fin (r + 1),
        TauCeti.dehomogenize a (MvPolynomial.monomial t c) =
          MvPolynomial.C c *
            ∏ m : Fin (r + 1), (TauCeti.dehomogenize a (MvPolynomial.X m)) ^ t m := fun a => by
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.algHom_C,
        Finsupp.prod_fintype _ _ (by simp), map_prod]
      congr 1
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [map_pow]
    rw [hdehom_eq l, hdehom_eq j, map_mul, map_mul, map_mul, map_mul, map_prod, map_prod,
      map_prod, map_prod]
    have hC_eq : res_l (π_l (MvPolynomial.C c)) = res_j (π_j (MvPolynomial.C c)) := by
      rw [InvertibleSheaf.projectiveSpaceChartHom_C, InvertibleSheaf.projectiveSpaceChartHom_C]
      have hn_l := ConcreteCategory.congr_hom
        ((X.baseRingToStructurePresheaf A).naturality
          (homOfLE (inf_le_left : Ul ⊓ Uj ≤ Ul)).op) c
      have hn_j := ConcreteCategory.congr_hom
        ((X.baseRingToStructurePresheaf A).naturality
          (homOfLE (inf_le_right : Ul ⊓ Uj ≤ Uj)).op) c
      simp only [Functor.const_obj_map, CommRingCat.hom_comp, RingHom.comp_apply] at hn_l hn_j
      exact hn_l.symm.trans hn_j
    rw [hC_eq, mul_left_comm]
    congr 1
    rw [← ht, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [map_pow, map_pow, map_pow, map_pow, hcoord l m, hcoord j m, ← mul_pow, hratio_mul m]
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht_deg : t.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hF (MvPolynomial.mem_support_iff.mp ht)
  exact hmono t (F.coeff t) ht_deg

/-- Helper over an abstract `A`-scheme `X`: if `p : X ⟶ ℙⁿ_A` is finite and `U = D(s a)` is
affine, then `projectiveSpaceChartHom A L s a` is a finite ring homomorphism. -/
private lemma finite_projectiveSpaceChartHom_of_isFinite
    {X : Scheme.{u}} [X.Over (Spec (.of A))] {n : ℕ}
    (L : InvertibleSheaf X) (s : Fin (n + 1) → Γ(L.obj, ⊤))
    (hs : L.IsGeneratingSectionFamily s)
    (hp : IsFinite (L.toProjectiveSpace A s hs)) (a : Fin (n + 1))
    (hU : IsAffineOpen (L.obj.nonvanishingLocus (s a))) :
    (InvertibleSheaf.projectiveSpaceChartHom A L s a).Finite := by
  let p := L.toProjectiveSpace A s hs
  let V := projectiveSpaceBasicOpen A n a
  let U := L.obj.nonvanishingLocus (s a)
  have hpre_p : p ⁻¹ᵁ V = U := L.toProjectiveSpace_preimage_basicOpen s hs a
  have hres_fin : IsFinite (p.resLE V U hpre_p.ge) :=
    MorphismProperty.of_isPullback (P := @IsFinite)
      (p.isPullback_resLE_of_eq V hpre_p.symm).flip hp
  have _ : IsIso U.toSpecΓ := hU.isoSpec_hom ▸ inferInstance
  let φ : CommRingCat.of (MvPolynomial (Fin n) A) ⟶ Γ(X, U) :=
    CommRingCat.ofHom (InvertibleSheaf.projectiveSpaceChartHom A L s a)
  have hSpecMap_fin : IsFinite (Spec.map φ) := by
    have h1 : IsFinite (U.toSpecΓ ≫ Spec.map φ) := by
      have hfac := L.resLE_toProjectiveSpace_comp_chartIsoSpec (R := A) s hs a
      rw [← hfac]
      infer_instance
    have h2 : Spec.map φ = inv U.toSpecΓ ≫ (U.toSpecΓ ≫ Spec.map φ) := by simp
    rw [h2]; infer_instance
  exact (IsFinite.SpecMap_iff φ).mp hSpecMap_fin

/-- **Two-chart finite projection over any commutative ring `A`**: if `D₊(Z₀) ⊔ D₊(Z₁) = ⊤` on
`Proj (A[Z₀, …, Zᵣ] / J)` (`r ≥ 1`), then the dehomogenized chart rings `A[Y] / J|_{Z_0 = 1}`
and `A[Y] / J|_{Z_1 = 1}` are finite `A[T]`-modules via `T ↦ mk (X 0)`. -/
theorem finite_poly_dehomogenize_of_twoChartCover [NeZero r]
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A))
    (hcov :
      Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 0)) ⊔
        Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 1)) = ⊤) :
    ((Polynomial.aeval (R := A)
        (Ideal.Quotient.mk (J.toIdeal.map (TauCeti.dehomogenize 0))
          (MvPolynomial.X 0))).toRingHom).Finite ∧
    ((Polynomial.aeval (R := A)
        (Ideal.Quotient.mk (J.toIdeal.map (TauCeti.dehomogenize 1))
          (MvPolynomial.X 0))).toRingHom).Finite := by
  let X : Scheme.{u} := Proj J.quotientGrading
  let i : X ⟶ projectiveSpace A r := projClosedImmersion J
  let Sf := (projectiveSpaceUniversalFamily A r).pullback i
  let L := Sf.lineBundle
  have hpre : ∀ j : Fin (r + 1),
      L.obj.nonvanishingLocus (Sf.sections j) =
        Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j)) := by
    intro j
    have h1 := L.toProjectiveSpace_preimage_basicOpen (R := A)
      Sf.sections Sf.isGeneratingSectionFamily j
    rw [InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (R := A) (n := r) i,
      projClosedImmersion_preimage_basicOpen J j] at h1
    exact h1.symm
  have haff : ∀ j : Fin (r + 1),
      IsAffineOpen (L.obj.nonvanishingLocus (Sf.sections j)) := fun j => by
    rw [hpre j]
    exact Proj.isAffineOpen_basicOpen J.quotientGrading _ (J.mk_X_mem_quotientGrading j) one_pos
  let s₂ : Fin 2 → Γ(L.obj, ⊤) := fun a => if a = 0 then Sf.sections 0 else Sf.sections 1
  have hs₂_gen : L.IsGeneratingSectionFamily s₂ := by
    rw [InvertibleSheaf.isGeneratingSectionFamily_iff, eq_top_iff]
    rw [← hpre 0, ← hpre 1] at hcov
    refine hcov.symm.le.trans (sup_le ?_ ?_)
    · exact le_iSup (fun a : Fin 2 => L.obj.nonvanishingLocus (s₂ a)) 0
    · exact le_iSup (fun a : Fin 2 => L.obj.nonvanishingLocus (s₂ a)) 1
  let p : X ⟶ projectiveSpace A 1 := L.toProjectiveSpace A s₂ hs₂_gen
  have hp_proper : IsProper p := by
    have hcomp : IsProper (p ≫ (projectiveSpace A 1 ↘ Spec (.of A))) := by
      rw [L.toProjectiveSpace_over s₂ hs₂_gen]
      infer_instance
    exact IsProper.of_comp p (projectiveSpace A 1 ↘ Spec (.of A))
  have hp_aff : IsAffineHom p := by
    refine isAffineHom_of_forall_exists_isAffineOpen p fun y => ?_
    have hy : y ∈ ⨆ a : Fin 2, projectiveSpaceBasicOpen A 1 a := by
      rw [iSup_projectiveSpaceBasicOpen A 1]; trivial
    rw [TopologicalSpace.Opens.mem_iSup] at hy
    obtain ⟨a, ha⟩ := hy
    refine ⟨projectiveSpaceBasicOpen A 1 a, ha,
      isAffineOpen_projectiveSpaceBasicOpen A 1 a, ?_⟩
    rw [L.toProjectiveSpace_preimage_basicOpen s₂ hs₂_gen a]
    fin_cases a
    · exact haff 0
    · exact haff 1
  have hp_fin : IsFinite p := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨hp_proper, hp_aff⟩
  have hchart_fin : ∀ (a : Fin 2) (j : Fin (r + 1)) (hja : s₂ a = Sf.sections j)
      (hother : s₂ (a.succAbove 0) = Sf.sections (j.succAbove 0)),
      ((Polynomial.aeval (R := A)
        (Ideal.Quotient.mk (J.toIdeal.map (TauCeti.dehomogenize j))
          (MvPolynomial.X 0))).toRingHom).Finite := by
    intro a j hja hother
    let U : X.Opens := L.obj.nonvanishingLocus (s₂ a)
    have hU_aff : IsAffineOpen U := by
      rw [show U = L.obj.nonvanishingLocus (Sf.sections j) from congrArg _ hja]
      exact haff j
    have hπ₂_fin : (InvertibleSheaf.projectiveSpaceChartHom A L s₂ a).Finite :=
      finite_projectiveSpaceChartHom_of_isFinite L s₂ hs₂_gen hp_fin a hU_aff
    let Uj : X.Opens := L.obj.nonvanishingLocus (Sf.sections j)
    let Uj_proj : X.Opens :=
      Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j))
    let eU : Γ(X, U) ≃+* Γ(X, Uj) :=
      (X.presheaf.mapIso
        (eqToIso (congrArg L.obj.nonvanishingLocus hja)).op).symm.commRingCatIsoToRingEquiv
    let eProj : Γ(X, Uj) ≃+* Γ(X, Uj_proj) :=
      (X.presheaf.mapIso (eqToIso (hpre j)).op).symm.commRingCatIsoToRingEquiv
    let eQ : (MvPolynomial (Fin r) A ⧸ J.toIdeal.map (TauCeti.dehomogenize j)) ≃+*
        Γ(X, Uj_proj) := projChartRingEquiv J j
    let ePoly : Polynomial A ≃+* MvPolynomial (Fin 1) A :=
      (mvPolyFinOneEquivPoly A).symm.toRingEquiv
    have hπj_eq : ∀ q : MvPolynomial (Fin r) A,
        eProj (InvertibleSheaf.projectiveSpaceChartHom A L Sf.sections j q) =
          eQ (Ideal.Quotient.mk (J.toIdeal.map (TauCeti.dehomogenize j)) q) := fun q => by
      have h1 := projectiveSpaceChartHom_eq_app_projSpaceChartRingEquiv_ring i j q
      have h2 := projClosedImmersion_app_projSpaceChartRingEquiv J j q
      change X.presheaf.map (eqToHom (hpre j).symm).op
          (InvertibleSheaf.projectiveSpaceChartHom A L Sf.sections j q) = _
      rw [h1, ← X.presheaf.map_comp_apply, ← op_comp]
      exact h2
    have hcomp :
        ((Polynomial.aeval (R := A)
          (Ideal.Quotient.mk (J.toIdeal.map (TauCeti.dehomogenize j))
            (MvPolynomial.X 0))).toRingHom) =
        (eQ.symm.toRingHom.comp (eProj.toRingHom.comp eU.toRingHom)).comp
          ((InvertibleSheaf.projectiveSpaceChartHom A L s₂ a).comp ePoly.toRingHom) := by
      apply Polynomial.ringHom_ext
      · intro c
        apply eQ.injective
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_C, RingEquiv.toRingHom_eq_coe, RingEquiv.apply_symm_apply]
        have hC_symm : ePoly (Polynomial.C c) = MvPolynomial.C c :=
          (mvPolyFinOneEquivPoly A).symm.commutes c
        rw [hC_symm, InvertibleSheaf.projectiveSpaceChartHom_C]
        have hQ_C : eQ (algebraMap A _ c) =
            eProj (InvertibleSheaf.projectiveSpaceChartHom A L Sf.sections j (MvPolynomial.C c)) :=
          (hπj_eq (MvPolynomial.C c)).symm
        rw [hQ_C, InvertibleSheaf.projectiveSpaceChartHom_C]
        congr 1
        change _ = (X.presheaf.map (eqToHom (congrArg L.obj.nonvanishingLocus hja).symm).op)
          ((X.baseRingToStructurePresheaf A).app (op U) c)
        simpa [CommRingCat.comp_apply] using
          ConcreteCategory.congr_hom
            ((X.baseRingToStructurePresheaf A).naturality
              (eqToHom (congrArg L.obj.nonvanishingLocus hja).symm).op) c
      · apply eQ.injective
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_X, RingEquiv.toRingHom_eq_coe, RingEquiv.apply_symm_apply]
        rw [show ePoly Polynomial.X = MvPolynomial.X 0 from mvPolyFinOneEquivPoly_symm_X A,
          InvertibleSheaf.projectiveSpaceChartHom_X, ← hπj_eq (MvPolynomial.X 0),
          InvertibleSheaf.projectiveSpaceChartHom_X]
        congr 1
        refine (L.eq_sectionRatio_of_smul_eq (Sf.sections j) (Sf.sections (j.succAbove 0))
          le_rfl ?_).symm
        have hsm := L.sectionRatio_smul (s₂ a) (s₂ (a.succAbove 0)) le_rfl
        have hmap := congrArg (L.obj.presheaf.map
          (eqToHom (congrArg L.obj.nonvanishingLocus hja).symm).op) hsm
        rw [Scheme.Modules.map_smul] at hmap
        have hres_top : ∀ s : Γ(L.obj, ⊤),
            L.obj.presheaf.map (eqToHom (congrArg L.obj.nonvanishingLocus hja).symm).op
              (L.obj.presheaf.map U.leTop.op s) = L.obj.presheaf.map Uj.leTop.op s := fun s => by
          rw [← L.obj.presheaf.map_comp_apply, ← op_comp]; rfl
        have hmap' : eU (L.sectionRatio (s₂ a) (s₂ (a.succAbove 0)) le_rfl) •
            L.obj.presheaf.map Uj.leTop.op (s₂ a) =
            L.obj.presheaf.map Uj.leTop.op (s₂ (a.succAbove 0)) := by
          rw [hres_top, hres_top] at hmap
          exact hmap
        have htr : ∀ r_val : Γ(X, Uj),
            r_val • L.obj.presheaf.map Uj.leTop.op (s₂ a) =
              L.obj.presheaf.map Uj.leTop.op (s₂ (a.succAbove 0)) →
            r_val • L.obj.presheaf.map Uj.leTop.op (Sf.sections j) =
              L.obj.presheaf.map Uj.leTop.op (Sf.sections (j.succAbove 0)) := fun r_val h => by
          rwa [hja, hother] at h
        exact htr _ hmap'
    rw [hcomp]
    have hcomp_eqv : eQ.symm.toRingHom.comp (eProj.toRingHom.comp eU.toRingHom) =
        (eU.trans (eProj.trans eQ.symm)).toRingHom := rfl
    rw [hcomp_eqv]
    refine (RingHom.Finite.of_surjective _ (eU.trans (eProj.trans eQ.symm)).surjective).comp ?_
    exact hπ₂_fin.comp (RingHom.Finite.of_surjective _ ePoly.surjective)
  have h1val : (1 : Fin (r + 1)).val = 1 := by
    have hrpos : 1 < r + 1 := by have := NeZero.pos r; omega
    exact Nat.mod_eq_of_lt hrpos
  have h0_succ : (0 : Fin (r + 1)).succAbove (0 : Fin r) = 1 := by ext; simp [Fin.succAbove]
  have h1_succ : (1 : Fin (r + 1)).succAbove (0 : Fin r) = 0 := by
    ext
    have hlt : (0 : Fin r).castSucc < (1 : Fin (r + 1)) := by
      change 0 < (1 : Fin (r + 1)).val; rw [h1val]; omega
    simp [Fin.succAbove_of_castSucc_lt _ _ hlt]
  refine ⟨hchart_fin 0 0 rfl ?_, hchart_fin 1 1 (by simp [s₂]) ?_⟩
  · rw [h0_succ]; simp [s₂]
  · rw [h1_succ]; simp [s₂]

end ProjClosedImmersion

/-! ### Section 2: Flatness, Finite Presentation, and Base Change of `Proj (R[Z]/J)` -/

section ProjFlatAndBaseChange

variable {R : Type u} [CommRing R] {r : ℕ}

/-- Standard open cover of `Proj (R[Z₀, …, Zᵣ] / J)` by the `r + 1` affine charts
`Spec (R[Y] / J|_{Z_j = 1})`. -/
private def projStandardCover
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R)) :
    (Proj J.quotientGrading).OpenCover :=
  Scheme.Cover.mkOfCovers (Fin (r + 1))
    (fun j => Spec (.of (MvPolynomial (Fin r) R ⧸ J.toIdeal.map (TauCeti.dehomogenize j))))
    (fun j => (projChartIsoSpec J j).inv ≫
      (Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j))).ι)
    fun x => by
      have hx : x ∈ (⊤ : (Proj J.quotientGrading).Opens) := trivial
      rw [← J.iSup_basicOpen_eq_top, TopologicalSpace.Opens.mem_iSup] at hx
      obtain ⟨j, hj⟩ := hx
      let U := Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j))
      refine ⟨j, (projChartIsoSpec J j).hom ⟨x, hj⟩, ?_⟩
      change ((projChartIsoSpec J j).inv ≫ U.ι) ((projChartIsoSpec J j).hom ⟨x, hj⟩) = x
      rw [Scheme.Hom.comp_apply]
      have hinv : (projChartIsoSpec J j).inv ((projChartIsoSpec J j).hom ⟨x, hj⟩) = ⟨x, hj⟩ := by
        have h := congrArg (fun f : (U : Scheme.{u}) ⟶ U => f ⟨x, hj⟩)
          (projChartIsoSpec J j).hom_inv_id
        exact (Scheme.Hom.comp_apply _ _ _).symm.trans h
      rw [hinv]; rfl

/-- If every dehomogenized chart ring `R[Y] / J|_{Z_j = 1}` is flat over `R`, then
`Proj (R[Z] / J) ⟶ Spec R` is flat. -/
theorem flat_proj_of_dehomogenize_flat
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R))
    (hflat : ∀ j : Fin (r + 1),
      Module.Flat R (MvPolynomial (Fin r) R ⧸ J.toIdeal.map (TauCeti.dehomogenize j))) :
    Flat (Proj J.quotientGrading ↘ Spec (.of R)) := by
  have _ : ∀ j : (projStandardCover J).I₀, IsAffine ((projStandardCover J).X j) :=
    fun j => inferInstanceAs (IsAffine (Spec _))
  refine HasRingHomProperty.of_source_openCover (P := @Flat) (projStandardCover J) fun j => ?_
  rw [← HasRingHomProperty.iff_of_isAffine (P := @Flat)]
  change Flat (((projChartIsoSpec J j).inv ≫
    (Proj.basicOpen J.quotientGrading _).ι) ≫ (Proj J.quotientGrading ↘ Spec (.of R)))
  rw [Category.assoc, projChartIsoSpec_hom_over J j, Flat.SpecMap_iff]
  have _ := hflat j
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

/-- Over a Noetherian ring `R`, `Proj (R[Z] / J) ⟶ Spec R` is locally of finite presentation. -/
theorem locallyOfFinitePresentation_proj_of_noetherian [IsNoetherianRing R]
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R)) :
    LocallyOfFinitePresentation (Proj J.quotientGrading ↘ Spec (.of R)) := by
  have _ : ∀ j : (projStandardCover J).I₀, IsAffine ((projStandardCover J).X j) :=
    fun j => inferInstanceAs (IsAffine (Spec _))
  refine HasRingHomProperty.of_source_openCover (P := @LocallyOfFinitePresentation)
    (projStandardCover J) fun j => ?_
  rw [← HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)]
  change LocallyOfFinitePresentation (((projChartIsoSpec J j).inv ≫
    (Proj.basicOpen J.quotientGrading _).ι) ≫ (Proj J.quotientGrading ↘ Spec (.of R)))
  rw [Category.assoc, projChartIsoSpec_hom_over J j, LocallyOfFinitePresentation.SpecMap_iff]
  have hft : Algebra.FiniteType R
      (MvPolynomial (Fin r) R ⧸ J.toIdeal.map (TauCeti.dehomogenize j)) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ R _) Ideal.Quotient.mk_surjective
  have _ : Algebra.FinitePresentation R
      (MvPolynomial (Fin r) R ⧸ J.toIdeal.map (TauCeti.dehomogenize j)) :=
    Algebra.FinitePresentation.of_finiteType.mp hft
  exact RingHom.finitePresentation_algebraMap.mpr inferInstance

/-- Graded ring homomorphism `MvPolynomial.map f` on homogeneous polynomial submodules. -/
def mvPolyMapGradedHom {S : Type u} [CommRing S] (f : R →+* S) :
    MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin (r + 1)) S where
  toRingHom := MvPolynomial.map f
  map_mem {d p} hp :=
    (MvPolynomial.mem_homogeneousSubmodule d _).mpr
      (((MvPolynomial.mem_homogeneousSubmodule d p).mp hp).map f)

@[simp]
lemma mvPolyMapGradedHom_apply {S : Type u} [CommRing S] (f : R →+* S)
    (p : MvPolynomial (Fin (r + 1)) R) :
    mvPolyMapGradedHom f p = MvPolynomial.map f p := rfl

/-- Base-changed homogeneous ideal `J_S := J.map (mvPolyMapGradedHom (algebraMap R S))`. -/
def baseChangeHomogIdeal (S : Type u) [CommRing S] [Algebra R S]
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R)) :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) S) :=
  J.map (mvPolyMapGradedHom (algebraMap R S))

@[simp]
lemma baseChangeHomogIdeal_toIdeal (S : Type u) [CommRing S] [Algebra R S]
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R)) :
    (baseChangeHomogIdeal S J).toIdeal =
      J.toIdeal.map (MvPolynomial.map (algebraMap R S)) := rfl

/-- Induced graded ring homomorphism `R[Z]/J →+*ᵍ S[Z]/J_S`. -/
def baseChangeQuotientGradedHom (S : Type u) [CommRing S] [Algebra R S]
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R)) :
    J.quotientGrading →+*ᵍ (baseChangeHomogIdeal S J).quotientGrading where
  toRingHom := Ideal.quotientMap (baseChangeHomogIdeal S J).toIdeal
    (MvPolynomial.map (algebraMap R S)) Ideal.le_comap_map
  map_mem {d x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
      ((MvPolynomial.mem_homogeneousSubmodule d _).mpr
        (((MvPolynomial.mem_homogeneousSubmodule d p).mp hp).map _))

lemma baseChangeQuotientGradedHom_mk (S : Type u) [CommRing S] [Algebra R S]
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R))
    (p : MvPolynomial (Fin (r + 1)) R) :
    baseChangeQuotientGradedHom S J (Ideal.Quotient.mk J.toIdeal p) =
      Ideal.Quotient.mk (baseChangeHomogIdeal S J).toIdeal (MvPolynomial.map (algebraMap R S) p) :=
  rfl

lemma baseChangeQuotientGradedHom_algebraMap (S : Type u) [CommRing S] [Algebra R S]
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R)) (a : R) :
    baseChangeQuotientGradedHom S J (algebraMap R _ a) = algebraMap R _ a := by
  change Ideal.Quotient.mk (baseChangeHomogIdeal S J).toIdeal
      (MvPolynomial.map (algebraMap R S) (MvPolynomial.C a)) =
    algebraMap R (MvPolynomial (Fin (r + 1)) S ⧸ (baseChangeHomogIdeal S J).toIdeal) a
  rw [MvPolynomial.map_C, IsScalarTower.algebraMap_apply R S]
  rfl

/-- `S`-algebra equivalence
`S ⊗[R] (R[Y] / I) ≃ₐ[S] S[Y] / I.map (MvPolynomial.map (algebraMap R S))`. -/
def mvPolyQuotBaseChangeEquiv (S : Type u) [CommRing S] [Algebra R S] {σ : Type*}
    (I : Ideal (MvPolynomial σ R)) :
    S ⊗[R] (MvPolynomial σ R ⧸ I) ≃ₐ[S]
      (MvPolynomial σ S ⧸ I.map (MvPolynomial.map (algebraMap R S))) :=
  (Algebra.TensorProduct.tensorQuotientEquiv (R := R) S (MvPolynomial σ R) S I).trans
    (Ideal.quotientEquivAlg _ _ (MvPolynomial.algebraTensorAlgEquiv R S) (by
      have hcomp :
          ((MvPolynomial.algebraTensorAlgEquiv R S).toRingHom.comp
            (Algebra.TensorProduct.includeRight
              (R := R) (A := S) (B := MvPolynomial σ R)).toRingHom) =
          MvPolynomial.map (algebraMap R S) := by
        apply MvPolynomial.ringHom_ext
        · intro a
          change (MvPolynomial.algebraTensorAlgEquiv R S) (1 ⊗ₜ MvPolynomial.C a) =
            MvPolynomial.map (algebraMap R S) (MvPolynomial.C a)
          rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
        · intro j
          change (MvPolynomial.algebraTensorAlgEquiv R S) (1 ⊗ₜ MvPolynomial.X j) =
            MvPolynomial.map (algebraMap R S) (MvPolynomial.X j)
          rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
      change I.map (MvPolynomial.map (algebraMap R S)) =
        (I.map (Algebra.TensorProduct.includeRight
          (R := R) (A := S) (B := MvPolynomial σ R)).toRingHom).map
          (MvPolynomial.algebraTensorAlgEquiv R S).toRingHom
      rw [Ideal.map_map, hcomp]))

@[simp]
lemma mvPolyQuotBaseChangeEquiv_tmul (S : Type u) [CommRing S] [Algebra R S] {σ : Type*}
    (I : Ideal (MvPolynomial σ R)) (s : S) (p : MvPolynomial σ R) :
    mvPolyQuotBaseChangeEquiv S I (s ⊗ₜ[R] Ideal.Quotient.mk I p) =
      Ideal.Quotient.mk _ (s • MvPolynomial.map (algebraMap R S) p) := by
  change Ideal.Quotient.mk _ ((MvPolynomial.algebraTensorAlgEquiv R S) (s ⊗ₜ[R] p)) = _
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul]

/-- Dehomogenization commutes with base change of a homogeneous ideal. -/
lemma baseChangeHomogIdeal_dehomogenize (S : Type u) [CommRing S] [Algebra R S]
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R)) (j : Fin (r + 1)) :
    (baseChangeHomogIdeal S J).toIdeal.map (TauCeti.dehomogenize j) =
      (J.toIdeal.map (TauCeti.dehomogenize j)).map (MvPolynomial.map (algebraMap R S)) := by
  change (J.toIdeal.map (MvPolynomial.map (algebraMap R S))).map
      (TauCeti.dehomogenize (R := S) j).toRingHom =
    (J.toIdeal.map (TauCeti.dehomogenize (R := R) j).toRingHom).map
      (MvPolynomial.map (algebraMap R S))
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.map_C, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]
  · intro m
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.map_X, TauCeti.dehomogenize_X]
    by_cases h : m = j
    · subst h; rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same, map_one]
    · obtain ⟨idx, rfl⟩ := Fin.exists_succAbove_eq h
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove, MvPolynomial.map_X]

/-- `S`-algebra equivalence between `S ⊗[R] (R[Y]/J|_{Z_j=1})` and `S[Y]/J_S|_{Z_j=1}`. -/
def projBaseChangeDehomogenizeEquiv (S : Type u) [CommRing S] [Algebra R S]
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R)) (j : Fin (r + 1)) :
    S ⊗[R] (MvPolynomial (Fin r) R ⧸ J.toIdeal.map (TauCeti.dehomogenize j)) ≃ₐ[S]
      (MvPolynomial (Fin r) S ⧸
        (baseChangeHomogIdeal S J).toIdeal.map (TauCeti.dehomogenize j)) :=
  (mvPolyQuotBaseChangeEquiv S (J.toIdeal.map (TauCeti.dehomogenize j))).trans
    (Ideal.quotientEquivAlgOfEq S (baseChangeHomogIdeal_dehomogenize S J j).symm)

/-- The graded quotient map `R[Z]/J → S[Z]/J_S` satisfies `IsBaseChange S`. -/
lemma isBaseChange_baseChangeQuotientGradedHom (S : Type u) [CommRing S] [Algebra R S]
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R)) :
    IsBaseChange S (AlgHom.mk (baseChangeQuotientGradedHom S J).toRingHom
      (baseChangeQuotientGradedHom_algebraMap S J)).toLinearMap := by
  refine IsBaseChange.of_equiv (mvPolyQuotBaseChangeEquiv S J.toIdeal).toLinearEquiv fun x => ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change mvPolyQuotBaseChangeEquiv S J.toIdeal (1 ⊗ₜ[R] Ideal.Quotient.mk J.toIdeal p) =
    Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap R S) p)
  rw [mvPolyQuotBaseChangeEquiv_tmul, one_smul]

/-- **Cartesian base-change square for `Proj (R[Z]/J)`** along any `R → S`. -/
theorem isPullback_proj_baseChange (S : Type u) [CommRing S] [Algebra R S]
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R)) :
    IsPullback
      (Proj.map (baseChangeQuotientGradedHom S J)
        (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange J.quotientGrading
          (baseChangeQuotientGradedHom S J) (baseChangeQuotientGradedHom_algebraMap S J)
          (isBaseChange_baseChangeQuotientGradedHom S J)))
      (Proj (baseChangeHomogIdeal S J).quotientGrading ↘ Spec (.of S))
      (Proj J.quotientGrading ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  Proj.isPullback_map_of_isBaseChange J.quotientGrading
    (baseChangeQuotientGradedHom S J) (baseChangeQuotientGradedHom_algebraMap S J)
    (isBaseChange_baseChangeQuotientGradedHom S J)

/-- Canonical `Spec S`-isomorphism identifying `Proj (S[Z]/J_S)` with `genericFiber R S` of
`Proj (R[Z]/J)`. -/
def projBaseChangeIso (S : Type u) [CommRing S] [Algebra R S]
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R)) :
    Proj (baseChangeHomogIdeal S J).quotientGrading ≅
      (genericFiber R S (Proj J.quotientGrading ↘ Spec (.of R))).left :=
  (isPullback_proj_baseChange S J).isoPullback

@[reassoc]
lemma projBaseChangeIso_hom_genericFiber_hom (S : Type u) [CommRing S] [Algebra R S]
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R)) :
    (projBaseChangeIso S J).hom ≫
        (genericFiber R S (Proj J.quotientGrading ↘ Spec (.of R))).hom =
      Proj (baseChangeHomogIdeal S J).quotientGrading ↘ Spec (.of S) :=
  (isPullback_proj_baseChange S J).isoPullback_hom_snd

lemma projBaseChangeIso_hom_genericFiberι (S : Type u) [CommRing S] [Algebra R S]
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R)) :
    (projBaseChangeIso S J).hom ≫ genericFiberι R S (Proj J.quotientGrading ↘ Spec (.of R)) =
      Proj.map (baseChangeQuotientGradedHom S J)
        (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange J.quotientGrading
          (baseChangeQuotientGradedHom S J) (baseChangeQuotientGradedHom_algebraMap S J)
          (isBaseChange_baseChangeQuotientGradedHom S J)) :=
  (isPullback_proj_baseChange S J).isoPullback_hom_fst

end ProjFlatAndBaseChange

end TauCeti.AlgebraicGeometry.BrillNoetherModuli
