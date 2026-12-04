/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.PoincareCupAlgebra
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.GlobalCoordinates
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Naturality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.PolynomialQuotient
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
/-! # Projective Line Poincaré Duality and Product-with-`ℙ¹` Induction
Constructs `ℙ^d_R`, Vieta map, `c₁(𝒪(1))`, `prodProjLinePoincare`, and `ℙ¹_R`/`(ℙ¹_R)^d` duality. -/
public section
noncomputable section
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale
open CategoryTheory TensorProduct Functor DirectSum MonoidalCategory
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.EtaleCohomology
section ProjectiveGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
/-- Zero homogeneous ideal in `R[X₀, …, X_d]` defining `ℙ^d_R`. -/
abbrev projSpaceIdeal (R : CommRingCat) (d : ℕ) :=
  (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) R))
/-- Projective `d`-space `ℙ^d_R` over `Spec R`. -/
@[expose] def projSpaceOver (R : CommRingCat) (d : ℕ) : Over (Spec R) :=
  Over.mk (Proj.toSpecCoeff (projSpaceIdeal R d).quotientGrading)
/-- The projective line `ℙ¹_R` over `Spec R` as `projSpaceOver R 1`. -/
abbrev projectiveLineOver (R : CommRingCat) : Over (Spec R) := projSpaceOver R 1
/-- The `d`-fold fibre product `(ℙ¹_R)^d` over `Spec R`. -/
@[expose] def projLineSchemePow (R : CommRingCat) : ℕ → Over (Spec R)
  | 0 => specOver R
  | d + 1 => Over.mk (Limits.pullback.fst (projLineSchemePow R d).hom
      (projectiveLineOver R).hom ≫ (projLineSchemePow R d).hom)
@[expose] instance instIsProperProjSpace (R : CommRingCat) (d : ℕ) :
    IsProper (projSpaceOver R d).hom :=
  inferInstanceAs (IsProper (Proj.toSpecCoeff (projSpaceIdeal R d).quotientGrading))
@[expose] instance instSmoothProjSpace (R : CommRingCat) (d : ℕ) :
    SmoothOfRelativeDimension d (projSpaceOver R d).hom := by
  let I := projSpaceIdeal R d; let f i := Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (R := R) i)
  let awayι (i : Fin (d + 1)) :=
    Proj.awayι I.quotientGrading (f i) (I.mk_X_mem_quotientGrading i) one_pos
  have hcov (x : Proj I.quotientGrading) : ∃ i y, (awayι i) y = x := by
    have hx : x ∈ ⨆ j, Proj.basicOpen I.quotientGrading (f j) :=
      by rw [I.iSup_basicOpen_eq_top]; trivial
    obtain ⟨i, hi⟩ := (TopologicalSpace.Opens.mem_iSup (s := fun j ↦
      Proj.basicOpen I.quotientGrading (f j))).mp hx
    have hi' : x ∈ (awayι i).opensRange :=
      (Proj.opensRange_awayι _ (f i) (I.mk_X_mem_quotientGrading i) one_pos).symm ▸ hi
    exact ⟨i, hi'⟩
  let 𝒰 : (Proj I.quotientGrading).OpenCover := Scheme.Cover.mkOfCovers (Fin (d + 1)) _ awayι hcov
  have _ (i : 𝒰.I₀) : IsAffine (𝒰.X i) := inferInstanceAs (IsAffine (Spec _))
  change SmoothOfRelativeDimension d (Proj.toSpecCoeff I.quotientGrading)
  refine HasRingHomProperty.of_source_openCover (P := @SmoothOfRelativeDimension d) 𝒰 fun i ↦
    (HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension d)).mp ?_
  change SmoothOfRelativeDimension d (awayι i ≫ Proj.toSpecCoeff I.quotientGrading)
  rw [Proj.awayι_toSpecCoeff, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)]
  have h_bot : I.toIdeal.map (TauCeti.dehomogenize (R := R) i) = ⊥ := by simp [I, projSpaceIdeal]
  let e1 : HomogeneousLocalization.Away I.quotientGrading (f i) ≃ₐ[R] MvPolynomial (Fin d) R :=
    (I.awayEquivDehomogenize i).trans
      ((Ideal.quotientEquivAlgOfEq R h_bot).trans (AlgEquiv.quotientBot R (MvPolynomial (Fin d) R)))
  have h_std : Algebra.IsStandardSmoothOfRelativeDimension d R
      (HomogeneousLocalization.Away I.quotientGrading (f i)) := by
    have hmv := Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial R (Fin d)
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hmv; exact .of_algEquiv d e1.symm
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap d).mpr h_std)
@[expose] instance instIsProperProjLineSchemePow (R : CommRingCat) (d : ℕ) :
    IsProper (projLineSchemePow R d).hom := by
  induction d with
  | zero => exact instIsProperSpecOver R
  | succ d _ => exact inferInstanceAs (IsProper (Limits.pullback.fst
      (projLineSchemePow R d).hom (projectiveLineOver R).hom ≫ (projLineSchemePow R d).hom))
@[expose] instance instSmoothProjLineSchemePow (R : CommRingCat) (d : ℕ) :
    SmoothOfRelativeDimension d (projLineSchemePow R d).hom := by
  induction d with
  | zero => exact instSmoothSpecOver R
  | succ d _ =>
    change SmoothOfRelativeDimension (d + 1) (Limits.pullback.fst
      (projLineSchemePow R d).hom (projectiveLineOver R).hom ≫ (projLineSchemePow R d).hom)
    rw [Nat.add_comm]; exact inferInstance
/-- Homogeneous coordinate evaluation homomorphism `R[X₀, …, X_d] / ⊥ →+* B`. -/
@[expose] def projCoordHom {R : CommRingCat} {d : ℕ} {B : Type} [CommRing B] [Algebra R B]
    (v : Fin (d + 1) → B) : (MvPolynomial (Fin (d + 1)) R ⧸ (projSpaceIdeal R d).toIdeal) →+* B :=
  Ideal.Quotient.lift (projSpaceIdeal R d).toIdeal (MvPolynomial.eval₂Hom (algebraMap R B) v)
    fun _ ha ↦ by rw [Ideal.mem_bot.mp ha, map_zero]
private lemma projCoordHom_mk_X {R : CommRingCat} {d : ℕ} {B : Type} [CommRing B] [Algebra R B]
    (v : Fin (d + 1) → B) (i : Fin (d + 1)) :
    projCoordHom (R := R) v (Ideal.Quotient.mk (projSpaceIdeal R d).toIdeal (MvPolynomial.X i)) =
      v i := by simp [projCoordHom]
lemma projCoordHom_irrel {R : CommRingCat} {d : ℕ} {B : Type} [CommRing B] [Algebra R B]
    {v : Fin (d + 1) → B} (hv : Ideal.span (Set.range v) = ⊤) :
    (HomogeneousIdeal.irrelevant (projSpaceIdeal R d).quotientGrading).toIdeal.map
      (projCoordHom (R := R) v) = ⊤ := by
  refine top_le_iff.mp (hv ▸ Ideal.span_le.mpr fun _ ⟨i, hi⟩ ↦ ?_); subst hi
  have hmem : Ideal.Quotient.mk (projSpaceIdeal R d).toIdeal (MvPolynomial.X (R := R) i) ∈
      (HomogeneousIdeal.irrelevant (projSpaceIdeal R d).quotientGrading).toIdeal := by
    exact (HomogeneousIdeal.mem_irrelevant_iff _ _).mpr (DirectSum.decompose_of_mem_ne _
      ((projSpaceIdeal R d).mk_X_mem_quotientGrading i) one_ne_zero)
  rw [← projCoordHom_mk_X (R := R) v i]; exact Ideal.mem_map_of_mem (projCoordHom (R := R) v) hmem
/-- Scheme morphism `Spec B ⟶ ℙ^d_R` induced by a unimodular coordinate tuple. -/
@[expose] def projCoordSpec {R : CommRingCat} {d : ℕ} {B : Type} [CommRing B] [Algebra R B]
    (v : Fin (d + 1) → B) (hv : Ideal.span (Set.range v) = ⊤) :
    Spec (.of B) ⟶ (projSpaceOver R d).left :=
  Proj.fromOfGlobalSections (projSpaceIdeal R d).quotientGrading
    ((Scheme.ΓSpecIso (.of B)).inv.hom.comp (projCoordHom (R := R) v))
    (by rw [← Ideal.map_map, projCoordHom_irrel (R := R) hv, Ideal.map_top])
lemma projCoordSpec_over {R : CommRingCat} {d : ℕ} {B : Type} [CommRing B] [Algebra R B]
    (v : Fin (d + 1) → B) (hv : Ideal.span (Set.range v) = ⊤) :
    projCoordSpec (R := R) v hv ≫ (projSpaceOver R d).hom =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
  let I := projSpaceIdeal R d; let ΓB := (Scheme.ΓSpecIso (.of B)).inv.hom
  let f := ΓB.comp (projCoordHom (R := R) v)
  have hf : (HomogeneousIdeal.irrelevant I.quotientGrading).toIdeal.map f = ⊤ := by
    rw [← Ideal.map_map, projCoordHom_irrel (R := R) hv, Ideal.map_top]
  refine (Proj.openCoverOfMapIrrelevantEqTop I.quotientGrading f hf).hom_ext _ _
    fun ⟨n, t, hn, ht⟩ ↦ ?_
  dsimp only [Proj.openCoverOfMapIrrelevantEqTop, Scheme.openCoverOfIsOpenCover]
  have hres := congrArg (· ≫ (Proj.basicOpen I.quotientGrading t).ι)
    (Proj.fromOfGlobalSections_resLE I.quotientGrading f hf hn ht)
  rw [Scheme.Hom.resLE_comp_ι] at hres; change ((Spec (.of B)).basicOpen (f t)).ι ≫
    Proj.fromOfGlobalSections I.quotientGrading f hf ≫ Proj.toSpecCoeff I.quotientGrading = _
  have hcomp_coeff : (Proj.basicOpenIsoSpec I.quotientGrading t ht hn).inv ≫
      (Proj.basicOpen I.quotientGrading t).ι ≫ Proj.toSpecCoeff I.quotientGrading = Spec.map
      (CommRingCat.ofHom (algebraMap R (HomogeneousLocalization.Away I.quotientGrading t))) := by
    rw [← Category.assoc]; exact Proj.awayι_toSpecCoeff I.quotientGrading ht hn
  rw [← Category.assoc, hres, Category.assoc,
    TauCeti.ProjectiveSpectrum.toBasicOpenOfGlobalSections_eq,
    Category.assoc, Category.assoc, hcomp_coeff, ← Spec.map_comp]
  have hR : ((Spec (.of B)).basicOpen (f t)).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)) =
      ((Spec (.of B)).basicOpen (f t)).toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (algebraMap R B) ≫ (Scheme.ΓSpecIso (.of B)).inv ≫
          (Spec (.of B)).presheaf.map (homOfLE le_top).op) := by
    rw [Spec.map_comp, Spec.map_comp, ← Category.assoc,
      Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top_assoc, ← Scheme.isoSpec_Spec_inv,
      Scheme.toSpecΓ_isoSpec_inv, Category.comp_id]
  rw [hR]; congr 2; apply CommRingCat.hom_ext; ext r
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  refine (HomogeneousLocalization.Away.lift_algebraMap _ _
      (algebraMap R (I.quotientGrading 0) r)).trans ?_
  rw [SetLike.GradeZero.coe_algebraMap]
  exact congrArg ((Spec (.of B)).presheaf.map (homOfLE le_top).op).hom
    (congrArg ΓB (MvPolynomial.eval₂Hom_C (algebraMap R B) v r))
lemma projCoordSpec_scale {R : CommRingCat} {d : ℕ} {B : Type} [CommRing B] [Algebra R B]
    {v : Fin (d + 1) → B} (hv : Ideal.span (Set.range v) = ⊤) (u : Bˣ)
    (huv : Ideal.span (Set.range (u • v)) = ⊤) :
    projCoordSpec (R := R) (u • v) huv = projCoordSpec (R := R) v hv := by
  let I := projSpaceIdeal R d; let ΓB := (Scheme.ΓSpecIso (.of B)).inv.hom
  refine TauCeti.ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling I.quotientGrading
    (ΓB.comp (projCoordHom (R := R) v)) (ΓB.comp (projCoordHom (R := R) (u • v)))
    (u.map ΓB.toMonoidHom) (fun n a ha ↦ ?_) _
  obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp ha
  change ΓB (MvPolynomial.eval₂ (algebraMap R B) (u • v) p) =
    (ΓB (u : B)) ^ n * ΓB (MvPolynomial.eval₂ (algebraMap R B) v p)
  rw [← map_pow, ← map_mul]; exact congrArg ΓB
    (((MvPolynomial.mem_homogeneousSubmodule n p).mp hp).eval₂_const_mul _ _ (u : B))
lemma projCoordSpec_comp {R : CommRingCat} {d : ℕ} {B B' : Type} [CommRing B] [CommRing B']
    [Algebra R B] [Algebra R B'] (φ : B →+* B')
    (hφ : ∀ r : R, φ (algebraMap R B r) = algebraMap R B' r)
    (v : Fin (d + 1) → B) (hv : Ideal.span (Set.range v) = ⊤)
    (hφv : Ideal.span (Set.range (φ ∘ v)) = ⊤) :
    Spec.map (CommRingCat.ofHom φ) ≫ projCoordSpec (R := R) v hv =
      projCoordSpec (R := R) (φ ∘ v) hφv := by
  change Spec.map (CommRingCat.ofHom φ) ≫
      Proj.fromOfGlobalSections (projSpaceIdeal R d).quotientGrading _ _ =
    Proj.fromOfGlobalSections (projSpaceIdeal R d).quotientGrading _ _
  rw [Proj.fromOfGlobalSections_naturality]; congr 1
  refine RingHom.ext fun p ↦ Quotient.inductionOn' p fun q ↦ ?_
  have hnat := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ))
    (MvPolynomial.eval₂Hom (algebraMap R B) v q)
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at hnat
  change ((Spec.map (CommRingCat.ofHom φ)).appTop.hom.comp
      ((Scheme.ΓSpecIso (.of B)).inv.hom.comp (projCoordHom (R := R) v))) (Ideal.Quotient.mk _ q) =
    ((Scheme.ΓSpecIso (.of B')).inv.hom.comp (projCoordHom (R := R) (φ ∘ v)))
      (Ideal.Quotient.mk _ q)
  simp only [RingHom.comp_apply, projCoordHom, Ideal.Quotient.lift_mk]; rw [← hnat]; congr 1
  change φ (MvPolynomial.eval₂ (algebraMap R B) v q) =
    MvPolynomial.eval₂ (algebraMap R B') (φ ∘ v) q
  rw [MvPolynomial.hom_eval₂]; congr 1; exact RingHom.ext hφ
lemma projCoordSpec_field_surj {R : CommRingCat} {d : ℕ} {k : Type} [Field k] [Algebra R k]
    (x : Spec (.of k) ⟶ (projSpaceOver R d).left)
    (hx : x ≫ (projSpaceOver R d).hom = Spec.map (CommRingCat.ofHom (algebraMap R k))) :
    ∃ (v : Fin (d + 1) → k) (hv : Ideal.span (Set.range v) = ⊤),
      projCoordSpec (R := R) v hv = x := by
  let I := projSpaceIdeal R d; let pt : PrimeSpectrum k := ⟨⊥, Ideal.isPrime_bot⟩
  have hxtop : x pt ∈ ⨆ j, Proj.basicOpen I.quotientGrading
      (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (R := R) j)) :=
    by rw [I.iSup_basicOpen_eq_top]; trivial
  obtain ⟨i, hi⟩ := (TopologicalSpace.Opens.mem_iSup (s := fun j ↦ Proj.basicOpen
    I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (R := R) j)))).mp hxtop
  let fi := Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (R := R) i)
  have hfi := I.mk_X_mem_quotientGrading i; have hrange : Set.range x ⊆
      (Proj.basicOpen I.quotientGrading fi : Set (Proj I.quotientGrading)) := by
    rintro _ ⟨q, rfl⟩; have _ := q.isPrime
    exact (PrimeSpectrum.ext (Ideal.eq_bot_of_prime q.asIdeal) : q = pt) ▸ hi
  rw [← Proj.opensRange_awayι I.quotientGrading fi hfi one_pos] at hrange
  let x_chart := IsOpenImmersion.lift (Proj.awayι I.quotientGrading fi hfi one_pos) x hrange
  have hx_eq := IsOpenImmersion.lift_fac (Proj.awayι I.quotientGrading fi hfi one_pos) x hrange
  let g : HomogeneousLocalization.Away I.quotientGrading fi →+* k := (Spec.preimage x_chart).hom
  have hg_alg (r : R) : g (algebraMap R _ r) = algebraMap R k r := by
    have hspec : Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom (algebraMap R _)) =
        Spec.map (CommRingCat.ofHom (algebraMap R k)) := by
      have hxm : Spec.map (CommRingCat.ofHom g) = x_chart := Spec.map_preimage x_chart
      rw [← Proj.awayι_toSpecCoeff _ hfi one_pos, ← Category.assoc, hxm, hx_eq]; exact hx
    rw [← Spec.map_comp] at hspec; exact ConcreteCategory.congr_hom (Spec.map_injective hspec) r
  let v : Fin (d + 1) → k := fun j ↦ g (HomogeneousLocalization.Away.mk I.quotientGrading hfi 1
      (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (R := R) j))
      (by rw [one_smul]; exact I.mk_X_mem_quotientGrading j))
  have hvi : v i = 1 := by
    have h1 : HomogeneousLocalization.Away.mk I.quotientGrading hfi 1 fi
        (by rw [one_smul]; exact hfi) = 1 := HomogeneousLocalization.val_injective _ (by
      rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one]
      simpa only [pow_one] using Localization.mk_self (⟨fi ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers fi))
    change g _ = 1; rw [h1, map_one]
  have hv : Ideal.span (Set.range v) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, hvi⟩) isUnit_one
  refine ⟨v, hv, ?_⟩
  have hfi_eval : projCoordHom (R := R) v fi = 1 := (projCoordHom_mk_X (R := R) v i).trans hvi
  have hu : IsUnit (projCoordHom (R := R) v fi) := hfi_eval ▸ isUnit_one
  change Proj.fromOfGlobalSections I.quotientGrading _ _ = x
  rw [Proj.fromOfGlobalSections_Spec_eq_awayLift _ (projCoordHom_irrel (R := R) hv)
    one_pos hfi hu, ← hx_eq]
  let liftV := HomogeneousLocalization.Away.lift I.quotientGrading (projCoordHom (R := R) v) hu
  have hlift : liftV = g := by
    have heq : liftV.comp (I.awayEquivDehomogenize i).symm.toRingHom =
        g.comp (I.awayEquivDehomogenize i).symm.toRingHom :=
      Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun r ↦ by
        change liftV ((I.awayEquivDehomogenize i).symm (algebraMap R _ r)) =
          g ((I.awayEquivDehomogenize i).symm (algebraMap R _ r))
        rw [(I.awayEquivDehomogenize i).symm.commutes, hg_alg]
        refine (HomogeneousLocalization.Away.lift_algebraMap
          (projCoordHom (R := R) v) hu (algebraMap R (I.quotientGrading 0) r)).trans ?_
        rw [SetLike.GradeZero.coe_algebraMap]; exact MvPolynomial.eval₂Hom_C (algebraMap R k) v r)
      fun j ↦ by
        change liftV ((I.awayEquivDehomogenize i).symm (Ideal.Quotient.mk _ (MvPolynomial.X j))) =
          g ((I.awayEquivDehomogenize i).symm (Ideal.Quotient.mk _ (MvPolynomial.X j)))
        rw [I.awayEquivDehomogenize_symm_mk_X, HomogeneousLocalization.Away.lift_mk, pow_one,
          Units.val_eq_one.mpr (inv_eq_one.mpr (Units.ext hfi_eval)), mul_one,
          projCoordHom_mk_X (R := R)])
    ext z; simpa using RingHom.congr_fun heq (I.awayEquivDehomogenize i z)
  change Spec.map (CommRingCat.ofHom liftV) ≫ _ = _; rw [hlift]
  exact congrArg (· ≫ Proj.awayι _ fi hfi one_pos) (Spec.map_preimage x_chart)
lemma projCoordSpec_field_eq_iff {R : CommRingCat} {d : ℕ} {k : Type} [Field k] [Algebra R k]
    {v w : Fin (d + 1) → k} (hv : Ideal.span (Set.range v) = ⊤)
    (hw : Ideal.span (Set.range w) = ⊤) :
    projCoordSpec (R := R) v hv = projCoordSpec (R := R) w hw ↔ ∃ c : kˣ, w = c • v := by
  refine ⟨fun heq ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ (projCoordSpec_scale hv c (hc ▸ hw)).symm⟩
  let I := projSpaceIdeal R d
  obtain ⟨i, hvi⟩ : ∃ i : Fin (d + 1), v i ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : Ideal.span (Set.range v) = ⊥ := Ideal.span_eq_bot.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ hall i
    exact one_ne_zero (Ideal.mem_bot.mp ((Ideal.eq_top_iff_one _).mp (h0 ▸ hv)))
  let fi := Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (R := R) i)
  have hfi := I.mk_X_mem_quotientGrading i
  have hfv := (projCoordHom_mk_X (R := R) v i).symm ▸ hvi.isUnit
  have hwi : w i ≠ 0 := fun hw0 ↦ by
    have hv_eq := Proj.fromOfGlobalSections_Spec_eq_awayLift (projCoordHom (R := R) v)
      (projCoordHom_irrel (R := R) hv) one_pos hfi hfv
    let pt : PrimeSpectrum k := ⟨⊥, Ideal.isPrime_bot⟩
    have hmem : projCoordSpec (R := R) v hv pt ∈ Proj.basicOpen I.quotientGrading fi := by
      rw [projCoordSpec, hv_eq, ← Proj.opensRange_awayι _ fi hfi one_pos]; exact ⟨_, rfl⟩
    rw [heq] at hmem
    have hpre := Proj.fromOfGlobalSections_preimage_basicOpen I.quotientGrading
      ((Scheme.ΓSpecIso (.of k)).inv.hom.comp (projCoordHom (R := R) w))
      (by rw [← Ideal.map_map, projCoordHom_irrel (R := R) hw, Ideal.map_top]) one_pos hfi
    have hpt_in : pt ∈ (Spec (.of k)).basicOpen
        (((Scheme.ΓSpecIso (.of k)).inv.hom.comp (projCoordHom (R := R) w)) fi) := hpre ▸ hmem
    rw [show ((Scheme.ΓSpecIso (.of k)).inv.hom.comp (projCoordHom (R := R) w)) fi = 0 by
      rw [RingHom.comp_apply, projCoordHom_mk_X (R := R) w i, hw0, map_zero],
      Scheme.basicOpen_zero] at hpt_in; exact hpt_in
  have hfw := (projCoordHom_mk_X (R := R) w i).symm ▸ hwi.isUnit
  change Proj.fromOfGlobalSections I.quotientGrading _ _ =
    Proj.fromOfGlobalSections I.quotientGrading _ _ at heq
  rw [Proj.fromOfGlobalSections_Spec_eq_awayLift _ (projCoordHom_irrel (R := R) hv) one_pos hfi hfv,
    Proj.fromOfGlobalSections_Spec_eq_awayLift _ (projCoordHom_irrel (R := R) hw) one_pos hfi hfw,
    Proj.SpecMap_awayLift_awayι_eq_iff] at heq
  obtain ⟨c, hc⟩ := heq; refine ⟨c, funext fun j ↦ ?_⟩
  have hcj := hc 1 (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (R := R) j))
    (I.mk_X_mem_quotientGrading j)
  rwa [projCoordHom_mk_X (R := R) w j, projCoordHom_mk_X (R := R) v j, pow_one] at hcj
lemma projCoordSpec_congr {R : CommRingCat} {d : ℕ} {B : Type} [CommRing B] [Algebra R B]
    {v₁ v₂ : Fin (d + 1) → B} (h : v₁ = v₂)
    (h₁ : Ideal.span (Set.range v₁) = ⊤) (h₂ : Ideal.span (Set.range v₂) = ⊤) :
    projCoordSpec (R := R) v₁ h₁ = projCoordSpec (R := R) v₂ h₂ := by subst h; rfl
end ProjectiveGeometry
end PaperLib.AlgebraicGeometry.Cohomology.Etale
end
