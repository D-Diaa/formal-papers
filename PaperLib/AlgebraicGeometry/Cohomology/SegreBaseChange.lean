module

public import PaperLib.AlgebraicGeometry.Cohomology.AlgebraSpreading
public import PaperLib.AlgebraicGeometry.LineBundle.SerreGrothendieck
public import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Segre

import all PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
import all PaperLib.AlgebraicGeometry.Analytification.Projective
import all PaperLib.AlgebraicGeometry.Cohomology.AlgebraSpreading
import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Permanence
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Pullback.Identity
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.RingTheory.MvPolynomial.Homogenization

/-!
# Closed Subschemes of Projective Space and Segre Base Change

This module develops projective closed-subscheme presentations as homogeneous quotients and the
exact quadratic Segre ideal and base-change infrastructure over arbitrary commutative rings.

## Main declarations

* `AlgebraicGeometry.exists_homogeneousIdeal_iso_of_isClosedImmersion`: every closed
  `Spec R`-immersion into `ℙⁿ_R` is isomorphic to `Proj I.quotientGrading ↪ ℙⁿ_R`.
* `AlgebraicGeometry.segreMinor`, `AlgebraicGeometry.segreMinor_def`,
  `AlgebraicGeometry.isHomogeneous_segreMinor`, `AlgebraicGeometry.map_segreMinor`,
  `AlgebraicGeometry.segreMinor_ne_zero`, `AlgebraicGeometry.segreMinor_rat_one_one_ne_zero`:
  quadratic Segre minors and basic properties.
* `AlgebraicGeometry.segreEmbedding_ker_comap_chartIso`,
  `AlgebraicGeometry.exists_segreFactor_of_segreMinor_mem`: exact chartwise Segre ideal and
  closed-immersion factorization through `segreEmbedding R n m`.
* `AlgebraicGeometry.projectiveSpaceBaseChange_resLE_chartIso`,
  `AlgebraicGeometry.pullback_projectiveSpaceBaseChange_twistingOne`,
  `AlgebraicGeometry.segreBaseChange_comp_segreEmbedding`,
  `AlgebraicGeometry.segreFactor_baseChange`: base-change compatibility for `ℙⁿ`, `𝒪(1)`, and Segre.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace HomogeneousLocalization
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry

section ClosedSubschemeAsProj

private theorem isHomogeneous_X_pow_mul {R : Type u} [CommRing R] {n m M : ℕ} (r : Fin (n + 1))
    {q : MvPolynomial (Fin (n + 1)) R} (hq : q.IsHomogeneous m) :
    (MvPolynomial.X r ^ M * q).IsHomogeneous (M + m) := by
  simpa [mul_one] using ((MvPolynomial.isHomogeneous_X R r).pow M).mul hq

private theorem dehomogenize_X_pow_mul_self {R : Type u} [CommRing R] {n M : ℕ} (r : Fin (n + 1))
    (q : MvPolynomial (Fin (n + 1)) R) :
    TauCeti.dehomogenize r (MvPolynomial.X r ^ M * q) = TauCeti.dehomogenize r q := by
  rw [map_mul, map_pow, TauCeti.dehomogenize_X, Fin.insertNth_apply_same, one_pow, one_mul]

private theorem exists_pow_mul_mem_ker_of_basicOpen_eq_inf {P X : Scheme.{u}} (ι : X ⟶ P)
    (Uj Ur : P.affineOpens) (f sj : Γ(P, Uj.1)) (sr : Γ(P, Ur.1)) (d : ℕ)
    (hbf : P.basicOpen f = Uj.1 ⊓ Ur.1) (hsr : sr ∈ ι.ker.ideal Ur)
    (hoverlap : P.presheaf.map (homOfLE (inf_le_left : Uj.1 ⊓ Ur.1 ≤ Uj.1)).op sj =
      P.presheaf.map (homOfLE (inf_le_left : Uj.1 ⊓ Ur.1 ≤ Uj.1)).op f ^ d *
        P.presheaf.map (homOfLE (inf_le_right : Uj.1 ⊓ Ur.1 ≤ Ur.1)).op sr) :
    ∃ M : ℕ, f ^ M * sj ∈ ι.ker.ideal Uj := by
  let W : P.affineOpens := P.affineBasicOpen f
  have hWUj : W ≤ Uj := P.basicOpen_le f
  have hWUr : W ≤ Ur := by change P.basicOpen f ≤ Ur.1; rw [hbf]; exact inf_le_right
  have hWUj' : (W : P.Opens) ≤ Uj.1 := hWUj
  have hWUr' : (W : P.Opens) ≤ Ur.1 := hWUr
  have hres_eq : P.presheaf.map (homOfLE hWUj').op sj =
      P.presheaf.map (homOfLE hWUj').op f ^ d * P.presheaf.map (homOfLE hWUr').op sr := by
    have h1 := congrArg (P.presheaf.map (eqToIso hbf).op.hom) hoverlap
    simp only [map_mul, map_pow, ← CommRingCat.comp_apply, ← Functor.map_comp] at h1
    have heq1 : (homOfLE (inf_le_left : Uj.1 ⊓ Ur.1 ≤ Uj.1)).op ≫
        (eqToIso hbf).op.hom = (homOfLE hWUj').op := Subsingleton.elim _ _
    have heq2 : (homOfLE (inf_le_right : Uj.1 ⊓ Ur.1 ≤ Ur.1)).op ≫
        (eqToIso hbf).op.hom = (homOfLE hWUr').op := Subsingleton.elim _ _
    rw [heq1, heq2] at h1
    exact h1
  have hmemW : P.presheaf.map (homOfLE hWUj').op sj ∈ ι.ker.ideal W := by
    rw [hres_eq]
    exact Ideal.mul_mem_left _ _ (ι.ker.ideal_le_comap_ideal hWUr hsr)
  have hmemMap : P.presheaf.map (homOfLE hWUj').op sj ∈
      (ι.ker.ideal Uj).map (P.presheaf.map (homOfLE hWUj').op).hom := by
    have hmap : (ι.ker.ideal Uj).map (P.presheaf.map (homOfLE hWUj').op).hom = ι.ker.ideal W :=
      ι.ker.map_ideal hWUj
    rwa [hmap]
  have : IsLocalization.Away f Γ(P, P.basicOpen f) := Uj.2.isLocalization_basicOpen f
  have hmemMap' : algebraMap Γ(P, Uj.1) Γ(P, P.basicOpen f) sj ∈
      (ι.ker.ideal Uj).map (algebraMap Γ(P, Uj.1) Γ(P, P.basicOpen f)) := hmemMap
  obtain ⟨⟨s', ⟨_, M₁, rfl⟩⟩, hs'⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (.powers f) Γ(P, P.basicOpen f)).mp hmemMap'
  have hs'eq : algebraMap Γ(P, Uj.1) Γ(P, P.basicOpen f) (f ^ M₁ * sj) =
      algebraMap Γ(P, Uj.1) Γ(P, P.basicOpen f) s'.1 := by
    rw [map_mul, mul_comm]
    exact hs'
  obtain ⟨⟨_, M₂, rfl⟩, hM₂⟩ :=
    (IsLocalization.eq_iff_exists (.powers f) Γ(P, P.basicOpen f)).mp hs'eq
  refine ⟨M₂ + M₁, ?_⟩
  rw [pow_add, mul_assoc, hM₂]
  exact Ideal.mul_mem_left _ _ s'.2

/-- Every closed `Spec R`-immersion `ι : X ⟶ projectiveSpace R n` is isomorphic over
`projectiveSpace R n` to `projQuotientGradingι I` for a homogeneous ideal `I` satisfying
`q ∈ I ↔ ∀ r, dehomogenize r q ∈ (ι.ker.ideal D₊(Zᵣ)).comap chartIsoᵣ` for homogeneous `q`. -/
theorem exists_homogeneousIdeal_iso_of_isClosedImmersion {R : Type u} [CommRing R] {n : ℕ}
    {X : Scheme.{u}} [X.Over (Spec (.of R))] (ι : X ⟶ projectiveSpace R n) [IsClosedImmersion ι]
    [ι.IsOver (Spec (.of R))] :
    ∃ (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
      (e : Proj I.quotientGrading ≅ X),
      e.hom ≫ ι = projQuotientGradingι I ∧ e.hom.IsOver (Spec (.of R)) ∧
      (∀ (d : ℕ) (q : MvPolynomial (Fin (n + 1)) R), q.IsHomogeneous d →
        (q ∈ I ↔ ∀ r : Fin (n + 1), TauCeti.dehomogenize r q ∈
          (ι.ker.ideal ⟨projectiveSpaceBasicOpen R n r,
            isAffineOpen_projectiveSpaceBasicOpen R n r⟩).comap
            (projectiveSpaceChartCommRingIso R n r).hom.hom)) := by
  classical
  let U : Fin (n + 1) → (projectiveSpace R n).affineOpens := fun r ↦
    ⟨projectiveSpaceBasicOpen R n r, isAffineOpen_projectiveSpaceBasicOpen R n r⟩
  let K : Fin (n + 1) → Ideal (MvPolynomial (Fin n) R) := fun r ↦
    (ι.ker.ideal (U r)).comap (projectiveSpaceChartCommRingIso R n r).hom.hom
  let I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) :=
    ⨅ r, (K r).homogenization r
  have hmemI : ∀ (d : ℕ) (q : MvPolynomial (Fin (n + 1)) R), q.IsHomogeneous d →
      (q ∈ I ↔ ∀ r : Fin (n + 1), TauCeti.dehomogenize r q ∈ K r) := fun d q hq ↦ by
    change q ∈ I.toIdeal ↔ _
    rw [HomogeneousIdeal.toIdeal_iInf, Ideal.mem_iInf]
    exact forall_congr' fun r ↦ Ideal.mem_homogenization_iff_of_isHomogeneous hq
  have hImap : ∀ r : Fin (n + 1), I.toIdeal.map (TauCeti.dehomogenize r) = K r := fun r ↦ by
    refine le_antisymm (Ideal.le_homogenization_iff.mp (iInf_le _ r)) fun p hp ↦ ?_
    obtain ⟨q, hq, rfl⟩ :=
      TauCeti.exists_isHomogeneous_dehomogenize_eq r (le_refl p.totalDegree)
    have hclear : ∀ j : Fin (n + 1), ∃ M : ℕ,
        TauCeti.dehomogenize j (MvPolynomial.X r ^ M * q) ∈ K j := fun j ↦ by
      let f : Γ(projectiveSpace R n, (U j).1) :=
        (projectiveSpaceChartCommRingIso R n j).hom (TauCeti.dehomogenize j (MvPolynomial.X r))
      let sj : Γ(projectiveSpace R n, (U j).1) :=
        (projectiveSpaceChartCommRingIso R n j).hom (TauCeti.dehomogenize j q)
      let sr : Γ(projectiveSpace R n, (U r).1) :=
        (projectiveSpaceChartCommRingIso R n r).hom (TauCeti.dehomogenize r q)
      obtain ⟨M, hM⟩ := exists_pow_mul_mem_ker_of_basicOpen_eq_inf ι (U j) (U r) f sj sr
        (TauCeti.dehomogenize r q).totalDegree
        (basicOpen_chartIso_dehomogenize_X R n j r) hp
        (presheaf_map_chartIso_dehomogenize_of_isHomogeneous R j r hq)
      refine ⟨M, ?_⟩
      change (projectiveSpaceChartCommRingIso R n j).hom
          (TauCeti.dehomogenize j (MvPolynomial.X r ^ M * q)) ∈ ι.ker.ideal (U j)
      simpa only [map_mul, map_pow] using hM
    choose Mf hMf using hclear
    let M : ℕ := Finset.univ.sup Mf
    have hqM : MvPolynomial.X r ^ M * q ∈ I := by
      rw [hmemI (M + _) _ (isHomogeneous_X_pow_mul r hq)]
      intro j
      have hle : Mf j ≤ M := Finset.le_sup (Finset.mem_univ j)
      have hfac : MvPolynomial.X r ^ M * q =
          MvPolynomial.X r ^ (M - Mf j) * (MvPolynomial.X r ^ Mf j * q) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      rw [hfac, map_mul]
      exact Ideal.mul_mem_left _ _ (hMf j)
    rw [← dehomogenize_X_pow_mul_self (M := M) r q]
    exact Ideal.mem_map_of_mem _ hqM
  have hker : ι.ker = (projQuotientGradingι I).ker := by
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top U (iSup_projectiveSpaceBasicOpen R n) fun r ↦ ?_
    have hcomap : (ι.ker.ideal (U r)).comap (projectiveSpaceChartCommRingIso R n r).hom.hom =
        ((projQuotientGradingι I).ker.ideal (U r)).comap
          (projectiveSpaceChartCommRingIso R n r).hom.hom := by
      rw [projQuotientGradingι_ker_comap_chartIso, hImap r]
    let eR := (projectiveSpaceChartCommRingIso R n r).commRingCatIsoToRingEquiv
    ext x
    obtain ⟨y, rfl⟩ := eR.surjective x
    exact SetLike.ext_iff.mp hcomap y
  let f : Proj I.quotientGrading ⟶ X :=
    IsClosedImmersion.lift ι (projQuotientGradingι I) (by rw [hker])
  let g : X ⟶ Proj I.quotientGrading :=
    IsClosedImmersion.lift (projQuotientGradingι I) ι (by rw [hker])
  have hfg : f ≫ g = 𝟙 (Proj I.quotientGrading) := by
    rw [← cancel_mono (projQuotientGradingι I), Category.assoc, IsClosedImmersion.lift_fac,
      IsClosedImmersion.lift_fac, Category.id_comp]
  have hgf : g ≫ f = 𝟙 X := by
    rw [← cancel_mono ι, Category.assoc, IsClosedImmersion.lift_fac,
      IsClosedImmersion.lift_fac, Category.id_comp]
  have hf_over : f.IsOver (Spec (.of R)) := ⟨by
    rw [← comp_over ι (Spec (.of R)), ← Category.assoc, IsClosedImmersion.lift_fac,
      comp_over (projQuotientGradingι I) (Spec (.of R))]⟩
  exact ⟨I, ⟨f, g, hfg, hgf⟩, IsClosedImmersion.lift_fac _ _ _, hf_over, hmemI⟩

end ClosedSubschemeAsProj

section SegreIdealAndBaseChange

/-- The quadratic Segre minor `X_{u₁, v₁} X_{u₂, v₂} - X_{u₁, v₂} X_{u₂, v₁}` on
`ℙ^{n m + n + m}_R`. -/
@[expose]
noncomputable def segreMinor (R : Type u) [CommRing R] (n m : ℕ) (u₁ u₂ : Fin (n + 1))
    (v₁ v₂ : Fin (m + 1)) :
    MvPolynomial (Fin (n * m + n + m + 1)) R :=
  MvPolynomial.X (segreIndexEquiv n m (u₁, v₁)) * MvPolynomial.X (segreIndexEquiv n m (u₂, v₂)) -
    MvPolynomial.X (segreIndexEquiv n m (u₁, v₂)) * MvPolynomial.X (segreIndexEquiv n m (u₂, v₁))

/-- Definitional unfolding of `segreMinor`. -/
theorem segreMinor_def (R : Type u) [CommRing R] (n m : ℕ) (u₁ u₂ : Fin (n + 1))
    (v₁ v₂ : Fin (m + 1)) :
    segreMinor R n m u₁ u₂ v₁ v₂ =
      MvPolynomial.X (segreIndexEquiv n m (u₁, v₁)) *
        MvPolynomial.X (segreIndexEquiv n m (u₂, v₂)) -
      MvPolynomial.X (segreIndexEquiv n m (u₁, v₂)) *
        MvPolynomial.X (segreIndexEquiv n m (u₂, v₁)) := rfl

/-- Every quadratic Segre minor is homogeneous of degree `2`. -/
theorem isHomogeneous_segreMinor (R : Type u) [CommRing R] (n m : ℕ) (u₁ u₂ : Fin (n + 1))
    (v₁ v₂ : Fin (m + 1)) :
    (segreMinor R n m u₁ u₂ v₁ v₂).IsHomogeneous 2 :=
  ((MvPolynomial.isHomogeneous_X R _).mul (MvPolynomial.isHomogeneous_X R _)).sub
    ((MvPolynomial.isHomogeneous_X R _).mul (MvPolynomial.isHomogeneous_X R _))

/-- Quadratic Segre minors are functorial under ring homomorphisms `f : R →+* S`. -/
theorem map_segreMinor {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (n m : ℕ)
    (u₁ u₂ : Fin (n + 1)) (v₁ v₂ : Fin (m + 1)) :
    MvPolynomial.map f (segreMinor R n m u₁ u₂ v₁ v₂) = segreMinor S n m u₁ u₂ v₁ v₂ := by
  simp only [segreMinor_def, map_sub, map_mul, MvPolynomial.map_X]

/-- Over any nontrivial commutative ring `R`, a quadratic Segre minor with `u₁ ≠ u₂` and `v₁ ≠ v₂`
is nonzero. -/
theorem segreMinor_ne_zero {R : Type u} [CommRing R] [Nontrivial R] {n m : ℕ}
    {u₁ u₂ : Fin (n + 1)} {v₁ v₂ : Fin (m + 1)} (hu : u₁ ≠ u₂) (hv : v₁ ≠ v₂) :
    segreMinor R n m u₁ u₂ v₁ v₂ ≠ 0 := fun h ↦ by
  classical
  let f : Fin (n * m + n + m + 1) → R := fun k ↦
    if k = segreIndexEquiv n m (u₁, v₁) ∨ k = segreIndexEquiv n m (u₂, v₂) then 1 else 0
  have hv0 := congrArg (MvPolynomial.eval f) h
  have h1 : segreIndexEquiv n m (u₁, v₂) ≠ segreIndexEquiv n m (u₁, v₁) :=
    fun e ↦ hv (Prod.mk.inj ((segreIndexEquiv n m).injective e)).2.symm
  have h2 : segreIndexEquiv n m (u₁, v₂) ≠ segreIndexEquiv n m (u₂, v₂) :=
    fun e ↦ hu (Prod.mk.inj ((segreIndexEquiv n m).injective e)).1
  simp [segreMinor_def, f, h1, h2] at hv0

/-- Concrete non-vacuity witness: the quadratic Segre minor `X_{0,0} X_{1,1} - X_{0,1} X_{1,0}` on
`ℙ³_ℚ` is nonzero. -/
theorem segreMinor_rat_one_one_ne_zero : segreMinor ℚ 1 1 0 1 0 1 ≠ 0 :=
  segreMinor_ne_zero (by decide) (by decide)

private lemma eqToHom_comp_app_top_id' {X : Scheme.{u}} {A B C : X.Modules}
    (e : A = B) (φ : B ⟶ C) {s : Γ(A, ⊤)} {s' : Γ(B, ⊤)} (hs : HEq s s') :
    (eqToHom e ≫ φ).app ⊤ s = φ.app ⊤ s' := by
  cases e; cases eq_of_heq hs
  rw [eqToHom_refl, Category.id_comp]

private lemma toProjectiveSpace_coordSection_eq_id' (R : Type u) [CommRing R] (n : ℕ) :
    (projectiveSpaceTwistingOne R n).toProjectiveSpace R (projectiveSpaceCoordSection R n)
      (isGeneratingSectionFamily_projectiveSpaceCoordSection R n) = 𝟙 (projectiveSpace R n) := by
  let P := projectiveSpace R n
  let L := projectiveSpaceTwistingOne R n
  let s := projectiveSpaceCoordSection R n
  let hs := isGeneratingSectionFamily_projectiveSpaceCoordSection R n
  let Sf := (projectiveSpaceUniversalFamily R n).pullback (𝟙 P)
  have hid := InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (R := R) (n := n) (𝟙 P)
  have hrel : GeneratingSectionFamily.Rel Sf (projectiveSpaceUniversalFamily R n) := by
    refine ⟨(InvertibleSheaf.pullbackId P).app L, fun k ↦ ?_⟩
    change (((InvertibleSheaf.pullbackId P).hom.app L).hom).app ⊤ (Sf.sections k) = s k
    rw [InvertibleSheaf.pullbackId_hom_app_hom]
    have hsec : HEq (Sf.sections k) (Scheme.Hom.pullbackSections (𝟙 P) L.obj ⊤ (s k)) :=
      heq_of_eq ((GeneratingSectionFamily.pullback_sections_apply (𝟙 P)
        (projectiveSpaceUniversalFamily R n) k).trans
        (Scheme.Hom.pullbackSectionsLE_self (𝟙 P) L.obj ⊤ (s k)))
    have hpid : ((Scheme.Modules.pullbackId P).hom.app L.obj).app ⊤
        (Scheme.Hom.pullbackSections (𝟙 P) L.obj ⊤ (s k)) = s k := by
      have hid' : (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 P)).unit.app L.obj ≫
          (Scheme.Modules.pushforward (𝟙 P)).map ((Scheme.Modules.pullbackId P).hom.app L.obj) =
          (Scheme.Modules.pushforwardId P).inv.app L.obj := by
        have hc := Scheme.Modules.conjugateEquiv_pullbackId_hom P
        have hu := CategoryTheory.unit_conjugateEquiv (Adjunction.id (C := P.Modules))
          (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 P))
          (Scheme.Modules.pullbackId P).hom L.obj
        rw [hc] at hu; exact hu.symm
      have happ := congrArg (fun φ : L.obj ⟶ (Scheme.Modules.pushforward (𝟙 P)).obj L.obj ↦
        φ.app ⊤ (s k)) hid'
      have h1 : (((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 P)).unit.app L.obj ≫
          (Scheme.Modules.pushforward (𝟙 P)).map
            ((Scheme.Modules.pullbackId P).hom.app L.obj)).app ⊤) (s k) =
          ((Scheme.Modules.pullbackId P).hom.app L.obj).app ⊤
            (Scheme.Hom.pullbackSections (𝟙 P) L.obj ⊤ (s k)) := by
        rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
          Scheme.Modules.pushforward_map_app, ← Scheme.Hom.pullbackSections_apply]; rfl
      exact h1.symm.trans happ
    exact (eqToHom_comp_app_top_id' (InvertibleSheaf.pullback_obj_obj (𝟙 P) L)
      ((Scheme.Modules.pullbackId P).hom.app L.obj) hsec).trans hpid
  obtain ⟨ψ, hψ⟩ := hrel
  exact (InvertibleSheaf.toProjectiveSpace_eq_of_iso Sf.isGeneratingSectionFamily hs ψ
    hψ).symm.trans hid

private theorem chartCommRingIso_eq_projectiveSpaceChartHom_self (R : Type u) [CommRing R] (n : ℕ)
    (u : Fin (n + 1)) :
    (projectiveSpaceChartCommRingIso R n u).hom ≫
        (projectiveSpace R n).presheaf.map
          (eqToIso (nonvanishingLocus_projectiveSpaceCoordSection R n u)).op.hom =
      CommRingCat.ofHom ((projectiveSpaceTwistingOne R n).projectiveSpaceChartHom R
        (projectiveSpaceCoordSection R n) u) := by
  have hs := isGeneratingSectionFamily_projectiveSpaceCoordSection R n
  have hres := (projectiveSpaceTwistingOne R n).resLE_toProjectiveSpace_comp_chartIsoSpec
    (R := R) (projectiveSpaceCoordSection R n) hs u
  let φ := CommRingCat.ofHom ((projectiveSpaceTwistingOne R n).projectiveSpaceChartHom R
    (projectiveSpaceCoordSection R n) u)
  have happ := chartCommRingIso_comp_appLE_of_resLE R
    ((projectiveSpaceTwistingOne R n).toProjectiveSpace R (projectiveSpaceCoordSection R n) hs) u
    ((projectiveSpaceTwistingOne R n).obj.nonvanishingLocus (projectiveSpaceCoordSection R n u))
    ((projectiveSpaceTwistingOne R n).toProjectiveSpace_preimage_basicOpen
      (projectiveSpaceCoordSection R n) hs u).ge φ hres
  have hid : (projectiveSpaceTwistingOne R n).toProjectiveSpace R
      (projectiveSpaceCoordSection R n) hs = 𝟙 (projectiveSpace R n) :=
    toProjectiveSpace_coordSection_eq_id' R n
  have happ_id : ((projectiveSpaceTwistingOne R n).toProjectiveSpace R
      (projectiveSpaceCoordSection R n) hs).appLE (projectiveSpaceBasicOpen R n u)
      ((projectiveSpaceTwistingOne R n).obj.nonvanishingLocus (projectiveSpaceCoordSection R n u))
      ((projectiveSpaceTwistingOne R n).toProjectiveSpace_preimage_basicOpen
        (projectiveSpaceCoordSection R n) hs u).ge =
      (projectiveSpace R n).presheaf.map
        (eqToIso (nonvanishingLocus_projectiveSpaceCoordSection R n u)).op.hom := by
    have h1 : ∀ (f : projectiveSpace R n ⟶ projectiveSpace R n)
        (hf : f = 𝟙 (projectiveSpace R n))
        (hV : (projectiveSpaceTwistingOne R n).obj.nonvanishingLocus
          (projectiveSpaceCoordSection R n u) ≤ f ⁻¹ᵁ projectiveSpaceBasicOpen R n u),
        f.appLE (projectiveSpaceBasicOpen R n u)
          ((projectiveSpaceTwistingOne R n).obj.nonvanishingLocus
            (projectiveSpaceCoordSection R n u)) hV =
        (projectiveSpace R n).presheaf.map
          (eqToIso (nonvanishingLocus_projectiveSpaceCoordSection R n u)).op.hom := by
      rintro _ rfl hV
      rw [Scheme.Hom.appLE, Scheme.Hom.id_app]
      exact (Category.id_comp _).trans
        (congrArg (projectiveSpace R n).presheaf.map (Subsingleton.elim _ _))
    exact h1 _ hid _
  rwa [happ_id] at happ

private theorem isPushout_mvPolynomial_sum (R : Type u) [CommRing R] (n m : ℕ) :
    IsPushout
      (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R))
      (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin m) R))
      (CommRingCat.ofHom
        (MvPolynomial.rename (R := R) (Sum.inl : Fin n → Fin n ⊕ Fin m)).toRingHom)
      (CommRingCat.ofHom
        (MvPolynomial.rename (R := R) (Sum.inr : Fin m → Fin n ⊕ Fin m)).toRingHom) := by
  have hw : CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) ≫
      CommRingCat.ofHom
        (MvPolynomial.rename (R := R) (Sum.inl : Fin n → Fin n ⊕ Fin m)).toRingHom =
      CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin m) R) ≫
      CommRingCat.ofHom
        (MvPolynomial.rename (R := R) (Sum.inr : Fin m → Fin n ⊕ Fin m)).toRingHom := by
    apply CommRingCat.hom_ext
    ext r
    simp
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hw
    (fun s ↦ CommRingCat.ofHom (MvPolynomial.eval₂Hom (s.inl.hom.comp MvPolynomial.C)
      (Sum.elim (fun a ↦ s.inl (MvPolynomial.X a)) (fun b ↦ s.inr (MvPolynomial.X b)))))
    (fun s ↦ by
      apply CommRingCat.hom_ext
      refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun a ↦ ?_
      · simp
      · simp)
    (fun s ↦ by
      apply CommRingCat.hom_ext
      refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun b ↦ ?_
      · simpa using ConcreteCategory.congr_hom s.condition r
      · simp)
    (fun s f hfl hfr ↦ by
      apply CommRingCat.hom_ext
      refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun ab ↦ ?_
      · have h := ConcreteCategory.congr_hom hfl (MvPolynomial.C r)
        simpa using h
      · cases ab with
        | inl a =>
          have h := ConcreteCategory.congr_hom hfl (MvPolynomial.X a)
          simpa using h
        | inr b =>
          have h := ConcreteCategory.congr_hom hfr (MvPolynomial.X b)
          simpa using h))

private theorem sectionRatio_tmul_pullback {X Y₁ Y₂ : Scheme.{u}}
    (f₁ : X ⟶ Y₁) (f₂ : X ⟶ Y₂) (L₁ : InvertibleSheaf Y₁) (L₂ : InvertibleSheaf Y₂)
    (s₁ t₁ : Γ(L₁.obj, ⊤)) (s₂ t₂ : Γ(L₂.obj, ⊤)) {U : X.Opens}
    (hU₁ : U ≤ f₁ ⁻¹ᵁ L₁.obj.nonvanishingLocus s₁)
    (hU₂ : U ≤ f₂ ⁻¹ᵁ L₂.obj.nonvanishingLocus s₂)
    (hU : U ≤ (((InvertibleSheaf.pullback f₁).obj L₁).tensorProduct
        ((InvertibleSheaf.pullback f₂).obj L₂)).obj.nonvanishingLocus
      (InvertibleSheaf.tmulSection _ _ ⊤
        (InvertibleSheaf.pullbackGlobalSection f₁ L₁ s₁)
        (InvertibleSheaf.pullbackGlobalSection f₂ L₂ s₂))) :
    InvertibleSheaf.sectionRatio
      (((InvertibleSheaf.pullback f₁).obj L₁).tensorProduct
        ((InvertibleSheaf.pullback f₂).obj L₂))
      (InvertibleSheaf.tmulSection _ _ ⊤
        (InvertibleSheaf.pullbackGlobalSection f₁ L₁ s₁)
        (InvertibleSheaf.pullbackGlobalSection f₂ L₂ s₂))
      (InvertibleSheaf.tmulSection _ _ ⊤
        (InvertibleSheaf.pullbackGlobalSection f₁ L₁ t₁)
        (InvertibleSheaf.pullbackGlobalSection f₂ L₂ t₂)) hU =
      f₁.appLE (L₁.obj.nonvanishingLocus s₁) U hU₁ (L₁.sectionRatio s₁ t₁ le_rfl) *
      f₂.appLE (L₂.obj.nonvanishingLocus s₂) U hU₂ (L₂.sectionRatio s₂ t₂ le_rfl) := by
  symm
  refine InvertibleSheaf.eq_sectionRatio_of_smul_eq _ _ _ hU ?_
  rw [InvertibleSheaf.map_tmulSection, InvertibleSheaf.map_tmulSection,
    mul_smul, ← InvertibleSheaf.tmulSection_smul_right, ← InvertibleSheaf.tmulSection_smul_left]
  congr 1
  · rw [InvertibleSheaf.pullbackGlobalSection_def, InvertibleSheaf.pullbackGlobalSection_def]
    have hres (u : Γ(L₁.obj, ⊤)) :
        ((Scheme.Modules.pullback f₁).obj L₁.obj).presheaf.map U.leTop.op
          (f₁.pullbackSectionsLE L₁.obj ⊤ ⊤ f₁.preimage_top.ge u) =
        f₁.pullbackSectionsLE L₁.obj (L₁.obj.nonvanishingLocus s₁) U hU₁
          (L₁.obj.presheaf.map (L₁.obj.nonvanishingLocus s₁).leTop.op u) := by
      rw [f₁.pullbackSectionsLE_map L₁.obj ⊤ U (hU₁.trans (f₁.preimage_mono le_top))
        (L₁.obj.nonvanishingLocus s₁).leTop hU₁ u, Scheme.Hom.pullbackSectionsLE_apply,
        Scheme.Hom.pullbackSectionsLE_apply, ← Functor.map_comp_apply, ← op_comp,
        Subsingleton.elim (_ ≫ _) _]
    change f₁.appLE _ U hU₁ (L₁.sectionRatio s₁ t₁ le_rfl) •
      ((Scheme.Modules.pullback f₁).obj L₁.obj).presheaf.map U.leTop.op
        (f₁.pullbackSectionsLE L₁.obj ⊤ ⊤ f₁.preimage_top.ge s₁) =
      ((Scheme.Modules.pullback f₁).obj L₁.obj).presheaf.map U.leTop.op
        (f₁.pullbackSectionsLE L₁.obj ⊤ ⊤ f₁.preimage_top.ge t₁)
    rw [hres s₁, hres t₁, ← map_smulₛₗ, L₁.sectionRatio_smul]
  · rw [InvertibleSheaf.pullbackGlobalSection_def, InvertibleSheaf.pullbackGlobalSection_def]
    have hres (u : Γ(L₂.obj, ⊤)) :
        ((Scheme.Modules.pullback f₂).obj L₂.obj).presheaf.map U.leTop.op
          (f₂.pullbackSectionsLE L₂.obj ⊤ ⊤ f₂.preimage_top.ge u) =
        f₂.pullbackSectionsLE L₂.obj (L₂.obj.nonvanishingLocus s₂) U hU₂
          (L₂.obj.presheaf.map (L₂.obj.nonvanishingLocus s₂).leTop.op u) := by
      rw [f₂.pullbackSectionsLE_map L₂.obj ⊤ U (hU₂.trans (f₂.preimage_mono le_top))
        (L₂.obj.nonvanishingLocus s₂).leTop hU₂ u, Scheme.Hom.pullbackSectionsLE_apply,
        Scheme.Hom.pullbackSectionsLE_apply, ← Functor.map_comp_apply, ← op_comp,
        Subsingleton.elim (_ ≫ _) _]
    change f₂.appLE _ U hU₂ (L₂.sectionRatio s₂ t₂ le_rfl) •
      ((Scheme.Modules.pullback f₂).obj L₂.obj).presheaf.map U.leTop.op
        (f₂.pullbackSectionsLE L₂.obj ⊤ ⊤ f₂.preimage_top.ge s₂) =
      ((Scheme.Modules.pullback f₂).obj L₂.obj).presheaf.map U.leTop.op
        (f₂.pullbackSectionsLE L₂.obj ⊤ ⊤ f₂.preimage_top.ge t₂)
    rw [hres s₂, hres t₂, ← map_smulₛₗ, L₂.sectionRatio_smul]

private theorem sectionRatio_eq_of_eq {X : Scheme.{u}} (L : InvertibleSheaf X)
    {s s' t t' : Γ(L.obj, ⊤)} (hs : s = s') (ht : t = t') {U : X.Opens}
    (hU : U ≤ L.obj.nonvanishingLocus s) (hU' : U ≤ L.obj.nonvanishingLocus s') :
    L.sectionRatio s t hU = L.sectionRatio s' t' hU' := by
  subst hs; subst ht; rfl

private theorem segreChartHom_dehomogenize_X (R : Type u) [CommRing R] (n m : ℕ)
    (k : Fin (n * m + n + m + 1)) (u' : Fin (n + 1)) (v' : Fin (m + 1)) :
    let p₁ := projectiveSpace R n ↘ Spec (.of R)
    let p₂ := projectiveSpace R m ↘ Spec (.of R)
    let fst := pullback.fst p₁ p₂
    let snd := pullback.snd p₁ p₂
    let u := ((segreIndexEquiv n m).symm k).1
    let v := ((segreIndexEquiv n m).symm k).2
    let UY := (segreLineBundle R n m).obj.nonvanishingLocus (segreCoordSection R n m k)
    let hU₁ : UY ≤ fst ⁻¹ᵁ (projectiveSpaceTwistingOne R n).obj.nonvanishingLocus
        (projectiveSpaceCoordSection R n u) := by
      dsimp only [UY]
      rw [nonvanishingLocus_projectiveSpaceCoordSection, nonvanishingLocus_segreCoordSection]
      exact inf_le_left
    let hU₂ : UY ≤ snd ⁻¹ᵁ (projectiveSpaceTwistingOne R m).obj.nonvanishingLocus
        (projectiveSpaceCoordSection R m v) := by
      dsimp only [UY]
      rw [nonvanishingLocus_projectiveSpaceCoordSection, nonvanishingLocus_segreCoordSection]
      exact inf_le_right
    (segreLineBundle R n m).projectiveSpaceChartHom R (segreCoordSection R n m) k
        (TauCeti.dehomogenize k (MvPolynomial.X (segreIndexEquiv n m (u', v')))) =
      fst.appLE _ UY hU₁ ((projectiveSpaceTwistingOne R n).sectionRatio
          (projectiveSpaceCoordSection R n u) (projectiveSpaceCoordSection R n u') le_rfl) *
      snd.appLE _ UY hU₂ ((projectiveSpaceTwistingOne R m).sectionRatio
          (projectiveSpaceCoordSection R m v) (projectiveSpaceCoordSection R m v') le_rfl) := by
  intro p₁ p₂ fst snd u v UY hU₁ hU₂
  by_cases hkk' : segreIndexEquiv n m (u', v') = k
  · have huv : (u', v') = (u, v) := by
      rw [← Equiv.symm_apply_apply (segreIndexEquiv n m) (u', v'), hkk']
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj huv
    rw [hkk', TauCeti.dehomogenize_X, Fin.insertNth_apply_same, map_one,
      InvertibleSheaf.sectionRatio_self, InvertibleSheaf.sectionRatio_self,
      map_one, map_one, mul_one]
  · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hkk'
    rw [← hj, TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove,
      InvertibleSheaf.projectiveSpaceChartHom_X, hj]
    have hk'_symm : (segreIndexEquiv n m).symm (segreIndexEquiv n m (u', v')) = (u', v') :=
      Equiv.symm_apply_apply _ _
    have hs1 : segreCoordSection R n m k =
        InvertibleSheaf.tmulSection _ _ ⊤
          (InvertibleSheaf.pullbackGlobalSection fst (projectiveSpaceTwistingOne R n)
            (projectiveSpaceCoordSection R n u))
          (InvertibleSheaf.pullbackGlobalSection snd (projectiveSpaceTwistingOne R m)
            (projectiveSpaceCoordSection R m v)) := segreCoordSection_def R n m k
    have hs2 : segreCoordSection R n m (segreIndexEquiv n m (u', v')) =
        InvertibleSheaf.tmulSection _ _ ⊤
          (InvertibleSheaf.pullbackGlobalSection fst (projectiveSpaceTwistingOne R n)
            (projectiveSpaceCoordSection R n u'))
          (InvertibleSheaf.pullbackGlobalSection snd (projectiveSpaceTwistingOne R m)
            (projectiveSpaceCoordSection R m v')) := by
      rw [segreCoordSection_def, hk'_symm]
    exact (sectionRatio_eq_of_eq (segreLineBundle R n m) hs1 hs2 le_rfl (hs1 ▸ le_rfl)).trans
      (sectionRatio_tmul_pullback fst snd (projectiveSpaceTwistingOne R n)
        (projectiveSpaceTwistingOne R m) (projectiveSpaceCoordSection R n u)
        (projectiveSpaceCoordSection R n u') (projectiveSpaceCoordSection R m v)
        (projectiveSpaceCoordSection R m v') hU₁ hU₂ (hs1 ▸ le_rfl))

private lemma projectiveSpace_specΓ_comp_appLE (R : Type u) [CommRing R] (d : ℕ)
    (i : Fin (d + 1))
    (hU : projectiveSpaceBasicOpen R d i ≤ (projectiveSpace R d ↘ Spec (.of R)) ⁻¹ᵁ ⊤) :
    (Scheme.ΓSpecIso (.of R)).symm.hom ≫
        (projectiveSpace R d ↘ Spec (.of R)).appLE ⊤ (projectiveSpaceBasicOpen R d i) hU =
      CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin d) R) ≫
        (projectiveSpaceChartCommRingIso R d i).hom := by
  apply CommRingCat.hom_ext
  ext r
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
  have h1 : ((projectiveSpace R d ↘ Spec (.of R)).appLE ⊤ (projectiveSpaceBasicOpen R d i) hU)
      ((Scheme.ΓSpecIso (.of R)).symm.hom r) =
      ((projectiveSpace R d).baseRingToStructurePresheaf R).app
        (op (projectiveSpaceBasicOpen R d i)) r := by
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]; rfl
  have hc := ConcreteCategory.congr_hom (chartCommRingIso_eq_projectiveSpaceChartHom_self R d i)
    (MvPolynomial.C r)
  simp only [ConcreteCategory.comp_apply, CommRingCat.hom_ofHom] at hc
  have h2 := hc.trans (InvertibleSheaf.projectiveSpaceChartHom_C _ _ i r)
  have h3 := ConcreteCategory.congr_hom
    (((projectiveSpace R d).baseRingToStructurePresheaf R).naturality
      (eqToIso (nonvanishingLocus_projectiveSpaceCoordSection R d i)).op.hom) r
  simp only [Functor.const_obj_map, ConcreteCategory.comp_apply] at h3
  exact (ConcreteCategory.bijective_of_isIso ((projectiveSpace R d).presheaf.map
    (eqToIso (nonvanishingLocus_projectiveSpaceCoordSection R d i)).op.hom)).1
    (by rw [h1]; exact h3.symm.trans h2.symm)

private noncomputable def segreChartAeval (R : Type u) [CommRing R] (n m : ℕ)
    (k : Fin (n * m + n + m + 1)) :
    MvPolynomial (Fin n ⊕ Fin m) R →ₐ[R] MvPolynomial (Fin (n * m + n + m)) R :=
  let u := ((segreIndexEquiv n m).symm k).1
  let v := ((segreIndexEquiv n m).symm k).2
  MvPolynomial.aeval (Sum.elim
    (fun a ↦ TauCeti.dehomogenize k (MvPolynomial.X (segreIndexEquiv n m (u.succAbove a, v))))
    (fun b ↦ TauCeti.dehomogenize k (MvPolynomial.X (segreIndexEquiv n m (u, v.succAbove b)))))

private lemma segreChartAeval_sub_mem_span (R : Type u) [CommRing R] (n m : ℕ)
    (k : Fin (n * m + n + m + 1)) :
    ∃ πk : MvPolynomial (Fin (n * m + n + m)) R →ₐ[R] MvPolynomial (Fin n ⊕ Fin m) R,
      ∀ p, p - segreChartAeval R n m k (πk p) ∈
        Ideal.span {TauCeti.dehomogenize k (segreMinor R n m u₁ u₂ v₁ v₂) |
          (u₁ : Fin (n + 1)) (u₂ : Fin (n + 1)) (v₁ : Fin (m + 1)) (v₂ : Fin (m + 1))} := by
  classical
  let u := ((segreIndexEquiv n m).symm k).1
  let v := ((segreIndexEquiv n m).symm k).2
  let ιk := segreChartAeval R n m k
  let N := n * m + n + m
  let J : Ideal (MvPolynomial (Fin N) R) :=
    Ideal.span {TauCeti.dehomogenize k (segreMinor R n m u₁ u₂ v₁ v₂) |
      (u₁ : Fin (n + 1)) (u₂ : Fin (n + 1)) (v₁ : Fin (m + 1)) (v₂ : Fin (m + 1))}
  let xCoord : Fin (n + 1) → MvPolynomial (Fin n ⊕ Fin m) R := fun u' ↦
    if h : u' = u then 1 else MvPolynomial.X (Sum.inl (Fin.exists_succAbove_eq h).choose)
  let yCoord : Fin (m + 1) → MvPolynomial (Fin n ⊕ Fin m) R := fun v' ↦
    if h : v' = v then 1 else MvPolynomial.X (Sum.inr (Fin.exists_succAbove_eq h).choose)
  let πk : MvPolynomial (Fin N) R →ₐ[R] MvPolynomial (Fin n ⊕ Fin m) R :=
    MvPolynomial.aeval fun j ↦
      let uv' := (segreIndexEquiv n m).symm (k.succAbove j)
      xCoord uv'.1 * yCoord uv'.2
  refine ⟨πk, fun p ↦ ?_⟩
  have hι_xCoord (u' : Fin (n + 1)) :
      ιk (xCoord u') = TauCeti.dehomogenize k (MvPolynomial.X (segreIndexEquiv n m (u', v))) := by
    dsimp only [xCoord]; split_ifs with h
    · subst h
      rw [map_one, Equiv.apply_symm_apply, TauCeti.dehomogenize_X, Fin.insertNth_apply_same]
    · simp only [ιk, segreChartAeval, MvPolynomial.aeval_X, Sum.elim_inl]
      exact congrArg (fun a ↦ TauCeti.dehomogenize k (MvPolynomial.X (segreIndexEquiv n m (a, v))))
        (Fin.exists_succAbove_eq h).choose_spec
  have hι_yCoord (v' : Fin (m + 1)) :
      ιk (yCoord v') = TauCeti.dehomogenize k (MvPolynomial.X (segreIndexEquiv n m (u, v'))) := by
    dsimp only [yCoord]; split_ifs with h
    · subst h
      rw [map_one, Equiv.apply_symm_apply, TauCeti.dehomogenize_X, Fin.insertNth_apply_same]
    · simp only [ιk, segreChartAeval, MvPolynomial.aeval_X, Sum.elim_inr]
      exact congrArg (fun b ↦ TauCeti.dehomogenize k (MvPolynomial.X (segreIndexEquiv n m (u, b))))
        (Fin.exists_succAbove_eq h).choose_spec
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq (R := R), AlgHom.commutes, AlgHom.commutes, sub_self]
    exact J.zero_mem
  | add p q hp hq =>
    rw [map_add, map_add, show p + q - (ιk (πk p) + ιk (πk q)) =
      (p - ιk (πk p)) + (q - ιk (πk q)) by ring]
    exact J.add_mem hp hq
  | mul_X p j hp =>
    have hXj : MvPolynomial.X j - ιk (πk (MvPolynomial.X j)) ∈ J := by
      let uv' := (segreIndexEquiv n m).symm (k.succAbove j)
      have h1 : (MvPolynomial.X j : MvPolynomial (Fin N) R) =
          TauCeti.dehomogenize k
            (MvPolynomial.X (R := R) (segreIndexEquiv n m (uv'.1, uv'.2))) := by
        rw [Equiv.apply_symm_apply, TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove]
      have h2 : ιk (πk (MvPolynomial.X j)) =
          TauCeti.dehomogenize k (MvPolynomial.X (segreIndexEquiv n m (uv'.1, v))) *
          TauCeti.dehomogenize k (MvPolynomial.X (segreIndexEquiv n m (u, uv'.2))) := by
        simp only [πk, MvPolynomial.aeval_X, map_mul, hι_xCoord, hι_yCoord]; rfl
      have h3 : TauCeti.dehomogenize k
          (MvPolynomial.X (R := R) (segreIndexEquiv n m (u, v))) = 1 := by
        rw [Equiv.apply_symm_apply, TauCeti.dehomogenize_X, Fin.insertNth_apply_same]
      rw [show MvPolynomial.X j - ιk (πk (MvPolynomial.X j)) =
        TauCeti.dehomogenize k (segreMinor R n m uv'.1 u uv'.2 v) by
          rw [h2, h1, segreMinor_def, map_sub, map_mul, map_mul, h3, mul_one]]
      exact Ideal.subset_span ⟨uv'.1, u, uv'.2, v, rfl⟩
    rw [map_mul, map_mul, show p * MvPolynomial.X j - ιk (πk p) * ιk (πk (MvPolynomial.X j)) =
      (p - ιk (πk p)) * MvPolynomial.X j +
        ιk (πk p) * (MvPolynomial.X j - ιk (πk (MvPolynomial.X j))) by ring]
    exact J.add_mem (J.mul_mem_right _ hp) (J.mul_mem_left _ hXj)

private lemma segreChartHom_comp_aeval_rename_inl (R : Type u) [CommRing R] (n m : ℕ)
    (k : Fin (n * m + n + m + 1)) :
    CommRingCat.ofHom
        (MvPolynomial.rename (R := R) (Sum.inl : Fin n → Fin n ⊕ Fin m)).toRingHom ≫
      CommRingCat.ofHom
        (((segreLineBundle R n m).projectiveSpaceChartHom R (segreCoordSection R n m) k).comp
          (segreChartAeval R n m k).toRingHom) =
      (projectiveSpaceChartCommRingIso R n ((segreIndexEquiv n m).symm k).1).hom ≫
        (pullback.fst (projectiveSpace R n ↘ Spec (.of R))
          (projectiveSpace R m ↘ Spec (.of R))).appLE
          (projectiveSpaceBasicOpen R n ((segreIndexEquiv n m).symm k).1)
          ((segreLineBundle R n m).obj.nonvanishingLocus (segreCoordSection R n m k))
          (by rw [nonvanishingLocus_segreCoordSection]; exact inf_le_left) := by
  let p₁ := projectiveSpace R n ↘ Spec (.of R)
  let p₂ := projectiveSpace R m ↘ Spec (.of R)
  let u := ((segreIndexEquiv n m).symm k).1
  let v := ((segreIndexEquiv n m).symm k).2
  let UX := projectiveSpaceBasicOpen R n u
  let UY := (segreLineBundle R n m).obj.nonvanishingLocus (segreCoordSection R n m k)
  let fst := pullback.fst p₁ p₂
  let φ := (segreLineBundle R n m).projectiveSpaceChartHom R (segreCoordSection R n m) k
  have hUY : UY = fst ⁻¹ᵁ UX ⊓ pullback.snd p₁ p₂ ⁻¹ᵁ projectiveSpaceBasicOpen R m v :=
    nonvanishingLocus_segreCoordSection R n m k
  apply CommRingCat.hom_ext
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun a ↦ ?_
  · have hC : φ (segreChartAeval R n m k (MvPolynomial.rename Sum.inl (MvPolynomial.C r))) =
        ((pullback p₁ p₂).baseRingToStructurePresheaf R).app (op UY) r := by
      rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      exact InvertibleSheaf.projectiveSpaceChartHom_C _ _ k r
    have hsq1_r := ConcreteCategory.congr_hom (projectiveSpace_specΓ_comp_appLE R n u (by simp)) r
    simp only [ConcreteCategory.comp_apply, CommRingCat.hom_ofHom] at hsq1_r
    have hUX_r : (projectiveSpaceChartCommRingIso R n u).hom (MvPolynomial.C r) =
        ((projectiveSpace R n).baseRingToStructurePresheaf R).app (op UX) r := by
      rw [← hsq1_r, Scheme.baseRingToStructurePresheaf_app_eq_appLE]; rfl
    have : fst.IsOver (Spec (.of R)) := ⟨pullback.condition⟩
    have hR : (fst.appLE UX UY (by simp [hUY]))
        ((projectiveSpaceChartCommRingIso R n u).hom (MvPolynomial.C r)) =
        ((pullback p₁ p₂).baseRingToStructurePresheaf R).app (op UY) r := by
      rw [hUX_r, Scheme.Hom.appLE, ConcreteCategory.comp_apply,
        Scheme.Modules.app_baseRingToStructurePresheaf R fst UX r]
      have hnat := ConcreteCategory.congr_hom
        (((pullback p₁ p₂).baseRingToStructurePresheaf R).naturality
          (homOfLE (by simp [hUY] : UY ≤ fst ⁻¹ᵁ UX)).op) r
      simp only [Functor.const_obj_map, ConcreteCategory.comp_apply] at hnat; exact hnat.symm
    exact hC.trans hR.symm
  · have hfst_le : UY ≤ fst ⁻¹ᵁ (projectiveSpaceTwistingOne R n).obj.nonvanishingLocus
        (projectiveSpaceCoordSection R n u) := by
      dsimp only [UY]
      rw [nonvanishingLocus_projectiveSpaceCoordSection, nonvanishingLocus_segreCoordSection]
      exact inf_le_left
    have hL : φ (segreChartAeval R n m k (MvPolynomial.rename Sum.inl (MvPolynomial.X a))) =
        fst.appLE _ UY hfst_le
          ((projectiveSpaceTwistingOne R n).sectionRatio (projectiveSpaceCoordSection R n u)
            (projectiveSpaceCoordSection R n (u.succAbove a)) le_rfl) := by
      rw [MvPolynomial.rename_X]; simp only [segreChartAeval, MvPolynomial.aeval_X, Sum.elim_inl, φ]
      rw [segreChartHom_dehomogenize_X, InvertibleSheaf.sectionRatio_self, map_one, mul_one]
    have hR : ((projectiveSpaceChartCommRingIso R n u).hom ≫
        fst.appLE UX UY (by simp [hUY])) (MvPolynomial.X a) =
        fst.appLE _ UY hfst_le
          ((projectiveSpaceTwistingOne R n).sectionRatio (projectiveSpaceCoordSection R n u)
            (projectiveSpaceCoordSection R n (u.succAbove a)) le_rfl) := by
      have hc := ConcreteCategory.congr_hom
        (chartCommRingIso_eq_projectiveSpaceChartHom_self R n u) (MvPolynomial.X a)
      simp only [CommRingCat.hom_ofHom, InvertibleSheaf.projectiveSpaceChartHom_X,
        ConcreteCategory.comp_apply] at hc
      change fst.appLE UX UY (by simp [hUY])
        ((projectiveSpaceChartCommRingIso R n u).hom (MvPolynomial.X a)) = _
      have heq : (projectiveSpace R n).presheaf.map
          (eqToIso (nonvanishingLocus_projectiveSpaceCoordSection R n u)).op.hom ≫
          fst.appLE ((projectiveSpaceTwistingOne R n).obj.nonvanishingLocus
            (projectiveSpaceCoordSection R n u)) UY hfst_le =
          fst.appLE UX UY (by simp [hUY]) := by
        rw [Scheme.Hom.appLE, Scheme.Hom.appLE, ← Category.assoc, fst.naturality, Category.assoc,
          ← Functor.map_comp]; congr 2
      rw [← heq, ConcreteCategory.comp_apply, hc]
    exact hL.trans hR.symm

private lemma segreChartHom_comp_aeval_rename_inr (R : Type u) [CommRing R] (n m : ℕ)
    (k : Fin (n * m + n + m + 1)) :
    CommRingCat.ofHom
        (MvPolynomial.rename (R := R) (Sum.inr : Fin m → Fin n ⊕ Fin m)).toRingHom ≫
      CommRingCat.ofHom
        (((segreLineBundle R n m).projectiveSpaceChartHom R (segreCoordSection R n m) k).comp
          (segreChartAeval R n m k).toRingHom) =
      (projectiveSpaceChartCommRingIso R m ((segreIndexEquiv n m).symm k).2).hom ≫
        (pullback.snd (projectiveSpace R n ↘ Spec (.of R))
          (projectiveSpace R m ↘ Spec (.of R))).appLE
          (projectiveSpaceBasicOpen R m ((segreIndexEquiv n m).symm k).2)
          ((segreLineBundle R n m).obj.nonvanishingLocus (segreCoordSection R n m k))
          (by rw [nonvanishingLocus_segreCoordSection]; exact inf_le_right) := by
  let p₁ := projectiveSpace R n ↘ Spec (.of R)
  let p₂ := projectiveSpace R m ↘ Spec (.of R)
  let u := ((segreIndexEquiv n m).symm k).1
  let v := ((segreIndexEquiv n m).symm k).2
  let UT := projectiveSpaceBasicOpen R m v
  let UY := (segreLineBundle R n m).obj.nonvanishingLocus (segreCoordSection R n m k)
  let snd := pullback.snd p₁ p₂
  let φ := (segreLineBundle R n m).projectiveSpaceChartHom R (segreCoordSection R n m) k
  have hUY : UY = pullback.fst p₁ p₂ ⁻¹ᵁ projectiveSpaceBasicOpen R n u ⊓ snd ⁻¹ᵁ UT :=
    nonvanishingLocus_segreCoordSection R n m k
  apply CommRingCat.hom_ext
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun b ↦ ?_
  · have hC : φ (segreChartAeval R n m k (MvPolynomial.rename Sum.inr (MvPolynomial.C r))) =
        ((pullback p₁ p₂).baseRingToStructurePresheaf R).app (op UY) r := by
      rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      exact InvertibleSheaf.projectiveSpaceChartHom_C _ _ k r
    have hsq2_r := ConcreteCategory.congr_hom (projectiveSpace_specΓ_comp_appLE R m v (by simp)) r
    simp only [ConcreteCategory.comp_apply, CommRingCat.hom_ofHom] at hsq2_r
    have hUT_r : (projectiveSpaceChartCommRingIso R m v).hom (MvPolynomial.C r) =
        ((projectiveSpace R m).baseRingToStructurePresheaf R).app (op UT) r := by
      rw [← hsq2_r, Scheme.baseRingToStructurePresheaf_app_eq_appLE]; rfl
    have : snd.IsOver (Spec (.of R)) := ⟨rfl⟩
    have hR : (snd.appLE UT UY (by simp [hUY]))
        ((projectiveSpaceChartCommRingIso R m v).hom (MvPolynomial.C r)) =
        ((pullback p₁ p₂).baseRingToStructurePresheaf R).app (op UY) r := by
      rw [hUT_r, Scheme.Hom.appLE, ConcreteCategory.comp_apply,
        Scheme.Modules.app_baseRingToStructurePresheaf R snd UT r]
      have hnat := ConcreteCategory.congr_hom
        (((pullback p₁ p₂).baseRingToStructurePresheaf R).naturality
          (homOfLE (by simp [hUY] : UY ≤ snd ⁻¹ᵁ UT)).op) r
      simp only [Functor.const_obj_map, ConcreteCategory.comp_apply] at hnat; exact hnat.symm
    exact hC.trans hR.symm
  · have hsnd_le : UY ≤ snd ⁻¹ᵁ (projectiveSpaceTwistingOne R m).obj.nonvanishingLocus
        (projectiveSpaceCoordSection R m v) := by
      dsimp only [UY]
      rw [nonvanishingLocus_projectiveSpaceCoordSection, nonvanishingLocus_segreCoordSection]
      exact inf_le_right
    have hL : φ (segreChartAeval R n m k (MvPolynomial.rename Sum.inr (MvPolynomial.X b))) =
        snd.appLE _ UY hsnd_le
          ((projectiveSpaceTwistingOne R m).sectionRatio (projectiveSpaceCoordSection R m v)
            (projectiveSpaceCoordSection R m (v.succAbove b)) le_rfl) := by
      rw [MvPolynomial.rename_X]; simp only [segreChartAeval, MvPolynomial.aeval_X, Sum.elim_inr, φ]
      rw [segreChartHom_dehomogenize_X, InvertibleSheaf.sectionRatio_self, map_one, one_mul]
    have hR : ((projectiveSpaceChartCommRingIso R m v).hom ≫
        snd.appLE UT UY (by simp [hUY])) (MvPolynomial.X b) =
        snd.appLE _ UY hsnd_le
          ((projectiveSpaceTwistingOne R m).sectionRatio (projectiveSpaceCoordSection R m v)
            (projectiveSpaceCoordSection R m (v.succAbove b)) le_rfl) := by
      have hc := ConcreteCategory.congr_hom
        (chartCommRingIso_eq_projectiveSpaceChartHom_self R m v) (MvPolynomial.X b)
      simp only [CommRingCat.hom_ofHom, InvertibleSheaf.projectiveSpaceChartHom_X,
        ConcreteCategory.comp_apply] at hc
      change snd.appLE UT UY (by simp [hUY])
        ((projectiveSpaceChartCommRingIso R m v).hom (MvPolynomial.X b)) = _
      have heq : (projectiveSpace R m).presheaf.map
          (eqToIso (nonvanishingLocus_projectiveSpaceCoordSection R m v)).op.hom ≫
          snd.appLE ((projectiveSpaceTwistingOne R m).obj.nonvanishingLocus
            (projectiveSpaceCoordSection R m v)) UY hsnd_le =
          snd.appLE UT UY (by simp [hUY]) := by
        rw [Scheme.Hom.appLE, Scheme.Hom.appLE, ← Category.assoc, snd.naturality, Category.assoc,
          ← Functor.map_comp]; congr 2
      rw [← heq, ConcreteCategory.comp_apply, hc]
    exact hL.trans hR.symm

private theorem segreChartHom_ker_eq_span (R : Type u) [CommRing R] (n m : ℕ)
    (k : Fin (n * m + n + m + 1)) :
    RingHom.ker ((segreLineBundle R n m).projectiveSpaceChartHom R (segreCoordSection R n m) k) =
      Ideal.span {TauCeti.dehomogenize k (segreMinor R n m u₁ u₂ v₁ v₂) |
        (u₁ : Fin (n + 1)) (u₂ : Fin (n + 1)) (v₁ : Fin (m + 1)) (v₂ : Fin (m + 1))} := by
  let N := n * m + n + m
  let p₁ := projectiveSpace R n ↘ Spec (.of R)
  let p₂ := projectiveSpace R m ↘ Spec (.of R)
  let fst := pullback.fst p₁ p₂
  let snd := pullback.snd p₁ p₂
  let H := IsPullback.of_hasPullback p₁ p₂
  let u := ((segreIndexEquiv n m).symm k).1
  let v := ((segreIndexEquiv n m).symm k).2
  let UX := projectiveSpaceBasicOpen R n u
  let UT := projectiveSpaceBasicOpen R m v
  let UY := (segreLineBundle R n m).obj.nonvanishingLocus (segreCoordSection R n m k)
  let φ := (segreLineBundle R n m).projectiveSpaceChartHom R (segreCoordSection R n m) k
  let J : Ideal (MvPolynomial (Fin N) R) :=
    Ideal.span {TauCeti.dehomogenize k (segreMinor R n m u₁ u₂ v₁ v₂) |
      (u₁ : Fin (n + 1)) (u₂ : Fin (n + 1)) (v₁ : Fin (m + 1)) (v₂ : Fin (m + 1))}
  have hJle : J ≤ RingHom.ker φ := by
    rw [Ideal.span_le]
    rintro _ ⟨u₁, u₂, v₁, v₂, rfl⟩
    change φ (TauCeti.dehomogenize k (segreMinor R n m u₁ u₂ v₁ v₂)) = 0
    simp only [segreMinor_def, map_sub, map_mul, φ]
    rw [segreChartHom_dehomogenize_X, segreChartHom_dehomogenize_X,
      segreChartHom_dehomogenize_X, segreChartHom_dehomogenize_X]
    ring
  let ιk := segreChartAeval R n m k
  obtain ⟨πk, hsub⟩ := segreChartAeval_sub_mem_span R n m k
  have hUY : UY = fst ⁻¹ᵁ UX ⊓ snd ⁻¹ᵁ UT := nonvanishingLocus_segreCoordSection R n m k
  have hUX_top : UX ≤ p₁ ⁻¹ᵁ ⊤ := by simp
  have hUT_top : UT ≤ p₂ ⁻¹ᵁ ⊤ := by simp
  have hpush_Y : IsPushout (p₁.appLE ⊤ UX hUX_top) (p₂.appLE ⊤ UT hUT_top)
      (fst.appLE UX UY (by simp [hUY])) (snd.appLE UT UY (by simp [hUY])) :=
    (isIso_pushoutSection_iff (H := H) hUT_top hUX_top hUY).mp
      (isIso_pushoutSection_of_isAffineOpen H (US := ⊤) (UT := UT) (UX := UX)
        hUT_top hUX_top hUY (isAffineOpen_top _)
        (isAffineOpen_projectiveSpaceBasicOpen R m v)
        (isAffineOpen_projectiveSpaceBasicOpen R n u))
  let eR : CommRingCat.of R ≅ Γ(Spec (.of R), ⊤) := (Scheme.ΓSpecIso (.of R)).symm
  let eX := projectiveSpaceChartCommRingIso R n u
  let eT := projectiveSpaceChartCommRingIso R m v
  have hsq1 := projectiveSpace_specΓ_comp_appLE R n u hUX_top
  have hsq2 := projectiveSpace_specΓ_comp_appLE R m v hUT_top
  have hpush_poly := isPushout_mvPolynomial_sum R n m
  let hpush_Y' : IsPushout
      (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R))
      (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin m) R))
      (eX.hom ≫ fst.appLE UX UY (by simp [hUY]))
      (eT.hom ≫ snd.appLE UT UY (by simp [hUY])) :=
    hpush_Y.of_iso eR.symm eX.symm eT.symm (Iso.refl _)
      (by rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, ← hsq1,
        Iso.inv_hom_id_assoc])
      (by rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, ← hsq2,
        Iso.inv_hom_id_assoc])
      (by simp) (by simp)
  let ψ : CommRingCat.of (MvPolynomial (Fin n ⊕ Fin m) R) ⟶ Γ(pullback p₁ p₂, UY) :=
    CommRingCat.ofHom (φ.comp ιk.toRingHom)
  have hiso_ψ : IsIso ψ := by
    have huniq : ψ = (hpush_poly.isColimit.coconePointUniqueUpToIso hpush_Y'.isColimit).hom :=
      hpush_poly.hom_ext
        (by rw [segreChartHom_comp_aeval_rename_inl]
            exact (hpush_poly.isColimit.comp_coconePointUniqueUpToIso_hom
              hpush_Y'.isColimit WalkingSpan.left).symm)
        (by rw [segreChartHom_comp_aeval_rename_inr]
            exact (hpush_poly.isColimit.comp_coconePointUniqueUpToIso_hom
              hpush_Y'.isColimit WalkingSpan.right).symm)
    rw [huniq]
    exact (hpush_poly.isColimit.coconePointUniqueUpToIso hpush_Y'.isColimit).isIso_hom
  have hinj : Function.Injective (φ.comp ιk.toRingHom) :=
    (ConcreteCategory.bijective_of_isIso ψ).1
  refine le_antisymm (fun p hp ↦ ?_) hJle
  have hsub_ker : φ (p - ιk (πk p)) = 0 := hJle (hsub p)
  have hπ0 : πk p = 0 := hinj (by
    change φ (ιk (πk p)) = φ (ιk 0)
    rw [map_zero, map_zero]
    rw [map_sub, hp, zero_sub, neg_eq_zero] at hsub_ker
    exact hsub_ker)
  have hmem := hsub p
  rwa [hπ0, map_zero, sub_zero] at hmem

/-- On every standard affine chart `D₊(X_k)` of `ℙ^{n m + n + m}_R`, the kernel ideal of the
Segre embedding is generated by the dehomogenizations of all quadratic Segre minors. -/
theorem segreEmbedding_ker_comap_chartIso (R : Type u) [CommRing R] (n m : ℕ)
    (k : Fin (n * m + n + m + 1)) :
    ((segreEmbedding R n m).ker.ideal
        ⟨projectiveSpaceBasicOpen R (n * m + n + m) k,
          isAffineOpen_projectiveSpaceBasicOpen R (n * m + n + m) k⟩).comap
      (projectiveSpaceChartCommRingIso R (n * m + n + m) k).hom.hom =
      Ideal.span {TauCeti.dehomogenize k (segreMinor R n m u₁ u₂ v₁ v₂) |
        (u₁ : Fin (n + 1)) (u₂ : Fin (n + 1)) (v₁ : Fin (m + 1)) (v₂ : Fin (m + 1))} := by
  let N := n * m + n + m
  let UY := (segreLineBundle R n m).obj.nonvanishingLocus (segreCoordSection R n m k)
  let φ := (segreLineBundle R n m).projectiveSpaceChartHom R (segreCoordSection R n m) k
  have hpre : segreEmbedding R n m ⁻¹ᵁ projectiveSpaceBasicOpen R N k = UY :=
    (segreLineBundle R n m).toProjectiveSpace_preimage_basicOpen _ _ k
  have happ : (projectiveSpaceChartCommRingIso R N k).hom ≫
      (segreEmbedding R n m).appLE (projectiveSpaceBasicOpen R N k) UY hpre.ge =
      CommRingCat.ofHom φ :=
    chartCommRingIso_comp_appLE_of_resLE R (segreEmbedding R n m) k UY hpre.ge
      (CommRingCat.ofHom φ)
      ((segreLineBundle R n m).resLE_toProjectiveSpace_comp_chartIsoSpec (R := R) _ _ k)
  let e : Γ(pullback (projectiveSpace R n ↘ Spec (.of R))
      (projectiveSpace R m ↘ Spec (.of R)), UY) ⟶
      Γ(pullback (projectiveSpace R n ↘ Spec (.of R))
      (projectiveSpace R m ↘ Spec (.of R)),
        segreEmbedding R n m ⁻¹ᵁ projectiveSpaceBasicOpen R N k) :=
    (pullback (projectiveSpace R n ↘ Spec (.of R))
      (projectiveSpace R m ↘ Spec (.of R))).presheaf.map (eqToIso hpre).op.hom
  have happ_full : (projectiveSpaceChartCommRingIso R N k).hom ≫
      (segreEmbedding R n m).app (projectiveSpaceBasicOpen R N k) =
      CommRingCat.ofHom φ ≫ e := by
    have hre : (segreEmbedding R n m).appLE (projectiveSpaceBasicOpen R N k) UY hpre.ge ≫ e =
        (segreEmbedding R n m).app (projectiveSpaceBasicOpen R N k) := by
      rw [Scheme.Hom.appLE, Category.assoc, ← Functor.map_comp]
      have h0 : (homOfLE hpre.ge).op ≫ (eqToIso hpre).op.hom =
          𝟙 (Opposite.op (segreEmbedding R n m ⁻¹ᵁ projectiveSpaceBasicOpen R N k)) :=
        Subsingleton.elim _ _
      rw [h0, CategoryTheory.Functor.map_id, Category.comp_id]
    rw [← hre, ← Category.assoc, happ]
  rw [← segreChartHom_ker_eq_span R n m k]
  ext p
  rw [Ideal.mem_comap, Scheme.Hom.ker_apply, RingHom.mem_ker, RingHom.mem_ker,
    ← RingHom.comp_apply, ← CommRingCat.hom_comp, happ_full, CommRingCat.hom_comp,
    RingHom.comp_apply]
  exact map_eq_zero_iff e.hom (ConcreteCategory.bijective_of_isIso e).1

/-- If a homogeneous ideal `I` of `R[X₀, …, X_{n m + n + m}]` contains all quadratic Segre minors,
then `projQuotientGradingι I` factors through `segreEmbedding R n m` as a closed immersion over
`Spec R`. -/
theorem exists_segreFactor_of_segreMinor_mem {R : Type u} [CommRing R] {n m : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n * m + n + m + 1)) R))
    (hI : ∀ u₁ u₂ v₁ v₂, segreMinor R n m u₁ u₂ v₁ v₂ ∈ I) :
    ∃ (f : Proj I.quotientGrading ⟶
        pullback (projectiveSpace R n ↘ Spec (.of R)) (projectiveSpace R m ↘ Spec (.of R))),
      f ≫ segreEmbedding R n m = projQuotientGradingι I ∧
      IsClosedImmersion f ∧ f.IsOver (Spec (.of R)) := by
  let N := n * m + n + m
  let U : Fin (N + 1) → (projectiveSpace R N).affineOpens := fun k ↦
    ⟨projectiveSpaceBasicOpen R N k, isAffineOpen_projectiveSpaceBasicOpen R N k⟩
  have hker_le : (segreEmbedding R n m).ker ≤ (projQuotientGradingι I).ker := by
    refine Scheme.IdealSheafData.le_of_iSup_eq_top U (iSup_projectiveSpaceBasicOpen R N) fun k ↦ ?_
    have hcomap : ((segreEmbedding R n m).ker.ideal (U k)).comap
        (projectiveSpaceChartCommRingIso R N k).hom.hom ≤
        ((projQuotientGradingι I).ker.ideal (U k)).comap
          (projectiveSpaceChartCommRingIso R N k).hom.hom := by
      rw [segreEmbedding_ker_comap_chartIso, projQuotientGradingι_ker_comap_chartIso, Ideal.span_le]
      rintro _ ⟨u₁, u₂, v₁, v₂, rfl⟩
      exact Ideal.mem_map_of_mem _ (hI u₁ u₂ v₁ v₂)
    let eR := (projectiveSpaceChartCommRingIso R N k).commRingCatIsoToRingEquiv
    intro x hx
    obtain ⟨y, rfl⟩ := eR.surjective x
    exact hcomap hx
  let f := IsClosedImmersion.lift (segreEmbedding R n m) (projQuotientGradingι I) hker_le
  have hfac : f ≫ segreEmbedding R n m = projQuotientGradingι I :=
    IsClosedImmersion.lift_fac _ _ _
  have hcl : IsClosedImmersion f := by
    have h1 : IsClosedImmersion (f ≫ segreEmbedding R n m) := by
      rw [hfac]; infer_instance
    exact IsClosedImmersion.of_comp_isClosedImmersion f (segreEmbedding R n m)
  have hover : f.IsOver (Spec (.of R)) := ⟨by
    have hseg_over : segreEmbedding R n m ≫
        (projectiveSpace R (n * m + n + m) ↘ Spec (.of R)) =
        pullback (projectiveSpace R n ↘ Spec (.of R))
          (projectiveSpace R m ↘ Spec (.of R)) ↘ Spec (.of R) :=
      segreEmbedding_over R n m
    rw [← hseg_over, ← Category.assoc, hfac,
      comp_over (projQuotientGradingι I) (Spec (.of R))]⟩
  exact ⟨f, hfac, hcl, hover⟩

private theorem projectiveSpaceBaseChange_chartRing (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (n : ℕ) (i : Fin (n + 1)) :
    (chartAwayEquivMvPolynomial S n i).toRingHom.comp
      ((awayCast S (show projectiveSpaceBaseChangeGradedHom R S n
          (Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X i)) =
          Ideal.Quotient.mk (botHomIdeal S n).toIdeal (MvPolynomial.X i) by
          rw [projectiveSpaceBaseChangeGradedHom_mk, MvPolynomial.map_X])).toRingHom.comp
        ((Away.map (projectiveSpaceBaseChangeGradedHom R S n)
            (Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X i))).comp
          (chartAwayEquivMvPolynomial R n i).symm.toRingHom)) =
      MvPolynomial.map (algebraMap R S) := by
  let I₀R := botHomIdeal R n
  let I₀S := botHomIdeal S n
  let F := projectiveSpaceBaseChangeGradedHom R S n
  let xR := Ideal.Quotient.mk I₀R.toIdeal (MvPolynomial.X i)
  let xS := Ideal.Quotient.mk I₀S.toIdeal (MvPolynomial.X i)
  have hFx : F xR = xS := by
    rw [projectiveSpaceBaseChangeGradedHom_mk, MvPolynomial.map_X]
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun j ↦ ?_
  · refine Eq.trans ?_ (MvPolynomial.map_C (algebraMap R S) r).symm
    change chartAwayEquivMvPolynomial S n i (awayCast S hFx (Away.map F xR
      ((chartAwayEquivMvPolynomial R n i).symm (MvPolynomial.C r)))) =
      MvPolynomial.C (algebraMap R S r)
    have hsymm : (chartAwayEquivMvPolynomial R n i).symm (MvPolynomial.C r) =
        algebraMap R (Away I₀R.quotientGrading xR) r := by
      apply (chartAwayEquivMvPolynomial R n i).injective
      rw [AlgEquiv.apply_symm_apply, AlgEquiv.commutes]
      rfl
    rw [hsymm]
    have hmap_r : Away.map F xR (algebraMap R (Away I₀R.quotientGrading xR) r) =
        algebraMap S (Away I₀S.quotientGrading (F xR)) (algebraMap R S r) := by
      apply HomogeneousLocalization.val_injective
      have hmem :
          Ideal.Quotient.mk I₀R.toIdeal (MvPolynomial.C r) ∈ I₀R.quotientGrading (0 • 1) := by
        rw [zero_smul]
        exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (MvPolynomial.isHomogeneous_C _ r)
      have hmk : algebraMap R (Away I₀R.quotientGrading xR) r =
          Away.mk I₀R.quotientGrading (I₀R.mk_X_mem_quotientGrading i) 0 _ hmem := by
        apply HomogeneousLocalization.val_injective
        rw [Away.val_mk]
        change (algebraMap (I₀R.quotientGrading 0) (Away I₀R.quotientGrading xR)
          (algebraMap R (I₀R.quotientGrading 0) r)).val = _
        simp only [HomogeneousLocalization.algebraMap_eq, HomogeneousLocalization.fromZeroRingHom]
        exact congrArg (Localization.mk _) (Subtype.ext (pow_zero _).symm)
      rw [hmk, Away.map_mk, Away.val_mk]
      change Localization.mk (F (Ideal.Quotient.mk I₀R.toIdeal (MvPolynomial.C r))) _ =
        (algebraMap (I₀S.quotientGrading 0) (Away I₀S.quotientGrading (F xR))
          (algebraMap S (I₀S.quotientGrading 0) (algebraMap R S r))).val
      simp only [HomogeneousLocalization.algebraMap_eq, HomogeneousLocalization.fromZeroRingHom]
      exact congrArg₂ Localization.mk
        ((projectiveSpaceBaseChangeGradedHom_mk R S n (MvPolynomial.C r)).trans
          (congrArg _ (MvPolynomial.map_C (algebraMap R S) r)))
        (Subtype.ext (pow_zero _))
    rw [hmap_r, awayCast_algebraMap, AlgEquiv.commutes]
    rfl
  · refine Eq.trans ?_ (MvPolynomial.map_X (algebraMap R S) j).symm
    change chartAwayEquivMvPolynomial S n i (awayCast S hFx (Away.map F xR
      ((chartAwayEquivMvPolynomial R n i).symm (MvPolynomial.X j)))) = MvPolynomial.X j
    have hmemR : Ideal.Quotient.mk I₀R.toIdeal (MvPolynomial.X (i.succAbove j)) ∈
        I₀R.quotientGrading (1 • 1) := by
      rw [one_smul]; exact I₀R.mk_X_mem_quotientGrading (i.succAbove j)
    have hmemS : Ideal.Quotient.mk I₀S.toIdeal (MvPolynomial.X (i.succAbove j)) ∈
        I₀S.quotientGrading (1 • 1) := by
      rw [one_smul]; exact I₀S.mk_X_mem_quotientGrading (i.succAbove j)
    have hsymm : (chartAwayEquivMvPolynomial R n i).symm (MvPolynomial.X j) =
        Away.mk I₀R.quotientGrading (I₀R.mk_X_mem_quotientGrading i) 1
          (Ideal.Quotient.mk I₀R.toIdeal (MvPolynomial.X (i.succAbove j))) hmemR := by
      apply (chartAwayEquivMvPolynomial R n i).injective
      rw [AlgEquiv.apply_symm_apply, chartAwayEquivMvPolynomial_mk, TauCeti.dehomogenize_X,
        Fin.insertNth_apply_succAbove]
    rw [hsymm, Away.map_mk,
      away_mk_eq_of_eq S hFx (F.map_mem (I₀R.mk_X_mem_quotientGrading i))
        (I₀S.mk_X_mem_quotientGrading i) 1
        ((projectiveSpaceBaseChangeGradedHom_mk R S n (MvPolynomial.X (i.succAbove j))).trans
          (congrArg _ (MvPolynomial.map_X (algebraMap R S) (i.succAbove j))))
        (F.map_mem hmemR) hmemS,
      chartAwayEquivMvPolynomial_mk, TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove]

/-- Standard-chart compatibility for `projectiveSpaceBaseChange R S n`. -/
theorem projectiveSpaceBaseChange_resLE_chartIso (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (n : ℕ) (i : Fin (n + 1)) :
    (projectiveSpaceBaseChange R S n).resLE (projectiveSpaceBasicOpen R n i)
        (projectiveSpaceBasicOpen S n i)
        (projectiveSpaceBaseChange_preimage_basicOpen R S n i).ge ≫
      (projectiveSpaceChartIsoSpec R n i).hom =
      (projectiveSpaceChartIsoSpec S n i).hom ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap R S))) := by
  let I₀R := botHomIdeal R n
  let I₀S := botHomIdeal S n
  let F := projectiveSpaceBaseChangeGradedHom R S n
  have hF := HomogeneousIdeal.irrelevant_le_map_of_isBaseChange _ _
    (projectiveSpaceBaseChangeGradedHom_algebraMap R S n)
    (isBaseChange_projectiveSpaceBaseChangeGradedHom R S n)
  let xR := Ideal.Quotient.mk I₀R.toIdeal (MvPolynomial.X i)
  let xS := Ideal.Quotient.mk I₀S.toIdeal (MvPolynomial.X i)
  have hFx : F xR = xS := by
    rw [projectiveSpaceBaseChangeGradedHom_mk, MvPolynomial.map_X]
  let UR := projectiveSpaceBasicOpen R n i
  let US := projectiveSpaceBasicOpen S n i
  let isoR : (UR : Scheme.{u}) ≅ Spec (.of (Away I₀R.quotientGrading xR)) :=
    Proj.basicOpenIsoSpec I₀R.quotientGrading xR (I₀R.mk_X_mem_quotientGrading i) Nat.one_pos
  let isoS : (US : Scheme.{u}) ≅ Spec (.of (Away I₀S.quotientGrading xS)) :=
    Proj.basicOpenIsoSpec I₀S.quotientGrading xS (I₀S.mk_X_mem_quotientGrading i) Nat.one_pos
  let awayιR : Spec (.of (Away I₀R.quotientGrading xR)) ⟶ projectiveSpace R n :=
    Proj.awayι I₀R.quotientGrading xR (I₀R.mk_X_mem_quotientGrading i) Nat.one_pos
  have : Mono awayιR :=
    inferInstanceAs (Mono (Proj.awayι I₀R.quotientGrading xR _ Nat.one_pos))
  have hkey : isoS.inv ≫
      (projectiveSpaceBaseChange R S n).resLE UR US
        (projectiveSpaceBaseChange_preimage_basicOpen R S n i).ge ≫ isoR.hom =
      Spec.map (CommRingCat.ofHom ((awayCast S hFx).toRingHom.comp (Away.map F xR))) := by
    rw [← cancel_mono awayιR, CommRingCat.ofHom_comp, Spec.map_comp]
    have hιR : isoR.inv ≫ UR.ι = awayιR :=
      Proj.basicOpenIsoSpec_inv_ι I₀R.quotientGrading xR
        (I₀R.mk_X_mem_quotientGrading i) Nat.one_pos
    have hιS : isoS.inv ≫ US.ι =
        Proj.awayι I₀S.quotientGrading xS (I₀S.mk_X_mem_quotientGrading i) Nat.one_pos :=
      Proj.basicOpenIsoSpec_inv_ι I₀S.quotientGrading xS
        (I₀S.mk_X_mem_quotientGrading i) Nat.one_pos
    have hlhs : (isoS.inv ≫
        (projectiveSpaceBaseChange R S n).resLE UR US
          (projectiveSpaceBaseChange_preimage_basicOpen R S n i).ge ≫ isoR.hom) ≫ awayιR =
        Proj.awayι I₀S.quotientGrading xS (I₀S.mk_X_mem_quotientGrading i) Nat.one_pos ≫
          projectiveSpaceBaseChange R S n := by
      rw [← hιR, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
        Scheme.Hom.resLE_comp_ι, ← Category.assoc, hιS]
      rfl
    have hrhs : Spec.map (CommRingCat.ofHom (awayCast S hFx).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Away.map F xR)) ≫ awayιR =
        Proj.awayι I₀S.quotientGrading xS (I₀S.mk_X_mem_quotientGrading i) Nat.one_pos ≫
          projectiveSpaceBaseChange R S n := by
      change Spec.map (CommRingCat.ofHom (awayCast S hFx).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Away.map F xR)) ≫
        Proj.awayι I₀R.quotientGrading xR (I₀R.mk_X_mem_quotientGrading i) Nat.one_pos =
        Proj.awayι I₀S.quotientGrading xS (I₀S.mk_X_mem_quotientGrading i) Nat.one_pos ≫
        Proj.map F hF
      rw [← Proj.awayι_comp_map F hF Nat.one_pos xR (I₀R.mk_X_mem_quotientGrading i),
        ← Category.assoc, awayCast_comp_awayι S hFx (F.map_mem (I₀R.mk_X_mem_quotientGrading i))
          Nat.one_pos]
    rw [hlhs, Category.assoc, hrhs]
  have hchartR : (projectiveSpaceChartIsoSpec R n i).hom =
      isoR.hom ≫ Spec.map (CommRingCat.ofHom (chartAwayEquivMvPolynomial R n i).symm.toRingHom) :=
    rfl
  have hchartS : (projectiveSpaceChartIsoSpec S n i).inv =
      Spec.map (CommRingCat.ofHom (chartAwayEquivMvPolynomial S n i).toRingHom) ≫ isoS.inv := rfl
  change (projectiveSpaceBaseChange R S n).resLE UR US
      (projectiveSpaceBaseChange_preimage_basicOpen R S n i).ge ≫
    (projectiveSpaceChartIsoSpec R n i).hom =
    (projectiveSpaceChartIsoSpec S n i).hom ≫ _
  rw [← Iso.inv_comp_eq, hchartR, hchartS, Category.assoc]
  have hkey' := congrArg (· ≫ Spec.map (CommRingCat.ofHom
    (chartAwayEquivMvPolynomial R n i).symm.toRingHom)) hkey
  simp only [Category.assoc] at hkey'
  rw [hkey', ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  rw [CommRingCat.hom_comp, CommRingCat.hom_comp, CommRingCat.hom_ofHom, CommRingCat.hom_ofHom,
    CommRingCat.hom_ofHom, RingHom.comp_assoc]
  exact projectiveSpaceBaseChange_chartRing R S n i

/-- Base change of `projectiveSpace R n` pulls back `𝒪_{ℙⁿ_R}(1)` to `𝒪_{ℙⁿ_S}(1)` in `Pic`. -/
theorem pullback_projectiveSpaceBaseChange_twistingOne (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (n : ℕ) :
    LineBundleClass.pullback (projectiveSpaceBaseChange R S n)
        (LineBundleClass.mk (projectiveSpaceTwistingOne R n)) =
      LineBundleClass.mk (projectiveSpaceTwistingOne S n) := by
  let 𝒜R := TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)
  let 𝒜S := TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin (n + 1) → S)
  let eR := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))
  let eS := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun S (Fin (n + 1)))
  let eb := ((Pi.basisFun R (Fin (n + 1))).baseChange S).equivFun
  let F₁ := TauCeti.GradedAlgebra.baseChangeMap S 𝒜R
  let F₂ := (TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom
    (R := R) (S := S) (M := Fin (n + 1) → R)).toGradedRingHom
  let F₃ := SymmetricAlgebra.gradedMap S eb.toLinearMap
  let F : 𝒜R →+*ᵍ 𝒜S := F₃.comp (F₂.comp F₁)
  have hF₁ := HomogeneousIdeal.irrelevant_le_map_baseChangeMap S 𝒜R
  have hF₂ := HomogeneousIdeal.irrelevant_le_map_of_surjective F₂
    TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom_rightInverse.surjective
  have hF₃ := HomogeneousIdeal.irrelevant_le_map_of_surjective F₃ <| fun z ↦
    ⟨SymmetricAlgebra.gradedMap S eb.symm.toLinearMap z, by
      dsimp only [F₃]; rw [SymmetricAlgebra.gradedMap_apply, SymmetricAlgebra.gradedMap_apply]
      exact SymmetricAlgebra.map_leftInverse (R := S) eb.apply_symm_apply z⟩
  have hF := HomogeneousIdeal.irrelevant_le_map_comp
    (HomogeneousIdeal.irrelevant_le_map_comp hF₁ hF₂) hF₃
  let πP : Proj 𝒜S ⟶ Proj 𝒜R := Proj.map F hF
  have hcomm : projectiveSpaceBaseChange R S n = eS.inv ≫ πP ≫ eR.hom := by
    have heS : eS.inv = Proj.map (symmetricToQuotientBotGradedHom (Pi.basisFun S (Fin (n + 1))))
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (quotientBotGradedHom_leftInverse (Pi.basisFun S (Fin (n + 1)))).surjective) :=
      Proj.mapIso_inv _ _ _ _
    have heR : eR.hom = Proj.map (quotientBotToSymmetricGradedHom (Pi.basisFun R (Fin (n + 1))))
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (quotientBotGradedHom_rightInverse (Pi.basisFun R (Fin (n + 1)))).surjective) :=
      Proj.mapIso_hom _ _ _ _
    rw [heS, heR]
    change Proj.map (projectiveSpaceBaseChangeGradedHom R S n) _ =
      Proj.map _ _ ≫ Proj.map F hF ≫ Proj.map _ _
    rw [← Proj.map_comp, ← Proj.map_comp]; refine Proj.map_congr ?_ _ _
    ext x; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change projectiveSpaceBaseChangeGradedHom R S n
        (Ideal.Quotient.mk (botHomIdeal R n).toIdeal p) =
      symmetricToQuotientBotGradedHom (Pi.basisFun S (Fin (n + 1)))
        (F (quotientBotToSymmetricGradedHom (Pi.basisFun R (Fin (n + 1)))
          (Ideal.Quotient.mk (botHomIdeal R n).toIdeal p)))
    have hcomp : ((symmetricToQuotientBotGradedHom (Pi.basisFun S (Fin (n + 1)))).toRingHom.comp
        (F.toRingHom.comp
          ((quotientBotToSymmetricGradedHom (Pi.basisFun R (Fin (n + 1)))).toRingHom.comp
            (Ideal.Quotient.mk (botHomIdeal R n).toIdeal)))) =
        (Ideal.Quotient.mk (botHomIdeal S n).toIdeal).comp (MvPolynomial.map (algebraMap R S)) := by
      refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun i ↦ ?_
      · simp only [RingHom.comp_apply, MvPolynomial.map_C]
        have hqR : quotientBotToSymmetricGradedHom (Pi.basisFun R (Fin (n + 1)))
            (Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.C r)) =
            algebraMap R (SymmetricAlgebra R (Fin (n + 1) → R)) r := by
          change (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin (n + 1)))).symm
            (MvPolynomial.C r) = _
          rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
        have hFR : F (algebraMap R (SymmetricAlgebra R (Fin (n + 1) → R)) r) =
            algebraMap S (SymmetricAlgebra S (Fin (n + 1) → S)) (algebraMap R S r) := by
          dsimp only [F, F₃, F₂, F₁]
          rw [GradedRingHom.comp_apply, GradedRingHom.comp_apply,
            TauCeti.GradedAlgebra.baseChangeMap_apply, SymmetricAlgebra.gradedMap_apply]
          change SymmetricAlgebra.map S eb.toLinearMap
            (TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom
              ((1 : S) ⊗ₜ[R] algebraMap R (SymmetricAlgebra R (Fin (n + 1) → R)) r)) = _
          rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
            Algebra.smul_def, mul_one, TensorProduct.scalarTensorGradedAlgHom_apply,
            _root_.SymmetricAlgebra.scalarTensorBialgEquiv_tmul_one, AlgHom.commutes]
        have hqS : symmetricToQuotientBotGradedHom (Pi.basisFun S (Fin (n + 1)))
            (algebraMap S (SymmetricAlgebra S (Fin (n + 1) → S)) (algebraMap R S r)) =
            Ideal.Quotient.mk (botHomIdeal S n).toIdeal (MvPolynomial.C (algebraMap R S r)) := by
          change Ideal.Quotient.mk (botHomIdeal S n).toIdeal
            (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun S (Fin (n + 1)))
              (algebraMap S (SymmetricAlgebra S (Fin (n + 1) → S)) (algebraMap R S r))) = _
          rw [AlgEquiv.commutes, MvPolynomial.algebraMap_eq]
        change symmetricToQuotientBotGradedHom (Pi.basisFun S (Fin (n + 1)))
          (F (quotientBotToSymmetricGradedHom (Pi.basisFun R (Fin (n + 1)))
            (Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.C r)))) = _
        rw [hqR, hFR, hqS]
      · simp only [RingHom.comp_apply, MvPolynomial.map_X]
        have hqR : quotientBotToSymmetricGradedHom (Pi.basisFun R (Fin (n + 1)))
            (Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X i)) =
            SymmetricAlgebra.ι R (Fin (n + 1) → R) (Pi.single i 1) := by
          apply (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin (n + 1)))).injective
          change SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin (n + 1)))
            ((SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin (n + 1)))).symm
              (MvPolynomial.X i)) = _
          rw [AlgEquiv.apply_symm_apply, SymmetricAlgebra.equivMvPolynomial_ι,
            ← Pi.basisFun_apply R (Fin (n + 1)) i, Module.Basis.constr_basis]
        have hFR : F (SymmetricAlgebra.ι R (Fin (n + 1) → R) (Pi.single i 1)) =
            SymmetricAlgebra.ι S (Fin (n + 1) → S) (Pi.single i 1) := by
          dsimp only [F, F₃, F₂, F₁]
          rw [GradedRingHom.comp_apply, GradedRingHom.comp_apply,
            TauCeti.GradedAlgebra.baseChangeMap_apply, SymmetricAlgebra.gradedMap_apply]
          change SymmetricAlgebra.map S eb.toLinearMap
            (TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom
              ((1 : S) ⊗ₜ[R] SymmetricAlgebra.ι R (Fin (n + 1) → R) (Pi.single i 1))) = _
          rw [TensorProduct.scalarTensorGradedAlgHom_apply,
            _root_.SymmetricAlgebra.scalarTensorBialgEquiv_tmul_ι, SymmetricAlgebra.map_apply_ι]
          congr 1
          rw [← Pi.basisFun_apply R (Fin (n + 1)) i, ← Pi.basisFun_apply S (Fin (n + 1)) i,
            ← Module.Basis.baseChange_apply]
          ext j
          rw [LinearEquiv.coe_coe, Module.Basis.equivFun_self, Pi.basisFun_apply, Pi.single_apply]
          by_cases h : j = i
          · subst h; simp
          · simp [h, Ne.symm h]
        have hqS : symmetricToQuotientBotGradedHom (Pi.basisFun S (Fin (n + 1)))
            (SymmetricAlgebra.ι S (Fin (n + 1) → S) (Pi.single i 1)) =
            Ideal.Quotient.mk (botHomIdeal S n).toIdeal (MvPolynomial.X i) := by
          change Ideal.Quotient.mk (botHomIdeal S n).toIdeal
            (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun S (Fin (n + 1)))
              (SymmetricAlgebra.ι S (Fin (n + 1) → S) (Pi.single i 1))) = _
          rw [SymmetricAlgebra.equivMvPolynomial_ι, ← Pi.basisFun_apply S (Fin (n + 1)) i,
            Module.Basis.constr_basis]
        change symmetricToQuotientBotGradedHom (Pi.basisFun S (Fin (n + 1)))
          (F (quotientBotToSymmetricGradedHom (Pi.basisFun R (Fin (n + 1)))
            (Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X i)))) = _
        rw [hqR, hFR, hqS]
    exact (projectiveSpaceBaseChangeGradedHom_mk R S n p).trans (RingHom.congr_fun hcomp p).symm
  have htwist : LineBundleClass.pullback πP (LineBundleClass.mk (symTwistingOne R _)) =
      LineBundleClass.mk (symTwistingOne S _) := by
    have hisoF : IsIso (Proj.pullbackTwistingSheafMap F hF 1) :=
      TauCeti.SymmetricAlgebra.isIso_pullbackTwistingSheafMap F hF 1
    rw [LineBundleClass.pullback_mk]; exact LineBundleClass.mk_eq_mk_iff.mpr
      ⟨@asIso _ _ _ _ (Proj.pullbackTwistingSheafMap F hF 1) hisoF⟩
  rw [projectiveSpaceTwistingOne_def, projectiveSpaceTwistingOne_def,
    ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, hcomm]
  change LineBundleClass.pullback (eS.inv ≫ πP ≫ eR.hom)
      (LineBundleClass.pullback eR.inv (LineBundleClass.mk (symTwistingOne R _))) =
    LineBundleClass.pullback eS.inv (LineBundleClass.mk (symTwistingOne S _))
  rw [LineBundleClass.pullback_comp, Category.assoc, Category.assoc, eR.hom_inv_id,
    Category.comp_id, ← LineBundleClass.pullback_comp, htwist]

private lemma projectiveSpaceBaseChange_sectionRatio (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (d : ℕ) (i i' : Fin (d + 1)) :
    (projectiveSpaceBaseChange R S d).appLE
      ((projectiveSpaceTwistingOne R d).obj.nonvanishingLocus (projectiveSpaceCoordSection R d i))
      ((projectiveSpaceTwistingOne S d).obj.nonvanishingLocus (projectiveSpaceCoordSection S d i))
      (by rw [nonvanishingLocus_projectiveSpaceCoordSection,
        nonvanishingLocus_projectiveSpaceCoordSection,
        projectiveSpaceBaseChange_preimage_basicOpen])
      ((projectiveSpaceTwistingOne R d).sectionRatio
        (projectiveSpaceCoordSection R d i) (projectiveSpaceCoordSection R d i') le_rfl) =
    (projectiveSpaceTwistingOne S d).sectionRatio
      (projectiveSpaceCoordSection S d i) (projectiveSpaceCoordSection S d i') le_rfl := by
  by_cases hii' : i' = i
  · subst hii'; simp [InvertibleSheaf.sectionRatio_self]
  · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hii'
    have hchart_bc : (projectiveSpaceChartCommRingIso R d i).hom ≫
        (projectiveSpaceBaseChange R S d).appLE (projectiveSpaceBasicOpen R d i)
          (projectiveSpaceBasicOpen S d i)
          (projectiveSpaceBaseChange_preimage_basicOpen R S d i).ge =
        CommRingCat.ofHom (MvPolynomial.map (algebraMap R S)) ≫
          (projectiveSpaceChartCommRingIso S d i).hom := by
      have h1 := congrArg (fun g : (projectiveSpaceBasicOpen S d i : Scheme.{u}) ⟶
          Spec (.of (MvPolynomial (Fin d) R)) ↦
          (Scheme.ΓSpecIso (.of (MvPolynomial (Fin d) R))).inv ≫ g.appTop ≫
          (projectiveSpaceBasicOpen S d i).topIso.hom)
        (projectiveSpaceBaseChange_resLE_chartIso R S d i)
      simp only [Scheme.Hom.comp_appTop, Category.assoc] at h1
      rw [← Scheme.ΓSpecIso_inv_naturality_assoc, ← topIso_hom_comp_appLE] at h1; exact h1
    have hR' := ConcreteCategory.congr_hom
      (chartCommRingIso_eq_projectiveSpaceChartHom_self R d i) (MvPolynomial.X a)
    have hS' := ConcreteCategory.congr_hom
      (chartCommRingIso_eq_projectiveSpaceChartHom_self S d i) (MvPolynomial.X a)
    simp only [CommRingCat.hom_ofHom, InvertibleSheaf.projectiveSpaceChartHom_X,
      ConcreteCategory.comp_apply] at hR' hS'
    have hnat : (projectiveSpace R d).presheaf.map
        (eqToIso (nonvanishingLocus_projectiveSpaceCoordSection R d i)).op.hom ≫
        (projectiveSpaceBaseChange R S d).appLE _ _
          (by rw [nonvanishingLocus_projectiveSpaceCoordSection,
            nonvanishingLocus_projectiveSpaceCoordSection,
            projectiveSpaceBaseChange_preimage_basicOpen]) =
        (projectiveSpaceBaseChange R S d).appLE (projectiveSpaceBasicOpen R d i)
          (projectiveSpaceBasicOpen S d i)
          (projectiveSpaceBaseChange_preimage_basicOpen R S d i).ge ≫
        (projectiveSpace S d).presheaf.map
          (eqToIso (nonvanishingLocus_projectiveSpaceCoordSection S d i)).op.hom := by
      rw [Scheme.Hom.appLE, Scheme.Hom.appLE,
        (projectiveSpaceBaseChange R S d).naturality_assoc, ← Functor.map_comp,
        Category.assoc, ← Functor.map_comp]; congr 2
    have h2 := ConcreteCategory.congr_hom
      (congrArg ((projectiveSpaceChartCommRingIso R d i).hom ≫ ·) hnat) (MvPolynomial.X a)
    simp only [ConcreteCategory.comp_apply] at h2; rw [hR'] at h2; rw [h2]
    have h3 := ConcreteCategory.congr_hom (congrArg (· ≫ (projectiveSpace S d).presheaf.map
      (eqToIso (nonvanishingLocus_projectiveSpaceCoordSection S d i)).op.hom)
      hchart_bc) (MvPolynomial.X a)
    simp only [ConcreteCategory.comp_apply, CommRingCat.hom_ofHom, MvPolynomial.map_X] at h3
    rw [h3]; exact hS'

/-- The Segre embedding commutes with base change along `algebraMap R S`. -/
theorem segreBaseChange_comp_segreEmbedding (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (n m : ℕ) :
    let p₁R := projectiveSpace R n ↘ Spec (.of R)
    let p₂R := projectiveSpace R m ↘ Spec (.of R)
    let p₁S := projectiveSpace S n ↘ Spec (.of S)
    let p₂S := projectiveSpace S m ↘ Spec (.of S)
    let π₁₂ : pullback p₁S p₂S ⟶ pullback p₁R p₂R :=
      pullback.lift (pullback.fst p₁S p₂S ≫ projectiveSpaceBaseChange R S n)
        (pullback.snd p₁S p₂S ≫ projectiveSpaceBaseChange R S m) (by
          rw [Category.assoc, (isPullback_projectiveSpaceBaseChange R S n).w,
            Category.assoc, (isPullback_projectiveSpaceBaseChange R S m).w,
            pullback.condition_assoc])
    π₁₂ ≫ segreEmbedding R n m =
      segreEmbedding S n m ≫ projectiveSpaceBaseChange R S (n * m + n + m) := by
  intro p₁R p₂R p₁S p₂S π₁₂
  let N := n * m + n + m
  let Y_S := pullback p₁S p₂S
  let Y_R := pullback p₁R p₂R
  let UYS : Fin (N + 1) → Y_S.Opens := fun k ↦
    (segreLineBundle S n m).obj.nonvanishingLocus (segreCoordSection S n m k)
  have hcov : ⨆ k, UYS k = ⊤ :=
    InvertibleSheaf.isGeneratingSectionFamily_iff.mp
      (isGeneratingSectionFamily_segreCoordSection S n m)
  refine Scheme.hom_ext_of_forall _ _ fun x ↦ ?_
  obtain ⟨k, hkx⟩ := Opens.mem_iSup.mp (hcov.symm ▸ Opens.mem_top x)
  refine ⟨UYS k, hkx, ?_⟩
  let u := ((segreIndexEquiv n m).symm k).1
  let v := ((segreIndexEquiv n m).symm k).2
  let UYR := (segreLineBundle R n m).obj.nonvanishingLocus (segreCoordSection R n m k)
  have hπ_pre : UYS k ≤ π₁₂ ⁻¹ᵁ UYR := by
    change (segreLineBundle S n m).obj.nonvanishingLocus (segreCoordSection S n m k) ≤
      π₁₂ ⁻¹ᵁ (segreLineBundle R n m).obj.nonvanishingLocus (segreCoordSection R n m k)
    rw [nonvanishingLocus_segreCoordSection, nonvanishingLocus_segreCoordSection,
      Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage]
    change _ ≤ (π₁₂ ≫ pullback.fst p₁R p₂R) ⁻¹ᵁ _ ⊓ (π₁₂ ≫ pullback.snd p₁R p₂R) ⁻¹ᵁ _
    rw [pullback.lift_fst, pullback.lift_snd, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage,
      projectiveSpaceBaseChange_preimage_basicOpen, projectiveSpaceBaseChange_preimage_basicOpen]
  have hsegR_pre : UYR ≤ segreEmbedding R n m ⁻¹ᵁ projectiveSpaceBasicOpen R N k := by
    rw [segreEmbedding_def, (segreLineBundle R n m).toProjectiveSpace_preimage_basicOpen]
  have hsegS_pre : UYS k ≤ segreEmbedding S n m ⁻¹ᵁ projectiveSpaceBasicOpen S N k := by
    rw [segreEmbedding_def, (segreLineBundle S n m).toProjectiveSpace_preimage_basicOpen]
  have hf_le : UYS k ≤ (π₁₂ ≫ segreEmbedding R n m) ⁻¹ᵁ projectiveSpaceBasicOpen R N k := by
    rw [Scheme.Hom.comp_preimage]; exact hπ_pre.trans (π₁₂.preimage_mono hsegR_pre)
  have hg_le : UYS k ≤ (segreEmbedding S n m ≫ projectiveSpaceBaseChange R S N) ⁻¹ᵁ
      projectiveSpaceBasicOpen R N k := by
    rw [Scheme.Hom.comp_preimage, projectiveSpaceBaseChange_preimage_basicOpen]; exact hsegS_pre
  have hres_eq : (π₁₂ ≫ segreEmbedding R n m).resLE (projectiveSpaceBasicOpen R N k) (UYS k) hf_le =
      (segreEmbedding S n m ≫ projectiveSpaceBaseChange R S N).resLE
        (projectiveSpaceBasicOpen R N k) (UYS k) hg_le := by
    rw [← cancel_mono (projectiveSpaceChartIsoSpec R N k).hom]
    have hL : (π₁₂ ≫ segreEmbedding R n m).resLE (projectiveSpaceBasicOpen R N k) (UYS k) hf_le ≫
        (projectiveSpaceChartIsoSpec R N k).hom =
        (UYS k).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (((π₁₂.appLE UYR (UYS k) hπ_pre).hom).comp
          ((segreLineBundle R n m).projectiveSpaceChartHom R (segreCoordSection R n m) k))) := by
      have h1 : (π₁₂ ≫ segreEmbedding R n m).resLE (projectiveSpaceBasicOpen R N k) (UYS k) hf_le =
          π₁₂.resLE UYR (UYS k) hπ_pre ≫
            (segreEmbedding R n m).resLE (projectiveSpaceBasicOpen R N k) UYR hsegR_pre := by
        rw [← cancel_mono (projectiveSpaceBasicOpen R N k).ι, Category.assoc,
          Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι_assoc]
      have hsegR_chart : (segreEmbedding R n m).resLE (projectiveSpaceBasicOpen R N k) UYR
            hsegR_pre ≫ (projectiveSpaceChartIsoSpec R N k).hom =
          UYR.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ((segreLineBundle R n m).projectiveSpaceChartHom
            R (segreCoordSection R n m) k)) :=
        (segreLineBundle R n m).resLE_toProjectiveSpace_comp_chartIsoSpec (R := R) _ _ k
      rw [h1, Category.assoc, hsegR_chart, ← Category.assoc, ← Scheme.Opens.toSpecΓ_SpecMap_appLE,
        Category.assoc, ← Spec.map_comp, CommRingCat.ofHom_comp]; rfl
    have hR : (segreEmbedding S n m ≫ projectiveSpaceBaseChange R S N).resLE
        (projectiveSpaceBasicOpen R N k) (UYS k) hg_le ≫
        (projectiveSpaceChartIsoSpec R N k).hom =
        (UYS k).toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (((segreLineBundle S n m).projectiveSpaceChartHom S (segreCoordSection S n m) k).comp
            (MvPolynomial.map (algebraMap R S)))) := by
      have h1 : (segreEmbedding S n m ≫ projectiveSpaceBaseChange R S N).resLE
          (projectiveSpaceBasicOpen R N k) (UYS k) hg_le =
          (segreEmbedding S n m).resLE (projectiveSpaceBasicOpen S N k) (UYS k) hsegS_pre ≫
          (projectiveSpaceBaseChange R S N).resLE (projectiveSpaceBasicOpen R N k)
            (projectiveSpaceBasicOpen S N k)
            (projectiveSpaceBaseChange_preimage_basicOpen R S N k).ge := by
        rw [← cancel_mono (projectiveSpaceBasicOpen R N k).ι, Category.assoc,
          Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι_assoc]
      have hsegS_chart : (segreEmbedding S n m).resLE (projectiveSpaceBasicOpen S N k) (UYS k)
            hsegS_pre ≫ (projectiveSpaceChartIsoSpec S N k).hom =
          (UYS k).toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            ((segreLineBundle S n m).projectiveSpaceChartHom S (segreCoordSection S n m) k)) :=
        (segreLineBundle S n m).resLE_toProjectiveSpace_comp_chartIsoSpec (R := S) _ _ k
      rw [h1, Category.assoc, projectiveSpaceBaseChange_resLE_chartIso, ← Category.assoc,
        hsegS_chart, Category.assoc, ← Spec.map_comp, CommRingCat.ofHom_comp]
    rw [hL, hR]; congr 2; apply CommRingCat.hom_ext
    rw [CommRingCat.hom_ofHom, CommRingCat.hom_ofHom]
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun j ↦ ?_
    · change (π₁₂.appLE UYR (UYS k) hπ_pre)
        ((segreLineBundle R n m).projectiveSpaceChartHom R (segreCoordSection R n m) k
          (MvPolynomial.C r)) =
        (segreLineBundle S n m).projectiveSpaceChartHom S (segreCoordSection S n m) k
          (MvPolynomial.map (algebraMap R S) (MvPolynomial.C r))
      have hover : π₁₂ ≫ (Y_R ↘ Spec (.of R)) =
          (Y_S ↘ Spec (.of S)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
        change π₁₂ ≫ (pullback.snd p₁R p₂R ≫ p₂R) =
          (pullback.snd p₁S p₂S ≫ p₂S) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))
        rw [← Category.assoc, pullback.lift_snd, Category.assoc,
          (isPullback_projectiveSpaceBaseChange R S m).w, Category.assoc]
      let : Y_S.Over (Spec (.of R)) :=
        ⟨(Y_S ↘ Spec (.of S)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))⟩
      have : π₁₂.IsOver (Spec (.of R)) := ⟨hover⟩
      rw [MvPolynomial.map_C, InvertibleSheaf.projectiveSpaceChartHom_C,
        InvertibleSheaf.projectiveSpaceChartHom_C, Scheme.Hom.appLE, ConcreteCategory.comp_apply,
        Scheme.Modules.app_baseRingToStructurePresheaf R π₁₂ UYR r]
      have hnat := ConcreteCategory.congr_hom
        ((Y_S.baseRingToStructurePresheaf R).naturality (homOfLE hπ_pre).op) r
      simp only [Functor.const_obj_map, ConcreteCategory.comp_apply] at hnat; rw [← hnat]
      exact (Y_S.baseRingToStructurePresheaf_app_algebraMap (R := R) (S := S) rfl (UYS k) r).symm
    · change (π₁₂.appLE UYR (UYS k) hπ_pre)
        ((segreLineBundle R n m).projectiveSpaceChartHom R (segreCoordSection R n m) k
          (MvPolynomial.X j)) =
        (segreLineBundle S n m).projectiveSpaceChartHom S (segreCoordSection S n m) k
          (MvPolynomial.map (algebraMap R S) (MvPolynomial.X j))
      rw [MvPolynomial.map_X]
      let uv' := (segreIndexEquiv n m).symm (k.succAbove j)
      have hX_dehom (T : Type u) [CommRing T] : (MvPolynomial.X j : MvPolynomial (Fin N) T) =
          TauCeti.dehomogenize k (MvPolynomial.X (segreIndexEquiv n m (uv'.1, uv'.2))) := by
        rw [Equiv.apply_symm_apply, TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove]
      rw [hX_dehom R, hX_dehom S, segreChartHom_dehomogenize_X, segreChartHom_dehomogenize_X,
        map_mul]
      have happLE_eq : ∀ {Z : Scheme.{u}} {f g : Y_S ⟶ Z} (h : f = g) {V : Z.Opens}
          {h1 : UYS k ≤ f ⁻¹ᵁ V} {h2 : UYS k ≤ g ⁻¹ᵁ V},
          f.appLE V (UYS k) h1 = g.appLE V (UYS k) h2 := by rintro _ f _ rfl _ _ _; rfl
      have h1 : (π₁₂.appLE UYR (UYS k) hπ_pre) ((pullback.fst p₁R p₂R).appLE _ UYR
          (by rw [nonvanishingLocus_projectiveSpaceCoordSection]
              exact (nonvanishingLocus_segreCoordSection R n m k).le.trans inf_le_left)
          ((projectiveSpaceTwistingOne R n).sectionRatio (projectiveSpaceCoordSection R n u)
            (projectiveSpaceCoordSection R n uv'.1) le_rfl)) =
          (pullback.fst p₁S p₂S).appLE _ (UYS k)
            (by rw [nonvanishingLocus_projectiveSpaceCoordSection]
                exact (nonvanishingLocus_segreCoordSection S n m k).le.trans inf_le_left)
            ((projectiveSpaceTwistingOne S n).sectionRatio (projectiveSpaceCoordSection S n u)
              (projectiveSpaceCoordSection S n uv'.1) le_rfl) := by
        rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE,
          ← projectiveSpaceBaseChange_sectionRatio R S n u uv'.1,
          ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
        exact ConcreteCategory.congr_hom (happLE_eq (pullback.lift_fst _ _ _)) _
      have h2 : (π₁₂.appLE UYR (UYS k) hπ_pre) ((pullback.snd p₁R p₂R).appLE _ UYR
          (by rw [nonvanishingLocus_projectiveSpaceCoordSection]
              exact (nonvanishingLocus_segreCoordSection R n m k).le.trans inf_le_right)
          ((projectiveSpaceTwistingOne R m).sectionRatio (projectiveSpaceCoordSection R m v)
            (projectiveSpaceCoordSection R m uv'.2) le_rfl)) =
          (pullback.snd p₁S p₂S).appLE _ (UYS k)
            (by rw [nonvanishingLocus_projectiveSpaceCoordSection]
                exact (nonvanishingLocus_segreCoordSection S n m k).le.trans inf_le_right)
            ((projectiveSpaceTwistingOne S m).sectionRatio (projectiveSpaceCoordSection S m v)
              (projectiveSpaceCoordSection S m uv'.2) le_rfl) := by
        rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE,
          ← projectiveSpaceBaseChange_sectionRatio R S m v uv'.2,
          ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
        exact ConcreteCategory.congr_hom (happLE_eq (pullback.lift_snd _ _ _)) _
      rw [h1, h2]
  rw [← Scheme.Hom.resLE_comp_ι (f := π₁₂ ≫ segreEmbedding R n m)
      (U := projectiveSpaceBasicOpen R N k) (V := UYS k) hf_le,
    ← Scheme.Hom.resLE_comp_ι (f := segreEmbedding S n m ≫ projectiveSpaceBaseChange R S N)
      (U := projectiveSpaceBasicOpen R N k) (V := UYS k) hg_le, hres_eq]

/-- Base change of `Proj I.quotientGrading` composes with the Segre factorization. -/
theorem segreFactor_baseChange {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {n m : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n * m + n + m + 1)) R))
    (fR : Proj I.quotientGrading ⟶
      pullback (projectiveSpace R n ↘ Spec (.of R)) (projectiveSpace R m ↘ Spec (.of R)))
    (hfR : fR ≫ segreEmbedding R n m = projQuotientGradingι I)
    (fS : Proj (homogeneousIdealBaseChange R S I).quotientGrading ⟶
      pullback (projectiveSpace S n ↘ Spec (.of S)) (projectiveSpace S m ↘ Spec (.of S)))
    (hfS : fS ≫ segreEmbedding S n m = projQuotientGradingι (homogeneousIdealBaseChange R S I)) :
    projQuotientBaseChange R S I ≫ fR =
      fS ≫ pullback.lift
        (pullback.fst (projectiveSpace S n ↘ Spec (.of S)) (projectiveSpace S m ↘ Spec (.of S)) ≫
          projectiveSpaceBaseChange R S n)
        (pullback.snd (projectiveSpace S n ↘ Spec (.of S)) (projectiveSpace S m ↘ Spec (.of S)) ≫
          projectiveSpaceBaseChange R S m) (by
          rw [Category.assoc, (isPullback_projectiveSpaceBaseChange R S n).w, Category.assoc,
            (isPullback_projectiveSpaceBaseChange R S m).w, pullback.condition_assoc]) := by
  rw [← cancel_mono (segreEmbedding R n m), Category.assoc, hfR, Category.assoc,
    segreBaseChange_comp_segreEmbedding, ← Category.assoc, hfS,
    projQuotientBaseChange_comp_projQuotientGradingι]

end SegreIdealAndBaseChange

end AlgebraicGeometry
