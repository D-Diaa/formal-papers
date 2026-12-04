module

public import PaperLib.AlgebraicGeometry.Modules.Coherent.Basic
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
public import PaperLib.AlgebraicGeometry.Modules.Coherent.WeakSerre
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ValuationCoherence
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ProjectiveCoherence
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.AlgebraicGeometry.Cohomology.Basic

import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.RingHom.FinitePresentation
import Mathlib.RingTheory.RingHom.FiniteType
import TauCeti.Algebra.Algebra.Operations
import TauCeti.Algebra.Module.FinitePresentation
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import TauCeti.RingTheory.Localization.Away.Basic

/-!
# Oka-Coherence and Valuation-Base Projective Cohomology Coherence

Over any commutative valuation domain `R`:
1. `R` itself is a coherent ring (`isCoherentRing_of_valuationRing`).
2. Every standard affine chart of `ℙ^n_R = projSpace R n` has coordinate ring isomorphic to
   `MvPolynomial {i : Fin (n + 1) // i ≠ j} R`, hence `projSpace R n` is Oka-coherent
   (`isOkaCoherent_projSpace`).
3. Every cohomology group `Cohomology M q` of a coherent sheaf `M` on `projSpace R n` is a
   coherent `R`-module (`moduleIsCoherent_cohomology_proj`).
4. Every projective flat scheme `X` over `Spec R` is Oka-coherent
   (`isOkaCoherent_of_isProjective_flat`), and for any coherent (equivalently finitely presented)
   `𝒪_X`-module `M`, every cohomology group `Cohomology M q` is a coherent `R`-module
   (`moduleIsCoherent_cohomology_of_isProjective_flat`).
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace HomogeneousLocalization
open PaperLib.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
  (Cohomology cohomologyFunctor cohomologyδBaseLinear
    coe_cohomologyMapBaseLinear coe_cohomologyδBaseLinear
    exact_cohomologyMap_cohomologyMap exact_cohomologyδ_cohomologyMap
    exact_cohomologyMapBaseLinear_cohomologyδBaseLinear)
open scoped MonoidalCategory ZeroObject

universe u

namespace AlgebraicGeometry

/-! ### Section 1 — Coherent Valuation Domains and Charts of `projSpace` -/

section ValuationAndProjCharts

/-- Every commutative valuation domain is a coherent ring. -/
theorem isCoherentRing_of_valuationRing (R : Type u) [CommRing R] [IsDomain R]
    [ValuationRing R] : TauCeti.IsCoherentRing R := by
  rw [TauCeti.isCoherentRing_iff_ideal_finitePresentation]
  intro I hI
  have _ : Module.Finite R I := Module.Finite.iff_fg.mpr hI
  have _ : Module.Free R I := ValuationRing.free_of_finite_of_isTorsionFree
  exact Module.finitePresentation_of_projective R I

variable (R : Type u) [CommRing R] (n : ℕ)

private lemma linear_eq_sum_projCoord (m : projMod R n) :
    _root_.SymmetricAlgebra.ι R (projMod R n) m =
      ∑ i : Fin (n + 1), m i • projCoord (R := R) n i := by
  have hm : m = ∑ i : Fin (n + 1), m i • (Pi.single i 1 : projMod R n) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hm]
  simp only [map_sum, map_smul, projCoord_def]

private noncomputable def dehomogProj (j : Fin (n + 1)) :
    _root_.SymmetricAlgebra R (projMod R n) →ₐ[R]
      MvPolynomial {i : Fin (n + 1) // i ≠ j} R :=
  _root_.SymmetricAlgebra.lift
    ((Pi.basisFun R (Fin (n + 1))).constr R fun k ↦
      if hk : k = j then 1 else MvPolynomial.X ⟨k, hk⟩)

private lemma dehomogProj_coord_self (j : Fin (n + 1)) :
    dehomogProj R n j (projCoord (R := R) n j) = 1 := by
  rw [dehomogProj, projCoord_def, ← Pi.basisFun_apply, _root_.SymmetricAlgebra.lift_ι_apply,
    Module.Basis.constr_basis]
  simp

private lemma dehomogProj_coord_ne {j k : Fin (n + 1)} (hk : k ≠ j) :
    dehomogProj R n j (projCoord (R := R) n k) = MvPolynomial.X ⟨k, hk⟩ := by
  rw [dehomogProj, projCoord_def, ← Pi.basisFun_apply, _root_.SymmetricAlgebra.lift_ι_apply,
    Module.Basis.constr_basis]
  simp [hk]

private lemma isUnit_dehomogProj_coord (j : Fin (n + 1)) :
    IsUnit ((dehomogProj R n j).toRingHom (projCoord (R := R) n j)) := by
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, dehomogProj_coord_self]
  exact isUnit_one

private noncomputable def awayToMvPoly (j : Fin (n + 1)) :
    Away (projGrading R n) (projCoord (R := R) n j) →ₐ[R]
      MvPolynomial {i : Fin (n + 1) // i ≠ j} R where
  __ := Away.lift (projGrading R n) (dehomogProj R n j).toRingHom
    (isUnit_dehomogProj_coord R n j)
  commutes' c := by
    rw [HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply,
      ← HomogeneousLocalization.algebraMap_eq]
    exact (Away.lift_algebraMap _ _ _).trans (by simp)

private lemma awayToMvPoly_mk (j : Fin (n + 1)) {m : ℕ}
    {a : _root_.SymmetricAlgebra R (projMod R n)} (ha : a ∈ projGrading R n (m • 1)) :
    awayToMvPoly R n j
        (Away.mk (projGrading R n) (projCoord_mem (R := R) n j) m a ha) =
      dehomogProj R n j a := by
  change Away.lift (projGrading R n) (dehomogProj R n j).toRingHom _ _ = _
  rw [Away.lift_mk]
  have hu : ((isUnit_dehomogProj_coord R n j).unit :
      MvPolynomial {i : Fin (n + 1) // i ≠ j} R) = 1 :=
    dehomogProj_coord_self R n j
  have hu' : (isUnit_dehomogProj_coord R n j).unit = 1 := Units.ext hu
  change (dehomogProj R n j) a * ↑((isUnit_dehomogProj_coord R n j).unit ^ m)⁻¹ =
    (dehomogProj R n j) a
  rw [hu', one_pow, inv_one, Units.val_one, mul_one]

private noncomputable def mvPolyToAway (j : Fin (n + 1)) :
    MvPolynomial {i : Fin (n + 1) // i ≠ j} R →ₐ[R]
      Away (projGrading R n) (projCoord (R := R) n j) :=
  MvPolynomial.aeval fun i : {i : Fin (n + 1) // i ≠ j} ↦
    Away.mk (projGrading R n) (projCoord_mem (R := R) n j) 1
      (projCoord (R := R) n i.1)
      (by simpa only [one_smul] using projCoord_mem (R := R) n i.1)

private lemma val_mvPolyToAway_dehomogProj (j : Fin (n + 1)) {m : ℕ}
    {a : _root_.SymmetricAlgebra R (projMod R n)} (ha : a ∈ projGrading R n m) :
    (mvPolyToAway R n j (dehomogProj R n j a)).val =
      IsLocalization.Away.invSelf (projCoord (R := R) n j) ^ m *
        algebraMap _ (Localization.Away (projCoord (R := R) n j)) a := by
  let f := IsScalarTower.toAlgHom R (_root_.SymmetricAlgebra R (projMod R n))
    (Localization.Away (projCoord (R := R) n j))
  let g := (IsScalarTower.toAlgHom R
      (Away (projGrading R n) (projCoord (R := R) n j))
      (Localization.Away (projCoord (R := R) n j))).comp
    ((mvPolyToAway R n j).comp (dehomogProj R n j))
  refine AlgHom.apply_eq_pow_mul_of_forall_ι_eq f g _ (fun v ↦ ?_) ha
  simp only [g, f, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
    linear_eq_sum_projCoord, map_sum, map_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hkj : k = j
  · subst hkj
    rw [dehomogProj_coord_self R n k, map_one, map_one,
      mul_smul_comm, mul_comm (IsLocalization.Away.invSelf _), IsLocalization.Away.mul_invSelf]
  · rw [dehomogProj_coord_ne R n hkj, mvPolyToAway, MvPolynomial.aeval_X,
      HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_eq_mk']
    have h1 := TauCeti.Localization.mk'_pow_eq_invSelf_pow_mul
      (A := _root_.SymmetricAlgebra R (projMod R n))
      (S := Localization.Away (projCoord (R := R) n j))
      (projCoord (R := R) n k) (projCoord (R := R) n j) 1
    rw [h1, pow_one, mul_smul_comm, mul_comm (IsLocalization.Away.invSelf _)]

/-- The chart ring `(Sym_R(R^{n+1}))_{(x_j)}` is isomorphic over `R` to
`MvPolynomial {i : Fin (n + 1) // i ≠ j} R`. -/
noncomputable def awayEquivMvPolynomial (j : Fin (n + 1)) :
    Away (projGrading R n) (projCoord (R := R) n j) ≃ₐ[R]
      MvPolynomial {i : Fin (n + 1) // i ≠ j} R :=
  AlgEquiv.ofAlgHom (awayToMvPoly R n j) (mvPolyToAway R n j)
    (MvPolynomial.algHom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.id_apply, mvPolyToAway]
      rw [awayToMvPoly_mk, dehomogProj_coord_ne R n i.2])
    (AlgHom.ext fun z ↦ by
      obtain ⟨m, a, ha, rfl⟩ := Away.mk_surjective (projGrading R n) (projCoord_mem (R := R) n j) z
      apply HomogeneousLocalization.val_injective
      simp only [AlgHom.comp_apply, awayToMvPoly_mk, AlgHom.id_apply, Away.val_mk]
      rw [val_mvPolyToAway_dehomogProj R n j (by simpa using ha), Localization.mk_eq_mk',
        TauCeti.Localization.mk'_pow_eq_invSelf_pow_mul])

/-- The coordinate ring `Γ(projSpace R n, projChart n j)` is isomorphic to
`MvPolynomial {i : Fin (n + 1) // i ≠ j} R`. -/
noncomputable def projChartSectionsEquiv (j : Fin (n + 1)) :
    Γ(projSpace R n, projChart (R := R) n j) ≃+*
      MvPolynomial {i : Fin (n + 1) // i ≠ j} R := by
  have e := Proj.basicOpenIsoAway (projGrading R n) (projCoord (R := R) n j)
    (projCoord_mem (R := R) n j) one_pos
  rw [← projChart_def (R := R) n j] at e
  exact e.symm.commRingCatIsoToRingEquiv.trans (awayEquivMvPolynomial R n j).toRingEquiv

end ValuationAndProjCharts

/-! ### Section 2 — Oka-Coherence of `projSpace` and Cohomology Coherence on `projSpace` -/

section ProjCohomologyCoherence

/-- Over a valuation domain `R`, `projSpace R n` is Oka-coherent. -/
theorem isOkaCoherent_projSpace (R : Type u) [CommRing R] [IsDomain R] [ValuationRing R]
    (n : ℕ) : (projSpace R n).IsOkaCoherent := by
  rw [Scheme.isOkaCoherent_iff]
  refine Scheme.Modules.isCoherent_of_iSup_eq_top (𝟙_ (projSpace R n).Modules)
    (projChart (R := R) n) (iSup_projChart_eq_top (R := R) n) fun j ↦ ?_
  have _ : TauCeti.IsCoherentRing (MvPolynomial {i : Fin (n + 1) // i ≠ j} R) :=
    ValuationRing.isCoherentRing_mvPolynomial _
  have _ : TauCeti.IsCoherentRing Γ(projSpace R n, projChart (R := R) n j) :=
    (RingEquiv.isCoherentRing_iff (projChartSectionsEquiv R n j)).mpr inferInstance
  have _ : (Spec Γ(projSpace R n, projChart (R := R) n j)).IsOkaCoherent :=
    (Scheme.spec_isOkaCoherent_iff _).mpr inferInstance
  let e := (isAffineOpen_projChart (R := R) n j).isoSpec
  have _ : IsOpenImmersion e.hom := inferInstance
  let U0 := 𝟙_ (Spec Γ(projSpace R n, projChart (R := R) n j)).Modules
  have _ : (U0.restrict e.hom).IsCoherent := inferInstance
  have _ : (𝟙_ (projChart (R := R) n j).toScheme.Modules).IsCoherent :=
    Scheme.Modules.IsCoherent.of_iso (Scheme.Modules.restrictUnitIso e.hom)
  exact Scheme.Modules.IsCoherent.of_iso
    (Scheme.Modules.restrictUnitIso (projChart (R := R) n j).ι).symm

private lemma moduleIsCoherent_of_free_of_finite {R M : Type u} [CommRing R]
    [TauCeti.IsCoherentRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] : Module.IsCoherent R M := by
  have _ : Module.FinitePresentation R M := Module.finitePresentation_of_projective R M
  exact TauCeti.IsCoherentRing.isCoherent_of_finitePresentation

private lemma baseRingToGlobalSections_projSpace_zero_eq {R : Type u} [CommRing R] (r : R) :
    (projSpace R 0).presheaf.map
        (homOfLE (le_top : Proj.basicOpen (projGrading R 0) (projCoord (R := R) 0 0) ≤ ⊤)).op
        (Scheme.Modules.baseRingToGlobalSections R (projSpace R 0) r) =
      Proj.awayToSection (projGrading R 0) (projCoord (R := R) 0 0) (algebraMap R _ r) := by
  apply Subtype.ext
  funext p
  apply HomogeneousLocalization.val_injective
  have h1 :
      ((Scheme.Modules.baseRingToGlobalSections R (projSpace R 0) r).1 ⟨p.1, trivial⟩).val =
        Localization.mk (algebraMap R _ r) 1 := by
    rw [Scheme.Modules.baseRingToGlobalSections_apply]
    change (((TauCeti.SymmetricAlgebra.projToSpec R (projMod R 0)).appTop
      ((Scheme.ΓSpecIso (.of R)).inv r)).1 ⟨p.1, trivial⟩).val = _
    rw [TauCeti.SymmetricAlgebra.projToSpec_def, Scheme.Hom.comp_appTop]
    have hspec : (Scheme.ΓSpecIso (.of R)).inv ≫
        (Spec.map (CommRingCat.ofHom (algebraMap R (projGrading R 0 0)))).appTop =
        CommRingCat.ofHom (algebraMap R (projGrading R 0 0)) ≫ (Scheme.ΓSpecIso _).inv :=
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R (projGrading R 0 0)))).symm
    have happ := congrArg
      (fun f ↦ ((Proj.toSpecZero (projGrading R 0)).appTop (f r)).1 ⟨p.1, trivial⟩) hspec
    exact (congrArg HomogeneousLocalization.val happ).trans
      (Proj.val_toSpecZero_appTop_apply (algebraMap R (projGrading R 0 0) r) ⟨p.1, trivial⟩)
  have hmem : algebraMap R (_root_.SymmetricAlgebra R (projMod R 0)) r ∈
      projGrading R 0 ((0 : ℕ) • 1) := by
    simpa only [zero_smul] using SetLike.algebraMap_mem_graded (projGrading R 0) r
  have halg : algebraMap R (Away (projGrading R 0) (projCoord (R := R) 0 0)) r =
      Away.mk (projGrading R 0) (projCoord_mem (R := R) 0 0) 0 (algebraMap R _ r) hmem := by
    apply HomogeneousLocalization.val_injective
    simp only [Away.val_mk, pow_zero]
    rfl
  rw [halg]
  have h2 := Proj.val_awayToSection_mk_apply (projCoord_mem (R := R) 0 0) 0
    (algebraMap R _ r) hmem p
  have h1_eq : (1 : (p.1).asHomogeneousIdeal.toIdeal.primeCompl) =
      ⟨projCoord (R := R) 0 0 ^ 0, fun h ↦ p.2 (p.1.isPrime.mem_of_pow_mem 0 h)⟩ := by
    ext
    simp only [Submonoid.coe_one, pow_zero]
  exact h1.trans ((congrArg (Localization.mk _) h1_eq).trans h2.symm)

private lemma moduleIsCoherent_cohomology_zero_of_ringEquiv_chart {R : Type u} [CommRing R]
    [TauCeti.IsCoherentRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    (O : X.Modules) (eRing : Γ(X, ⊤) ≃+* R)
    (heRing : ∀ r : R, eRing (Scheme.Modules.baseRingToGlobalSections R X r) = r)
    (eO : Γ(X, ⊤) ≃ₗ[Γ(X, ⊤)] Γ(O, ⊤)) :
    Module.IsCoherent R (Cohomology O 0) := by
  let eZ := Scheme.Modules.cohomologyZeroBaseLinearEquiv R X O
  let eCoh : R ≃ₗ[R] Cohomology O 0 :=
    { toFun := fun r ↦ eZ.symm (eO (eRing.symm r))
      invFun := fun c ↦ eRing (eO.symm (eZ c))
      left_inv := fun r ↦ by
        change eRing (eO.symm (eZ (eZ.symm (eO (eRing.symm r))))) = r
        rw [eZ.apply_symm_apply, eO.symm_apply_apply, eRing.apply_symm_apply]
      right_inv := fun c ↦ by
        change eZ.symm (eO (eRing.symm (eRing (eO.symm (eZ c))))) = c
        rw [eRing.symm_apply_apply, eO.apply_symm_apply, eZ.symm_apply_apply]
      map_add' := fun r s ↦ by
        change eZ.symm (eO (eRing.symm (r + s))) =
          eZ.symm (eO (eRing.symm r)) + eZ.symm (eO (eRing.symm s))
        rw [eRing.symm.map_add, eO.map_add, eZ.symm.map_add]
      map_smul' := fun r s ↦ by
        have hsym : eRing.symm (r • s) =
            Scheme.Modules.baseRingToGlobalSections R X r * eRing.symm s := by
          apply eRing.injective
          rw [eRing.apply_symm_apply, map_mul, heRing, eRing.apply_symm_apply, smul_eq_mul]
        have hbase : r • eO (eRing.symm s) =
            Scheme.Modules.baseRingToGlobalSections R X r • eO (eRing.symm s) :=
          Scheme.Modules.base_smul_globalSections R X O r (eO (eRing.symm s))
        change eZ.symm (eO (eRing.symm (r • s))) = r • eZ.symm (eO (eRing.symm s))
        rw [hsym, ← smul_eq_mul, eO.map_smul, ← hbase, eZ.symm.map_smul] }
  have _ : Module.IsCoherent R R := moduleIsCoherent_of_free_of_finite
  exact Module.IsCoherent.of_equiv eCoh

private lemma moduleIsCoherent_cohomology_twistingSheaf {R : Type u} [CommRing R] [IsDomain R]
    [ValuationRing R] (n : ℕ) (m : ℤ) (q : ℕ) :
    Module.IsCoherent R (Cohomology (Proj.twistingSheaf (projGrading R n) m) q) := by
  have _ : TauCeti.IsCoherentRing R := isCoherentRing_of_valuationRing R
  rcases n with _ | n
  · rcases q with _ | q
    · have htop : Proj.basicOpen (projGrading R 0) (projCoord (R := R) 0 0) = ⊤ := by
        rw [← projChart_def]
        simpa [iSup_unique] using iSup_projChart_eq_top (R := R) 0
      let eRes : Γ(projSpace R 0, ⊤) ≃+*
          Γ(projSpace R 0, Proj.basicOpen (projGrading R 0) (projCoord (R := R) 0 0)) :=
        ((projSpace R 0).presheaf.mapIso (eqToIso htop).op).commRingCatIsoToRingEquiv
      let eAway := Proj.basicOpenIsoAway (projGrading R 0) (projCoord (R := R) 0 0)
        (projCoord_mem (R := R) 0 0) one_pos
      have _ : IsEmpty {i : Fin 1 // i ≠ 0} := ⟨fun ⟨i, hi⟩ ↦ hi (Subsingleton.elim i 0)⟩
      let ePoly : Away (projGrading R 0) (projCoord (R := R) 0 0) ≃ₐ[R] R :=
        (awayEquivMvPolynomial R 0 0).trans (MvPolynomial.isEmptyAlgEquiv R {i : Fin 1 // i ≠ 0})
      let eRing : Γ(projSpace R 0, ⊤) ≃+* R :=
        eRes.trans (eAway.symm.commRingCatIsoToRingEquiv.trans ePoly.toRingEquiv)
      have heRing (r : R) :
          eRing (Scheme.Modules.baseRingToGlobalSections R (projSpace R 0) r) = r := by
        have hhom : (eqToIso htop).op.hom =
            (homOfLE (le_top :
              Proj.basicOpen (projGrading R 0) (projCoord (R := R) 0 0) ≤ ⊤)).op :=
          Subsingleton.elim _ _
        have hres : eRes (Scheme.Modules.baseRingToGlobalSections R (projSpace R 0) r) =
            eAway.hom (algebraMap R _ r) := by
          rw [Proj.basicOpenIsoAway_hom]
          change (projSpace R 0).presheaf.map (eqToIso htop).op.hom
            (Scheme.Modules.baseRingToGlobalSections R (projSpace R 0) r) = _
          rw [hhom]
          exact baseRingToGlobalSections_projSpace_zero_eq r
        change ePoly (eAway.inv (eRes (Scheme.Modules.baseRingToGlobalSections R
          (projSpace R 0) r))) = r
        rw [hres]
        have hinv : eAway.inv (eAway.hom (algebraMap R _ r)) = algebraMap R _ r :=
          ConcreteCategory.congr_hom eAway.hom_inv_id (algebraMap R _ r)
        rw [hinv]
        exact ePoly.commutes r
      exact moduleIsCoherent_cohomology_zero_of_ringEquiv_chart
        (Proj.twistingSheaf (projGrading R 0) m) eRing heRing
        (Proj.twistingSheaf.chartSectionsLinearEquiv (𝒜 := projGrading R 0) m
          (projCoord (R := R) 0 0) (projCoord_mem (R := R) 0 0) ⊤ htop.symm.le)
    · have _ : Subsingleton (Cohomology (Proj.twistingSheaf (projGrading R 0) m) (q + 1)) :=
        (Pi.basisFun R (Fin 1)).subsingleton_cohomology_proj_of_card_le _ (q + 1) (by simp)
      exact Module.IsCoherent.of_subsingleton _ _
  · let b := Pi.basisFun R (Fin (n + 2))
    rcases q with _ | q
    · have _ : Module.Free R (Cohomology (Proj.twistingSheaf (projGrading R (n + 1)) m) 0) :=
        TauCeti.SymmetricAlgebra.free_cohomology_zero_twistingSheaf m b
      have _ : Module.Finite R (Cohomology (Proj.twistingSheaf (projGrading R (n + 1)) m) 0) :=
        b.finite_cohomology_twistingSheaf m 0
      exact moduleIsCoherent_of_free_of_finite
    · rcases lt_trichotomy (q + 2) (Fintype.card (Fin (n + 2))) with h | h | h
      · have _ : Subsingleton
            (Cohomology (Proj.twistingSheaf (projGrading R (n + 1)) m) (q + 1)) :=
          b.subsingleton_cohomology_twistingSheaf_of_lt_card m q.succ_pos h
        exact Module.IsCoherent.of_subsingleton _ _
      · have hcard : Fintype.card (Fin (n + 2)) = q + 2 := h.symm
        have _ : Module.Free R
            (Cohomology (Proj.twistingSheaf (projGrading R (n + 1)) m) (q + 1)) :=
          b.free_cohomology_top_twistingSheaf m hcard
        have _ : Module.Finite R
            (Cohomology (Proj.twistingSheaf (projGrading R (n + 1)) m) (q + 1)) :=
          b.finite_cohomology_twistingSheaf m (q + 1)
        exact moduleIsCoherent_of_free_of_finite
      · have _ : Subsingleton
            (Cohomology (Proj.twistingSheaf (projGrading R (n + 1)) m) (q + 1)) :=
          b.subsingleton_cohomology_proj_of_card_le _ (q + 1) (by omega)
        exact Module.IsCoherent.of_subsingleton _ _

private lemma moduleIsCoherent_cohomology_finPowerSheaf {R : Type u} [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] (F : X.Modules) (q : ℕ)
    [Module.IsCoherent R (Cohomology F q)] :
    ∀ r : ℕ, Module.IsCoherent R (Cohomology (finPowerSheaf F r) q)
  | 0 => by
    rw [finPowerSheaf_zero]
    have _ : Subsingleton (Cohomology (0 : X.Modules) q) :=
      AddCommGrpCat.subsingleton_of_isZero
        ((cohomologyFunctor X q).map_isZero (isZero_zero X.Modules))
    exact Module.IsCoherent.of_subsingleton _ _
  | r + 1 => by
    rw [finPowerSheaf_succ]
    have _ : Module.IsCoherent R (Cohomology (finPowerSheaf F r) q) :=
      moduleIsCoherent_cohomology_finPowerSheaf F q r
    let S := ShortComplex.mk (biprod.inl : F ⟶ F ⊞ finPowerSheaf F r)
      biprod.snd biprod.inl_snd
    have B : S.ShortExact := biprod_shortExact F (finPowerSheaf F r)
    let fL := Scheme.Modules.cohomologyMapBaseLinear R X S.f q
    let gL := Scheme.Modules.cohomologyMapBaseLinear R X S.g q
    have hf_inj : Function.Injective fL := by
      let pL := Scheme.Modules.cohomologyMapBaseLinear R X
        (biprod.fst : F ⊞ finPowerSheaf F r ⟶ F) q
      refine Function.HasLeftInverse.injective ⟨pL, fun x ↦ ?_⟩
      change (Scheme.Modules.cohomologyMapBaseLinear R X (biprod.fst : F ⊞ finPowerSheaf F r ⟶ F)
        q).comp (Scheme.Modules.cohomologyMapBaseLinear R X S.f q) x = x
      rw [← Scheme.Modules.cohomologyMapBaseLinear_comp, biprod.inl_fst,
        Scheme.Modules.cohomologyMapBaseLinear_id, LinearMap.id_apply]
    have hg_surj : Function.Surjective gL := by
      let sL := Scheme.Modules.cohomologyMapBaseLinear R X
        (biprod.inr : finPowerSheaf F r ⟶ F ⊞ finPowerSheaf F r) q
      refine Function.HasRightInverse.surjective ⟨sL, fun x ↦ ?_⟩
      change (Scheme.Modules.cohomologyMapBaseLinear R X S.g q).comp
        (Scheme.Modules.cohomologyMapBaseLinear R X
          (biprod.inr : finPowerSheaf F r ⟶ F ⊞ finPowerSheaf F r) q) x = x
      rw [← Scheme.Modules.cohomologyMapBaseLinear_comp, biprod.inr_snd,
        Scheme.Modules.cohomologyMapBaseLinear_id, LinearMap.id_apply]
    have hex : Function.Exact fL gL := by
      rw [coe_cohomologyMapBaseLinear, coe_cohomologyMapBaseLinear]
      exact exact_cohomologyMap_cohomologyMap B q
    exact Module.IsCoherent.of_exact_middle fL gL hf_inj hg_surj hex

private lemma moduleFinite_of_exact_cohomology_X₃ {R : Type u} [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (q : ℕ)
    [Module.Finite R (Cohomology S.X₂ q)]
    [Module.IsCoherent R (Cohomology S.X₁ (q + 1))]
    [Module.IsCoherent R (Cohomology S.X₂ (q + 1))] :
    Module.Finite R (Cohomology S.X₃ q) := by
  let g := Scheme.Modules.cohomologyMapBaseLinear R X S.g q
  let δ := cohomologyδBaseLinear R X hS q (q + 1) rfl
  let f1 := Scheme.Modules.cohomologyMapBaseLinear R X S.f (q + 1)
  have hex : Function.Exact g δ := exact_cohomologyMapBaseLinear_cohomologyδBaseLinear R X hS q
  have hex1 : Function.Exact δ f1 := by
    rw [coe_cohomologyδBaseLinear, coe_cohomologyMapBaseLinear]
    exact exact_cohomologyδ_cohomologyMap hS q (q + 1) rfl
  have _ : Module.Finite R (LinearMap.ker δ) := by
    rw [hex.linearMap_ker_eq]
    exact Module.Finite.of_surjective g.rangeRestrict g.surjective_rangeRestrict
  have _ : Module.IsCoherent R (LinearMap.ker f1) := Module.IsCoherent.ker f1
  have hker_eq : LinearMap.ker f1 = LinearMap.range δ := hex1.linearMap_ker_eq
  have _ : Module.Finite R (LinearMap.range δ) := by
    rw [← hker_eq]
    infer_instance
  have _ : Module.Finite R (Cohomology S.X₃ q ⧸ LinearMap.ker δ) :=
    Module.Finite.equiv δ.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker δ)

private lemma moduleIsCoherent_of_exact_cohomology_X₃ {R : Type u} [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (q : ℕ)
    [Module.IsCoherent R (Cohomology S.X₂ q)]
    [Module.Finite R (Cohomology S.X₁ q)]
    [Module.IsCoherent R (Cohomology S.X₁ (q + 1))]
    [Module.Finite R (Cohomology S.X₃ q)] :
    Module.IsCoherent R (Cohomology S.X₃ q) := by
  let f := Scheme.Modules.cohomologyMapBaseLinear R X S.f q
  let g := Scheme.Modules.cohomologyMapBaseLinear R X S.g q
  let δ := cohomologyδBaseLinear R X hS q (q + 1) rfl
  have hex : Function.Exact g δ := exact_cohomologyMapBaseLinear_cohomologyδBaseLinear R X hS q
  let imG := LinearMap.range g
  let imδ := LinearMap.range δ
  have _ : Module.IsCoherent R imG :=
    Module.IsCoherent.of_exact_right f g.rangeRestrict g.surjective_rangeRestrict
      (by
        rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, ← LinearMap.exact_iff]
        rw [coe_cohomologyMapBaseLinear, coe_cohomologyMapBaseLinear]
        exact exact_cohomologyMap_cohomologyMap hS q)
  have _ : Module.IsCoherent R imδ := inferInstance
  have hkerδ : LinearMap.ker δ.rangeRestrict = imG := by
    rw [LinearMap.ker_rangeRestrict, hex.linearMap_ker_eq]
  have hex_final : Function.Exact imG.subtype δ.rangeRestrict := by
    rw [LinearMap.exact_iff, hkerδ, Submodule.range_subtype]
  exact Module.IsCoherent.of_exact_middle imG.subtype δ.rangeRestrict
    imG.injective_subtype δ.surjective_rangeRestrict hex_final

/-- **Cohomology coherence on `ℙ^n_R` over a valuation domain**: for any valuation domain `R`,
any coherent sheaf `M` on `projSpace R n`, and any `q : ℕ`, `Cohomology M q` is a coherent
`R`-module. -/
theorem moduleIsCoherent_cohomology_proj {R : Type u} [CommRing R] [IsDomain R]
    [ValuationRing R] (n q : ℕ) :
    ∀ (M : (projSpace R n).Modules) [M.IsCoherent],
      Module.IsCoherent R (Cohomology M q) := by
  have _ : (projSpace R n).IsOkaCoherent := isOkaCoherent_projSpace R n
  have hdesc : ∀ k : ℕ, ∀ q : ℕ, n + 1 ≤ q + k →
      ∀ (M : (projSpace R n).Modules) [M.IsCoherent],
        Module.IsCoherent R (Cohomology M q) := by
    intro k
    induction k with
    | zero =>
      intro q hq M _
      have _ : Subsingleton (Cohomology M q) :=
        (Pi.basisFun R (Fin (n + 1))).subsingleton_cohomology_proj_of_card_le M q
          (by simpa using hq)
      exact Module.IsCoherent.of_subsingleton _ _
    | succ k ih =>
      intro q hq M _
      have hfin : ∀ (N : (projSpace R n).Modules) [N.IsCoherent],
          Module.Finite R (Cohomology N q) := fun N _ ↦ by
        obtain ⟨m, r, π, hπ⟩ := exists_epi_finPowerSheaf_twistingSheaf_neg (R := R) n N
        let O := Proj.twistingSheaf (projGrading R n) (-(m : ℤ))
        have _ : TauCeti.SheafOfModules.IsInvertible (R := (projSpace R n).ringCatSheaf) O :=
          TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R (projMod R n) (-(m : ℤ))
        have _ : O.IsFinitePresentation :=
          TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := O)
        have _ : O.IsCoherent := inferInstance
        have _ : (finPowerSheaf O r).IsCoherent := isCoherent_finPowerSheaf O r
        have _ : (kernel π).IsCoherent := Scheme.Modules.instIsCoherentKernel π
        let S : ShortComplex (projSpace R n).Modules :=
          ShortComplex.mk (kernel.ι π) π (kernel.condition π)
        have hS : S.ShortExact :=
          ShortComplex.ShortExact.mk (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π))
        have _ : Module.IsCoherent R (Cohomology O q) :=
          moduleIsCoherent_cohomology_twistingSheaf n (-(m : ℤ)) q
        have _ : Module.IsCoherent R (Cohomology (finPowerSheaf O r) q) :=
          moduleIsCoherent_cohomology_finPowerSheaf O q r
        have _ : Module.IsCoherent R (Cohomology (kernel π) (q + 1)) :=
          ih (q + 1) (by omega) (kernel π)
        have _ : Module.IsCoherent R (Cohomology (finPowerSheaf O r) (q + 1)) :=
          ih (q + 1) (by omega) (finPowerSheaf O r)
        exact moduleFinite_of_exact_cohomology_X₃ hS q
      obtain ⟨m, r, π, hπ⟩ := exists_epi_finPowerSheaf_twistingSheaf_neg (R := R) n M
      let O := Proj.twistingSheaf (projGrading R n) (-(m : ℤ))
      have _ : TauCeti.SheafOfModules.IsInvertible (R := (projSpace R n).ringCatSheaf) O :=
        TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R (projMod R n) (-(m : ℤ))
      have _ : O.IsFinitePresentation :=
        TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := O)
      have _ : O.IsCoherent := inferInstance
      have _ : (finPowerSheaf O r).IsCoherent := isCoherent_finPowerSheaf O r
      have _ : (kernel π).IsCoherent := Scheme.Modules.instIsCoherentKernel π
      let S : ShortComplex (projSpace R n).Modules :=
        ShortComplex.mk (kernel.ι π) π (kernel.condition π)
      have hS : S.ShortExact :=
        ShortComplex.ShortExact.mk (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π))
      have _ : Module.IsCoherent R (Cohomology O q) :=
        moduleIsCoherent_cohomology_twistingSheaf n (-(m : ℤ)) q
      have _ : Module.IsCoherent R (Cohomology (finPowerSheaf O r) q) :=
        moduleIsCoherent_cohomology_finPowerSheaf O q r
      have _ : Module.Finite R (Cohomology (kernel π) q) := hfin (kernel π)
      have _ : Module.IsCoherent R (Cohomology (kernel π) (q + 1)) :=
        ih (q + 1) (by omega) (kernel π)
      have _ : Module.Finite R (Cohomology M q) := hfin M
      exact moduleIsCoherent_of_exact_cohomology_X₃ hS q
  exact hdesc (n + 1) q (by omega)

end ProjCohomologyCoherence

section ProjectiveFlatOverValuation

private lemma specMap_appLE_top {R : Type u} [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] (U : X.Opens) (hU : IsAffineOpen U) :
    let f := X ↘ Spec (.of R)
    let φ : CommRingCat.of R ⟶ Γ(X, U) :=
      (Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U (by simp)
    Spec.map φ = ((hU.fromSpec ≫ f) ≫ (Spec (.of R)).isoSpec.hom) ≫
      Spec.map (Scheme.ΓSpecIso (.of R)).inv := by
  intro f φ
  have h1 : Spec.map (f.appLE ⊤ U (by simp)) ≫ (isAffineOpen_top (Spec (.of R))).fromSpec =
      hU.fromSpec ≫ f :=
    IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top (Spec (.of R))) hU (by simp)
  have h2 : Spec.map (f.appLE ⊤ U (by simp)) =
      (hU.fromSpec ≫ f) ≫ (Spec (.of R)).isoSpec.hom := by
    rw [← h1, IsAffineOpen.fromSpec_top, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← h2]
  simp [φ, Spec.map_comp]

private lemma finiteType_of_isAffineOpen {R : Type u} [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] [LocallyOfFiniteType (X ↘ Spec (.of R))]
    (U : X.Opens) (hU : IsAffineOpen U) :
    ((Scheme.ΓSpecIso (.of R)).inv ≫
      (X ↘ Spec (.of R)).appLE ⊤ U (by simp)).hom.FiniteType := by
  let φ : CommRingCat.of R ⟶ Γ(X, U) :=
    (Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ U (by simp)
  have hSpec : LocallyOfFiniteType (Spec.map φ) := by
    rw [specMap_appLE_top U hU]
    have _ : LocallyOfFiniteType (X ↘ Spec (.of R)) := ‹_›
    have _ : LocallyOfFiniteType hU.fromSpec := inferInstance
    infer_instance
  rwa [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType.{u})]

theorem flat_of_isAffineOpen {R : Type u} [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] [Flat (X ↘ Spec (.of R))]
    (U : X.Opens) (hU : IsAffineOpen U) :
    ((Scheme.ΓSpecIso (.of R)).inv ≫
      (X ↘ Spec (.of R)).appLE ⊤ U (by simp)).hom.Flat := by
  let φ : CommRingCat.of R ⟶ Γ(X, U) :=
    (Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ U (by simp)
  have hSpec : Flat (Spec.map φ) := by
    rw [specMap_appLE_top U hU]
    have _ : Flat (hU.fromSpec ≫ (X ↘ Spec (.of R))) :=
      MorphismProperty.comp_mem @Flat hU.fromSpec (X ↘ Spec (.of R)) inferInstance ‹_›
    exact MorphismProperty.comp_mem @Flat _ _
      (MorphismProperty.comp_mem @Flat _ _ ‹_› inferInstance) inferInstance
  rwa [← HasRingHomProperty.Spec_iff (P := @Flat.{u})]

/-- Every projective flat scheme over a valuation domain is Oka-coherent. -/
theorem isOkaCoherent_of_isProjective_flat {R : Type u} [CommRing R] [IsDomain R]
    [ValuationRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R]
    [Flat (X ↘ Spec (.of R))] : X.IsOkaCoherent := by
  rw [Scheme.isOkaCoherent_iff_forall_isAffineOpen]
  intro U hU
  let φ : CommRingCat.of R ⟶ Γ(X, U) :=
    (Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ U (by simp)
  have _ : IsProper (X ↘ Spec (.of R)) := inferInstance
  have hFT : φ.hom.FiniteType := finiteType_of_isAffineOpen U hU
  have hFl : φ.hom.Flat := flat_of_isAffineOpen U hU
  let _ : Algebra R Γ(X, U) := φ.hom.toAlgebra
  have hFT' : Algebra.FiniteType R Γ(X, U) := hFT
  have hFl' : Module.Flat R Γ(X, U) := RingHom.flat_algebraMap_iff.mp hFl
  exact ValuationRing.isCoherentRing_of_finiteType_of_flat (R := R) (B := Γ(X, U))

private lemma isCoherent_pushforward_of_isProjective_flat {R : Type u} [CommRing R] [IsDomain R]
    [ValuationRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R]
    [Flat (X ↘ Spec (.of R))] (n : ℕ) (i : X ⟶ projSpace R n) [IsClosedImmersion i]
    [i.IsOver (Spec (.of R))] (M : X.Modules) [M.IsCoherent] :
    ((Scheme.Modules.pushforward i).obj M).IsCoherent := by
  have _ : X.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
  have _ : M.IsQuasicoherent := inferInstance
  have _ : IsFinite i := inferInstance
  have _ : ((Scheme.Modules.pushforward i).obj M).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pushforward M i
  refine Scheme.Modules.isCoherent_of_isCoherent_sections _ fun U hU ↦ ?_
  let P := projSpace R n
  let V : X.Opens := i ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage i
  have _ : Module.IsCoherent Γ(X, V) Γ(M, V) := M.isCoherent_sections_of_isAffineOpen V hV
  have _ : IsProper (P ↘ Spec (.of R)) := inferInstance
  have _ : IsProper (X ↘ Spec (.of R)) := inferInstance
  let φP : CommRingCat.of R ⟶ Γ(P, U) :=
    (Scheme.ΓSpecIso (.of R)).inv ≫ (P ↘ Spec (.of R)).appLE ⊤ U (by simp)
  let φX : CommRingCat.of R ⟶ Γ(X, V) :=
    (Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ V (by simp)
  have hP_ft : φP.hom.FiniteType := finiteType_of_isAffineOpen U hU
  have hX_ft : φX.hom.FiniteType := finiteType_of_isAffineOpen V hV
  have hX_fl : φX.hom.Flat := flat_of_isAffineOpen V hV
  have hX_fp : φX.hom.FinitePresentation := by
    let _ : Algebra R Γ(X, V) := φX.hom.toAlgebra
    have _ : Algebra.FiniteType R Γ(X, V) := hX_ft
    have _ : Module.Flat R Γ(X, V) := RingHom.flat_algebraMap_iff.mp hX_fl
    exact ValuationRing.finitePresentation_of_finiteType_of_flat (R := R) (B := Γ(X, V))
  have hcomp : φP ≫ i.app U = φX := by
    dsimp only [φP, φX]
    rw [Category.assoc]
    congr 1
    have h1 : (P ↘ Spec (.of R)).appLE ⊤ U (by simp) ≫ i.app U =
        (i ≫ (P ↘ Spec (.of R))).appLE ⊤ V (by simp) := by
      rw [i.app_eq_appLE]
      exact Scheme.Hom.appLE_comp_appLE i (P ↘ Spec (.of R)) ⊤ U V
        (le_top.trans_eq (Scheme.Hom.preimage_top _).symm) le_rfl
    rw [h1, CategoryTheory.comp_over i (Spec (.of R))]
  have hi_fp : (i.app U).hom.FinitePresentation := by
    have hcomp' : (i.app U).hom.comp φP.hom = φX.hom := by
      rw [← CommRingCat.hom_comp, hcomp]
    exact RingHom.FinitePresentation.of_comp_finiteType φP.hom (hcomp'.symm ▸ hX_fp) hP_ft
  let _ : Algebra Γ(P, U) Γ(X, V) := (i.app U).hom.toAlgebra
  have hsurj : Function.Surjective (algebraMap Γ(P, U) Γ(X, V)) := i.app_surjective U hU
  have hker_fg : (RingHom.ker (Algebra.ofId Γ(P, U) Γ(X, V)).toRingHom).FG := by
    have _ : Algebra.FinitePresentation Γ(P, U) Γ(X, V) := hi_fp
    exact Algebra.FinitePresentation.ker_fG_of_surjective (Algebra.ofId Γ(P, U) Γ(X, V)) hsurj
  let eAlg : (Γ(P, U) ⧸ RingHom.ker (Algebra.ofId Γ(P, U) Γ(X, V)).toRingHom) ≃ₐ[Γ(P, U)]
      Γ(X, V) := Ideal.quotientKerAlgEquivOfSurjective hsurj
  have _ : Module.FinitePresentation Γ(P, U)
      (Γ(P, U) ⧸ RingHom.ker (Algebra.ofId Γ(P, U) Γ(X, V)).toRingHom) :=
    Module.FinitePresentation.quotient hker_fg
  have _ : Module.FinitePresentation Γ(P, U) Γ(X, V) :=
    Module.FinitePresentation.of_equiv eAlg.toLinearEquiv
  let _ : Module Γ(P, U) Γ(M, V) := Module.compHom Γ(M, V) (algebraMap Γ(P, U) Γ(X, V))
  have _ : IsScalarTower Γ(P, U) Γ(X, V) Γ(M, V) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have _ : Module.IsCoherent Γ(P, U) Γ(M, V) :=
    (Module.isCoherent_iff_of_surjective hsurj).mp inferInstance
  let eSec : Γ(M, V) ≃ₗ[Γ(P, U)] Γ((Scheme.Modules.pushforward i).obj M, U) :=
    { AddEquiv.refl _ with
      map_smul' := fun r x ↦ rfl }
  exact Module.IsCoherent.of_equiv eSec

/-- **Cohomology coherence for projective flat schemes over a valuation domain**: if `R` is a
valuation domain, `X` is a projective flat scheme over `Spec R`, `M` is a coherent `𝒪_X`-module,
and `q : ℕ`, then `Cohomology M q` is a coherent `R`-module. -/
theorem moduleIsCoherent_cohomology_of_isProjective_flat {R : Type u} [CommRing R] [IsDomain R]
    [ValuationRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R]
    [Flat (X ↘ Spec (.of R))] (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    Module.IsCoherent R (Cohomology M q) := by
  obtain ⟨n, i, _, _⟩ := exists_closedImmersion_projSpace (R := R) (X := X)
  have _ : ((Scheme.Modules.pushforward i).obj M).IsCoherent :=
    isCoherent_pushforward_of_isProjective_flat n i M
  have _ : Module.IsCoherent R (Cohomology ((Scheme.Modules.pushforward i).obj M) q) :=
    moduleIsCoherent_cohomology_proj n q ((Scheme.Modules.pushforward i).obj M)
  exact Module.IsCoherent.of_equiv (i.cohomologyPushforwardBaseLinearEquiv R M q)

end ProjectiveFlatOverValuation

end AlgebraicGeometry
