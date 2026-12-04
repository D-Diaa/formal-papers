module

public import PaperLib.AlgebraicGeometry.Birational.EmbeddedDesingularization.CleanBoundary
public import PaperLib.AlgebraicGeometry.Birational.EmbeddedDesingularization.CompanionIdeal
public import PaperLib.AlgebraicGeometry.Birational.EmbeddedDesingularization.HomogenizedIdeal
public import
  PaperLib.AlgebraicGeometry.Birational.EmbeddedDesingularization.LexicographicInduction
public import PaperLib.AlgebraicGeometry.Birational.EmbeddedDesingularization.MonomialResolution
public import
  PaperLib.AlgebraicGeometry.Birational.EmbeddedDesingularization.QuasiOrdinaryWeierstrass
public import PaperLib.AlgebraicGeometry.Birational.MaximalContactBlowup.FlatBlowupPullback
public import PaperLib.AlgebraicGeometry.Birational.MaximalContactBlowup.TschirnhausContact

import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.Ring

/-!
# Canonical Homogenization, Lexicographic Order Reduction, and Characteristic-Zero Desingularization

Unifies `HomogenizedIdeal`, `CleanBoundary`, `CompanionIdeal`, `MonomialResolution`,
`LexicographicInduction`, and `QuasiOrdinaryWeierstrass` with `TschirnhausContact` and
`FlatBlowupPullback`, after Bierstone–Milman (1997), Włodarczyk (2005), and Kollár (2007, Ch. 3).

## Main declarations

* `AlgebraicGeometry.EmbeddedDesingularization`:
  * **Cross-Pillar I**: `homogenizedMarkedIdeal`, `tunedMarkedIdeal`, `contactBaseShift`,
    `restrictContactWlodarczykIdeal_eq`, `restrictContactTunedIdeal_eq`,
    `coeffIdeal_tschirnhausCentered_le_restrictContactTunedIdeal`,
    `wlodarczykTunedContactSingLocusEquiv`.
  * **Cross-Pillar II**: `companionStepFactorization`, `restrictedExp`,
    `isPermissible_and_commutes_companionStepFactorization`,
    `two_phase_clean_to_canonical_monomial_resolution`.
  * **Cross-Pillar III**: `qoWeierstrassPoly`, `monomialChartFactor`, `IsPrincipalizingMarkedTower`,
    `coeffIdeal_qoWeierstrassPoly_eq_monomialIdeal`,
    `bm_wellFounded_and_principalization_iff_resolved_one`,
    `quasiOrdinary_embedded_order_reduction_suite`, `IsPrincipalizingMarkedTower.pullback_of_etale`,
    `liftBlowupAction_markedTransform_equivariance`,
    `unconditional_scheme_desingularization_pillars`.
  * **Worked Trajectories & Five-Obstruction Sharpness**: `kollar_and_cusp_homogenization_witness`,
    `cubic_contact_homogenization_witness`, `cusp_cylinder_and_xz_companion_witness`,
    `whitney_and_cusp_qo_monomial_witness`, `threefold_qo_monomial_and_bm_witness`,
    `scheme_principalizing_tower_and_surface_witnesses`, `sharpness_five_obstructions`.
-/

@[expose] public section

universe u
open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open AlgebraicGeometry.MaximalContactBlowup
open scoped Nat NNReal
namespace AlgebraicGeometry.EmbeddedDesingularization

open PaperLib.AlgebraicGeometry.EmbeddedDesingularization
open scoped CompanionIdeal AlgebraicGeometry.MaximalContactBlowup.FlatTransform
attribute [local instance] CleanBoundary.instIsOpenImmersionSpecBlowupChartι
  CleanBoundary.instIsRegularSpecMvPolynomial
  LexicographicInduction.instWellFoundedLTLexBMInvariant
  LexicographicInduction.instWellFoundedLTCompositeStepRatInvariant
  FlatTransform.isIso_blowupMap FlatTransform.flat_blowupMap
  FlatTransform.universallyOpen_blowupMap FlatTransform.smooth_blowupMap
  FlatTransform.etale_blowupMap

/-! ### 1. Intrinsic Włodarczyk Homogenization and Tschirnhaus Coefficient Equivalence -/
section HomogenizationAndTschirnhaus
open HomogenizedIdeal TschirnhausContact CleanBoundary
/-- Equivalence `{k : Option σ // k ≠ none} ≃ σ` (`\label{def:edesing_main_homog_contact}`). -/
def baseOptionEquiv (σ : Type*) : {k : Option σ // k ≠ none} ≃ σ where
  toFun k := Option.get k.1 (Option.isSome_iff_ne_none.mpr k.2)
  invFun s := ⟨some s, Option.some_ne_none s⟩
  left_inv k := Subtype.ext (Option.some_get (Option.isSome_iff_ne_none.mpr k.2))
  right_inv _ := rfl
/-- Evaluation of `baseOptionEquiv` on `some s` (`\label{def:edesing_main_homog_contact}`). -/
@[simp] theorem baseOptionEquiv_apply_some {σ : Type*} (s : σ) : baseOptionEquiv σ ⟨some s,
    Option.some_ne_none s⟩ = s := rfl
/-- Inverse evaluation of `baseOptionEquiv` (`\label{def:edesing_main_homog_contact}`). -/
@[simp] theorem baseOptionEquiv_symm_apply {σ : Type*} (s : σ) : (baseOptionEquiv σ).symm s = ⟨some
    s, Option.some_ne_none s⟩ := rfl
/-- Evaluation prime `ker(eval x)` of `x : σ → K` (`\label{def:edesing_main_homog_contact}`). -/
noncomputable def evalPointPrime (K : Type*) [Field K] {σ : Type*} (x : σ → K) : PrimeSpectrum
    (MvPolynomial σ K) := ⟨RingHom.ker (MvPolynomial.eval x), RingHom.ker_isPrime
    (MvPolynomial.eval x)⟩
/-- Membership in `(evalPointPrime K x).asIdeal` (`\label{def:edesing_main_homog_contact}`). -/
@[simp] theorem mem_asIdeal_evalPointPrime_iff {K : Type*} [Field K] {σ : Type*} {x : σ → K} {f :
    MvPolynomial σ K} : f ∈ (evalPointPrime K x).asIdeal ↔ MvPolynomial.eval x f = 0 :=
    RingHom.mem_ker
/-- `evalPointPrime K 0 = originPrime K σ` (`\label{def:edesing_main_homog_contact}`,
`\label{def:edesing_cbnd_defs}`). -/
theorem evalPointPrime_zero_eq_originPrime (K : Type u) [Field K] (σ : Type u) : evalPointPrime K
    (0 : σ → K) = originPrime K σ := by
  ext f
  rw [mem_asIdeal_evalPointPrime_iff]
  change MvPolynomial.eval 0 f = 0 ↔ f ∈ MvPolynomial.idealOfVars σ K
  rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker, ← MvPolynomial.constantCoeff_taylor,
    MvPolynomial.taylor_zero]
/-- `evalPointPrime K p = ratPointPrime p` on `Fin n` (`\label{def:edesing_main_homog_contact}`,
`\label{def:edesing_mon_marked_ideal}`). -/
theorem evalPointPrime_eq_ratPointPrime {K : Type*} [Field K] {n : ℕ} (p : Fin n → K) :
    evalPointPrime K p = MonomialResolution.ratPointPrime p := by
  ext f
  rw [mem_asIdeal_evalPointPrime_iff, MonomialResolution.mem_asIdeal_ratPointPrime_iff,
    MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  have hmap : MvPolynomial.map (algebraMap K K) f = f := MvPolynomial.map_id f
  rw [hmap]
/-- `(evalPointPrime K x).asIdeal = maximalIdealAt x` (`\label{def:edesing_main_homog_contact}`,
`\label{def:edesing_qo_weierstrass_and_order}`). -/
theorem asIdeal_evalPointPrime_eq_maximalIdealAt {K : Type*} [Field K] {σ : Type*} (x : σ → K) :
    (evalPointPrime K x).asIdeal = QuasiOrdinaryWeierstrass.maximalIdealAt x := by
  apply le_antisymm
  · intro f hf
    rw [mem_asIdeal_evalPointPrime_iff] at hf
    have hmem0 : MvPolynomial.taylor x f ∈ MvPolynomial.idealOfVars σ K := by
      rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker, MvPolynomial.constantCoeff_taylor]
      exact hf
    have hinv : MvPolynomial.aeval (fun v : σ ↦ MvPolynomial.X v - MvPolynomial.C (x v))
        (MvPolynomial.taylor x f) = f := by
      have h1 : MvPolynomial.aeval (fun v : σ ↦ MvPolynomial.X v - MvPolynomial.C (x v))
          (MvPolynomial.taylor x f) = MvPolynomial.taylor (-x) (MvPolynomial.taylor x f) := by
        rw [MvPolynomial.taylor_apply]
        congr 1
        ext v
        simp [sub_eq_add_neg]
      rw [h1, MvPolynomial.taylor_neg_taylor]
    have himg : (MvPolynomial.idealOfVars σ K).map
        (MvPolynomial.aeval (fun v : σ ↦ MvPolynomial.X v - MvPolynomial.C (x v))).toRingHom ≤
        QuasiOrdinaryWeierstrass.maximalIdealAt x := by
      rw [QuasiOrdinaryWeierstrass.maximalIdealAt_def, MvPolynomial.idealOfVars, Ideal.map_span]
      refine Ideal.span_mono ?_
      rintro _ ⟨w, ⟨v, rfl⟩, rfl⟩
      exact ⟨v, by simp⟩
    rw [← hinv]
    exact himg (Ideal.mem_map_of_mem _ hmem0)
  · rw [QuasiOrdinaryWeierstrass.maximalIdealAt_def, Ideal.span_le]
    rintro _ ⟨v, rfl⟩
    rw [SetLike.mem_coe, mem_asIdeal_evalPointPrime_iff, map_sub, MvPolynomial.eval_X,
      MvPolynomial.eval_C, sub_self]
/-- Scheme-level Włodarczyk homogenized marked ideal (`\label{def:edesing_main_homog_contact}`,
`\label{def:edesing_hom_wlodarczyk_ideal}`). -/
noncomputable def homogenizedMarkedIdeal (K : Type u) [CommRing K] {σ : Type u} (I : Ideal
    (MvPolynomial σ K)) (b : ℕ) : MarkedIdeal (Spec (.of (MvPolynomial σ K))) := ⟨specIdealSheaf
    (wlodarczykIdeal K I b), b⟩
/-- Ideal sheaf of `homogenizedMarkedIdeal` (`\label{def:edesing_main_homog_contact}`). -/
@[simp] theorem homogenizedMarkedIdeal_ideal (K : Type u) [CommRing K] {σ : Type u} (I : Ideal
    (MvPolynomial σ K)) (b : ℕ) : (homogenizedMarkedIdeal K I b).ideal = specIdealSheaf
    (wlodarczykIdeal K I b) := rfl
/-- Multiplicity of `homogenizedMarkedIdeal` (`\label{def:edesing_main_homog_contact}`). -/
@[simp] theorem homogenizedMarkedIdeal_mult (K : Type u) [CommRing K] {σ : Type u} (I : Ideal
    (MvPolynomial σ K)) (b : ℕ) : (homogenizedMarkedIdeal K I b).mult = b := rfl
/-- Scheme-level tuned marked ideal (`\label{def:edesing_main_homog_contact}`). -/
noncomputable def tunedMarkedIdeal (K : Type u) [CommRing K] {σ : Type u} (I : Ideal (MvPolynomial
    σ K)) (b : ℕ) : MarkedIdeal (Spec (.of (MvPolynomial σ K))) := ⟨specIdealSheaf (tunedIdeal K I
    b), b.factorial⟩
/-- Ideal sheaf of `tunedMarkedIdeal` (`\label{def:edesing_main_homog_contact}`). -/
@[simp] theorem tunedMarkedIdeal_ideal (K : Type u) [CommRing K] {σ : Type u} (I : Ideal
    (MvPolynomial σ K)) (b : ℕ) : (tunedMarkedIdeal K I b).ideal = specIdealSheaf (tunedIdeal K I
    b) := rfl
/-- Multiplicity of `tunedMarkedIdeal` (`\label{def:edesing_main_homog_contact}`). -/
@[simp] theorem tunedMarkedIdeal_mult (K : Type u) [CommRing K] {σ : Type u} (I : Ideal
    (MvPolynomial σ K)) (b : ℕ) : (tunedMarkedIdeal K I b).mult = b.factorial := rfl
/-- Base shift `u_D` (`\label{def:edesing_main_homog_contact}`). -/
noncomputable def contactBaseShift {σ : Type*} {K : Type*} [CommRing K] {I : Ideal (MvPolynomial
    (Option σ) K)} {b : ℕ} (D : MaximalContactHypersurface σ K I b) : MvPolynomial (Option σ) K :=
    MvPolynomial.rename Option.some ((MvPolynomial.optionEquivLeft K σ D.carrier).coeff 0)
/-- Unfolding of `contactBaseShift` (`\label{def:edesing_main_homog_contact}`). -/
theorem contactBaseShift_def {σ : Type*} {K : Type*} [CommRing K] {I : Ideal (MvPolynomial (Option
    σ) K)} {b : ℕ} (D : MaximalContactHypersurface σ K I b) : contactBaseShift D =
    MvPolynomial.rename Option.some ((MvPolynomial.optionEquivLeft K σ D.carrier).coeff 0) := rfl
/-- `contactBaseShift D` does not contain `none` (`\label{def:edesing_main_homog_contact}`). -/
theorem notMem_vars_contactBaseShift {σ : Type*} {K : Type*} [CommRing K] {I : Ideal (MvPolynomial
    (Option σ) K)} {b : ℕ} (D : MaximalContactHypersurface σ K I b) : (none : Option σ) ∉
    (contactBaseShift D).vars := by
  classical
  intro hmem
  obtain ⟨s, -, hs⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename Option.some _ hmem)
  exact Option.some_ne_none s hs
/-- `pderiv none (contactBaseShift D) = 0` (`\label{def:edesing_main_homog_contact}`). -/
@[simp] theorem pderiv_none_contactBaseShift {σ : Type*} {K : Type*} [CommRing K] {I : Ideal
    (MvPolynomial (Option σ) K)} {b : ℕ} (D : MaximalContactHypersurface σ K I b) :
    MvPolynomial.pderiv (none : Option σ) (contactBaseShift D) = 0 :=
    MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_contactBaseShift D)
/-- Contact restriction of `wlodarczykIdeal` (`\label{def:edesing_main_homog_contact}`,
`\label{def:edesing_hom_shear_restriction}`). -/
noncomputable def restrictContactWlodarczykIdeal {σ : Type*} [DecidableEq σ] {K : Type*} [CommRing
    K] {I : Ideal (MvPolynomial (Option σ) K)} {b : ℕ} (D : MaximalContactHypersurface σ K I b) :
    Ideal (MvPolynomial σ K) := (restrictHyperplaneShear (none : Option σ) (contactBaseShift D)
    (wlodarczykIdeal K I b)).map (MvPolynomial.renameEquiv K (baseOptionEquiv σ)).toRingHom
/-- Unfolding of `restrictContactWlodarczykIdeal` (`\label{def:edesing_main_homog_contact}`). -/
theorem restrictContactWlodarczykIdeal_def {σ : Type*} [DecidableEq σ] {K : Type*} [CommRing K] {I
    : Ideal (MvPolynomial (Option σ) K)} {b : ℕ} (D : MaximalContactHypersurface σ K I b) :
    restrictContactWlodarczykIdeal D = (restrictHyperplaneShear (none : Option σ) (contactBaseShift
    D) (wlodarczykIdeal K I b)).map (MvPolynomial.renameEquiv K (baseOptionEquiv σ)).toRingHom :=
    rfl
/-- Contact restriction of `tunedIdeal` (`\label{def:edesing_main_homog_contact}`). -/
noncomputable def restrictContactTunedIdeal {σ : Type*} [DecidableEq σ] {K : Type*} [CommRing K] {I
    : Ideal (MvPolynomial (Option σ) K)} {b : ℕ} (D : MaximalContactHypersurface σ K I b) : Ideal
    (MvPolynomial σ K) := (restrictHyperplaneShear (none : Option σ) (contactBaseShift D)
    (tunedIdeal K I b)).map (MvPolynomial.renameEquiv K (baseOptionEquiv σ)).toRingHom
/-- Unfolding of `restrictContactTunedIdeal` (`\label{def:edesing_main_homog_contact}`). -/
theorem restrictContactTunedIdeal_def {σ : Type*} [DecidableEq σ] {K : Type*} [CommRing K] {I :
    Ideal (MvPolynomial (Option σ) K)} {b : ℕ} (D : MaximalContactHypersurface σ K I b) :
    restrictContactTunedIdeal D = (restrictHyperplaneShear (none : Option σ) (contactBaseShift D)
    (tunedIdeal K I b)).map (MvPolynomial.renameEquiv K (baseOptionEquiv σ)).toRingHom := rfl
private noncomputable def taylorRingEquiv (K : Type*) [CommRing K] {σ : Type*} (x : σ → K) :
    MvPolynomial σ K ≃+* MvPolynomial σ K where
  toFun := MvPolynomial.taylor x
  invFun := MvPolynomial.taylor (-x)
  left_inv := MvPolynomial.taylor_neg_taylor x
  right_inv p := by simpa only [neg_neg] using MvPolynomial.taylor_neg_taylor (-x) p
  map_mul' := map_mul (MvPolynomial.taylor x)
  map_add' := map_add (MvPolynomial.taylor x)
private lemma orderAt_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (I :
    Ideal R) (p : PrimeSpectrum S) : (I.map e.toRingHom).orderAt p = I.orderAt (PrimeSpectrum.comap
    e.toRingHom p) := by
  let q : PrimeSpectrum R := PrimeSpectrum.comap e.toRingHom p
  have hsub : q.asIdeal.primeCompl.map e.toMonoidHom = p.asIdeal.primeCompl := by
    ext s
    refine ⟨fun ⟨r, hr, hrs⟩ hsp ↦ hr ?_,
      fun hsp ↦ ⟨e.symm s, fun hrq ↦ hsp ?_, e.apply_symm_apply s⟩⟩
    · have hrs' : e r = s := hrs
      change e r ∈ p.asIdeal
      rwa [hrs']
    · have hs : e (e.symm s) ∈ p.asIdeal := hrq
      rwa [e.apply_symm_apply] at hs
  let eLoc := IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime q.asIdeal)
    (Localization.AtPrime p.asIdeal) e hsub
  have hf : eLoc.toRingHom.comp (algebraMap R (Localization.AtPrime q.asIdeal)) = (algebraMap S
    (Localization.AtPrime p.asIdeal)).comp e.toRingHom := RingHom.ext
    (IsLocalization.ringEquivOfRingEquiv_eq hsub)
  have hmax : (IsLocalRing.maximalIdeal (Localization.AtPrime q.asIdeal)).map eLoc.toRingHom =
      IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal) := by
    ext z
    rw [Ideal.mem_map_iff_of_surjective eLoc.toRingHom eLoc.surjective]
    refine ⟨fun ⟨w, hw, hwz⟩ ↦ ?_, fun hz ↦ ⟨eLoc.symm z, ?_, eLoc.apply_symm_apply z⟩⟩
    · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hw ⊢
      exact fun hu ↦ hw (by simpa [← hwz] using hu.map eLoc.symm.toRingHom)
    · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hz ⊢
      exact fun hu ↦ hz (by simpa using hu.map eLoc.toRingHom)
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  rw [Ideal.natCast_le_orderAt_iff, Ideal.natCast_le_orderAt_iff, Ideal.map_map, ← hf, ←
    Ideal.map_map, ← hmax, ← Ideal.map_pow, Ideal.map_le_iff_le_comap, Ideal.comap_map_of_bijective
    eLoc.toRingHom eLoc.bijective]
private lemma orderAt_span_singleton_evalPointPrime (K : Type u) [Field K] {σ : Type u} (f :
    MvPolynomial σ K) (x : σ → K) : (Ideal.span {f}).orderAt (evalPointPrime K x) = f.orderAt x
    := by
  have hcomap : PrimeSpectrum.comap (taylorRingEquiv K x).toRingHom (originPrime K σ) =
      evalPointPrime K x := by
    rw [← evalPointPrime_zero_eq_originPrime K σ]
    ext g
    change MvPolynomial.eval 0 (MvPolynomial.taylor x g) = 0 ↔ MvPolynomial.eval x g = 0
    rw [MvPolynomial.eval_taylor, zero_add]
  rw [← hcomap, ← orderAt_map_ringEquiv (taylorRingEquiv K x), Ideal.map_span, Set.image_singleton,
    orderAt_span_singleton_originPrime]
  change (MvPolynomial.taylor x f).orderAt 0 = f.orderAt x
  rw [MvPolynomial.orderAt_taylor, zero_add]
/-- `ratSingLocus` via `evalPointPrime` (`\label{thm:edesing_main_wlodarczyk_tschirnhaus}`). -/
theorem mem_ratSingLocus_iff_le_orderAt_evalPointPrime (K : Type u) [Field K] {σ : Type u} (J :
    Ideal (MvPolynomial σ K)) (B : ℕ) (x : σ → K) : x ∈ ratSingLocus J B ↔ (B : ℕ∞) ≤ J.orderAt
    (evalPointPrime K x) := by
  rw [mem_ratSingLocus_iff]
  refine ⟨fun hx ↦ ?_, fun hord P hP ↦ ?_⟩
  · rw [Ideal.natCast_le_orderAt_iff, Ideal.map_le_iff_le_comap]
    intro P hP
    have hPB : (B : ℕ∞) ≤ (Ideal.span {P}).orderAt (evalPointPrime K x) := by
      rw [orderAt_span_singleton_evalPointPrime]
      exact hx P hP
    rwa [Ideal.natCast_le_orderAt_iff, Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem]
      at hPB
  · rw [← orderAt_span_singleton_evalPointPrime K P x]
    exact hord.trans (Ideal.orderAt_anti ((Ideal.span_singleton_le_iff_mem J).mpr hP) _)
/-- `ratSingLocus` vs `specIdealSheaf` (`\label{thm:edesing_main_wlodarczyk_tschirnhaus}`). -/
theorem mem_ratSingLocus_iff_mem_singularLocus_specIdealSheaf (K : Type u) [Field K] {σ : Type u}
    (J : Ideal (MvPolynomial σ K)) (B : ℕ) (x : σ → K) : x ∈ ratSingLocus J B ↔ (evalPointPrime K x
    : Spec (.of (MvPolynomial σ K))) ∈ (⟨specIdealSheaf J, B⟩ : MarkedIdeal (Spec (.of
    (MvPolynomial σ K)))).singularLocus := by
  let pt : Spec (.of (MvPolynomial σ K)) := evalPointPrime K x
  change x ∈ ratSingLocus J B ↔ pt ∈ (⟨specIdealSheaf J, B⟩ : MarkedIdeal (Spec (.of (MvPolynomial
    σ K)))).singularLocus
  rw [mem_ratSingLocus_iff_le_orderAt_evalPointPrime, MarkedIdeal.mem_singularLocus_iff]
  dsimp only
  rw [orderAt_specIdealSheaf J (evalPointPrime K x)]
/-- Homogenized `singularLocus` (`\label{thm:edesing_main_wlodarczyk_tschirnhaus}`,
`\label{thm:edesing_hom_order_preservation}`). -/
theorem singularLocus_homogenizedMarkedIdeal_eq (K : Type u) [CommRing K] {σ : Type u} (I : Ideal
    (MvPolynomial σ K)) (b : ℕ) : (homogenizedMarkedIdeal K I b).singularLocus = (⟨specIdealSheaf
    I, b⟩ : MarkedIdeal (Spec (.of (MvPolynomial σ K)))).singularLocus := by
  ext p
  rw [MarkedIdeal.mem_singularLocus_iff, MarkedIdeal.mem_singularLocus_iff,
    homogenizedMarkedIdeal_ideal, homogenizedMarkedIdeal_mult]
  dsimp only
  have hp1 : (specIdealSheaf (wlodarczykIdeal K I b)).orderAt p = (wlodarczykIdeal K I b).orderAt p
    := orderAt_specIdealSheaf _ p
  have hp2 : (specIdealSheaf I).orderAt p = I.orderAt p := orderAt_specIdealSheaf I p
  rw [hp1, hp2]
  exact (orderAt_wlodarczykIdeal_ge_iff I p b).symm
/-- Homogenized `ratSingLocus` (`\label{thm:edesing_main_wlodarczyk_tschirnhaus}`). -/
theorem ratSingLocus_wlodarczykIdeal_eq (K : Type u) [Field K] {σ : Type u} (I : Ideal
    (MvPolynomial σ K)) (b : ℕ) : ratSingLocus (wlodarczykIdeal K I b) b = ratSingLocus I b := by
  ext x
  rw [mem_ratSingLocus_iff_le_orderAt_evalPointPrime,
    mem_ratSingLocus_iff_le_orderAt_evalPointPrime, ← orderAt_wlodarczykIdeal_ge_iff]
private lemma le_of_factorial_le_div_nsmul {b : ℕ} (hb : 0 < b) {v : ℕ∞} (hord : (b.factorial : ℕ∞)
    ≤ (b.factorial / b) • v) : (b : ℕ∞) ≤ v := by
  cases v with
  | top => exact le_top
  | coe m =>
    have hdiv_pos : 0 < b.factorial / b := Nat.div_pos b.self_le_factorial hb
    have hmul : (b.factorial / b) * b = b.factorial := Nat.div_mul_cancel (Nat.dvd_factorial hb
      (le_refl b))
    rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.cast_le] at hord
    have hord' : (b.factorial / b) * b ≤ (b.factorial / b) * m := hmul.trans_le hord
    exact Nat.cast_le.mpr (le_of_not_gt fun hlt ↦ not_le.mpr (Nat.mul_lt_mul_of_pos_left hlt
      hdiv_pos) hord')
/-- Tuned `singularLocus` (`\label{thm:edesing_main_wlodarczyk_tschirnhaus}`). -/
theorem singularLocus_tunedMarkedIdeal_eq (K : Type u) [Field K] {σ : Type u} [Finite σ] (I : Ideal
    (MvPolynomial σ K)) {b : ℕ} (hb : 0 < b) : (tunedMarkedIdeal K I b).singularLocus =
    (⟨specIdealSheaf I, b⟩ : MarkedIdeal (Spec (.of (MvPolynomial σ K)))).singularLocus := by
  ext p
  rw [MarkedIdeal.mem_singularLocus_iff, MarkedIdeal.mem_singularLocus_iff, tunedMarkedIdeal_ideal,
    tunedMarkedIdeal_mult]
  dsimp only
  refine ⟨fun hge ↦ ?_, fun hge ↦ ?_⟩
  · have h0 := derivStep_pow_le_tunedIdeal (K := K) I ⟨0, hb⟩
    rw [derivStep_zero, Nat.sub_zero] at h0
    have hsheaf : specIdealSheaf I ^ (b.factorial / b) ≤ specIdealSheaf (tunedIdeal K I b) := by
      rw [← specIdealSheaf_pow, specIdealSheaf_le_iff]
      exact h0
    have hord := hge.trans (Scheme.IdealSheafData.orderAt_anti hsheaf p)
    rw [CompanionIdeal.orderAt_pow_of_isRegular] at hord
    exact le_of_factorial_le_div_nsmul hb hord
  · have hp1 : (specIdealSheaf (tunedIdeal K I b)).orderAt p = (tunedIdeal K I b).orderAt p :=
      orderAt_specIdealSheaf _ p
    have hp2 : (specIdealSheaf I).orderAt p = I.orderAt p := orderAt_specIdealSheaf I p
    rw [hp1]
    rw [hp2] at hge
    exact orderAt_tunedIdeal_ge hge
/-- Tuned `ratSingLocus` (`\label{thm:edesing_main_wlodarczyk_tschirnhaus}`). -/
theorem ratSingLocus_tunedIdeal_eq (K : Type u) [Field K] {σ : Type u} (I : Ideal (MvPolynomial σ
    K)) {b : ℕ} (hb : 0 < b) : ratSingLocus (tunedIdeal K I b) b.factorial = ratSingLocus I b := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [mem_ratSingLocus_iff] at hx ⊢
    intro P hP
    have h0 := derivStep_pow_le_tunedIdeal (K := K) I ⟨0, hb⟩
    rw [derivStep_zero, Nat.sub_zero] at h0
    have hord := hx _ (h0 (Ideal.pow_mem_pow hP _))
    rw [MvPolynomial.orderAt_pow] at hord
    exact le_of_factorial_le_div_nsmul hb hord
  · rw [mem_ratSingLocus_iff_le_orderAt_evalPointPrime] at hx ⊢
    exact orderAt_tunedIdeal_ge hx
/-- `zDerivIdeal k I ≤ derivStep K k I` (`\label{thm:edesing_main_wlodarczyk_tschirnhaus}`,
`\label{prop:edesing_hom_basic_properties}`). -/
theorem zDerivIdeal_le_derivStep (K : Type*) [CommRing K] {σ : Type*} (k : ℕ) (I : Ideal
    (MvPolynomial (Option σ) K)) : zDerivIdeal k I ≤ derivStep K k I := by
  refine Ideal.span_le.mpr ?_
  rintro Q ⟨j, hjk, P, hP, rfl⟩
  rw [SetLike.mem_coe]
  have hP0 : P ∈ derivStep K 0 I := by rwa [derivStep_zero]
  have hhasse := hasseDeriv_mem_derivStep (Finsupp.single (none : Option σ) j) hP0
  rw [zero_add, Finsupp.degree_single] at hhasse
  rw [← MvPolynomial.factorial_smul_hasseDeriv_single (none : Option σ) j P]
  exact Submodule.smul_of_tower_mem _ j.factorial (derivStep_mono_left hjk I hhasse)
/-- `D.carrier ∈ derivStep K (b - 1) I` (`\label{thm:edesing_main_wlodarczyk_tschirnhaus}`). -/
theorem carrier_mem_derivStep {σ : Type*} {K : Type*} [CommRing K] {I : Ideal (MvPolynomial (Option
    σ) K)} {b : ℕ} (D : MaximalContactHypersurface σ K I b) : D.carrier ∈ derivStep K (b - 1) I :=
    zDerivIdeal_le_derivStep K (b - 1) I D.carrier_mem_zDerivIdeal
/-- Contact shift difference (`\label{thm:edesing_main_wlodarczyk_tschirnhaus}`,
`\label{prop:edesing_hom_taylor_expansion}`). -/
theorem contactBaseShift_sub_mem_derivStep {σ : Type*} {K : Type*} [Field K] [CharZero K] {I :
    Ideal (MvPolynomial (Option σ) K)} {b : ℕ} (D₁ D₂ : MaximalContactHypersurface σ K I b) :
    contactBaseShift D₁ - contactBaseShift D₂ ∈ derivStep K (b - 1) I := by
  have heq : contactBaseShift D₁ - contactBaseShift D₂ = D₁.carrier - D₂.carrier := by
    rw [D₁.carrier_eq_X_none_add_rename_some, D₂.carrier_eq_X_none_add_rename_some, ←
      contactBaseShift_def, ← contactBaseShift_def]
    ring
  rw [heq]
  exact Ideal.sub_mem _ (carrier_mem_derivStep D₁) (carrier_mem_derivStep D₂)
private lemma restrictHyperplaneShear_eq_of_shear_invariant {σ : Type*} [DecidableEq σ] {K : Type*}
    [CommRing K] {J : Ideal (MvPolynomial (Option σ) K)} {u₁ u₂ : MvPolynomial (Option σ) K}
    (hδ_vars : (none : Option σ) ∉ (u₂ - u₁).vars) (hinv : J.map (shearAlgEquiv (none : Option σ)
    (u₂ - u₁) hδ_vars).toRingHom = J) : restrictHyperplaneShear (none : Option σ) u₁ J =
    restrictHyperplaneShear (none : Option σ) u₂ J := by
  have halg : (projBaseAlgHom K (none : Option σ)).comp (substVarAlgHom (none : Option σ) (-u₁)) =
      ((projBaseAlgHom K (none : Option σ)).comp (substVarAlgHom (none : Option σ) (-u₂))).comp
        (shearAlgEquiv (none : Option σ) (u₂ - u₁) hδ_vars).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro o
    cases o with
    | none =>
      change projBaseAlgHom K none (substVarAlgHom none (-u₁) (MvPolynomial.X none)) =
        projBaseAlgHom K none (substVarAlgHom none (-u₂) (substVarAlgHom none (MvPolynomial.X none
        + (u₂ - u₁)) (MvPolynomial.X none)))
      rw [substVarAlgHom_X_same, substVarAlgHom_X_same, map_add, substVarAlgHom_X_same,
        substVarAlgHom_eq_self_of_notMem_vars hδ_vars]
      have hadd : -u₂ + (u₂ - u₁) = -u₁ := by ring
      rw [hadd]
    | some s =>
      have hne : (some s : Option σ) ≠ none := Option.some_ne_none s
      change projBaseAlgHom K none (substVarAlgHom none (-u₁) (MvPolynomial.X (some s))) =
        projBaseAlgHom K none (substVarAlgHom none (-u₂) (substVarAlgHom none (MvPolynomial.X none
        + (u₂ - u₁)) (MvPolynomial.X (some s))))
      rw [substVarAlgHom_X_of_ne hne, substVarAlgHom_X_of_ne hne, substVarAlgHom_X_of_ne hne]
  have hcomp : ((projBaseAlgHom K (none : Option σ)).comp
      (substVarAlgHom (none : Option σ) (-u₁))).toRingHom =
      ((projBaseAlgHom K (none : Option σ)).comp
        (substVarAlgHom (none : Option σ) (-u₂))).toRingHom.comp
          (shearAlgEquiv (none : Option σ) (u₂ - u₁) hδ_vars).toRingHom := by
    rw [halg]
    rfl
  change J.map ((projBaseAlgHom K (none : Option σ)).comp (substVarAlgHom (none : Option σ)
    (-u₁))).toRingHom = J.map ((projBaseAlgHom K (none : Option σ)).comp (substVarAlgHom (none :
    Option σ) (-u₂))).toRingHom
  rw [hcomp, ← Ideal.map_map, hinv]
/-- Contact invariance of `wlodarczykIdeal` (`\label{thm:edesing_main_wlodarczyk_tschirnhaus}`,
`\label{thm:edesing_hom_shear_invariance}`). -/
theorem restrictContactWlodarczykIdeal_eq {σ : Type*} [DecidableEq σ] {K : Type*} [Field K]
    [CharZero K] {I : Ideal (MvPolynomial (Option σ) K)} {b : ℕ} (D₁ D₂ :
    MaximalContactHypersurface σ K I b) : restrictContactWlodarczykIdeal D₁ =
    restrictContactWlodarczykIdeal D₂ := by
  have hδ_mem := contactBaseShift_sub_mem_derivStep D₂ D₁
  have hδ_pderiv : MvPolynomial.pderiv (none : Option σ)
      (contactBaseShift D₂ - contactBaseShift D₁) = 0 := by
    rw [map_sub, pderiv_none_contactBaseShift, pderiv_none_contactBaseShift, sub_self]
  have hδ_vars := (pderiv_eq_zero_iff_notMem_vars (none : Option σ) _).mp hδ_pderiv
  rw [restrictContactWlodarczykIdeal_def, restrictContactWlodarczykIdeal_def,
    restrictHyperplaneShear_eq_of_shear_invariant hδ_vars (map_shearAlgEquiv_wlodarczykIdeal I b
    none hδ_mem hδ_vars)]
/-- Contact invariance of `tunedIdeal` (`\label{thm:edesing_main_wlodarczyk_tschirnhaus}`). -/
theorem restrictContactTunedIdeal_eq {σ : Type*} [DecidableEq σ] {K : Type*} [Field K] [CharZero K]
    {I : Ideal (MvPolynomial (Option σ) K)} {b : ℕ} (D₁ D₂ : MaximalContactHypersurface σ K I b) :
    restrictContactTunedIdeal D₁ = restrictContactTunedIdeal D₂ := by
  have hδ_mem := contactBaseShift_sub_mem_derivStep D₂ D₁
  have hδ_pderiv : MvPolynomial.pderiv (none : Option σ)
      (contactBaseShift D₂ - contactBaseShift D₁) = 0 := by
    rw [map_sub, pderiv_none_contactBaseShift, pderiv_none_contactBaseShift, sub_self]
  have hδ_vars := (pderiv_eq_zero_iff_notMem_vars (none : Option σ) _).mp hδ_pderiv
  rw [restrictContactTunedIdeal_def, restrictContactTunedIdeal_def,
    restrictHyperplaneShear_eq_of_shear_invariant hδ_vars (map_shearAlgEquiv_tunedIdeal I b none
    hδ_mem hδ_vars)]
/-- Tschirnhaus contact shift (`\label{thm:edesing_main_wlodarczyk_tschirnhaus}`). -/
theorem contactBaseShift_tschirnhausMaximalContact {σ : Type*} {K : Type*} [Field K] [CharZero K]
    {I : Ideal (MvPolynomial (Option σ) K)} {b : ℕ} {f : Polynomial (MvPolynomial σ K)} (hw :
    IsWeierstrassOfOrder b f) (hfI : (MvPolynomial.optionEquivLeft K σ).symm f ∈ I) :
    contactBaseShift (tschirnhausMaximalContact hw hfI) = MvPolynomial.rename Option.some
    (tschirnhausShift f) := by
  rw [contactBaseShift_def, tschirnhausMaximalContact_carrier, AlgEquiv.apply_symm_apply,
    tschirnhausCoord_of_natDegree_eq hw.2.2]
  have hc0 : (Polynomial.X + Polynomial.C ((b : K)⁻¹ • f.coeff (b - 1))).coeff 0 =
      tschirnhausShift f := by
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_zero, zero_add, Polynomial.coeff_C_zero]
    change (b : K)⁻¹ • f.coeff (b - 1) = (f.natDegree : K)⁻¹ • f.coeff (f.natDegree - 1)
    rw [hw.2.2]
  rw [hc0]
private noncomputable def evalAtBaseShiftAlgHom {σ : Type*} [DecidableEq σ] (K : Type*) [CommRing
    K] (s : MvPolynomial σ K) : MvPolynomial (Option σ) K →ₐ[K] MvPolynomial σ K :=
    (MvPolynomial.renameEquiv K (baseOptionEquiv σ)).toAlgHom.comp ((projBaseAlgHom K (none :
    Option σ)).comp (substVarAlgHom (none : Option σ) (-MvPolynomial.rename Option.some s)))
private lemma evalAtBaseShiftAlgHom_eq_aeval {σ : Type*} [DecidableEq σ] (K : Type*) [CommRing K]
    (s : MvPolynomial σ K) : evalAtBaseShiftAlgHom K s = MvPolynomial.aeval (fun o : Option σ ↦
    Option.elim o (-s) MvPolynomial.X) := by
  have hsome : ∀ p : MvPolynomial σ K,
      (MvPolynomial.renameEquiv K (baseOptionEquiv σ))
        (projBaseAlgHom K (none : Option σ) (MvPolynomial.rename Option.some p)) = p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r => simp
    | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | mul_X p₁ v ih =>
      have hne : (some v : Option σ) ≠ none := Option.some_ne_none v
      have hproj : projBaseAlgHom K (none : Option σ) (MvPolynomial.X (some v)) =
          MvPolynomial.X (⟨some v, hne⟩ : {k : Option σ // k ≠ none}) := by
        change MvPolynomial.aeval _ (MvPolynomial.X (some v)) = _
        simp [hne]
      rw [map_mul, MvPolynomial.rename_X, map_mul, map_mul, ih, hproj]
      simp
  apply MvPolynomial.algHom_ext
  intro o
  cases o with
  | none =>
    change (MvPolynomial.renameEquiv K (baseOptionEquiv σ))
        (projBaseAlgHom K none
          (substVarAlgHom none (-MvPolynomial.rename Option.some s) (MvPolynomial.X none))) =
      MvPolynomial.aeval (fun o : Option σ ↦ Option.elim o (-s) MvPolynomial.X)
        (MvPolynomial.X none)
    rw [substVarAlgHom_X_same, map_neg, map_neg, hsome s, MvPolynomial.aeval_X, Option.elim_none]
  | some v =>
    have hne : (some v : Option σ) ≠ none := Option.some_ne_none v
    change (MvPolynomial.renameEquiv K (baseOptionEquiv σ))
        (projBaseAlgHom K none
          (substVarAlgHom none (-MvPolynomial.rename Option.some s) (MvPolynomial.X (some v)))) =
      MvPolynomial.aeval (fun o : Option σ ↦ Option.elim o (-s) MvPolynomial.X)
        (MvPolynomial.X (some v))
    rw [substVarAlgHom_X_of_ne hne, MvPolynomial.aeval_X, Option.elim_some]
    rw [← MvPolynomial.rename_X Option.some v]
    exact hsome (MvPolynomial.X v)
private lemma optionEquivLeft_hasseDeriv_single_none {σ : Type*} (K : Type*) [CommRing K] (k : ℕ)
    (P : MvPolynomial (Option σ) K) : MvPolynomial.optionEquivLeft K σ (MvPolynomial.hasseDeriv
    (Finsupp.single (none : Option σ) k) P) = Polynomial.hasseDeriv k (MvPolynomial.optionEquivLeft
    K σ P) := by
  have hopt_mon : ∀ (d : Option σ →₀ ℕ) (a : K),
      MvPolynomial.optionEquivLeft K σ (MvPolynomial.monomial d a) =
        Polynomial.monomial (d none)
          (MvPolynomial.monomial (d.comapDomain Option.some (Option.some_injective σ).injOn) a) :=
    fun d a ↦ by
    have hd : MvPolynomial.monomial d a =
        MvPolynomial.rename Option.some
          (MvPolynomial.monomial (d.comapDomain Option.some (Option.some_injective σ).injOn) a) *
          (MvPolynomial.X (none : Option σ) : MvPolynomial (Option σ) K) ^ d none := by
      rw [MvPolynomial.rename_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one]
      congr 2
      ext o
      cases o with
      | none =>
        have h0 : (Finsupp.mapDomain Option.some
            (d.comapDomain Option.some (Option.some_injective σ).injOn)) none = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]
          rintro ⟨s, hs⟩
          exact Option.some_ne_none s hs
        rw [Finsupp.add_apply, h0, zero_add, Finsupp.single_eq_same]
      | some s =>
        rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (Option.some_injective σ),
          Finsupp.comapDomain_apply]
        simp [Option.some_ne_none s]
    have hren : ∀ q : MvPolynomial σ K,
        MvPolynomial.optionEquivLeft K σ (MvPolynomial.rename Option.some q) = Polynomial.C q :=
      fun q ↦ by
      induction q using MvPolynomial.induction_on with
      | C c => simp
      | add q₁ q₂ h₁ h₂ => simp [h₁, h₂]
      | mul_X q₁ s ih => simp [ih]
    rw [hd, map_mul, map_pow, MvPolynomial.optionEquivLeft_X_none, hren,
      Polynomial.C_mul_X_pow_eq_monomial]
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | monomial m r =>
    rw [MvPolynomial.hasseDeriv_monomial, Finsupp.prod_single_index (by simp), hopt_mon, hopt_mon,
      Polynomial.hasseDeriv_monomial]
    have hcomap : (m - Finsupp.single (none : Option σ) k).comapDomain Option.some
        (Option.some_injective σ).injOn =
        m.comapDomain Option.some (Option.some_injective σ).injOn := by
      ext s
      rw [Finsupp.comapDomain_apply, Finsupp.comapDomain_apply, Finsupp.tsub_apply]
      simp [Option.some_ne_none s]
    rw [hcomap, Finsupp.tsub_apply, Finsupp.single_eq_same]
    congr 1
    rw [← MvPolynomial.C_mul_monomial, map_natCast]
private lemma aeval_optionElim_eq_eval_optionEquivLeft {σ : Type*} (K : Type*) [CommRing K] (s :
    MvPolynomial σ K) (P : MvPolynomial (Option σ) K) : MvPolynomial.aeval (fun o : Option σ ↦
    Option.elim o (-s) MvPolynomial.X) P = Polynomial.eval (-s) (MvPolynomial.optionEquivLeft K σ
    P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, Polynomial.eval_add, h₁, h₂]
  | mul_X p₁ o ih =>
    cases o with
    | none =>
      rw [map_mul, map_mul, Polynomial.eval_mul, ih, MvPolynomial.aeval_X, Option.elim_none,
        MvPolynomial.optionEquivLeft_X_none, Polynomial.eval_X]
    | some v =>
      rw [map_mul, map_mul, Polynomial.eval_mul, ih, MvPolynomial.aeval_X, Option.elim_some,
        MvPolynomial.optionEquivLeft_X_some, Polynomial.eval_C]
/-- `coeffIdeal` in tuned restriction (`\label{thm:edesing_main_wlodarczyk_tschirnhaus}`). -/
theorem coeffIdeal_tschirnhausCentered_le_restrictContactTunedIdeal {σ : Type*} [DecidableEq σ] {K
    : Type*} [Field K] [CharZero K] {I : Ideal (MvPolynomial (Option σ) K)} {b : ℕ} {f : Polynomial
    (MvPolynomial σ K)} (hw : IsWeierstrassOfOrder b f) (hfI : (MvPolynomial.optionEquivLeft K
    σ).symm f ∈ I) (D : MaximalContactHypersurface σ K I b) : coeffIdeal (tschirnhausCentered f) b
    ≤ restrictContactTunedIdeal D := by
  rw [restrictContactTunedIdeal_eq D (tschirnhausMaximalContact hw hfI)]
  refine Ideal.span_le.mpr ?_
  rintro p ⟨k, hkb, rfl⟩
  rw [SetLike.mem_coe, restrictContactTunedIdeal_def, contactBaseShift_tschirnhausMaximalContact hw
    hfI]
  change (tschirnhausCentered f).coeff k ^ coeffWeight b k ∈ ((tunedIdeal K I b).map
    ((projBaseAlgHom K (none : Option σ)).comp (substVarAlgHom (none : Option σ)
    (-MvPolynomial.rename Option.some (tschirnhausShift f)))).toRingHom).map
    (MvPolynomial.renameEquiv K (baseOptionEquiv σ)).toRingHom
  rw [Ideal.map_map]
  change (tschirnhausCentered f).coeff k ^ coeffWeight b k ∈ (tunedIdeal K I b).map
    (evalAtBaseShiftAlgHom K (tschirnhausShift f)).toRingHom
  let F_mv := (MvPolynomial.optionEquivLeft K σ).symm f
  have hF0 : F_mv ∈ derivStep K 0 I := by rwa [derivStep_zero]
  have hhasse : MvPolynomial.hasseDeriv (Finsupp.single (none : Option σ) k) F_mv ∈
      derivStep K k I := by
    have hh := hasseDeriv_mem_derivStep (Finsupp.single (none : Option σ) k) hF0
    rwa [zero_add, Finsupp.degree_single] at hh
  have hpow := derivStep_pow_le_tunedIdeal I ⟨k, hkb⟩ (Ideal.pow_mem_pow hhasse _)
  have heval_coeff : evalAtBaseShiftAlgHom K (tschirnhausShift f)
      (MvPolynomial.hasseDeriv (Finsupp.single (none : Option σ) k) F_mv) =
      (tschirnhausCentered f).coeff k := by
    rw [evalAtBaseShiftAlgHom_eq_aeval, aeval_optionElim_eq_eval_optionEquivLeft,
      optionEquivLeft_hasseDeriv_single_none, AlgEquiv.apply_symm_apply, ← Polynomial.taylor_coeff]
    rfl
  rw [← heval_coeff, ← map_pow]
  exact Ideal.mem_map_of_mem _ hpow
/-- Tuned `ratSingLocus` vs `singLocus` (`\label{thm:edesing_main_wlodarczyk_tschirnhaus}`). -/
theorem ratSingLocus_restrictContactTunedIdeal_eq_coeffSingLocus {σ : Type u} [DecidableEq σ] {K :
    Type u} [Field K] [CharZero K] {b : ℕ} {f : Polynomial (MvPolynomial σ K)} (hw :
    IsWeierstrassOfOrder b f) (D : MaximalContactHypersurface σ K (Ideal.span
    {(MvPolynomial.optionEquivLeft K σ).symm f}) b) : ratSingLocus (restrictContactTunedIdeal D)
    b.factorial = (coeffMarkedIdeal (tschirnhausCentered f) b).singLocus := by
  let I := Ideal.span {(MvPolynomial.optionEquivLeft K σ).symm f}
  have hfI : (MvPolynomial.optionEquivLeft K σ).symm f ∈ I := Ideal.subset_span (Set.mem_singleton
    _)
  ext y₀
  refine ⟨fun hy₀ ↦ ?_, fun hy₀ ↦ ?_⟩
  · rw [MarkedPolyIdeal.mem_singLocus_iff]
    exact fun P hP ↦ (mem_ratSingLocus_iff.mp hy₀) P
      (coeffIdeal_tschirnhausCentered_le_restrictContactTunedIdeal hw hfI D hP)
  · rw [restrictContactTunedIdeal_eq D (tschirnhausMaximalContact hw hfI),
      restrictContactTunedIdeal_def, contactBaseShift_tschirnhausMaximalContact hw hfI]
    change y₀ ∈ ratSingLocus (((tunedIdeal K I b).map ((projBaseAlgHom K (none : Option σ)).comp
      (substVarAlgHom (none : Option σ) (-MvPolynomial.rename Option.some (tschirnhausShift
      f)))).toRingHom).map (MvPolynomial.renameEquiv K (baseOptionEquiv σ)).toRingHom) b.factorial
    rw [Ideal.map_map]
    change y₀ ∈ ratSingLocus ((tunedIdeal K I b).map (evalAtBaseShiftAlgHom K (tschirnhausShift
      f)).toRingHom) b.factorial
    let x₀ := ((weierstrassSingLocusEquiv hw).symm ⟨y₀, hy₀⟩).1
    have hx₀_tuned : x₀ ∈ ratSingLocus (tunedIdeal K I b) b.factorial := by
      rw [ratSingLocus_tunedIdeal_eq K I hw.1]
      exact ((weierstrassSingLocusEquiv hw).symm ⟨y₀, hy₀⟩).2
    rw [mem_ratSingLocus_iff]
    intro Q hQ
    induction hQ using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨P, hP, rfl⟩ := hz
      change (b.factorial : ℕ∞) ≤ (evalAtBaseShiftAlgHom K (tschirnhausShift f) P).orderAt y₀
      rw [evalAtBaseShiftAlgHom_eq_aeval]
      have hordP := (mem_ratSingLocus_iff.mp hx₀_tuned) P hP
      have hev : (fun o : Option σ ↦
          MvPolynomial.eval y₀ (Option.elim o (-tschirnhausShift f) MvPolynomial.X)) = x₀ := by
        ext o
        cases o with
        | none => simp [x₀, weierstrassSingLocusEquiv]
        | some s => simp [x₀, weierstrassSingLocusEquiv]
      exact hordP.trans (hev ▸ MvPolynomial.orderAt_le_orderAt_aeval _ y₀ P)
    | zero => simp
    | add q₁ q₂ _ _ h₁ h₂ =>
      exact (le_min h₁ h₂).trans (MvPolynomial.min_orderAt_le_orderAt_add q₁ q₂ y₀)
    | smul r q _ hq =>
      rw [smul_eq_mul]
      exact hq.trans ((le_add_of_nonneg_left zero_le).trans (MvPolynomial.le_orderAt_mul r q y₀))
/-- **Intrinsic Włodarczyk–Tschirnhaus Singular-Locus Bijection**
(`\label{thm:edesing_main_wlodarczyk_tschirnhaus}`, `\label{rem:edesing_main_architecture}`). -/
noncomputable def wlodarczykTunedContactSingLocusEquiv {σ : Type u} [DecidableEq σ] {K : Type u}
    [Field K] [CharZero K] {b : ℕ} {f : Polynomial (MvPolynomial σ K)}
    (hw : IsWeierstrassOfOrder b f) (D : MaximalContactHypersurface σ K
      (Ideal.span {(MvPolynomial.optionEquivLeft K σ).symm f}) b) :
    ↥(ratSingLocus (wlodarczykIdeal K (Ideal.span {(MvPolynomial.optionEquivLeft K σ).symm f}) b)
      b) ≃ ↥(ratSingLocus (restrictContactTunedIdeal D) b.factorial) := by
  have h1 := ratSingLocus_wlodarczykIdeal_eq K
    (Ideal.span {(MvPolynomial.optionEquivLeft K σ).symm f}) b
  have h2 := ratSingLocus_restrictContactTunedIdeal_eq_coeffSingLocus hw D
  exact (Equiv.subtypeEquivRight fun x ↦ by rw [h1]).trans
    ((weierstrassSingLocusEquiv hw).trans (Equiv.subtypeEquivRight fun y ↦ by rw [h2]))
end HomogenizationAndTschirnhaus

/-! ### 2. Two-Phase Clean-Companion Reduction and Canonical Monomial Principalization -/
section CleanCompanionAndMonomial
open CleanBoundary CompanionIdeal MonomialResolution
/-- Blowup `BoundaryFactorization` (`\label{def:edesing_main_clean_monomial}`,
`\label{thm:edesing_cbnd_blowup_rees}`). -/
noncomputable def companionStepFactorization {X : Scheme.{u}} (F : BoundaryFactorization X) {C :
    X.IdealSheafData} [IsRegular C.blowup] [IsBirational C.blowupToBase] {c : ℕ} (hc : 0 < c) (hcb
    : c < F.marked.mult) (hC : (companionOfFactorization F c).IsPermissibleCenter C) :
    BoundaryFactorization C.blowup := by
  have _ : IsReduced C.blowup := inferInstance
  rw [companionOfFactorization_def] at hC
  have hdiv := totalTransform_le_of_isPermissible_companion hc hcb hC
  have hI := (C.totalTransform_le_pow_iff_eq_mul_controlledTransform F.clean c).mp hdiv.1
  have hD := (C.totalTransform_le_pow_iff_eq_mul_controlledTransform F.monomial (F.marked.mult -
    c)).mp hdiv.2.1
  exact F.blowupTransformOfBirational C (Nat.sub_add_cancel hcb.le).ge hI hD
/-- Marked ideal of `companionStepFactorization` (`\label{def:edesing_main_clean_monomial}`,
`\label{def:edesing_comp_defs}`). -/
@[simp] theorem companionStepFactorization_marked {X : Scheme.{u}} (F : BoundaryFactorization X) {C
    : X.IdealSheafData} [IsRegular C.blowup] [IsBirational C.blowupToBase] {c : ℕ} (hc : 0 < c)
    (hcb : c < F.marked.mult) (hC : (companionOfFactorization F c).IsPermissibleCenter C) :
    (companionStepFactorization F hc hcb hC).marked = F.marked.markedTransform C := rfl
/-- Clean factor of `companionStepFactorization` (`\label{def:edesing_main_clean_monomial}`). -/
@[simp] theorem companionStepFactorization_clean {X : Scheme.{u}} (F : BoundaryFactorization X) {C
    : X.IdealSheafData} [IsRegular C.blowup] [IsBirational C.blowupToBase] {c : ℕ} (hc : 0 < c)
    (hcb : c < F.marked.mult) (hC : (companionOfFactorization F c).IsPermissibleCenter C) :
    (companionStepFactorization F hc hcb hC).clean = C.controlledTransform F.clean c := rfl
/-- Monomial factor of `companionStepFactorization` (`\label{def:edesing_main_clean_monomial}`). -/
theorem companionStepFactorization_monomial {X : Scheme.{u}} (F : BoundaryFactorization X) {C :
    X.IdealSheafData} [IsRegular C.blowup] [IsBirational C.blowupToBase] {c : ℕ} (hc : 0 < c) (hcb
    : c < F.marked.mult) (hC : (companionOfFactorization F c).IsPermissibleCenter C) :
    (companionStepFactorization F hc hcb hC).monomial = C.controlledTransform F.monomial
    (F.marked.mult - c) := by
  change C.exceptionalIdealSheaf ^ (F.marked.mult - c + c - F.marked.mult) * C.controlledTransform
    F.monomial (F.marked.mult - c) = C.controlledTransform F.monomial (F.marked.mult - c)
  have hzero : F.marked.mult - c + c - F.marked.mult = 0 := by omega
  rw [hzero, pow_zero, one_mul]
/-- The `S`-supported exponent vector `e|_S` (`\label{def:edesing_main_clean_monomial}`,
`\label{def:edesing_mon_res_tree}`). -/
def restrictedExp {n : ℕ} (S : Finset (Fin n)) (e : Fin n → ℕ) (i : Fin n) : ℕ := if i ∈ S then e i
    else 0
/-- Value of `restrictedExp S e` on `i ∈ S` (`\label{def:edesing_main_clean_monomial}`). -/
@[simp] theorem restrictedExp_of_mem {n : ℕ} {S : Finset (Fin n)} (e : Fin n → ℕ) {i : Fin n}
    (hi : i ∈ S) : restrictedExp S e i = e i := by simp [restrictedExp, hi]
/-- Value of `restrictedExp S e` on `i ∉ S` (`\label{def:edesing_main_clean_monomial}`). -/
@[simp] theorem restrictedExp_of_notMem {n : ℕ} {S : Finset (Fin n)} (e : Fin n → ℕ) {i : Fin n}
    (hi : i ∉ S) : restrictedExp S e i = 0 := by simp [restrictedExp, hi]
/-- `restrictedExp Finset.univ e = e` (`\label{def:edesing_main_clean_monomial}`). -/
@[simp] theorem restrictedExp_univ {n : ℕ} (e : Fin n → ℕ) : restrictedExp (Finset.univ : Finset
    (Fin n)) e = e := by
  ext i
  simp [restrictedExp]
/-- `∑ i, restrictedExp S e i = ∑ i ∈ S, e i` (`\label{def:edesing_main_clean_monomial}`). -/
theorem sum_restrictedExp {n : ℕ} (S : Finset (Fin n)) (e : Fin n → ℕ) :
    ∑ i : Fin n, restrictedExp S e i = ∑ i ∈ S, e i := by simp [restrictedExp, Finset.sum_ite_mem]
/-- **Scheme-Level Clean-Stratum Alignment** (`\label{thm:edesing_main_two_phase_monomial}`,
`\label{prop:edesing_comp_singular_permissible}`). -/
theorem singularLocus_companionOfFactorization_eq_stratum {X : Scheme.{u}} [IsRegular X] (F :
    BoundaryFactorization X) {c : ℕ} (hc : 0 < c) (hcb : c < F.marked.mult) (hmax : ∀ x : X,
    F.clean.orderAt x ≤ c) : (companionOfFactorization F c).singularLocus = {x : X | x ∈
    F.marked.singularLocus ∧ F.clean.orderAt x = c} := by
  have hm : F.marked = ⟨F.monomial * F.clean, F.marked.mult⟩ := MarkedIdeal.ext F.ideal_eq_mul rfl
  rw [companionOfFactorization_def, hm]
  exact singularLocus_companionMarkedIdeal_eq_stratum F.clean F.monomial hc hcb hmax
/-- Companion divisibility & commutation (`\label{thm:edesing_main_two_phase_monomial}`,
`\label{thm:edesing_comp_commutation}`). -/
theorem isPermissible_and_commutes_companionStepFactorization {X : Scheme.{u}} (F :
    BoundaryFactorization X) {C : X.IdealSheafData} [IsRegular C.blowup] [IsBirational
    C.blowupToBase] {c : ℕ} (hc : 0 < c) (hcb : c < F.marked.mult) (hC : (companionOfFactorization
    F c).IsPermissibleCenter C) : C.totalTransform F.marked.ideal ≤ C.exceptionalIdealSheaf ^
    F.marked.mult ∧ (companionOfFactorization F c).markedTransform C = companionOfFactorization
    (companionStepFactorization F hc hcb hC) c ∧ (F.clean ≤ C ^ c → F.monomial ≤ C ^ (F.marked.mult
    - c) → F.marked.IsPermissibleCenter C) := by
  have hC' := hC
  rw [companionOfFactorization_def] at hC'
  have hdiv := totalTransform_le_of_isPermissible_companion hc hcb hC'
  refine ⟨F.ideal_eq_mul ▸ hdiv.2.2, ?_, fun hI_le hD_le ↦ ?_⟩
  · rw [companionOfFactorization_def, companionOfFactorization_def,
      companionStepFactorization_marked, MarkedIdeal.markedTransform_mult,
      companionStepFactorization_clean, companionStepFactorization_monomial]
    exact markedTransform_companionMarkedIdeal hcb hdiv.1 hdiv.2.1
  · have hm : F.marked = ⟨F.monomial * F.clean, F.marked.mult⟩ := MarkedIdeal.ext F.ideal_eq_mul rfl
    rw [hm]
    exact (isPermissible_of_companion hcb hI_le hD_le).2.1
/-- `coordMonomialIdeal` via `restrictedExp` (`\label{thm:edesing_main_two_phase_monomial}`). -/
theorem coordMonomialIdeal_eq_monomialIdeal_restrictedExp (K : Type) [Field K] {n : ℕ} (S : Finset
    (Fin n)) (e : Fin n → ℕ) : coordMonomialIdeal K S e = monomialIdeal K (restrictedExp S e) := by
  rw [coordMonomialIdeal_def, coordMonomial_def]
  suffices hgen : (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ e i) =
      monomialGenerator K (restrictedExp S e) by
    rw [hgen]
    rfl
  change (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ e i) = ∏ i : Fin n, MvPolynomial.X
    i ^ restrictedExp S e i
  symm
  rw [← Finset.prod_subset (Finset.subset_univ S)]
  · exact Finset.prod_congr rfl fun i hi ↦ by rw [restrictedExp_of_mem e hi]
  · intro i _ hi
    rw [restrictedExp_of_notMem e hi, pow_zero]
/-- `coordMonomialIdeal` on `univ` (`\label{thm:edesing_main_two_phase_monomial}`,
`\label{thm:edesing_mon_order_locus}`). -/
@[scoped simp] theorem coordMonomialIdeal_univ_eq_monomialIdeal (K : Type) [Field K] {n : ℕ}
    (a : Fin n → ℕ) : coordMonomialIdeal K (Finset.univ : Finset (Fin n)) a =
      monomialIdeal K a := by
  rw [coordMonomialIdeal_eq_monomialIdeal_restrictedExp, restrictedExp_univ]
/-- `specIdealSheaf` of `monomialIdeal` (`\label{thm:edesing_main_two_phase_monomial}`). -/
theorem specIdealSheaf_monomialIdeal_eq_toMarkedIdeal (K : Type) [Field K] {n : ℕ} (M :
    MonomialMarkedIdeal n) : (⟨specIdealSheaf (monomialIdeal K M.exp), M.mult⟩ : MarkedIdeal (Spec
    (.of (MvPolynomial (Fin n) K)))) = M.toMarkedIdeal K := by
  refine MarkedIdeal.ext ?_ rfl
  rw [specIdealSheaf_def, MonomialMarkedIdeal.toMarkedIdeal_ideal]
/-- **Clean-to-Monomial Handoff** on `𝔸ⁿ_K` (`\label{thm:edesing_main_two_phase_monomial}`,
`\label{thm:edesing_cbnd_chart_drop}`). -/
theorem coordBoundaryFactorization_marked_eq_toMarkedIdeal_of_isResolved_clean (K : Type) [Field K]
    {n : ℕ} (S : Finset (Fin n)) (e : Fin n → ℕ) {I_clean : Ideal (MvPolynomial (Fin n) K)} {b : ℕ}
    (hb : 0 < b) (hres : (⟨(coordBoundaryFactorization K S e I_clean b).clean, 1⟩ : MarkedIdeal
    (Spec (.of (MvPolynomial (Fin n) K)))).IsResolved) : I_clean = ⊤ ∧ (coordBoundaryFactorization
    K S e I_clean b).marked = (MonomialMarkedIdeal.mk (restrictedExp S e) b hb).toMarkedIdeal K
    := by
  let F := coordBoundaryFactorization K S e I_clean b
  have hclean := hres
  rw [coordBoundaryFactorization_clean] at hclean
  refine ⟨(coordMonomialIdeal_mul_eq_self_of_isResolved K S e hclean).1, ?_⟩
  have hid := F.ideal_eq_monomial_of_isResolved_clean_one hres
  rw [coordBoundaryFactorization_monomial, coordMonomialIdeal_eq_monomialIdeal_restrictedExp] at hid
  have hmult : F.marked.mult = b := by rw [coordBoundaryFactorization_marked]
  have hm : F.marked = ⟨specIdealSheaf (monomialIdeal K (restrictedExp S e)), b⟩ := MarkedIdeal.ext
    hid hmult
  rw [hm]
  exact specIdealSheaf_monomialIdeal_eq_toMarkedIdeal K ⟨restrictedExp S e, b, hb⟩
/-- **Cross-Pillar Two-Phase Clean-to-Canonical Monomial Resolution Theorem**
(`\label{thm:edesing_main_two_phase_monomial}`, `\label{rem:edesing_main_architecture}`,
`\label{thm:edesing_mon_canonical_resolution}`). -/
theorem two_phase_clean_to_canonical_monomial_resolution (K : Type) [Field K] {n : ℕ} (S : Finset
    (Fin n)) {I : Ideal (MvPolynomial (Fin n) K)} (hI : I ≠ ⊥) {b : ℕ} (hb : 0 < b) : ∃ (e : Fin n
    → ℕ) (I_clean : Ideal (MvPolynomial (Fin n) K)), IsBoundaryClean S I_clean ∧ I =
    coordMonomialIdeal K S e * I_clean ∧ I.orderAt (originPrime K (Fin n)) = (∑ i ∈ S, (e i : ℕ∞))
    + I_clean.orderAt (originPrime K (Fin n)) ∧ ((⟨specIdealSheaf I_clean, 1⟩ : MarkedIdeal (Spec
    (.of (MvPolynomial (Fin n) K)))).IsResolved → (coordBoundaryFactorization K S e I_clean
    b).marked = (MonomialMarkedIdeal.mk (restrictedExp S e) b hb).toMarkedIdeal K) ∧
    (canonicalResolutionTree (restrictedExp S e) b hb).AllLeaves (fun a_leaf ↦
    ((MonomialMarkedIdeal.mk a_leaf b hb).toMarkedIdeal K).IsResolved) ∧ (canonicalResolutionTree
    (restrictedExp S e) b hb).depth ≤ (∑ i ∈ S, e i) + 1 - b ∧ (b = 1 → (canonicalResolutionTree
    (restrictedExp S e) 1 Nat.zero_lt_one).AllLeaves (fun a_leaf ↦ a_leaf = 0)) := by
  obtain ⟨e, I_clean, hclean, hfac⟩ := exists_coordMonomialIdeal_mul_isBoundaryClean K S hI
  refine ⟨e, I_clean, hclean, hfac, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfac]
    exact orderAt_coordMonomialIdeal_mul_originPrime K S e I_clean
  · intro hres
    rw [← coordBoundaryFactorization_clean K S e I_clean b] at hres
    exact (coordBoundaryFactorization_marked_eq_toMarkedIdeal_of_isResolved_clean K S e hb hres).2
  · exact allLeaves_scheme_resolved_canonicalResolutionTree K (restrictedExp S e) b hb
  · rw [← sum_restrictedExp S e]
    exact depth_canonicalResolutionTree_le (restrictedExp S e) b hb
  · exact fun _ ↦ allLeaves_eq_zero_canonicalResolutionTree_one (restrictedExp S e)
end CleanCompanionAndMonomial

/-! ### 3. Lexicographic Induction, Quasi-Ordinary Hypersurfaces, and Functorial Towers -/
section LexicographicQuasiOrdinaryAndTowers
open QuasiOrdinaryWeierstrass FlatBlowupPullback MonomialResolution TschirnhausContact
/-- Weierstrass polynomial of `qoPoly` (`\label{def:edesing_main_lex_qo_tower}`). -/
noncomputable def qoWeierstrassPoly (K : Type*) [Field K] {n : ℕ} (b : ℕ) (c : K) (a : Fin n → ℕ) :
    Polynomial (MvPolynomial (Fin n) K) := MvPolynomial.optionEquivLeft K (Fin n) (qoPoly K b c a)
/-- Explicit `qoWeierstrassPoly` (`\label{def:edesing_main_lex_qo_tower}`). -/
theorem qoWeierstrassPoly_def (K : Type*) [Field K] {n : ℕ} (b : ℕ) (c : K) (a : Fin n → ℕ) :
    qoWeierstrassPoly K b c a = Polynomial.X ^ b - Polynomial.C (MvPolynomial.C c *
    monomialGenerator K a) := by
  change MvPolynomial.optionEquivLeft K (Fin n) (qoPoly K b c a) = _
  rw [qoPoly_def, map_sub, map_pow, MvPolynomial.optionEquivLeft_X_none, map_mul,
    MvPolynomial.optionEquivLeft_C, map_prod, Polynomial.C_mul]
  congr 2
  change (∏ i : Fin n, MvPolynomial.optionEquivLeft K (Fin n) (MvPolynomial.X (some i) ^ a i)) =
    Polynomial.C (∏ i : Fin n, MvPolynomial.X i ^ a i)
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_pow, map_pow, MvPolynomial.optionEquivLeft_X_some]
/-- Inverse image of `qoWeierstrassPoly` (`\label{def:edesing_main_lex_qo_tower}`). -/
@[simp] theorem optionEquivLeft_symm_qoWeierstrassPoly (K : Type*) [Field K] {n : ℕ} (b : ℕ) (c :
    K) (a : Fin n → ℕ) : (MvPolynomial.optionEquivLeft K (Fin n)).symm (qoWeierstrassPoly K b c a)
    = qoPoly K b c a := AlgEquiv.symm_apply_apply _ _
/-- Purely monomial `ChartMarkedFactor` on `𝔸ⁿ_K` (`\label{def:edesing_main_lex_qo_tower}`,
`\label{def:edesing_lex_invariant}`). -/
noncomputable def monomialChartFactor (K : Type) [Field K] {n : ℕ} (a : Fin n → ℕ) (b : ℕ) {m : ℕ}
    (inv : LexicographicInduction.BMInvariant m) : LexicographicInduction.ChartMarkedFactor (Spec
    (.of (MvPolynomial (Fin n) K))) m where
  threshold := b
  cleanMult := 0
  monomialExpSum := ∑ i : Fin n, a i
  cleanIdeal := ⊤
  monomialIdeal := CleanBoundary.specIdealSheaf (monomialIdeal K a)
  sliceInv := inv
/-- Underlying `MarkedIdeal` of `monomialChartFactor` (`\label{def:edesing_main_lex_qo_tower}`,
`\label{def:edesing_lex_companion_state}`). -/
theorem monomialChartFactor_toMarkedIdeal (K : Type) [Field K] {n : ℕ} (a : Fin n → ℕ) {b : ℕ}
    (hb : 0 < b) {m : ℕ} (inv : LexicographicInduction.BMInvariant m) : (monomialChartFactor K a b
    inv).toMarkedIdeal = (MonomialMarkedIdeal.mk a b hb).toMarkedIdeal K := by
  refine MarkedIdeal.ext ?_ rfl
  rw [LexicographicInduction.ChartMarkedFactor.toMarkedIdeal_ideal]
  change CleanBoundary.specIdealSheaf (monomialIdeal K a) * ⊤ = _
  rw [← Scheme.IdealSheafData.one_eq_top, mul_one, CleanBoundary.specIdealSheaf_def,
    MonomialMarkedIdeal.toMarkedIdeal_ideal]
/-- Terminal `monomialChartFactor` (`\label{def:edesing_main_lex_qo_tower}`). -/
theorem isTerminalResolved_monomialChartFactor_iff (K : Type) [Field K] {n : ℕ} (a : Fin n →
    ℕ) (b : ℕ) {m : ℕ} (inv : LexicographicInduction.BMInvariant m) : (monomialChartFactor K a b
    inv).IsTerminalResolved ↔ IsMonomialResolved a b := by
  rw [LexicographicInduction.ChartMarkedFactor.isTerminalResolved_iff, isMonomialResolved_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩
/-- Regular `k`-step `(I, 1)` tower (`\label{def:edesing_main_lex_qo_tower}`). -/
def IsPrincipalizingMarkedTower (k : ℕ) {Z X : Scheme.{u}} (I : X.IdealSheafData) (f : Z ⟶ X) :
    Prop := IsRegular Z ∧ MarkedBlowupTower k ⟨I, 1⟩ f
/-- Unfolding of `IsPrincipalizingMarkedTower` (`\label{def:edesing_main_lex_qo_tower}`). -/
theorem isPrincipalizingMarkedTower_iff {k : ℕ} {Z X : Scheme.{u}} {I : X.IdealSheafData} {f : Z ⟶
    X} : IsPrincipalizingMarkedTower k I f ↔ IsRegular Z ∧ MarkedBlowupTower k ⟨I, 1⟩ f := Iff.rfl
/-- Depressed `qoWeierstrassPoly` (`\label{prop:edesing_main_qo_monomial_bridge}`). -/
theorem isDepressedWeierstrass_qoWeierstrassPoly (K : Type*) [Field K] {n : ℕ} {b : ℕ} (hb : 2 ≤ b)
    (c : K) (a : Fin n → ℕ) : IsDepressedWeierstrass b (qoWeierstrassPoly K b c a) := by
  rw [isDepressedWeierstrass_iff, isWeierstrassOfOrder_iff, qoWeierstrassPoly_def]
  have hb_pos : 0 < b := by omega
  let q := MvPolynomial.C c * monomialGenerator K a
  have hdegC : (Polynomial.C (-q)).degree < (b : WithBot ℕ) := lt_of_le_of_lt
    Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hb_pos)
  have hmonic : (Polynomial.X ^ b - Polynomial.C q).Monic := by
    rw [sub_eq_add_neg, ← Polynomial.C_neg]
    exact Polynomial.monic_X_pow_add hdegC
  have hnat : (Polynomial.X ^ b - Polynomial.C q).natDegree = b := by
    rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa
      [Polynomial.degree_X_pow])]
    exact Polynomial.natDegree_X_pow b
  have hb1_ne : b - 1 ≠ 0 := by omega
  have hb1_lt : b - 1 ≠ b := by omega
  exact ⟨⟨hb_pos, hmonic, hnat⟩,
    by simp [Polynomial.coeff_X_pow, Polynomial.coeff_C, hb1_ne, hb1_lt]⟩
/-- Vanishing shift of `qoWeierstrassPoly` (`\label{prop:edesing_main_qo_monomial_bridge}`). -/
@[simp] theorem tschirnhausShift_qoWeierstrassPoly (K : Type*) [Field K] {n : ℕ} {b : ℕ} (hb : 2 ≤
    b) (c : K) (a : Fin n → ℕ) : tschirnhausShift (qoWeierstrassPoly K b c a) = 0 := by
  have hd := isDepressedWeierstrass_qoWeierstrassPoly K hb c a
  rw [isDepressedWeierstrass_iff, isWeierstrassOfOrder_iff] at hd
  change ((qoWeierstrassPoly K b c a).natDegree : K)⁻¹ • (qoWeierstrassPoly K b c a).coeff
    ((qoWeierstrassPoly K b c a).natDegree - 1) = 0
  rw [hd.1.2.2, hd.2, smul_zero]
/-- Centered `qoWeierstrassPoly` (`\label{prop:edesing_main_qo_monomial_bridge}`). -/
@[simp] theorem tschirnhausCentered_qoWeierstrassPoly (K : Type*) [Field K] {n : ℕ} {b : ℕ} (hb : 2
    ≤ b) (c : K) (a : Fin n → ℕ) : tschirnhausCentered (qoWeierstrassPoly K b c a) =
    qoWeierstrassPoly K b c a := by
  change Polynomial.taylor (-tschirnhausShift (qoWeierstrassPoly K b c a)) (qoWeierstrassPoly K b c
    a) = _
  rw [tschirnhausShift_qoWeierstrassPoly K hb c a, neg_zero, Polynomial.taylor_zero]
/-- `coeffIdeal` of `qoWeierstrassPoly` (`\label{prop:edesing_main_qo_monomial_bridge}`,
`\label{thm:edesing_qo_contact_and_singular_locus}`). -/
theorem coeffIdeal_qoWeierstrassPoly_eq_monomialIdeal (K : Type*) [Field K] {n : ℕ} {b : ℕ} (hb : 2
    ≤ b) {c : K} (hc : c ≠ 0) (a : Fin n → ℕ) : coeffIdeal (qoWeierstrassPoly K b c a) b =
    monomialIdeal K (fun i ↦ (b - 1).factorial * a i) := by
  have hw0 : coeffWeight b 0 = (b - 1).factorial := by
    have hmul := coeffWeight_mul_sub_eq_factorial (by omega : 0 < b)
    rw [Nat.sub_zero] at hmul
    have hfac : b.factorial = (b - 1).factorial * b := by
      cases b with
      | zero => omega
      | succ m => rw [Nat.succ_sub_one, Nat.factorial_succ, mul_comm]
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < b) (hmul.trans hfac)
  have hc0 : (qoWeierstrassPoly K b c a).coeff 0 = -(MvPolynomial.C c * monomialGenerator K a) := by
    have hb_ne : (0 : ℕ) ≠ b := by omega
    rw [qoWeierstrassPoly_def]
    simp [Polynomial.coeff_X_pow, hb_ne]
  have hgen_pow : (monomialGenerator K a) ^ (b - 1).factorial =
      monomialGenerator K (fun i ↦ (b - 1).factorial * a i) := by
    change (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ a i) ^ (b - 1).factorial = ∏
      i : Fin n, MvPolynomial.X i ^ ((b - 1).factorial * a i)
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm]
  have hu : IsUnit ((-MvPolynomial.C c : MvPolynomial (Fin n) K) ^ (b - 1).factorial) :=
    ((IsUnit.mk0 c hc).map MvPolynomial.C).neg.pow (b - 1).factorial
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro p ⟨k, hkb, rfl⟩
    rw [SetLike.mem_coe]
    cases k with
    | zero =>
      rw [hc0, hw0, ← neg_mul, mul_pow, hgen_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    | succ m =>
      have hm_ne : m + 1 ≠ b := by omega
      have hcm : (qoWeierstrassPoly K b c a).coeff (m + 1) = 0 := by
        rw [qoWeierstrassPoly_def]
        simp [Polynomial.coeff_X_pow, hm_ne]
      rw [hcm, zero_pow (coeffWeight_pos hkb).ne']
      exact Ideal.zero_mem _
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨rfl⟩
    rw [SetLike.mem_coe]
    have hmem0 := pow_coeff_mem_coeffIdeal (qoWeierstrassPoly K b c a) (by omega : 0 < b)
    rw [hc0, hw0, ← neg_mul, mul_pow, hgen_pow] at hmem0
    obtain ⟨u, hu_eq⟩ := hu
    have hmul := Ideal.mul_mem_left _ (↑u⁻¹ : MvPolynomial (Fin n) K) hmem0
    rwa [← hu_eq, ← mul_assoc, Units.inv_mul, one_mul] at hmul
/-- `IsQOResolved a b ↔ IsMonomialResolved a b` (`\label{prop:edesing_main_qo_monomial_bridge}`,
`\label{def:edesing_qo_critical_center_and_charts}`). -/
theorem isQOResolved_iff_isMonomialResolved {n : ℕ} (a : Fin n → ℕ) (b : ℕ) : IsQOResolved a b ↔
    IsMonomialResolved a b := by rw [isQOResolved_iff, isMonomialResolved_iff]
/-- Minimal-critical equivalence (`\label{prop:edesing_main_qo_monomial_bridge}`,
`\label{def:edesing_mon_canonical_center}`). -/
theorem isMinimalCriticalSubset_iff_isMinimalCritical {n : ℕ} (a : Fin n → ℕ) (b : ℕ) (J : Finset
    (Fin n)) : IsMinimalCriticalSubset b a J ↔ IsMinimalCritical a b J := by
  rw [isMinimalCriticalSubset_iff, isMinimalCritical_iff]
/-- `qoNextExp` vs `chartTransformExp` (`\label{prop:edesing_main_qo_monomial_bridge}`,
`\label{prop:edesing_mon_blowup_chart}`, `\label{thm:edesing_qo_chart_transforms_and_smoothness}`).
-/
theorem qoNextExp_eq_chartTransformExp {n : ℕ} (a : Fin n → ℕ) (b : ℕ) (J : Finset (Fin n)) (j₀ :
    Fin n) : qoNextExp b a J j₀ = chartTransformExp a b J j₀ := by
  ext i
  by_cases hi : i = j₀
  · subst hi
    rw [qoNextExp_self, chartTransformExp_self]
  · rw [qoNextExp_of_ne b a J hi, chartTransformExp_of_ne a b J hi]
/-- Monomial `InductiveStepTransition` (`\label{prop:edesing_main_qo_monomial_bridge}`,
`\label{thm:edesing_lex_dim_induction}`). -/
theorem inductiveStepTransition_monomialChartFactor (K : Type) [Field K] {n m : ℕ} (scale : Fin m →
    ℕ+) {a : Fin n → ℕ} {b : ℕ} {J : Finset (Fin n)} (hJ : IsMinimalCritical a b J) {j₀ : Fin n}
    (hj₀ : j₀ ∈ J) (inv : LexicographicInduction.BMInvariant m) :
    LexicographicInduction.InductiveStepTransition scale (monomialChartFactor K (chartTransformExp a
    b J j₀) b inv) (monomialChartFactor K a b inv) := by
  rw [LexicographicInduction.inductiveStepTransition_iff]
  exact Or.inr (Or.inr ⟨rfl, rfl, sum_chartTransformExp_lt_of_isMinimalCritical hJ hj₀⟩)
/-- Monomial `compositeInvariant` drop (`\label{prop:edesing_main_qo_monomial_bridge}`,
`\label{prop:edesing_mon_center_descent}`). -/
theorem compositeInvariant_monomialChartFactor_lt (K : Type) [Field K] {n m : ℕ} (scale : Fin m →
    ℕ+) {a : Fin n → ℕ} {b : ℕ} {J : Finset (Fin n)} (hJ : IsMinimalCritical a b J) {j₀ : Fin n}
    (hj₀ : j₀ ∈ J) (inv : LexicographicInduction.BMInvariant m) : (monomialChartFactor K
    (chartTransformExp a b J j₀) b inv).compositeInvariant scale < (monomialChartFactor K a b
    inv).compositeInvariant scale := LexicographicInduction.compositeInvariant_lt_of_transition
    (inductiveStepTransition_monomialChartFactor K scale hJ hj₀ inv)
/-- BM termination & `(I, 1)` resolution (`\label{thm:edesing_main_lex_qo_scheme_suite}`,
`\label{thm:edesing_lex_well_founded}`). -/
theorem bm_wellFounded_and_principalization_iff_resolved_one (n : ℕ) (scale : Fin n → ℕ+) (dynScale
    : ∀ r : Fin n, LexicographicInduction.BMInvariant r.val → ℕ+) {Y X : Scheme.{u}} (I :
    X.IdealSheafData) (f : Y ⟶ X) [IsDesingularization f] (hiso : ∀ U : X.Opens, (U : Set X) ⊆
    X.regularLocus ∩ (I.support : Set X)ᶜ → IsIso (f ∣_ U)) : WellFounded
    (LexicographicInduction.BMInvariantLt n scale) ∧ WellFounded
    (LexicographicInduction.BMDynamicInvariantLt n dynScale) ∧ WellFounded (fun (p' p : Σ W :
    Scheme.{u}, LexicographicInduction.ChartMarkedFactor W n) ↦
    LexicographicInduction.InductiveStepTransition scale p'.2 p.2) ∧ (IsPrincipalization I f ↔ ∃ E
    J : Y.IdealSheafData, I.comap f = E * J ∧ E.IsEffectiveCartier ∧ (⟨J, 1⟩ : MarkedIdeal
    Y).IsResolved) := ⟨LexicographicInduction.wellFounded_bmInvariantLt n scale,
    LexicographicInduction.wellFounded_bmDynamicInvariantLt n dynScale,
    LexicographicInduction.wellFounded_inductiveStepTransition n scale, ⟨fun _ ↦
    LexicographicInduction.exists_resolved_one_factorization_of_isPrincipalization I f, fun ⟨_, _,
    hfac, hE, hJ⟩ ↦ (LexicographicInduction.isPrincipalization_of_isResolved_one_factorization f
    hfac hE hJ hiso).2.2⟩⟩
/-- Arbitrary-dimension QO reduction (`\label{thm:edesing_main_lex_qo_scheme_suite}`,
`\label{def:edesing_qo_resolution_tree}`, `\label{thm:edesing_qo_order_reduction_tower}`). -/
theorem quasiOrdinary_embedded_order_reduction_suite {K : Type u} [Field K] [CharZero K] {n b : ℕ}
    (hb : 2 ≤ b) {c : K} (hc : c ≠ 0) (a : Fin n → ℕ) : (qoResolutionTree K b c a).depth ≤ ∑ i :
    Fin n, a i ∧ (∃ a_leaf : Fin n → ℕ, IsMonomialResolved a_leaf b ∧ (qoResolutionTree K b c
    a).MemLeaf (.weierstrassLeaf a_leaf)) ∧ (∀ L : QOLeaf n, (qoResolutionTree K b c a).MemLeaf L →
    ∀ p : Option (Fin n) → K, ¬ HasOrderAtLeast b (L.chartPoly K b c) p ∧ L.chartPoly K b c ∉
    maximalIdealAt p ^ b) := by
  have hb1 : 1 ≤ b := by omega
  obtain ⟨a_leaf, hqo, hmem⟩ := (qoResolutionTree K b c a).exists_weierstrassLeaf hb1
  exact ⟨(qoResolutionTree K b c a).depth_le_sum hb1, ⟨a_leaf, (isQOResolved_iff_isMonomialResolved
    a_leaf b).mp hqo, hmem⟩, fun L hL p ↦ ⟨qoResolutionTree_not_hasOrderAtLeast_of_memLeaf hb hc hL
    p, qoResolutionTree_notMem_maximalIdealAt_pow_of_memLeaf hb hc hL p⟩⟩
/-- `0`-step `IsPrincipalizingMarkedTower` (`\label{thm:edesing_main_lex_qo_scheme_suite}`). -/
theorem isPrincipalizingMarkedTower_zero_top (X : Scheme.{u}) [IsRegular X] :
    IsPrincipalizingMarkedTower 0 ⊤ (𝟙 X) :=
  ⟨‹IsRegular X›, .zero ⟨⊤, 1⟩ (𝟙 X) (by
    rw [MarkedIdeal.comap_id]
    exact MarkedIdeal.isResolved_top_one X)⟩
/-- `1`-step `IsPrincipalizingMarkedTower` (`\label{thm:edesing_main_lex_qo_scheme_suite}`). -/
theorem isPrincipalizingMarkedTower_one_of_isRegular_subscheme {X : Scheme.{u}} [IsRegular X] (I :
    X.IdealSheafData) [IsRegular I.subscheme] (hdense : Dense (I.support.compl : Set X)) :
    IsPrincipalizingMarkedTower 1 I I.blowupToBase := by
  have hstep : MarkedBlowupStep ⟨I, 1⟩ I :=
    { isPermissibleCenter := by rw [MarkedIdeal.isPermissibleCenter_iff, pow_one]
      isModification_blowupToBase := I.isModification_blowupToBase_of_isRegular_subscheme hdense }
  have h0 : MarkedBlowupTower 0 ((⟨I, 1⟩ : MarkedIdeal X).markedTransform I) (𝟙 I.blowup) :=
    .zero _ (𝟙 I.blowup) (by
      rw [MarkedIdeal.comap_id]
      exact MarkedIdeal.isResolved_markedTransform_one_self I)
  refine ⟨I.isRegular_blowup_of_isRegular_subscheme, ?_⟩
  simpa only [Category.id_comp] using MarkedBlowupTower.succ I hstep (𝟙 _) h0
/-- Principalization from marked tower (`\label{thm:edesing_main_lex_qo_scheme_suite}`). -/
theorem IsPrincipalizingMarkedTower.isPrincipalization {k : ℕ} {Z X : Scheme.{u}} {I :
    X.IdealSheafData} {f : Z ⟶ X} (h : IsPrincipalizingMarkedTower k I f) : IsPrincipalization I f
    ∧ IsBlowupTower k f ∧ IsModification f := by
  obtain ⟨_, ht⟩ := h
  exact ⟨ht.isPrincipalization, ht.isBlowupTower, ht.isModification⟩
/-- Strong resolution from marked tower (`\label{thm:edesing_main_lex_qo_scheme_suite}`). -/
theorem IsPrincipalizingMarkedTower.isStrongResolution_of_top {k : ℕ} {Z X : Scheme.{u}} {f : Z ⟶
    X} (h : IsPrincipalizingMarkedTower k ⊤ f) : IsStrongResolution f ∧ IsBlowupTower k f := by
  obtain ⟨_, ht⟩ := h
  exact ⟨ht.isStrongResolution_of_top, ht.isBlowupTower⟩
/-- **Functorial Étale Base Change of Principalizing Marked Towers**
(`\label{thm:edesing_main_lex_qo_scheme_suite}`, `\label{rem:edesing_main_architecture}`). -/
theorem IsPrincipalizingMarkedTower.pullback_of_etale {k : ℕ} {Z X : Scheme.{u}} {I :
    X.IdealSheafData} {f : Z ⟶ X} (h : IsPrincipalizingMarkedTower k I f) {Y : Scheme.{u}} (g : Y ⟶
    X) [Etale g] : ∃ (Z' : Scheme.{u}) (f' : Z' ⟶ Y) (g' : Z' ⟶ Z), Etale g' ∧ IsPullback f' g' g f
    ∧ IsPrincipalizingMarkedTower k (I.comap g) f' ∧ IsPrincipalization (I.comap g) f' := by
  obtain ⟨_, ht⟩ := h
  obtain ⟨Z', f', g', het', hpb, ht'⟩ := ht.pullback_of_etale g
  rw [MarkedIdeal.comap_def] at ht'
  have _ : Smooth g' := inferInstance
  have hpmt' : IsPrincipalizingMarkedTower k (I.comap g) f' := ⟨IsRegular.of_smooth g', ht'⟩
  exact ⟨Z', f', g', het', hpb, hpmt', hpmt'.isPrincipalization.1⟩
/-- Group-action blowup equivariance (`\label{thm:edesing_main_lex_qo_scheme_suite}`). -/
theorem liftBlowupAction_markedTransform_equivariance {G : Type*} [Group G] {X : Scheme.{u}} {M :
    MarkedIdeal X} {C : X.IdealSheafData} (σ : G →* Aut X) (hσ : ∀ γ : G, C.comap (σ γ).asIso.hom =
    C) (hM : ∀ γ : G, M.comap (σ γ).asIso.hom = M) (γ : G) : (liftBlowupAction C σ hσ γ).asIso.hom
    ≫ C.blowupToBase = C.blowupToBase ≫ (σ γ).asIso.hom ∧ (M.markedTransform C).comap
    (liftBlowupAction C σ hσ γ).asIso.hom = M.markedTransform C := by
  rw [liftBlowupAction_apply]
  exact ⟨blowupAut_hom_blowupToBase C (σ γ) (hσ γ), comap_markedTransform_blowupAut (hσ γ) (hM γ)⟩
/-- Unconditional scheme desingularization (`\label{thm:edesing_main_lex_qo_scheme_suite}`,
`\label{thm:edesing_lex_scheme_resolutions}`). -/
theorem unconditional_scheme_desingularization_pillars (K : Type u) [Field K] (X₀ : Scheme.{u})
    [Scheme.Over X₀ (Spec (.of K))] [Smooth (X₀ ↘ Spec (.of K))] (C₁ : Scheme.{u}) [IsIntegral C₁]
    [IsNagataScheme C₁] (hC₁ : topologicalKrullDim C₁ ≤ 1) (I₁ : C₁.IdealSheafData) (hI₁ : Dense
    (I₁.support.compl : Set C₁)) (S₂ : Scheme.{u}) [IsRegular S₂] [IsNoetherian S₂] (hS₂ :
    topologicalKrullDim S₂ ≤ 2) (I₂ : S₂.IdealSheafData) (hI₂ : Dense (I₂.support.compl : Set S₂))
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R} (hπ : Irreducible π)
    (m : ℕ) : IsLogResolution K (⊤ : X₀.IdealSheafData) (𝟙 X₀) ∧ (IsStrongResolution
    C₁.fromNormalization ∧ IsFinite C₁.fromNormalization ∧ IsPrincipalization I₁
    C₁.fromNormalization) ∧ (∃ (k : ℕ) (Z : Scheme.{u}) (h : Z ⟶ S₂), IsPrincipalization I₂ h ∧
    IsBlowupTower k h ∧ IsProjective h ∧ ∃ E : Z.IdealSheafData, E.IsRegularNormalCrossings ∧
    (E.support : Set Z) = h.exceptionalLocus) ∧ (∃ (Y : Scheme.{u}) (f : Y ⟶ Spec (.of
    (TauCeti.NodeAlgebra R (π ^ m)))), IsStrongResolution f ∧ IsBlowupTower (m / 2) f ∧
    IsPrincipalization ⊤ f) := by
  have hsm := LexicographicInduction.smooth_id_strong_and_log_resolution K X₀
  have hcurve := LexicographicInduction.isPrincipalization_fromNormalization_of_isNagataScheme C₁
    hC₁ I₁ hI₁
  obtain ⟨k, Z, h, hpr, -, hbt, hproj, hexc⟩ :=
    LexicographicInduction.exists_surface_blowupTower_isPrincipalization hS₂ I₂ hI₂
  obtain ⟨Y, f, hsr, hbt_node, hpr_node, -⟩ :=
    LexicographicInduction.exists_nodeAlgebra_blowupTower_principalization_top hπ m
  exact ⟨hsm.2.2, hcurve, ⟨k, Z, h, hpr, hbt, hproj, hexc⟩, ⟨Y, f, hsr, hbt_node, hpr_node⟩⟩
end LexicographicQuasiOrdinaryAndTowers

/-! ### 4. Worked Classical Singularities & Unified Five-Obstruction Sharpness -/
section WorkedSingularitiesAndSharpness
open HomogenizedIdeal CleanBoundary CompanionIdeal MonomialResolution
open QuasiOrdinaryWeierstrass TschirnhausContact FlatBlowupPullback
/-- Worked trajectory 1 (`b = 2`) over `ℚ` (`\label{prop:edesing_main_worked_trajectories}`,
`\label{prop:edesing_hom_kollar_witnesses}`). -/
theorem kollar_and_cusp_homogenization_witness : (homogenizedMarkedIdeal ℚ kollarExampleIdeal
    2).singularLocus = (⟨specIdealSheaf kollarExampleIdeal, 2⟩ : MarkedIdeal (Spec (.of
    (MvPolynomial (Fin 2) ℚ)))).singularLocus ∧ restrictHyperplaneShear (0 : Fin 2) (MvPolynomial.X
    1 ^ 2) (wlodarczykIdeal ℚ kollarExampleIdeal 2) = restrictHyperplaneZero (0 : Fin 2)
    (wlodarczykIdeal ℚ kollarExampleIdeal 2) ∧ contactBaseShift cuspMaximalContact = MvPolynomial.X
    (some 0) ∧ coeffIdeal (tschirnhausCentered cuspPoly) 2 ≤ restrictContactTunedIdeal
    cuspMaximalContact ∧ ratSingLocus (restrictContactTunedIdeal cuspMaximalContact) (2 :
    ℕ).factorial = (coeffMarkedIdeal (tschirnhausCentered cuspPoly) 2).singLocus := by
  have hkol := restrictHyperplane_wlodarczykIdeal_kollarExampleIdeal
  have hfI : (MvPolynomial.optionEquivLeft ℚ (Fin 2)).symm cuspPoly ∈ cuspIdeal :=
    Ideal.subset_span (Set.mem_singleton _)
  have hshift := contactBaseShift_tschirnhausMaximalContact isWeierstrassOfOrder_cuspPoly hfI
  rw [tschirnhausShift_cuspPoly, MvPolynomial.rename_X] at hshift
  exact ⟨singularLocus_homogenizedMarkedIdeal_eq ℚ kollarExampleIdeal 2, hkol.1.trans hkol.2.symm,
    hshift, coeffIdeal_tschirnhausCentered_le_restrictContactTunedIdeal
    isWeierstrassOfOrder_cuspPoly hfI cuspMaximalContact,
    ratSingLocus_restrictContactTunedIdeal_eq_coeffSingLocus isWeierstrassOfOrder_cuspPoly
    cuspMaximalContact⟩
/-- Worked trajectory 2 (`b = 3`) over `ℚ` (`\label{prop:edesing_main_worked_trajectories}`). -/
theorem cubic_contact_homogenization_witness : (tunedMarkedIdeal ℚ cubicContactIdeal
    3).singularLocus = (⟨specIdealSheaf cubicContactIdeal, 3⟩ : MarkedIdeal (Spec (.of
    (MvPolynomial (Fin 2) ℚ)))).singularLocus ∧ contactBaseShift cubicMaximalContact =
    MvPolynomial.X (some 0) ∧ coeffIdeal (tschirnhausCentered cubicPoly) 3 ≤
    restrictContactTunedIdeal cubicMaximalContact ∧ ratSingLocus (restrictContactTunedIdeal
    cubicMaximalContact) (3 : ℕ).factorial = (coeffMarkedIdeal (tschirnhausCentered cubicPoly)
    3).singLocus := by
  have hfI : (MvPolynomial.optionEquivLeft ℚ (Fin 2)).symm cubicPoly ∈ cubicIdeal :=
    Ideal.subset_span (Set.mem_singleton _)
  have hshift := contactBaseShift_tschirnhausMaximalContact isWeierstrassOfOrder_cubicPoly hfI
  rw [tschirnhausShift_cubicPoly, MvPolynomial.rename_X] at hshift
  exact ⟨singularLocus_tunedMarkedIdeal_eq ℚ cubicContactIdeal (by decide), hshift,
    coeffIdeal_tschirnhausCentered_le_restrictContactTunedIdeal isWeierstrassOfOrder_cubicPoly hfI
      cubicMaximalContact,
    ratSingLocus_restrictContactTunedIdeal_eq_coeffSingLocus isWeierstrassOfOrder_cubicPoly
      cubicMaximalContact⟩
/-- Worked trajectory 3 (boundary + companion) (`\label{prop:edesing_main_worked_trajectories}`).
-/
theorem cusp_cylinder_and_xz_companion_witness : IsBoundaryClean ({0} : Finset (Fin 3)) (Ideal.span
    {cuspCleanPoly}) ∧ (companionOfFactorization cuspCylinderFactorization 2).singularLocus =
    {(originPrime ℚ (Fin 3) : Spec (.of Poly3Q))} ∧
    cuspCylinderFactorization.marked.IsPermissibleCenter (specIdealSheaf (coordCenterIdeal ℚ
    (le_refl 3))) ∧ (cuspCylinderFactorization.marked.markedTransform (specIdealSheaf
    (coordCenterIdeal ℚ (le_refl 3)))).IsResolved ∧ (xzBoundaryFactorization.marked.markedTransform
    (specIdealSheaf (Ideal.span {(MvPolynomial.X 0 : Poly3Q), MvPolynomial.X 2}))).IsResolved :=
    ⟨isBoundaryClean_cuspCylinder, singularLocus_companion_cuspCylinder_eq_singleton,
    isPermissibleCenter_origin_cuspCylinder.1, isResolved_markedTransform_cuspCylinder,
    isResolved_markedTransform_xz⟩
/-- Worked trajectory 4 (cusp & Whitney) (`\label{prop:edesing_main_worked_trajectories}`,
`\label{prop:edesing_qo_classical_examples}`). -/
theorem whitney_and_cusp_qo_monomial_witness : IsDepressedWeierstrass 2 (qoWeierstrassPoly ℚ 2 (1 :
    ℚ) ![3]) ∧ coeffIdeal (qoWeierstrassPoly ℚ 2 (1 : ℚ) ![2, 1]) 2 = monomialIdeal ℚ ![2, 1] ∧
    (qoResolutionTree ℚ 2 (1 : ℚ) ![3]).depth = 1 ∧ (qoResolutionTree ℚ 2 (1 : ℚ) ![2, 1]).depth =
    1 ∧ (∀ L : QOLeaf 2, (qoResolutionTree ℚ 2 (1 : ℚ) ![2, 1]).MemLeaf L → ∀ p : Option (Fin 2) →
    ℚ, ¬ HasOrderAtLeast 2 (L.chartPoly ℚ 2 1) p) := by
  have hcoeff := coeffIdeal_qoWeierstrassPoly_eq_monomialIdeal ℚ (by decide : 2 ≤ 2)
    (one_ne_zero : (1 : ℚ) ≠ 0) ![2, 1]
  have hexp : (fun i : Fin 2 ↦ (2 - 1).factorial * (![2, 1] : Fin 2 → ℕ) i) = ![2, 1] := by
    ext i
    simp
  rw [hexp] at hcoeff
  exact ⟨isDepressedWeierstrass_qoWeierstrassPoly ℚ (by decide) 1 ![3], hcoeff,
    cusp_resolution_depth, whitney_resolution_depth,
    fun L hL p ↦ qoResolutionTree_not_hasOrderAtLeast_of_memLeaf (by decide) one_ne_zero hL p⟩
/-- Worked trajectory 5 (`3`-fold QO & BM) (`\label{prop:edesing_main_worked_trajectories}`). -/
theorem threefold_qo_monomial_and_bm_witness : (∀ L : QOLeaf 3, (qoResolutionTree ℚ 3 (1 : ℚ) ![2,
    2, 2]).MemLeaf L → ∀ p : Option (Fin 3) → ℚ, ¬ HasOrderAtLeast 3 (L.chartPoly ℚ 3 1) p) ∧
    (canonicalResolutionTree (![1, 1, 1] : Fin 3 → ℕ) 2 (by decide)).depth = 2 ∧
    LexicographicInduction.InductiveStepTransition ![2] (monomialChartFactor ℚ (chartTransformExp
    (![1, 1, 1] : Fin 3 → ℕ) 2 {0, 1} 0) 2 LexicographicInduction.bmInvDim1Before)
    (monomialChartFactor ℚ (![1, 1, 1] : Fin 3 → ℕ) 2 LexicographicInduction.bmInvDim1Before) ∧
    LexicographicInduction.BMInvariantLt 3 ![1, 2, 6] LexicographicInduction.bmInvDim3Step2
    LexicographicInduction.bmInvDim3Step1 ∧ LexicographicInduction.BMInvariantLt 3 ![1, 2, 6]
    LexicographicInduction.bmInvDim3Step1 LexicographicInduction.bmInvDim3Step0 := by
  have hmc : IsMinimalCritical (![1, 1, 1] : Fin 3 → ℕ) 2 {0, 1} := by
    rw [← canonicalCenter_ones_dim3_step1]
    exact isMinimalCritical_canonicalMonomialCenter (by decide)
  exact ⟨fun L hL p ↦ threefold_leaf_not_hasOrderAtLeast hL p,
    depth_canonicalResolutionTree_ones_dim3,
    inductiveStepTransition_monomialChartFactor ℚ ![2] hmc (by decide)
      LexicographicInduction.bmInvDim1Before,
    LexicographicInduction.bmInvDim3_chain.1, LexicographicInduction.bmInvDim3_chain.2⟩
/-- Worked trajectory 6 (towers, curve, `A_3`) (`\label{prop:edesing_main_worked_trajectories}`).
-/
theorem scheme_principalizing_tower_and_surface_witnesses : IsPrincipalizingMarkedTower 0 ⊤ (𝟙
    (Spec (.of ℚ))) ∧ IsPrincipalizingMarkedTower 1 affinePlaneOriginIdealSheaf
    affinePlaneOriginIdealSheaf.blowupToBase ∧ ¬ IsIso affinePlaneOriginIdealSheaf.blowupToBase ∧
    (((⟨affinePlaneOriginIdealSheaf, 1⟩ : MarkedIdeal (Spec (.of (MvPolynomial (Fin 2)
    ℚ)))).markedTransform affinePlaneOriginIdealSheaf).comap (affinePlaneBlowupPermAction
    (Equiv.swap 0 1)).asIso.hom = (⟨affinePlaneOriginIdealSheaf, 1⟩ : MarkedIdeal (Spec (.of
    (MvPolynomial (Fin 2) ℚ)))).markedTransform affinePlaneOriginIdealSheaf) ∧ IsPrincipalization ⊤
    (Spec (.of cuspidalSubalgebraRat)).fromNormalization ∧ ∃ (Y : Scheme.{0}) (f : Y ⟶ Spec (.of
    (TauCeti.NodeAlgebra ratPolyLocX (ratPolyUniformizer ^ 4)))), IsStrongResolution f ∧
    IsBlowupTower 2 f ∧ IsPrincipalization ⊤ f := ⟨isPrincipalizingMarkedTower_zero_top (Spec (.of
    ℚ)), ⟨inferInstance, markedBlowupTower_affinePlaneOrigin.1⟩,
    markedBlowupTower_affinePlaneOrigin.2, comap_markedTransform_affinePlaneBlowupPermAction
    (Equiv.swap 0 1), LexicographicInduction.cuspidalCurveRat_principalization_top.2.2.1,
    LexicographicInduction.nodeA3RatPoly_two_step_strong_and_principalization.2.2⟩
/-- **Unified Five-Obstruction Sharpness Theorem** (`\label{thm:edesing_main_five_obstructions}`,
`\label{rem:edesing_main_architecture}`, `\label{prop:edesing_comp_sharpness}`,
`\label{prop:edesing_lex_unbounded_counterexample}`, `\label{prop:edesing_qo_char_p_sharpness}`).
-/
theorem sharpness_five_obstructions : restrictHyperplaneShear (0 : Fin 2) (MvPolynomial.X 1 ^ 2)
    kollarExampleIdeal ≠ restrictHyperplaneZero (0 : Fin 2) kollarExampleIdeal ∧ ¬
    xzBoundaryFactorization.marked.IsPermissibleCenter (specIdealSheaf (Ideal.span {(MvPolynomial.X
    2 : Poly3Q)})) ∧ (∀ k : ℕ, (fun a : Fin 2 → ℕ ↦ chartTransformExp a 2 Finset.univ 0)^[k] ![2,
    2] = ![2, 2]) ∧ (¬ WellFounded ((· < ·) : (ℚ≥0 ×ₗ ℕ) → (ℚ≥0 ×ₗ ℕ) → Prop) ∧ ∀ d : ℕ+,
    LexicographicInduction.harmonicNNRatSeq (d : ℕ) ∉ LexicographicInduction.BoundedDenomRat d) ∧
    (IsEmpty (MaximalContactHypersurface Unit (ZMod 2) (Ideal.span {diagCharTwoMv}) 2) ∧ ∀ (p : ℕ)
    [Fact p.Prime], HasOrderAtLeast p (qoZChartTransform (ZMod p) p 1 ![p] {0}) (charPPoint p)) :=
    ⟨not_restrictHyperplane_eq_kollarExampleIdeal, not_isPermissibleCenter_bad_xz,
    iterate_chartTransform_nonMinimal_two_two,
    ⟨LexicographicInduction.not_wellFounded_lt_nnrat_lex_nat,
    LexicographicInduction.harmonicNNRatSeq_notMem_boundedDenomRat_self⟩,
    ⟨isEmpty_maximalContactHypersurface_diagCharTwoMv, fun p _ ↦
    charP_qoZChartTransform_hasOrderAtLeast p⟩⟩
end WorkedSingularitiesAndSharpness
end AlgebraicGeometry.EmbeddedDesingularization
