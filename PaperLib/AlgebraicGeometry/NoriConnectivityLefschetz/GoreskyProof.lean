module

public import PaperLib.AlgebraicGeometry.Analytification.Projective
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.AlgebraicTopology.Singular.Basic

import all PaperLib.AlgebraicGeometry.Analytification.Projective
import all PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.HypersurfaceLefschetz
import PaperLib.Topology.ComplexProjectiveSpace.Projectivization
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion

/-!
# Proof of the Goresky–MacPherson Complete-Intersection Lefschetz Theorem

Identifies the image of the complex analytification of `projQuotientGradingι I` for a homogeneous
ideal `I = (F₀, …, F_{c-1}) ⊆ ℂ[Z₀, …, Z_N]` under the canonical homeomorphism
`(projectiveSpace ℂ N).Analytification ℂ ≃ₜ ℙ ℂ (Fin (N + 1) → ℂ)` with the projective zero locus
`complexProjectiveZeroLocus F`, and transports the relative singular homology vanishing theorem
`isZero_singularHomology_complexProjectiveZeroLocus` to deduce bijectivity (`k + c < N`) and
surjectivity (`k + c = N`) of the integral singular homology pushforward.

## Main declarations

* `AlgebraicGeometry.projQuotientGrading_completeIntersection_lefschetz`
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology AlgebraicTopology
  HomogeneousLocalization TauCeti
open scoped LinearAlgebra.Projectivization

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "ℤₘ" => ModuleCat.of ℤ ℤ

namespace AlgebraicGeometry

/-! ### Homeomorphism with `ℙ ℂ (Fin (N + 1) → ℂ)` and zero-locus identification -/

private def analytificationHomeomorphProjectivization (N : ℕ) :
    (projectiveSpace ℂ N).Analytification ℂ ≃ₜ ℙ ℂ (Fin (N + 1) → ℂ) :=
  (complexProjectiveSpaceAnalytificationHomeomorph N).trans
    (TauCeti.ComplexProjectiveSpace.projectivizationPiHomeomorph N)

private lemma analytificationHomeomorphProjectivization_chart (N : ℕ) (i : Fin (N + 1))
    (w : Fin N → ℂ) :
    analytificationHomeomorphProjectivization N (projectiveSpaceChartEmbedding ℂ N i w) =
      Projectivization.mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) i 1 w)
        (Fin.insertNth_one_ne_zero i w) := by
  rw [analytificationHomeomorphProjectivization, Homeomorph.trans_apply,
    complexProjectiveSpaceAnalytificationHomeomorph_chart,
    TauCeti.ComplexProjectiveSpace.projectivizationPiHomeomorph_affineParam,
    Projectivization.affineChart_symm_apply]

private lemma projectiveSpaceChartEmbedding_mem_range_projQuotientGradingι_iff
    {N c : ℕ} {F : Fin c → MvPolynomial (Fin (N + 1)) ℂ}
    {I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)}
    (hI : I.toIdeal = Ideal.span (Set.range F))
    {deg : Fin c → ℕ} (hF : ∀ r, (F r).IsHomogeneous (deg r))
    (i : Fin (N + 1)) (w : Fin N → ℂ) :
    projectiveSpaceChartEmbedding ℂ N i w ∈
        Set.range ((projQuotientGradingι I).analytificationMap (K := ℂ)) ↔
      ∀ r : Fin c, MvPolynomial.eval (Fin.insertNth (α := fun _ ↦ ℂ) i 1 w) (F r) = 0 := by
  let z : Fin (N + 1) → ℂ := Fin.insertNth (α := fun _ ↦ ℂ) i 1 w
  let botI : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) := ⊥
  let f := quotientBotToQuotientGradedHom I
  let hf := HomogeneousIdeal.irrelevant_le_map_of_surjective _
    (quotientBotToQuotientGradedHom_surjective I)
  let xBot : MvPolynomial (Fin (N + 1)) ℂ ⧸ botI.toIdeal :=
    Ideal.Quotient.mk botI.toIdeal (MvPolynomial.X i)
  have hxBot : xBot ∈ botI.quotientGrading 1 := botI.mk_X_mem_quotientGrading i
  have hfxBot : f xBot = Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i) :=
    quotientBotToQuotientGradedHom_mk I (MvPolynomial.X i)
  constructor
  · rintro ⟨q, hq⟩ r
    -- `q` lies in the affine open `D₊(X_i)` of `Proj I.quotientGrading`.
    let U := Proj.basicOpen I.quotientGrading (f xBot)
    have hq_mem_U : q.toScheme ∈ U := by
      have hmemP : ((projQuotientGradingι I).analytificationMap q).toScheme ∈
          projectiveSpaceBasicOpen ℂ N i := by
        have hrange : (projQuotientGradingι I).analytificationMap q ∈
            Set.range (projectiveSpaceChartEmbedding ℂ N i) := ⟨w, hq.symm⟩
        rwa [range_projectiveSpaceChartEmbedding] at hrange
      rw [Scheme.Analytification.toScheme_analytificationMap] at hmemP
      have hpre : q.toScheme ∈ projQuotientGradingι I ⁻¹ᵁ projectiveSpaceBasicOpen ℂ N i := hmemP
      rw [projQuotientGradingι_preimage_projectiveSpaceBasicOpen] at hpre
      simpa only [U, hfxBot] using hpre
    have hq_range_U : q ∈ Set.range (U.ι.analytificationMap (K := ℂ)) := by
      rw [U.ι.range_analytificationMap_of_isOpenImmersion, Set.mem_ofPred_eq, U.opensRange_ι]
      exact hq_mem_U
    obtain ⟨qU, hqU⟩ := hq_range_U
    -- Pull back `qU` along `Proj.basicOpenIsoSpec` to obtain a ring hom `ψ : A_{(X_i)} →+* ℂ`.
    let eIso := Proj.basicOpenIsoSpec I.quotientGrading (f xBot) (f.2 hxBot) Nat.one_pos
    let qSpec : Spec (.of ℂ) ⟶ Spec (.of (Away I.quotientGrading (f xBot))) := qU.hom ≫ eIso.hom
    let ψ : Away I.quotientGrading (f xBot) →+* ℂ := (Spec.preimage qSpec).hom
    have hq_hom : q.hom = Spec.map (CommRingCat.ofHom ψ) ≫
        Proj.awayι I.quotientGrading (f xBot) (f.2 hxBot) Nat.one_pos := by
      rw [← hqU, Scheme.Hom.analytificationMap_hom, ← Proj.basicOpenIsoSpec_inv_ι]
      change qU.hom ≫ U.ι = Spec.map (Spec.preimage (qU.hom ≫ eIso.hom)) ≫ eIso.inv ≫ U.ι
      rw [Spec.map_preimage, Category.assoc, Iso.hom_inv_id_assoc]
    have hhom :
        (Spec.map (CommRingCat.ofHom ψ) ≫
            Proj.awayι I.quotientGrading (f xBot) (f.2 hxBot) Nat.one_pos) ≫
          Proj.map f hf =
        Spec.map (CommRingCat.ofHom
          (Away.lift botI.quotientGrading (quotientEvalRingHom ℂ N z)
            (isUnit_quotientEvalRingHom_self ℂ N i w))) ≫
          Proj.awayι botI.quotientGrading xBot hxBot Nat.one_pos := by
      have h1 := congrArg Scheme.Analytification.hom hq
      rw [Scheme.Hom.analytificationMap_hom, hq_hom,
        projectiveSpaceChartEmbedding_hom ℂ N i w] at h1
      exact h1
    rw [Category.assoc, Proj.awayι_comp_map f hf Nat.one_pos xBot hxBot, ← Category.assoc,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp] at hhom
    have hspec : Spec.map (CommRingCat.ofHom (ψ.comp (Away.map f xBot))) =
        Spec.map (CommRingCat.ofHom
          (Away.lift botI.quotientGrading (quotientEvalRingHom ℂ N z)
            (isUnit_quotientEvalRingHom_self ℂ N i w))) :=
      (cancel_mono (Proj.awayι botI.quotientGrading xBot hxBot Nat.one_pos)).mp hhom
    have hring : ψ.comp (Away.map f xBot) =
        Away.lift botI.quotientGrading (quotientEvalRingHom ℂ N z)
          (isUnit_quotientEvalRingHom_self ℂ N i w) :=
      congrArg CommRingCat.Hom.hom (Spec.map_injective hspec)
    -- Evaluate both sides on the homogeneous fraction `F r / X_i^(deg r)`.
    have hFr_mem : Ideal.Quotient.mk botI.toIdeal (F r) ∈ botI.quotientGrading (deg r • 1) := by
      rw [smul_eq_mul, mul_one]
      exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ botI.toIdeal
        ((MvPolynomial.mem_homogeneousSubmodule (deg r) (F r)).mpr (hF r))
    have heval := RingHom.congr_fun hring
      (Away.mk botI.quotientGrading hxBot (deg r) (Ideal.Quotient.mk botI.toIdeal (F r)) hFr_mem)
    rw [RingHom.comp_apply, Away.map_mk, Away.lift_mk] at heval
    have hfFr : f (Ideal.Quotient.mk botI.toIdeal (F r)) = 0 := by
      rw [quotientBotToQuotientGradedHom_mk, Ideal.Quotient.eq_zero_iff_mem, hI]
      exact Ideal.subset_span ⟨r, rfl⟩
    have hzero_mk :
        Away.mk I.quotientGrading (f.2 hxBot) (deg r)
          (f (Ideal.Quotient.mk botI.toIdeal (F r))) (f.2 hFr_mem) = 0 := by
      apply HomogeneousLocalization.val_injective
      rw [Away.val_mk, hfFr, HomogeneousLocalization.val_zero, Localization.mk_zero]
    rw [hzero_mk, map_zero, quotientEvalRingHom_mk] at heval
    have hunit_ne :
        ((((isUnit_quotientEvalRingHom_self ℂ N i w).unit⁻¹ : ℂˣ) : ℂ) ^ deg r) ≠ 0 :=
      pow_ne_zero _ (Units.ne_zero _)
    exact (mul_eq_zero.mp heval.symm).resolve_right hunit_ne
  · intro hz
    have hw : ∀ p ∈ I.toIdeal, MvPolynomial.aeval z p = 0 := by
      have hle : I.toIdeal ≤ RingHom.ker (MvPolynomial.aeval z).toRingHom := by
        rw [hI, Ideal.span_le]
        rintro _ ⟨r, rfl⟩
        exact hz r
      exact fun p hp ↦ hle hp
    let evalI : (MvPolynomial (Fin (N + 1)) ℂ ⧸ I.toIdeal) →+* ℂ :=
      (Ideal.Quotient.liftₐ I.toIdeal (MvPolynomial.aeval z) hw).toRingHom
    have heval_comp : evalI.comp f.toRingHom = quotientEvalRingHom ℂ N z := by
      refine RingHom.ext fun x ↦ ?_
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      change evalI (f (Ideal.Quotient.mk botI.toIdeal p)) = _
      rw [quotientBotToQuotientGradedHom_mk, quotientEvalRingHom_mk]
      rfl
    have huI : IsUnit (evalI (f xBot)) := by
      have h1 : evalI (f xBot) = quotientEvalRingHom ℂ N z xBot :=
        RingHom.congr_fun heval_comp xBot
      rw [h1]
      exact isUnit_quotientEvalRingHom_self ℂ N i w
    let qHom : Spec (.of ℂ) ⟶ Proj I.quotientGrading :=
      Spec.map (CommRingCat.ofHom (Away.lift I.quotientGrading evalI huI)) ≫
        Proj.awayι I.quotientGrading (f xBot) (f.2 hxBot) Nat.one_pos
    have hqHom_comp :
        qHom ≫ projQuotientGradingι I = (projectiveSpaceChartEmbedding ℂ N i w).hom := by
      rw [projectiveSpaceChartEmbedding_hom ℂ N i w]
      change (Spec.map (CommRingCat.ofHom (Away.lift I.quotientGrading evalI huI)) ≫
          Proj.awayι I.quotientGrading (f xBot) (f.2 hxBot) Nat.one_pos) ≫ Proj.map f hf = _
      rw [Category.assoc, Proj.awayι_comp_map f hf Nat.one_pos xBot hxBot, ← Category.assoc,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp, Away.lift_comp_map]
      have hlift :
          Away.lift botI.quotientGrading (evalI.comp f.toRingHom) (f := xBot) huI =
            Away.lift botI.quotientGrading (quotientEvalRingHom ℂ N z)
              (isUnit_quotientEvalRingHom_self ℂ N i w) := by
        simp only [heval_comp]
      rw [hlift]
    have hover : qHom ≫ (Proj I.quotientGrading ↘ Spec (.of ℂ)) = 𝟙 (Spec (.of ℂ)) := by
      rw [← comp_over (projQuotientGradingι I) (Spec (.of ℂ)), ← Category.assoc, hqHom_comp,
        Scheme.Analytification.over]
    exact ⟨Scheme.Analytification.mk qHom hover, Scheme.Analytification.ext hqHom_comp⟩

private lemma mem_range_projQuotientGradingι_iff_mem_complexProjectiveZeroLocus
    {N c : ℕ} {F : Fin c → MvPolynomial (Fin (N + 1)) ℂ}
    {I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)}
    (hI : I.toIdeal = Ideal.span (Set.range F))
    {deg : Fin c → ℕ} (hF : ∀ r, (F r).IsHomogeneous (deg r))
    (p : (projectiveSpace ℂ N).Analytification ℂ) :
    p ∈ Set.range ((projQuotientGradingι I).analytificationMap (K := ℂ)) ↔
      analytificationHomeomorphProjectivization N p ∈ complexProjectiveZeroLocus F := by
  have hmem : p ∈ ⋃ i : Fin (N + 1), Set.range (projectiveSpaceChartEmbedding ℂ N i) := by
    rw [iUnion_range_projectiveSpaceChartEmbedding]
    exact Set.mem_univ p
  obtain ⟨i, w, rfl⟩ := Set.mem_iUnion.mp hmem
  rw [projectiveSpaceChartEmbedding_mem_range_projQuotientGradingι_iff hI hF i w,
    analytificationHomeomorphProjectivization_chart, complexProjectiveZeroLocus_mk_iff hF]

/-! ### Complete-intersection Lefschetz theorem on `Proj (ℂ[Z₀, …, Z_N] ⧸ I)^{an}` -/

/-- For any `c` nonzero homogeneous polynomials `F₀, …, F_{c-1} ∈ ℂ[Z₀, …, Z_N]` of degrees `≥ 1`
generating a homogeneous ideal `I`, the pushforward in integral singular homology along
`Proj (ℂ[Z₀, …, Z_N] ⧸ I)^{an} ⟶ (ℙ^N_ℂ)^{an}` is bijective for `k + c < N` and surjective for
`k + c = N`. -/
theorem projQuotientGrading_completeIntersection_lefschetz
    {N c : ℕ} {F : Fin c → MvPolynomial (Fin (N + 1)) ℂ} {deg : Fin c → ℕ}
    (hdeg : ∀ i, 1 ≤ deg i) (hF : ∀ i, (F i).IsHomogeneous (deg i)) (hFne : ∀ i, F i ≠ 0)
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ))
    (hI : I.toIdeal = Ideal.span (Set.range F)) (k : ℕ) :
    (k + c < N →
      Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).map
        (TopCat.ofHom ⟨(projQuotientGradingι I).analytificationMap,
          (isClosedEmbedding_analytificationMap_projQuotientGradingι I).continuous⟩))) ∧
    (k + c = N →
      Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).map
        (TopCat.ofHom ⟨(projQuotientGradingι I).analytificationMap,
          (isClosedEmbedding_analytificationMap_projQuotientGradingι I).continuous⟩))) := by
  have hEmb := isClosedEmbedding_analytificationMap_projQuotientGradingι (K := ℂ) I
  let fTop :
      TopCat.of ((Proj I.quotientGrading).Analytification ℂ) ⟶
        TopCat.of ((projectiveSpace ℂ N).Analytification ℂ) :=
    TopCat.ofHom ⟨(projQuotientGradingι I).analytificationMap, hEmb.continuous⟩
  let Y : Set ((projectiveSpace ℂ N).Analytification ℂ) :=
    Set.range ((projQuotientGradingι I).analytificationMap (K := ℂ))
  let eP := analytificationHomeomorphProjectivization N
  have hY_iff : ∀ p, p ∈ Y ↔ eP p ∈ complexProjectiveZeroLocus F :=
    mem_range_projQuotientGradingι_iff_mem_complexProjectiveZeroLocus hI hF
  by_cases hc : c = 0
  · -- Empty family (`c = 0`): `projQuotientGradingι I` induces a homeomorphism on analytifications.
    have hSurj : Function.Surjective ((projQuotientGradingι I).analytificationMap (K := ℂ)) := by
      intro p
      change p ∈ Y
      rw [hY_iff p]
      induction hq : eP p using Projectivization.ind with
      | h v hv =>
        rw [complexProjectiveZeroLocus_mk_iff hF]
        intro r
        exact Fin.elim0 (hc ▸ r)
    let eHomeo : (Proj I.quotientGrading).Analytification ℂ ≃ₜ
        (projectiveSpace ℂ N).Analytification ℂ :=
      (hEmb.isEmbedding.toHomeomorph).trans
        ((Homeomorph.setCongr (Set.range_eq_univ.mpr hSurj)).trans (Homeomorph.Set.univ _))
    have hfTop_eq :
        fTop = (TopCat.isoOfHomeo
          (X := TopCat.of ((Proj I.quotientGrading).Analytification ℂ))
          (Y := TopCat.of ((projectiveSpace ℂ N).Analytification ℂ)) eHomeo).hom :=
      TopCat.ext fun _ ↦ rfl
    have : IsIso fTop := by
      rw [hfTop_eq]
      infer_instance
    have hbij : Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).map
        fTop) :=
      ConcreteCategory.bijective_of_isIso _
    exact ⟨fun _ ↦ hbij, fun _ ↦ hbij.2⟩
  · -- Nonempty family (`c ≥ 1`): transport relative homology vanishing via `eP` and apply the LES.
    have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr hc
    let P := TopPair.ofSubset (X := TopCat.of ((projectiveSpace ℂ N).Analytification ℂ)) Y
    let ePair : P ≅ TopPair.ofSubset (X := TopCat.of (ℙ ℂ (Fin (N + 1) → ℂ)))
        (complexProjectiveZeroLocus F) :=
      TopPair.ofSubsetIso
        (X := TopCat.of ((projectiveSpace ℂ N).Analytification ℂ))
        (Y := TopCat.of (ℙ ℂ (Fin (N + 1) → ℂ))) eP hY_iff
    have hzero (j : ℕ) (hj : j + c ≤ N) : IsZero (P.singularHomology ℤₘ j) := by
      have hZ := isZero_singularHomology_complexProjectiveZeroLocus hc1 hdeg hF hFne ℤₘ hj
      refine hZ.of_iso
        { hom := TopPair.singularHomologyMap ePair.hom ℤₘ j
          inv := TopPair.singularHomologyMap ePair.inv ℤₘ j
          hom_inv_id := by
            rw [← TopPair.singularHomologyMap_comp, ePair.hom_inv_id,
              TopPair.singularHomologyMap_id]
          inv_hom_id := by
            rw [← TopPair.singularHomologyMap_comp, ePair.inv_hom_id,
              TopPair.singularHomologyMap_id] }
    let eRange : (Proj I.quotientGrading).Analytification ℂ ≃ₜ Y := hEmb.isEmbedding.toHomeomorph
    let eRangeIso : TopCat.of ((Proj I.quotientGrading).Analytification ℂ) ≅ P.snd :=
      TopCat.isoOfHomeo
        (X := TopCat.of ((Proj I.quotientGrading).Analytification ℂ))
        (Y := TopCat.of Y) eRange
    have hmap_eq :
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).map fTop =
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).map eRangeIso.hom ≫
            ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).map P.map := by
      have hfac : (fTop : TopCat.of ((Proj I.quotientGrading).Analytification ℂ) ⟶ P.fst) =
          eRangeIso.hom ≫ P.map := TopCat.ext fun _ ↦ rfl
      rw [← Functor.map_comp]
      exact congrArg (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).map) hfac
    constructor
    · intro hk
      have hisoP : IsIso (SSet.homologyMap (TopCat.toSSet.map P.map) ℤₘ k) :=
        P.isIso_homologyMap_map_of_isZero ℤₘ (hzero (k + 1) (by omega)) (hzero k (by omega))
      rw [← TauCeti.singularHomologyFunctor_obj_map] at hisoP
      have : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).map fTop) := by
        rw [hmap_eq]
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hisoP
      exact ConcreteCategory.bijective_of_isIso _
    · intro hk
      have hepiP : Epi (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).map P.map) := by
        have h := P.epi_homologyMap_map_of_isZero ℤₘ (hzero k (by omega))
        rwa [← TauCeti.singularHomologyFunctor_obj_map] at h
      intro y
      obtain ⟨z, hz⟩ := ((ModuleCat.epi_iff_surjective _).mp hepiP) y
      obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).map eRangeIso.hom)).2 z
      exact ⟨x, (congrArg (fun g ↦ g x) hmap_eq).trans (by
        change (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).map P.map)
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).map eRangeIso.hom) x) = y
        rw [hx]
        exact hz)⟩

end AlgebraicGeometry

end
