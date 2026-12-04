/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.RingTheory.TensorProduct.Quotient
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
public import TauCeti.RingTheory.RegularLocalRing.MiracleFlatness
public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.PencilLocal
public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.PencilMap
public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.QuadricProjection

/-!
# Smooth Integral Pencil Family via Miracle Flatness

Given a normal integral projective variety `X ↪ ℙᴺ` of dimension `g ≥ 2` over an
algebraically closed field `K` with a smooth `K`-rational point `x₀`, we take the finite
morphism `ψ : X ⟶ ℙᵍ` from `QuadricProjection` and pull it back along the rational pencil
map `pencilMap K g : ℙ¹_{R_a} ⟶ ℙᵍ` from `PencilMap` to form
`𝒞₀ := X ×_{ℙᵍ} ℙ¹_{R_a} ⟶ Spec R_a`.

## Main steps

1. **Dominance and étale neighborhood of the origin**: `ψ` is dominant and étale over an open
   neighborhood `U₀ ⊆ ℙᵍ` of `[1 : 0 : … : 0]` (proved in `PencilLocal`).
2. **Open cover and Miracle Flatness on the origin fiber**: `𝒞₀` is covered by `U_𝒞`
   (mapped isomorphically onto `ψ⁻¹ D₊(X_g) ⊆ X`) and `V_𝒞` (étale over `ℙ¹_{R_a}`,
   containing the infinity section `σ`). At every closed point of the origin fiber
   `Y_curve ⊆ 𝒞₀` lying in `U_𝒞`, `𝒪_{𝒞₀, z} ≃ 𝒪_{X, j_curve y}` is regular (hence
   Cohen–Macaulay) of dimension `g`, the base local ring `𝒪_{Spec R_a, 0}` is regular of
   dimension `g - 1`, and the fiber local ring `𝒪_{Y_curve, y}` has dimension `1`. Miracle
   flatness (`flat_of_isCohenMacaulay`) yields flatness at `z`, and smoothness of `Y_curve`
   yields smoothness of `p₀ : 𝒞₀ ⟶ Spec R_a` at `z`.
3. **Shrinking the base and integrality**: since `p₀` is proper, the complement of the image
   of the non-smooth locus is a nonempty open `B ⊆ Spec R_a` over which `p_B : 𝒞_B ⟶ B` is
   smooth and proper, with section `σ_B`, dense open `U_B` embedded openly in `X`, and étale
   open `V_B` containing `σ_B`. Density of `U_B` makes `𝒞_B` irreducible, hence integral.

## Main result

* `exists_smooth_integral_pencil_family`: produces the smooth proper integral pencil family
  `p : 𝒞 ⟶ B` over a nonempty smooth integral base `B`, equipped with the section `σ`,
  morphism `f : 𝒞 ⟶ X`, finite `B`-morphism `π : 𝒞 ⟶ ℙ¹_K ×_K B`, dense open `U_𝒞` mapping
  by an open immersion into `X`, and open `V_𝒞` containing `Set.range σ` on which `π` is
  étale.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open HomogeneousLocalization Opposite TopologicalSpace IsLocalRing
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

section PencilSmoothnessMain

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- For a surjective ring homomorphism `ev : R →+* K` onto a field `K` with kernel `p`, the
residue field `p.ResidueField` is canonically `R`-isomorphic to `K`. -/
private noncomputable def residueFieldEquivOfSurjective
    {R : Type u} [CommRing R] [Algebra R K]
    (hsurj : Function.Surjective (algebraMap R K))
    (p : Ideal R) [p.IsPrime] (hp : p = RingHom.ker (algebraMap R K)) :
    p.ResidueField ≃ₐ[R] K := by
  let Rp := Localization.AtPrime p
  have hinv : ∀ s : p.primeCompl, IsUnit (algebraMap R K s.1) := fun s ↦
    isUnit_iff_ne_zero.mpr (fun h0 ↦ s.2 (by
      have hmem : s.1 ∈ RingHom.ker (algebraMap R K) := h0
      rwa [← hp] at hmem))
  let φ_Rp : Rp →+* K := IsLocalization.lift hinv
  have hker_max : ∀ a ∈ maximalIdeal Rp, φ_Rp a = 0 := by
    have hle : maximalIdeal Rp ≤ RingHom.ker φ_Rp := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p Rp, Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, RingHom.mem_ker, IsLocalization.lift_eq]
      rw [hp] at hr
      exact RingHom.mem_ker.mp hr
    exact fun a ha ↦ RingHom.mem_ker.mp (hle ha)
  have hloc : IsLocalHom φ_Rp := ⟨fun a ha ↦ by
    by_contra hnot
    have hmem : a ∈ maximalIdeal Rp := (IsLocalRing.mem_maximalIdeal a).mpr hnot
    exact ha.ne_zero (hker_max a hmem)⟩
  let φ_res : p.ResidueField →+* K := IsLocalRing.ResidueField.lift φ_Rp
  have hcomm : ∀ r : R, φ_res (algebraMap R p.ResidueField r) = algebraMap R K r := fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R Rp p.ResidueField,
      IsLocalRing.ResidueField.algebraMap_eq]
    change IsLocalRing.ResidueField.lift φ_Rp (IsLocalRing.residue Rp (algebraMap R Rp r)) = _
    rw [IsLocalRing.ResidueField.lift_residue_apply, IsLocalization.lift_eq]
  let φ_alg : p.ResidueField →ₐ[R] K := ⟨φ_res, hcomm⟩
  have hbij : Function.Bijective φ_alg := by
    refine ⟨φ_res.injective, fun c ↦ ?_⟩
    obtain ⟨r, rfl⟩ := hsurj c
    exact ⟨algebraMap R p.ResidueField r, hcomm r⟩
  exact AlgEquiv.ofBijective φ_alg hbij

/-- Miracle Flatness step on the origin fiber `Y_curve ⊆ 𝒞₀`: at any closed point `y` of
`Y_curve` whose image `z = j_c y` lies in the open chart `U_𝒞₀` (mapped openly into `X`),
`p₀ : 𝒞₀ ⟶ Spec R_a` is smooth at `z`. -/
private theorem mem_smoothLocus_of_miracleFlatness {g : ℕ} (hg : 2 ≤ g)
    {X Y_curve 𝒞₀ : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [Scheme.Over Y_curve (Spec (.of K))]
    [SmoothOfRelativeDimension 1 (Y_curve ↘ Spec (.of K))]
    (p₀ : 𝒞₀ ⟶ Spec (.of (pencilBaseRing K g))) [LocallyOfFinitePresentation p₀]
    (f₀ : 𝒞₀ ⟶ X) (U_𝒞₀ : 𝒞₀.Opens) [IsOpenImmersion (U_𝒞₀.ι ≫ f₀)]
    (j_c : Y_curve ⟶ 𝒞₀) (j_curve : Y_curve ⟶ X) [IsClosedImmersion j_curve]
    (hjc_f : j_c ≫ f₀ = j_curve)
    (hjc_sm : ∀ y : Y_curve, j_curve y ∈ (X ↘ Spec (.of K)).smoothLocus)
    (hdim : topologicalKrullDim X = g)
    (hpb_jc : IsPullback j_c (Y_curve ↘ Spec (.of K)) p₀
      (Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ : Fin (g - 1) ↦ (0 : K))))))
    {y : Y_curve} (hy_cl : y ∈ closedPoints Y_curve) (hz_U : j_c y ∈ U_𝒞₀) :
    j_c y ∈ p₀.smoothLocus := by
  let R_a := pencilBaseRing K g
  let pt : Spec (.of K) := IsLocalRing.closedPoint K
  let ev_a0 : R_a →+* K := MvPolynomial.eval (fun _ : Fin (g - 1) ↦ (0 : K))
  let a0 : Spec (.of K) ⟶ Spec (.of R_a) := Spec.map (CommRingCat.ofHom ev_a0)
  let baseToK : Spec (.of R_a) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K R_a))
  let pt_a0 : Spec (.of R_a) := a0 pt
  have ha0_base : a0 ≫ baseToK = 𝟙 (Spec (.of K)) := by
    dsimp only [a0, baseToK]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hid : ev_a0.comp (algebraMap K R_a) = RingHom.id K := by
      ext c; exact MvPolynomial.eval_C c
    rw [hid, CommRingCat.ofHom_id, Spec.map_id]
  let z : 𝒞₀ := j_c y
  obtain ⟨W, hW_aff, hzW, _⟩ := exists_isAffineOpen_mem_and_subset hz_U
  let W' : 𝒞₀.affineOpens := ⟨W, hW_aff⟩
  let S := Γ(𝒞₀, W)
  let φ_RaS : CommRingCat.of R_a ⟶ CommRingCat.of S :=
    (Scheme.ΓSpecIso (.of R_a)).inv ≫ p₀.appLE ⊤ W le_top
  let _ : Algebra R_a S := φ_RaS.hom.toAlgebra
  let _ : Algebra R_a K := ev_a0.toAlgebra
  have hsurj_eva0 : Function.Surjective (algebraMap R_a K) :=
    fun c ↦ ⟨MvPolynomial.C c, MvPolynomial.eval_C c⟩
  rw [Scheme.Hom.mem_smoothLocus_iff_isSmoothAt p₀ (U := W') hzW]
  let q : PrimeSpectrum S := hW_aff.primeIdealOf ⟨z, hzW⟩
  let p_a0 : Ideal R_a := RingHom.ker ev_a0
  have hp_a0_max : p_a0.IsMaximal := RingHom.ker_isMaximal_of_surjective ev_a0 hsurj_eva0
  have hp_a0_prime : p_a0.IsPrime := hp_a0_max.isPrime
  have hp0_W_spec : hW_aff.isoSpec.inv ≫ W.ι ≫ p₀ =
      Spec.map (CommRingCat.ofHom (algebraMap R_a S)) := by
    rw [← Category.assoc, hW_aff.isoSpec_inv_ι, hW_aff.fromSpec_comp_eq_SpecMap p₀]
    rfl
  have hpt_eq : pt = ⟨⊥, Ideal.isPrime_bot⟩ := Subsingleton.elim _ _
  have hq_lies_eq : q.asIdeal.comap (algebraMap R_a S) = p_a0 := by
    have hpz : p₀ z = pt_a0 := by
      change (j_c ≫ p₀) y = a0 pt
      rw [hpb_jc.w, Scheme.Hom.comp_apply, Subsingleton.elim ((Y_curve ↘ Spec (.of K)) y) pt]
    have hspec_q : Spec.map (CommRingCat.ofHom (algebraMap R_a S)) q = pt_a0 := by
      rw [← hp0_W_spec]
      change p₀ (W.ι (hW_aff.isoSpec.inv q)) = pt_a0
      have h1 : hW_aff.isoSpec.inv q = ⟨z, hzW⟩ := by
        change (hW_aff.isoSpec.hom ≫ hW_aff.isoSpec.inv) ⟨z, hzW⟩ = ⟨z, hzW⟩
        rw [Iso.hom_inv_id]; rfl
      rw [h1]
      exact hpz
    have hcom := congrArg PrimeSpectrum.asIdeal hspec_q
    change (PrimeSpectrum.comap (algebraMap R_a S) q).asIdeal =
      (PrimeSpectrum.comap ev_a0 pt).asIdeal at hcom
    rw [hpt_eq] at hcom
    simpa [p_a0, PrimeSpectrum.comap_asIdeal, RingHom.ker_eq_comap_bot] using hcom
  have hq_lies : q.asIdeal.LiesOver p_a0 := ⟨hq_lies_eq.symm⟩
  have hfp_S : Algebra.FinitePresentation R_a S := by
    have hfp_p : LocallyOfFinitePresentation (hW_aff.isoSpec.inv ≫ W.ι ≫ p₀) := inferInstance
    rw [hp0_W_spec, HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)] at hfp_p
    exact (RingHom.finitePresentation_algebraMap (A := R_a) (B := S)).mp hfp_p
  let W0 : Y_curve.Opens := j_c ⁻¹ᵁ W
  have haff_a0 : IsAffineHom a0 := inferInstance
  have haff_jc : IsAffineHom j_c := MorphismProperty.of_isPullback hpb_jc.flip haff_a0
  have hW0_aff : IsAffineOpen W0 := hW_aff.preimage j_c
  have hyW0 : y ∈ W0 := hzW
  let T := Γ(Y_curve, W0)
  let jW_spec : Spec (.of T) ⟶ Spec (.of S) :=
    hW0_aff.isoSpec.inv ≫ (j_c ∣_ W) ≫ hW_aff.isoSpec.hom
  let pW_spec : Spec (.of T) ⟶ Spec (.of K) :=
    hW0_aff.isoSpec.inv ≫ W0.ι ≫ (Y_curve ↘ Spec (.of K))
  let φ_ST : CommRingCat.of S ⟶ CommRingCat.of T := (Scheme.Spec.preimage jW_spec).unop
  let φ_KT : CommRingCat.of K ⟶ CommRingCat.of T := (Scheme.Spec.preimage pW_spec).unop
  let _ : Algebra S T := φ_ST.hom.toAlgebra
  let _ : Algebra K T := φ_KT.hom.toAlgebra
  have hjW_spec_eq : jW_spec = Spec.map (CommRingCat.ofHom (algebraMap S T)) :=
    (Scheme.Spec.map_preimage jW_spec).symm
  have hpW_spec_eq : pW_spec = Spec.map (CommRingCat.ofHom (algebraMap K T)) :=
    (Scheme.Spec.map_preimage pW_spec).symm
  have hpb_W : IsPullback (j_c ∣_ W) (W0.ι ≫ (Y_curve ↘ Spec (.of K))) (W.ι ≫ p₀) a0 :=
    (isPullback_morphismRestrict j_c W).paste_vert hpb_jc
  have hpb_W_spec : IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap S T)))
      (Spec.map (CommRingCat.ofHom (algebraMap K T)))
      (Spec.map (CommRingCat.ofHom (algebraMap R_a S)))
      (Spec.map (CommRingCat.ofHom (algebraMap R_a K))) := by
    rw [← hjW_spec_eq, ← hpW_spec_eq, ← hp0_W_spec]
    refine hpb_W.of_iso hW0_aff.isoSpec hW_aff.isoSpec (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · dsimp only [jW_spec]; simp
    · dsimp only [pW_spec, W0]; simp
    · simp
    · dsimp only [a0]; simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  obtain ⟨e_tens, he_K, he_S⟩ := affinePullbackTensorEquiv hpb_W_spec
  let Rp := Localization.AtPrime p_a0
  let Sq := Localization.AtPrime q.asIdeal
  let _ := Localization.AtPrime.algebraOfLiesOver p_a0 q.asIdeal
  let e_resK : p_a0.ResidueField ≃ₐ[R_a] K :=
    residueFieldEquivOfSurjective hsurj_eva0 p_a0 rfl
  have hsm_T : Algebra.Smooth K T := by
    have hsm_pW : Smooth pW_spec := by
      have : Smooth (Y_curve ↘ Spec (.of K)) :=
        SmoothOfRelativeDimension.smooth 1 (Y_curve ↘ Spec (.of K))
      infer_instance
    rw [hpW_spec_eq, HasRingHomProperty.Spec_iff (P := @Smooth)] at hsm_pW
    exact (RingHom.smooth_algebraMap (R := K) (S := T)).mp hsm_pW
  have hfs_fib : Algebra.FormallySmooth p_a0.ResidueField (p_a0.Fiber S) := by
    let e_base : p_a0.ResidueField ⊗[R_a] S ≃+* T :=
      (Algebra.TensorProduct.congr e_resK
        (AlgEquiv.refl (R := R_a) (A₁ := S))).toRingEquiv.trans e_tens
    have he_comm : ∀ x : p_a0.ResidueField,
        e_base (x ⊗ₜ[R_a] 1) = algebraMap K T (e_resK x) := fun x ↦ by
      change e_tens (e_resK x ⊗ₜ[R_a] 1) = algebraMap K T (e_resK x)
      exact he_K (e_resK x)
    let _ : Algebra p_a0.ResidueField T :=
      ((algebraMap K T).comp e_resK.toRingHom).toAlgebra
    have hfs_T : Algebra.FormallySmooth p_a0.ResidueField T := by
      have h1 : RingHom.FormallySmooth (algebraMap K T) :=
        RingHom.formallySmooth_algebraMap.mpr inferInstance
      have h2 : RingHom.FormallySmooth e_resK.toRingHom :=
        RingHom.FormallySmooth.of_bijective e_resK.bijective
      exact RingHom.formallySmooth_algebraMap.mp (RingHom.FormallySmooth.comp h2 h1)
    let e_fibAlg : p_a0.Fiber S ≃ₐ[p_a0.ResidueField] T :=
      AlgEquiv.ofRingEquiv (f := e_base) he_comm
    exact Algebra.FormallySmooth.of_equiv e_fibAlg.symm
  -- (a) `Rp` is a regular local ring of Krull dimension `g - 1`.
  have hSpecRa_sm : Smooth baseToK := by
    dsimp only [baseToK]
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr inferInstance
  have hRp_iso : (Spec (.of R_a)).presheaf.stalk pt_a0 ≃+* Rp := by
    have : pt_a0.asIdeal.IsPrime := pt_a0.isPrime
    have hpa_eq : pt_a0.asIdeal = p_a0 := by
      change (PrimeSpectrum.comap ev_a0 pt).asIdeal = RingHom.ker ev_a0
      rw [hpt_eq, PrimeSpectrum.comap_asIdeal, RingHom.ker_eq_comap_bot]
    have hsub : pt_a0.asIdeal.primeCompl.map (RingEquiv.refl R_a).toMonoidHom =
        p_a0.primeCompl := by
      ext r
      simp [hpa_eq]
    exact (Spec.stalkIso (.of R_a) pt_a0).commRingCatIsoToRingEquiv.trans
      (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime pt_a0.asIdeal) Rp
        (RingEquiv.refl R_a) hsub)
  have hRp_reg : IsRegularLocalRing Rp := by
    have : IsRegularLocalRing ((Spec (.of R_a)).presheaf.stalk pt_a0) :=
      isRegularLocalRing_stalk_of_smooth baseToK pt_a0
    exact _root_.IsRegularLocalRing.of_ringEquiv hRp_iso
  have hdim_Rp : ringKrullDim Rp = ((g - 1 : ℕ) : WithBot ℕ∞) := by
    have hcl_pta0 : IsClosed ({pt_a0} : Set (Spec (.of R_a))) := by
      have : IsClosedImmersion a0 := isClosedImmersion_of_comp_eq_id baseToK a0 ha0_base
      have hrange : Set.range a0 = {pt_a0} := by
        ext w; constructor
        · rintro ⟨v, rfl⟩; exact congrArg a0 (Subsingleton.elim v pt)
        · rintro rfl; exact ⟨pt, rfl⟩
      rw [← hrange]
      exact this.isClosedEmbedding.isClosed_range
    have hdim_Ra : topologicalKrullDim (Spec (.of R_a)) = ((g - 1 : ℕ) : WithBot ℕ∞) := by
      change topologicalKrullDim (PrimeSpectrum R_a) = _
      rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
        MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
        ringKrullDim_eq_zero_of_isField (Field.toIsField K), zero_add]
      simp [Nat.card_eq_fintype_card]
    rw [← ringKrullDim_eq_of_ringEquiv hRp_iso,
      TauCeti.AlgebraicGeometry.ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed
        baseToK hcl_pta0, hdim_Ra]
  -- (b) `Sq ≃+* X.presheaf.stalk (j_curve y)` is regular (hence CM) of Krull dimension `g`.
  have hSq_stalk_C : Sq ≃+* 𝒞₀.presheaf.stalk z := by
    have hW_iso : IsIso (W.ι.stalkMap ⟨z, hzW⟩) :=
      ((IsOpenImmersion.iff_isIso_stalkMap (f := W.ι)).mp inferInstance).2 ⟨z, hzW⟩
    have hSpec_iso : IsIso (hW_aff.isoSpec.hom.stalkMap ⟨z, hzW⟩) :=
      ((IsOpenImmersion.iff_isIso_stalkMap (f := hW_aff.isoSpec.hom)).mp inferInstance).2
        ⟨z, hzW⟩
    have hq_eq : hW_aff.isoSpec.hom ⟨z, hzW⟩ = q := rfl
    let eStalk : 𝒞₀.presheaf.stalk z ≅ CommRingCat.of Sq :=
      (@asIso _ _ _ _ (W.ι.stalkMap ⟨z, hzW⟩) hW_iso) ≪≫
        (@asIso _ _ _ _ (hW_aff.isoSpec.hom.stalkMap ⟨z, hzW⟩) hSpec_iso).symm ≪≫
        (eqToIso (congrArg (Spec (.of S)).presheaf.stalk hq_eq)) ≪≫
        (Spec.stalkIso (.of S) q)
    exact eStalk.symm.commRingCatIsoToRingEquiv
  have hC_stalk_X : 𝒞₀.presheaf.stalk z ≃+* X.presheaf.stalk (j_curve y) := by
    have hfz : f₀ z = j_curve y := by
      change (j_c ≫ f₀) y = j_curve y; rw [hjc_f]
    have hU_iso : IsIso (U_𝒞₀.ι.stalkMap ⟨z, hz_U⟩) :=
      ((IsOpenImmersion.iff_isIso_stalkMap (f := U_𝒞₀.ι)).mp inferInstance).2 ⟨z, hz_U⟩
    have hUf_iso : IsIso ((U_𝒞₀.ι ≫ f₀).stalkMap ⟨z, hz_U⟩) :=
      ((IsOpenImmersion.iff_isIso_stalkMap (f := U_𝒞₀.ι ≫ f₀)).mp inferInstance).2 ⟨z, hz_U⟩
    have hfx_eq : (U_𝒞₀.ι ≫ f₀) ⟨z, hz_U⟩ = j_curve y := hfz
    let eStalk : 𝒞₀.presheaf.stalk z ≅ X.presheaf.stalk (j_curve y) :=
      (@asIso _ _ _ _ (U_𝒞₀.ι.stalkMap ⟨z, hz_U⟩) hU_iso) ≪≫
        (@asIso _ _ _ _ ((U_𝒞₀.ι ≫ f₀).stalkMap ⟨z, hz_U⟩) hUf_iso).symm ≪≫
        eqToIso (congrArg X.presheaf.stalk hfx_eq)
    exact eStalk.commRingCatIsoToRingEquiv
  let eSqX : Sq ≃+* X.presheaf.stalk (j_curve y) := hSq_stalk_C.trans hC_stalk_X
  have hSq_reg : IsRegularLocalRing Sq := by
    have : IsRegularLocalRing (X.presheaf.stalk (j_curve y)) :=
      (mem_smoothLocus_iff_isRegularLocalRing_stalk (j_curve y)).mp (hjc_sm y)
    exact _root_.IsRegularLocalRing.of_ringEquiv eSqX.symm
  have hSq_cm : Module.IsCohenMacaulay Sq Sq := TauCeti.IsRegularLocalRing.isCohenMacaulay
  have hdim_Sq : ringKrullDim Sq = (g : WithBot ℕ∞) := by
    have hcl_jcy : IsClosed ({j_curve y} : Set X) := by
      have : IsClosed ({y} : Set Y_curve) := mem_closedPoints_iff.mp hy_cl
      have himg := (inferInstance : IsClosedImmersion j_curve).isClosedEmbedding.isClosedMap
        {y} this
      simpa using himg
    rw [ringKrullDim_eq_of_ringEquiv eSqX,
      TauCeti.AlgebraicGeometry.ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed
        (X ↘ Spec (.of K)) hcl_jcy, hdim]
  -- (c) `Sq ⧸ m_Rp Sq ≃+* Y_curve.presheaf.stalk y` has Krull dimension `1`.
  let q0 : PrimeSpectrum T := hW0_aff.primeIdealOf ⟨y, hyW0⟩
  have hsurj_ST : Function.Surjective (algebraMap S T) := by
    intro t
    obtain ⟨u, rfl⟩ := e_tens.surjective t
    have hsurj_incl : Function.Surjective
        (Algebra.TensorProduct.includeRight (R := R_a) (A := K) (B := S)) := by
      intro v
      induction v using TensorProduct.inductionOn with
      | tmul c s =>
        obtain ⟨r, rfl⟩ := hsurj_eva0 c
        refine ⟨algebraMap R_a S r * s, ?_⟩
        change (1 : K) ⊗ₜ[R_a] (algebraMap R_a S r * s) = algebraMap R_a K r ⊗ₜ[R_a] s
        have h1 : (algebraMap R_a S r) * s = r • s := (Algebra.smul_def r s).symm
        have h2 : algebraMap R_a K r = r • (1 : K) := by rw [Algebra.smul_def, mul_one]
        rw [h1, h2, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      | add v₁ v₂ h₁ h₂ =>
        obtain ⟨s₁, hs₁⟩ := h₁
        obtain ⟨s₂, hs₂⟩ := h₂
        exact ⟨s₁ + s₂, by rw [map_add, hs₁, hs₂]⟩
    obtain ⟨s, hs⟩ := hsurj_incl u
    exact ⟨s, by rw [← hs]; exact (he_S s).symm⟩
  have hq0_comap : q0.asIdeal.comap (algebraMap S T) = q.asIdeal := by
    have hjW_q0 : jW_spec q0 = q := by
      have h1 : hW0_aff.isoSpec.inv q0 = ⟨y, hyW0⟩ := by
        change (hW0_aff.isoSpec.hom ≫ hW0_aff.isoSpec.inv) ⟨y, hyW0⟩ = ⟨y, hyW0⟩
        rw [Iso.hom_inv_id]; rfl
      have h2 : (j_c ∣_ W) ⟨y, hyW0⟩ = ⟨z, hzW⟩ := by
        apply W.ι.isOpenEmbedding.injective
        change (j_c ∣_ W ≫ W.ι) ⟨y, hyW0⟩ = z
        rw [morphismRestrict_ι]; rfl
      change hW_aff.isoSpec.hom ((j_c ∣_ W) (hW0_aff.isoSpec.inv q0)) = q
      rw [h1, h2]; rfl
    rw [hjW_spec_eq] at hjW_q0
    exact congrArg PrimeSpectrum.asIdeal hjW_q0
  have hquot_iso : Sq ⧸ (maximalIdeal Rp).map (algebraMap Rp Sq) ≃+*
      Y_curve.presheaf.stalk y := by
    let e1 : Sq ⧸ (maximalIdeal Rp).map (algebraMap Rp Sq) ≃+*
        Sq ⊗[Rp] (Rp ⧸ maximalIdeal Rp) :=
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot Sq (maximalIdeal Rp)).toRingEquiv
    let e2 : Sq ⊗[Rp] (Rp ⧸ maximalIdeal Rp) ≃+* p_a0.ResidueField ⊗[Rp] Sq :=
      (Algebra.TensorProduct.comm Rp Sq (Rp ⧸ maximalIdeal Rp)).toRingEquiv
    let _ : Algebra S (p_a0.ResidueField ⊗[R_a] S) := Algebra.TensorProduct.rightAlgebra
    let e3a : (p_a0.ResidueField ⊗[R_a] S) ⊗[S] Sq ≃+* p_a0.ResidueField ⊗[Rp] Sq := by
      let e_sw : p_a0.ResidueField ⊗[R_a] S ≃ₐ[S] S ⊗[R_a] p_a0.ResidueField :=
        { __ := Algebra.TensorProduct.comm _ _ _, commutes' _ := rfl }
      exact (((Algebra.TensorProduct.comm _ _ _).restrictScalars R_a).trans <|
        ((Algebra.TensorProduct.congr (.refl (R := S)) e_sw).restrictScalars R_a).trans <|
        ((Algebra.TensorProduct.cancelBaseChange _ _ S _ _).restrictScalars R_a).trans <|
        (Algebra.TensorProduct.comm _ _ _).trans
          (Algebra.TensorProduct.equivOfCompatibleSMul ..)).toRingEquiv
    let e_fibS : p_a0.ResidueField ⊗[R_a] S ≃ₐ[S] T :=
      AlgEquiv.ofRingEquiv
        (f := (Algebra.TensorProduct.congr e_resK
          (AlgEquiv.refl (R := R_a) (A₁ := S))).toRingEquiv.trans e_tens)
        fun s ↦ by
          change e_tens (e_resK 1 ⊗ₜ[R_a] s) = algebraMap S T s
          rw [map_one]; exact he_S s
    let e4 : (p_a0.ResidueField ⊗[R_a] S) ⊗[S] Sq ≃+* T ⊗[S] Sq :=
      (Algebra.TensorProduct.congr e_fibS (AlgEquiv.refl (R := S) (A₁ := Sq))).toRingEquiv
    let q_comap : Ideal S := q0.asIdeal.comap (algebraMap S T)
    have : q_comap.IsPrime := Ideal.IsPrime.comap (algebraMap S T)
    have hsub_q : q.asIdeal.primeCompl.map (RingEquiv.refl S).toMonoidHom =
        q_comap.primeCompl := by
      ext s
      simp [q_comap, hq0_comap]
    let eLoc : Sq ≃ₐ[S] Localization.AtPrime q_comap :=
      AlgEquiv.ofRingEquiv
        (f := IsLocalization.ringEquivOfRingEquiv Sq (Localization.AtPrime q_comap)
          (RingEquiv.refl S) hsub_q)
        (fun s ↦ by
          change IsLocalization.ringEquivOfRingEquiv Sq (Localization.AtPrime q_comap)
            (RingEquiv.refl S) hsub_q (algebraMap S Sq s) =
            algebraMap S (Localization.AtPrime q_comap) s
          exact IsLocalization.ringEquivOfRingEquiv_eq hsub_q s)
    let e5 : T ⊗[S] Sq ≃+* Localization.AtPrime q0.asIdeal :=
      (Algebra.TensorProduct.congr (AlgEquiv.refl (R := S) (A₁ := T)) eLoc).toRingEquiv.trans
        (tensorLocalizationAtPrimeEquivOfSurjective hsurj_ST q0.asIdeal).toRingEquiv
    let e6 : Localization.AtPrime q0.asIdeal ≃+* Y_curve.presheaf.stalk y := by
      have hW0_iso : IsIso (W0.ι.stalkMap ⟨y, hyW0⟩) :=
        ((IsOpenImmersion.iff_isIso_stalkMap (f := W0.ι)).mp inferInstance).2 ⟨y, hyW0⟩
      have hSpec_iso : IsIso (hW0_aff.isoSpec.hom.stalkMap ⟨y, hyW0⟩) :=
        ((IsOpenImmersion.iff_isIso_stalkMap (f := hW0_aff.isoSpec.hom)).mp inferInstance).2
          ⟨y, hyW0⟩
      have hq0_eq : hW0_aff.isoSpec.hom ⟨y, hyW0⟩ = q0 := rfl
      let eStalk : Y_curve.presheaf.stalk y ≅
          CommRingCat.of (Localization.AtPrime q0.asIdeal) :=
        (@asIso _ _ _ _ (W0.ι.stalkMap ⟨y, hyW0⟩) hW0_iso) ≪≫
          (@asIso _ _ _ _ (hW0_aff.isoSpec.hom.stalkMap ⟨y, hyW0⟩) hSpec_iso).symm ≪≫
          (eqToIso (congrArg (Spec (.of T)).presheaf.stalk hq0_eq)) ≪≫
          (Spec.stalkIso (.of T) q0)
      exact eStalk.symm.commRingCatIsoToRingEquiv
    exact e1.trans (e2.trans (e3a.symm.trans (e4.trans (e5.trans e6))))
  have hdim_quot : ringKrullDim (Sq ⧸ (maximalIdeal Rp).map (algebraMap Rp Sq)) = 1 := by
    rw [ringKrullDim_eq_of_ringEquiv hquot_iso]
    have := ((TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
      (Y_curve ↘ Spec (.of K)) 1).mp inferInstance).2 y (mem_closedPoints_iff.mp hy_cl)
    simpa using this
  have hdim_add : ringKrullDim Sq =
      ringKrullDim Rp + ringKrullDim (Sq ⧸ (maximalIdeal Rp).map (algebraMap Rp Sq)) := by
    rw [hdim_Sq, hdim_Rp, hdim_quot]
    have hg_eq : g = (g - 1) + 1 := by omega
    norm_cast
  have hflat : Module.Flat Rp Sq := TauCeti.Algebra.flat_of_isCohenMacaulay hSq_cm hdim_add
  exact isSmoothAt_of_flat_atPrime_of_formallySmooth_fiber p_a0 q.asIdeal hflat

omit [IsAlgClosed K] in
/-- Restriction step: given the total pencil family `𝒞₀ ⟶ Spec R_a` over the polynomial base
`R_a` together with a nonempty open `B_open ⊆ Spec R_a` over which `p₀` is smooth, restrict
everything to `B := B_open` and deduce integrality, Noetherianity, smoothness, properness,
density of `U_B`, and étaleness on `V_B`. -/
private theorem restrict_pencil_to_smoothBase {g : ℕ} (hg1 : 1 ≤ g) {X 𝒞₀ : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X]
    (x₀ : Spec (.of K) ⟶ X)
    (ψ : X ⟶ projSpace K g) [ψ.IsOver (Spec (.of K))]
    (f₀ : 𝒞₀ ⟶ X) (π₀ : 𝒞₀ ⟶ projectiveLine (pencilBaseRing K g)) [IsFinite π₀]
    (hcomm : f₀ ≫ ψ = π₀ ≫ pencilMap K g hg1)
    (σ₀ : Spec (.of (pencilBaseRing K g)) ⟶ 𝒞₀)
    (hσ₀_f : σ₀ ≫ f₀ =
      Spec.map (CommRingCat.ofHom (algebraMap K (pencilBaseRing K g))) ≫ x₀)
    (hσ₀_p : σ₀ ≫ (π₀ ≫ (projectiveLine (pencilBaseRing K g) ↘
      Spec (.of (pencilBaseRing K g)))) = 𝟙 (Spec (.of (pencilBaseRing K g))))
    (U_𝒞₀ V_𝒞₀ : 𝒞₀.Opens) (U₀ : (projSpace K g).Opens)
    (hU_𝒞₀_eq : U_𝒞₀ = π₀ ⁻¹ᵁ (pencilMap K g hg1 ⁻¹ᵁ
      Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X (Fin.last g))))
    (hV_𝒞₀_eq : V_𝒞₀ = π₀ ⁻¹ᵁ (pencilMap K g hg1 ⁻¹ᵁ U₀))
    (hUV_top : U_𝒞₀ ⊔ V_𝒞₀ = ⊤)
    [IsOpenImmersion (U_𝒞₀.ι ≫ f₀)]
    (hσ₀_V : Set.range σ₀ ⊆ (V_𝒞₀ : Set 𝒞₀))
    [Etale (π₀ ∣_ (pencilMap K g hg1 ⁻¹ᵁ U₀))]
    (B_open : (Spec (.of (pencilBaseRing K g))).Opens) [Nonempty B_open]
    (hB_le : (π₀ ≫ (projectiveLine (pencilBaseRing K g) ↘
      Spec (.of (pencilBaseRing K g)))) ⁻¹ᵁ B_open ≤
      (π₀ ≫ (projectiveLine (pencilBaseRing K g) ↘
        Spec (.of (pencilBaseRing K g)))).smoothLocus) :
    ∃ (B : Scheme.{u}) (_ : B.Over (Spec (.of K)))
      (_ : IsIntegral B) (_ : AlgebraicGeometry.IsNoetherian B)
      (_ : Smooth (B ↘ Spec (.of K))) (_ : Nonempty B)
      (𝒞 : Scheme.{u}) (_ : 𝒞.Over (Spec (.of K)))
      (_ : IsIntegral 𝒞) (_ : AlgebraicGeometry.IsNoetherian 𝒞)
      (p : 𝒞 ⟶ B) (_ : p.IsOver (Spec (.of K))) (_ : IsProper p) (_ : Smooth p)
      (σ : B ⟶ 𝒞) (f : 𝒞 ⟶ X) (_ : f.IsOver (Spec (.of K)))
      (π : 𝒞 ⟶ pullback (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K)))
      (_ : IsFinite π)
      (U_𝒞 V_𝒞 : 𝒞.Opens),
      σ ≫ p = 𝟙 B ∧
      σ ≫ f = (B ↘ Spec (.of K)) ≫ x₀ ∧
      π ≫ pullback.snd (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K)) = p ∧
      Dense (U_𝒞 : Set 𝒞) ∧
      IsOpenImmersion (U_𝒞.ι ≫ f) ∧
      Set.range σ ⊆ (V_𝒞 : Set 𝒞) ∧
      Etale (V_𝒞.ι ≫ π) := by
  let R_a := pencilBaseRing K g
  let pMap : projectiveLine R_a ⟶ projSpace K g := pencilMap K g hg1
  let pP1 : projectiveLine R_a ⟶ Spec (.of R_a) := projectiveLine R_a ↘ Spec (.of R_a)
  let p₀ : 𝒞₀ ⟶ Spec (.of R_a) := π₀ ≫ pP1
  let baseToK : Spec (.of R_a) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K R_a))
  let D_last : (projSpace K g).Opens :=
    Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X (Fin.last g))
  have hpP1_prop : IsProper pP1 := by
    dsimp only [pP1]
    rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec]
    infer_instance
  have hp₀_prop : IsProper p₀ := inferInstance
  let B : Scheme.{u} := (B_open : Scheme.{u})
  let _ : B.Over (Spec (.of K)) := ⟨B_open.ι ≫ baseToK⟩
  have hB_ne : Nonempty B := inferInstance
  have hSpecRa_sm : Smooth baseToK := by
    dsimp only [baseToK]
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr inferInstance
  have hB_sm : Smooth (B ↘ Spec (.of K)) := by
    change Smooth (B_open.ι ≫ baseToK); infer_instance
  have hB_int : IsIntegral B := by
    have : IsIntegral (Spec (.of R_a)) := inferInstance
    exact isIntegral_of_isOpenImmersion B_open.ι
  have hB_noeth : AlgebraicGeometry.IsNoetherian B := by
    have : NoetherianSpace (Spec (.of R_a)) := inferInstance
    have : NoetherianSpace B := B_open.ι.isOpenEmbedding.isInducing.noetherianSpace
    exact ⟨⟩
  let 𝒞_B : Scheme.{u} := (p₀ ⁻¹ᵁ B_open : Scheme.{u})
  let p_B : 𝒞_B ⟶ B := p₀ ∣_ B_open
  let _ : 𝒞_B.Over (Spec (.of K)) := ⟨p_B ≫ (B ↘ Spec (.of K))⟩
  have hp_B_over : p_B.IsOver (Spec (.of K)) := ⟨rfl⟩
  have hp_B_prop : IsProper p_B :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict p₀ B_open).flip hp₀_prop
  have hp_B_sm : Smooth p_B := by
    have hsm_comp : Smooth ((p₀ ⁻¹ᵁ B_open).ι ≫ p₀) := by
      have hfac : (p₀ ⁻¹ᵁ B_open).ι ≫ p₀ =
          𝒞₀.homOfLE hB_le ≫ p₀.smoothLocus.ι ≫ p₀ := by
        rw [Scheme.homOfLE_ι_assoc]
      rw [hfac]; infer_instance
    have hsm_pB_comp : Smooth (p_B ≫ B_open.ι) := by rwa [morphismRestrict_ι]
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, eq_top_iff]
    intro z _
    have hmem : z ∈ (p_B ≫ B_open.ι).smoothLocus := by
      rw [Scheme.Hom.smoothLocus_eq_top]; trivial
    rw [Scheme.Hom.mem_smoothLocus] at hmem ⊢
    rw [Scheme.Hom.stalkMap_comp] at hmem
    have : IsIso (B_open.ι.stalkMap (p_B z)) :=
      ((IsOpenImmersion.iff_isIso_stalkMap (f := B_open.ι)).mp inferInstance).2 (p_B z)
    exact (RingHom.FormallySmooth.respectsIso.cancel_left_isIso
      (B_open.ι.stalkMap (p_B z)) (p_B.stalkMap z)).mp hmem
  have hCB_smK : Smooth (𝒞_B ↘ Spec (.of K)) := by
    change Smooth (p_B ≫ (B ↘ Spec (.of K))); infer_instance
  have hCB_noeth : AlgebraicGeometry.IsNoetherian 𝒞_B := by
    have : IsLocallyNoetherian 𝒞_B := LocallyOfFiniteType.isLocallyNoetherian p_B
    have : CompactSpace 𝒞_B := QuasiCompact.compactSpace_of_compactSpace p_B
    exact ⟨⟩
  have hCB_red : IsReduced 𝒞_B := by
    have : IsRegular 𝒞_B :=
      ⟨fun z ↦ isRegularLocalRing_stalk_of_smooth (𝒞_B ↘ Spec (.of K)) z⟩
    have : IsNormalScheme 𝒞_B := inferInstance
    exact inferInstance
  -- Section `σ_B : B ⟶ 𝒞_B` and morphism `f_B : 𝒞_B ⟶ X`.
  have hσ_range : Set.range (B_open.ι ≫ σ₀) ⊆ Set.range (p₀ ⁻¹ᵁ B_open).ι := by
    rintro _ ⟨b, rfl⟩
    rw [Scheme.Opens.range_ι]
    change p₀ (σ₀ b.1) ∈ B_open
    rw [← Scheme.Hom.comp_apply, hσ₀_p]
    exact b.2
  let σ_B : B ⟶ 𝒞_B := IsOpenImmersion.lift (p₀ ⁻¹ᵁ B_open).ι (B_open.ι ≫ σ₀) hσ_range
  have hσB_ι : σ_B ≫ (p₀ ⁻¹ᵁ B_open).ι = B_open.ι ≫ σ₀ :=
    IsOpenImmersion.lift_fac (p₀ ⁻¹ᵁ B_open).ι (B_open.ι ≫ σ₀) hσ_range
  have hσB_p : σ_B ≫ p_B = 𝟙 B := by
    rw [← cancel_mono B_open.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
      hσB_ι, Category.assoc, hσ₀_p, Category.comp_id, Category.id_comp]
  let f_B : 𝒞_B ⟶ X := (p₀ ⁻¹ᵁ B_open).ι ≫ f₀
  have hσB_f : σ_B ≫ f_B = (B ↘ Spec (.of K)) ≫ x₀ := by
    dsimp only [f_B]
    rw [← Category.assoc, hσB_ι, Category.assoc, hσ₀_f, ← Category.assoc]
    rfl
  have hfB_over : f_B.IsOver (Spec (.of K)) := ⟨by
    change ((p₀ ⁻¹ᵁ B_open).ι ≫ f₀) ≫ (X ↘ Spec (.of K)) = p_B ≫ (B_open.ι ≫ baseToK)
    rw [Category.assoc, ← comp_over ψ (Spec (.of K)), ← Category.assoc f₀ ψ, hcomm,
      Category.assoc, pencilMap_over K g hg1, ← Category.assoc π₀, ← Category.assoc,
      ← morphismRestrict_ι p₀ B_open, Category.assoc]⟩
  -- Finite `B`-morphism `π_B : 𝒞_B ⟶ ℙ¹_K ×_K B`.
  let P_B : (projectiveLine R_a).Opens := pP1 ⁻¹ᵁ B_open
  have hpb_PB : IsPullback (P_B.ι ≫ projectiveLine.baseChangeProjection K R_a) (pP1 ∣_ B_open)
      (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K)) :=
    (isPullback_morphismRestrict pP1 B_open).flip.paste_horiz
      (projectiveLine.isPullback_baseChangeProjection K R_a)
  let e_P : (P_B : Scheme.{u}) ≅
      pullback (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K)) :=
    hpb_PB.isoPullback
  have heP_snd : e_P.hom ≫ pullback.snd (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K)) =
      pP1 ∣_ B_open := hpb_PB.isoPullback_hom_snd
  have hCB_eq_PB : p₀ ⁻¹ᵁ B_open = π₀ ⁻¹ᵁ P_B := Scheme.Hom.comp_preimage π₀ pP1 B_open
  let π_B : 𝒞_B ⟶ pullback (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K)) :=
    (𝒞₀.isoOfEq hCB_eq_PB).hom ≫ (π₀ ∣_ P_B) ≫ e_P.hom
  have hπB_fin : IsFinite π_B := by
    have : IsFinite (π₀ ∣_ P_B) :=
      MorphismProperty.of_isPullback (isPullback_morphismRestrict π₀ P_B).flip inferInstance
    infer_instance
  have hπB_snd :
      π_B ≫ pullback.snd (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K)) = p_B := by
    dsimp only [π_B]
    rw [Category.assoc, Category.assoc, heP_snd]
    rw [← cancel_mono B_open.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
      ← Category.assoc (π₀ ∣_ P_B), morphismRestrict_ι, ← Category.assoc,
      Scheme.isoOfEq_hom_ι_assoc, morphismRestrict_ι, Category.assoc]
  -- Opens `U_B` and `V_B` on `𝒞_B`.
  let U_B : 𝒞_B.Opens := (p₀ ⁻¹ᵁ B_open).ι ⁻¹ᵁ U_𝒞₀
  let V_B : 𝒞_B.Opens := (p₀ ⁻¹ᵁ B_open).ι ⁻¹ᵁ V_𝒞₀
  have hUB_openImm : IsOpenImmersion (U_B.ι ≫ f_B) := by
    have hfac : U_B.ι ≫ f_B = ((p₀ ⁻¹ᵁ B_open).ι ∣_ U_𝒞₀) ≫ (U_𝒞₀.ι ≫ f₀) := by
      dsimp only [f_B]; rw [← Category.assoc, ← Category.assoc, morphismRestrict_ι]
    rw [hfac]; infer_instance
  have hσB_V : Set.range σ_B ⊆ (V_B : Set 𝒞_B) := by
    rintro _ ⟨b, rfl⟩
    change (p₀ ⁻¹ᵁ B_open).ι (σ_B b) ∈ V_𝒞₀
    rw [← Scheme.Hom.comp_apply, hσB_ι, Scheme.Hom.comp_apply]
    exact hσ₀_V ⟨B_open.ι b, rfl⟩
  have hVB_etale : Etale (V_B.ι ≫ π_B) := by
    have hcomp : (V_B.ι ≫ (𝒞₀.isoOfEq hCB_eq_PB).hom ≫ (π₀ ∣_ P_B)) ≫ P_B.ι =
        ((p₀ ⁻¹ᵁ B_open).ι ∣_ V_𝒞₀) ≫ (𝒞₀.isoOfEq hV_𝒞₀_eq).hom ≫
          (π₀ ∣_ (pMap ⁻¹ᵁ U₀)) ≫ (pMap ⁻¹ᵁ U₀).ι := by
      rw [Category.assoc, Category.assoc, morphismRestrict_ι,
        Scheme.isoOfEq_hom_ι_assoc, morphismRestrict_ι, Scheme.isoOfEq_hom_ι_assoc,
        ← Category.assoc V_B.ι, ← Category.assoc ((p₀ ⁻¹ᵁ B_open).ι ∣_ V_𝒞₀),
        morphismRestrict_ι]
    have het_comp :
        Etale ((V_B.ι ≫ (𝒞₀.isoOfEq hCB_eq_PB).hom ≫ (π₀ ∣_ P_B)) ≫ P_B.ι) := by
      rw [hcomp]; infer_instance
    have het1 : Etale (V_B.ι ≫ (𝒞₀.isoOfEq hCB_eq_PB).hom ≫ (π₀ ∣_ P_B)) :=
      Etale.of_comp _ P_B.ι
    have hfac : V_B.ι ≫ π_B =
        (V_B.ι ≫ (𝒞₀.isoOfEq hCB_eq_PB).hom ≫ (π₀ ∣_ P_B)) ≫ e_P.hom := by
      dsimp only [π_B]; simp only [Category.assoc]
    rw [hfac]
    infer_instance
  -- Density of `U_B` in `𝒞_B`.
  have hUB_dense : Dense (U_B : Set 𝒞_B) := by
    rw [dense_iff_inter_open]
    intro O hO hOne
    obtain ⟨z, hzO⟩ := hOne
    have hz_uv : (p₀ ⁻¹ᵁ B_open).ι z ∈ U_𝒞₀ ⊔ V_𝒞₀ := by rw [hUV_top]; trivial
    rcases hz_uv with hzU | hzV
    · exact ⟨z, hzO, hzU⟩
    · let O' : Set (V_𝒞₀ : Scheme.{u}) := V_𝒞₀.ι ⁻¹' ((p₀ ⁻¹ᵁ B_open).ι '' O)
      have hO'_open : IsOpen O' :=
        ((p₀ ⁻¹ᵁ B_open).ι.isOpenEmbedding.isOpenMap _ hO).preimage V_𝒞₀.ι.continuous
      have hO'_ne : O'.Nonempty := ⟨⟨(p₀ ⁻¹ᵁ B_open).ι z, hzV⟩, z, hzO, rfl⟩
      have hmap_open : IsOpenMap (V_𝒞₀.ι ≫ π₀) := by
        have hfac : V_𝒞₀.ι ≫ π₀ =
            (𝒞₀.isoOfEq hV_𝒞₀_eq).hom ≫ (π₀ ∣_ (pMap ⁻¹ᵁ U₀)) ≫ (pMap ⁻¹ᵁ U₀).ι := by
          rw [morphismRestrict_ι, Scheme.isoOfEq_hom_ι_assoc]
        rw [hfac]
        have : UniversallyOpen
            ((𝒞₀.isoOfEq hV_𝒞₀_eq).hom ≫ (π₀ ∣_ (pMap ⁻¹ᵁ U₀)) ≫ (pMap ⁻¹ᵁ U₀).ι) :=
          inferInstance
        exact Scheme.Hom.isOpenMap _
      let W_img : Set (projectiveLine R_a) := (V_𝒞₀.ι ≫ π₀) '' O'
      have hW_img_open : IsOpen W_img := hmap_open O' hO'_open
      have hW_img_ne : W_img.Nonempty := hO'_ne.image _
      have hdense_P1 : Dense (Set.range (projectiveLine.polynomialChartι R_a 0)) :=
        IsDominant.denseRange (f := projectiveLine.polynomialChartι R_a 0)
      obtain ⟨w, hw_img, hw_chart⟩ :=
        (dense_iff_inter_open.mp hdense_P1) W_img hW_img_open hW_img_ne
      obtain ⟨v, hvO', rfl⟩ := hw_img
      obtain ⟨z', hz'O, hz'eq⟩ := hvO'
      refine ⟨z', hz'O, ?_⟩
      change (p₀ ⁻¹ᵁ B_open).ι z' ∈ U_𝒞₀
      rw [hU_𝒞₀_eq]
      change π₀ ((p₀ ⁻¹ᵁ B_open).ι z') ∈ pMap ⁻¹ᵁ D_last
      rw [hz'eq, pencilMap_preimage_basicOpen_last K g hg1,
        ← projectiveLine.opensRange_polynomialChartι R_a 0]
      exact hw_chart
  -- `𝒞_B` is irreducible (dense open `U_B` embeds openly into integral `X`) and reduced.
  have hCB_int : IsIntegral 𝒞_B := by
    rw [isIntegral_iff_irreducibleSpace_and_isReduced]
    refine ⟨?_, hCB_red⟩
    have hCB_ne : Nonempty 𝒞_B := ⟨σ_B (Classical.arbitrary B)⟩
    have hUB_ne : (U_B : Set 𝒞_B).Nonempty := hUB_dense.nonempty
    have hUB_irr : IsIrreducible (U_B : Set 𝒞_B) := by
      refine ⟨hUB_ne, ?_⟩
      intro s t hs ht hne_s hne_t
      have hopen : IsOpenMap (U_B.ι ≫ f_B) := hUB_openImm.base_open.isOpenMap
      let sX : Set X := (U_B.ι ≫ f_B) '' (U_B.ι ⁻¹' s)
      let tX : Set X := (U_B.ι ≫ f_B) '' (U_B.ι ⁻¹' t)
      have hsX_open : IsOpen sX := hopen _ (hs.preimage U_B.ι.continuous)
      have htX_open : IsOpen tX := hopen _ (ht.preimage U_B.ι.continuous)
      have hsX_ne : sX.Nonempty := by
        obtain ⟨u, huU, hus⟩ := hne_s
        exact ⟨(U_B.ι ≫ f_B) ⟨u, huU⟩, ⟨u, huU⟩, hus, rfl⟩
      have htX_ne : tX.Nonempty := by
        obtain ⟨u, huU, hut⟩ := hne_t
        exact ⟨(U_B.ι ≫ f_B) ⟨u, huU⟩, ⟨u, huU⟩, hut, rfl⟩
      obtain ⟨x, -, hx_s, hx_t⟩ :=
        PreirreducibleSpace.isPreirreducible_univ sX tX hsX_open htX_open
          (by simpa using hsX_ne) (by simpa using htX_ne)
      obtain ⟨u₁, hu₁s, hu₁eq⟩ := hx_s
      obtain ⟨u₂, hu₂t, hu₂eq⟩ := hx_t
      have hu_eq : u₁ = u₂ := hUB_openImm.base_open.injective (hu₁eq.trans hu₂eq.symm)
      subst hu_eq
      exact ⟨u₁.1, u₁.2, hu₁s, hu₂t⟩
    have huniv : IsIrreducible (Set.univ : Set 𝒞_B) := by
      rw [← hUB_dense.closure_eq]
      exact hUB_irr.closure
    exact { toPreirreducibleSpace := ⟨huniv.isPreirreducible⟩
            toNonempty := ⟨huniv.nonempty.some⟩ }
  exact ⟨B, inferInstance, hB_int, hB_noeth, hB_sm, hB_ne,
    𝒞_B, inferInstance, hCB_int, hCB_noeth, p_B, hp_B_over, hp_B_prop, hp_B_sm,
    σ_B, f_B, hfB_over, π_B, hπB_fin, U_B, V_B,
    hσB_p, hσB_f, hπB_snd, hUB_dense, hUB_openImm, hσB_V, hVB_etale⟩

/-- **Smooth integral pencil family**: given a normal integral projective variety `X ↪ ℙᴺ` of
dimension `g ≥ 2` over an algebraically closed field `K` with a smooth `K`-rational point `x₀`,
there exists a smooth proper morphism `p : 𝒞 ⟶ B` between integral Noetherian `K`-schemes with
`B` nonempty and smooth over `K`, a section `σ : B ⟶ 𝒞` lying over `x₀`, a `K`-morphism
`f : 𝒞 ⟶ X`, a finite `B`-morphism `π : 𝒞 ⟶ ℙ¹_K ×_K B`, a dense open `U_𝒞 ⊆ 𝒞` on which `f`
is an open immersion, and an open `V_𝒞 ⊆ 𝒞` containing `Set.range σ` on which `π` is étale. -/
theorem exists_smooth_integral_pencil_family {N g : ℕ} (hg : 2 ≤ g) {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X]
    [AlgebraicGeometry.IsNoetherian X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (i_X : X ⟶ projSpace K N) [IsClosedImmersion i_X] [i_X.IsOver (Spec (.of K))]
    (x₀ : Spec (.of K) ⟶ X)
    (hx₀_over : x₀ ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    (hx₀_emb : x₀ ≫ i_X = coordPointZero K N)
    (hx₀_reg : x₀ (IsLocalRing.closedPoint K) ∈ X.regularLocus)
    (hdim : topologicalKrullDim X = g) :
    ∃ (B : Scheme.{u}) (_ : B.Over (Spec (.of K)))
      (_ : IsIntegral B) (_ : AlgebraicGeometry.IsNoetherian B)
      (_ : Smooth (B ↘ Spec (.of K))) (_ : Nonempty B)
      (𝒞 : Scheme.{u}) (_ : 𝒞.Over (Spec (.of K)))
      (_ : IsIntegral 𝒞) (_ : AlgebraicGeometry.IsNoetherian 𝒞)
      (p : 𝒞 ⟶ B) (_ : p.IsOver (Spec (.of K))) (_ : IsProper p) (_ : Smooth p)
      (σ : B ⟶ 𝒞) (f : 𝒞 ⟶ X) (_ : f.IsOver (Spec (.of K)))
      (π : 𝒞 ⟶ pullback (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K)))
      (_ : IsFinite π)
      (U_𝒞 V_𝒞 : 𝒞.Opens),
      σ ≫ p = 𝟙 B ∧
      σ ≫ f = (B ↘ Spec (.of K)) ≫ x₀ ∧
      π ≫ pullback.snd (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K)) = p ∧
      Dense (U_𝒞 : Set 𝒞) ∧
      IsOpenImmersion (U_𝒞.ι ≫ f) ∧
      Set.range σ ⊆ (V_𝒞 : Set 𝒞) ∧
      Etale (V_𝒞.ι ≫ π) := by
  have hg1 : 1 ≤ g := by omega
  let pt : Spec (.of K) := IsLocalRing.closedPoint K
  -- Step 1: Quadric pencil projection `ψ : X ⟶ ℙᵍ`, dominance, and étale neighborhood `U₀`.
  obtain ⟨ψ, hψ_over, hψ_fin, Y_curve, hYc_over, j_curve, π_curve, x_c,
    Y_pt, hYp_over, j_pt, x_p, hx₀_ψ, hDlast_ne,
    hjc_cl, hjc_over, hYc_sm1, hjc_sm, hxc_j, hpb_curve,
    hjp_cl, hjp_over, hYp_sm0, hYp_fin, hxp_j, hpb_pt⟩ :=
    exists_quadric_pencil_projection hg i_X x₀ hx₀_over hx₀_emb hx₀_reg hdim
  have : IsDominant ψ := isDominant_of_isFinite_projSpace ψ x₀ hx₀_over hx₀_ψ hdim
  obtain ⟨U₀, hpt0_U0, hψ_etale_U0⟩ := exists_etale_open_of_smoothZeroFiber ψ j_pt hpb_pt
  -- Step 2: Pullback `𝒞₀ := X ×_{ℙᵍ} ℙ¹_{R_a}` along `pencilMap K g hg1`.
  let R_a := pencilBaseRing K g
  let pMap : projectiveLine R_a ⟶ projSpace K g := pencilMap K g hg1
  let pP1 : projectiveLine R_a ⟶ Spec (.of R_a) := projectiveLine R_a ↘ Spec (.of R_a)
  let 𝒞₀ : Scheme.{u} := pullback ψ pMap
  let f₀ : 𝒞₀ ⟶ X := pullback.fst ψ pMap
  let π₀ : 𝒞₀ ⟶ projectiveLine R_a := pullback.snd ψ pMap
  let p₀ : 𝒞₀ ⟶ Spec (.of R_a) := π₀ ≫ pP1
  have hπ₀_fin : IsFinite π₀ := inferInstance
  have hpP1_prop : IsProper pP1 := by
    dsimp only [pP1]
    rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec]
    infer_instance
  have hp₀_prop : IsProper p₀ := inferInstance
  -- Define the infinity section `σ₀ : Spec R_a ⟶ 𝒞₀`.
  let baseToK : Spec (.of R_a) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K R_a))
  have hσ_cond : (baseToK ≫ x₀) ≫ ψ = projectiveLine.infinitySection R_a ≫ pMap := by
    rw [Category.assoc, hx₀_ψ]
    exact (infinitySection_comp_pencilMap K g hg1).symm
  let σ₀ : Spec (.of R_a) ⟶ 𝒞₀ :=
    pullback.lift (baseToK ≫ x₀) (projectiveLine.infinitySection R_a) hσ_cond
  have hσ₀_f : σ₀ ≫ f₀ = baseToK ≫ x₀ := pullback.lift_fst _ _ _
  have hσ₀_π : σ₀ ≫ π₀ = projectiveLine.infinitySection R_a := pullback.lift_snd _ _ _
  have hσ₀_p : σ₀ ≫ p₀ = 𝟙 (Spec (.of R_a)) := by
    dsimp only [p₀, pP1]
    rw [← Category.assoc, hσ₀_π, projectiveLine.infinitySection_over]
  -- Step 3: Open cover `U_𝒞₀ ⊔ V_𝒞₀ = ⊤` on `𝒞₀`.
  let D_last : (projSpace K g).Opens :=
    Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X (Fin.last g))
  let U_𝒞₀ : 𝒞₀.Opens := f₀ ⁻¹ᵁ (ψ ⁻¹ᵁ D_last)
  let V_𝒞₀ : 𝒞₀.Opens := π₀ ⁻¹ᵁ (pMap ⁻¹ᵁ U₀)
  have hU_𝒞₀_eq : U_𝒞₀ = π₀ ⁻¹ᵁ (pMap ⁻¹ᵁ D_last) := by
    dsimp only [U_𝒞₀]
    rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]
  let π_last : (U_𝒞₀ : Scheme.{u}) ⟶ (pMap ⁻¹ᵁ D_last : Scheme.{u}) :=
    (𝒞₀.isoOfEq hU_𝒞₀_eq).hom ≫ (π₀ ∣_ (pMap ⁻¹ᵁ D_last))
  have hπ_last_ι : π_last ≫ (pMap ⁻¹ᵁ D_last).ι = U_𝒞₀.ι ≫ π₀ := by
    dsimp only [π_last]
    rw [Category.assoc, morphismRestrict_ι, Scheme.isoOfEq_hom_ι_assoc]
  have hpb_last :
      IsPullback (f₀ ∣_ (ψ ⁻¹ᵁ D_last)) π_last (ψ ∣_ D_last) (pMap ∣_ D_last) := by
    have houter : IsPullback (f₀ ∣_ (ψ ⁻¹ᵁ D_last)) (π_last ≫ (pMap ⁻¹ᵁ D_last).ι)
        ((ψ ∣_ D_last) ≫ D_last.ι) pMap := by
      rw [hπ_last_ι, morphismRestrict_ι]
      exact (isPullback_morphismRestrict f₀ (ψ ⁻¹ᵁ D_last)).paste_vert
        (IsPullback.of_hasPullback ψ pMap)
    exact houter.of_bot (by
      rw [← cancel_mono D_last.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
        morphismRestrict_ι, ← Category.assoc, morphismRestrict_ι, ← Category.assoc,
        hπ_last_ι, Category.assoc, Category.assoc, pullback.condition])
      (isPullback_morphismRestrict pMap D_last)
  have hU_𝒞₀_iso : IsIso (f₀ ∣_ (ψ ⁻¹ᵁ D_last)) := by
    have h1 : IsIso (pMap ∣_ D_last) := isIso_morphismRestrict_pencilMap_last K g hg1
    exact MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms Scheme)
      hpb_last.flip h1
  have hU_𝒞₀_openImm : IsOpenImmersion (U_𝒞₀.ι ≫ f₀) := by
    rw [← morphismRestrict_ι]
    infer_instance
  -- `π₀ ∣_ (pMap ⁻¹ᵁ U₀)` is étale as the base change of `ψ ∣_ U₀`.
  have hV_𝒞₀_eq : V_𝒞₀ = f₀ ⁻¹ᵁ (ψ ⁻¹ᵁ U₀) := by
    dsimp only [V_𝒞₀]
    rw [← Scheme.Hom.comp_preimage, ← pullback.condition, Scheme.Hom.comp_preimage]
  let f_U0 : (V_𝒞₀ : Scheme.{u}) ⟶ (ψ ⁻¹ᵁ U₀ : Scheme.{u}) :=
    (𝒞₀.isoOfEq hV_𝒞₀_eq).hom ≫ (f₀ ∣_ (ψ ⁻¹ᵁ U₀))
  have hf_U0_ι : f_U0 ≫ (ψ ⁻¹ᵁ U₀).ι = V_𝒞₀.ι ≫ f₀ := by
    dsimp only [f_U0]
    rw [Category.assoc, morphismRestrict_ι, Scheme.isoOfEq_hom_ι_assoc]
  have hpb_U0 :
      IsPullback f_U0 (π₀ ∣_ (pMap ⁻¹ᵁ U₀)) (ψ ∣_ U₀) (pMap ∣_ U₀) := by
    have houter : IsPullback f_U0 ((π₀ ∣_ (pMap ⁻¹ᵁ U₀)) ≫ (pMap ⁻¹ᵁ U₀).ι)
        ((ψ ∣_ U₀) ≫ U₀.ι) pMap := by
      rw [morphismRestrict_ι, morphismRestrict_ι]
      refine ((isPullback_morphismRestrict f₀ (ψ ⁻¹ᵁ U₀)).paste_vert
        (IsPullback.of_hasPullback ψ pMap)).of_iso (𝒞₀.isoOfEq hV_𝒞₀_eq).symm
        (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
      · dsimp only [f_U0]; simp
      · simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
        exact (𝒞₀.isoOfEq_inv_ι_assoc hV_𝒞₀_eq π₀).symm
    exact houter.of_bot (by
      rw [← cancel_mono U₀.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc f_U0,
        hf_U0_ι, Category.assoc, pullback.condition, Category.assoc, morphismRestrict_ι,
        ← Category.assoc (π₀ ∣_ _), morphismRestrict_ι, Category.assoc])
      (isPullback_morphismRestrict pMap U₀)
  have hV_𝒞₀_etale : Etale (π₀ ∣_ (pMap ⁻¹ᵁ U₀)) :=
    MorphismProperty.of_isPullback hpb_U0 hψ_etale_U0
  have hV_𝒞₀_smooth : Smooth (V_𝒞₀.ι ≫ p₀) := by
    have hfac : V_𝒞₀.ι ≫ p₀ = (π₀ ∣_ (pMap ⁻¹ᵁ U₀)) ≫ (pMap ⁻¹ᵁ U₀).ι ≫ pP1 := by
      dsimp only [p₀]
      rw [← Category.assoc, ← morphismRestrict_ι π₀ (pMap ⁻¹ᵁ U₀), Category.assoc]
    rw [hfac]
    have : Smooth pP1 := SmoothOfRelativeDimension.smooth 1 pP1
    infer_instance
  have hV_le_sm : V_𝒞₀ ≤ p₀.smoothLocus := by
    intro z hz
    have hmem : (⟨z, hz⟩ : V_𝒞₀) ∈ (V_𝒞₀.ι ≫ p₀).smoothLocus := by
      rw [Scheme.Hom.smoothLocus_eq_top]; trivial
    rwa [← Scheme.Hom.preimage_smoothLocus_eq] at hmem
  have hσ₀_V : Set.range σ₀ ⊆ (V_𝒞₀ : Set 𝒞₀) := by
    rintro _ ⟨r, rfl⟩
    change pMap (π₀ (σ₀ r)) ∈ U₀
    have h1 : pMap (π₀ (σ₀ r)) = ((σ₀ ≫ π₀) ≫ pMap) r := rfl
    rw [h1, hσ₀_π, infinitySection_comp_pencilMap K g hg1, Scheme.Hom.comp_apply]
    have hr : baseToK r = pt := Subsingleton.elim _ _
    rw [hr]
    exact hpt0_U0
  -- `U_𝒞₀ ⊔ V_𝒞₀ = ⊤` since `(D₊(s₀))ᶜ = range (infinitySection R_a)` maps to `coordPointZero`.
  have hUV_top : U_𝒞₀ ⊔ V_𝒞₀ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    by_cases h0 : π₀ z ∈ Set.range (projectiveLine.polynomialChartι R_a 0)
    · left
      rw [hU_𝒞₀_eq]
      change π₀ z ∈ pMap ⁻¹ᵁ D_last
      have hpre := pencilMap_preimage_basicOpen_last K g hg1
      change pMap ⁻¹ᵁ D_last = Proj.basicOpen _ (projectiveLine.coord R_a 0) at hpre
      rw [hpre, ← projectiveLine.opensRange_polynomialChartι R_a 0]
      exact h0
    · right
      have hinf : π₀ z ∈ Set.range (projectiveLine.infinitySection R_a) := by
        rw [projectiveLine.range_infinitySection R_a]
        exact h0
      obtain ⟨r, hr⟩ := hinf
      change pMap (π₀ z) ∈ U₀
      rw [← hr, ← Scheme.Hom.comp_apply, infinitySection_comp_pencilMap K g hg1,
        Scheme.Hom.comp_apply, Subsingleton.elim (baseToK r) pt]
      exact hpt0_U0
  -- Step 4: Smoothness of `p₀` along the origin fiber `Y_curve`.
  let ev_a0 : R_a →+* K := MvPolynomial.eval (fun _ : Fin (g - 1) ↦ (0 : K))
  let a0 : Spec (.of K) ⟶ Spec (.of R_a) := Spec.map (CommRingCat.ofHom ev_a0)
  let pt_a0 : Spec (.of R_a) := a0 pt
  have ha0_base : a0 ≫ baseToK = 𝟙 (Spec (.of K)) := by
    dsimp only [a0, baseToK]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hid : ev_a0.comp (algebraMap K R_a) = RingHom.id K := by
      ext c; exact MvPolynomial.eval_C c
    rw [hid, CommRingCat.ofHom_id, Spec.map_id]
  have hjc_cond : j_curve ≫ ψ = (π_curve ≫ pencilOriginIncl K g) ≫ pMap := by
    rw [Category.assoc, pencilOriginIncl_comp_pencilMap K g hg1]
    exact hpb_curve.w
  let j_c : Y_curve ⟶ 𝒞₀ :=
    pullback.lift j_curve (π_curve ≫ pencilOriginIncl K g) hjc_cond
  have hjc_f : j_c ≫ f₀ = j_curve := pullback.lift_fst _ _ _
  have hjc_π : j_c ≫ π₀ = π_curve ≫ pencilOriginIncl K g := pullback.lift_snd _ _ _
  have hπc_over : π_curve ≫ (projectiveLine K ↘ Spec (.of K)) = Y_curve ↘ Spec (.of K) := by
    have hcoord_over : coordLineIncl K g hg1 ≫ (projSpace K g ↘ Spec (.of K)) =
        projectiveLine K ↘ Spec (.of K) := by
      rw [← pencilOriginIncl_comp_pencilMap K g hg1, Category.assoc,
        pencilMap_over K g hg1, ← Category.assoc, (isPullback_pencilOriginIncl K g).w,
        Category.assoc, ha0_base, Category.comp_id]
    rw [← hcoord_over, ← Category.assoc, ← hpb_curve.w, Category.assoc, comp_over, comp_over]
  have hpb_jc_top : IsPullback j_c π_curve π₀ (pencilOriginIncl K g) := by
    have houter : IsPullback π_curve (j_c ≫ f₀) (pencilOriginIncl K g ≫ pMap) ψ := by
      rw [hjc_f, pencilOriginIncl_comp_pencilMap K g hg1]
      exact hpb_curve.flip
    exact (houter.of_bot hjc_π.symm (IsPullback.of_hasPullback ψ pMap).flip).flip
  have hpb_jc : IsPullback j_c (Y_curve ↘ Spec (.of K)) p₀ a0 := by
    rw [← hπc_over]
    exact hpb_jc_top.paste_vert (isPullback_pencilOriginIncl K g)
  have hjc_closed_sm : ∀ y ∈ closedPoints Y_curve, j_c y ∈ p₀.smoothLocus := by
    intro y hy_cl
    have hz_uv : j_c y ∈ U_𝒞₀ ⊔ V_𝒞₀ := by rw [hUV_top]; trivial
    rcases hz_uv with hz_U | hz_V
    · exact mem_smoothLocus_of_miracleFlatness hg p₀ f₀ U_𝒞₀ j_c j_curve hjc_f hjc_sm
        hdim hpb_jc hy_cl hz_U
    · exact hV_le_sm hz_V
  have hjc_all_sm : ∀ y : Y_curve, j_c y ∈ p₀.smoothLocus := by
    have : Smooth (Y_curve ↘ Spec (.of K)) :=
      SmoothOfRelativeDimension.smooth 1 (Y_curve ↘ Spec (.of K))
    have : JacobsonSpace Y_curve := LocallyOfFiniteType.jacobsonSpace (Y_curve ↘ Spec (.of K))
    by_contra hnot
    push Not at hnot
    let Z : Set Y_curve := (j_c ⁻¹ᵁ p₀.smoothLocus : Set Y_curve)ᶜ
    have hZ_cl : IsClosed Z := (j_c ⁻¹ᵁ p₀.smoothLocus).isOpen.isClosed_compl
    have hZ_ne : Z.Nonempty := hnot
    obtain ⟨y, hyZ, hy_cl⟩ := nonempty_inter_closedPoints hZ_ne hZ_cl.isLocallyClosed
    exact hyZ (hjc_closed_sm y hy_cl)
  have hpta0_notMem : pt_a0 ∉ p₀ '' (p₀.smoothLocus : Set 𝒞₀)ᶜ := by
    rintro ⟨z, hz_not, hpz⟩
    have hz_range : z ∈ Set.range j_c := by
      have hrange : Set.range j_c = p₀ ⁻¹' Set.range a0 := by
        let e := hpb_jc.isoPullback
        have he_fst : e.hom ≫ pullback.fst p₀ a0 = j_c := hpb_jc.isoPullback_hom_fst
        have he_surj : Set.range e.hom = Set.univ := (Scheme.homeoOfIso e).surjective.range_eq
        rw [← he_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
          he_surj, Set.image_univ, Scheme.Pullback.range_fst]
      rw [hrange]
      exact ⟨pt, hpz.symm⟩
    obtain ⟨y, rfl⟩ := hz_range
    exact hz_not (hjc_all_sm y)
  -- Step 5: Restrict to the nonempty smooth open base `B_open ⊆ Spec R_a`.
  let B_open : (Spec (.of R_a)).Opens :=
    ⟨(p₀ '' (p₀.smoothLocus : Set 𝒞₀)ᶜ)ᶜ,
      (p₀.isClosedMap _ p₀.smoothLocus.isOpen.isClosed_compl).isOpen_compl⟩
  have hB_ne : Nonempty B_open := ⟨⟨pt_a0, hpta0_notMem⟩⟩
  have hB_le : p₀ ⁻¹ᵁ B_open ≤ p₀.smoothLocus := fun z hz ↦ by
    by_contra hnot
    exact hz ⟨z, hnot, rfl⟩
  exact restrict_pencil_to_smoothBase hg1 x₀ ψ f₀ π₀ pullback.condition σ₀ hσ₀_f hσ₀_p
    U_𝒞₀ V_𝒞₀ U₀ hU_𝒞₀_eq rfl hUV_top hσ₀_V B_open hB_le

end PencilSmoothnessMain

end TauCeti.AlgebraicGeometry.AbelianVariety
