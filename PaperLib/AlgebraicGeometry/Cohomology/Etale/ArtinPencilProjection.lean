/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.CurvePencil
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ArtinBertiniSlice

import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.MiracleFlatness

/-!
# Quadric Pencil Projections for Artin Elementary Fibrations

This module constructs the characteristic-free quadric pencil projection engine underlying Artin's
elementary fibration theorem (SGA 4, Exposé XI, Proposition 3.3) in dimension `d ≥ 2`:

1. **Constant relative dimension and unified Miracle Flatness**: proves constant relative dimension
   on connected smooth schemes (`smoothOfRelativeDimension_of_smooth_of_connected`) and a unified
   Miracle Flatness criterion along the origin fiber covering both curve (`r = 1`) and boundary
   (`r = 0`) fibers.
2. **Finite quadric projections and pencil family** (`QuadricPencilFamily`,
   `exists_quadricPencilFamily`): builds the finite morphism `ψ : X ⟶ ℙᵈ` and the smooth curve
   family `p₀ : 𝒞₀ ⟶ Spec R_a` over an open `B_good ∋ (a = 0)` with integral total space, smooth
   relative-dimension-1 fibers, affine complement of the finite étale infinity divisor, and finite
   étale boundary divisor `𝒵₀`.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace MvPolynomial HomogeneousLocalization
open AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

/-! ### 1. Constant Relative Dimension -/

section PencilHelpers

/-- A smooth morphism from a connected scheme whose nonempty base change along some morphism has
pure relative dimension `n` is smooth of relative dimension `n`. -/
lemma smoothOfRelativeDimension_of_smooth_of_connected {n : ℕ} {X Y T : Scheme.{u}}
    [ConnectedSpace X] (f : X ⟶ Y) [Smooth f] {F : Scheme.{u}} [Nonempty F]
    {iF : F ⟶ X} {fF : F ⟶ T} {g : T ⟶ Y}
    (hpb : IsPullback iF fF f g) [PureRelativeDimension n fF] :
    SmoothOfRelativeDimension n f := by
  have hchart (x : X) : ∃ (m : ℕ) (W : X.Opens), x ∈ W ∧ PureRelativeDimension m (W.ι ≫ f) := by
    obtain ⟨U, hU, V, hV, hx, e, hsm⟩ := Smooth.exists_isStandardSmooth f x
    obtain ⟨m, hm⟩ : ∃ m, (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension m := by
      let _ := (f.appLE U V e).hom.toAlgebra
      obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := hsm; exact ⟨P.dimension, _, _, _, ‹_›, P, rfl⟩
    have : SmoothOfRelativeDimension m (Spec.map (f.appLE U V e)) := by
      rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension m)]
      exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ hm
    have : PureRelativeDimension m (Spec.map (f.appLE U V e) ≫ hU.fromSpec) :=
      (pureRelativeDimension_comp_iff_of_injective _ _ hU.fromSpec.isEmbedding.injective).mpr
        inferInstance
    have hfac := IsAffineOpen.SpecMap_appLE_fromSpec f hU hV e
    rw [← hV.isoSpec_inv_ι, Category.assoc] at hfac
    exact ⟨m, V, hx, by
      rw [show V.ι ≫ f = hV.isoSpec.hom ≫ (Spec.map (f.appLE U V e) ≫ hU.fromSpec) by
        rw [hfac, Iso.hom_inv_id_assoc]]
      exact MorphismProperty.RespectsIso.precomp (P := @PureRelativeDimension m)
        hV.isoSpec.hom _ inferInstance⟩
  let On : Set X := {x | ∃ W : X.Opens, x ∈ W ∧ PureRelativeDimension n (W.ι ≫ f)}
  let One : Set X :=
    {x | ∃ (m : ℕ) (W : X.Opens), m ≠ n ∧ x ∈ W ∧ PureRelativeDimension m (W.ι ≫ f)}
  have hOn_open : IsOpen On := isOpen_iff_mem_nhds.mpr fun _ ⟨W, hxW, hp⟩ ↦
    Filter.mem_of_superset (W.isOpen.mem_nhds hxW) fun _ hy ↦ ⟨W, hy, hp⟩
  have hOne_open : IsOpen One := isOpen_iff_mem_nhds.mpr fun _ ⟨m, W, hne, hxW, hp⟩ ↦
    Filter.mem_of_superset (W.isOpen.mem_nhds hxW) fun _ hy ↦ ⟨m, W, hne, hy, hp⟩
  have hdisj : Disjoint On One := Set.disjoint_left.mpr fun x ⟨W1, hx1, _⟩ ⟨m, W2, hne, hx2, _⟩ ↦ by
    have : Nonempty ((W1 ⊓ W2 : X.Opens) : Scheme.{u}) := ⟨⟨x, hx1, hx2⟩⟩
    have : PureRelativeDimension n ((W1 ⊓ W2).ι ≫ f) := by
      rw [← X.homOfLE_ι (inf_le_left : W1 ⊓ W2 ≤ W1), Category.assoc]; infer_instance
    have : PureRelativeDimension m ((W1 ⊓ W2).ι ≫ f) := by
      rw [← X.homOfLE_ι (inf_le_right : W1 ⊓ W2 ≤ W2), Category.assoc]; infer_instance
    exact hne (PureRelativeDimension.unique (d := m) (e := n) ((W1 ⊓ W2).ι ≫ f))
  have hcov : On ∪ One = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨m, W, hxW, hp⟩ := hchart x
    exact if hmn : m = n then Or.inl ⟨W, hxW, hmn ▸ hp⟩ else Or.inr ⟨m, W, hmn, hxW, hp⟩
  have hOn_ne : On.Nonempty := by
    let y0 : F := Classical.arbitrary F; obtain ⟨m, W, hxW, hp⟩ := hchart (iF y0)
    have : LocallyOfFiniteType fF := MorphismProperty.of_isPullback hpb inferInstance
    have : PureRelativeDimension m ((iF ⁻¹ᵁ W).ι ≫ fF) :=
      PureRelativeDimension.of_isPullback ((isPullback_morphismRestrict iF W).paste_vert hpb)
    have : Nonempty ((iF ⁻¹ᵁ W : F.Opens) : Scheme.{u}) := ⟨⟨y0, hxW⟩⟩
    exact ⟨iF y0, W, hxW, (PureRelativeDimension.unique (d := m) (e := n) ((iF ⁻¹ᵁ W).ι ≫ fF)) ▸ hp⟩
  have hOne_empty : One = ∅ := by
    by_contra hne
    obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_univ On One hOn_open hOne_open
      (fun x _ ↦ hcov ▸ Set.mem_univ x) (by simpa using hOn_ne)
      (by simpa using Set.nonempty_iff_ne_empty.mpr hne)
    exact Set.disjoint_left.mp hdisj hz1 hz2
  choose W hxW hWp using fun x : X ↦ (hcov ▸ Set.mem_univ x : x ∈ On ∪ One).elim id fun h ↦
    absurd (hOne_empty ▸ h) (Set.notMem_empty _)
  have : PureRelativeDimension n f :=
    (pureRelativeDimension_iff_of_openCover f
      (X.openCoverOfIsOpenCover W (eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxW x⟩))).mpr hWp
  exact (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension
    f).mpr ⟨inferInstance, inferInstance⟩

private lemma range_fst_of_isPullback {P X Y S : Scheme.{u}} {i : P ⟶ X} {g : P ⟶ Y}
    {f : X ⟶ S} {h : Y ⟶ S} (hpb : IsPullback i g f h) :
    Set.range i = f ⁻¹' Set.range h := by
  let e := hpb.isoPullback
  have he_surj : Set.range e.hom = Set.univ := (Scheme.homeoOfIso e).surjective.range_eq
  rw [← hpb.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    he_surj, Set.image_univ, Scheme.Pullback.range_fst]

end PencilHelpers

/-! ### 2. Unified Miracle Flatness Along the Origin Fiber -/

section UnifiedMiracleFlatness

private noncomputable def residueFieldEquivOfSurjective {R K : Type u} [CommRing R] [Field K]
    [Algebra R K] (hsurj : Function.Surjective (algebraMap R K))
    (p : Ideal R) [p.IsPrime] (hp : p = RingHom.ker (algebraMap R K)) :
    p.ResidueField ≃ₐ[R] K := by
  let Rp := Localization.AtPrime p
  let φ_Rp : Rp →+* K := IsLocalization.lift fun s : p.primeCompl ↦
    isUnit_iff_ne_zero.mpr fun h0 ↦ s.2 (by
      have hm : s.1 ∈ RingHom.ker (algebraMap R K) := h0; rwa [← hp] at hm)
  have hle : IsLocalRing.maximalIdeal Rp ≤ RingHom.ker φ_Rp := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p Rp, Ideal.map_le_iff_le_comap]
    intro r hr; rw [Ideal.mem_comap, RingHom.mem_ker, IsLocalization.lift_eq]
    rw [hp] at hr; exact RingHom.mem_ker.mp hr
  have : IsLocalHom φ_Rp := ⟨fun a ha ↦ by
    by_contra hnot
    exact ha.ne_zero (RingHom.mem_ker.mp (hle ((IsLocalRing.mem_maximalIdeal a).mpr hnot)))⟩
  let φ_res : p.ResidueField →+* K := IsLocalRing.ResidueField.lift φ_Rp
  have hcomm (r : R) : φ_res (algebraMap R p.ResidueField r) = algebraMap R K r := by
    rw [IsScalarTower.algebraMap_apply R Rp p.ResidueField, IsLocalRing.ResidueField.algebraMap_eq]
    exact (IsLocalRing.ResidueField.lift_residue_apply φ_Rp _).trans (IsLocalization.lift_eq _ r)
  exact AlgEquiv.ofBijective ⟨φ_res, hcomm⟩ ⟨φ_res.injective, fun c ↦ by
    obtain ⟨r, rfl⟩ := hsurj c; exact ⟨algebraMap R p.ResidueField r, hcomm r⟩⟩

private noncomputable def stalkEquivLocAtPrime {Z : Scheme.{u}} {W : Z.Opens}
    (hW : IsAffineOpen W) {z : Z} (hz : z ∈ W) :
    Localization.AtPrime (hW.primeIdealOf ⟨z, hz⟩).asIdeal ≃+* Z.presheaf.stalk z :=
  have h1 := ((IsOpenImmersion.iff_isIso_stalkMap (f := W.ι)).mp inferInstance).2 ⟨z, hz⟩
  have h2 := ((IsOpenImmersion.iff_isIso_stalkMap (f := hW.isoSpec.hom)).mp inferInstance).2 ⟨z, hz⟩
  ((@asIso _ _ _ _ (W.ι.stalkMap ⟨z, hz⟩) h1) ≪≫
    (@asIso _ _ _ _ (hW.isoSpec.hom.stalkMap ⟨z, hz⟩) h2).symm ≪≫
    (Spec.stalkIso Γ(Z, W) (hW.primeIdealOf ⟨z, hz⟩))).symm.commRingCatIsoToRingEquiv

private theorem mem_smoothLocus_origin_fiber {K : Type u} [Field K] {d r : ℕ}
    {M F₀ W_tot : Scheme.{u}} [F₀.Over (Spec (.of K))]
    [SmoothOfRelativeDimension r (F₀ ↘ Spec (.of K))]
    (p_W : W_tot ⟶ Spec (.of (pencilBaseRing K d))) [LocallyOfFinitePresentation p_W]
    (f_W : W_tot ⟶ M) (U_W : W_tot.Opens) [IsOpenImmersion (U_W.ι ≫ f_W)]
    (j_F : F₀ ⟶ W_tot) (j_FM : F₀ ⟶ M) (hjF_f : j_F ≫ f_W = j_FM)
    (hpb_F : IsPullback j_F (F₀ ↘ Spec (.of K)) p_W
      (Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ : Fin (d - 1) ↦ (0 : K))))))
    {y : F₀} (hy_cl : y ∈ closedPoints F₀) (hz_U : j_F y ∈ U_W)
    (hreg_M : IsRegularLocalRing (M.presheaf.stalk (j_FM y)))
    (hdim_M : ringKrullDim (M.presheaf.stalk (j_FM y)) = ((d - 1 + r : ℕ) : WithBot ℕ∞)) :
    j_F y ∈ p_W.smoothLocus := by
  let R_a := pencilBaseRing K d; let pt : Spec (.of K) := IsLocalRing.closedPoint K
  let ev_a0 : R_a →+* K := MvPolynomial.eval (fun _ : Fin (d - 1) ↦ (0 : K))
  let a0 : Spec (.of K) ⟶ Spec (.of R_a) := Spec.map (CommRingCat.ofHom ev_a0)
  let baseToK : Spec (.of R_a) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K R_a))
  let pt_a0 : Spec (.of R_a) := a0 pt; let z : W_tot := j_F y
  have ha0_base : a0 ≫ baseToK = 𝟙 (Spec (.of K)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, show ev_a0.comp (algebraMap K R_a) = RingHom.id K
      from RingHom.ext fun c ↦ MvPolynomial.eval_C c, CommRingCat.ofHom_id, Spec.map_id]
  obtain ⟨W, hW_aff, hzW, _⟩ := exists_isAffineOpen_mem_and_subset hz_U
  let S := Γ(W_tot, W); let _ : Algebra R_a K := ev_a0.toAlgebra
  let _ : Algebra R_a S := ((Scheme.ΓSpecIso (.of R_a)).inv ≫ p_W.appLE ⊤ W le_top).hom.toAlgebra
  have hsurj_eva0 : Function.Surjective (algebraMap R_a K) := fun c ↦ ⟨C c, MvPolynomial.eval_C c⟩
  rw [Scheme.Hom.mem_smoothLocus_iff_isSmoothAt p_W (U := ⟨W, hW_aff⟩) hzW]
  let q : PrimeSpectrum S := hW_aff.primeIdealOf ⟨z, hzW⟩; let p_a0 : Ideal R_a := RingHom.ker ev_a0
  have hp_a0_prime : p_a0.IsPrime := (RingHom.ker_isMaximal_of_surjective ev_a0 hsurj_eva0).isPrime
  have hpW_spec : hW_aff.isoSpec.inv ≫ W.ι ≫ p_W =
      Spec.map (CommRingCat.ofHom (algebraMap R_a S)) := by
    rw [← Category.assoc, hW_aff.isoSpec_inv_ι, hW_aff.fromSpec_comp_eq_SpecMap p_W]; rfl
  have hpt_eq : pt = ⟨⊥, Ideal.isPrime_bot⟩ := Subsingleton.elim _ _
  have hq_lies : q.asIdeal.LiesOver p_a0 := ⟨by
    have hspec_q : Spec.map (CommRingCat.ofHom (algebraMap R_a S)) q = pt_a0 := by
      rw [← hpW_spec]; change p_W (W.ι (hW_aff.isoSpec.inv q)) = pt_a0
      rw [show hW_aff.isoSpec.inv q = ⟨z, hzW⟩ by
        change (hW_aff.isoSpec.hom ≫ hW_aff.isoSpec.inv) ⟨z, hzW⟩ = _; rw [Iso.hom_inv_id]; rfl]
      change (j_F ≫ p_W) y = a0 pt
      rw [hpb_F.w, Scheme.Hom.comp_apply, Subsingleton.elim ((F₀ ↘ Spec (.of K)) y) pt]
    have hcom := congrArg PrimeSpectrum.asIdeal hspec_q
    change (PrimeSpectrum.comap (algebraMap R_a S) q).asIdeal =
      (PrimeSpectrum.comap ev_a0 pt).asIdeal at hcom
    rw [hpt_eq] at hcom
    simpa [p_a0, PrimeSpectrum.comap_asIdeal, RingHom.ker_eq_comap_bot] using hcom.symm⟩
  have hfp_S : Algebra.FinitePresentation R_a S := by
    have hfp_p : LocallyOfFinitePresentation (hW_aff.isoSpec.inv ≫ W.ι ≫ p_W) := inferInstance
    rw [hpW_spec, HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)] at hfp_p
    exact (RingHom.finitePresentation_algebraMap (A := R_a) (B := S)).mp hfp_p
  let W0 : F₀.Opens := j_F ⁻¹ᵁ W
  have haff_jF : IsAffineHom j_F := MorphismProperty.of_isPullback hpb_F.flip inferInstance
  have hW0_aff : IsAffineOpen W0 := hW_aff.preimage j_F
  let T := Γ(F₀, W0); let jW_spec := hW0_aff.isoSpec.inv ≫ (j_F ∣_ W) ≫ hW_aff.isoSpec.hom
  let pW_spec := hW0_aff.isoSpec.inv ≫ W0.ι ≫ (F₀ ↘ Spec (.of K))
  let _ : Algebra S T := (Scheme.Spec.preimage jW_spec).unop.hom.toAlgebra
  let _ : Algebra K T := (Scheme.Spec.preimage pW_spec).unop.hom.toAlgebra
  have hjW_spec_eq : jW_spec = Spec.map (CommRingCat.ofHom (algebraMap S T)) :=
    (Scheme.Spec.map_preimage jW_spec).symm
  have hpW_spec_eq : pW_spec = Spec.map (CommRingCat.ofHom (algebraMap K T)) :=
    (Scheme.Spec.map_preimage pW_spec).symm
  have hpb_W_spec : IsPullback (Spec.map (CommRingCat.ofHom (algebraMap S T)))
      (Spec.map (CommRingCat.ofHom (algebraMap K T)))
      (Spec.map (CommRingCat.ofHom (algebraMap R_a S)))
      (Spec.map (CommRingCat.ofHom (algebraMap R_a K))) := by
    rw [← hjW_spec_eq, ← hpW_spec_eq, ← hpW_spec]
    exact ((isPullback_morphismRestrict j_F W).paste_vert hpb_F).of_iso hW0_aff.isoSpec
      hW_aff.isoSpec (Iso.refl _) (Iso.refl _) (by simp [jW_spec]) (by simp [pW_spec, W0])
      (by simp) (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
  obtain ⟨e_tens, he_K, he_S⟩ := affinePullbackTensorEquiv hpb_W_spec
  let Rp := Localization.AtPrime p_a0; let Sq := Localization.AtPrime q.asIdeal
  let _ := Localization.AtPrime.algebraOfLiesOver p_a0 q.asIdeal
  let e_resK : p_a0.ResidueField ≃ₐ[R_a] K := residueFieldEquivOfSurjective hsurj_eva0 p_a0 rfl
  have hsm_T : Algebra.Smooth K T := by
    have : Smooth (F₀ ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth r _
    have hsm_pW : Smooth pW_spec := inferInstance
    rw [hpW_spec_eq, HasRingHomProperty.Spec_iff (P := @Smooth)] at hsm_pW
    exact (RingHom.smooth_algebraMap (R := K) (S := T)).mp hsm_pW
  have hfs_fib : Algebra.FormallySmooth p_a0.ResidueField (p_a0.Fiber S) := by
    let e_base : p_a0.ResidueField ⊗[R_a] S ≃+* T :=
      (Algebra.TensorProduct.congr e_resK (.refl (R := R_a))).toRingEquiv.trans e_tens
    let _ : Algebra p_a0.ResidueField T := ((algebraMap K T).comp e_resK.toRingHom).toAlgebra
    have : Algebra.FormallySmooth p_a0.ResidueField T := RingHom.formallySmooth_algebraMap.mp
      (RingHom.FormallySmooth.comp (RingHom.FormallySmooth.of_bijective e_resK.bijective)
        (RingHom.formallySmooth_algebraMap.mpr inferInstance))
    exact Algebra.FormallySmooth.of_equiv (AlgEquiv.ofRingEquiv (f := e_base) fun x ↦ by
      change e_tens (e_resK x ⊗ₜ[R_a] 1) = algebraMap K T (e_resK x); exact he_K (e_resK x)).symm
  have hSpecRa_sm : Smooth baseToK := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr inferInstance
  have hRp_iso : (Spec (.of R_a)).presheaf.stalk pt_a0 ≃+* Rp := by
    have : pt_a0.asIdeal.IsPrime := pt_a0.isPrime
    have hpa_eq : pt_a0.asIdeal = p_a0 := by
      change (PrimeSpectrum.comap ev_a0 pt).asIdeal = RingHom.ker ev_a0
      rw [hpt_eq, PrimeSpectrum.comap_asIdeal, RingHom.ker_eq_comap_bot]
    have hsub : pt_a0.asIdeal.primeCompl.map (RingEquiv.refl R_a).toMonoidHom =
        p_a0.primeCompl := by
      ext s; simp [hpa_eq]
    exact (Spec.stalkIso (.of R_a) pt_a0).commRingCatIsoToRingEquiv.trans
      (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime pt_a0.asIdeal) Rp
        (RingEquiv.refl R_a) hsub)
  have hRp_reg : IsRegularLocalRing Rp :=
    have := isRegularLocalRing_stalk_of_smooth baseToK pt_a0
    _root_.IsRegularLocalRing.of_ringEquiv hRp_iso
  have hdim_Rp : ringKrullDim Rp = ((d - 1 : ℕ) : WithBot ℕ∞) := by
    have hcl_pta0 : IsClosed ({pt_a0} : Set (Spec (.of R_a))) := by
      have : IsClosedImmersion a0 := isClosedImmersion_of_comp_eq_id baseToK a0 ha0_base
      have hr : Set.range a0 = {pt_a0} := by
        ext w; exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ congrArg a0 (Subsingleton.elim v pt), fun h ↦ ⟨pt, h.symm⟩⟩
      rw [← hr]; exact this.isClosedEmbedding.isClosed_range
    have hdim_Ra : topologicalKrullDim (Spec (.of R_a)) = ((d - 1 : ℕ) : WithBot ℕ∞) := by
      change topologicalKrullDim (PrimeSpectrum R_a) = _
      rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
        MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
        ringKrullDim_eq_zero_of_isField (Field.toIsField K), zero_add]
      simp [Nat.card_eq_fintype_card]
    rw [← ringKrullDim_eq_of_ringEquiv hRp_iso,
      TauCeti.AlgebraicGeometry.ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed
        baseToK hcl_pta0, hdim_Ra]
  have hW_stalk_M : W_tot.presheaf.stalk z ≃+* M.presheaf.stalk (j_FM y) := by
    have hfz : (U_W.ι ≫ f_W) ⟨z, hz_U⟩ = j_FM y := by change (j_F ≫ f_W) y = _; rw [hjF_f]
    have h1 := ((IsOpenImmersion.iff_isIso_stalkMap (f := U_W.ι)).mp inferInstance).2 ⟨z, hz_U⟩
    have h2 := ((IsOpenImmersion.iff_isIso_stalkMap (f := U_W.ι ≫ f_W)).mp inferInstance).2
      ⟨z, hz_U⟩
    exact ((@asIso _ _ _ _ (U_W.ι.stalkMap ⟨z, hz_U⟩) h1) ≪≫
      (@asIso _ _ _ _ ((U_W.ι ≫ f_W).stalkMap ⟨z, hz_U⟩) h2).symm ≪≫
      eqToIso (congrArg M.presheaf.stalk hfz)).commRingCatIsoToRingEquiv
  let eSqM : Sq ≃+* M.presheaf.stalk (j_FM y) := (stalkEquivLocAtPrime hW_aff hzW).trans hW_stalk_M
  have hSq_reg : IsRegularLocalRing Sq := _root_.IsRegularLocalRing.of_ringEquiv eSqM.symm
  have hSq_cm : Module.IsCohenMacaulay Sq Sq := TauCeti.IsRegularLocalRing.isCohenMacaulay
  let q0 : PrimeSpectrum T := hW0_aff.primeIdealOf ⟨y, hzW⟩
  have hsurj_ST : Function.Surjective (algebraMap S T) := fun t ↦ by
    obtain ⟨u, rfl⟩ := e_tens.surjective t
    have hsurj_incl : Function.Surjective
        (Algebra.TensorProduct.includeRight (R := R_a) (A := K) (B := S)) := fun v ↦ by
      induction v using TensorProduct.inductionOn with
      | tmul c s =>
        obtain ⟨a, rfl⟩ := hsurj_eva0 c; refine ⟨algebraMap R_a S a * s, ?_⟩
        change (1 : K) ⊗ₜ[R_a] (algebraMap R_a S a * s) = algebraMap R_a K a ⊗ₜ[R_a] s
        rw [← Algebra.smul_def, show algebraMap R_a K a = a • (1 : K) by
          rw [Algebra.smul_def, mul_one], TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      | add _ _ h₁ h₂ =>
        obtain ⟨s₁, hs₁⟩ := h₁; obtain ⟨s₂, hs₂⟩ := h₂; exact ⟨s₁ + s₂, by rw [map_add, hs₁, hs₂]⟩
    obtain ⟨s, hs⟩ := hsurj_incl u; exact ⟨s, by rw [← hs]; exact (he_S s).symm⟩
  have hq0_comap : q0.asIdeal.comap (algebraMap S T) = q.asIdeal := by
    have hjW_q0 : jW_spec q0 = q := by
      have h1 : hW0_aff.isoSpec.inv q0 = ⟨y, hzW⟩ := by
        change (hW0_aff.isoSpec.hom ≫ hW0_aff.isoSpec.inv) ⟨y, hzW⟩ = _; rw [Iso.hom_inv_id]; rfl
      have h2 : (j_F ∣_ W) ⟨y, hzW⟩ = ⟨z, hzW⟩ := W.ι.isOpenEmbedding.injective
        (by change (j_F ∣_ W ≫ W.ι) ⟨y, hzW⟩ = z; rw [morphismRestrict_ι]; rfl)
      change hW_aff.isoSpec.hom ((j_F ∣_ W) (hW0_aff.isoSpec.inv q0)) = q; rw [h1, h2]; rfl
    rw [hjW_spec_eq] at hjW_q0; exact congrArg PrimeSpectrum.asIdeal hjW_q0
  have hquot_iso : Sq ⧸ (IsLocalRing.maximalIdeal Rp).map (algebraMap Rp Sq) ≃+*
      F₀.presheaf.stalk y := by
    let e1 := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot Sq
      (IsLocalRing.maximalIdeal Rp)).toRingEquiv
    let e2 : Sq ⊗[Rp] (Rp ⧸ IsLocalRing.maximalIdeal Rp) ≃+* p_a0.ResidueField ⊗[Rp] Sq :=
      (Algebra.TensorProduct.comm Rp Sq (Rp ⧸ IsLocalRing.maximalIdeal Rp)).toRingEquiv
    let _ : Algebra S (p_a0.ResidueField ⊗[R_a] S) := Algebra.TensorProduct.rightAlgebra
    let e3a : (p_a0.ResidueField ⊗[R_a] S) ⊗[S] Sq ≃+* p_a0.ResidueField ⊗[Rp] Sq := by
      let e_sw : p_a0.ResidueField ⊗[R_a] S ≃ₐ[S] S ⊗[R_a] p_a0.ResidueField :=
        { __ := Algebra.TensorProduct.comm _ _ _, commutes' _ := rfl }
      have : TensorProduct.CompatibleSMul R_a Rp p_a0.ResidueField Sq :=
        IsLocalization.tensorProduct_compatibleSMul p_a0.primeCompl ..
      have : TensorProduct.CompatibleSMul Rp R_a p_a0.ResidueField Sq :=
        ⟨fun r x y ↦ by rw [← algebraMap_smul Rp r, TensorProduct.smul_tmul, algebraMap_smul]⟩
      exact (((Algebra.TensorProduct.comm _ _ _).restrictScalars R_a).trans <|
        ((Algebra.TensorProduct.congr (.refl (R := S)) e_sw).restrictScalars R_a).trans <|
        ((Algebra.TensorProduct.cancelBaseChange _ _ S _ _).restrictScalars R_a).trans <|
        (Algebra.TensorProduct.comm _ _ _).trans
          (Algebra.TensorProduct.equivOfCompatibleSMul ..)).toRingEquiv
    let e_fibS : p_a0.ResidueField ⊗[R_a] S ≃ₐ[S] T := AlgEquiv.ofRingEquiv
      (f := (Algebra.TensorProduct.congr e_resK (.refl (R := R_a))).toRingEquiv.trans e_tens)
      fun s ↦ by change e_tens (e_resK 1 ⊗ₜ[R_a] s) = algebraMap S T s; rw [map_one]; exact he_S s
    let q_comap : Ideal S := q0.asIdeal.comap (algebraMap S T)
    have : q_comap.IsPrime := Ideal.IsPrime.comap (algebraMap S T)
    have hsub_q : q.asIdeal.primeCompl.map (RingEquiv.refl S).toMonoidHom = q_comap.primeCompl := by
      ext s; simp [q_comap, hq0_comap]
    let eLoc : Sq ≃ₐ[S] Localization.AtPrime q_comap := AlgEquiv.ofRingEquiv
      (f := IsLocalization.ringEquivOfRingEquiv Sq (Localization.AtPrime q_comap)
        (RingEquiv.refl S) hsub_q) (fun s ↦ IsLocalization.ringEquivOfRingEquiv_eq hsub_q s)
    exact e1.trans (e2.trans (e3a.symm.trans
      ((Algebra.TensorProduct.congr e_fibS (.refl (R := S))).toRingEquiv.trans
        (((Algebra.TensorProduct.congr (.refl (R := S)) eLoc).toRingEquiv.trans
          (tensorLocalizationAtPrimeEquivOfSurjective hsurj_ST q0.asIdeal).toRingEquiv).trans
          (stalkEquivLocAtPrime hW0_aff hzW)))))
  have hdim_add : ringKrullDim Sq = ringKrullDim Rp +
      ringKrullDim (Sq ⧸ (IsLocalRing.maximalIdeal Rp).map (algebraMap Rp Sq)) := by
    rw [ringKrullDim_eq_of_ringEquiv eSqM, hdim_M, hdim_Rp, ringKrullDim_eq_of_ringEquiv hquot_iso,
      ((TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
        (F₀ ↘ Spec (.of K)) r).mp inferInstance).2 y (mem_closedPoints_iff.mp hy_cl)]; norm_cast
  exact isSmoothAt_of_flat_atPrime_of_formallySmooth_fiber p_a0 q.asIdeal
    (TauCeti.Algebra.flat_of_isCohenMacaulay hSq_cm hdim_add)

end UnifiedMiracleFlatness

/-! ### 3. Finite Quadric Projections -/

section QuadricProj

variable {K : Type u} [Field K]

private theorem mkQuadricProjFromTuple {N d : ℕ} {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (i_X : X ⟶ projSpace K N) [IsClosedImmersion i_X] [i_X.IsOver (Spec (.of K))]
    (F : Fin (d + 1) → MvPolynomial (Fin (N + 1)) K) (hF : ∀ m, F m ∈ projSpaceGraded K N 2)
    (hbp : ∀ z : X, ∃ m : Fin (d + 1), F m ∉ (i_X z).asHomogeneousIdeal) :
    let W := fun m : Fin (d + 1) ↦ Proj.basicOpen (projSpaceGraded K N) (F m)
    have hrange : Set.range i_X ⊆ Set.range (⨆ m, W m).ι := by
      rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]
      obtain ⟨m, hm⟩ := hbp z; exact Opens.mem_iSup.mpr ⟨m, hm⟩
    let ψ : X ⟶ projSpace K d := IsOpenImmersion.lift (⨆ m, W m).ι i_X hrange ≫
      quadricProjMorph F hF
    ψ.IsOver (Spec (.of K)) ∧ IsFinite ψ ∧
    (∀ j : Fin (d + 1), ψ ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K d) (MvPolynomial.X j) =
      i_X ⁻¹ᵁ W j) ∧
    (∀ (m : Fin (d + 1)) (l : Fin (N + 1)) (U : X.affineOpens)
      (hU : U.1 ≤ i_X ⁻¹ᵁ (W m ⊓ Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X l))),
      let _ : Algebra K Γ(X, U.1) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
      ∃ u : Γ(X, U.1)ˣ, ∀ j : Fin (d + 1),
        (ψ.appLE (Proj.basicOpen (projSpaceGraded K d) (MvPolynomial.X m)) U.1
          (by dsimp only [ψ]; rw [Scheme.Hom.comp_preimage, quadricProjMorph_preimage_basicOpen,
                ← Scheme.Hom.comp_preimage, IsOpenImmersion.lift_fac]
              exact hU.trans (i_X.preimage_mono inf_le_left))).hom
          (projSpaceChartSec K d m j) * (u : Γ(X, U.1)) =
          chartCoordAlgHom i_X l U.1 (hU.trans (i_X.preimage_mono inf_le_right))
            (TauCeti.dehomogenize l (F j))) := by
  intro W hrange ψ
  let i_lift := IsOpenImmersion.lift (⨆ m, W m).ι i_X hrange
  have hi_lift : i_lift ≫ (⨆ m, W m).ι = i_X := IsOpenImmersion.lift_fac _ _ _
  have hψ_over : ψ.IsOver (Spec (.of K)) := ⟨by
    change (i_lift ≫ quadricProjMorph F hF) ≫ _ = _
    rw [Category.assoc, quadricProjMorph_over, ← Category.assoc, hi_lift, comp_over i_X]⟩
  have hψ_pre (j : Fin (d + 1)) :
      ψ ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K d) (MvPolynomial.X j) = i_X ⁻¹ᵁ W j := by
    rw [Scheme.Hom.comp_preimage, quadricProjMorph_preimage_basicOpen, ← Scheme.Hom.comp_preimage,
      hi_lift]
  have hψ_aff : IsAffineHom ψ := isAffineHom_of_forall_exists_isAffineOpen ψ fun y ↦ by
    obtain ⟨m, hm⟩ := Opens.mem_iSup.mp (show y ∈ ⨆ m : Fin (d + 1),
      Proj.basicOpen (projSpaceGraded K d) (MvPolynomial.X m) by
        rw [iSup_basicOpen_projSpace_eq_top]; trivial)
    refine ⟨Proj.basicOpen (projSpaceGraded K d) (MvPolynomial.X m), hm,
      Proj.isAffineOpen_basicOpen _ _ (X_mem_projSpaceGraded K d m) one_pos, ?_⟩
    rw [hψ_pre m]; exact (Proj.isAffineOpen_basicOpen _ _ (hF m) two_pos).preimage i_X
  have hψ_prop : IsProper ψ := by
    have : IsProper (ψ ≫ (projSpace K d ↘ Spec (.of K))) := by
      rw [hψ_over.comp_over, ← comp_over i_X (Spec (.of K))]; infer_instance
    exact IsProper.of_comp ψ (projSpace K d ↘ Spec (.of K))
  refine ⟨hψ_over, IsFinite.iff_isProper_and_isAffineHom.mpr ⟨hψ_prop, hψ_aff⟩, hψ_pre,
    fun m l U hU ↦ ?_⟩
  let _ : Algebra K Γ(X, U.1) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
  let W_l := Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X l); let O := W m ⊓ W_l
  let s_j (j : Fin (d + 1)) : Γ(projSpace K N, O) :=
    (projSpace K N).presheaf.map (homOfLE (inf_le_left : O ≤ W m)).op
      (Proj.awayToSection (projSpaceGraded K N) (F m)
        (Away.mk (projSpaceGraded K N) (hF m) 1 (F j) (by simpa using hF j)))
  let t_j (j : Fin (d + 1)) : Γ(projSpace K N, O) :=
    (projSpace K N).presheaf.map (homOfLE (inf_le_right : O ≤ W_l)).op
      (Proj.awayToSection (projSpaceGraded K N) (MvPolynomial.X l)
        (Away.mk (projSpaceGraded K N) (X_mem_projSpaceGraded K N l) 2 (F j) (by simpa using hF j)))
  let r_m : Γ(projSpace K N, O) :=
    (projSpace K N).presheaf.map (homOfLE (inf_le_left : O ≤ W m)).op
      (Proj.awayToSection (projSpaceGraded K N) (F m)
        (Away.mk (projSpaceGraded K N) (hF m) 1 (MvPolynomial.X l ^ 2)
          (by simpa using SetLike.pow_mem_graded 2 (X_mem_projSpaceGraded K N l))))
  have htm_inv : t_j m * r_m = 1 := by
    apply Subtype.ext; funext x; apply HomogeneousLocalization.val_injective
    change ((Proj.awayToSection _ (MvPolynomial.X l) _).1 ⟨x.1, x.2.2⟩ *
      (Proj.awayToSection _ (F m) _).1 ⟨x.1, x.2.1⟩).val = HomogeneousLocalization.val 1
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one, ← Localization.mk_one]
    change Localization.mk (F m) ⟨MvPolynomial.X l ^ 2, _⟩ *
      Localization.mk (MvPolynomial.X l ^ 2) ⟨F m ^ 1, _⟩ = Localization.mk 1 1
    rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one, pow_one,
      Submonoid.coe_mul]; ring⟩
  have hst_eq (j : Fin (d + 1)) : s_j j * t_j m = t_j j := by
    apply Subtype.ext; funext x; apply HomogeneousLocalization.val_injective
    change ((Proj.awayToSection _ (F m) _).1 ⟨x.1, x.2.1⟩ *
      (Proj.awayToSection _ (MvPolynomial.X l) _).1 ⟨x.1, x.2.2⟩).val =
      ((Proj.awayToSection _ (MvPolynomial.X l) _).1 ⟨x.1, x.2.2⟩).val
    rw [HomogeneousLocalization.val_mul]
    change Localization.mk (F j) ⟨F m ^ 1, _⟩ * Localization.mk (F m) ⟨MvPolynomial.X l ^ 2, _⟩ =
      Localization.mk (F j) ⟨MvPolynomial.X l ^ 2, _⟩
    rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, pow_one, Submonoid.coe_mul]; ring⟩
  let resOU : Γ(projSpace K N, O) ⟶ Γ(X, U.1) := i_X.appLE O U.1 hU
  refine ⟨Units.map resOU.hom ⟨t_j m, r_m, htm_inv, by rw [mul_comm]; exact htm_inv⟩, fun j ↦ ?_⟩
  have hψ_val : (ψ.appLE (Proj.basicOpen (projSpaceGraded K d) (MvPolynomial.X m)) U.1
      (by rw [hψ_pre m]; exact hU.trans (i_X.preimage_mono inf_le_left))).hom
      (projSpaceChartSec K d m j) = resOU.hom (s_j j) := by
    let V_m := Proj.basicOpen (projSpaceGraded K d) (MvPolynomial.X m)
    have hfac_U : U.1.ι ≫ ψ = i_X.resLE O U.1 hU ≫
        (projSpace K N).homOfLE (inf_le_left : O ≤ W m) ≫ quadricChartMorph F hF m := by
      rw [← homOfLE_comp_quadricProjMorph F hF m, ← Category.assoc, ← Category.assoc,
        ← Category.assoc]; congr 1
      rw [← cancel_mono (⨆ k, W k).ι, Category.assoc, Category.assoc, Category.assoc,
        Scheme.homOfLE_ι, Scheme.homOfLE_ι, Scheme.Hom.resLE_comp_ι, hi_lift]
    have htop_inv : ∀ {Z : Scheme.{u}} (A : Z.Opens),
        A.topIso.inv = A.ι.appLE A ⊤ A.ι_preimage_self.ge := fun A ↦ by
      rw [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]; rfl
    have heq_app : ∀ {A B : Scheme.{u}} {f g : A ⟶ B} (_ : f = g) (U' : B.Opens) (V' : A.Opens)
        (ef : V' ≤ f ⁻¹ᵁ U') (eg : V' ≤ g ⁻¹ᵁ U'), f.appLE U' V' ef = g.appLE U' V' eg := by
      rintro _ _ _ _ rfl _ _ _ _; rfl
    have hres_top : (quadricChartMorph F hF m).appLE V_m ⊤
          (by rw [quadricChartMorph_preimage_basicOpen]; exact (W m).ι_preimage_self.ge) ≫
        ((projSpace K N).homOfLE (inf_le_left : O ≤ W m)).appTop ≫ (i_X.resLE O U.1 hU).appTop =
        ψ.appLE V_m U.1 (by rw [hψ_pre m]; exact hU.trans (i_X.preimage_mono inf_le_left)) ≫
          U.1.topIso.inv := by
      rw [htop_inv U.1, Scheme.Hom.appLE_comp_appLE, ← Scheme.Hom.comp_appTop,
        show (i_X.resLE O U.1 hU ≫ (projSpace K N).homOfLE (inf_le_left : O ≤ W m)).appTop =
          (i_X.resLE O U.1 hU ≫ (projSpace K N).homOfLE (inf_le_left : O ≤ W m)).appLE ⊤ ⊤
            (Scheme.Hom.preimage_top _).ge from (Scheme.Hom.appLE_eq_app _).symm,
        Scheme.Hom.appLE_comp_appLE]
      exact heq_app hfac_U.symm V_m ⊤ _ _
    have hO_res : (W m).topIso.inv ≫ ((projSpace K N).homOfLE (inf_le_left : O ≤ W m)).appTop ≫
        (i_X.resLE O U.1 hU).appTop =
        (projSpace K N).presheaf.map (homOfLE (inf_le_left : O ≤ W m)).op ≫
          resOU ≫ U.1.topIso.inv := by
      have h1 : (W m).topIso.inv ≫ ((projSpace K N).homOfLE (inf_le_left : O ≤ W m)).appTop =
          (projSpace K N).presheaf.map (homOfLE (inf_le_left : O ≤ W m)).op ≫ O.topIso.inv := by
        rw [htop_inv (W m), htop_inv O,
          show ((projSpace K N).homOfLE (inf_le_left : O ≤ W m)).appTop =
            ((projSpace K N).homOfLE (inf_le_left : O ≤ W m)).appLE ⊤ ⊤
              (Scheme.Hom.preimage_top _).ge from (Scheme.Hom.appLE_eq_app _).symm,
          Scheme.Hom.appLE_comp_appLE, Scheme.Hom.map_appLE]
        exact heq_app ((projSpace K N).homOfLE_ι inf_le_left) (W m) ⊤ _ _
      have h2 : O.topIso.inv ≫ (i_X.resLE O U.1 hU).appTop = resOU ≫ U.1.topIso.inv := by
        rw [htop_inv O, htop_inv U.1, show (i_X.resLE O U.1 hU).appTop =
          (i_X.resLE O U.1 hU).appLE ⊤ ⊤ (Scheme.Hom.preimage_top _).ge from
            (Scheme.Hom.appLE_eq_app _).symm,
          Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
        exact heq_app (Scheme.Hom.resLE_comp_ι i_X hU) O ⊤ _ _
      rw [← Category.assoc, h1, Category.assoc, h2]
    apply (ConcreteCategory.bijective_of_isIso U.1.topIso.inv).1
    change (ψ.appLE V_m U.1 _ ≫ U.1.topIso.inv).hom (projSpaceChartSec K d m j) =
      (resOU ≫ U.1.topIso.inv).hom (s_j j)
    rw [← hres_top, CommRingCat.hom_comp, RingHom.comp_apply,
      quadricChartMorph_appLE_projSpaceChartSec]
    simpa only [CommRingCat.comp_apply, s_j] using ConcreteCategory.congr_hom hO_res
      (Proj.awayToSection (projSpaceGraded K N) (F m)
        (Away.mk (projSpaceGraded K N) (hF m) 1 (F j) (by simpa using hF j)))
  have hchart_val : chartCoordAlgHom i_X l U.1 (hU.trans (i_X.preimage_mono inf_le_right))
      (TauCeti.dehomogenize l (F j)) = resOU.hom (t_j j) := by
    let _ : Algebra K Γ(projSpace K N, W_l) :=
      (((projSpace K N).baseRingToStructurePresheaf K).app (op W_l)).hom.toAlgebra
    have hring_nat : toCommRingCatHom (chartCoordAlgHom i_X l U.1
          (hU.trans (i_X.preimage_mono inf_le_right))).toRingHom =
        toCommRingCatHom (chartCoordAlgHom (𝟙 (projSpace K N)) l W_l
          (Scheme.Hom.id_preimage W_l).ge).toRingHom ≫
          (projSpace K N).presheaf.map (homOfLE (inf_le_right : O ≤ W_l)).op ≫ resOU := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_comp, ← cancel_epi U.2.isoSpec.hom,
        SpecMap_chartCoordAlgHom i_X l U.1 U.2 _]
      have hO_aff : IsAffineOpen O := by
        rw [show O = Proj.basicOpen (projSpaceGraded K N) (F m * MvPolynomial.X l) from
          (Proj.basicOpen_mul _ (F m) (MvPolynomial.X l)).symm]
        exact Proj.isAffineOpen_basicOpen _ _
          (SetLike.mul_mem_graded (hF m) (X_mem_projSpaceGraded K N l)) (by decide)
      have hWl_aff : IsAffineOpen W_l :=
        Proj.isAffineOpen_basicOpen _ _ (X_mem_projSpaceGraded K N l) one_pos
      have h1 : U.2.isoSpec.hom ≫ Spec.map resOU = i_X.resLE O U.1 hU ≫ hO_aff.isoSpec.hom := by
        rw [U.2.isoSpec_hom, hO_aff.isoSpec_hom]; exact Scheme.Opens.toSpecΓ_SpecMap_appLE ..
      have h2 : hO_aff.isoSpec.hom ≫
          Spec.map ((projSpace K N).presheaf.map (homOfLE (inf_le_right : O ≤ W_l)).op) =
          (projSpace K N).homOfLE (inf_le_right : O ≤ W_l) ≫ hWl_aff.isoSpec.hom := by
        rw [hO_aff.isoSpec_hom, hWl_aff.isoSpec_hom]
        exact Scheme.Opens.toSpecΓ_SpecMap_presheaf_map O W_l inf_le_right
      rw [← Category.assoc, ← Category.assoc, h1, Category.assoc (i_X.resLE O U.1 hU), h2,
        Category.assoc, Category.assoc, SpecMap_chartCoordAlgHom (𝟙 _) l W_l hWl_aff _,
        show Scheme.Hom.resLE (𝟙 (projSpace K N)) W_l W_l _ = 𝟙 _ by
          rw [← cancel_mono W_l.ι, Scheme.Hom.resLE_comp_ι, Category.comp_id, Category.id_comp],
        Category.id_comp, ← Category.assoc]
      congr 1; rw [← cancel_mono W_l.ι, Category.assoc, Scheme.homOfLE_ι,
        Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι]
    have hval := ConcreteCategory.congr_hom hring_nat (TauCeti.dehomogenize l (F j))
    rw [show chartCoordAlgHom i_X l U.1 _ (TauCeti.dehomogenize l (F j)) =
      resOU.hom ((projSpace K N).presheaf.map (homOfLE (inf_le_right : O ≤ W_l)).op
        (chartCoordAlgHom (𝟙 _) l W_l _ (TauCeti.dehomogenize l (F j)))) from hval,
      chartCoordAlgHom_id_dehomogenize l (hF j)]
  rw [hψ_val, hchart_val]; change resOU.hom (s_j j) * resOU.hom (t_j m) = resOU.hom (t_j j)
  rw [← map_mul, hst_eq j]

end QuadricProj

/-! ### 4. Quadric Pencil Family -/

section QuadricPencilFamily

variable {K : Type u} [Field K]

/-- Append `Q_last` to a `(d - 1)`-tuple `Q` of forms as a `Fin d`-indexed family. -/
@[expose] noncomputable def snocQuadricTuple {N d : ℕ}
    (Q : Fin (d - 1) → MvPolynomial (Fin (N + 1)) K) (Q_last : MvPolynomial (Fin (N + 1)) K)
    (i : Fin d) : MvPolynomial (Fin (N + 1)) K :=
  if h : i.1 < d - 1 then Q ⟨i.1, h⟩ else Q_last

@[simp] lemma snocQuadricTuple_lt {N d : ℕ}
    (Q : Fin (d - 1) → MvPolynomial (Fin (N + 1)) K) (Q_last : MvPolynomial (Fin (N + 1)) K)
    (i : Fin d) (h : i.1 < d - 1) : snocQuadricTuple Q Q_last i = Q ⟨i.1, h⟩ := by
  simp [snocQuadricTuple, h]

@[simp] lemma snocQuadricTuple_last {N d : ℕ}
    (Q : Fin (d - 1) → MvPolynomial (Fin (N + 1)) K) (Q_last : MvPolynomial (Fin (N + 1)) K)
    (i : Fin d) (h : ¬ i.1 < d - 1) : snocQuadricTuple Q Q_last i = Q_last := by
  simp [snocQuadricTuple, h]

/-- Assemble `(L², Q₀, …, Q_{d-2}, Q_last)` into a `Fin (d + 1)`-indexed family of quadrics. -/
@[expose] noncomputable def pencilQuadricTuple {N d : ℕ}
    (L : MvPolynomial (Fin (N + 1)) K) (Q : Fin (d - 1) → MvPolynomial (Fin (N + 1)) K)
    (Q_last : MvPolynomial (Fin (N + 1)) K) (m : Fin (d + 1)) : MvPolynomial (Fin (N + 1)) K :=
  Fin.cases (L ^ 2) (snocQuadricTuple Q Q_last) m

@[simp] lemma pencilQuadricTuple_zero {N d : ℕ} (L : MvPolynomial (Fin (N + 1)) K)
    (Q : Fin (d - 1) → MvPolynomial (Fin (N + 1)) K) (Q_last : MvPolynomial (Fin (N + 1)) K) :
    pencilQuadricTuple L Q Q_last 0 = L ^ 2 := rfl

@[simp] lemma pencilQuadricTuple_succ {N d : ℕ} (L : MvPolynomial (Fin (N + 1)) K)
    (Q : Fin (d - 1) → MvPolynomial (Fin (N + 1)) K) (Q_last : MvPolynomial (Fin (N + 1)) K)
    (i : Fin d) : pencilQuadricTuple L Q Q_last i.succ = snocQuadricTuple Q Q_last i := rfl

/-- Smooth projective curve family `p₀ : 𝒞₀ ⟶ Spec R_a` over an open `B_good ∋ (a = 0)` obtained
from a finite quadric pencil projection `ψ : X ⟶ ℙᵈ`, together with the affine open `U_𝒞₀`,
finite étale surjective infinity divisor `E_inf`, and disjoint finite étale boundary `𝒵₀`. -/
structure QuadricPencilFamily {N d : ℕ} (hd : 2 ≤ d) {X Z Y_curve : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Z (Spec (.of K))]
    [Scheme.Over Y_curve (Spec (.of K))]
    (i_X : X ⟶ projSpace K N) [Scheme.Hom.IsOver i_X (Spec (.of K))] (i_Z : Z ⟶ X)
    (Q : Fin (d - 1) → MvPolynomial (Fin (N + 1)) K) (Q_last : MvPolynomial (Fin (N + 1)) K)
    (j_curve : Y_curve ⟶ X) where
  /-- Linear form whose square avoids the base locus `Y_pt`. -/
  L : MvPolynomial (Fin (N + 1)) K
  hL_deg : L ∈ projSpaceGraded K N 1
  hbp : ∀ z : X, ∃ m : Fin (d + 1),
    pencilQuadricTuple L Q Q_last m ∉ (i_X z).asHomogeneousIdeal
  /-- Finite base-point-free morphism `ψ = [L² : Q₀ : … : Q_{d-2} : Q_last] : X ⟶ ℙᵈ`. -/
  ψ : X ⟶ projSpace K d
  hψ_over : ψ.IsOver (Spec (.of K))
  hψ_fin : IsFinite ψ
  hψ_pre : ∀ j : Fin (d + 1),
    ψ ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K d) (MvPolynomial.X j) =
      i_X ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (pencilQuadricTuple L Q Q_last j)
  hψ_sec : ∀ (m : Fin (d + 1)) (l : Fin (N + 1)) (U : X.affineOpens)
    (hU : U.1 ≤ i_X ⁻¹ᵁ (Proj.basicOpen (projSpaceGraded K N)
        (pencilQuadricTuple L Q Q_last m) ⊓
      Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X l))),
    let _ : Algebra K Γ(X, U.1) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
    ∃ u : Γ(X, U.1)ˣ, ∀ j : Fin (d + 1),
      (ψ.appLE (Proj.basicOpen (projSpaceGraded K d) (MvPolynomial.X m)) U.1
        (by rw [hψ_pre m]; exact hU.trans (i_X.preimage_mono inf_le_left))).hom
        (projSpaceChartSec K d m j) * (u : Γ(X, U.1)) =
        chartCoordAlgHom i_X l U.1 (hU.trans (i_X.preimage_mono inf_le_right))
          (TauCeti.dehomogenize l (pencilQuadricTuple L Q Q_last j))
  /-- Rational base point `y₀ ∈ Y_pt ↪ X` mapping to `[1 : 0 : … : 0] ∈ ℙᵈ`. -/
  basePoint : Spec (.of K) ⟶ X
  hy₀_over : basePoint ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K))
  hy₀_ψ : basePoint ≫ ψ = coordPointZero K d
  /-- Open smooth-and-étale parameter locus `B_good ⊆ 𝔸^{d-1}` containing the origin `a = 0`. -/
  goodBase : (Spec (.of (pencilBaseRing K d))).Opens
  hpta0_B : Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ : Fin (d - 1) ↦ (0 : K))))
    (IsLocalRing.closedPoint K) ∈ goodBase
  hB_sm : (pullback.snd ψ (pencilMap K d (by omega)) ≫
      (projectiveLine (pencilBaseRing K d) ↘ Spec (.of (pencilBaseRing K d)))) ⁻¹ᵁ goodBase ≤
    (pullback.snd ψ (pencilMap K d (by omega)) ≫
      (projectiveLine (pencilBaseRing K d) ↘ Spec (.of (pencilBaseRing K d)))).smoothLocus
  h𝒞_int : IsIntegral ((pullback.snd ψ (pencilMap K d (by omega)) ≫
      (projectiveLine (pencilBaseRing K d) ↘ Spec (.of (pencilBaseRing K d)))) ⁻¹ᵁ goodBase :
    Scheme.{u})
  h𝒞_sm1 : SmoothOfRelativeDimension 1 ((pullback.snd ψ (pencilMap K d (by omega)) ≫
      (projectiveLine (pencilBaseRing K d) ↘ Spec (.of (pencilBaseRing K d)))) ∣_ goodBase)
  hU_aff : IsAffineOpen (pullback.fst ψ (pencilMap K d (by omega)) ⁻¹ᵁ
    (ψ ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K d) (MvPolynomial.X (Fin.last d))))
  hU_openImm : IsOpenImmersion ((pullback.fst ψ (pencilMap K d (by omega)) ⁻¹ᵁ
    (ψ ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K d) (MvPolynomial.X (Fin.last d)))).ι ≫
    pullback.fst ψ (pencilMap K d (by omega)))
  hE_fin : IsFinite (pullback.fst (pullback.snd ψ (pencilMap K d (by omega)))
      (projectiveLine.infinitySection (pencilBaseRing K d)) ≫
    pullback.snd ψ (pencilMap K d (by omega)) ≫
    (projectiveLine (pencilBaseRing K d) ↘ Spec (.of (pencilBaseRing K d))))
  hE_etale : Etale (pullback.fst (pullback.snd ψ (pencilMap K d (by omega)))
      (projectiveLine.infinitySection (pencilBaseRing K d)) ≫
    pullback.snd ψ (pencilMap K d (by omega)) ≫
    (projectiveLine (pencilBaseRing K d) ↘ Spec (.of (pencilBaseRing K d))))
  hE_surj : Surjective (pullback.fst (pullback.snd ψ (pencilMap K d (by omega)))
      (projectiveLine.infinitySection (pencilBaseRing K d)) ≫
    pullback.snd ψ (pencilMap K d (by omega)) ≫
    (projectiveLine (pencilBaseRing K d) ↘ Spec (.of (pencilBaseRing K d))))
  hE_range : Set.range (pullback.fst (pullback.snd ψ (pencilMap K d (by omega)))
      (projectiveLine.infinitySection (pencilBaseRing K d))) =
    (((pullback.fst ψ (pencilMap K d (by omega)) ⁻¹ᵁ
      (ψ ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K d) (MvPolynomial.X (Fin.last d)))) :
      (pullback ψ (pencilMap K d (by omega))).Opens) : Set _)ᶜ
  hZ0_sub_U : Set.range (pullback.snd i_Z (pullback.fst ψ (pencilMap K d (by omega)))) ⊆
    (((pullback.fst ψ (pencilMap K d (by omega)) ⁻¹ᵁ
      (ψ ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K d) (MvPolynomial.X (Fin.last d)))) :
      (pullback ψ (pencilMap K d (by omega))).Opens) : Set _)
  hZ0_fin : IsFinite (pullback.snd i_Z (pullback.fst ψ (pencilMap K d (by omega))) ≫
    pullback.snd ψ (pencilMap K d (by omega)) ≫
    (projectiveLine (pencilBaseRing K d) ↘ Spec (.of (pencilBaseRing K d))))
  hZ0_etale : Etale ((pullback.snd i_Z (pullback.fst ψ (pencilMap K d (by omega))) ≫
    pullback.snd ψ (pencilMap K d (by omega)) ≫
    (projectiveLine (pencilBaseRing K d) ↘ Spec (.of (pencilBaseRing K d)))) ∣_ goodBase)
  /-- Immersion of the central fiber `Y_curve` into the total pencil family `𝒞₀`. -/
  centralFiberImm : Y_curve ⟶ pullback ψ (pencilMap K d (by omega))
  hjc_f : centralFiberImm ≫ pullback.fst ψ (pencilMap K d (by omega)) = j_curve
  hpb_jc : IsPullback centralFiberImm (Y_curve ↘ Spec (.of K))
    (pullback.snd ψ (pencilMap K d (by omega)) ≫
      (projectiveLine (pencilBaseRing K d) ↘ Spec (.of (pencilBaseRing K d))))
    (Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ : Fin (d - 1) ↦ (0 : K)))))

private theorem exists_quadricProj_pullbacks [IsAlgClosed K] {N d : ℕ} (hd : 2 ≤ d)
    {X Y_curve Y_pt : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y_pt (Spec (.of K))]
    (i_X : X ⟶ projSpace K N) [IsClosedImmersion i_X] [Scheme.Hom.IsOver i_X (Spec (.of K))]
    (Q : Fin (d - 1) → MvPolynomial (Fin (N + 1)) K) (hQ : ∀ i, Q i ∈ projSpaceGraded K N 2)
    (Q_last : MvPolynomial (Fin (N + 1)) K) (hQ_last : Q_last ∈ projSpaceGraded K N 2)
    (j_curve : Y_curve ⟶ X) [IsClosedImmersion j_curve]
    (hker_c : ∀ (l : Fin (N + 1)) (U : X.affineOpens)
      (hU : U.1 ≤ i_X ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X l)),
      j_curve.ker.ideal U = Ideal.span (Set.range fun i : Fin (d - 1) ↦
        let _ : Algebra K Γ(X, U.1) :=
          ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
        chartCoordAlgHom i_X l U.1 hU (TauCeti.dehomogenize l (Q i))))
    (j_pt : Y_pt ⟶ X) [IsClosedImmersion j_pt] [Scheme.Hom.IsOver j_pt (Spec (.of K))]
    [Nonempty Y_pt] [Finite Y_pt] [SmoothOfRelativeDimension 0 (Y_pt ↘ Spec (.of K))]
    (hker_p : ∀ (l : Fin (N + 1)) (U : X.affineOpens)
      (hU : U.1 ≤ i_X ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X l)),
      j_pt.ker.ideal U = Ideal.span (Set.range fun i : Fin d ↦
        let _ : Algebra K Γ(X, U.1) :=
          ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
        chartCoordAlgHom i_X l U.1 hU (TauCeti.dehomogenize l (snocQuadricTuple Q Q_last i))))
    (hQ_last_bp : ∀ z : X, (∀ i : Fin (d - 1), Q i ∈ (i_X z).asHomogeneousIdeal) →
      Q_last ∈ (i_X z).asHomogeneousIdeal → z ∈ Set.range j_pt) :
    ∃ (L : MvPolynomial (Fin (N + 1)) K) (_ : L ∈ projSpaceGraded K N 1)
      (_ : ∀ z : X, ∃ m : Fin (d + 1),
        pencilQuadricTuple L Q Q_last m ∉ (i_X z).asHomogeneousIdeal)
      (ψ : X ⟶ projSpace K d) (_ : ψ.IsOver (Spec (.of K))) (_ : IsFinite ψ)
      (hψ_pre : ∀ j : Fin (d + 1),
        ψ ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K d) (MvPolynomial.X j) =
          i_X ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (pencilQuadricTuple L Q Q_last j)),
      (∀ (m : Fin (d + 1)) (l : Fin (N + 1)) (U : X.affineOpens)
        (hU : U.1 ≤ i_X ⁻¹ᵁ (Proj.basicOpen (projSpaceGraded K N)
            (pencilQuadricTuple L Q Q_last m) ⊓
          Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X l))),
        let _ : Algebra K Γ(X, U.1) :=
          ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
        ∃ u : Γ(X, U.1)ˣ, ∀ j : Fin (d + 1),
          (ψ.appLE (Proj.basicOpen (projSpaceGraded K d) (MvPolynomial.X m)) U.1
            (by rw [hψ_pre m]; exact hU.trans (i_X.preimage_mono inf_le_left))).hom
            (projSpaceChartSec K d m j) * (u : Γ(X, U.1)) =
            chartCoordAlgHom i_X l U.1 (hU.trans (i_X.preimage_mono inf_le_right))
              (TauCeti.dehomogenize l (pencilQuadricTuple L Q Q_last j))) ∧
      (∃ π_curve : Y_curve ⟶ projectiveLine K,
        IsPullback j_curve π_curve ψ (coordLineIncl K d (by omega))) ∧
      IsPullback j_pt (Y_pt ↘ Spec (.of K)) ψ (coordPointZero K d) ∧
      (coordLineIncl K d (by omega)).ker.comap ψ = j_curve.ker ∧
      ∃ y₀_X : Spec (.of K) ⟶ X,
        y₀_X ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) ∧ y₀_X ≫ ψ = coordPointZero K d := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨L, hL_deg, hL_avoid⟩ := exists_linearForm_avoid_finite (j_pt ≫ i_X)
  let Q_all : Fin d → MvPolynomial (Fin (N + 1)) K := snocQuadricTuple Q Q_last
  let F : Fin (d + 1) → MvPolynomial (Fin (N + 1)) K := pencilQuadricTuple L Q Q_last
  have hQ_all_deg (i : Fin d) : Q_all i ∈ projSpaceGraded K N 2 := by
    by_cases h : i.1 < d - 1
    · rw [show Q_all i = Q ⟨i.1, h⟩ from snocQuadricTuple_lt Q Q_last i h]; exact hQ ⟨i.1, h⟩
    · rw [show Q_all i = Q_last from snocQuadricTuple_last Q Q_last i h]; exact hQ_last
  have hF_deg (m : Fin (d + 1)) : F m ∈ projSpaceGraded K N 2 :=
    Fin.cases (by simpa [F] using SetLike.pow_mem_graded 2 hL_deg) hQ_all_deg m
  have hbp (z : X) : ∃ m : Fin (d + 1), F m ∉ (i_X z).asHomogeneousIdeal := by
    by_contra hnot; push Not at hnot
    obtain ⟨y, hy⟩ := hQ_last_bp z
      (fun i ↦ by simpa [F, i.2] using hnot (⟨i.1, by omega⟩ : Fin d).succ)
      (by simpa [F] using hnot (⟨d - 1, by omega⟩ : Fin d).succ)
    exact hL_avoid y ((i_X (j_pt y)).isPrime.mem_of_pow_mem 2 (hy.symm ▸ hnot 0))
  let W := fun m : Fin (d + 1) ↦ Proj.basicOpen (projSpaceGraded K N) (F m)
  obtain ⟨hψ_over, hψ_fin, hψ_pre, hψ_sec⟩ := mkQuadricProjFromTuple i_X F hF_deg hbp
  let hrange_bp : Set.range i_X ⊆ Set.range (⨆ m, W m).ι := by
    rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]
    obtain ⟨m, hm⟩ := hbp z; exact Opens.mem_iSup.mpr ⟨m, hm⟩
  let ψ : X ⟶ projSpace K d := IsOpenImmersion.lift (⨆ m, W m).ι i_X hrange_bp ≫
    quadricProjMorph F hF_deg
  let U_ml : Fin (d + 1) × Fin (N + 1) → X.Opens := fun ⟨m, l⟩ ↦
    i_X ⁻¹ᵁ (W m ⊓ Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X l))
  have hUml_aff (p : Fin (d + 1) × Fin (N + 1)) : IsAffineOpen (U_ml p) := by
    dsimp only [U_ml]
    rw [show W p.1 ⊓ Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X p.2) =
      Proj.basicOpen (projSpaceGraded K N) (F p.1 * MvPolynomial.X p.2) from
      (Proj.basicOpen_mul ..).symm]
    exact (Proj.isAffineOpen_basicOpen _ _
      (SetLike.mul_mem_graded (hF_deg p.1) (X_mem_projSpaceGraded K N p.2))
      (by decide)).preimage i_X
  have hUml_cov : ⨆ p, U_ml p = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    obtain ⟨m, hm⟩ := hbp z
    obtain ⟨l, hl⟩ := Opens.mem_iSup.mp (show i_X z ∈ ⨆ l : Fin (N + 1),
      Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X l) by
        rw [iSup_basicOpen_projSpace_eq_top]; trivial)
    exact Opens.mem_iSup.mpr ⟨(m, l), hm, hl⟩
  have hker_gen : ∀ {Y T : Scheme.{u}} (jY : Y ⟶ X) (jT : T ⟶ projSpace K d) {ι : Type}
      (idx : ι → Fin (d + 1)) (G : ι → MvPolynomial (Fin (N + 1)) K)
      (_ : ∀ i, F (idx i) = G i)
      (_ : ∀ m, jT.ker.ideal ⟨Proj.basicOpen (projSpaceGraded K d) (MvPolynomial.X m),
        Proj.isAffineOpen_basicOpen _ _ (X_mem_projSpaceGraded K d m) one_pos⟩ =
        Ideal.span (Set.range fun i : ι ↦ projSpaceChartSec K d m (idx i)))
      (_ : ∀ (l : Fin (N + 1)) (U : X.affineOpens)
        (hU : U.1 ≤ i_X ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X l)),
        jY.ker.ideal U = Ideal.span (Set.range fun i : ι ↦
          let _ : Algebra K Γ(X, U.1) :=
            ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
          chartCoordAlgHom i_X l U.1 hU (TauCeti.dehomogenize l (G i)))),
      jT.ker.comap ψ = jY.ker := by
    intro Y T jY jT ι idx G hFG hT_id hY_id
    refine Scheme.IdealSheafData.ext_of_comap_openCover (X.openCoverOfIsOpenCover U_ml hUml_cov)
      fun ⟨m, l⟩ ↦ ?_
    change (jT.ker.comap ψ).comap (U_ml (m, l)).ι = jY.ker.comap (U_ml (m, l)).ι
    rw [Scheme.IdealSheafData.comap_ι_eq_ofIdealTop _ ⟨U_ml (m, l), hUml_aff (m, l)⟩,
      Scheme.IdealSheafData.comap_ι_eq_ofIdealTop _ ⟨U_ml (m, l), hUml_aff (m, l)⟩]
    congr 2
    have hle_ψ : U_ml (m, l) ≤ ψ ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K d) (MvPolynomial.X m) := by
      rw [hψ_pre m]; exact i_X.preimage_mono inf_le_left
    rw [Scheme.IdealSheafData.ideal_comap_of_le _ ψ
        ⟨Proj.basicOpen (projSpaceGraded K d) (MvPolynomial.X m),
          Proj.isAffineOpen_basicOpen _ _ (X_mem_projSpaceGraded K d m) one_pos⟩
        ⟨U_ml (m, l), hUml_aff (m, l)⟩ hle_ψ, hT_id m, Ideal.map_span,
      hY_id l ⟨U_ml (m, l), hUml_aff (m, l)⟩ (i_X.preimage_mono inf_le_right)]
    let _ : Algebra K Γ(X, U_ml (m, l)) :=
      ((X.baseRingToStructurePresheaf K).app (op (U_ml (m, l)))).hom.toAlgebra
    obtain ⟨u, hu⟩ := hψ_sec m l ⟨U_ml (m, l), hUml_aff (m, l)⟩ le_rfl
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      have h1 := hu (idx i); rw [hFG i] at h1
      have h2 : (ψ.appLE _ _ hle_ψ).hom (projSpaceChartSec K d m (idx i)) =
          (u⁻¹ : Γ(X, U_ml (m, l))ˣ).1 * chartCoordAlgHom i_X l (U_ml (m, l))
            (i_X.preimage_mono inf_le_right) (TauCeti.dehomogenize l (G i)) := by
        rw [← h1, mul_comm _ (u : Γ(X, U_ml (m, l))), ← mul_assoc, Units.inv_mul, one_mul]
      dsimp only; rw [h2]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      have h1 := hu (idx i); rw [hFG i] at h1
      dsimp only; rw [← h1]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, ⟨i, rfl⟩, rfl⟩)
  have hker_curve_eq : (coordLineIncl K d hd1).ker.comap ψ = j_curve.ker :=
    hker_gen j_curve (coordLineIncl K d hd1) (fun i : Fin (d - 1) ↦ ⟨i.1 + 1, by omega⟩) Q
      (fun i ↦ snocQuadricTuple_lt Q Q_last ⟨i.1, by omega⟩ i.2) (ker_coordLineIncl_ideal K d hd)
      hker_c
  have hker_pt_eq : (coordPointZero K d).ker.comap ψ = j_pt.ker :=
    hker_gen j_pt (coordPointZero K d) Fin.succ (snocQuadricTuple Q Q_last) (fun _ ↦ rfl)
      (ker_coordPointZero_ideal d) hker_p
  have hle_of_comap : ∀ {Y T : Scheme.{u}} (jY : Y ⟶ X) [IsClosedImmersion jY]
      (jT : T ⟶ projSpace K d), jT.ker.comap ψ = jY.ker → jT.ker ≤ (jY ≫ ψ).ker :=
    fun jY _ jT hEq ↦ by
      have hmap : jY.ker.map ψ = (jY ≫ ψ).ker := by
        dsimp only [Scheme.IdealSheafData.map]
        rw [← Scheme.Hom.ker_comp_of_isIso jY.toImage (jY.ker.subschemeι ≫ ψ),
          ← Category.assoc, Scheme.Hom.toImage_imageι]
      rw [← hmap, Scheme.IdealSheafData.le_map_iff_comap_le]; exact hEq.le
  have hle_curve := hle_of_comap j_curve (coordLineIncl K d hd1) hker_curve_eq
  let π_curve : Y_curve ⟶ projectiveLine K :=
    IsClosedImmersion.lift (coordLineIncl K d hd1) (j_curve ≫ ψ) hle_curve
  have hpb_curve : IsPullback j_curve π_curve ψ (coordLineIncl K d hd1) :=
    isPullback_of_isClosedImmersion j_curve (coordLineIncl K d hd1) π_curve ψ
      (IsClosedImmersion.lift_fac ..).symm hker_curve_eq
  have : IsClosedImmersion (coordPointZero K d) :=
    isClosedImmersion_of_comp_eq_id (projSpace K d ↘ Spec (.of K)) _ (coordPointZero_over K d)
  have hle_pt := hle_of_comap j_pt (coordPointZero K d) hker_pt_eq
  let π_pt : Y_pt ⟶ Spec (.of K) := IsClosedImmersion.lift (coordPointZero K d) (j_pt ≫ ψ) hle_pt
  have hπ_pt_eq : π_pt = Y_pt ↘ Spec (.of K) := by
    have h1 := congrArg (· ≫ (projSpace K d ↘ Spec (.of K))) (IsClosedImmersion.lift_fac _ _ hle_pt)
    simpa only [Category.assoc, coordPointZero_over, Category.comp_id, comp_over] using h1
  have hpb_pt : IsPullback j_pt (Y_pt ↘ Spec (.of K)) ψ (coordPointZero K d) :=
    hπ_pt_eq ▸ isPullback_of_isClosedImmersion j_pt (coordPointZero K d) π_pt ψ
      (IsClosedImmersion.lift_fac ..).symm hker_pt_eq
  have : Smooth (Y_pt ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 0 _
  obtain ⟨y₀, hy₀_id, -⟩ := isOpen_univ.isLocallyClosed.exists_rationalPoint_mem
    (Y_pt ↘ Spec (.of K)) Set.univ_nonempty
  refine ⟨L, hL_deg, hbp, ψ, hψ_over, hψ_fin, hψ_pre, hψ_sec, ⟨π_curve, hpb_curve⟩, hpb_pt,
    hker_curve_eq, y₀ ≫ j_pt, by rw [Category.assoc, comp_over j_pt, hy₀_id],
    by rw [Category.assoc, hpb_pt.w, ← Category.assoc, hy₀_id, Category.id_comp]⟩

/-- Construct the quadric pencil family over an open `B_good ∋ (a = 0)` from a smooth curve slice
`Y_curve`, a transverse finite zero-locus `Y_pt` disjoint from the boundary `Z`, and a smooth
finite boundary slice `Z_curve`. -/
theorem exists_quadricPencilFamily [IsAlgClosed K] {N d : ℕ} (hd : 2 ≤ d)
    {X Z Y_curve Y_pt Z_curve : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [Scheme.Over Z (Spec (.of K))]
    [Scheme.Over Y_curve (Spec (.of K))] [Scheme.Over Y_pt (Spec (.of K))]
    [Scheme.Over Z_curve (Spec (.of K))]
    (i_X : X ⟶ projSpace K N) [IsClosedImmersion i_X] [Scheme.Hom.IsOver i_X (Spec (.of K))]
    (i_Z : Z ⟶ X) [IsClosedImmersion i_Z] [Scheme.Hom.IsOver i_Z (Spec (.of K))]
    (hdimX : topologicalKrullDim X = d)
    (hZ_dim : ∀ z : Z, IsClosed ({z} : Set Z) → ringKrullDim (Z.presheaf.stalk z) = (d - 1 : ℕ))
    (Q : Fin (d - 1) → MvPolynomial (Fin (N + 1)) K) (hQ : ∀ i, Q i ∈ projSpaceGraded K N 2)
    (Q_last : MvPolynomial (Fin (N + 1)) K) (hQ_last : Q_last ∈ projSpaceGraded K N 2)
    (j_curve : Y_curve ⟶ X) [IsClosedImmersion j_curve] [Scheme.Hom.IsOver j_curve (Spec (.of K))]
    [SmoothOfRelativeDimension 1 (Y_curve ↘ Spec (.of K))]
    (hYc_reg : ∀ y : Y_curve, j_curve y ∈ X.regularLocus)
    (hker_c : ∀ (l : Fin (N + 1)) (U : X.affineOpens)
      (hU : U.1 ≤ i_X ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X l)),
      j_curve.ker.ideal U = Ideal.span (Set.range fun i : Fin (d - 1) ↦
        let _ : Algebra K Γ(X, U.1) :=
          ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
        chartCoordAlgHom i_X l U.1 hU (TauCeti.dehomogenize l (Q i))))
    (j_pt : Y_pt ⟶ X) [IsClosedImmersion j_pt] [Scheme.Hom.IsOver j_pt (Spec (.of K))]
    [Nonempty Y_pt] [Finite Y_pt] [SmoothOfRelativeDimension 0 (Y_pt ↘ Spec (.of K))]
    (hker_p : ∀ (l : Fin (N + 1)) (U : X.affineOpens)
      (hU : U.1 ≤ i_X ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X l)),
      j_pt.ker.ideal U = Ideal.span (Set.range fun i : Fin d ↦
        let _ : Algebra K Γ(X, U.1) :=
          ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
        chartCoordAlgHom i_X l U.1 hU (TauCeti.dehomogenize l (snocQuadricTuple Q Q_last i))))
    (hYpt_avoid_Z : ∀ y : Y_pt, j_pt y ∉ Set.range i_Z)
    (hQ_last_bp : ∀ z : X, (∀ i : Fin (d - 1), Q i ∈ (i_X z).asHomogeneousIdeal) →
      Q_last ∈ (i_X z).asHomogeneousIdeal → z ∈ Set.range j_pt)
    (j_Zc : Z_curve ⟶ Z) [IsClosedImmersion j_Zc] [Scheme.Hom.IsOver j_Zc (Spec (.of K))]
    (j_Zc_Y : Z_curve ⟶ Y_curve) (hpb_Zc : IsPullback j_Zc j_Zc_Y i_Z j_curve)
    [SmoothOfRelativeDimension 0 (Z_curve ↘ Spec (.of K))]
    (hZc_reg : ∀ w : Z_curve, j_Zc w ∈ Z.regularLocus) :
    Nonempty (QuadricPencilFamily hd i_X i_Z Q Q_last j_curve) := by
  have hd1 : 1 ≤ d := by omega
  let pt : Spec (.of K) := IsLocalRing.closedPoint K
  obtain ⟨L, hL_deg, hbp, ψ, hψ_over, hψ_fin, hψ_pre, hψ_sec, ⟨π_curve, hpb_curve⟩, hpb_pt,
    hker_curve_eq, y₀_X, hy₀_over, hy₀_ψ⟩ :=
    exists_quadricProj_pullbacks hd i_X Q hQ Q_last hQ_last j_curve hker_c j_pt hker_p hQ_last_bp
  have hQ_last_eq : pencilQuadricTuple L Q Q_last (Fin.last d) = Q_last := by
    rw [show (Fin.last d : Fin (d + 1)) = (⟨d - 1, by omega⟩ : Fin d).succ by ext; simp; omega,
      pencilQuadricTuple_succ, snocQuadricTuple_last _ _ _ (by simp)]
  have : IsDominant ψ := isDominant_of_isFinite_projSpace ψ y₀_X hy₀_over hy₀_ψ hdimX
  obtain ⟨U₀, hpt0_U0, hψ_etale_U0⟩ := exists_etale_open_of_smoothZeroFiber ψ j_pt hpb_pt
  -- Pull back along `pencilMap K d hd1` and form `U_𝒞₀`, `V_𝒞₀`, `E_inf`, `𝒵₀`.
  let R_a := pencilBaseRing K d; let pMap := pencilMap K d hd1
  let pP1 := projectiveLine R_a ↘ Spec (.of R_a)
  let baseToK : Spec (.of R_a) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K R_a))
  let 𝒞₀ : Scheme.{u} := pullback ψ pMap
  let f₀ : 𝒞₀ ⟶ X := pullback.fst ψ pMap; let π₀ : 𝒞₀ ⟶ projectiveLine R_a := pullback.snd ψ pMap
  let p₀ : 𝒞₀ ⟶ Spec (.of R_a) := π₀ ≫ pP1
  have hpP1_prop : IsProper pP1 := by
    dsimp only [pP1]; rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec]; infer_instance
  have hp₀_prop : IsProper p₀ := inferInstance
  let σ₀ : Spec (.of R_a) ⟶ 𝒞₀ := pullback.lift (baseToK ≫ y₀_X)
    (projectiveLine.infinitySection R_a)
    (by rw [Category.assoc, hy₀_ψ, infinitySection_comp_pencilMap])
  have hσ₀_p : σ₀ ≫ p₀ = 𝟙 (Spec (.of R_a)) := by
    dsimp only [p₀, pP1]
    rw [← Category.assoc, pullback.lift_snd, projectiveLine.infinitySection_over]
  let D_last : (projSpace K d).Opens :=
    Proj.basicOpen (projSpaceGraded K d) (MvPolynomial.X (Fin.last d))
  let U_𝒞₀ : 𝒞₀.Opens := f₀ ⁻¹ᵁ (ψ ⁻¹ᵁ D_last); let V_𝒞₀ : 𝒞₀.Opens := π₀ ⁻¹ᵁ (pMap ⁻¹ᵁ U₀)
  have hU_𝒞₀_eq : U_𝒞₀ = π₀ ⁻¹ᵁ (pMap ⁻¹ᵁ D_last) := by
    dsimp only [U_𝒞₀]; rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]
  let π_last := (𝒞₀.isoOfEq hU_𝒞₀_eq).hom ≫ (π₀ ∣_ (pMap ⁻¹ᵁ D_last))
  have hπ_last_ι : π_last ≫ (pMap ⁻¹ᵁ D_last).ι = U_𝒞₀.ι ≫ π₀ := by
    dsimp only [π_last]; rw [Category.assoc, morphismRestrict_ι, Scheme.isoOfEq_hom_ι_assoc]
  have hpb_last : IsPullback (f₀ ∣_ (ψ ⁻¹ᵁ D_last)) π_last (ψ ∣_ D_last) (pMap ∣_ D_last) := by
    have houter : IsPullback (f₀ ∣_ (ψ ⁻¹ᵁ D_last)) (π_last ≫ (pMap ⁻¹ᵁ D_last).ι)
        ((ψ ∣_ D_last) ≫ D_last.ι) pMap := by
      rw [hπ_last_ι, morphismRestrict_ι]
      exact (isPullback_morphismRestrict f₀ (ψ ⁻¹ᵁ D_last)).paste_vert
        (IsPullback.of_hasPullback ψ pMap)
    exact houter.of_bot (by
      rw [← cancel_mono D_last.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
        morphismRestrict_ι, ← Category.assoc, morphismRestrict_ι, ← Category.assoc, hπ_last_ι,
        Category.assoc, Category.assoc, pullback.condition])
      (isPullback_morphismRestrict pMap D_last)
  have hU_iso : IsIso (f₀ ∣_ (ψ ⁻¹ᵁ D_last)) := MorphismProperty.of_isPullback
    (P := MorphismProperty.isomorphisms Scheme) hpb_last.flip
    (isIso_morphismRestrict_pencilMap_last K d hd1)
  have hU_openImm : IsOpenImmersion (U_𝒞₀.ι ≫ f₀) := by rw [← morphismRestrict_ι]; infer_instance
  have hU_aff : IsAffineOpen U_𝒞₀ := by
    have haff_tgt : IsAffineOpen (ψ ⁻¹ᵁ D_last) := by
      rw [hψ_pre (Fin.last d), hQ_last_eq]
      exact (Proj.isAffineOpen_basicOpen _ _ hQ_last two_pos).preimage i_X
    have : IsAffine (ψ ⁻¹ᵁ D_last : Scheme.{u}) := haff_tgt
    exact isAffine_of_isAffineHom (f₀ ∣_ (ψ ⁻¹ᵁ D_last))
  have hV_𝒞₀_eq : V_𝒞₀ = f₀ ⁻¹ᵁ (ψ ⁻¹ᵁ U₀) := by
    dsimp only [V_𝒞₀]
    rw [← Scheme.Hom.comp_preimage, ← pullback.condition, Scheme.Hom.comp_preimage]
  let f_U0 := (𝒞₀.isoOfEq hV_𝒞₀_eq).hom ≫ (f₀ ∣_ (ψ ⁻¹ᵁ U₀))
  have hpb_U0 : IsPullback f_U0 (π₀ ∣_ (pMap ⁻¹ᵁ U₀)) (ψ ∣_ U₀) (pMap ∣_ U₀) := by
    have houter : IsPullback f_U0 ((π₀ ∣_ (pMap ⁻¹ᵁ U₀)) ≫ (pMap ⁻¹ᵁ U₀).ι)
        ((ψ ∣_ U₀) ≫ U₀.ι) pMap := by
      rw [morphismRestrict_ι, morphismRestrict_ι]
      refine ((isPullback_morphismRestrict f₀ (ψ ⁻¹ᵁ U₀)).paste_vert
        (IsPullback.of_hasPullback ψ pMap)).of_iso (𝒞₀.isoOfEq hV_𝒞₀_eq).symm
        (Iso.refl _) (Iso.refl _) (Iso.refl _) (by dsimp only [f_U0]; simp)
        (by simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
            exact (𝒞₀.isoOfEq_inv_ι_assoc hV_𝒞₀_eq π₀).symm) (by simp) (by simp)
    exact houter.of_bot (by
      rw [← cancel_mono U₀.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc f_U0,
        show f_U0 ≫ (ψ ⁻¹ᵁ U₀).ι = V_𝒞₀.ι ≫ f₀ by
          dsimp only [f_U0]; rw [Category.assoc, morphismRestrict_ι, Scheme.isoOfEq_hom_ι_assoc],
        Category.assoc, pullback.condition, Category.assoc, morphismRestrict_ι,
        ← Category.assoc (π₀ ∣_ _), morphismRestrict_ι, Category.assoc])
      (isPullback_morphismRestrict pMap U₀)
  have hV_etale : Etale (π₀ ∣_ (pMap ⁻¹ᵁ U₀)) := MorphismProperty.of_isPullback hpb_U0 hψ_etale_U0
  have hV_le_sm : V_𝒞₀ ≤ p₀.smoothLocus := fun z hz ↦ by
    have : Smooth (V_𝒞₀.ι ≫ p₀) := by
      rw [show V_𝒞₀.ι ≫ p₀ = (π₀ ∣_ (pMap ⁻¹ᵁ U₀)) ≫ (pMap ⁻¹ᵁ U₀).ι ≫ pP1 by
        dsimp only [p₀]
        rw [← Category.assoc, ← morphismRestrict_ι π₀ (pMap ⁻¹ᵁ U₀), Category.assoc]]
      have : Smooth pP1 := SmoothOfRelativeDimension.smooth 1 pP1; infer_instance
    have hmem : (⟨z, hz⟩ : V_𝒞₀) ∈ (V_𝒞₀.ι ≫ p₀).smoothLocus := by
      rw [Scheme.Hom.smoothLocus_eq_top]; trivial
    rwa [← Scheme.Hom.preimage_smoothLocus_eq] at hmem
  have hUV_top : U_𝒞₀ ⊔ V_𝒞₀ = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    by_cases h0 : π₀ z ∈ Set.range (projectiveLine.polynomialChartι R_a 0)
    · left; rw [hU_𝒞₀_eq]; change π₀ z ∈ pMap ⁻¹ᵁ D_last
      have hpre := pencilMap_preimage_basicOpen_last K d hd1
      change pMap ⁻¹ᵁ D_last = Proj.basicOpen _ (projectiveLine.coord R_a 0) at hpre
      rw [hpre, ← projectiveLine.opensRange_polynomialChartι R_a 0]; exact h0
    · right; obtain ⟨r, hr⟩ : π₀ z ∈ Set.range (projectiveLine.infinitySection R_a) := by
        rw [projectiveLine.range_infinitySection R_a]; exact h0
      change pMap (π₀ z) ∈ U₀
      rw [← hr, ← Scheme.Hom.comp_apply, infinitySection_comp_pencilMap K d hd1,
        Scheme.Hom.comp_apply, Subsingleton.elim (baseToK r) pt]; exact hpt0_U0
  -- Infinity divisor `E_inf ≅ Y_pt ×_K Spec R_a`: finite, étale, surjective over `Spec R_a`.
  have : IsProper (X ↘ Spec (.of K)) := by rw [← comp_over i_X]; infer_instance
  have : IsProper (Z ↘ Spec (.of K)) := by rw [← comp_over i_Z]; infer_instance
  let i_E := pullback.fst π₀ (projectiveLine.infinitySection R_a)
  let p_E := pullback.snd π₀ (projectiveLine.infinitySection R_a)
  have hE_comp : i_E ≫ p₀ = p_E := by
    dsimp only [p₀, i_E, p_E, pP1]
    rw [← Category.assoc, pullback.condition, Category.assoc, projectiveLine.infinitySection_over,
      Category.comp_id]
  have hpb_E : IsPullback (i_E ≫ f₀) p_E ψ (baseToK ≫ coordPointZero K d) := by
    rw [← infinitySection_comp_pencilMap K d hd1]
    exact ((IsPullback.of_hasPullback π₀ (projectiveLine.infinitySection R_a)).flip.paste_vert
      (IsPullback.of_hasPullback ψ pMap).flip).flip
  have hpb_E_Ypt : IsPullback (hpb_pt.lift (i_E ≫ f₀) (p_E ≫ baseToK)
      (by rw [hpb_E.w, Category.assoc])) p_E (Y_pt ↘ Spec (.of K)) baseToK :=
    IsPullback.of_right (h₁₂ := j_pt) (by simpa only [hpb_pt.lift_fst] using hpb_E)
      (hpb_pt.lift_snd ..) hpb_pt
  have : Etale (Y_pt ↘ Spec (.of K)) :=
    (Etale.iff_smoothOfRelativeDimension_zero _).mpr inferInstance
  have : IsFinite (Y_pt ↘ Spec (.of K)) := MorphismProperty.of_isPullback hpb_pt inferInstance
  have : Surjective (Y_pt ↘ Spec (.of K)) := ⟨fun _ ↦ ⟨Classical.arbitrary _, Subsingleton.elim ..⟩⟩
  have hE_fin : IsFinite (i_E ≫ p₀) :=
    hE_comp.symm ▸ MorphismProperty.of_isPullback hpb_E_Ypt inferInstance
  have hE_etale : Etale (i_E ≫ p₀) :=
    hE_comp.symm ▸ MorphismProperty.of_isPullback hpb_E_Ypt inferInstance
  have hE_surj : Surjective (i_E ≫ p₀) :=
    hE_comp.symm ▸ MorphismProperty.of_isPullback hpb_E_Ypt inferInstance
  have hE_range : Set.range i_E = (U_𝒞₀ : Set 𝒞₀)ᶜ := by
    rw [Scheme.Pullback.range_fst, projectiveLine.range_infinitySection R_a, hU_𝒞₀_eq]
    ext z; change π₀ z ∉ Set.range (projectiveLine.polynomialChartι R_a 0) ↔
      π₀ z ∉ (pMap ⁻¹ᵁ D_last : Set (projectiveLine R_a))
    have hpre := pencilMap_preimage_basicOpen_last K d hd1
    change pMap ⁻¹ᵁ D_last = Proj.basicOpen _ (projectiveLine.coord R_a 0) at hpre
    rw [hpre, ← projectiveLine.opensRange_polynomialChartι R_a 0]; rfl
  -- Boundary divisor `𝒵₀ = Z ×_X 𝒞₀`: contained in `U_𝒞₀` hence affine & finite over `Spec R_a`.
  let 𝒵₀ := pullback i_Z f₀
  let f_Z0 : 𝒵₀ ⟶ Z := pullback.fst i_Z f₀; let j_Z0 : 𝒵₀ ⟶ 𝒞₀ := pullback.snd i_Z f₀
  have hZ0_sub_U : Set.range j_Z0 ⊆ (U_𝒞₀ : Set 𝒞₀) := by
    rintro _ ⟨w, rfl⟩; by_contra hnot
    obtain ⟨e, he⟩ : j_Z0 w ∈ Set.range i_E := hE_range.symm ▸ hnot
    have hfz_pt : f₀ (j_Z0 w) ∈ Set.range j_pt := by
      rw [range_fst_of_isPullback hpb_pt]; change ψ (f₀ (j_Z0 w)) ∈ Set.range (coordPointZero K d)
      rw [← he, ← Scheme.Hom.comp_apply f₀, ← Scheme.Hom.comp_apply i_E, ← Category.assoc, hpb_E.w]
      exact ⟨baseToK (p_E e), rfl⟩
    obtain ⟨y, hy⟩ := hfz_pt
    exact hYpt_avoid_Z y ⟨f_Z0 w, by
      rw [hy, ← Scheme.Hom.comp_apply f_Z0, ← Scheme.Hom.comp_apply j_Z0, pullback.condition]⟩
  have hZ0_fin : IsFinite (j_Z0 ≫ p₀) := by
    let j_Z0_U : 𝒵₀ ⟶ (U_𝒞₀ : Scheme.{u}) :=
      IsOpenImmersion.lift U_𝒞₀.ι j_Z0 (by rw [Scheme.Opens.range_ι]; exact hZ0_sub_U)
    have hcl_U : IsClosedImmersion j_Z0_U := by
      have : IsClosedImmersion (j_Z0_U ≫ U_𝒞₀.ι) := by rw [IsOpenImmersion.lift_fac]; infer_instance
      exact IsClosedImmersion.of_comp j_Z0_U U_𝒞₀.ι
    have : IsAffine (U_𝒞₀ : Scheme.{u}) := hU_aff
    have : IsAffine 𝒵₀ := isAffine_of_isAffineHom j_Z0_U
    exact IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  -- Origin fiber `Y_curve ⟶ 𝒞₀` and `Z_curve ⟶ 𝒵₀`, and Miracle Flatness on both!
  let ev_a0 : R_a →+* K := MvPolynomial.eval (fun _ : Fin (d - 1) ↦ (0 : K))
  let a0 : Spec (.of K) ⟶ Spec (.of R_a) := Spec.map (CommRingCat.ofHom ev_a0)
  let pt_a0 : Spec (.of R_a) := a0 pt
  have ha0_base : a0 ≫ baseToK = 𝟙 (Spec (.of K)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, show ev_a0.comp (algebraMap K R_a) = RingHom.id K
      from RingHom.ext fun c ↦ MvPolynomial.eval_C c, CommRingCat.ofHom_id, Spec.map_id]
  let j_c : Y_curve ⟶ 𝒞₀ := pullback.lift j_curve (π_curve ≫ pencilOriginIncl K d)
    (by rw [Category.assoc, pencilOriginIncl_comp_pencilMap K d hd1]; exact hpb_curve.w)
  have hjc_f : j_c ≫ f₀ = j_curve := pullback.lift_fst ..
  have hπc_over : π_curve ≫ (projectiveLine K ↘ Spec (.of K)) = Y_curve ↘ Spec (.of K) := by
    have hco : coordLineIncl K d hd1 ≫ (projSpace K d ↘ Spec (.of K)) =
        projectiveLine K ↘ Spec (.of K) := by
      rw [← pencilOriginIncl_comp_pencilMap K d hd1, Category.assoc, pencilMap_over K d hd1,
        ← Category.assoc, (isPullback_pencilOriginIncl K d).w, Category.assoc, ha0_base,
        Category.comp_id]
    rw [← hco, ← Category.assoc, ← hpb_curve.w, Category.assoc, comp_over, comp_over]
  have hpb_jc : IsPullback j_c (Y_curve ↘ Spec (.of K)) p₀ a0 := by
    have htop : IsPullback j_c π_curve π₀ (pencilOriginIncl K d) :=
      ((by rw [hjc_f, pencilOriginIncl_comp_pencilMap K d hd1]; exact hpb_curve.flip :
        IsPullback π_curve (j_c ≫ f₀) (pencilOriginIncl K d ≫ pMap) ψ).of_bot
        (pullback.lift_snd ..).symm (IsPullback.of_hasPullback ψ pMap).flip).flip
    rw [← hπc_over]; exact htop.paste_vert (isPullback_pencilOriginIncl K d)
  have hjc_all_sm : ∀ y : Y_curve, j_c y ∈ p₀.smoothLocus := by
    have : Smooth (Y_curve ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
    have : JacobsonSpace Y_curve := LocallyOfFiniteType.jacobsonSpace (Y_curve ↘ Spec (.of K))
    by_contra hnot; push Not at hnot
    obtain ⟨y, hyZ, hy_cl⟩ := nonempty_inter_closedPoints
      (show ((j_c ⁻¹ᵁ p₀.smoothLocus : Set Y_curve)ᶜ).Nonempty from hnot)
      (j_c ⁻¹ᵁ p₀.smoothLocus).isOpen.isClosed_compl.isLocallyClosed
    rcases (hUV_top ▸ trivial : j_c y ∈ U_𝒞₀ ⊔ V_𝒞₀) with hz_U | hz_V
    · refine hyZ (mem_smoothLocus_origin_fiber (r := 1) p₀ f₀ U_𝒞₀ j_c j_curve hjc_f hpb_jc
        hy_cl hz_U (hYc_reg y) ?_)
      have hclX : IsClosed ({j_curve y} : Set X) := by
        rw [← Set.image_singleton]
        exact ‹IsClosedImmersion j_curve›.isClosedEmbedding.isClosedMap _
          (mem_closedPoints_iff.mp hy_cl)
      rw [TauCeti.AlgebraicGeometry.ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed
        (X ↘ Spec (.of K)) hclX, hdimX]; congr 1; omega
    · exact hyZ (hV_le_sm hz_V)
  -- Miracle Flatness on `𝒵₀ ⟶ Spec R_a` along `Z_curve` (`r = 0`).
  let j_Zc0 : Z_curve ⟶ 𝒵₀ := pullback.lift j_Zc (j_Zc_Y ≫ j_c)
    (by rw [Category.assoc, hjc_f, hpb_Zc.w])
  have hpb_jZc0 : IsPullback j_Zc0 (Z_curve ↘ Spec (.of K)) (j_Z0 ≫ p₀) a0 := by
    have hpb_top : IsPullback j_Zc0 j_Zc_Y j_Z0 j_c := by
      have houter : IsPullback j_Zc_Y (j_Zc0 ≫ f_Z0) (j_c ≫ f₀) i_Z := by
        rw [pullback.lift_fst, hjc_f]; exact hpb_Zc.flip
      exact (houter.of_bot (pullback.lift_snd ..).symm (IsPullback.of_hasPullback i_Z f₀).flip).flip
    have hcomp_over : j_Zc_Y ≫ (Y_curve ↘ Spec (.of K)) = Z_curve ↘ Spec (.of K) := by
      rw [← comp_over j_curve, ← Category.assoc, ← hpb_Zc.w, Category.assoc,
        comp_over i_Z, comp_over j_Zc]
    rw [← hcomp_over]; exact hpb_top.paste_vert hpb_jc
  have hjZc0_all_sm : ∀ w : Z_curve, j_Zc0 w ∈ (j_Z0 ≫ p₀).smoothLocus := fun w ↦ by
    have : IsFinite (Z_curve ↘ Spec (.of K)) :=
      MorphismProperty.of_isPullback hpb_jZc0 inferInstance
    have hw_cl : w ∈ closedPoints Z_curve := by
      rw [mem_closedPoints_iff]
      have : IsAffine Z_curve := isAffine_of_isAffineHom (Z_curve ↘ Spec (.of K))
      have hfin_alg :
          ((Scheme.ΓSpecIso (.of K)).inv ≫ (Z_curve ↘ Spec (.of K)).appTop).hom.Finite :=
        (Scheme.Hom.finite_appTop (Z_curve ↘ Spec (.of K))).comp
          (RingHom.Finite.of_surjective _
            (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).2)
      let _ : Algebra K Γ(Z_curve, ⊤) :=
        ((Scheme.ΓSpecIso (.of K)).inv ≫ (Z_curve ↘ Spec (.of K)).appTop).hom.toAlgebra
      have : Module.Finite K Γ(Z_curve, ⊤) := RingHom.finite_algebraMap.mp hfin_alg
      let q : PrimeSpectrum Γ(Z_curve, ⊤) := Z_curve.isoSpec.hom w
      have hq_cl : IsClosed ({q} : Set (Spec (.of Γ(Z_curve, ⊤)))) :=
        (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).mpr
          ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
            ((Algebra.IsIntegral.isField_iff_isField (R := K) (S := Γ(Z_curve, ⊤) ⧸ q.asIdeal)
              (FaithfulSMul.algebraMap_injective K _)).mp (Field.toIsField K)))
      rw [show ({w} : Set Z_curve) = Z_curve.isoSpec.hom ⁻¹' ({q} : Set _) by
        ext u; exact ⟨fun h ↦ h ▸ rfl, fun h ↦ (Scheme.homeoOfIso Z_curve.isoSpec).injective h⟩]
      exact hq_cl.preimage Z_curve.isoSpec.hom.continuous
    have hU_Z0 : IsOpenImmersion ((⊤ : 𝒵₀.Opens).ι ≫ f_Z0) := by
      have : IsOpenImmersion f_Z0 := by
        let j_Z0_U : 𝒵₀ ⟶ (U_𝒞₀ : Scheme.{u}) :=
          IsOpenImmersion.lift U_𝒞₀.ι j_Z0 (by rw [Scheme.Opens.range_ι]; exact hZ0_sub_U)
        have hjU_fac : j_Z0_U ≫ U_𝒞₀.ι = j_Z0 := IsOpenImmersion.lift_fac ..
        have hpb_Z : IsPullback f_Z0 j_Z0_U i_Z (U_𝒞₀.ι ≫ f₀) :=
          IsPullback.of_isLimit (PullbackCone.isLimitAux'
            (PullbackCone.mk f_Z0 j_Z0_U (by
              rw [← Category.assoc j_Z0_U, hjU_fac]; exact pullback.condition))
            fun s ↦ ⟨pullback.lift s.fst (s.snd ≫ U_𝒞₀.ι)
                (by rw [Category.assoc]; exact s.condition),
              pullback.lift_fst ..,
              (cancel_mono U_𝒞₀.ι).mp (by
                change (pullback.lift s.fst (s.snd ≫ U_𝒞₀.ι) _ ≫ j_Z0_U) ≫ U_𝒞₀.ι = _
                rw [Category.assoc, hjU_fac, pullback.lift_snd]),
              fun {l} hl1 hl2 ↦ @pullback.hom_ext _ _ _ _ _ i_Z f₀ _ _ l _
                (hl1.trans (pullback.lift_fst ..).symm)
                (by rw [pullback.lift_snd, show pullback.snd i_Z f₀ = j_Z0_U ≫ U_𝒞₀.ι from
                  hjU_fac.symm, ← Category.assoc]; exact congrArg (· ≫ U_𝒞₀.ι) hl2)⟩)
        exact MorphismProperty.of_isPullback hpb_Z.flip hU_openImm
      infer_instance
    refine mem_smoothLocus_origin_fiber (r := 0) (j_Z0 ≫ p₀) f_Z0 ⊤ j_Zc0 j_Zc
      (pullback.lift_fst ..) hpb_jZc0 hw_cl trivial (hZc_reg w) ?_
    have hclZ : IsClosed ({j_Zc w} : Set Z) := by
      rw [← Set.image_singleton]
      exact ‹IsClosedImmersion j_Zc›.isClosedEmbedding.isClosedMap _ (mem_closedPoints_iff.mp hw_cl)
    simpa only [add_zero] using hZ_dim (j_Zc w) hclZ
  -- Form the open base `B_good ∋ pt_a0` where both `p₀` and `j_Z0 ≫ p₀` are smooth.
  let B_good : (Spec (.of R_a)).Opens :=
    ⟨(p₀ '' (p₀.smoothLocus : Set 𝒞₀)ᶜ)ᶜ ∩ ((j_Z0 ≫ p₀) '' ((j_Z0 ≫ p₀).smoothLocus : Set 𝒵₀)ᶜ)ᶜ,
      (p₀.isClosedMap _ p₀.smoothLocus.isOpen.isClosed_compl).isOpen_compl.inter
        ((j_Z0 ≫ p₀).isClosedMap _ (j_Z0 ≫ p₀).smoothLocus.isOpen.isClosed_compl).isOpen_compl⟩
  have hpta0_B : pt_a0 ∈ B_good := by
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hz_not, hpz⟩
      obtain ⟨y, rfl⟩ : z ∈ Set.range j_c := (range_fst_of_isPullback hpb_jc).symm ▸ ⟨pt, hpz.symm⟩
      exact hz_not (hjc_all_sm y)
    · rintro ⟨w, hw_not, hpw⟩
      obtain ⟨u, rfl⟩ : w ∈ Set.range j_Zc0 :=
        (range_fst_of_isPullback hpb_jZc0).symm ▸ ⟨pt, hpw.symm⟩
      exact hw_not (hjZc0_all_sm u)
  have hB_sm : p₀ ⁻¹ᵁ B_good ≤ p₀.smoothLocus := fun z hz ↦ by by_contra h; exact hz.1 ⟨z, h, rfl⟩
  have hB_Zsm : (j_Z0 ≫ p₀) ⁻¹ᵁ B_good ≤ (j_Z0 ≫ p₀).smoothLocus := fun w hw ↦ by
    by_contra h; exact hw.2 ⟨w, h, rfl⟩
  have hsm_of_le : ∀ {A : Scheme.{u}} (q : A ⟶ Spec (.of R_a)) [LocallyOfFinitePresentation q],
      q ⁻¹ᵁ B_good ≤ q.smoothLocus → Smooth (q ∣_ B_good) := fun {A} q _ hle ↦ by
    have : Smooth ((q ∣_ B_good) ≫ B_good.ι) := by
      rw [morphismRestrict_ι, ← A.homOfLE_ι hle, Category.assoc]; infer_instance
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, eq_top_iff]; intro z _
    have hmem : z ∈ ((q ∣_ B_good) ≫ B_good.ι).smoothLocus := by
      rw [Scheme.Hom.smoothLocus_eq_top]; trivial
    rw [Scheme.Hom.mem_smoothLocus, Scheme.Hom.stalkMap_comp] at hmem
    have : IsIso (B_good.ι.stalkMap ((q ∣_ B_good) z)) :=
      ((IsOpenImmersion.iff_isIso_stalkMap (f := B_good.ι)).mp inferInstance).2 _
    exact (Scheme.Hom.mem_smoothLocus ..).mpr
      ((RingHom.FormallySmooth.respectsIso.cancel_left_isIso _ _).mp hmem)
  have hpB_sm : Smooth (p₀ ∣_ B_good) := hsm_of_le p₀ hB_sm
  have hZB_etale : Etale ((j_Z0 ≫ p₀) ∣_ B_good) :=
    have : Smooth ((j_Z0 ≫ p₀) ∣_ B_good) := hsm_of_le (j_Z0 ≫ p₀) hB_Zsm
    have : IsFinite ((j_Z0 ≫ p₀) ∣_ B_good) :=
      MorphismProperty.of_isPullback (isPullback_morphismRestrict (j_Z0 ≫ p₀) B_good).flip
        inferInstance
    etale_of_isFinite_of_smooth _
  -- Integrality and `SmoothOfRelativeDimension 1` of `p₀ ∣_ B_good`.
  let 𝒞_B : Scheme.{u} := (p₀ ⁻¹ᵁ B_good : Scheme.{u})
  let U_B : 𝒞_B.Opens := (p₀ ⁻¹ᵁ B_good).ι ⁻¹ᵁ U_𝒞₀
  have hUB_openImm : IsOpenImmersion (U_B.ι ≫ (p₀ ⁻¹ᵁ B_good).ι ≫ f₀) := by
    rw [show U_B.ι ≫ (p₀ ⁻¹ᵁ B_good).ι ≫ f₀ = ((p₀ ⁻¹ᵁ B_good).ι ∣_ U_𝒞₀) ≫ (U_𝒞₀.ι ≫ f₀) by
      rw [← Category.assoc, ← Category.assoc, morphismRestrict_ι]]; infer_instance
  have hUB_dense : Dense (U_B : Set 𝒞_B) := dense_iff_inter_open.mpr fun O hO hOne ↦ by
    obtain ⟨z, hzO⟩ := hOne
    rcases (hUV_top ▸ trivial : (p₀ ⁻¹ᵁ B_good).ι z ∈ U_𝒞₀ ⊔ V_𝒞₀) with hzU | hzV
    · exact ⟨z, hzO, hzU⟩
    · let O' : Set (V_𝒞₀ : Scheme.{u}) := V_𝒞₀.ι ⁻¹' ((p₀ ⁻¹ᵁ B_good).ι '' O)
      have hmap_open : IsOpenMap (V_𝒞₀.ι ≫ π₀) := by
        rw [show V_𝒞₀.ι ≫ π₀ = (π₀ ∣_ (pMap ⁻¹ᵁ U₀)) ≫ (pMap ⁻¹ᵁ U₀).ι by
          rw [morphismRestrict_ι]]
        have : UniversallyOpen ((π₀ ∣_ (pMap ⁻¹ᵁ U₀)) ≫ (pMap ⁻¹ᵁ U₀).ι) := inferInstance
        exact Scheme.Hom.isOpenMap _
      obtain ⟨w, hw_img, hw_chart⟩ := (dense_iff_inter_open.mp
        (IsDominant.denseRange (f := projectiveLine.polynomialChartι R_a 0)))
          ((V_𝒞₀.ι ≫ π₀) '' O')
          (hmap_open _ (((p₀ ⁻¹ᵁ B_good).ι.isOpenEmbedding.isOpenMap _ hO).preimage
            V_𝒞₀.ι.continuous))
          ⟨(V_𝒞₀.ι ≫ π₀) ⟨(p₀ ⁻¹ᵁ B_good).ι z, hzV⟩, ⟨(p₀ ⁻¹ᵁ B_good).ι z, hzV⟩,
            ⟨z, hzO, rfl⟩, rfl⟩
      obtain ⟨v, hvO', rfl⟩ := hw_img; obtain ⟨z', hz'O, hz'eq⟩ := hvO'
      refine ⟨z', hz'O, ?_⟩
      change (p₀ ⁻¹ᵁ B_good).ι z' ∈ U_𝒞₀; rw [hU_𝒞₀_eq]
      change π₀ ((p₀ ⁻¹ᵁ B_good).ι z') ∈ pMap ⁻¹ᵁ D_last
      rw [hz'eq, pencilMap_preimage_basicOpen_last K d hd1,
        ← projectiveLine.opensRange_polynomialChartι R_a 0]; exact hw_chart
  have h𝒞_int : IsIntegral 𝒞_B := by
    have : Smooth baseToK := by
      rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
      exact RingHom.smooth_algebraMap.mpr inferInstance
    have : IsRegular 𝒞_B := ⟨fun z ↦ isRegularLocalRing_stalk_of_smooth
      ((p₀ ∣_ B_good) ≫ B_good.ι ≫ baseToK) z⟩
    have : IsReduced 𝒞_B := inferInstance
    have hCB_ne : Nonempty 𝒞_B := ⟨⟨σ₀ pt_a0, by
      change p₀ (σ₀ pt_a0) ∈ B_good; rw [← Scheme.Hom.comp_apply, hσ₀_p]; exact hpta0_B⟩⟩
    have hUB_irr : IsIrreducible (U_B : Set 𝒞_B) := ⟨hUB_dense.nonempty, fun s t hs ht hns hnt ↦ by
      let g := U_B.ι ≫ (p₀ ⁻¹ᵁ B_good).ι ≫ f₀
      obtain ⟨u₁, hu₁U, hu₁s⟩ := hns; obtain ⟨u₂, hu₂U, hu₂t⟩ := hnt
      obtain ⟨_, -, ⟨a₁, ha₁s, ha₁eq⟩, ⟨a₂, ha₂t, ha₂eq⟩⟩ :=
        PreirreducibleSpace.isPreirreducible_univ (g '' (U_B.ι ⁻¹' s)) (g '' (U_B.ι ⁻¹' t))
          (hUB_openImm.base_open.isOpenMap _ (hs.preimage U_B.ι.continuous))
          (hUB_openImm.base_open.isOpenMap _ (ht.preimage U_B.ι.continuous))
          ⟨g ⟨u₁, hu₁U⟩, trivial, ⟨u₁, hu₁U⟩, hu₁s, rfl⟩
          ⟨g ⟨u₂, hu₂U⟩, trivial, ⟨u₂, hu₂U⟩, hu₂t, rfl⟩
      have ha : a₁ = a₂ := hUB_openImm.base_open.injective (ha₁eq.trans ha₂eq.symm)
      subst ha; exact ⟨a₁.1, a₁.2, ha₁s, ha₂t⟩⟩
    have huniv : IsIrreducible (Set.univ : Set 𝒞_B) := hUB_dense.closure_eq ▸ hUB_irr.closure
    rw [isIntegral_iff_irreducibleSpace_and_isReduced]
    exact ⟨{ toPreirreducibleSpace := ⟨huniv.isPreirreducible⟩, toNonempty := hCB_ne },
      inferInstance⟩
  have h𝒞_sm1 : SmoothOfRelativeDimension 1 (p₀ ∣_ B_good) := by
    have hYc_ne : Nonempty Y_curve := by
      obtain ⟨y⟩ := ‹Nonempty Y_pt›
      have hmem : j_pt y ∈ Set.range j_curve := by
        have : j_pt y ∈ (((coordLineIncl K d hd1).ker.comap ψ).support : Set X) := by
          rw [Scheme.IdealSheafData.support_comap]
          have hcl_l : IsClosedImmersion (coordLineIncl K d hd1) := inferInstance
          change ψ (j_pt y) ∈ ((coordLineIncl K d hd1).ker.support : Set (projSpace K d))
          rw [← Scheme.Hom.comp_apply, hpb_pt.w, Scheme.Hom.comp_apply,
            Subsingleton.elim ((Y_pt ↘ Spec (.of K)) y) pt, Scheme.Hom.support_ker,
            hcl_l.isClosedEmbedding.isClosed_range.closure_eq]
          exact ⟨projectiveLine.infinitySection K pt, by
            rw [← Scheme.Hom.comp_apply, infinitySection_comp_coordLineIncl]⟩
        rwa [hker_curve_eq, Scheme.Hom.support_ker,
          ‹IsClosedImmersion j_curve›.isClosedEmbedding.isClosed_range.closure_eq] at this
      exact let ⟨yc, _⟩ := hmem; ⟨yc⟩
    let j_cB : Y_curve ⟶ 𝒞_B := IsOpenImmersion.lift (p₀ ⁻¹ᵁ B_good).ι j_c (by
      rintro _ ⟨y, rfl⟩; rw [Scheme.Opens.range_ι]
      change p₀ (j_c y) ∈ B_good; rw [← Scheme.Hom.comp_apply, hpb_jc.w, Scheme.Hom.comp_apply,
        Subsingleton.elim ((Y_curve ↘ Spec (.of K)) y) pt]; exact hpta0_B)
    let a0_B : Spec (.of K) ⟶ (B_good : Scheme.{u}) := IsOpenImmersion.lift B_good.ι a0 (by
      rintro _ ⟨t, rfl⟩; rw [Scheme.Opens.range_ι, Subsingleton.elim t pt]; exact hpta0_B)
    have hpb_jcB : IsPullback j_cB (Y_curve ↘ Spec (.of K)) (p₀ ∣_ B_good) a0_B := by
      have hjB_fac : j_cB ≫ (p₀ ⁻¹ᵁ B_good).ι = j_c := IsOpenImmersion.lift_fac ..
      have haB_fac : a0_B ≫ B_good.ι = a0 := IsOpenImmersion.lift_fac ..
      have houter : IsPullback (Y_curve ↘ Spec (.of K)) (j_cB ≫ (p₀ ⁻¹ᵁ B_good).ι)
          (a0_B ≫ B_good.ι) p₀ := by rw [hjB_fac, haB_fac]; exact hpb_jc.flip
      exact (houter.of_bot (by
        rw [← cancel_mono B_good.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
          ← Category.assoc j_cB, hjB_fac, haB_fac, hpb_jc.w])
        (isPullback_morphismRestrict p₀ B_good)).flip
    exact smoothOfRelativeDimension_of_smooth_of_connected (p₀ ∣_ B_good) hpb_jcB
  exact ⟨⟨L, hL_deg, hbp, ψ, hψ_over, hψ_fin, hψ_pre, hψ_sec, y₀_X, hy₀_over, hy₀_ψ, B_good,
    hpta0_B, hB_sm, h𝒞_int, h𝒞_sm1, hU_aff, hU_openImm, hE_fin, hE_etale, hE_surj, hE_range,
    hZ0_sub_U, hZ0_fin, hZB_etale, j_c, hjc_f, hpb_jc⟩⟩

end QuadricPencilFamily

end PaperLib.AlgebraicGeometry.Cohomology.Etale
