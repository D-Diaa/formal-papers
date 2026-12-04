module

public import PaperLib.AlgebraicGeometry.Singularity.Surface.StrictTransformRegularity

import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.LocalizationLocalization
import TauCeti.RingTheory.RegularLocalRing.Normal

/-!
# Normalization Identification for the Strict Transform

Given a good resolution `R : GoodSurfaceResolution ι` of a normal complex surface singularity
`(X, o)` and a nonzero regular function `f ∈ Γ(X, ⊤)` vanishing at `o` such that the local
curve ring `C_o = O_{X, o} / (f)` is reduced and `R` is an embedded good resolution of `{f = 0}`,
this module proves that the localized global-section ring `B_o` of the strict transform subscheme
`\widetilde{C}` is a regular ring whose maximal ideals all have height `1`, and identifies `B_o`
with the normalization `\widetilde{O_{C, o}}` of `C_o` in its total ring of fractions.

## Main declarations

* `PaperLib.AlgebraicGeometry.isRegularRing_and_maximal_dim_one_strictTransformLoc`: the
  localization `B_o` of `\Gamma(\widetilde{C}, \mathcal{O}_{\widetilde{C}})` at
  `\mathfrak{m}_{X, o}` is a regular ring whose maximal ideals all have height `1`.
* `PaperLib.AlgebraicGeometry.strictTransformLocAlgEquivNormalization`: `C_o`-algebra isomorphism
  `B_o ≃ₐ[C_o] integralClosure C_o (Localization (nonZeroDivisors C_o))`.
* `PaperLib.AlgebraicGeometry.strictTransformLocCokerEquivNormalizationCoker`: the induced
  `ℂ`-linear equivalence between `B_o / C_o` and `\widetilde{O_{C, o}} / O_{C, o}`.

## References

* H. Hironaka, *On the arithmetic genera and the effective genera of algebraic curves*, Mem. Coll.
  Sci. Univ. Kyoto Ser. A Math. 30 (1957), 177–195, doi:10.1215/kjm/1250777055.
* H. Matsumura, *Commutative Ring Theory*, Cambridge Univ. Press, 1986, Theorem 23.7.
* A. Némethi, *Normal Surface Singularities*, Springer, Cham, 2022, Example 6.3.8,
  doi:10.1007/978-3-031-06753-2.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite Order TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.SmoothPair

namespace PaperLib.AlgebraicGeometry

noncomputable section

section NormalizationIdentification

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (R : GoodSurfaceResolution ι)
  {f : Γ(R.base, ⊤)} (hf : f ≠ 0)

/-- On an affine scheme, `primeIdealOf` for the top affine open agrees with `isoSpec`. -/
private lemma primeIdealOf_top_eq_isoSpec (X : Scheme) [IsAffine X] (z : X) :
    ((isAffineOpen_top X).primeIdealOf ⟨z, trivial⟩).asIdeal = (X.isoSpec.hom z).asIdeal := by
  rw [(isAffineOpen_top X).primeIdealOf_eq_map_closedPoint, Scheme.isoSpec_hom,
    Scheme.toSpecΓ_apply]
  rfl

/-- Transport `Localization.AtPrime` along an equality of prime ideals. -/
private noncomputable def localizationAtPrimeEquivOfEq {R : Type*} [CommRing R]
    {P Q : Ideal R} [P.IsPrime] [Q.IsPrime] (h : P = Q) :
    Localization.AtPrime P ≃+* Localization.AtPrime Q := by
  subst h
  exact RingEquiv.refl _

/-- The localization `B_o` of `\Gamma(\widetilde{C}, \mathcal{O}_{\widetilde{C}})` at
`\mathfrak{m}_{X, o}` is a regular ring, and every maximal ideal of `B_o` has height `1`. -/
theorem isRegularRing_and_maximal_dim_one_strictTransformLoc
    (hf_mem : f ∈ (R.base.isoSpec.hom R.singularity).asIdeal)
    (hred : let m := (R.base.isoSpec.hom R.singularity).asIdeal
      have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
      _root_.IsReduced (Localization.AtPrime m ⧸
        Ideal.span {algebraMap Γ(R.base, ⊤) (Localization.AtPrime m) f}))
    (hE_nc : (Scheme.IdealSheafData.vanishingIdeal
      ⟨R.morphism ⁻¹' {R.singularity},
        R.singularity_isClosed.preimage R.morphism.continuous⟩).IsNormalCrossings ℂ)
    (htot_nc : ((Scheme.IdealSheafData.vanishingIdeal
      ⟨R.morphism ⁻¹' {R.singularity},
        R.singularity_isClosed.preimage R.morphism.continuous⟩ *
      ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})).comap R.morphism)).radical
      ).IsNormalCrossings ℂ) :
    let m := (R.base.isoSpec.hom R.singularity).asIdeal
    have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
    let Bo := Localization (m.primeCompl.map (strictTransformMorphism R hf).appTop.hom)
    IsRegularRing Bo ∧
      ∀ (Q : Ideal Bo) [Q.IsMaximal], ringKrullDim (Localization.AtPrime Q) = 1 := by
  intro m hm_prime Bo
  let B := Γ(strictTransformSubscheme R hf, ⊤)
  let S_B : Submonoid B := m.primeCompl.map (strictTransformMorphism R hf).appTop.hom
  let _ : Algebra Γ(R.base, ⊤) B := (strictTransformMorphism R hf).appTop.hom.toAlgebra
  have : IsNoetherianRing Γ(R.base, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top R.base⟩
  have hfinB_top : Module.Finite Γ(R.base, ⊤) B :=
    moduleFinite_strictTransformGlobalSections R hf
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing Γ(R.base, ⊤) B
  have : IsNoetherianRing Bo := IsLocalization.isNoetherianRing S_B _ inferInstance
  -- Helper: any prime `Q` of `Bo` corresponds to a point `x : C̃` whose image specializes to
  -- `R.singularity`, with `Localization.AtPrime Q ≃+* O_{C̃, x}`.
  have hQ_point : ∀ (Q : Ideal Bo) [Q.IsPrime],
      ∃ x : strictTransformSubscheme R hf,
        strictTransformMorphism R hf x ⤳ R.singularity ∧
        (Q.IsMaximal → strictTransformMorphism R hf x = R.singularity) ∧
        Nonempty (Localization.AtPrime Q ≃+*
          (strictTransformSubscheme R hf).presheaf.stalk x) := by
    intro Q hQ
    let q : Ideal B := Q.comap (algebraMap B Bo)
    have hq_prime : q.IsPrime := Ideal.IsPrime.comap _
    have hq_disj : Disjoint (S_B : Set B) q :=
      ((IsLocalization.isPrime_iff_isPrime_disjoint S_B Bo Q).mp hQ).2
    have hcomap_le_m : q.comap (strictTransformMorphism R hf).appTop.hom ≤ m := by
      intro r hr
      by_contra hnot
      exact Set.disjoint_left.mp hq_disj ⟨r, hnot, rfl⟩ hr
    let pt : Spec B := ⟨q, hq_prime⟩
    let x : strictTransformSubscheme R hf :=
      (strictTransformSubscheme R hf).isoSpec.inv pt
    have hx_iso : (strictTransformSubscheme R hf).isoSpec.hom x = pt := by
      dsimp only [x]
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
      rfl
    have hnat : Spec.map (strictTransformMorphism R hf).appTop
        ((strictTransformSubscheme R hf).isoSpec.hom x) =
        R.base.isoSpec.hom (strictTransformMorphism R hf x) := by
      have h := congrArg
        (fun φ : strictTransformSubscheme R hf ⟶ Spec Γ(R.base, ⊤) ↦ φ x)
        (Scheme.isoSpec_hom_naturality (strictTransformMorphism R hf))
      simpa only [Scheme.Hom.comp_apply] using h
    have hspec_x : strictTransformMorphism R hf x ⤳ R.singularity := by
      have hspec_q : Spec.map (strictTransformMorphism R hf).appTop pt ⤳
          R.base.isoSpec.hom R.singularity :=
        (PrimeSpectrum.le_iff_specializes _ _).mp hcomap_le_m
      have hspec_iso : R.base.isoSpec.hom (strictTransformMorphism R hf x) ⤳
          R.base.isoSpec.hom R.singularity := by
        rw [← hnat, hx_iso]; exact hspec_q
      have h1 : R.base.isoSpec.inv (R.base.isoSpec.hom (strictTransformMorphism R hf x)) =
          strictTransformMorphism R hf x := by
        rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl
      have h2 : R.base.isoSpec.inv (R.base.isoSpec.hom R.singularity) = R.singularity := by
        rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl
      rw [← h1, ← h2]
      exact hspec_iso.map R.base.isoSpec.inv.continuous
    let U_top : (strictTransformSubscheme R hf).affineOpens := ⟨⊤, isAffineOpen_top _⟩
    let _ :=
      (strictTransformSubscheme R hf).presheaf.algebra_section_stalk (⟨x, trivial⟩ : U_top.1)
    have := U_top.2.isLocalization_stalk (⟨x, trivial⟩ : U_top.1)
    have hq_eq : (U_top.2.primeIdealOf ⟨x, trivial⟩).asIdeal = q :=
      (primeIdealOf_top_eq_isoSpec (strictTransformSubscheme R hf) x).trans
        (congrArg PrimeSpectrum.asIdeal hx_iso)
    let e_Qx : Localization.AtPrime Q ≃+* (strictTransformSubscheme R hf).presheaf.stalk x :=
      (IsLocalization.localizationLocalizationAtPrimeIsoLocalization S_B Q).symm.toRingEquiv.trans
        ((localizationAtPrimeEquivOfEq hq_eq.symm).trans
          (IsLocalization.algEquiv
            (U_top.2.primeIdealOf ⟨x, trivial⟩).asIdeal.primeCompl _ _).toRingEquiv)
    refine ⟨x, hspec_x, fun hQ_max ↦ ?_, ⟨e_Qx⟩⟩
    -- If `Q` is maximal in `Bo`, since `Bo` is integral over `Localization.AtPrime m`,
    -- `Q.comap (strictTransformLocMap R hf)` is maximal in `Localization.AtPrime m`, hence
    -- `q.comap π_C.appTop = m`, so `strictTransformMorphism R hf x = R.singularity`.
    let _ : Algebra (Localization.AtPrime m) Bo := (strictTransformLocMap R hf).toAlgebra
    have hfinBo : Module.Finite (Localization.AtPrime m) Bo := by
      let _ := Classical.decEq Bo
      obtain ⟨s, hs⟩ := hfinB_top.fg_top
      refine Module.finite_def.mpr ⟨s.image (algebraMap B Bo), ?_⟩
      rw [eq_top_iff]
      intro y _
      obtain ⟨⟨b, ⟨_, t, ht, rfl⟩⟩, hy⟩ := IsLocalization.surj S_B y
      have hb_mem : b ∈ Submodule.span Γ(R.base, ⊤) (s : Set B) := by rw [hs]; trivial
      obtain ⟨c, _, hc_sum⟩ := Submodule.mem_span_finset.mp hb_mem
      have hy_eq : y = ∑ g ∈ s,
          (Localization.mk (c g) ⟨t, ht⟩ : Localization.AtPrime m) • algebraMap B Bo g := by
        have hu : IsUnit (algebraMap B Bo ((strictTransformMorphism R hf).appTop t)) :=
          IsLocalization.map_units Bo (⟨_, t, ht, rfl⟩ : S_B)
        apply hu.mul_right_cancel
        rw [hy, Finset.sum_mul, ← hc_sum, map_sum]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        have hlift : strictTransformLocMap R hf (Localization.mk (c g) ⟨t, ht⟩) *
            algebraMap B Bo ((strictTransformMorphism R hf).appTop t) =
            algebraMap B Bo ((strictTransformMorphism R hf).appTop (c g)) :=
          strictTransformLocMap_mk_mul R hf (c g) t ht
        change algebraMap B Bo ((strictTransformMorphism R hf).appTop (c g) * g) =
          (strictTransformLocMap R hf (Localization.mk (c g) ⟨t, ht⟩) *
            algebraMap B Bo g) * algebraMap B Bo ((strictTransformMorphism R hf).appTop t)
        rw [mul_right_comm, hlift, map_mul]
      rw [hy_eq]
      refine Submodule.sum_mem _ fun g hg ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span (Finset.mem_image_of_mem _ hg)
    have hintBo : Algebra.IsIntegral (Localization.AtPrime m) Bo := inferInstance
    have hP_max : (Q.under (Localization.AtPrime m)).IsMaximal :=
      Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := Localization.AtPrime m) Q
    have hP_eq : Q.under (Localization.AtPrime m) =
        IsLocalRing.maximalIdeal (Localization.AtPrime m) :=
      IsLocalRing.eq_maximalIdeal hP_max
    have hq_under : q.comap (strictTransformMorphism R hf).appTop.hom = m := by
      have h1 : (Q.under (Localization.AtPrime m)).under Γ(R.base, ⊤) = m := by
        rw [hP_eq, IsLocalization.AtPrime.under_maximalIdeal (S := Localization.AtPrime m) m]
      rw [← h1]
      ext r
      simp only [Ideal.mem_comap, q]
      change (algebraMap B Bo ((strictTransformMorphism R hf).appTop r) ∈ Q) ↔
        strictTransformLocMap R hf (algebraMap Γ(R.base, ⊤) (Localization.AtPrime m) r) ∈ Q
      rw [strictTransformLocMap_algebraMap R hf r]
    apply R.base.isoSpec.hom.homeomorph.injective
    change R.base.isoSpec.hom (strictTransformMorphism R hf x) = R.base.isoSpec.hom R.singularity
    rw [← hnat, hx_iso]
    exact PrimeSpectrum.ext hq_under
  refine ⟨isRegularRing_iff.mpr fun Q hQ ↦ ?_, fun Q hQ_max ↦ ?_⟩
  · obtain ⟨x, hspec_x, _, ⟨e_Qx⟩⟩ := hQ_point Q
    by_cases hx : strictTransformMorphism R hf x = R.singularity
    · have hreg := (isRegularLocalRing_and_dim_one_stalk_strictTransformSubscheme_of_eq R hf
        hred hE_nc htot_nc x hx).1
      exact IsRegularLocalRing.of_ringEquiv e_Qx.symm
    · have hreg := isRegularLocalRing_stalk_strictTransformSubscheme_of_ne R hf hf_mem
        hred x hspec_x hx
      exact IsRegularLocalRing.of_ringEquiv e_Qx.symm
  · obtain ⟨x, _, hx_eq, ⟨e_Qx⟩⟩ := hQ_point Q
    have hdim := (isRegularLocalRing_and_dim_one_stalk_strictTransformSubscheme_of_eq R hf
      hred hE_nc htot_nc x (hx_eq hQ_max)).2
    rw [ringKrullDim_eq_of_ringEquiv e_Qx, hdim]

/-- Abstract normalization identification: if `C →+* B` is an injective integral extension into an
integrally closed ring `B` sending non-zero-divisors to non-zero-divisors, and every element of `B`
can be cleared into `C` by a non-zero-divisor of `C`, then `B ≃ₐ[C] integralClosure C Frac(C)`. -/
private def algEquivIntegralClosureOfClear {C B : Type*} [CommRing C] [CommRing B] [Algebra C B]
    [IsIntegrallyClosed B]
    (h_inj : Function.Injective (algebraMap C B))
    (h_int : Algebra.IsIntegral C B)
    (h_nzd : ∀ d ∈ nonZeroDivisors C, algebraMap C B d ∈ nonZeroDivisors B)
    (h_clear : ∀ b : B, ∃ (d : nonZeroDivisors C) (c : C),
      algebraMap C B d.1 * b = algebraMap C B c) :
    B ≃ₐ[C] integralClosure C (Localization (nonZeroDivisors C)) := by
  let K_C := Localization (nonZeroDivisors C)
  let K_B := Localization (nonZeroDivisors B)
  let ψ : K_C →+* K_B :=
    IsLocalization.map (M := nonZeroDivisors C) (T := nonZeroDivisors B)
      K_B (algebraMap C B) (fun d hd ↦ h_nzd d hd)
  have hψ_bij : Function.Bijective ψ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      induction x using Localization.induction_on with
      | H p =>
          rcases p with ⟨c, d⟩
          have hmap : ψ (Localization.mk c d) =
              Localization.mk (algebraMap C B c) ⟨algebraMap C B d.1, h_nzd d.1 d.2⟩ := by
            rw [Localization.mk_eq_mk', Localization.mk_eq_mk']
            exact IsLocalization.map_mk' (M := nonZeroDivisors C) (T := nonZeroDivisors B)
              (S := K_C) (Q := K_B) (g := algebraMap C B) (hy := fun x hx ↦ h_nzd x hx) c d
          rw [hmap] at hx
          have h0 : algebraMap B K_B (algebraMap C B c) = 0 := by
            have hspec :=
              IsLocalization.mk'_spec' K_B (algebraMap C B c) ⟨algebraMap C B d.1, h_nzd d.1 d.2⟩
            rw [← Localization.mk_eq_mk', hx, mul_zero] at hspec
            exact hspec.symm
          have hφc0 : algebraMap C B c = 0 := IsLocalization.injective K_B (le_refl _)
            (h0.trans (map_zero _).symm)
          have hc0 : c = 0 := h_inj (hφc0.trans (map_zero _).symm)
          rw [hc0, Localization.mk_zero]
    · intro z
      induction z using Localization.induction_on with
      | H p =>
          rcases p with ⟨b, ⟨t, ht⟩⟩
          obtain ⟨⟨d₁, hd₁⟩, c₁, h1⟩ := h_clear b
          obtain ⟨⟨d₂, hd₂⟩, c₂, h2⟩ := h_clear t
          have hc₂_nzd : c₂ ∈ nonZeroDivisors C := by
            rw [mem_nonZeroDivisors_iff_left]
            intro u hu
            have hprod_nzd : algebraMap C B c₂ ∈ nonZeroDivisors B := by
              rw [← h2]
              exact Submonoid.mul_mem _ (h_nzd d₂ hd₂) ht
            have h0 : algebraMap C B c₂ * algebraMap C B u = 0 := by
              rw [← map_mul, hu, map_zero]
            exact h_inj (((mem_nonZeroDivisors_iff_left.mp hprod_nzd) (algebraMap C B u) h0).trans
              (map_zero _).symm)
          refine ⟨Localization.mk (c₁ * d₂)
            ⟨d₁ * c₂, Submonoid.mul_mem _ hd₁ hc₂_nzd⟩, ?_⟩
          rw [Localization.mk_eq_mk', Localization.mk_eq_mk',
            IsLocalization.map_mk' (M := nonZeroDivisors C) (T := nonZeroDivisors B)
              (S := K_C) (Q := K_B) (g := algebraMap C B) (hy := fun x hx ↦ h_nzd x hx),
            IsLocalization.mk'_eq_iff_eq]
          congr 1
          change t * algebraMap C B (c₁ * d₂) = algebraMap C B (d₁ * c₂) * b
          rw [map_mul, map_mul]
          calc
            t * (algebraMap C B c₁ * algebraMap C B d₂) =
                algebraMap C B c₁ * (algebraMap C B d₂ * t) := by ring
            _ = algebraMap C B c₁ * algebraMap C B c₂ := by rw [h2]
            _ = (algebraMap C B d₁ * b) * algebraMap C B c₂ := by rw [h1]
            _ = algebraMap C B d₁ * algebraMap C B c₂ * b := by ring
  let e_K : K_C ≃+* K_B := RingEquiv.ofBijective ψ hψ_bij
  let j : B →ₐ[C] K_C :=
    { toRingHom := e_K.symm.toRingHom.comp (algebraMap B K_B)
      commutes' := fun c ↦ by
        apply e_K.injective
        change e_K (e_K.symm (algebraMap B K_B (algebraMap C B c))) = ψ (algebraMap C K_C c)
        rw [e_K.apply_symm_apply]
        exact (IsLocalization.map_eq _ c).symm }
  have hj_inj : Function.Injective j :=
    e_K.symm.injective.comp (IsLocalization.injective K_B (le_refl _))
  have hj_mem : ∀ b : B, j b ∈ integralClosure C K_C := fun b ↦
    IsIntegral.map j (h_int.isIntegral b)
  let g : B →ₐ[C] integralClosure C K_C := j.codRestrict (integralClosure C K_C) hj_mem
  have hg_bij : Function.Bijective g := by
    refine ⟨fun b₁ b₂ h ↦ hj_inj (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ ?_⟩
    have hx_int_C : IsIntegral C (e_K x) := by
      let e_K_alg : K_C →ₐ[C] K_B :=
        { toRingHom := e_K.toRingHom
          commutes' := fun c ↦ by
            rw [IsScalarTower.algebraMap_apply C B K_B]
            exact IsLocalization.map_eq (M := nonZeroDivisors C) (T := nonZeroDivisors B)
              (S := K_C) (Q := K_B) (fun d hd ↦ h_nzd d hd) c }
      exact IsIntegral.map e_K_alg hx
    have hx_int_B : IsIntegral B (e_K x) := IsIntegral.tower_top hx_int_C
    obtain ⟨b, hb⟩ := (isIntegrallyClosed_iff K_B).mp inferInstance hx_int_B
    refine ⟨b, Subtype.ext ?_⟩
    change e_K.symm (algebraMap B K_B b) = x
    rw [hb, e_K.symm_apply_apply]
  exact AlgEquiv.ofBijective g hg_bij

private abbrev singLocRing : Type :=
  let m := (R.base.isoSpec.hom R.singularity).asIdeal
  have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
  Localization.AtPrime m

private abbrev curveLocRing : Type :=
  singLocRing R ⧸ Ideal.span {algebraMap Γ(R.base, ⊤) (singLocRing R) f}

private abbrev strictTransformLocRing : Type :=
  let m := (R.base.isoSpec.hom R.singularity).asIdeal
  have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
  Localization (m.primeCompl.map (strictTransformMorphism R hf).appTop.hom)

private lemma injective_strictTransformLocQuotMap
    (φC : curveLocRing R (f := f) →+* strictTransformLocRing R hf)
    (hφC : ∀ x : singLocRing R, φC (Ideal.Quotient.mk _ x) = strictTransformLocMap R hf x) :
    Function.Injective φC := by
  let m := (R.base.isoSpec.hom R.singularity).asIdeal
  have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
  let Bo := strictTransformLocRing R hf
  let B := Γ(strictTransformSubscheme R hf, ⊤)
  let S_B : Submonoid B := m.primeCompl.map (strictTransformMorphism R hf).appTop.hom
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective c
  induction x using Localization.induction_on with
  | H p =>
      rcases p with ⟨r, ⟨s, hs⟩⟩
      have hloc0 : strictTransformLocMap R hf (Localization.mk r ⟨s, hs⟩) = 0 := by
        rw [← hφC]; exact hc
      have hmul0 : algebraMap B Bo ((strictTransformMorphism R hf).appTop r) = 0 := by
        have h1 := strictTransformLocMap_mk_mul R hf r s hs
        rw [← h1, hloc0, zero_mul]
      obtain ⟨⟨_, t, ht, rfl⟩, htr0⟩ := (IsLocalization.map_eq_zero_iff S_B Bo _).mp hmul0
      have hmem_ker : t * r ∈ RingHom.ker (strictTransformMorphism R hf).appTop.hom := by
        rw [RingHom.mem_ker, map_mul]; exact htr0
      rw [ker_strictTransformMorphism_appTop R hf, Ideal.mem_span_singleton] at hmem_ker
      obtain ⟨u, hu⟩ := hmem_ker
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      refine ⟨Localization.mk u ⟨t * s, m.primeCompl.mul_mem ht hs⟩, ?_⟩
      rw [Localization.mk_eq_mk', IsLocalization.mul_mk'_eq_mk'_of_mul,
        IsLocalization.mk'_eq_iff_eq]
      congr 1
      change (t * s) * r = s * (f * u)
      calc
        (t * s) * r = s * (t * r) := by ring
        _ = s * (f * u) := by rw [hu]

private lemma isIntegral_strictTransformLocQuotMap
    (φC : curveLocRing R (f := f) →+* strictTransformLocRing R hf)
    (hφC : ∀ x : singLocRing R, φC (Ideal.Quotient.mk _ x) = strictTransformLocMap R hf x) :
    let : Algebra (curveLocRing R (f := f)) (strictTransformLocRing R hf) := φC.toAlgebra
    Algebra.IsIntegral (curveLocRing R (f := f)) (strictTransformLocRing R hf) := by
  intro _
  let m := (R.base.isoSpec.hom R.singularity).asIdeal
  have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
  let C_o := curveLocRing R (f := f)
  let Bo := strictTransformLocRing R hf
  let B := Γ(strictTransformSubscheme R hf, ⊤)
  let S_B : Submonoid B := m.primeCompl.map (strictTransformMorphism R hf).appTop.hom
  let _ : Algebra Γ(R.base, ⊤) B := (strictTransformMorphism R hf).appTop.hom.toAlgebra
  have hfinB : Module.Finite Γ(R.base, ⊤) B :=
    moduleFinite_strictTransformGlobalSections R hf
  have hfinC : Module.Finite C_o Bo := by
    let _ := Classical.decEq Bo
    obtain ⟨s, hs⟩ := hfinB.fg_top
    refine Module.finite_def.mpr ⟨s.image (algebraMap B Bo), ?_⟩
    rw [eq_top_iff]
    intro y _
    obtain ⟨⟨b, ⟨_, t, ht, rfl⟩⟩, hy⟩ := IsLocalization.surj S_B y
    have hb_mem : b ∈ Submodule.span Γ(R.base, ⊤) (s : Set B) := by rw [hs]; trivial
    obtain ⟨c, _, hc_sum⟩ := Submodule.mem_span_finset.mp hb_mem
    have hy_eq : y = ∑ g ∈ s,
        (Ideal.Quotient.mk _ (Localization.mk (c g) ⟨t, ht⟩) : C_o) •
          algebraMap B Bo g := by
      have hu : IsUnit (algebraMap B Bo ((strictTransformMorphism R hf).appTop t)) :=
        IsLocalization.map_units Bo (⟨_, t, ht, rfl⟩ : S_B)
      apply hu.mul_right_cancel
      rw [hy, Finset.sum_mul, ← hc_sum, map_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      have hlift : strictTransformLocMap R hf (Localization.mk (c g) ⟨t, ht⟩) *
          algebraMap B Bo ((strictTransformMorphism R hf).appTop t) =
          algebraMap B Bo ((strictTransformMorphism R hf).appTop (c g)) :=
        strictTransformLocMap_mk_mul R hf (c g) t ht
      change algebraMap B Bo ((strictTransformMorphism R hf).appTop (c g) * g) =
        (φC (Ideal.Quotient.mk _ (Localization.mk (c g) ⟨t, ht⟩)) *
          algebraMap B Bo g) * algebraMap B Bo ((strictTransformMorphism R hf).appTop t)
      rw [hφC, mul_right_comm, hlift, map_mul]
    rw [hy_eq]
    refine Submodule.sum_mem _ fun g hg ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (Finset.mem_image_of_mem _ hg)
  infer_instance

private lemma mem_nonZeroDivisors_strictTransformLocQuotMap
    (hf_mem : f ∈ (R.base.isoSpec.hom R.singularity).asIdeal)
    (hred : _root_.IsReduced (curveLocRing R (f := f)))
    (φC : curveLocRing R (f := f) →+* strictTransformLocRing R hf) :
    let : Algebra (curveLocRing R (f := f)) (strictTransformLocRing R hf) := φC.toAlgebra
    Algebra.IsIntegral (curveLocRing R (f := f)) (strictTransformLocRing R hf) →
    _root_.IsReduced (strictTransformLocRing R hf) →
    (∀ (Q : Ideal (strictTransformLocRing R hf)) [Q.IsMaximal],
      ringKrullDim (Localization.AtPrime Q) = 1) →
    ∀ d ∈ nonZeroDivisors (curveLocRing R (f := f)),
      φC d ∈ nonZeroDivisors (strictTransformLocRing R hf) := by
  intro _ hint hredB hmax_dim1 d hd
  let m := (R.base.isoSpec.hom R.singularity).asIdeal
  have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
  let A_o := singLocRing R
  let C_o := curveLocRing R (f := f)
  let Bo := strictTransformLocRing R hf
  have : _root_.IsReduced C_o := hred
  have hdim_C : ringKrullDim C_o = 1 := ringKrullDim_localCurveRing_eq_one R hf hf_mem
  have : Nontrivial C_o := by
    refine Ideal.Quotient.nontrivial_iff.mpr ?_
    intro htop
    have hf_max : algebraMap Γ(R.base, ⊤) A_o f ∈ IsLocalRing.maximalIdeal A_o := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m]
      exact Ideal.mem_map_of_mem _ hf_mem
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
      (top_le_iff.mp (htop ▸ (Ideal.span_singleton_le_iff_mem _).mpr hf_max))
  have : IsLocalRing C_o :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have : FiniteRingKrullDim C_o :=
    Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
      ⟨by change ringKrullDim C_o ≠ ⊥; rw [hdim_C]; decide,
       by change ringKrullDim C_o ≠ ⊤; rw [hdim_C]; decide⟩
  rw [mem_nonZeroDivisors_iff_left]
  intro b hb
  have hb_mem : b ∈ sInf (minimalPrimes Bo) := by
    rw [Ideal.mem_sInf]
    intro Q hQ
    have hQ_prime : Q.IsPrime := hQ.1.1
    let P : Ideal C_o := Q.under C_o
    have hP_prime : P.IsPrime := Ideal.IsPrime.comap _
    have hP_not_max : ¬ P.IsMaximal := by
      intro hP_max
      have hQ_max : Q.IsMaximal :=
        Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := C_o) Q hP_max
      have hdim1 : ringKrullDim (Localization.AtPrime Q) = 1 := hmax_dim1 Q
      have hht0 : Q.height = 0 := Ideal.height_eq_zero_iff.mpr hQ
      have hdim0 : ringKrullDim (Localization.AtPrime Q) = 0 := by
        rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q), hht0]
        rfl
      rw [hdim0] at hdim1
      exact absurd hdim1 (by decide)
    have hP_min : P ∈ minimalPrimes C_o := by
      have hmax1 : (IsLocalRing.maximalIdeal C_o).height = 1 := by
        have h := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := C_o)
        rw [hdim_C] at h
        exact WithBot.coe_inj.mp h
      have hle1 : P.height ≤ 1 :=
        (Ideal.height_mono (IsLocalRing.le_maximalIdeal hP_prime.ne_top)).trans_eq hmax1
      have hne1 : P.height ≠ 1 := fun heq1 ↦
        hP_not_max (Ideal.isMaximal_of_height_eq_ringKrullDim (by rw [hdim_C, heq1]; rfl))
      have hht_P : P.height = 0 := by
        cases hP0 : P.height with
        | top => simp [hP0] at hle1
        | coe k =>
            have hk : k ≤ 1 := by rw [hP0] at hle1; exact_mod_cast hle1
            have hkne : k ≠ 1 := fun h1 ↦ hne1 (by rw [hP0, h1]; rfl)
            have hk0 : k = 0 := by omega
            simp [hk0]
      exact Ideal.height_eq_zero_iff.mp hht_P
    have hd_not_P : d ∉ P :=
      Set.disjoint_right.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hP_min) hd
    have hprod_mem : φC d * b ∈ Q := by rw [hb]; exact Q.zero_mem
    exact (hQ_prime.mem_or_mem hprod_mem).resolve_left hd_not_P
  rw [minimalPrimes, Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced] at hb_mem
  exact Ideal.mem_bot.mp hb_mem

private lemma exists_mem_singularityIdeal_nonZeroDivisor_curve
    (hf : f ≠ 0) (hf_mem : f ∈ (R.base.isoSpec.hom R.singularity).asIdeal)
    (hred : let m := (R.base.isoSpec.hom R.singularity).asIdeal
      have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
      _root_.IsReduced (Localization.AtPrime m ⧸
        Ideal.span {algebraMap Γ(R.base, ⊤) (Localization.AtPrime m) f})) :
    let m := (R.base.isoSpec.hom R.singularity).asIdeal
    have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
    let A_o := Localization.AtPrime m
    let C_o := A_o ⧸ Ideal.span {algebraMap Γ(R.base, ⊤) A_o f}
    ∃ a ∈ m, Ideal.Quotient.mk (Ideal.span {algebraMap Γ(R.base, ⊤) A_o f})
      (algebraMap Γ(R.base, ⊤) A_o a) ∈ nonZeroDivisors C_o := by
  intro m hm_prime A_o C_o
  have : _root_.IsReduced C_o := hred
  have hdim_C : ringKrullDim C_o = 1 := ringKrullDim_localCurveRing_eq_one R hf hf_mem
  have : Nontrivial C_o := by
    refine Ideal.Quotient.nontrivial_iff.mpr ?_
    intro htop
    have hf_max : algebraMap Γ(R.base, ⊤) A_o f ∈ IsLocalRing.maximalIdeal A_o := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m]
      exact Ideal.mem_map_of_mem _ hf_mem
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
      (top_le_iff.mp (htop ▸ (Ideal.span_singleton_le_iff_mem _).mpr hf_max))
  have : IsLocalRing C_o :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have : IsNoetherianRing Γ(R.base, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top R.base⟩
  have : IsNoetherianRing A_o := IsLocalization.isNoetherianRing m.primeCompl _ inferInstance
  have : IsNoetherianRing C_o := Ideal.Quotient.isNoetherianRing _
  have hfin_min : (minimalPrimes C_o).Finite := minimalPrimes.finite_of_isNoetherianRing C_o
  have hnot_sub : ¬ (IsLocalRing.maximalIdeal C_o : Set C_o) ⊆
      ⋃ P ∈ minimalPrimes C_o, (P : Set C_o) := by
    intro hsub
    obtain ⟨P, hP_min, hle⟩ := (Ideal.subset_union_prime_finite hfin_min 0 0
      (fun P hP _ _ ↦ hP.1.1)).mp hsub
    have : P.IsPrime := hP_min.1.1
    have hP_max : P = IsLocalRing.maximalIdeal C_o :=
      le_antisymm (IsLocalRing.le_maximalIdeal hP_min.1.1.ne_top) hle
    have h0 : P.height = 0 := Ideal.height_eq_zero_iff.mpr hP_min
    have h1 : (IsLocalRing.maximalIdeal C_o).height = 1 := by
      have h := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := C_o)
      rw [hdim_C] at h
      exact WithBot.coe_inj.mp h
    rw [hP_max, h1] at h0
    exact absurd h0 (by decide)
  rw [Set.not_subset] at hnot_sub
  obtain ⟨c₀, hc₀_max, hc₀_not⟩ := hnot_sub
  simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hc₀_not
  obtain ⟨x₀, rfl⟩ := Ideal.Quotient.mk_surjective c₀
  induction x₀ using Localization.induction_on with
  | H p =>
      rcases p with ⟨a, ⟨s, hs⟩⟩
      have ha_m : a ∈ m := by
        have hmax_comap : (IsLocalRing.maximalIdeal C_o).comap
            (Ideal.Quotient.mk (Ideal.span {algebraMap Γ(R.base, ⊤) A_o f})) =
            IsLocalRing.maximalIdeal A_o :=
          IsLocalRing.eq_maximalIdeal
            (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
              (K := IsLocalRing.maximalIdeal C_o))
        have hx_max : Localization.mk a ⟨s, hs⟩ ∈ IsLocalRing.maximalIdeal A_o := by
          rw [← hmax_comap]
          exact hc₀_max
        by_contra hnot
        have hu : IsUnit (Localization.mk a ⟨s, hs⟩ : A_o) :=
          isUnit_iff_exists_inv.mpr ⟨Localization.mk s ⟨a, hnot⟩, by
            rw [Localization.mk_mul, mul_comm a s]
            exact Localization.mk_self ⟨s * a, m.primeCompl.mul_mem hs hnot⟩⟩
        exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
          (Ideal.eq_top_of_isUnit_mem _ hx_max hu)
      refine ⟨a, ha_m, ?_⟩
      rw [mem_nonZeroDivisors_iff_left]
      intro y hy
      have hy_mem : y ∈ sInf (minimalPrimes C_o) := by
        rw [Ideal.mem_sInf]
        intro P hP
        have hP_prime : P.IsPrime := hP.1.1
        have hprod : Ideal.Quotient.mk _ (algebraMap Γ(R.base, ⊤) A_o a) * y ∈ P := by
          rw [hy]; exact P.zero_mem
        refine (hP_prime.mem_or_mem hprod).resolve_left fun ha_P ↦ hc₀_not P hP ?_
        have hu_s : IsUnit (Ideal.Quotient.mk
            (Ideal.span {algebraMap Γ(R.base, ⊤) A_o f})
            (algebraMap Γ(R.base, ⊤) A_o s)) :=
          (IsLocalization.map_units A_o (⟨s, hs⟩ : m.primeCompl)).map _
        have hrel : Ideal.Quotient.mk (Ideal.span {algebraMap Γ(R.base, ⊤) A_o f})
            (Localization.mk a ⟨s, hs⟩) *
            Ideal.Quotient.mk _ (algebraMap Γ(R.base, ⊤) A_o s) =
            Ideal.Quotient.mk _ (algebraMap Γ(R.base, ⊤) A_o a) := by
          rw [← map_mul, Localization.mk_eq_mk', IsLocalization.mk'_spec]
        have hmem_mul : Ideal.Quotient.mk (Ideal.span {algebraMap Γ(R.base, ⊤) A_o f})
            (Localization.mk a ⟨s, hs⟩) *
            Ideal.Quotient.mk _ (algebraMap Γ(R.base, ⊤) A_o s) ∈ P := by
          rw [hrel]; exact ha_P
        exact (hP_prime.mem_or_mem hmem_mul).resolve_right fun hs_P ↦
          hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem _ hs_P hu_s)
      rw [minimalPrimes, Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced] at hy_mem
      exact Ideal.mem_bot.mp hy_mem

/-- The localized global-section ring `B_o` of the strict transform is isomorphic as a `C_o`-algebra
to the normalization `\widetilde{O_{C, o}}` of `C_o` in its total ring of fractions. -/
def strictTransformLocAlgEquivNormalization
    (hf_mem : f ∈ (R.base.isoSpec.hom R.singularity).asIdeal)
    (hred : let m := (R.base.isoSpec.hom R.singularity).asIdeal
      have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
      _root_.IsReduced (Localization.AtPrime m ⧸
        Ideal.span {algebraMap Γ(R.base, ⊤) (Localization.AtPrime m) f}))
    (hE_nc : (Scheme.IdealSheafData.vanishingIdeal
      ⟨R.morphism ⁻¹' {R.singularity},
        R.singularity_isClosed.preimage R.morphism.continuous⟩).IsNormalCrossings ℂ)
    (htot_nc : ((Scheme.IdealSheafData.vanishingIdeal
      ⟨R.morphism ⁻¹' {R.singularity},
        R.singularity_isClosed.preimage R.morphism.continuous⟩ *
      ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})).comap R.morphism)).radical
      ).IsNormalCrossings ℂ) :
    let m := (R.base.isoSpec.hom R.singularity).asIdeal
    have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
    let A_o := Localization.AtPrime m
    let C_o := A_o ⧸ Ideal.span {algebraMap Γ(R.base, ⊤) A_o f}
    let Bo := Localization (m.primeCompl.map (strictTransformMorphism R hf).appTop.hom)
    let φC : C_o →+* Bo := Ideal.Quotient.lift _ (strictTransformLocMap R hf) (by
      intro x hx
      rw [Ideal.mem_span_singleton] at hx
      obtain ⟨y, rfl⟩ := hx
      rw [map_mul]
      have h0 : strictTransformLocMap R hf (algebraMap Γ(R.base, ⊤) A_o f) = 0 := by
        rw [strictTransformLocMap_algebraMap R hf f]
        have hf0 : (strictTransformMorphism R hf).appTop f = 0 := by
          have hmem : f ∈ RingHom.ker (strictTransformMorphism R hf).appTop.hom := by
            rw [ker_strictTransformMorphism_appTop R hf]; exact Ideal.subset_span rfl
          exact RingHom.mem_ker.mp hmem
        simp [hf0]
      rw [h0, zero_mul])
    let : Algebra C_o Bo := φC.toAlgebra
    Bo ≃ₐ[C_o] integralClosure C_o (Localization (nonZeroDivisors C_o)) := by
  intro m hm_prime A_o C_o Bo φC _
  let B := Γ(strictTransformSubscheme R hf, ⊤)
  let S_B : Submonoid B := m.primeCompl.map (strictTransformMorphism R hf).appTop.hom
  have hreg_and_dim := isRegularRing_and_maximal_dim_one_strictTransformLoc R hf hf_mem hred
    hE_nc htot_nc
  have : IsRegularRing Bo := hreg_and_dim.1
  have : IsIntegrallyClosed Bo := TauCeti.IsRegularRing.isIntegrallyClosed Bo
  have hφC_mk : ∀ x : A_o, φC (Ideal.Quotient.mk _ x) = strictTransformLocMap R hf x := fun _ ↦
    Ideal.Quotient.lift_mk _ _ _
  have hφC_inj : Function.Injective φC := injective_strictTransformLocQuotMap R hf φC hφC_mk
  have hint : Algebra.IsIntegral C_o Bo := isIntegral_strictTransformLocQuotMap R hf φC hφC_mk
  have hφC_nzd : ∀ d ∈ nonZeroDivisors C_o, φC d ∈ nonZeroDivisors Bo :=
    mem_nonZeroDivisors_strictTransformLocQuotMap R hf hf_mem hred φC hint inferInstance
      hreg_and_dim.2
  have hex_a := exists_mem_singularityIdeal_nonZeroDivisor_curve R hf hf_mem hred
  have hclear : ∀ b : Bo, ∃ (d : nonZeroDivisors C_o) (c : C_o), φC d.1 * b = φC c := by
    obtain ⟨a, ha_m, ha_nzd⟩ := hex_a
    intro b
    obtain ⟨⟨b₀, ⟨_, s, hs, rfl⟩⟩, hb⟩ := IsLocalization.surj S_B b
    obtain ⟨k, r, hr⟩ := exists_pow_smul_mem_range_strictTransformMorphism_appTop R hf ha_m b₀
    let d : C_o := (Ideal.Quotient.mk _ (algebraMap Γ(R.base, ⊤) A_o a)) ^ k
    have hd : d ∈ nonZeroDivisors C_o := Submonoid.pow_mem _ ha_nzd k
    refine ⟨⟨d, hd⟩, Ideal.Quotient.mk _ (Localization.mk r ⟨s, hs⟩), ?_⟩
    have hu : IsUnit (algebraMap B Bo ((strictTransformMorphism R hf).appTop s)) :=
      IsLocalization.map_units Bo (⟨_, s, hs, rfl⟩ : S_B)
    apply hu.mul_right_cancel
    have hlift : strictTransformLocMap R hf (Localization.mk r ⟨s, hs⟩) *
        algebraMap B Bo ((strictTransformMorphism R hf).appTop s) =
        algebraMap B Bo ((strictTransformMorphism R hf).appTop r) :=
      strictTransformLocMap_mk_mul R hf r s hs
    have hφd : φC d = algebraMap B Bo ((strictTransformMorphism R hf).appTop (a ^ k)) := by
      dsimp only [d]
      rw [map_pow, hφC_mk, strictTransformLocMap_algebraMap R hf a, ← map_pow, ← map_pow]
    have hb' : b * algebraMap B Bo ((strictTransformMorphism R hf).appTop s) =
        algebraMap B Bo b₀ := hb
    have hr' : (strictTransformMorphism R hf).appTop r =
        (strictTransformMorphism R hf).appTop a ^ k * b₀ := hr
    calc
      φC d * b * algebraMap B Bo ((strictTransformMorphism R hf).appTop s)
          = φC d * (b * algebraMap B Bo ((strictTransformMorphism R hf).appTop s)) :=
            mul_assoc _ _ _
      _ = algebraMap B Bo ((strictTransformMorphism R hf).appTop (a ^ k)) *
            algebraMap B Bo b₀ := by rw [hφd, hb']
      _ = algebraMap B Bo ((strictTransformMorphism R hf).appTop r) := by
            rw [← map_mul, hr', map_pow]
      _ = strictTransformLocMap R hf (Localization.mk r ⟨s, hs⟩) *
            algebraMap B Bo ((strictTransformMorphism R hf).appTop s) := hlift.symm
      _ = φC (Ideal.Quotient.mk _ (Localization.mk r ⟨s, hs⟩)) *
            algebraMap B Bo ((strictTransformMorphism R hf).appTop s) :=
            congrArg (· * _) (hφC_mk _).symm
  exact @algEquivIntegralClosureOfClear C_o Bo _ _ φC.toAlgebra _
    hφC_inj hint hφC_nzd hclear

/-- Auxiliary helper: any ring isomorphism `e_ring : Bo ≃+* N` intertwining `strictTransformLocMap`
with `algebraMap C_o N ∘ Quotient.mk` induces a `ℂ`-linear isomorphism on cokernels. Passing
`e_ring` abstractly prevents `whnf` from unfolding `strictTransformLocAlgEquivNormalization`. -/
private def strictTransformLocCokerEquivOfRingEquiv
    {N : Type*} [CommRing N]
    (e_ring :
      let m := (R.base.isoSpec.hom R.singularity).asIdeal
      have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
      Localization (m.primeCompl.map (strictTransformMorphism R hf).appTop.hom) ≃+* N)
    [Algebra (let m := (R.base.isoSpec.hom R.singularity).asIdeal
      have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
      Localization.AtPrime m ⧸
        Ideal.span {algebraMap Γ(R.base, ⊤) (Localization.AtPrime m) f}) N]
    [Algebra ℂ N]
    (hAlgC :
      let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
      let m := (R.base.isoSpec.hom R.singularity).asIdeal
      have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
      let C_o := Localization.AtPrime m ⧸
        Ideal.span {algebraMap Γ(R.base, ⊤) (Localization.AtPrime m) f}
      let : Algebra ℂ C_o := Ideal.Quotient.algebra ℂ
      ∀ c : ℂ, algebraMap ℂ N c = algebraMap C_o N (algebraMap ℂ C_o c))
    (he_comm :
      let m := (R.base.isoSpec.hom R.singularity).asIdeal
      have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
      let C_o := Localization.AtPrime m ⧸
        Ideal.span {algebraMap Γ(R.base, ⊤) (Localization.AtPrime m) f}
      ∀ x : Localization.AtPrime m,
        e_ring (strictTransformLocMap R hf x) = algebraMap C_o N (Ideal.Quotient.mk _ x)) :
    let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
    let m := (R.base.isoSpec.hom R.singularity).asIdeal
    have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
    let A_o := Localization.AtPrime m
    let C_o := A_o ⧸ Ideal.span {algebraMap Γ(R.base, ⊤) A_o f}
    let : Algebra ℂ C_o := Ideal.Quotient.algebra ℂ
    let : IsScalarTower ℂ C_o N := IsScalarTower.of_algebraMap_eq fun c ↦ hAlgC c
    let : Algebra ℂ Γ(strictTransformSubscheme R hf, ⊤) :=
      (baseRingToGlobalSections ℂ (strictTransformSubscheme R hf)).toAlgebra
    let Bo := Localization (m.primeCompl.map (strictTransformMorphism R hf).appTop.hom)
    (Bo ⧸ LinearMap.range (strictTransformLocLinearMap R hf)) ≃ₗ[ℂ]
      (N ⧸ (LinearMap.range (Algebra.linearMap C_o N)).restrictScalars ℂ) := by
  intro _ m hm_prime A_o C_o _ _ _ Bo
  let B := Γ(strictTransformSubscheme R hf, ⊤)
  let e_lin : Bo ≃ₗ[ℂ] N :=
    { toEquiv := e_ring.toEquiv
      map_add' := e_ring.map_add
      map_smul' := fun c b ↦ by
        simp only [RingHom.id_apply]
        change e_ring (c • b) = c • e_ring b
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        congr 1
        have hπC := appTop_baseRingToGlobalSections (strictTransformMorphism R hf) c
        have hscalar : algebraMap B Bo (baseRingToGlobalSections ℂ
            (strictTransformSubscheme R hf) c) =
            strictTransformLocMap R hf
              (algebraMap Γ(R.base, ⊤) A_o (baseRingToGlobalSections ℂ R.base c)) := by
          rw [strictTransformLocMap_algebraMap]
          exact congrArg (algebraMap B Bo) hπC.symm
        have halg : algebraMap ℂ Bo c =
            algebraMap B Bo (baseRingToGlobalSections ℂ (strictTransformSubscheme R hf) c) :=
          IsScalarTower.algebraMap_apply ℂ B Bo c
        rw [halg, hscalar, he_comm, hAlgC]
        rfl }
  have hsub : Submodule.map (e_lin : Bo →ₗ[ℂ] N)
      (LinearMap.range (strictTransformLocLinearMap R hf)) =
      (LinearMap.range (Algebra.linearMap C_o N)).restrictScalars ℂ := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.restrictScalars_mem]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨Ideal.Quotient.mk _ x, ?_⟩
      change algebraMap C_o N (Ideal.Quotient.mk _ x) =
        e_ring (strictTransformLocLinearMap R hf x)
      rw [strictTransformLocLinearMap_apply R hf x]
      exact (he_comm x).symm
    · rintro ⟨c, hc⟩
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective c
      refine ⟨strictTransformLocLinearMap R hf x, ⟨x, rfl⟩, ?_⟩
      change e_ring (strictTransformLocLinearMap R hf x) = y
      rw [strictTransformLocLinearMap_apply R hf x, he_comm x]
      exact hc
  exact Submodule.Quotient.equiv _ _ e_lin hsub

/-- The induced `ℂ`-linear equivalence between `B_o / C_o` and
`\widetilde{O_{C, o}} / O_{C, o}`. -/
def strictTransformLocCokerEquivNormalizationCoker
    (hf_mem : f ∈ (R.base.isoSpec.hom R.singularity).asIdeal)
    (hred : let m := (R.base.isoSpec.hom R.singularity).asIdeal
      have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
      _root_.IsReduced (Localization.AtPrime m ⧸
        Ideal.span {algebraMap Γ(R.base, ⊤) (Localization.AtPrime m) f}))
    (hE_nc : (Scheme.IdealSheafData.vanishingIdeal
      ⟨R.morphism ⁻¹' {R.singularity},
        R.singularity_isClosed.preimage R.morphism.continuous⟩).IsNormalCrossings ℂ)
    (htot_nc : ((Scheme.IdealSheafData.vanishingIdeal
      ⟨R.morphism ⁻¹' {R.singularity},
        R.singularity_isClosed.preimage R.morphism.continuous⟩ *
      ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})).comap R.morphism)).radical
      ).IsNormalCrossings ℂ) :
    let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
    let m := (R.base.isoSpec.hom R.singularity).asIdeal
    have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
    let A_o := Localization.AtPrime m
    let C_o := A_o ⧸ Ideal.span {algebraMap Γ(R.base, ⊤) A_o f}
    let : Algebra ℂ C_o := Ideal.Quotient.algebra ℂ
    let N := integralClosure C_o (Localization (nonZeroDivisors C_o))
    let : Algebra ℂ N := Algebra.compHom N (algebraMap ℂ C_o)
    let : IsScalarTower ℂ C_o N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let : Algebra ℂ Γ(strictTransformSubscheme R hf, ⊤) :=
      (baseRingToGlobalSections ℂ (strictTransformSubscheme R hf)).toAlgebra
    let Bo := Localization (m.primeCompl.map (strictTransformMorphism R hf).appTop.hom)
    (Bo ⧸ LinearMap.range (strictTransformLocLinearMap R hf)) ≃ₗ[ℂ]
      (N ⧸ (LinearMap.range (Algebra.linearMap C_o N)).restrictScalars ℂ) := by
  intro _ m hm_prime A_o C_o _ N _ _ _ Bo
  let φC : C_o →+* Bo := Ideal.Quotient.lift _ (strictTransformLocMap R hf) (by
    intro x hx
    rw [Ideal.mem_span_singleton] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [map_mul]
    have h0 : strictTransformLocMap R hf (algebraMap Γ(R.base, ⊤) A_o f) = 0 := by
      rw [strictTransformLocMap_algebraMap R hf f]
      have hf0 : (strictTransformMorphism R hf).appTop f = 0 :=
        RingHom.mem_ker.mp (by
          rw [ker_strictTransformMorphism_appTop R hf]; exact Ideal.subset_span rfl)
      simp [hf0]
    rw [h0, zero_mul])
  let _ : Algebra C_o Bo := φC.toAlgebra
  let e_alg : Bo ≃ₐ[C_o] N :=
    strictTransformLocAlgEquivNormalization R hf hf_mem hred hE_nc htot_nc
  exact strictTransformLocCokerEquivOfRingEquiv R hf (N := N) e_alg.toRingEquiv
    (fun _ ↦ rfl) (fun x ↦ e_alg.commutes (Ideal.Quotient.mk _ x))

end NormalizationIdentification

end

end PaperLib.AlgebraicGeometry
