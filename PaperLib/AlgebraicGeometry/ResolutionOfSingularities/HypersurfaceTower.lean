/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.PolyhedronGeometry
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.RegularBlowupDim
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.StrictTransformStalk
public import TauCeti.AlgebraicGeometry.Blowup.StrictTransform

import Mathlib.RingTheory.KrullDimension.Regular
import TauCeti.AlgebraicGeometry.Blowup.BaseChange
import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.Quotient

/-!
# Global Embedded Hypersurfaces and Strict-Transform Blowup Towers in Dimension Three

This module builds the global embedded-hypersurface blowup framework needed for Zariski's and
Abhyankar's embedded resolution of 3-dimensional hypersurfaces and collapses any finite embedded
blowup tower to a single blowup of `Spec (S ⧸ (f))` via `BlowupCollapse.lean`.

## Main definitions and results

* `AlgebraicGeometry.EmbeddedHypersurface`: an integral closed subscheme `ι : X ⟶ W` of a
  Noetherian regular ambient 3-fold `W` whose defining ideal sheaf `ι.ker` is locally principal
  and nonzero at every stalk.
* `AlgebraicGeometry.EmbeddedHypersurface.ofPrime`: constructs an `EmbeddedHypersurface` from
  a prime element `f ∈ maximalIdeal S` in a 3-dimensional regular local ring `S`.
* `AlgebraicGeometry.EmbeddedHypersurface.isRegular_of_forall_ordMax_le_one`: if every local
  equation has vanishing order `≤ 1`, then `X` is regular.
* `AlgebraicGeometry.EmbeddedHypersurface.strictTransform`: blowing up the ambient 3-fold `W`
  along any regular center `I` (`[IsRegular I.subscheme]`) not containing `X` yields a new
  `EmbeddedHypersurface` on `I.blowup`.
* `AlgebraicGeometry.IsEmbeddedBlowupTower`: inductive sequence of regular-center ambient
  blowups of an `EmbeddedHypersurface`, with convenience constructors `stepPoint` and
  `stepRegularCurve`.
* `AlgebraicGeometry.IsEmbeddedBlowupTower.exists_isBlowupTower`: forgets the ambient 3-folds
  to obtain an `IsBlowupTower n f` on the embedded hypersurfaces.
* `AlgebraicGeometry.exists_single_blowup_of_embedded_tower`: collapses any resolving embedded
  blowup tower of `Spec (S ⧸ (f))` to a single nonzero ideal `J : Ideal (S ⧸ (f))` whose blowup
  is regular of Krull dimension `≤ 2`.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace IsLocalRing TauCeti.AlgebraicGeometry reesAlgebra

namespace AlgebraicGeometry

universe u

/-! ### Section 1: `EmbeddedHypersurface` and its base constructor -/

section EmbeddedHypersurfaceSection

/-- An integral hypersurface `ι : X ⟶ W` embedded in a Noetherian regular ambient scheme `W` of
Krull dimension `≤ 3`, whose defining ideal sheaf `ι.ker` is locally principal and nonzero at
every stalk. -/
structure EmbeddedHypersurface (W X : Scheme.{u}) (ι : X ⟶ W) : Prop where
  isNoetherianW : IsNoetherian W
  isRegularW : IsRegular W
  dimW : topologicalKrullDim W ≤ 3
  isIntegralX : IsIntegral X
  isClosedImmersion : IsClosedImmersion ι
  dimX : topologicalKrullDim X ≤ 2
  locallyPrincipal : ∀ w : W, ∃ f : W.presheaf.stalk w, ι.ker.stalkIdeal w = Ideal.span {f}
  ker_stalkIdeal_ne_bot : ∀ w : W, ι.ker.stalkIdeal w ≠ ⊥

/-- Construct the initial `EmbeddedHypersurface` for `Spec (S ⧸ (f)) ⟶ Spec S`, where `S` is a
3-dimensional regular local ring and `f ∈ maximalIdeal S` is a prime element. -/
theorem EmbeddedHypersurface.ofPrime {S : Type u} [CommRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {f : S} (hf : Prime f) (hfm : f ∈ maximalIdeal S) :
    EmbeddedHypersurface (Spec (.of S)) (Spec (.of (S ⧸ Ideal.span {f})))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f})))) := by
  let B := S ⧸ Ideal.span {f}
  let ι : Spec (.of B) ⟶ Spec (.of S) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f})))
  have hNoeth : IsNoetherian (Spec (.of S)) := inferInstance
  have hReg : IsRegular (Spec (.of S)) := by
    refine ⟨fun p ↦ ?_⟩
    have _ : p.asIdeal.IsPrime := p.2
    have _ : IsRegularLocalRing (Localization.AtPrime p.asIdeal) :=
      isRegularRing_iff.mp inferInstance p.asIdeal
    exact .of_ringEquiv (Spec.stalkIso (.of S) p).symm.commRingCatIsoToRingEquiv
  have hdimW : topologicalKrullDim (Spec (.of S)) ≤ 3 := by
    change topologicalKrullDim (PrimeSpectrum S) ≤ 3
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, hdim]
  have hf_prime : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  have _ : IsDomain B := (Ideal.Quotient.isDomain_iff_prime _).mpr hf_prime
  have hIntX : IsIntegral (Spec (.of B)) := inferInstance
  have hClosed : IsClosedImmersion ι :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hdimX : topologicalKrullDim (Spec (.of B)) ≤ 2 := by
    change topologicalKrullDim (PrimeSpectrum B) ≤ 2
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    have hsucc : ringKrullDim B + 1 = ringKrullDim S :=
      ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hf.ne_zero) hfm
    rw [hdim] at hsucc
    cases hB : ringKrullDim B with
    | bot => exact bot_le
    | coe n =>
      rw [hB] at hsucc
      have hn : n + 1 = 3 := WithBot.coe_injective (by simpa using hsucc)
      cases n with
      | top => simp at hn
      | coe k =>
        have hk : k + 1 = 3 := by exact_mod_cast hn
        change ((k : ℕ∞) : WithBot ℕ∞) ≤ ((2 : ℕ∞) : WithBot ℕ∞)
        exact_mod_cast (show k ≤ 2 by omega)
  have hker : ι.ker = Scheme.IdealSheafData.ofIdealTop
      ((Ideal.span {f}).map (Scheme.ΓSpecIso (.of S)).inv.hom) := by
    dsimp only [ι]
    rw [Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom, Ideal.mk_ker]
  have hlocP : ∀ w : Spec (.of S),
      ∃ g : (Spec (.of S)).presheaf.stalk w, ι.ker.stalkIdeal w = Ideal.span {g} := by
    intro w
    have _ : w.asIdeal.IsPrime := w.2
    have h1 := map_stalkIso_stalkIdeal_ofIdealTop (.of S) (Ideal.span {f}) w
    rw [← hker, Ideal.map_span, Set.image_singleton] at h1
    refine ⟨(Spec.stalkIso (.of S) w).inv (algebraMap S (Localization.AtPrime w.asIdeal) f), ?_⟩
    have h2 := congrArg (Ideal.map (Spec.stalkIso (.of S) w).inv.hom) h1
    rw [Ideal.map_map, ← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id, Ideal.map_id,
      Ideal.map_span, Set.image_singleton] at h2
    exact h2
  have hne : ∀ w : Spec (.of S), ι.ker.stalkIdeal w ≠ ⊥ := by
    intro w hbot
    have _ : w.asIdeal.IsPrime := w.2
    have h1 := map_stalkIso_stalkIdeal_ofIdealTop (.of S) (Ideal.span {f}) w
    rw [← hker, hbot, Ideal.map_bot, Ideal.map_span, Set.image_singleton] at h1
    have hf0 : algebraMap S (Localization.AtPrime w.asIdeal) f = 0 :=
      Ideal.span_singleton_eq_bot.mp h1.symm
    exact hf.ne_zero (IsLocalization.injective (Localization.AtPrime w.asIdeal)
      w.asIdeal.primeCompl_le_nonZeroDivisors (hf0.trans (map_zero _).symm))
  exact ⟨hNoeth, hReg, hdimW, hIntX, hClosed, hdimX, hlocP, hne⟩

/-- **Regularity criterion from local multiplicity**: if an `EmbeddedHypersurface` has local
equation of vanishing order `ordMax f ≤ 1` at every point, then `X` is regular. -/
theorem EmbeddedHypersurface.isRegular_of_forall_ordMax_le_one
    {W X : Scheme.{u}} {ι : X ⟶ W} (H : EmbeddedHypersurface W X ι)
    (hord : ∀ (w : W) (f : W.presheaf.stalk w),
      ι.ker.stalkIdeal w = Ideal.span {f} → f ∈ maximalIdeal _ → ordMax f ≤ 1) :
    IsRegular X := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ := H.isClosedImmersion
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian ι
  refine ⟨fun x ↦ ?_⟩
  let w : W := ι x
  have _ : IsRegularLocalRing (W.presheaf.stalk w) := H.isRegularW.isRegularLocalRing_stalk w
  obtain ⟨f, hf⟩ := H.locallyPrincipal w
  let e : (W.presheaf.stalk w ⧸ Ideal.span {f}) ≃+* X.presheaf.stalk x :=
    (Ideal.quotEquivOfEq hf.symm).trans (stalkQuotEquiv ι x)
  have hf_ne_top : Ideal.span {f} ≠ ⊤ := by
    intro htop
    have : Subsingleton (W.presheaf.stalk w ⧸ Ideal.span {f}) := by
      rw [htop]; exact Ideal.Quotient.subsingleton_iff.mpr rfl
    have : Subsingleton (X.presheaf.stalk x) := e.symm.injective.subsingleton
    exact false_of_nontrivial_of_subsingleton (X.presheaf.stalk x)
  have hfm : f ∈ maximalIdeal (W.presheaf.stalk w) :=
    (IsLocalRing.le_maximalIdeal hf_ne_top) (Ideal.subset_span (Set.mem_singleton f))
  have hf0 : f ≠ 0 := fun h0 ↦
    H.ker_stalkIdeal_ne_bot w (by rw [hf, h0, Ideal.span_singleton_zero])
  have hord1 : ordMax f ≤ 1 := hord w f hf hfm
  have hf2 : f ∉ maximalIdeal (W.presheaf.stalk w) ^ 2 := fun h2 ↦ by
    have := (le_ordMax_iff hf0 2).mpr h2; omega
  have _ : IsRegularLocalRing (W.presheaf.stalk w ⧸ Ideal.span {f}) :=
    TauCeti.IsRegularLocalRing.quotient_span_singleton hfm hf2
  exact .of_ringEquiv e

end EmbeddedHypersurfaceSection

/-! ### Section 2: Strict transform of an `EmbeddedHypersurface` -/

section StrictTransformSection

/-- **Single-step strict transform of an `EmbeddedHypersurface`**: blowing up the ambient 3-fold
`W` along a regular center `I` (`[IsRegular I.subscheme]`) whose restriction `I.comap ι` is
nonzero yields a new `EmbeddedHypersurface` on `I.blowup`. -/
theorem EmbeddedHypersurface.strictTransform {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (I : W.IdealSheafData) [IsRegular I.subscheme]
    (hI : I.comap ι ≠ ⊥) :
    EmbeddedHypersurface I.blowup (I.comap ι).blowup (I.blowupMap ι) := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ := H.isIntegralX
  have _ := H.isClosedImmersion
  obtain ⟨hreg, hdimW'⟩ := isRegular_and_dim_blowup_of_isRegular_subscheme H.dimW I
  have hNoeth' : IsNoetherian I.blowup := isNoetherian_blowup I
  have hInt' : IsIntegral (I.comap ι).blowup :=
    Scheme.IdealSheafData.isIntegral_blowup (I.comap ι) hI
  have hClosed' : IsClosedImmersion (I.blowupMap ι) := inferInstance
  have hstalk_props : ∀ w' : I.blowup,
      (∃ g : I.blowup.presheaf.stalk w', (I.blowupMap ι).ker.stalkIdeal w' = Ideal.span {g}) ∧
      (I.blowupMap ι).ker.stalkIdeal w' ≠ ⊥ := by
    intro w'
    let w : W := I.blowupToBase w'
    have _ : IsRegularLocalRing (W.presheaf.stalk w) := H.isRegularW.isRegularLocalRing_stalk w
    have _ : IsRegularLocalRing (I.blowup.presheaf.stalk w') := hreg.isRegularLocalRing_stalk w'
    obtain ⟨f, hf⟩ := H.locallyPrincipal w
    have hf0 : f ≠ 0 := fun h0 ↦
      H.ker_stalkIdeal_ne_bot w (by rw [hf, h0, Ideal.span_singleton_zero])
    by_cases hw_range : w' ∈ Set.range (I.blowupMap ι)
    · have hst_prime : ((I.blowupMap ι).ker.stalkIdeal w').IsPrime :=
        isPrime_stalkIdeal_of_mem_range (I.blowupMap ι) hw_range
      obtain ⟨z', hz'⟩ := hw_range
      have hw_im : w ∈ Set.range ι := by
        refine ⟨(I.comap ι).blowupToBase z', ?_⟩
        dsimp only [w]; rw [← hz']
        exact congrArg (fun m : (I.comap ι).blowup ⟶ W ↦ m z') (I.blowupMap_blowupToBase ι).symm
      have hf_prime_id : (Ideal.span {f}).IsPrime :=
        hf ▸ isPrime_stalkIdeal_of_mem_range ι hw_im
      obtain ⟨u, hu, -⟩ := exists_blowupStalkChart_eq_of_blowupToBase_eq I w rfl
      have hchart_exists : ∃ (a : W.presheaf.stalk w) (ha : a ∈ I.stalkIdeal w)
          (q' : PrimeSpectrum ((I.stalkIdeal w).affineBlowup a (Localization.Away a))),
          (affineBlowupι (Localization.Away a) ha ≫ blowupStalkChart I w) q' = w' ∧
          (IsUnit (algebraMap (W.presheaf.stalk w)
              ((I.stalkIdeal w).affineBlowup a (Localization.Away a)) a) ∨
            Prime (algebraMap (W.presheaf.stalk w)
              ((I.stalkIdeal w).affineBlowup a (Localization.Away a)) a)) := by
        by_cases hw_supp : w ∈ I.support
        · have _ : IsRegularLocalRing (W.presheaf.stalk w ⧸ I.stalkIdeal w) :=
            (isRegular_subscheme_iff_forall_stalk_quotient I).mp ‹IsRegular I.subscheme› w hw_supp
          obtain ⟨d, r, x, hr, hx_span, hx_rank, hI_eq⟩ :=
            Ideal.exists_regularSystem_of_quotient (I.stalkIdeal w)
          let s : Fin r → W.presheaf.stalk w := fun i ↦ x (Fin.castLE hr i)
          have hs_span : Ideal.span (Set.range s) = I.stalkIdeal w := by
            rw [hI_eq]; congr 1; ext t
            simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, s]
            exact ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.castLE hr i, i.2, hi⟩,
              fun ⟨j, hj, hjt⟩ ↦ ⟨⟨j.1, hj⟩, hjt⟩⟩
          have hcov := iSup_opensRange_affineBlowupι (I := I.stalkIdeal w) (s := s) hs_span
          obtain ⟨i₀, q, hqu⟩ := TopologicalSpace.Opens.mem_iSup.mp
            (hcov.ge (show u ∈ (⊤ : (Proj (grade (I.stalkIdeal w))).Opens) from trivial))
          have ha_mem : s i₀ ∈ I.stalkIdeal w := by
            rw [← hs_span]; exact Ideal.subset_span (Set.mem_range_self i₀)
          let B := (I.stalkIdeal w).affineBlowup (s i₀) (Localization.Away (s i₀))
          let _ : Algebra (W.presheaf.stalk w ⧸ I.stalkIdeal w)
              (B ⧸ Ideal.span {algebraMap (W.presheaf.stalk w) B (s i₀)}) :=
            IsRegularLocalRing.affineBlowupQuotientAlgebra ha_mem
          let e_quot := IsRegularLocalRing.mvPolynomialAlgEquivAffineBlowupQuotient
            hr hx_span hx_rank hI_eq i₀
          have _ : IsDomain (B ⧸ Ideal.span {algebraMap (W.presheaf.stalk w) B (s i₀)}) :=
            Function.Injective.isDomain e_quot.symm.toRingHom e_quot.symm.injective
          have hsp_prime : (Ideal.span {algebraMap (W.presheaf.stalk w) B (s i₀)}).IsPrime :=
            (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
          have ha_ne : algebraMap (W.presheaf.stalk w) B (s i₀) ≠ 0 := by
            intro h0
            have hx0 : s i₀ = 0 := by
              have h1 : algebraMap (W.presheaf.stalk w) (Localization.Away (s i₀)) (s i₀) = 0 := by
                rw [IsScalarTower.algebraMap_apply (W.presheaf.stalk w) B
                  (Localization.Away (s i₀)), h0, map_zero]
              have hunit := IsLocalization.Away.algebraMap_isUnit
                (S := Localization.Away (s i₀)) (s i₀)
              rw [h1, isUnit_zero_iff] at hunit
              have _ : Subsingleton (Localization.Away (s i₀)) := subsingleton_of_zero_eq_one hunit
              have htop_B : Ideal.span {algebraMap (W.presheaf.stalk w) B (s i₀)} = ⊤ :=
                Subsingleton.elim _ _
              exact absurd htop_B hsp_prime.ne_top
            have hunit := IsLocalization.Away.algebraMap_isUnit
              (S := Localization.Away (s i₀)) (s i₀)
            have h0_eq : algebraMap (W.presheaf.stalk w)
                (Localization.Away (s i₀)) (s i₀) = 0 := by
              rw [hx0, map_zero]
            rw [h0_eq, isUnit_zero_iff] at hunit
            have _ : Subsingleton (Localization.Away (s i₀)) := subsingleton_of_zero_eq_one hunit
            exact hsp_prime.ne_top (Subsingleton.elim _ _)
          refine ⟨s i₀, ha_mem, q, ?_, Or.inr ((Ideal.span_singleton_prime ha_ne).mp hsp_prime)⟩
          change blowupStalkChart I w (affineBlowupι (Localization.Away (s i₀)) ha_mem q) = w'
          rw [hqu, hu]
        · have hI_top : I.stalkIdeal w = ⊤ := by
            obtain ⟨U, hU, hwU, hUsub⟩ :=
              exists_isAffineOpen_mem_and_subset (U := I.support.compl) hw_supp
            have hU_top : I.ideal ⟨U, hU⟩ = ⊤ := by
              by_contra hne_top
              obtain ⟨m, hm_max, hle⟩ := Ideal.exists_le_maximal _ hne_top
              let p : Spec Γ(W, U) := ⟨m, hm_max.isPrime⟩
              have hp_supp : hU.fromSpec p ∈ (I.support : Set W) := by
                change p ∈ hU.fromSpec ⁻¹' (I.support : Set W)
                rw [I.fromSpec_preimage_support hU]
                exact hle
              have hp_U : hU.fromSpec p ∈ (U : Set W) := by
                rw [← hU.range_fromSpec]; exact Set.mem_range_self p
              exact hUsub hp_U hp_supp
            rw [I.stalkIdeal_eq_map_germ ⟨U, hU⟩ w hwU, hU_top, Ideal.map_top]
          have h1_mem : (1 : W.presheaf.stalk w) ∈ I.stalkIdeal w := hI_top ▸ trivial
          have hcov := iSup_opensRange_affineBlowupι (I := I.stalkIdeal w)
            (s := fun _ : Unit ↦ (1 : W.presheaf.stalk w))
            (by rw [hI_top, Set.range_const, Ideal.span_singleton_one])
          obtain ⟨⟨⟩, q, hqu⟩ := TopologicalSpace.Opens.mem_iSup.mp
            (hcov.ge (show u ∈ (⊤ : (Proj (grade (I.stalkIdeal w))).Opens) from trivial))
          refine ⟨1, h1_mem, q, ?_, Or.inl (by rw [map_one]; exact isUnit_one)⟩
          change blowupStalkChart I w (affineBlowupι (Localization.Away 1) h1_mem q) = w'
          rw [hqu, hu]
      obtain ⟨a, ha, q', hψq, ha_up⟩ := hchart_exists
      let B := (I.stalkIdeal w).affineBlowup a (Localization.Away a)
      let ψ := affineBlowupι (Localization.Away a) ha ≫ blowupStalkChart I w
      let e_stalk := blowupStalkChartAffineEquiv I w ha q'
      have hmap := stalkIdeal_strictTransform_affineBlowup_eq ι I w ha q'
      dsimp only at hmap
      rw [hf] at hmap
      have _ : IsRegularLocalRing (I.blowup.presheaf.stalk (ψ q')) :=
        hreg.isRegularLocalRing_stalk (ψ q')
      have _ : IsRegularLocalRing (Localization.AtPrime q'.asIdeal) := .of_ringEquiv e_stalk
      have _ : ((I.blowupMap ι).ker.stalkIdeal (ψ q')).IsPrime := hψq.symm ▸ hst_prime
      have hJT_prime : ((((Ideal.span {f}).map
          (algebraMap (W.presheaf.stalk w) (Localization.Away a))).comap
            (algebraMap B (Localization.Away a))).map
              (algebraMap B (Localization.AtPrime q'.asIdeal))).IsPrime :=
        hmap ▸ Ideal.map_isPrime_of_equiv e_stalk
      obtain ⟨⟨gT, hgT⟩, hne_bot⟩ :=
        isPrincipal_and_ne_bot_saturated_affineBlowup (I.stalkIdeal w) hf0 hf_prime_id
          ha_up q'.asIdeal hJT_prime
      rw [← hmap] at hgT hne_bot
      have hψ_props : (∃ g : I.blowup.presheaf.stalk (ψ q'),
          (I.blowupMap ι).ker.stalkIdeal (ψ q') = Ideal.span {g}) ∧
          (I.blowupMap ι).ker.stalkIdeal (ψ q') ≠ ⊥ := by
        refine ⟨⟨e_stalk.symm gT, ?_⟩, ?_⟩
        · have h1 := congrArg (Ideal.map e_stalk.symm.toRingHom) hgT
          rw [Ideal.map_map, RingEquiv.symm_toRingHom_comp_toRingHom, Ideal.map_id,
            Ideal.map_span, Set.image_singleton] at h1
          exact h1
        · intro hbot
          exact hne_bot (by rw [hbot, Ideal.map_bot])
      change ψ q' = w' at hψq
      exact hψq ▸ hψ_props
    · have htop : (I.blowupMap ι).ker.stalkIdeal w' = ⊤ := by
        by_contra hne_top
        have hmem_supp : w' ∈ (I.blowupMap ι).ker.support := by
          obtain ⟨U, hU, hwU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top w')
          rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) hwU,
            Scheme.mem_zeroLocus_iff]
          intro r hr hbasic
          have hu := (Scheme.mem_basicOpen _ _ w' hwU).mp hbasic
          have hmem_st : I.blowup.presheaf.germ U w' hwU r ∈ (I.blowupMap ι).ker.stalkIdeal w' := by
            rw [(I.blowupMap ι).ker.stalkIdeal_eq_map_germ ⟨U, hU⟩ w' hwU]
            exact Ideal.mem_map_of_mem _ hr
          exact hne_top (Ideal.eq_top_of_isUnit_mem _ hmem_st hu)
        change w' ∈ ((I.blowupMap ι).ker.support : Set I.blowup) at hmem_supp
        rw [Scheme.Hom.support_ker, (I.blowupMap ι).isClosedEmbedding.isClosed_range.closure_eq]
          at hmem_supp
        exact hw_range hmem_supp
      exact ⟨⟨1, by rw [htop, Ideal.span_singleton_one]⟩, by rw [htop]; exact top_ne_bot⟩
  have hdimX' : topologicalKrullDim (I.comap ι).blowup ≤ 2 := by
    rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
    refine iSup_le fun z' ↦ ?_
    rw [← ringKrullDim_stalk_eq_coheight z']
    let w' : I.blowup := I.blowupMap ι z'
    have _ : IsRegularLocalRing (I.blowup.presheaf.stalk w') := hreg.isRegularLocalRing_stalk w'
    have hdimw' : ringKrullDim (I.blowup.presheaf.stalk w') ≤ 3 := by
      rw [ringKrullDim_stalk_eq_coheight w']
      calc (Order.coheight w' : WithBot ℕ∞)
          ≤ ⨆ x : I.blowup, (Order.coheight x : WithBot ℕ∞) :=
            le_iSup (fun x : I.blowup ↦ (Order.coheight x : WithBot ℕ∞)) w'
        _ = topologicalKrullDim I.blowup :=
            (TauCeti.topologicalKrullDim_eq_iSup_coheight I.blowup).symm
        _ ≤ 3 := hdimW'
    obtain ⟨⟨g, hg⟩, hne_bot⟩ := hstalk_props w'
    let e : (I.blowup.presheaf.stalk w' ⧸ Ideal.span {g}) ≃+*
        ((I.comap ι).blowup).presheaf.stalk z' :=
      (Ideal.quotEquivOfEq hg.symm).trans (stalkQuotEquiv (I.blowupMap ι) z')
    rw [← ringKrullDim_eq_of_ringEquiv e]
    have hg0 : g ≠ 0 := fun h0 ↦ hne_bot (by rw [hg, h0, Ideal.span_singleton_zero])
    have hg_ne_top : Ideal.span {g} ≠ ⊤ := by
      intro htop
      have : Subsingleton (I.blowup.presheaf.stalk w' ⧸ Ideal.span {g}) := by
        rw [htop]; exact Ideal.Quotient.subsingleton_iff.mpr rfl
      have : Subsingleton (((I.comap ι).blowup).presheaf.stalk z') := e.symm.injective.subsingleton
      exact false_of_nontrivial_of_subsingleton (((I.comap ι).blowup).presheaf.stalk z')
    have hgm : g ∈ maximalIdeal (I.blowup.presheaf.stalk w') :=
      (IsLocalRing.le_maximalIdeal hg_ne_top) (Ideal.subset_span (Set.mem_singleton g))
    have hsucc : ringKrullDim (I.blowup.presheaf.stalk w' ⧸ Ideal.span {g}) + 1 =
        ringKrullDim (I.blowup.presheaf.stalk w') :=
      ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hg0) hgm
    have hle3 : ringKrullDim (I.blowup.presheaf.stalk w' ⧸ Ideal.span {g}) + 1 ≤ 3 :=
      hsucc.le.trans hdimw'
    cases hQ : ringKrullDim (I.blowup.presheaf.stalk w' ⧸ Ideal.span {g}) with
    | bot => exact bot_le
    | coe n =>
      rw [hQ] at hle3
      cases n with
      | top => exact absurd hle3 (by decide)
      | coe k =>
        have hk : (k : ℕ∞) + 1 ≤ 3 := WithBot.coe_le_coe.mp hle3
        have hk' : k + 1 ≤ 3 := by exact_mod_cast hk
        change ((k : ℕ∞) : WithBot ℕ∞) ≤ ((2 : ℕ∞) : WithBot ℕ∞)
        exact_mod_cast (show k ≤ 2 by omega)
  exact ⟨hNoeth', hreg, hdimW', hInt', hClosed', hdimX',
    fun w' ↦ (hstalk_props w').1, fun w' ↦ (hstalk_props w').2⟩

end StrictTransformSection

/-! ### Section 3: Embedded blowup towers and collapse to a single blowup -/

section EmbeddedBlowupTowerSection

/-- A finite sequence of ambient blowups of an `EmbeddedHypersurface` along regular centers
(`IsRegular I.subscheme`) not containing the strict transform. -/
inductive IsEmbeddedBlowupTower {W_n X_n : Scheme.{u}} {ι_n : X_n ⟶ W_n}
    (H_n : EmbeddedHypersurface W_n X_n ι_n) :
    ∀ {W_0 X_0 : Scheme.{u}} {ι_0 : X_0 ⟶ W_0}, EmbeddedHypersurface W_0 X_0 ι_0 → Prop
  | refl : IsEmbeddedBlowupTower H_n H_n
  | step {W_k X_k : Scheme.{u}} {ι_k : X_k ⟶ W_k}
      {H_k : EmbeddedHypersurface W_k X_k ι_k}
      (I : W_k.IdealSheafData) [IsRegular I.subscheme] (hI : I.comap ι_k ≠ ⊥)
      (htower : IsEmbeddedBlowupTower H_n (H_k.strictTransform I hI)) :
      IsEmbeddedBlowupTower H_n H_k

/-- Convenience step constructor for blowing up a closed point `w : W_k`. -/
theorem IsEmbeddedBlowupTower.stepPoint
    {W_n X_n W_k X_k : Scheme.{u}} {ι_n : X_n ⟶ W_n} {ι_k : X_k ⟶ W_k}
    {H_n : EmbeddedHypersurface W_n X_n ι_n} {H_k : EmbeddedHypersurface W_k X_k ι_k}
    {w : W_k} (hw : IsClosed ({w} : Set W_k)) (hI : (pointIdeal W_k w hw).comap ι_k ≠ ⊥)
    (htower : let _ := H_k.isRegularW
      let _ : IsRegular (pointIdeal W_k w hw).subscheme := isRegular_subscheme_pointIdeal hw
      IsEmbeddedBlowupTower H_n (H_k.strictTransform (pointIdeal W_k w hw) hI)) :
    IsEmbeddedBlowupTower H_n H_k := by
  have _ := H_k.isRegularW
  have _ : IsRegular (pointIdeal W_k w hw).subscheme := isRegular_subscheme_pointIdeal hw
  exact IsEmbeddedBlowupTower.step (pointIdeal W_k w hw) hI htower

/-- Convenience step constructor for blowing up a regular curve `I : W_k.IdealSheafData`. -/
theorem IsEmbeddedBlowupTower.stepRegularCurve
    {W_n X_n W_k X_k : Scheme.{u}} {ι_n : X_n ⟶ W_n} {ι_k : X_k ⟶ W_k}
    {H_n : EmbeddedHypersurface W_n X_n ι_n} {H_k : EmbeddedHypersurface W_k X_k ι_k}
    (I : W_k.IdealSheafData)
    (hcurve : ∀ w ∈ I.support,
      (Order.coheight w = 3 →
        ∃ u v z : W_k.presheaf.stalk w,
          Ideal.span {u, v, z} = maximalIdeal (W_k.presheaf.stalk w) ∧
          I.stalkIdeal w = Ideal.span {u, z}) ∧
      (Order.coheight w ≤ 2 → I.stalkIdeal w = maximalIdeal (W_k.presheaf.stalk w)))
    (hI : I.comap ι_k ≠ ⊥)
    (htower : let _ := H_k.isRegularW
      let _ : IsRegular I.subscheme := isRegular_subscheme_regularCurve H_k.dimW I hcurve
      IsEmbeddedBlowupTower H_n (H_k.strictTransform I hI)) :
    IsEmbeddedBlowupTower H_n H_k := by
  have _ := H_k.isRegularW
  have _ : IsRegular I.subscheme := isRegular_subscheme_regularCurve H_k.dimW I hcurve
  exact IsEmbeddedBlowupTower.step I hI htower

/-- On an integral locally Noetherian scheme `X`, any nonzero ideal sheaf `C ≠ ⊥` has dense
complement `C.support.compl`, so `C.blowupToBase` is a modification. -/
private theorem isModification_blowupToBase_of_ne_bot {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsIntegral X] (C : X.IdealSheafData) (hC : C ≠ ⊥) :
    IsModification C.blowupToBase := by
  refine C.isModification_blowupToBase_of_isLocallyNoetherian ?_
  have hne : (C.support.compl : Set X).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    apply hC
    ext U : 2
    change C.ideal U = ⊥
    rw [eq_bot_iff]
    intro r hr
    by_contra hr0
    have hneU : (U.1 : Set X).Nonempty := by
      by_contra hUemp
      have hspec_emp : IsEmpty (Spec Γ(X, U.1)) := by
        refine ⟨fun p ↦ hUemp ⟨U.2.fromSpec p, ?_⟩⟩
        rw [← U.2.range_fromSpec]; exact Set.mem_range_self p
      have _ : Subsingleton Γ(X, U.1) := PrimeSpectrum.isEmpty_iff_subsingleton.mp hspec_emp
      exact hr0 (Subsingleton.elim r 0)
    have _ : Nonempty U.1 := hneU.to_subtype
    have _ : IsDomain Γ(X, U.1) := inferInstance
    let p₀ : Spec Γ(X, U.1) := ⟨⊥, Ideal.isPrime_bot⟩
    let x₀ : X := U.2.fromSpec p₀
    have hx₀_supp : x₀ ∈ (C.support : Set X) := by
      by_contra hnot
      have : x₀ ∈ (C.support.compl : Set X) := hnot
      rw [hemp] at this; exact this
    have hx₀_zero : p₀ ∈ PrimeSpectrum.zeroLocus (C.ideal U : Set Γ(X, U.1)) := by
      rwa [← C.fromSpec_preimage_support U.2]
    exact hr0 (hx₀_zero hr)
  refine dense_iff_inter_open.mpr fun V hV hVne ↦ ?_
  have h1 := PreirreducibleSpace.isPreirreducible_univ
    (C.support.compl : Set X) V C.support.compl.isOpen hV
    (by simpa using hne) (by simpa using hVne)
  simpa [Set.inter_comm] using h1

/-- Every `IsEmbeddedBlowupTower` induces an `IsBlowupTower n f` on the embedded hypersurfaces
`f : X_n ⟶ X_0`. -/
theorem IsEmbeddedBlowupTower.exists_isBlowupTower
    {W_n X_n W_0 X_0 : Scheme.{u}} {ι_n : X_n ⟶ W_n} {ι_0 : X_0 ⟶ W_0}
    {H_n : EmbeddedHypersurface W_n X_n ι_n} {H_0 : EmbeddedHypersurface W_0 X_0 ι_0}
    (htower : IsEmbeddedBlowupTower H_n H_0) :
    ∃ (n : ℕ) (f : X_n ⟶ X_0), IsBlowupTower n f := by
  induction htower with
  | refl => exact ⟨0, 𝟙 _, IsBlowupTower.id _⟩
  | @step W_k X_k ι_k H_k I _ hI _ ih =>
    obtain ⟨n, g, hg⟩ := ih
    have _ := H_k.isNoetherianW
    have _ := H_k.isClosedImmersion
    have _ := H_k.isIntegralX
    have _ : IsLocallyNoetherian X_k := LocallyOfFiniteType.isLocallyNoetherian ι_k
    have _ : IsModification (I.comap ι_k).blowupToBase :=
      isModification_blowupToBase_of_ne_bot (I.comap ι_k) hI
    exact ⟨n + 1, g ≫ (I.comap ι_k).blowupToBase, IsBlowupTower.succ (I.comap ι_k) g hg⟩

/-- If `K.blowup` is nonempty then `K ≠ ⊥`. -/
private theorem ne_bot_of_nonempty_blowup {X : Scheme.{u}} (K : X.IdealSheafData)
    [Nonempty K.blowup] : K ≠ ⊥ := by
  intro hbot
  subst hbot
  obtain ⟨z⟩ := ‹Nonempty (⊥ : X.IdealSheafData).blowup›
  obtain ⟨U, hzU, a, ha_reg, hUa⟩ :=
    (Scheme.IdealSheafData.isEffectiveCartier_iff _).mp
      (⊥ : X.IdealSheafData).isEffectiveCartier_comap_blowupToBase z
  have hcomp_bot : ((⊥ : X.IdealSheafData).comap (⊥ : X.IdealSheafData).blowupToBase).ideal U =
      ⊥ := by
    rw [Scheme.IdealSheafData.comap_bot]; rfl
  rw [hcomp_bot] at hUa
  have ha0 : a = 0 := Ideal.span_singleton_eq_bot.mp hUa.symm
  subst ha0
  have h01 : (0 : Γ((⊥ : X.IdealSheafData).blowup, U.1)) = 1 :=
    ha_reg (show (0 : Γ((⊥ : X.IdealSheafData).blowup, U.1)) • 0 = 0 • 1 by simp)
  have h01' : (0 : (⊥ : X.IdealSheafData).blowup.presheaf.stalk z) = 1 := by
    have h := congrArg ((⊥ : X.IdealSheafData).blowup.presheaf.germ U.1 z hzU) h01
    rw [map_zero, map_one] at h
    exact h
  exact zero_ne_one h01'

/-- **Collapse of an embedded 3D hypersurface blowup tower**: any finite ambient blowup tower
resolving `Spec (S ⧸ (f))` (for a prime `f ∈ 𝔪_S` of a 3D regular local ring `S`) yields a single
nonzero ideal `J : Ideal (S ⧸ (f))` whose blowup is regular of Krull dimension `≤ 2`. -/
theorem exists_single_blowup_of_embedded_tower
    (S : Type u) [CommRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {f : S} (hf : Prime f) (hfm : f ∈ maximalIdeal S)
    {W_n X_n : Scheme.{u}} {ι_n : X_n ⟶ W_n}
    (H_n : EmbeddedHypersurface W_n X_n ι_n)
    (htower : IsEmbeddedBlowupTower H_n (EmbeddedHypersurface.ofPrime hdim hf hfm))
    (hreg : IsRegular X_n) :
    let B := S ⧸ Ideal.span {f}
    ∃ (J : Ideal B), J ≠ ⊥ ∧
      IsRegular (Scheme.IdealSheafData.ofIdealTop
        (J.map (Scheme.ΓSpecIso (.of B)).inv.hom)).blowup ∧
      topologicalKrullDim (Scheme.IdealSheafData.ofIdealTop
        (J.map (Scheme.ΓSpecIso (.of B)).inv.hom)).blowup ≤ 2 := by
  intro B
  have _ : IsNoetherian (Spec (.of B)) := inferInstance
  obtain ⟨n, g, hg⟩ := htower.exists_isBlowupTower
  obtain ⟨M, e, -⟩ := hg.exists_single_blowup_iso
  let J : Ideal B :=
    (M.ideal ⟨⊤, isAffineOpen_top _⟩).comap (Scheme.ΓSpecIso (.of B)).inv.hom
  have hM_eq : M = Scheme.IdealSheafData.ofIdealTop
      (J.map (Scheme.ΓSpecIso (.of B)).inv.hom) := by
    apply Scheme.IdealSheafData.ext_of_isAffine
    rw [ofIdealTop_ideal_top]
    have hsurj : Function.Surjective (Scheme.ΓSpecIso (.of B)).inv.hom :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of B)).inv).2
    exact (Ideal.map_comap_of_surjective _ hsurj _).symm
  have _ : Nonempty X_n := H_n.isIntegralX.nonempty
  have _ : Nonempty M.blowup := ⟨e.hom (Classical.arbitrary X_n)⟩
  have hM_ne : M ≠ ⊥ := ne_bot_of_nonempty_blowup M
  have hJ_ne : J ≠ ⊥ := fun h0 ↦
    hM_ne (by
      rw [hM_eq, h0, Ideal.map_bot]
      apply Scheme.IdealSheafData.ext_of_isAffine
      rw [ofIdealTop_ideal_top]; rfl)
  have hregM : IsRegular M.blowup := IsRegular.of_isOpenImmersion e.inv
  have hdimM : topologicalKrullDim M.blowup ≤ 2 := by
    rw [← e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
    exact H_n.dimX
  refine ⟨J, hJ_ne, ?_, ?_⟩
  · rwa [← hM_eq]
  · rwa [← hM_eq]

end EmbeddedBlowupTowerSection

end AlgebraicGeometry
