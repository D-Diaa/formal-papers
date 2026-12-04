/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.BlowupStalkChart
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfaceBlowupTower
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.TangentCone.Basic
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.TangentCone.RegularBlowup
public import TauCeti.AlgebraicGeometry.Blowup.AffineCharts

import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Localization.Ideal
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.Localization.Tower
import TauCeti.RingTheory.RegularLocalRing.Quotient

/-!
# Regular Subscheme Blowup Dimension Bounds and Closed-Immersion Stalk Quotients

This module provides two foundational pieces for embedded hypersurface resolution towers:

1. **Closed-immersion stalk quotients**: for any closed immersion `ι : X ⟶ W`, the stalk
   `𝒪_{X, x}` is canonically isomorphic to `𝒪_{W, ι x} ⧸ ι.ker.stalkIdeal (ι x)`, and
   `I.subscheme` is regular iff every stalk quotient `𝒪_{W, w} ⧸ I.stalkIdeal w` (`w ∈ I.support`)
   is a regular local ring.
2. **Regularity and Krull dimension bounds for blowups along regular subschemes**: blowing up a
   regular scheme `W` of Krull dimension `≤ d` along an ideal sheaf `I` with `IsRegular I.subscheme`
   preserves `IsRegular` and `topologicalKrullDim ≤ d`. In particular, blowing up a closed point
   or a regular curve on a regular 3-fold preserves regularity and `topologicalKrullDim ≤ 3`.
-/

public section

universe u

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits IsLocalRing TopologicalSpace
open TauCeti.AlgebraicGeometry reesAlgebra

/-! ### Section 1: Closed-immersion stalk quotients and localizations -/

section ClosedImmersionStalks

/-- Localization away from `a` is the localization of `I.affineBlowup a (Localization.Away a)`
away from `algebraMap R _ a`. -/
theorem isLocalization_powers_algebraMap_affineBlowup {R₀ : Type u} [CommRing R₀]
    (I₀ : Ideal R₀) (a : R₀) :
    IsLocalization
      (Submonoid.powers (algebraMap R₀ (I₀.affineBlowup a (Localization.Away a)) a))
      (Localization.Away a) := by
  simpa [Algebra.algebraMapSubmonoid, Submonoid.map_powers] using
    IsLocalization.isLocalization_algebraMapSubmonoid_of_injective
      (B := I₀.affineBlowup a (Localization.Away a)) (S := Localization.Away a)
      (Submonoid.powers a) Subtype.val_injective

/-- Localization cannot increase Krull dimension. -/
theorem ringKrullDim_localization_le {R : Type*} [CommRing R] (M : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S] :
    ringKrullDim S ≤ ringKrullDim R := by
  have hmono : StrictMono (PrimeSpectrum.comap (algebraMap R S)) := fun p q hpq ↦
    lt_of_le_of_ne (Ideal.comap_mono hpq.le) fun heq ↦ hpq.ne <| by
      ext x
      obtain ⟨⟨r, s⟩, hx⟩ := IsLocalization.surj M x
      have hr : algebraMap R S r ∈ p.asIdeal ↔ algebraMap R S r ∈ q.asIdeal :=
        SetLike.ext_iff.mp (congrArg PrimeSpectrum.asIdeal heq) r
      have hs : IsUnit (algebraMap R S s.1) := IsLocalization.map_units S s
      have hx_iff : ∀ I : Ideal S, x ∈ I ↔ algebraMap R S r ∈ I := fun I ↦
        ⟨fun h ↦ hx ▸ Ideal.mul_mem_right _ _ h, fun h ↦ by
          obtain ⟨u, hu⟩ := hs
          have hx' : x = algebraMap R S r * ↑u⁻¹ := by
            rw [← hx, ← hu, mul_assoc, Units.mul_inv, mul_one]
          rw [hx']; exact Ideal.mul_mem_right _ _ h⟩
      rw [hx_iff p.asIdeal, hx_iff q.asIdeal]
      exact hr
  exact Order.krullDim_le_of_strictMono _ hmono

/-- On any affine open `U` of `W`, a closed immersion `ι : X ⟶ W` induces a surjection
`ι.app U : Γ(W, U) ⟶ Γ(X, ι ⁻¹ᵁ U)`. -/
theorem isClosedImmersion_app_surjective {W X : Scheme.{u}} (ι : X ⟶ W) [IsClosedImmersion ι]
    {U : W.Opens} (hU : IsAffineOpen U) : Function.Surjective (ι.app U) := by
  have _ : IsIso ι.toImage := inferInstance
  have heq : ι.toImage ⁻¹ᵁ (ι.imageι ⁻¹ᵁ U) = ι ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, ι.toImage_imageι]
  have h := Scheme.Hom.congr_app ι.toImage_imageι U
  rw [Scheme.Hom.comp_app] at h
  have hsub : Function.Surjective (ι.imageι.app U) :=
    ι.ker.subschemeι_app_surjective ⟨U, hU⟩
  have h2 : Function.Surjective (ι.toImage.app (ι.imageι ⁻¹ᵁ U)) :=
    (ConcreteCategory.bijective_of_isIso _).2
  have hbij := ConcreteCategory.bijective_of_isIso (X.presheaf.map (eqToHom heq).op)
  intro y
  obtain ⟨z, hz⟩ := h2.comp hsub (X.presheaf.map (eqToHom heq).op y)
  refine ⟨z, hbij.1 ?_⟩
  have hz' : (ι.imageι.app U ≫ ι.toImage.app (ι.imageι ⁻¹ᵁ U)) z =
      X.presheaf.map (eqToHom heq).op y := hz
  rw [h] at hz'
  exact hz'

/-- For any closed immersion `ι : X ⟶ W` and `x : X`, the kernel of the surjective stalk map
`ι.stalkMap x` is `ι.ker.stalkIdeal (ι x)`. -/
theorem ker_stalkMap_eq_stalkIdeal {W X : Scheme.{u}} (ι : X ⟶ W) [IsClosedImmersion ι] (x : X) :
    RingHom.ker (ι.stalkMap x).hom = ι.ker.stalkIdeal (ι x) := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (ι x))
  have hV : IsAffineOpen (ι ⁻¹ᵁ U) := hU.preimage ι
  have hxV : x ∈ ι ⁻¹ᵁ U := hxU
  rw [ι.ker.stalkIdeal_eq_map_germ ⟨U, hU⟩ (ι x) hxU, ι.ker_apply ⟨U, hU⟩]
  let P : Ideal Γ(W, U) := (hU.primeIdealOf ⟨ι x, hxU⟩).asIdeal
  let Q : Ideal Γ(X, ι ⁻¹ᵁ U) := (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  let _ : Algebra Γ(W, U) (W.presheaf.stalk (ι x)) := (W.presheaf.germ U (ι x) hxU).hom.toAlgebra
  let _ : Algebra Γ(X, ι ⁻¹ᵁ U) (X.presheaf.stalk x) :=
    (X.presheaf.germ (ι ⁻¹ᵁ U) x hxV).hom.toAlgebra
  have _ : IsLocalization P.primeCompl (W.presheaf.stalk (ι x)) :=
    hU.isLocalization_stalk ⟨ι x, hxU⟩
  have _ : IsLocalization Q.primeCompl (X.presheaf.stalk x) :=
    hV.isLocalization_stalk ⟨x, hxV⟩
  have hgerm : ∀ a : Γ(W, U),
      (ι.stalkMap x) (W.presheaf.germ U (ι x) hxU a) =
        X.presheaf.germ (ι ⁻¹ᵁ U) x hxV ((ι.app U) a) := fun a ↦
    congrArg (fun f : Γ(W, U) ⟶ X.presheaf.stalk x ↦ f a) (ι.germ_stalkMap U x hxV)
  have hPQ : Q.comap (ι.app U).hom = P := by
    ext r
    rw [Ideal.mem_comap, ← not_iff_not]
    change (ι.app U) r ∈ Q.primeCompl ↔ r ∈ P.primeCompl
    rw [← IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x) Q ((ι.app U) r),
      ← IsLocalization.AtPrime.isUnit_to_map_iff (W.presheaf.stalk (ι x)) P r]
    change IsUnit (X.presheaf.germ (ι ⁻¹ᵁ U) x hxV ((ι.app U) r)) ↔
      IsUnit (W.presheaf.germ U (ι x) hxU r)
    rw [← hgerm r]
    exact ⟨fun hu ↦ isUnit_of_map_unit (ι.stalkMap x).hom _ hu,
      fun hu ↦ hu.map (ι.stalkMap x).hom⟩
  ext z
  obtain ⟨⟨r, s⟩, hz⟩ := IsLocalization.surj P.primeCompl z
  have hs_unit : IsUnit (W.presheaf.germ U (ι x) hxU s.1) :=
    IsLocalization.map_units (W.presheaf.stalk (ι x)) s
  have hmem_z : z ∈ (RingHom.ker (ι.app U).hom).map (W.presheaf.germ U (ι x) hxU).hom ↔
      z * W.presheaf.germ U (ι x) hxU s.1 ∈
        (RingHom.ker (ι.app U).hom).map (W.presheaf.germ U (ι x) hxU).hom :=
    ⟨fun h ↦ Ideal.mul_mem_right _ _ h, fun h ↦ by
      obtain ⟨u, hu⟩ := hs_unit
      have : z = (z * W.presheaf.germ U (ι x) hxU s.1) * ↑u⁻¹ := by
        rw [← hu, mul_assoc, Units.mul_inv, mul_one]
      rw [this]; exact Ideal.mul_mem_right _ _ h⟩
  have hker_z : (ι.stalkMap x) z = 0 ↔
      (ι.stalkMap x) (z * W.presheaf.germ U (ι x) hxU s.1) = 0 := by
    rw [map_mul]
    have hsu : IsUnit ((ι.stalkMap x) (W.presheaf.germ U (ι x) hxU s.1)) :=
      hs_unit.map (ι.stalkMap x).hom
    exact ⟨fun h ↦ by rw [h, zero_mul], fun h ↦ hsu.mul_left_eq_zero.mp h⟩
  rw [RingHom.mem_ker]
  change (ι.stalkMap x) z = 0 ↔
    z ∈ (RingHom.ker (ι.app U).hom).map (W.presheaf.germ U (ι x) hxU).hom
  rw [hker_z, hmem_z]
  change (ι.stalkMap x) (z * algebraMap Γ(W, U) _ s.1) = 0 ↔
    z * algebraMap Γ(W, U) _ s.1 ∈ (RingHom.ker (ι.app U).hom).map (algebraMap Γ(W, U) _)
  rw [hz]
  constructor
  · intro h0
    have hX0 : algebraMap Γ(X, ι ⁻¹ᵁ U) (X.presheaf.stalk x) ((ι.app U) r) = 0 := by
      change X.presheaf.germ (ι ⁻¹ᵁ U) x hxV ((ι.app U) r) = 0
      rw [← hgerm r]; exact h0
    obtain ⟨t', ht'⟩ := (IsLocalization.map_eq_zero_iff Q.primeCompl (X.presheaf.stalk x)
      ((ι.app U) r)).mp hX0
    obtain ⟨t, ht⟩ := isClosedImmersion_app_surjective ι hU t'.1
    have htP : t ∈ P.primeCompl := by
      rw [Ideal.mem_primeCompl_iff, ← hPQ, Ideal.mem_comap, ht]; exact t'.2
    have htr_ker : t * r ∈ RingHom.ker (ι.app U).hom := by
      rw [RingHom.mem_ker, map_mul, ht, ht']
    obtain ⟨u, hu⟩ := IsLocalization.map_units (W.presheaf.stalk (ι x)) ⟨t, htP⟩
    have hmem_tr : algebraMap Γ(W, U) (W.presheaf.stalk (ι x)) (t * r) ∈
        (RingHom.ker (ι.app U).hom).map (algebraMap Γ(W, U) _) :=
      Ideal.mem_map_of_mem _ htr_ker
    rw [map_mul, ← hu] at hmem_tr
    have : algebraMap Γ(W, U) (W.presheaf.stalk (ι x)) r =
        ↑u⁻¹ * (↑u * algebraMap Γ(W, U) (W.presheaf.stalk (ι x)) r) := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [this]; exact Ideal.mul_mem_left _ _ hmem_tr
  · intro hmem
    rw [IsLocalization.mem_map_algebraMap_iff P.primeCompl (W.presheaf.stalk (ι x))] at hmem
    obtain ⟨⟨⟨a, ha⟩, t⟩, hat⟩ := hmem
    rw [RingHom.mem_ker] at ha
    have h1 := congrArg (ι.stalkMap x) hat
    rw [map_mul] at h1
    change (ι.stalkMap x) (W.presheaf.germ U (ι x) hxU r) *
        (ι.stalkMap x) (W.presheaf.germ U (ι x) hxU t.1) =
      (ι.stalkMap x) (W.presheaf.germ U (ι x) hxU a) at h1
    rw [hgerm a, ha, map_zero] at h1
    have htu : IsUnit ((ι.stalkMap x) (W.presheaf.germ U (ι x) hxU t.1)) :=
      (IsLocalization.map_units (W.presheaf.stalk (ι x)) t).map (ι.stalkMap x).hom
    exact htu.mul_left_eq_zero.mp h1

/-- For a closed immersion `ι : X ⟶ W` and `x : X`, the stalk `𝒪_{X, x}` is canonically
isomorphic to `𝒪_{W, ι x} ⧸ ι.ker.stalkIdeal (ι x)`. -/
noncomputable def stalkQuotEquiv {W X : Scheme.{u}} (ι : X ⟶ W)
    [IsClosedImmersion ι] (x : X) :
    (W.presheaf.stalk (ι x) ⧸ ι.ker.stalkIdeal (ι x)) ≃+* X.presheaf.stalk x :=
  (Ideal.quotEquivOfEq (ker_stalkMap_eq_stalkIdeal ι x).symm).trans
    (RingHom.quotientKerEquivOfSurjective (ι.stalkMap_surjective x))

/-- On a locally Noetherian scheme `W`, the closed subscheme `I.subscheme` of an ideal sheaf `I`
is regular if and only if `𝒪_{W, w} ⧸ I.stalkIdeal w` is a regular local ring for every
`w ∈ I.support`. -/
theorem isRegular_subscheme_iff_forall_stalk_quotient {W : Scheme.{u}} [IsLocallyNoetherian W]
    (I : W.IdealSheafData) :
    IsRegular I.subscheme ↔
      ∀ w ∈ I.support, IsRegularLocalRing (W.presheaf.stalk w ⧸ I.stalkIdeal w) := by
  have _ : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  constructor
  · intro hreg w hw
    obtain ⟨z, rfl⟩ : w ∈ Set.range I.subschemeι := by
      rwa [Scheme.IdealSheafData.range_subschemeι]
    have _ : IsRegularLocalRing (I.subscheme.presheaf.stalk z) := hreg.isRegularLocalRing_stalk z
    let e := (stalkQuotEquiv I.subschemeι z).symm
    have heq : I.subschemeι.ker = I := I.ker_subschemeι
    exact .of_ringEquiv (e.trans (Ideal.quotEquivOfEq (by rw [heq])))
  · intro hall
    refine ⟨fun z ↦ ?_⟩
    have hz : I.subschemeι z ∈ I.support := by
      change I.subschemeι z ∈ (I.support : Set W)
      rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨z, rfl⟩
    have _ : IsRegularLocalRing
        (W.presheaf.stalk (I.subschemeι z) ⧸ I.stalkIdeal (I.subschemeι z)) :=
      hall (I.subschemeι z) hz
    have heq : I.subschemeι.ker = I := I.ker_subschemeι
    exact .of_ringEquiv ((Ideal.quotEquivOfEq (by rw [heq])).symm.trans
      (stalkQuotEquiv I.subschemeι z))

/-- On `Spec R`, the stalk ideal of `ofIdealTop (J.map (ΓSpecIso R).inv.hom)` corresponds under
`Spec.stalkIso R x` to `J.map (algebraMap R (Localization.AtPrime x.asIdeal))`. -/
theorem map_stalkIso_stalkIdeal_ofIdealTop (R : CommRingCat.{u}) (J : Ideal R)
    (x : PrimeSpectrum R) :
    ((Scheme.IdealSheafData.ofIdealTop (J.map (Scheme.ΓSpecIso R).inv.hom)).stalkIdeal x).map
        (Spec.stalkIso R x).hom.hom =
      J.map (algebraMap R (Localization.AtPrime x.asIdeal)) := by
  let x' : Spec R := x
  have hst := Scheme.IdealSheafData.stalkIdeal_eq_map_germ
    (Scheme.IdealSheafData.ofIdealTop (J.map (Scheme.ΓSpecIso R).inv.hom))
    ⟨⊤, isAffineOpen_top _⟩ x' trivial
  have hid : (Scheme.IdealSheafData.ofIdealTop
      (J.map (Scheme.ΓSpecIso R).inv.hom)).ideal ⟨⊤, isAffineOpen_top _⟩ =
      J.map (Scheme.ΓSpecIso R).inv.hom := by
    simp [Scheme.IdealSheafData.ofIdealTop_ideal]
  rw [hst, hid, Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
  change Ideal.map (CommRingCat.Hom.hom
    ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ x trivial ≫ (Spec.stalkIso R x).hom)) J = _
  rw [Spec.germ_stalkMapIso_hom, Iso.inv_hom_id_assoc]
  rfl

end ClosedImmersionStalks

/-! ### Section 2: Regularity and Krull dimension bounds for blowups of regular subschemes -/

section RegularSubschemeBlowup

/-- In any Noetherian ring `B` with a non-zero-divisor `xB`, if `dim (B ⧸ (xB)) ≤ d - 1` and
`dim (Localization.Away xB) ≤ d`, then `dim B ≤ d` (for `1 ≤ d`). -/
private theorem ringKrullDim_le_of_quotient_and_away {B : Type u} [CommRing B] [IsNoetherianRing B]
    {d : ℕ} (hd : 1 ≤ d) {xB : B} (hxB : xB ∈ nonZeroDivisors B)
    (hquot : ringKrullDim (B ⧸ Ideal.span {xB}) ≤ ((d - 1 : ℕ) : WithBot ℕ∞))
    (haway : ringKrullDim (Localization.Away xB) ≤ (d : WithBot ℕ∞)) :
    ringKrullDim B ≤ (d : WithBot ℕ∞) := by
  refine (ringKrullDim_le_iff_height_le d).mpr fun P hP ↦ ?_
  rw [← IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P)]
  by_cases hxP : xB ∈ P
  · let Q : Ideal (B ⧸ Ideal.span {xB}) := P.map (Ideal.Quotient.mk (Ideal.span {xB}))
    have hle : Ideal.span {xB} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hxP
    have hQ : Q.IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
    let xP : Localization.AtPrime P := algebraMap B (Localization.AtPrime P) xB
    have hxP_mem : xP ∈ maximalIdeal (Localization.AtPrime P) :=
      (IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P)) ▸
        Ideal.mem_map_of_mem _ hxP
    have hxP_reg : xP ∈ nonZeroDivisors (Localization.AtPrime P) :=
      mem_nonZeroDivisors_iff_left.mpr fun z hz ↦ by
        obtain ⟨⟨b, s⟩, hzs⟩ := IsLocalization.surj P.primeCompl z
        have h0 : algebraMap B (Localization.AtPrime P) (xB * b) = 0 := by
          rw [map_mul, ← hzs]; linear_combination hz * algebraMap B (Localization.AtPrime P) s.1
        obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl _ _).mp h0
        have htb : (t : B) * b = 0 :=
          (mem_nonZeroDivisors_iff_left.mp hxB) _ (by linear_combination ht)
        have hzb : algebraMap B (Localization.AtPrime P) b = 0 :=
          (IsLocalization.map_eq_zero_iff P.primeCompl _ _).mpr ⟨t, htb⟩
        rw [hzb] at hzs
        exact (IsLocalization.map_units (Localization.AtPrime P) s).mul_left_eq_zero.mp hzs
    have hsucc : ringKrullDim (Localization.AtPrime P ⧸ Ideal.span {xP}) + 1 =
        ringKrullDim (Localization.AtPrime P) :=
      ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
        hxP_reg hxP_mem
    let qMap : B →+* Localization.AtPrime Q :=
      (algebraMap (B ⧸ Ideal.span {xB}) (Localization.AtPrime Q)).comp
        (Ideal.Quotient.mk (Ideal.span {xB}))
    have hqMap_units : ∀ s : P.primeCompl, IsUnit (qMap s.1) := fun s ↦ by
      have hsQ : Ideal.Quotient.mk (Ideal.span {xB}) s.1 ∈ Q.primeCompl := by
        rw [Ideal.mem_primeCompl_iff]
        intro hmem
        have h1 : s.1 ∈ Q.comap (Ideal.Quotient.mk (Ideal.span {xB})) := hmem
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at h1
        change s.1 ∈ P ⊔ RingHom.ker (Ideal.Quotient.mk (Ideal.span {xB})) at h1
        rw [Ideal.mk_ker, sup_eq_left.mpr hle] at h1
        exact s.2 h1
      exact IsLocalization.map_units (Localization.AtPrime Q) ⟨_, hsQ⟩
    let φ : Localization.AtPrime P →+* Localization.AtPrime Q := IsLocalization.lift hqMap_units
    have hφ_ker : RingHom.ker φ = Ideal.span {xP} := by
      apply le_antisymm
      · intro z hz
        obtain ⟨⟨b, s⟩, hzs⟩ := IsLocalization.surj P.primeCompl z
        have hφb : φ (algebraMap B _ b) = 0 := by
          rw [← hzs, map_mul, RingHom.mem_ker.mp hz, zero_mul]
        have hqb : algebraMap (B ⧸ Ideal.span {xB}) (Localization.AtPrime Q)
            (Ideal.Quotient.mk (Ideal.span {xB}) b) = 0 := by
          simpa [φ, qMap] using hφb
        obtain ⟨⟨tbar, htbar⟩, htb⟩ := (IsLocalization.map_eq_zero_iff Q.primeCompl _ _).mp hqb
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective tbar
        have htP : t ∈ P.primeCompl := fun ht ↦ htbar (Ideal.mem_map_of_mem _ ht)
        have htb_mem : t * b ∈ Ideal.span {xB} := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]; exact htb
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp htb_mem
        obtain ⟨u, hu⟩ :=
          IsLocalization.map_units (Localization.AtPrime P) ⟨t * s.1, P.primeCompl.mul_mem htP s.2⟩
        have hmul : algebraMap B (Localization.AtPrime P) (t * s.1) * z =
            xP * algebraMap B (Localization.AtPrime P) c := by
          calc algebraMap B (Localization.AtPrime P) (t * s.1) * z
              = algebraMap B (Localization.AtPrime P) t *
                  (z * algebraMap B (Localization.AtPrime P) s.1) := by rw [map_mul]; ring
            _ = algebraMap B (Localization.AtPrime P) (t * b) := by rw [hzs, map_mul]
            _ = xP * algebraMap B (Localization.AtPrime P) c := by rw [hc, map_mul]
        rw [Ideal.mem_span_singleton]
        refine ⟨(u⁻¹ : _) * algebraMap B (Localization.AtPrime P) c, ?_⟩
        calc z = (u⁻¹ : _) * ((u : _) * z) := by rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = (u⁻¹ : _) * (xP * algebraMap B (Localization.AtPrime P) c) := by rw [hu, hmul]
          _ = xP * ((u⁻¹ : _) * algebraMap B (Localization.AtPrime P) c) := by ring
      · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
        simp [φ, qMap, xP, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self xB)]
    have hφ_surj : Function.Surjective φ := by
      intro w
      obtain ⟨⟨bbar, sbar⟩, hws⟩ := IsLocalization.surj Q.primeCompl w
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective bbar
      obtain ⟨s, hs_eq⟩ := Ideal.Quotient.mk_surjective sbar.1
      have hsP : s ∈ P.primeCompl := fun hs ↦ sbar.2 (hs_eq ▸ Ideal.mem_map_of_mem _ hs)
      refine ⟨IsLocalization.mk' (Localization.AtPrime P) b ⟨s, hsP⟩, ?_⟩
      have hmul : w * algebraMap (B ⧸ Ideal.span {xB}) (Localization.AtPrime Q) sbar.1 =
          φ (IsLocalization.mk' (Localization.AtPrime P) b ⟨s, hsP⟩) *
            algebraMap (B ⧸ Ideal.span {xB}) (Localization.AtPrime Q) sbar.1 := by
        rw [hws]
        have h1 : φ (IsLocalization.mk' (Localization.AtPrime P) b ⟨s, hsP⟩ *
            algebraMap B (Localization.AtPrime P) s) =
            φ (algebraMap B (Localization.AtPrime P) b) :=
          congrArg φ (IsLocalization.mk'_spec _ b ⟨s, hsP⟩)
        rw [map_mul] at h1
        simpa [φ, qMap, hs_eq] using h1.symm
      exact (IsLocalization.map_units (Localization.AtPrime Q) sbar).mul_right_cancel hmul.symm
    let eQ : (Localization.AtPrime P ⧸ Ideal.span {xP}) ≃+* Localization.AtPrime Q :=
      (Ideal.quotEquivOfEq hφ_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ_surj)
    have hdimQ : ringKrullDim (Localization.AtPrime Q) ≤ ((d - 1 : ℕ) : WithBot ℕ∞) :=
      (ringKrullDim_localization_le Q.primeCompl _).trans hquot
    rw [← hsucc, ringKrullDim_eq_of_ringEquiv eQ]
    calc ringKrullDim (Localization.AtPrime Q) + 1
        ≤ ((d - 1 : ℕ) : WithBot ℕ∞) + 1 := add_le_add_left hdimQ 1
      _ = (d : WithBot ℕ∞) := by norm_cast; omega
  · have hdisj : Disjoint (Submonoid.powers xB : Set B) (P : Set B) := by
      rw [Set.disjoint_left]
      rintro _ ⟨n, rfl⟩ hmem
      exact hxP (hP.mem_of_pow_mem n hmem)
    let Q : Ideal (Localization.Away xB) := P.map (algebraMap B (Localization.Away xB))
    have hQ : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers xB) _ P hP hdisj
    have hcomap : Q.comap (algebraMap B (Localization.Away xB)) = P :=
      IsLocalization.under_map_of_isPrime_disjoint (.powers xB) _ hP hdisj
    let e₁ : Localization.AtPrime Q ≃+*
        Localization.AtPrime (Q.comap (algebraMap B (Localization.Away xB))) :=
      (IsLocalization.localizationLocalizationAtPrimeIsoLocalization
        (.powers xB) Q).symm.toRingEquiv
    let e₂ : Localization.AtPrime (Q.comap (algebraMap B (Localization.Away xB))) ≃+*
        Localization.AtPrime P :=
      IsLocalization.ringEquivOfRingEquiv
        (M := (Q.comap (algebraMap B (Localization.Away xB))).primeCompl)
        (T := P.primeCompl) _ _ (RingEquiv.refl B)
        (by ext r; simp [Ideal.mem_primeCompl_iff, hcomap])
    rw [← ringKrullDim_eq_of_ringEquiv (e₁.trans e₂)]
    exact (ringKrullDim_localization_le Q.primeCompl _).trans haway

/-- Dimension bound for any affine blowup chart of a regular parameter ideal
`I = (x_0, ..., x_{r-1})` in a `d`-dimensional regular local ring `R`:
`ringKrullDim R[I / x_{i₀}] ≤ d`. -/
theorem ringKrullDim_affineBlowup_of_regularSystem_le {R : Type u} [CommRing R]
    [IsRegularLocalRing R] {d r : ℕ} (hr : r ≤ d) {x : Fin d → R}
    (hx_span : Ideal.span (Set.range x) = maximalIdeal R)
    (hx_rank : (maximalIdeal R).spanFinrank = d) {I : Ideal R}
    (hI : I = Ideal.span (x '' {j : Fin d | (j : ℕ) < r})) (i₀ : Fin r) :
    ringKrullDim (I.affineBlowup (x (Fin.castLE hr i₀))
      (Localization.Away (x (Fin.castLE hr i₀)))) ≤ (d : WithBot ℕ∞) := by
  classical
  let a := x (Fin.castLE hr i₀)
  let B := I.affineBlowup a (Localization.Away a)
  have hr_pos : 1 ≤ r := Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt i₀.2)
  have hd_pos : 1 ≤ d := hr_pos.trans hr
  have hB_fg : B.FG := by
    dsimp only [B, a]; rw [IsRegularLocalRing.affineBlowup_eq_adjoin_ne hr x hI i₀]
    exact ⟨Finset.univ.image (fun j : {j : Fin r // j ≠ i₀} ↦
      (TauCeti.Localization.divBy (x (Fin.castLE hr j.1)) a : Localization.Away a)),
      by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
  have _ : Algebra.FiniteType R B := ⟨B.fg_top.mpr hB_fg⟩
  have _ : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing R B
  have hreg_a : algebraMap R B a ∈ nonZeroDivisors B :=
    Ideal.isRegular_algebraMap_affineBlowup.mem_nonZeroDivisors
  have hdimR : ringKrullDim R = (d : WithBot ℕ∞) := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, hx_rank]
  have hdim_quot : ringKrullDim (B ⧸ Ideal.span {algebraMap R B a}) ≤
      ((d - 1 : ℕ) : WithBot ℕ∞) := by
    have ha_mem : a ∈ I := by rw [hI]; exact Ideal.subset_span ⟨Fin.castLE hr i₀, i₀.2, rfl⟩
    let _ : Algebra (R ⧸ I) (B ⧸ Ideal.span {algebraMap R B a}) :=
      IsRegularLocalRing.affineBlowupQuotientAlgebra ha_mem
    let e : MvPolynomial {j : Fin r // j ≠ i₀} (R ⧸ I) ≃+*
        (B ⧸ Ideal.span {algebraMap R B a}) :=
      (IsRegularLocalRing.mvPolynomialAlgEquivAffineBlowupQuotient
        hr hx_span hx_rank hI i₀).toRingEquiv
    have hdimRI : ringKrullDim (R ⧸ I) = ((d - r : ℕ) : WithBot ℕ∞) :=
      IsRegularLocalRing.ringKrullDim_quotient_of_regularSystem hr hx_span hx_rank hI
    have hcard : Nat.card {j : Fin r // j ≠ i₀} = r - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_unique]
    have _ : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr <|
      ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top <| by
        rw [hI, ← hx_span]; exact Ideal.span_mono (Set.image_subset_range x _)
    rw [← ringKrullDim_eq_of_ringEquiv e,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, hdimRI, hcard]
    have hnat : (d - r) + (r - 1) = d - 1 := by omega
    norm_cast
    exact hnat.le
  have hdim_away : ringKrullDim (Localization.Away (algebraMap R B a)) ≤ (d : WithBot ℕ∞) := by
    have _ := isLocalization_powers_algebraMap_affineBlowup I a
    let eAway : Localization.Away (algebraMap R B a) ≃+* Localization.Away a :=
      (IsLocalization.algEquiv (Submonoid.powers (algebraMap R B a))
        (Localization.Away (algebraMap R B a)) (Localization.Away a)).toRingEquiv
    rw [ringKrullDim_eq_of_ringEquiv eAway]
    exact (ringKrullDim_localization_le (Submonoid.powers a) _).trans hdimR.le
  exact ringKrullDim_le_of_quotient_and_away hd_pos hreg_a hdim_quot hdim_away

/-- **Blowing up a regular scheme along a regular closed subscheme preserves regularity and the
Krull dimension bound `≤ d`**. -/
theorem isRegular_and_dim_blowup_of_isRegular_subscheme {W : Scheme.{u}} [IsRegular W]
    {d : ℕ} (hdim : topologicalKrullDim W ≤ d) (I : W.IdealSheafData) [IsRegular I.subscheme] :
    IsRegular I.blowup ∧ topologicalKrullDim I.blowup ≤ d := by
  refine ⟨I.isRegular_blowup_of_isRegular_subscheme, ?_⟩
  rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
  refine iSup_le fun z ↦ ?_
  rw [← ringKrullDim_stalk_eq_coheight z]
  let w : W := I.blowupToBase z
  have _ : IsRegularLocalRing (W.presheaf.stalk w) := ‹IsRegular W›.isRegularLocalRing_stalk w
  have hdimw : ringKrullDim (W.presheaf.stalk w) ≤ d := by
    rw [ringKrullDim_stalk_eq_coheight w]
    calc (Order.coheight w : WithBot ℕ∞)
        ≤ ⨆ x : W, (Order.coheight x : WithBot ℕ∞) :=
          le_iSup (fun x : W ↦ (Order.coheight x : WithBot ℕ∞)) w
      _ = topologicalKrullDim W := (TauCeti.topologicalKrullDim_eq_iSup_coheight W).symm
      _ ≤ d := hdim
  by_cases hw : w ∈ I.support
  · obtain ⟨u, hu, -⟩ := exists_blowupStalkChart_eq_of_blowupToBase_eq I w rfl
    have hiso : IsIso ((blowupStalkChart I w).stalkMap u) := isIso_stalkMap_blowupStalkChart I w u
    let e_st := (@asIso _ _ _ _ _ hiso).commRingCatIsoToRingEquiv
    rw [← hu, ringKrullDim_eq_of_ringEquiv e_st]
    have _ : IsRegularLocalRing (W.presheaf.stalk w ⧸ I.stalkIdeal w) :=
      (isRegular_subscheme_iff_forall_stalk_quotient I).mp ‹IsRegular I.subscheme› w hw
    obtain ⟨m, r, x, hr, hx_span, hx_rank, hJ⟩ :=
      Ideal.exists_regularSystem_of_quotient (I.stalkIdeal w)
    have hm_le : m ≤ d := by
      have hm_eq : ringKrullDim (W.presheaf.stalk w) = (m : WithBot ℕ∞) := by
        rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, hx_rank]
      rw [hm_eq] at hdimw
      exact_mod_cast hdimw
    let s : Fin r → W.presheaf.stalk w := fun k ↦ x (Fin.castLE hr k)
    have hs_span : Ideal.span (Set.range s) = I.stalkIdeal w := by
      rw [hJ]; congr 1; ext a
      simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, s]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨Fin.castLE hr k, k.2, hk⟩, fun ⟨j, hj, haj⟩ ↦ ⟨⟨j.1, hj⟩, haj⟩⟩
    obtain ⟨k, q, hqk⟩ := TopologicalSpace.Opens.mem_iSup.mp
      ((iSup_opensRange_affineBlowupι (I := I.stalkIdeal w) hs_span).ge
        (show u ∈ (⊤ : (Proj (grade (I.stalkIdeal w))).Opens) from trivial))
    have _ : q.asIdeal.IsPrime := q.2
    let ι_k := affineBlowupι (Localization.Away (s k))
      (hs_span ▸ Ideal.subset_span (Set.mem_range_self k))
    have hiso_k : IsIso (ι_k.stalkMap q) := inferInstance
    let e_k := (@asIso _ _ _ _ _ hiso_k).commRingCatIsoToRingEquiv.trans
      (Spec.stalkIso (.of _) q).commRingCatIsoToRingEquiv
    rw [← hqk, ringKrullDim_eq_of_ringEquiv e_k]
    have hdimB : ringKrullDim ((I.stalkIdeal w).affineBlowup (s k) (Localization.Away (s k))) ≤
        (m : WithBot ℕ∞) :=
      ringKrullDim_affineBlowup_of_regularSystem_le hr hx_span hx_rank hJ k
    exact (ringKrullDim_localization_le q.asIdeal.primeCompl _).trans
      (hdimB.trans (by exact_mod_cast hm_le))
  · let Ucompl : W.Opens := I.support.compl
    have hdisj : Disjoint (Ucompl : Set W) (I.support : Set W) := disjoint_compl_left
    have _ : IsIso (I.blowupToBase ∣_ Ucompl) :=
      I.isIso_blowupToBase_restrict_of_disjoint_support hdisj
    have hiso_z : IsIso (I.blowupToBase.stalkMap z) :=
      isIso_stalkMap_of_isIso_morphismRestrict I.blowupToBase (U := Ucompl) hw
    let e := (@asIso _ _ _ _ _ hiso_z).commRingCatIsoToRingEquiv
    exact (ringKrullDim_eq_of_ringEquiv e.symm).le.trans hdimw

/-- Any closed point `w` of a regular scheme `W` defines a regular closed subscheme
`(pointIdeal W w hw).subscheme`. -/
theorem isRegular_subscheme_pointIdeal {W : Scheme.{u}} [IsRegular W]
    {w : W} (hw : IsClosed ({w} : Set W)) :
    IsRegular (pointIdeal W w hw).subscheme := by
  rw [isRegular_subscheme_iff_forall_stalk_quotient]
  intro y hy
  have hyw : y = w := by
    have : y ∈ ((pointIdeal W w hw).support : Set W) := hy
    simpa [support_pointIdeal] using this
  subst hyw
  rw [stalkIdeal_pointIdeal_self]
  let _ : Field (W.presheaf.stalk y ⧸ maximalIdeal (W.presheaf.stalk y)) :=
    Ideal.Quotient.field (maximalIdeal (W.presheaf.stalk y))
  exact (isRegularLocalRing_iff _).mpr (by
    rw [IsLocalRing.maximalIdeal_eq_bot, Submodule.spanFinrank_bot, ringKrullDim_eq_zero_of_field]
    rfl)

/-- **Point blowup of a regular scheme of dimension `≤ 3`**: blowing up any closed point `w` of a
regular scheme `W` with `topologicalKrullDim W ≤ 3` preserves regularity and `dim ≤ 3`. -/
theorem isRegular_and_dim_pointBlowup_le_three {W : Scheme.{u}} [IsRegular W]
    (hdim : topologicalKrullDim W ≤ 3) {w : W} (hw : IsClosed ({w} : Set W)) :
    IsRegular (pointIdeal W w hw).blowup ∧
      topologicalKrullDim (pointIdeal W w hw).blowup ≤ 3 := by
  have _ : IsRegular (pointIdeal W w hw).subscheme := isRegular_subscheme_pointIdeal hw
  exact isRegular_and_dim_blowup_of_isRegular_subscheme hdim (pointIdeal W w hw)

/-- If `I : W.IdealSheafData` on a regular 3-fold `W` has stalk generated by two elements of a
regular system of parameters at every coheight-3 point in `I.support` and equal to `maximalIdeal`
at every point of `I.support` of coheight `≤ 2`, then `I.subscheme` is regular. -/
theorem isRegular_subscheme_regularCurve {W : Scheme.{u}} [IsRegular W]
    (hdim : topologicalKrullDim W ≤ 3) (I : W.IdealSheafData)
    (hcurve : ∀ w ∈ I.support,
      (Order.coheight w = 3 →
        ∃ u v z : W.presheaf.stalk w,
          Ideal.span {u, v, z} = maximalIdeal (W.presheaf.stalk w) ∧
          I.stalkIdeal w = Ideal.span {u, z}) ∧
      (Order.coheight w ≤ 2 → I.stalkIdeal w = maximalIdeal (W.presheaf.stalk w))) :
    IsRegular I.subscheme := by
  rw [isRegular_subscheme_iff_forall_stalk_quotient]
  intro w hw
  have _ : IsRegularLocalRing (W.presheaf.stalk w) := ‹IsRegular W›.isRegularLocalRing_stalk w
  have hco_le : Order.coheight w ≤ 3 := by
    have h1 : (Order.coheight w : WithBot ℕ∞) ≤ 3 :=
      (le_iSup (fun x : W ↦ (Order.coheight x : WithBot ℕ∞)) w).trans
        ((TauCeti.topologicalKrullDim_eq_iSup_coheight W).symm ▸ hdim)
    exact WithBot.coe_le_coe.mp h1
  by_cases h3 : Order.coheight w = 3
  · obtain ⟨u, v, z, huvz, hIuz⟩ := (hcurve w hw).1 h3
    let x : Fin 3 → W.presheaf.stalk w := ![u, z, v]
    have hx_span : Ideal.span (Set.range x) = maximalIdeal (W.presheaf.stalk w) := by
      rw [← huvz]; congr 1; ext a; simp [x]; tauto
    have hx_rank : (maximalIdeal (W.presheaf.stalk w)).spanFinrank = 3 := by
      have hdimw : ringKrullDim (W.presheaf.stalk w) = (3 : WithBot ℕ∞) := by
        rw [ringKrullDim_stalk_eq_coheight w, h3]; rfl
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal] at hdimw
      exact_mod_cast hdimw
    have hI_eq : I.stalkIdeal w = Ideal.span (x '' {j : Fin 3 | (j : ℕ) < 2}) := by
      rw [hIuz]; congr 1; ext a
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image, Set.mem_ofPred_eq,
        Fin.exists_fin_succ, Fin.val_zero, Fin.val_succ, x, Matrix.cons_val_zero,
        Matrix.cons_val_succ]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inl ⟨by omega, rfl⟩
        · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
      · rintro (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨i, _⟩)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · omega
        · exact Fin.elim0 i
    exact IsRegularLocalRing.isRegularLocalRing_quotient_of_regularSystem
      (d := 3) (r := 2) (by omega) hx_span hx_rank hI_eq
  · have hco2 : Order.coheight w ≤ 2 := by
      cases hco : Order.coheight w with
      | top => rw [hco] at hco_le; exact absurd hco_le (by decide)
      | coe n =>
        rw [hco] at hco_le h3
        have hn3 : n ≤ 3 := by exact_mod_cast hco_le
        have hne3 : n ≠ 3 := fun h ↦ h3 (by rw [h]; rfl)
        exact_mod_cast (show n ≤ 2 by omega)
    rw [(hcurve w hw).2 hco2]
    let _ : Field (W.presheaf.stalk w ⧸ maximalIdeal (W.presheaf.stalk w)) :=
      Ideal.Quotient.field (maximalIdeal (W.presheaf.stalk w))
    exact (isRegularLocalRing_iff _).mpr (by
      rw [IsLocalRing.maximalIdeal_eq_bot, Submodule.spanFinrank_bot,
        ringKrullDim_eq_zero_of_field]
      rfl)

/-- **Regular-curve blowup on a regular 3-fold**: if `I : W.IdealSheafData` has stalk generated by
two elements of a regular system of parameters at every coheight-3 point in `I.support` and equal
to `maximalIdeal` at every point of `I.support` of coheight `≤ 2`, then `I.blowup` is regular of
Krull dimension `≤ 3`. -/
theorem isRegular_and_dim_regularCurveBlowup_le_three {W : Scheme.{u}} [IsRegular W]
    (hdim : topologicalKrullDim W ≤ 3) (I : W.IdealSheafData)
    (hcurve : ∀ w ∈ I.support,
      (Order.coheight w = 3 →
        ∃ u v z : W.presheaf.stalk w,
          Ideal.span {u, v, z} = maximalIdeal (W.presheaf.stalk w) ∧
          I.stalkIdeal w = Ideal.span {u, z}) ∧
      (Order.coheight w ≤ 2 → I.stalkIdeal w = maximalIdeal (W.presheaf.stalk w))) :
    IsRegular I.blowup ∧ topologicalKrullDim I.blowup ≤ 3 := by
  have _ : IsRegular I.subscheme := isRegular_subscheme_regularCurve hdim I hcurve
  exact isRegular_and_dim_blowup_of_isRegular_subscheme hdim I

end RegularSubschemeBlowup

end AlgebraicGeometry
