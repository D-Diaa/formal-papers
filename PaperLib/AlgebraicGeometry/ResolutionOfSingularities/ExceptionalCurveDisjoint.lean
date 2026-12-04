/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.ExceptionalTransversality

import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CurveBlowupChart
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.HypersurfaceChart
import Mathlib.AlgebraicGeometry.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.Scheme.StalkSpecializes
import TauCeti.RingTheory.CohenMacaulay.Height
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.DimensionTwo
import TauCeti.RingTheory.RegularLocalRing.Quotient

/-!
# Pairwise Disjointness of Equimultiple Curves and Exceptional Divisor Containment

Building on `ExceptionalTransversality`, this module establishes pairwise disjointness of
equimultiple curves after blowing up a 0-dimensional equimultiple locus and its permanence under
sequences of regular equimultiple curve blowups.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing TauCeti
open TauCeti.AlgebraicGeometry reesAlgebra

namespace AlgebraicGeometry

/-! ### Section 3: Pairwise Disjointness of Equimultiple Curves & Exceptional Inclusion -/

section DisjointEquimultipleCurves

/-- Auxiliary: stalk ideal of `J := vanishingIdeal ⟨closure {η}, _⟩` at `w ∈ closure {η}`
equals the specialization comap of `maximalIdeal (𝒪_{W, η})`. -/
private theorem stalkIdeal_vanishingIdeal_closure_eq {W : Scheme.{u}}
    {η w : W} (hsp : η ⤳ w) :
    (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({η} : Set W), isClosed_closure⟩).stalkIdeal w =
      (maximalIdeal (W.presheaf.stalk η)).comap (W.presheaf.stalkSpecializes hsp).hom := by
  obtain ⟨U, hU, hwU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top w)
  rw [(Scheme.IdealSheafData.vanishingIdeal _).stalkIdeal_eq_map_germ ⟨U, hU⟩ w hwU]
  exact Scheme.IdealSheafData.map_ideal_vanishingIdeal_closure_singleton_of_specializes
    (U := ⟨U, hU⟩) hwU hsp

/-- Auxiliary: if `η₁ ⤳ w` and `η₂ ⤳ w` yield the same prime ideal in `𝒪_{W, w}`,
then `η₁ = η₂`. -/
private theorem eq_of_comap_stalkSpecializes_eq {W : Scheme.{u}} {η₁ η₂ w : W}
    (hsp₁ : η₁ ⤳ w) (hsp₂ : η₂ ⤳ w)
    (heq : (maximalIdeal (W.presheaf.stalk η₁)).comap (W.presheaf.stalkSpecializes hsp₁).hom =
      (maximalIdeal (W.presheaf.stalk η₂)).comap (W.presheaf.stalkSpecializes hsp₂).hom) :
    η₁ = η₂ := by
  obtain ⟨U, hU, hwU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top w)
  have hη₁U : η₁ ∈ U := hsp₁.mem_open U.2 hwU
  have hη₂U : η₂ ∈ U := hsp₂.mem_open U.2 hwU
  let p₁ : PrimeSpectrum Γ(W, U) := hU.primeIdealOf ⟨η₁, hη₁U⟩
  let p₂ : PrimeSpectrum Γ(W, U) := hU.primeIdealOf ⟨η₂, hη₂U⟩
  have hp_eq : p₁ = p₂ := by
    apply PrimeSpectrum.ext
    have hcom : ∀ (η : W) (hηU : η ∈ U) (hsp : η ⤳ w),
        (hU.primeIdealOf ⟨η, hηU⟩).asIdeal =
          ((maximalIdeal (W.presheaf.stalk η)).comap (W.presheaf.stalkSpecializes hsp).hom).comap
            (W.presheaf.germ U w hwU).hom := by
      intro η hηU hsp
      rw [Ideal.comap_comap]
      have hg : (W.presheaf.stalkSpecializes hsp).hom.comp (W.presheaf.germ U w hwU).hom =
          (W.presheaf.germ U η hηU).hom :=
        congrArg CommRingCat.Hom.hom (W.presheaf.germ_stalkSpecializes hwU hsp)
      rw [hg]
      let _ := W.presheaf.algebra_section_stalk ⟨η, hηU⟩
      have _ := hU.isLocalization_stalk ⟨η, hηU⟩
      exact (IsLocalization.AtPrime.under_maximalIdeal (W.presheaf.stalk η)
        (hU.primeIdealOf ⟨η, hηU⟩).asIdeal).symm
    change (hU.primeIdealOf ⟨η₁, hη₁U⟩).asIdeal =
      (hU.primeIdealOf ⟨η₂, hη₂U⟩).asIdeal
    rw [hcom η₁ hη₁U hsp₁, hcom η₂ hη₂U hsp₂, heq]
  have hfrom := congrArg hU.fromSpec hp_eq
  simpa [p₁, p₂, IsAffineOpen.fromSpec_primeIdealOf] using hfrom

/-- **Exceptional ideal containment along a curve inside `I.blowupToBase ⁻¹' I.support`**:
for any blowup `I : W.IdealSheafData`, any `η' : I.blowup` with `I.blowupToBase η' ∈ I.support`,
and any `w' ∈ closure {η'}`, the exceptional stalk ideal `(I.comap I.blowupToBase).stalkIdeal w'`
is contained in `(vanishingIdeal ⟨closure {η'}, _⟩).stalkIdeal w'`. -/
theorem exc_stalkIdeal_le_curve_stalkIdeal_of_mem_support {W : Scheme.{u}} [IsNoetherian W]
    (I : W.IdealSheafData) {η' w' : I.blowup}
    (hη'_exc : I.blowupToBase η' ∈ (I.support : Set W))
    (hw' : w' ∈ closure ({η'} : Set I.blowup)) :
    (I.comap I.blowupToBase).stalkIdeal w' ≤
      (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({η'} : Set I.blowup), isClosed_closure⟩).stalkIdeal w' := by
  have _ : IsNoetherian I.blowup := isNoetherian_blowup I
  have hsp : η' ⤳ w' := specializes_iff_mem_closure.mpr hw'
  rw [stalkIdeal_vanishingIdeal_closure_eq hsp]
  let E := I.comap I.blowupToBase
  have hη'_supp : η' ∈ (E.support : Set I.blowup) := by
    rwa [Scheme.IdealSheafData.support_comap]
  have hE_ne_top : E.stalkIdeal η' ≠ ⊤ :=
    (mem_support_iff_stalkIdeal_ne_top E η').mp hη'_supp
  have hE_le : E.stalkIdeal η' ≤ maximalIdeal (I.blowup.presheaf.stalk η') :=
    IsLocalRing.le_maximalIdeal hE_ne_top
  obtain ⟨U, hU, hw'U, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top w')
  have hη'U : η' ∈ U := hsp.mem_open U.2 hw'U
  rw [E.stalkIdeal_eq_map_germ ⟨U, hU⟩ w' hw'U, Ideal.map_le_iff_le_comap, Ideal.comap_comap]
  have hg : (I.blowup.presheaf.stalkSpecializes hsp).hom.comp
      (I.blowup.presheaf.germ U w' hw'U).hom = (I.blowup.presheaf.germ U η' hη'U).hom :=
    congrArg CommRingCat.Hom.hom (I.blowup.presheaf.germ_stalkSpecializes hw'U hsp)
  rw [hg, ← Ideal.map_le_iff_le_comap, ← E.stalkIdeal_eq_map_germ ⟨U, hU⟩ η' hη'U]
  exact hE_le

/-- Helper: transport `stalkIdeal` along `stalkSpecializes` for a principal stalk ideal. -/
private theorem stalkIdeal_specializes_span {W X : Scheme.{u}} (ι : X ⟶ W)
    {η w : W} (hsp : η ⤳ w) {f : W.presheaf.stalk w}
    (hf : ι.ker.stalkIdeal w = Ideal.span {f}) :
    ι.ker.stalkIdeal η = Ideal.span {(W.presheaf.stalkSpecializes hsp).hom f} := by
  obtain ⟨U, hU, hwU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top w)
  have hηU : η ∈ U := hsp.mem_open U.2 hwU
  have hg : (W.presheaf.stalkSpecializes hsp).hom.comp (W.presheaf.germ U w hwU).hom =
      (W.presheaf.germ U η hηU).hom :=
    congrArg CommRingCat.Hom.hom (W.presheaf.germ_stalkSpecializes hwU hsp)
  rw [ι.ker.stalkIdeal_eq_map_germ ⟨U, hU⟩ η hηU, ← hg, ← Ideal.map_map,
    ← ι.ker.stalkIdeal_eq_map_germ ⟨U, hU⟩ w hwU, hf, Ideal.map_span, Set.image_singleton]

/-- Helper: transport `IsLocalization.AtPrime` across an equality of prime ideals. -/
private theorem isLocalization_atPrime_of_eq' {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {p q : Ideal R} [p.IsPrime] [q.IsPrime] (h : p = q)
    (hloc : IsLocalization.AtPrime S q) : IsLocalization.AtPrime S p := by
  subst h; exact hloc

/-- Helper: syntactic `toRingHom` form of `IsLocalRing.map_ringEquiv_maximalIdeal`. -/
private theorem map_maximalIdeal_toRingHom {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) :
    (maximalIdeal R).map e.toRingHom = maximalIdeal S :=
  IsLocalRing.map_ringEquiv_maximalIdeal e

/-- If `η : W` has `Order.coheight η = 2` and `η ∈ equimultipleLocus H m`, and `w ∈ closure {η}`
has 3D stalk (`hdim_w = 3`), then `p := (vanishingIdeal ⟨closure {η}, _⟩).stalkIdeal w`
satisfies `p.IsPrime`, `dim (𝒪_{W, w} / p) = 1`, and `f ∈ maximalIdeal (A_p) ^ m`. -/
theorem curve_prime_loc_props {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) {m : ℕ}
    {η w : W} (hη : Order.coheight η = 2) (hη_mem : η ∈ equimultipleLocus H m)
    (hdim_w : ringKrullDim (W.presheaf.stalk w) = 3)
    (hw_mem : w ∈ closure ({η} : Set W)) :
    let p := (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({η} : Set W), isClosed_closure⟩).stalkIdeal w
    ∃ (_ : p.IsPrime), ringKrullDim (W.presheaf.stalk w ⧸ p) = 1 ∧
      ∀ {f : W.presheaf.stalk w}, ι.ker.stalkIdeal w = Ideal.span {f} →
        algebraMap (W.presheaf.stalk w) (Localization.AtPrime p) f ∈
          maximalIdeal (Localization.AtPrime p) ^ m := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ := H.isClosedImmersion
  let A := W.presheaf.stalk w
  have _ : IsRegularLocalRing A := H.isRegularW.isRegularLocalRing_stalk w
  have hsp : η ⤳ w := specializes_iff_mem_closure.mpr hw_mem
  let p := (Scheme.IdealSheafData.vanishingIdeal
    ⟨closure ({η} : Set W), isClosed_closure⟩).stalkIdeal w
  have hp_eq : p = (maximalIdeal (W.presheaf.stalk η)).comap
      (W.presheaf.stalkSpecializes hsp).hom := stalkIdeal_vanishingIdeal_closure_eq hsp
  have hp_prime : p.IsPrime := hp_eq ▸ Ideal.IsPrime.comap _
  let _ : Algebra A (W.presheaf.stalk η) := (W.presheaf.stalkSpecializes hsp).hom.toAlgebra
  have hloc_η : IsLocalization.AtPrime (W.presheaf.stalk η) p :=
    isLocalization_atPrime_of_eq' hp_eq
      (TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes hsp)
  have hht2 : p.height = 2 := by
    have hdim_η : ringKrullDim (W.presheaf.stalk η) = 2 := by
      rw [ringKrullDim_stalk_eq_coheight η, hη]; rfl
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (W.presheaf.stalk η)] at hdim_η
    exact WithBot.coe_injective hdim_η
  have hdim_p : ringKrullDim (A ⧸ p) = 1 := by
    have hcm : Module.IsCohenMacaulay A A := IsRegularLocalRing.isCohenMacaulay
    have hadd := hcm.height_add_ringKrullDim_quotient p
    rw [hht2, hdim_w] at hadd
    have _ : Nontrivial (A ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp_prime.ne_top
    cases hq : ringKrullDim (A ⧸ p) with
    | bot =>
      have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ p) := ringKrullDim_nonneg_of_nontrivial
      rw [hq] at h0; exact absurd h0 (by decide)
    | coe d =>
      rw [hq] at hadd
      cases d with
      | top =>
        have htop : (⊤ : WithBot ℕ∞) = 3 := by simpa using hadd
        exact absurd htop (by decide)
      | coe n =>
        have hcast : ((2 + n : ℕ) : WithBot ℕ∞) = (3 : ℕ) := by simpa using hadd
        have hn : 2 + n = 3 := by exact_mod_cast hcast
        have : n = 1 := by omega
        subst this; rfl
  refine ⟨hp_prime, hdim_p, fun {f} hf ↦ ?_⟩
  let eLoc : Localization.AtPrime p ≃ₐ[A] W.presheaf.stalk η :=
    IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) (W.presheaf.stalk η)
  have hf_η : ι.ker.stalkIdeal η = Ideal.span {(W.presheaf.stalkSpecializes hsp).hom f} :=
    stalkIdeal_specializes_span ι hsp hf
  have hfη0 : (W.presheaf.stalkSpecializes hsp).hom f ≠ 0 := fun h0 ↦
    H.ker_stalkIdeal_ne_bot η (by rw [hf_η, h0, Ideal.span_singleton_zero])
  have hle : m ≤ ordMax ((W.presheaf.stalkSpecializes hsp).hom f) := by
    rw [← multAt_eq_ordMax H η hf_η]
    exact (mem_equimultipleLocus_iff H m η).mp hη_mem
  have hmem_η : (W.presheaf.stalkSpecializes hsp).hom f ∈
      maximalIdeal (W.presheaf.stalk η) ^ m := (le_ordMax_iff hfη0 m).mp hle
  have h1 := Ideal.mem_map_of_mem eLoc.symm.toRingEquiv.toRingHom hmem_η
  rw [Ideal.map_pow, map_maximalIdeal_toRingHom eLoc.symm.toRingEquiv] at h1
  have hcomm : eLoc.symm ((W.presheaf.stalkSpecializes hsp).hom f) =
      algebraMap A (Localization.AtPrime p) f := by
    apply eLoc.injective
    rw [eLoc.apply_symm_apply, eLoc.commutes]
    rfl
  change eLoc.symm ((W.presheaf.stalkSpecializes hsp).hom f) ∈ _ at h1
  rwa [hcomm] at h1

/-- Helper: transporting `fL ∉ maximalIdeal L ^ n ⊔ Ideal.span {aL}` across a ring isomorphism
and multiple `e fL = uR * fR`. -/
private theorem notMem_pow_succ_sup_of_ringEquiv {L R : Type u} [CommRing L] [CommRing R]
    [IsLocalRing L] [IsLocalRing R] (e : L ≃+* R) {aL fL : L} {uR fR : R}
    (hf : e fL = uR * fR) {n : ℕ}
    (hnot : fL ∉ maximalIdeal L ^ n ⊔ Ideal.span {aL}) :
    fR ∉ maximalIdeal R ^ n ⊔ Ideal.span {e aL} := by
  intro hmem
  have hmul : e fL ∈ maximalIdeal R ^ n ⊔ Ideal.span {e aL} := by
    rw [hf]; exact Ideal.mul_mem_left _ uR hmem
  have h1 := Ideal.mem_map_of_mem e.symm.toRingHom hmul
  rw [Ideal.map_sup, Ideal.map_pow, map_maximalIdeal_toRingHom e.symm,
    Ideal.map_span, Set.image_singleton] at h1
  exact hnot (by simpa using h1)

/-- Helper: transport `eL ∈ 𝔪_L \ 𝔪_L^2` and `fL ∉ 𝔪_L^(m+1) ⊔ (eL)` across a ring isomorphism
`e : L ≃+* R` from `α f₀ = α a ^ m * f_B` and `(e ∘ β ∘ α) f₀ = u * (e ∘ β ∘ α) a ^ m * fR`. -/
private theorem regParam_and_notMem_of_ringEquiv {A B L R : Type u} [CommRing A] [CommRing B]
    [CommRing L] [CommRing R] [IsLocalRing L] [IsLocalRing R] [IsDomain R]
    (α : A →+* B) (β : B →+* L) (e : L ≃+* R) {a f₀ : A} {f_B : B} {u fR : R} {m : ℕ}
    (hfB : α f₀ = α a ^ m * f_B)
    (hφf : (e.toRingHom.comp (β.comp α)) f₀ =
      u * (e.toRingHom.comp (β.comp α)) a ^ m * fR)
    (heL_m : β (α a) ∈ maximalIdeal L) (heL_2 : β (α a) ∉ maximalIdeal L ^ 2)
    (hnot_L : β f_B ∉ maximalIdeal L ^ (m + 1) ⊔ Ideal.span {β (α a)}) :
    e (β (α a)) ∈ maximalIdeal R ∧
      e (β (α a)) ∉ maximalIdeal R ^ 2 ∧
      fR ∉ maximalIdeal R ^ (m + 1) ⊔ Ideal.span {e (β (α a))} := by
  have he'_m : e (β (α a)) ∈ maximalIdeal R := by
    rw [← map_maximalIdeal_toRingHom e]
    exact Ideal.mem_map_of_mem e.toRingHom heL_m
  have he'_2 : e (β (α a)) ∉ maximalIdeal R ^ 2 := by
    intro h2
    have h1 := Ideal.mem_map_of_mem e.symm.toRingHom h2
    rw [Ideal.map_pow, map_maximalIdeal_toRingHom e.symm] at h1
    exact heL_2 (by simpa using h1)
  have he'_ne0 : e (β (α a)) ≠ 0 := fun h0 ↦ he'_2 (by rw [h0]; exact zero_mem _)
  have hef_eq : e (β f_B) = u * fR := by
    have hmul : e (β (α a)) ^ m * e (β f_B) = e (β (α a)) ^ m * (u * fR) := by
      have h1 : e (β (α f₀)) = e (β (α a)) ^ m * e (β f_B) := by
        rw [hfB, map_mul, map_pow, map_mul, map_pow]
      have h2 : e (β (α f₀)) = u * e (β (α a)) ^ m * fR := hφf
      calc e (β (α a)) ^ m * e (β f_B) = e (β (α f₀)) := h1.symm
        _ = u * e (β (α a)) ^ m * fR := h2
        _ = e (β (α a)) ^ m * (u * fR) := by ring
    exact mul_left_cancel₀ (pow_ne_zero m he'_ne0) hmul
  exact ⟨he'_m, he'_2, notMem_pow_succ_sup_of_ringEquiv e hef_eq hnot_L⟩

/-- Generic criterion for an element `eB` of a ring `B` to map to a regular parameter in
`L = Localization.AtPrime P`: if `ψ : B →+* R` is surjective onto a regular ring `R` with
`ker ψ = Ideal.span {eB}` and `eB ∈ P`, then `L ⧸ (eL) ≃+* Localization.AtPrime (P.map ψ)` is a
regular local ring, hence `eL ∉ maximalIdeal L ^ 2` whenever `eL ≠ 0`. -/
private theorem regParam_of_quot_surj {B R : Type u} [CommRing B] [CommRing R] [IsRegularRing R]
    (P : Ideal B) [P.IsPrime] [IsRegularLocalRing (Localization.AtPrime P)]
    {eB : B} (heB_P : eB ∈ P) (ψ : B →+* R) (hψ_surj : Function.Surjective ψ)
    (hker_eq : RingHom.ker ψ = Ideal.span {eB})
    (heL0 : algebraMap B (Localization.AtPrime P) eB ≠ 0) :
    let L := Localization.AtPrime P
    let eL : L := algebraMap B L eB
    eL ∈ maximalIdeal L ∧ eL ∉ maximalIdeal L ^ 2 := by
  intro L eL
  have heL_m : eL ∈ maximalIdeal L := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P L]
    exact Ideal.mem_map_of_mem (algebraMap B L) heB_P
  refine ⟨heL_m, fun h2 ↦ ?_⟩
  have hker_le : RingHom.ker ψ ≤ P := by rw [hker_eq, Ideal.span_singleton_le_iff_mem]; exact heB_P
  let Q : Ideal R := P.map ψ
  have _ : Q.IsPrime := isPrime_map_of_surjective_ker_le hψ_surj hker_le
  have hQ_comap : Q.comap ψ = P := comap_map_of_surjective_ker_le hψ_surj hker_le
  have _ : IsRegularLocalRing (Localization.AtPrime Q) := inferInstance
  let φ_loc : L →+* Localization.AtPrime Q :=
    IsLocalization.lift (M := P.primeCompl) (g := (algebraMap R (Localization.AtPrime Q)).comp ψ)
      fun ⟨s, hs⟩ ↦
        (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Q) Q (ψ s)).mpr
          (fun hmem ↦ hs (hQ_comap ▸ hmem))
  have hker_φ : Ideal.span {eL} ≤ RingHom.ker φ_loc := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change φ_loc (algebraMap B L eB) = 0
    rw [IsLocalization.lift_eq, RingHom.comp_apply]
    have h0 : ψ eB = 0 := by rw [← RingHom.mem_ker, hker_eq]; exact Ideal.subset_span rfl
    rw [h0, map_zero]
  let f_bar : (L ⧸ Ideal.span {eL}) →+* Localization.AtPrime Q :=
    Ideal.Quotient.lift (Ideal.span {eL}) φ_loc hker_φ
  have hf_bij : Function.Bijective f_bar := by
    constructor
    · intro x₁ x₂ h
      obtain ⟨y₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
      obtain ⟨y₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
      have hsub : Ideal.Quotient.mk (Ideal.span {eL}) (y₁ - y₂) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem]
        obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj P.primeCompl (y₁ - y₂)
        have h0 : φ_loc (y₁ - y₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr h
        have h0b : algebraMap R (Localization.AtPrime Q) (ψ b) = 0 := by
          have := congrArg φ_loc hbs
          rw [map_mul, h0, zero_mul, IsLocalization.lift_eq, RingHom.comp_apply] at this
          exact this.symm
        obtain ⟨⟨t, ht⟩, htb⟩ := (IsLocalization.map_eq_zero_iff Q.primeCompl _ _).mp h0b
        obtain ⟨c, rfl⟩ := hψ_surj t
        have hcP : c ∉ P := fun hc ↦ ht (Ideal.mem_map_of_mem ψ hc)
        have hcb_ker : c * b ∈ RingHom.ker ψ := by
          rw [RingHom.mem_ker, map_mul]; simpa [Algebra.smul_def] using htb
        rw [hker_eq] at hcb_ker
        have hcb_L : algebraMap B L (c * b) ∈ Ideal.span {eL} := by
          obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hcb_ker
          rw [hd, map_mul]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
        have hcs_unit : IsUnit (algebraMap B L c * algebraMap B L s) :=
          ((IsLocalization.AtPrime.isUnit_to_map_iff L P c).mpr hcP).mul
            ((IsLocalization.AtPrime.isUnit_to_map_iff L P s).mpr s.2)
        obtain ⟨inv, hinv⟩ := hcs_unit.exists_left_inv
        have hy_eq : y₁ - y₂ = inv * algebraMap B L (c * b) := by
          calc y₁ - y₂ = (inv * (algebraMap B L c * algebraMap B L s)) * (y₁ - y₂) := by
                  rw [hinv, one_mul]
            _ = inv * (algebraMap B L c * ((y₁ - y₂) * algebraMap B L s)) := by ring
            _ = inv * (algebraMap B L c * algebraMap B L b) := by rw [hbs]
            _ = inv * algebraMap B L (c * b) := by rw [map_mul]
        rw [hy_eq]
        exact Ideal.mul_mem_left _ _ hcb_L
      rw [map_sub, sub_eq_zero] at hsub
      exact hsub
    · intro z
      obtain ⟨⟨p, t⟩, hpt⟩ := IsLocalization.surj Q.primeCompl z
      obtain ⟨b, rfl⟩ := hψ_surj p
      obtain ⟨s, hs_eq⟩ := hψ_surj (t : R)
      have hsP : s ∉ P := fun hs ↦ t.2 (hs_eq ▸ Ideal.mem_map_of_mem ψ hs)
      let s' : P.primeCompl := ⟨s, hsP⟩
      let y : L := IsLocalization.mk' L b s'
      refine ⟨Ideal.Quotient.mk _ y, ?_⟩
      have hunit : IsUnit (algebraMap R (Localization.AtPrime Q) (t : R)) :=
        (IsLocalization.AtPrime.isUnit_to_map_iff _ Q t).mpr t.2
      apply hunit.mul_right_cancel
      rw [hpt]
      change φ_loc y * algebraMap R _ t = algebraMap R _ (ψ b)
      rw [← hs_eq]
      have hy_mul : algebraMap B L s * y = algebraMap B L b :=
        IsLocalization.mk'_spec' L b s'
      have h1 := congrArg φ_loc hy_mul
      rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at h1
      simpa [RingHom.comp_apply, mul_comm] using h1
  let eqv : (L ⧸ Ideal.span {eL}) ≃+* Localization.AtPrime Q :=
    RingEquiv.ofBijective f_bar hf_bij
  have _ : IsRegularLocalRing (L ⧸ Ideal.span {eL}) :=
    IsRegularLocalRing.of_ringEquiv eqv.symm
  exact (TauCeti.IsRegularLocalRing.quotient_span_singleton_iff heL_m heL0).mp inferInstance h2

/-- Helper: nonzero exceptional generator in a localization of an affine blowup chart `B`. -/
private theorem algebraMap_loc_ne_zero_of_away {A : Type u} [CommRing A] [IsDomain A]
    {I : Ideal A} {a : A} (ha0 : a ≠ 0)
    (P : Ideal (I.affineBlowup a (Localization.Away a))) [P.IsPrime] :
    let B := I.affineBlowup a (Localization.Away a)
    algebraMap B (Localization.AtPrime P) (algebraMap A B a) ≠ 0 := by
  intro B h0
  have hpow : Submonoid.powers a ≤ nonZeroDivisors A := fun _ ⟨n, hn⟩ ↦
    hn ▸ pow_mem (mem_nonZeroDivisors_of_ne_zero ha0) n
  have _ : IsDomain (Localization.Away a) := IsLocalization.isDomain_localization hpow
  have _ : IsDomain B := Subalgebra.isDomain B
  obtain ⟨⟨t, ht⟩, hta⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl _ _).mp h0
  have hta0 : t * algebraMap A B a = 0 := by simpa [Algebra.smul_def] using hta
  have haB0 : algebraMap A B a ≠ 0 := fun haB ↦ by
    have h1 : algebraMap A (Localization.Away a) a = 0 := congrArg Subtype.val haB
    have hunit := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a
    rw [h1, isUnit_zero_iff] at hunit
    exact zero_ne_one hunit
  exact ht ((mul_eq_zero.mp hta0).resolve_right haB0 ▸ P.zero_mem)

/-- Helper: `eL := algebraMap B L (algebraMap A B a)` lies in `maximalIdeal L \ maximalIdeal L ^ 2`
on a 3D point-blowup chart `B = (maximalIdeal A).affineBlowup a`. -/
private theorem regParam_of_pointBlowup_exc {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hdim : ringKrullDim A = 3) {a : A} (ha_m : a ∈ maximalIdeal A)
    (ha_2 : a ∉ maximalIdeal A ^ 2)
    (P : Ideal ((maximalIdeal A).affineBlowup a (Localization.Away a))) [P.IsPrime]
    (hP_over : P.comap (algebraMap A _) = maximalIdeal A) :
    let B := (maximalIdeal A).affineBlowup a (Localization.Away a)
    let L := Localization.AtPrime P
    let eL : L := algebraMap B L (algebraMap A B a)
    eL ∈ maximalIdeal L ∧ eL ∉ maximalIdeal L ^ 2 := by
  intro B L eL
  obtain ⟨y, z, hspan⟩ := extend_regParam_dim_three hdim ha_m ha_2
  have _ : IsRegularRing B := isRegularRing_pointBlowup hdim hspan (0 : Fin 3)
  have _ : IsRegularLocalRing L := inferInstance
  have ha0 : a ≠ 0 := fun h0 ↦ ha_2 (by rw [h0]; exact zero_mem _)
  have haP : algebraMap A B a ∈ P := by rw [← Ideal.mem_comap, hP_over]; exact ha_m
  let ψ : B →+* MvPolynomial (Fin 2) (ResidueField A) :=
    (pointBlowupQuotEquiv hdim hspan (0 : Fin 3)).toRingHom.comp
      (Ideal.Quotient.mk (Ideal.span {algebraMap A B a}))
  have hψ_surj : Function.Surjective ψ :=
    (pointBlowupQuotEquiv hdim hspan (0 : Fin 3)).surjective.comp Ideal.Quotient.mk_surjective
  have hker_eq : RingHom.ker ψ = Ideal.span {algebraMap A B a} := by
    ext b
    exact (map_eq_zero_iff (pointBlowupQuotEquiv hdim hspan (0 : Fin 3))
      (pointBlowupQuotEquiv hdim hspan (0 : Fin 3)).injective).trans
      Ideal.Quotient.eq_zero_iff_mem
  exact regParam_of_quot_surj P haP ψ hψ_surj hker_eq (algebraMap_loc_ne_zero_of_away ha0 P)

/-- Helper: `eL := algebraMap B L (algebraMap A B u)` lies in `maximalIdeal L \ maximalIdeal L ^ 2`
on a 3D curve-blowup chart `B = (u, z).affineBlowup u`. -/
private theorem regParam_of_curveBlowup_exc {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hdim : ringKrullDim A = 3) {u v z : A} (hspan : Ideal.span {u, v, z} = maximalIdeal A)
    (P : Ideal ((Ideal.span {u, z}).affineBlowup u (Localization.Away u))) [P.IsPrime]
    (hP_over : P.comap (algebraMap A _) = maximalIdeal A) :
    let B := (Ideal.span {u, z}).affineBlowup u (Localization.Away u)
    let L := Localization.AtPrime P
    let eL : L := algebraMap B L (algebraMap A B u)
    eL ∈ maximalIdeal L ∧ eL ∉ maximalIdeal L ^ 2 := by
  intro B L eL
  have _ : IsRegularRing B := isRegularRing_curveBlowup_u hdim hspan
  have _ : IsRegularLocalRing L := inferInstance
  have hu_m : u ∈ maximalIdeal A := hspan ▸ Ideal.subset_span (by simp)
  have hu0 : u ≠ 0 := fun h0 ↦ by
    have hsf3 : (maximalIdeal A).spanFinrank = 3 := by
      have h := (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)).trans hdim
      exact_mod_cast h
    have hle : (maximalIdeal A).spanFinrank ≤ 2 := by
      rw [← hspan, h0]
      have hsub : Ideal.span ({0, v, z} : Set A) = Ideal.span ({v, z} : Set A) := by
        rw [Ideal.span_insert_zero]
      rw [hsub]
      calc (Ideal.span ({v, z} : Set A)).spanFinrank
          ≤ ({v, z} : Set A).ncard :=
            Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite ({v, z} : Set A))
        _ ≤ ({z} : Set A).ncard + 1 := Set.ncard_insert_le v {z}
        _ = 2 := by rw [Set.ncard_singleton]
    omega
  have huP : algebraMap A B u ∈ P := by rw [← Ideal.mem_comap, hP_over]; exact hu_m
  let R₀ := A ⧸ Ideal.span ({u, z} : Set A)
  let Poly := MvPolynomial {j : Fin 2 // j ≠ 0} R₀
  have _ : IsRegularLocalRing R₀ := isRegularLocalRing_quotient_pair hdim hspan
  have _ : IsRegularRing R₀ := inferInstance
  have _ : IsRegularRing Poly := inferInstance
  let ψ : B →+* Poly :=
    (curveBlowupQuotEquiv hdim hspan).toRingHom.comp
      (Ideal.Quotient.mk (Ideal.span {algebraMap A B u}))
  have hψ_surj : Function.Surjective ψ :=
    (curveBlowupQuotEquiv hdim hspan).surjective.comp Ideal.Quotient.mk_surjective
  have hker_eq : RingHom.ker ψ = Ideal.span {algebraMap A B u} := by
    ext b
    exact (map_eq_zero_iff (curveBlowupQuotEquiv hdim hspan)
      (curveBlowupQuotEquiv hdim hspan).injective).trans
      Ideal.Quotient.eq_zero_iff_mem
  exact regParam_of_quot_surj P huP ψ hψ_surj hker_eq (algebraMap_loc_ne_zero_of_away hu0 P)

/-- **Pairwise disjointness after blowing up a 0-dimensional equimultiple locus**:
if `equimultipleLocus H m` (`1 ≤ m`) is closed, bounded by `m`, and 0-dimensional (every point
closed), then after blowing up `I := vanishingIdeal ⟨equimultipleLocus H m, hclosed⟩`:
1. Every coheight-2 equimultiple curve `η' ∈ equimultipleLocus H' m` lies over `I.support`.
2. Any two distinct coheight-2 equimultiple curves `η₁, η₂ ∈ equimultipleLocus H' m` have
   disjoint closures `Disjoint (closure {η₁}) (closure {η₂})`. -/
theorem disjoint_equimultipleCurves_of_finitePointsBlowup {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (hEq : EquidimThree W) {m : ℕ} (hm : 1 ≤ m)
    (hmax : ∀ w : W, multAt H w ≤ m) (hclosed : IsClosed (equimultipleLocus H m))
    (hzero : ∀ z ∈ equimultipleLocus H m, IsClosed ({z} : Set W))
    [IsRegular (Scheme.IdealSheafData.vanishingIdeal
      ⟨equimultipleLocus H m, hclosed⟩).subscheme]
    (hI : (Scheme.IdealSheafData.vanishingIdeal
      ⟨equimultipleLocus H m, hclosed⟩).comap ι ≠ ⊥) :
    let I := Scheme.IdealSheafData.vanishingIdeal ⟨equimultipleLocus H m, hclosed⟩
    let H' := H.strictTransform I hI
    (∀ η' ∈ equimultipleLocus H' m, Order.coheight η' = 2 →
      I.blowupToBase η' ∈ (I.support : Set W)) ∧
    (∀ η₁ ∈ equimultipleLocus H' m, Order.coheight η₁ = 2 →
      ∀ η₂ ∈ equimultipleLocus H' m, Order.coheight η₂ = 2 →
      η₁ ≠ η₂ →
      Disjoint (closure ({η₁} : Set I.blowup)) (closure ({η₂} : Set I.blowup))) := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ := H.isClosedImmersion
  have _ := H.isIntegralX
  let Z : Closeds W := ⟨equimultipleLocus H m, hclosed⟩
  let I : W.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Z
  let H' := H.strictTransform I hI
  have _ := H'.isNoetherianW
  have _ := H'.isRegularW
  have hEq' : EquidimThree I.blowup := hEq.blowup I
  have hmem_exc : ∀ η' ∈ equimultipleLocus H' m, Order.coheight η' = 2 →
      I.blowupToBase η' ∈ (I.support : Set W) := by
    intro η' hη' _
    by_contra hnot
    have hmult_eq : multAt H' η' = multAt H (I.blowupToBase η') :=
      multAt_strictTransform_eq_of_notMem_support H I hI hnot
    have hw_mem : I.blowupToBase η' ∈ equimultipleLocus H m := by
      rw [mem_equimultipleLocus_iff, ← hmult_eq]
      exact (mem_equimultipleLocus_iff H' m η').mp hη'
    exact hnot (by rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal])
  refine ⟨hmem_exc, fun η₁ hη₁ hco₁ η₂ hη₂ hco₂ hne ↦
    Set.disjoint_iff.mpr fun w ⟨hw₁, hw₂⟩ ↦ ?_⟩
  -- Pick a closed point `w'` in the nonempty closed intersection `closure {η₁} ∩ closure {η₂}`.
  let S_int : Set I.blowup :=
    closure ({η₁} : Set I.blowup) ∩ closure ({η₂} : Set I.blowup)
  have hS_cl : IsClosed S_int := isClosed_closure.inter isClosed_closure
  obtain ⟨w', ⟨hw'₁, hw'₂⟩, hw'_cl⟩ :=
    PaperLib.AlgebraicGeometry.exists_closedPoint_of_isClosed_nonempty hS_cl ⟨w, hw₁, hw₂⟩
  have hdim_w' : ringKrullDim (I.blowup.presheaf.stalk w') = 3 := hEq' w' hw'_cl
  let w₀ : W := I.blowupToBase w'
  have hw₀_supp : w₀ ∈ (I.support : Set W) := by
    have hη₁_supp := hmem_exc η₁ hη₁ hco₁
    have hsp₁ : η₁ ⤳ w' := specializes_iff_mem_closure.mpr hw'₁
    have hsp₀ : I.blowupToBase η₁ ⤳ w₀ := hsp₁.map I.blowupToBase.continuous
    exact hsp₀.mem_closed I.support.2 hη₁_supp
  have hw₀_mem : w₀ ∈ equimultipleLocus H m := by
    rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hw₀_supp
  have hw₀_cl : IsClosed ({w₀} : Set W) := hzero w₀ hw₀_mem
  have hdim_w₀ : ringKrullDim (W.presheaf.stalk w₀) = 3 := hEq w₀ hw₀_cl
  have hmult_w₀ : multAt H w₀ = m := le_antisymm (hmax w₀) hw₀_mem
  have hI_w₀ : I.stalkIdeal w₀ = maximalIdeal (W.presheaf.stalk w₀) :=
    stalkIdeal_vanishingIdeal_finiteClosedPoints_of_mem Z hzero hw₀_mem
  obtain ⟨f₀, hf₀⟩ := H.locallyPrincipal w₀
  obtain ⟨f', hf'⟩ := H'.locallyPrincipal w'
  have hf₀0 : f₀ ≠ 0 :=
    fun h0 ↦ H.ker_stalkIdeal_ne_bot w₀ (by rw [hf₀, h0, Ideal.span_singleton_zero])
  have hord_f₀ : ordMax f₀ = m := by rw [← multAt_eq_ordMax H w₀ hf₀, hmult_w₀]
  obtain ⟨a, ha_m, ha_2, P, hP_prime, _, hP_over, _, e, u, -, -, hφf, hexc_eq⟩ :=
    exists_pointStep_chart_data H I hI hw'_cl hI_w₀ hdim_w₀ hmult_w₀ hf₀ hf'
  let A := W.presheaf.stalk w₀
  let B := (maximalIdeal A).affineBlowup a (Localization.Away a)
  let L := Localization.AtPrime P
  have _ : IsRegularLocalRing A := H.isRegularW.isRegularLocalRing_stalk w₀
  have _ : IsRegularLocalRing (I.blowup.presheaf.stalk w') :=
    H'.isRegularW.isRegularLocalRing_stalk w'
  -- Build strict transform `f_B` in `B` and show `e (algebraMap B L f_B) = u * f'`.
  obtain ⟨y, z, hspan⟩ := extend_regParam_dim_three hdim_w₀ ha_m ha_2
  have hf₀_mem : f₀ ∈ maximalIdeal A ^ m := hord_f₀ ▸ mem_maximalIdeal_pow_ordMax hf₀0
  obtain ⟨f_B₀, ⟨hfB_eq₀, -⟩, -⟩ :=
    existsUnique_strictTransform_pointBlowup hdim_w₀ hspan (0 : Fin 3) hf₀_mem
  let f_B : B := f_B₀
  have hfB_eq : algebraMap A B f₀ = algebraMap A B a ^ m * f_B := hfB_eq₀
  have hfB_eq' : algebraMap A B f₀ = algebraMap A B a ^ ordMax f₀ * f_B := by
    rwa [hord_f₀]
  have hnot_L :=
    notMem_pow_succ_quotient_of_pointBlowup hdim_w₀ ha_m ha_2 hf₀0 hfB_eq' P hP_over
  rw [hord_f₀] at hnot_L
  have hreg_eL := regParam_of_pointBlowup_exc hdim_w₀ ha_m ha_2 P hP_over
  let e' : I.blowup.presheaf.stalk w' := e (algebraMap B L (algebraMap A B a))
  obtain ⟨he'_m, he'_2, hnot_w'⟩ :=
    regParam_and_notMem_of_ringEquiv (algebraMap A B) (algebraMap B L) e
      hfB_eq hφf hreg_eL.1 hreg_eL.2 hnot_L
  -- Extract the two curve primes `p₁, p₂` at `w'`, check `e' ∈ p₁`, `e' ∈ p₂`.
  obtain ⟨hp₁_prime, hp₁_dim, hp₁_loc⟩ :=
    curve_prime_loc_props H' hco₁ hη₁ hdim_w' hw'₁
  obtain ⟨hp₂_prime, hp₂_dim, hp₂_loc⟩ :=
    curve_prime_loc_props H' hco₂ hη₂ hdim_w' hw'₂
  have he'_p₁ : e' ∈ (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({η₁} : Set I.blowup), isClosed_closure⟩).stalkIdeal w' := by
    have hle :=
      exc_stalkIdeal_le_curve_stalkIdeal_of_mem_support I (hmem_exc η₁ hη₁ hco₁) hw'₁
    exact hle (hexc_eq ▸ Ideal.subset_span rfl)
  have he'_p₂ : e' ∈ (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({η₂} : Set I.blowup), isClosed_closure⟩).stalkIdeal w' := by
    have hle :=
      exc_stalkIdeal_le_curve_stalkIdeal_of_mem_support I (hmem_exc η₂ hη₂ hco₂) hw'₂
    exact hle (hexc_eq ▸ Ideal.subset_span rfl)
  have hp_eq := eq_of_mem_prime_pow_mod_regParam hdim_w' he'_m he'_2 hm hnot_w'
    hp₁_dim hp₂_dim he'_p₁ he'_p₂ (hp₁_loc hf') (hp₂_loc hf')
  have hsp₁ : η₁ ⤳ w' := specializes_iff_mem_closure.mpr hw'₁
  have hsp₂ : η₂ ⤳ w' := specializes_iff_mem_closure.mpr hw'₂
  rw [stalkIdeal_vanishingIdeal_closure_eq hsp₁,
    stalkIdeal_vanishingIdeal_closure_eq hsp₂] at hp_eq
  exact hne (eq_of_comap_stalkSpecializes_eq hsp₁ hsp₂ hp_eq)

/-- **Exceptional transversality at a closed point over a regular equimultiple curve blowup**:
for a regular curve `I = vanishingIdeal ⟨closure {η}, _⟩` in `equimultipleLocus H m`
(`m = max mult`) and any closed point `w' : I.blowup` with `I.blowupToBase w' ∈ I.support`,
the exceptional divisor is generated by a regular parameter `e' ∈ 𝔪_{w'} \ 𝔪_{w'}^2`
transverse to the strict transform `f'` (`f' ∉ 𝔪_{w'}^{m + 1} ⊔ (e')`). -/
theorem exists_curveBlowup_exc_transverse {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (hEq : EquidimThree W) {m : ℕ}
    (hmax : ∀ w : W, multAt H w ≤ m) (hclosed : IsClosed (equimultipleLocus H m))
    {η : W} (hη : Order.coheight η = 2) (hη_mem : η ∈ equimultipleLocus H m)
    [IsRegular (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({η} : Set W), isClosed_closure⟩).subscheme]
    (hI : (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({η} : Set W), isClosed_closure⟩).comap ι ≠ ⊥)
    {w' : (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({η} : Set W), isClosed_closure⟩).blowup}
    (hw'_cl : IsClosed ({w'} : Set _))
    (hw₀_supp : (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({η} : Set W), isClosed_closure⟩).blowupToBase w' ∈
      ((Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({η} : Set W), isClosed_closure⟩).support : Set W))
    {f' : (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({η} : Set W), isClosed_closure⟩).blowup.presheaf.stalk w'}
    (hf' : ((Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({η} : Set W), isClosed_closure⟩).blowupMap ι).ker.stalkIdeal w' =
      Ideal.span {f'}) :
    let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩
    ∃ e' : I.blowup.presheaf.stalk w',
      e' ∈ maximalIdeal (I.blowup.presheaf.stalk w') ∧
      e' ∉ maximalIdeal (I.blowup.presheaf.stalk w') ^ 2 ∧
      (I.comap I.blowupToBase).stalkIdeal w' = Ideal.span {e'} ∧
      f' ∉ maximalIdeal (I.blowup.presheaf.stalk w') ^ (m + 1) ⊔ Ideal.span {e'} := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ := H.isClosedImmersion
  have _ := H.isIntegralX
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩
  let H' := H.strictTransform I hI
  have _ := H'.isNoetherianW
  have _ := H'.isRegularW
  let w₀ : W := I.blowupToBase w'
  have hw₀_cl : IsClosed ({w₀} : Set W) := by
    have h := isClosedMap_blowupToBase I {w'} hw'_cl
    simpa [Set.image_singleton, w₀] using h
  have hdim_w₀ : ringKrullDim (W.presheaf.stalk w₀) = 3 := hEq w₀ hw₀_cl
  have hperm := permissible_regularCurve_of_maxMult H hmax hclosed hη hη_mem
  have hmult_w₀ : multAt H w₀ = m := hperm.2.1 w₀ hw₀_supp
  obtain ⟨hp_prime, hp_reg, hdim_p⟩ := hperm.2.2.2 w₀ hw₀_supp hdim_w₀
  obtain ⟨f₀, hf₀⟩ := H.locallyPrincipal w₀
  have hf₀0 : f₀ ≠ 0 :=
    fun h0 ↦ H.ker_stalkIdeal_ne_bot w₀ (by rw [hf₀, h0, Ideal.span_singleton_zero])
  have hf₀_p : f₀ ∈ I.stalkIdeal w₀ ^ m := by
    have hle := hperm.2.2.1 w₀ hw₀_supp
    rw [hmult_w₀] at hle
    exact hle (hf₀ ▸ Ideal.subset_span rfl)
  have hord_f₀ : ordMax f₀ = m := by rw [← multAt_eq_ordMax H w₀ hf₀, hmult_w₀]
  let A := W.presheaf.stalk w₀
  let p := I.stalkIdeal w₀
  have _ : IsRegularLocalRing A := H.isRegularW.isRegularLocalRing_stalk w₀
  have _ : IsRegularLocalRing (I.blowup.presheaf.stalk w') :=
    H'.isRegularW.isRegularLocalRing_stalk w'
  have _ : p.IsPrime := hp_prime
  have _ : IsRegularLocalRing (A ⧸ p) := hp_reg
  obtain ⟨a, ha_p, ha_2, P, hP_prime, _, hP_over, _, e, u, -, -, hφf, hexc_eq⟩ :=
    exists_curveStep_chart_data H I hI hw'_cl rfl hdim_w₀ hdim_p hmult_w₀ hf₀ hf₀_p hf'
  obtain ⟨v, z, hp_uz, hspan_uz⟩ := extend_regParam_curve_dim_three hdim_w₀ hdim_p ha_p ha_2
  have hchart_props : ∀ (J : Ideal A) (hJ : J = Ideal.span ({a, z} : Set A))
      (PJ : Ideal (J.affineBlowup a (Localization.Away a))) [PJ.IsPrime]
      (hPJ_over : PJ.comap (algebraMap A (J.affineBlowup a (Localization.Away a))) = maximalIdeal A)
      (eJ : Localization.AtPrime PJ ≃+* I.blowup.presheaf.stalk w'),
      let BJ := J.affineBlowup a (Localization.Away a)
      (eJ.toRingHom.comp ((algebraMap BJ (Localization.AtPrime PJ)).comp (algebraMap A BJ))) f₀ =
        u * (eJ (algebraMap BJ (Localization.AtPrime PJ) (algebraMap A BJ a))) ^ m * f' →
      let e' := eJ (algebraMap BJ (Localization.AtPrime PJ) (algebraMap A BJ a))
      e' ∈ maximalIdeal (I.blowup.presheaf.stalk w') ∧
        e' ∉ maximalIdeal (I.blowup.presheaf.stalk w') ^ 2 ∧
        f' ∉ maximalIdeal (I.blowup.presheaf.stalk w') ^ (m + 1) ⊔ Ideal.span {e'} := by
    intro J hJ PJ _ hPJ_over eJ BJ hφfJ
    subst hJ
    let LJ := Localization.AtPrime PJ
    have hf₀_uz : f₀ ∈ Ideal.span ({a, z} : Set A) ^ ordMax f₀ := by
      rw [hord_f₀, ← hp_uz]; exact hf₀_p
    obtain ⟨f_B, hfB_eq, _⟩ := existsUnique_strictTransform_curveBlowup_u hf₀_uz
    have hnot_LJ :=
      notMem_pow_succ_quotient_of_curveBlowup hdim_w₀ hspan_uz hf₀0 hf₀_uz hfB_eq PJ hPJ_over
    rw [hord_f₀] at hnot_LJ
    have hreg_eLJ := regParam_of_curveBlowup_exc hdim_w₀ hspan_uz PJ hPJ_over
    have hfB_eq_m : algebraMap A BJ f₀ = algebraMap A BJ a ^ m * f_B := by
      rwa [← hord_f₀]
    exact regParam_and_notMem_of_ringEquiv (algebraMap A BJ) (algebraMap BJ LJ) eJ
      hfB_eq_m hφfJ hreg_eLJ.1 hreg_eLJ.2 hnot_LJ
  obtain ⟨he'_m, he'_2, hnot_w'⟩ := hchart_props p hp_uz P hP_over e hφf
  exact ⟨e (algebraMap _ (Localization.AtPrime P) (algebraMap A _ a)),
    he'_m, he'_2, hexc_eq, hnot_w'⟩

/-- **Pairwise disjointness permanence under regular equimultiple curve blowup**:
if all distinct coheight-2 points of `equimultipleLocus H m` have pairwise disjoint closures,
then blowing up any regular equimultiple curve `I = vanishingIdeal ⟨closure {η}, _⟩`:
1. Preserves pairwise disjointness of closures of all coheight-2 points in `equimultipleLocus H' m`.
2. Ensures that for every coheight-2 `η' ∈ equimultipleLocus H' m` and `w' ∈ closure {η'}`,
   if `I.blowupToBase w' ∈ closure {η}`, then `I.blowupToBase η' = η` (so `η'` lies in the
   exceptional divisor of blowing up `closure {η}`). -/
theorem disjoint_equimultipleCurves_of_curveBlowup {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (hEq : EquidimThree W) {m : ℕ} (hm : 1 ≤ m)
    (hmax : ∀ w : W, multAt H w ≤ m) (hclosed : IsClosed (equimultipleLocus H m))
    (hdisj : ∀ η₁ ∈ equimultipleLocus H m, Order.coheight η₁ = 2 →
      ∀ η₂ ∈ equimultipleLocus H m, Order.coheight η₂ = 2 →
      η₁ ≠ η₂ → Disjoint (closure ({η₁} : Set W)) (closure ({η₂} : Set W)))
    {η : W} (hη : Order.coheight η = 2) (hη_mem : η ∈ equimultipleLocus H m)
    [IsRegular (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({η} : Set W), isClosed_closure⟩).subscheme]
    (hI : (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({η} : Set W), isClosed_closure⟩).comap ι ≠ ⊥) :
    let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩
    let H' := H.strictTransform I hI
    (∀ η₁ ∈ equimultipleLocus H' m, Order.coheight η₁ = 2 →
      ∀ η₂ ∈ equimultipleLocus H' m, Order.coheight η₂ = 2 →
      η₁ ≠ η₂ →
      Disjoint (closure ({η₁} : Set I.blowup)) (closure ({η₂} : Set I.blowup))) ∧
    (∀ η' ∈ equimultipleLocus H' m, Order.coheight η' = 2 →
      ∀ w' ∈ closure ({η'} : Set I.blowup),
        I.blowupToBase w' ∈ closure ({η} : Set W) → I.blowupToBase η' = η) := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ := H.isClosedImmersion
  have _ := H.isIntegralX
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩
  let H' := H.strictTransform I hI
  have _ := H'.isNoetherianW
  have _ := H'.isRegularW
  have hEq' : EquidimThree I.blowup := hEq.blowup I
  have hmap_eq : ∀ η' ∈ equimultipleLocus H' m, Order.coheight η' = 2 →
      ∀ w' ∈ closure ({η'} : Set I.blowup),
        I.blowupToBase w' ∈ closure ({η} : Set W) → I.blowupToBase η' = η := by
    intro η' hη' hco' w' hw' hw'_cl
    obtain ⟨hco_img, hmem_img⟩ :=
      notMem_equimultipleLocus_vertical_curveBlowup H hm hmax hclosed hη hη_mem hI hco' hη'
    by_contra hne_img
    have hsp' : η' ⤳ w' := specializes_iff_mem_closure.mpr hw'
    have hw'_in_img : I.blowupToBase w' ∈ closure ({I.blowupToBase η'} : Set W) :=
      specializes_iff_mem_closure.mp (hsp'.map I.blowupToBase.continuous)
    exact (Set.disjoint_iff.mp
      (hdisj (I.blowupToBase η') hmem_img hco_img η hη_mem hη hne_img)) ⟨hw'_in_img, hw'_cl⟩
  refine ⟨fun η₁ hη₁ hco₁ η₂ hη₂ hco₂ hne ↦
    Set.disjoint_iff.mpr fun w ⟨hw₁, hw₂⟩ ↦ ?_, hmap_eq⟩
  let S_int : Set I.blowup :=
    closure ({η₁} : Set I.blowup) ∩ closure ({η₂} : Set I.blowup)
  have hS_cl : IsClosed S_int := isClosed_closure.inter isClosed_closure
  obtain ⟨w', ⟨hw'₁, hw'₂⟩, hw'_cl⟩ :=
    PaperLib.AlgebraicGeometry.exists_closedPoint_of_isClosed_nonempty hS_cl ⟨w, hw₁, hw₂⟩
  let w₀ : W := I.blowupToBase w'
  obtain ⟨hco_img₁, hmem_img₁⟩ :=
    notMem_equimultipleLocus_vertical_curveBlowup H hm hmax hclosed hη hη_mem hI hco₁ hη₁
  obtain ⟨hco_img₂, hmem_img₂⟩ :=
    notMem_equimultipleLocus_vertical_curveBlowup H hm hmax hclosed hη hη_mem hI hco₂ hη₂
  have hsp₁ : η₁ ⤳ w' := specializes_iff_mem_closure.mpr hw'₁
  have hsp₂ : η₂ ⤳ w' := specializes_iff_mem_closure.mpr hw'₂
  have hw₀_in₁ : w₀ ∈ closure ({I.blowupToBase η₁} : Set W) :=
    specializes_iff_mem_closure.mp (hsp₁.map I.blowupToBase.continuous)
  have hw₀_in₂ : w₀ ∈ closure ({I.blowupToBase η₂} : Set W) :=
    specializes_iff_mem_closure.mp (hsp₂.map I.blowupToBase.continuous)
  have himg_eq : I.blowupToBase η₁ = I.blowupToBase η₂ := by
    by_contra hne_img
    exact (Set.disjoint_iff.mp
      (hdisj _ hmem_img₁ hco_img₁ _ hmem_img₂ hco_img₂ hne_img))
      ⟨hw₀_in₁, hw₀_in₂⟩
  by_cases hw₀_supp : w₀ ∈ (I.support : Set W)
  · have hw₀_cl_η : w₀ ∈ closure ({η} : Set W) := by
      rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hw₀_supp
    have hη₁_eq : I.blowupToBase η₁ = η := hmap_eq η₁ hη₁ hco₁ w' hw'₁ hw₀_cl_η
    have hη₂_eq : I.blowupToBase η₂ = η := hmap_eq η₂ hη₂ hco₂ w' hw'₂ hw₀_cl_η
    have hdim_w' : ringKrullDim (I.blowup.presheaf.stalk w') = 3 := hEq' w' hw'_cl
    obtain ⟨f', hf'⟩ := H'.locallyPrincipal w'
    have _ : IsRegularLocalRing (I.blowup.presheaf.stalk w') :=
      H'.isRegularW.isRegularLocalRing_stalk w'
    obtain ⟨e', he'_m, he'_2, hexc_eq, hnot_w'⟩ :=
      exists_curveBlowup_exc_transverse H hEq hmax hclosed hη hη_mem hI hw'_cl hw₀_supp hf'
    obtain ⟨hp₁_prime, hp₁_dim, hp₁_loc⟩ :=
      curve_prime_loc_props H' hco₁ hη₁ hdim_w' hw'₁
    obtain ⟨hp₂_prime, hp₂_dim, hp₂_loc⟩ :=
      curve_prime_loc_props H' hco₂ hη₂ hdim_w' hw'₂
    have hη₁_supp : I.blowupToBase η₁ ∈ (I.support : Set W) := by
      rw [hη₁_eq, Scheme.IdealSheafData.coe_support_vanishingIdeal]; exact subset_closure rfl
    have hη₂_supp : I.blowupToBase η₂ ∈ (I.support : Set W) := by
      rw [hη₂_eq, Scheme.IdealSheafData.coe_support_vanishingIdeal]; exact subset_closure rfl
    have he'_p₁ : e' ∈ (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({η₁} : Set I.blowup), isClosed_closure⟩).stalkIdeal w' :=
      exc_stalkIdeal_le_curve_stalkIdeal_of_mem_support I hη₁_supp hw'₁
        (hexc_eq ▸ Ideal.subset_span rfl)
    have he'_p₂ : e' ∈ (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({η₂} : Set I.blowup), isClosed_closure⟩).stalkIdeal w' :=
      exc_stalkIdeal_le_curve_stalkIdeal_of_mem_support I hη₂_supp hw'₂
        (hexc_eq ▸ Ideal.subset_span rfl)
    have hp_eq := eq_of_mem_prime_pow_mod_regParam hdim_w' he'_m he'_2 hm hnot_w'
      hp₁_dim hp₂_dim he'_p₁ he'_p₂ (hp₁_loc hf') (hp₂_loc hf')
    rw [stalkIdeal_vanishingIdeal_closure_eq hsp₁,
      stalkIdeal_vanishingIdeal_closure_eq hsp₂] at hp_eq
    exact hne (eq_of_comap_stalkSpecializes_eq hsp₁ hsp₂ hp_eq)
  · -- Outside `I.support`, `I.blowupToBase` is an isomorphism over `I.support.compl`.
    let Ucompl : W.Opens := I.support.compl
    have hdisj_U : Disjoint (Ucompl : Set W) (I.support : Set W) := disjoint_compl_left
    have _ : IsIso (I.blowupToBase ∣_ Ucompl) :=
      I.isIso_blowupToBase_restrict_of_disjoint_support hdisj_U
    have hη₁U : η₁ ∈ I.blowupToBase ⁻¹ᵁ Ucompl :=
      hsp₁.mem_open (I.blowupToBase ⁻¹ᵁ Ucompl).2 hw₀_supp
    have hη₂U : η₂ ∈ I.blowupToBase ⁻¹ᵁ Ucompl :=
      hsp₂.mem_open (I.blowupToBase ⁻¹ᵁ Ucompl).2 hw₀_supp
    have hbase_eq : ∀ x : (I.blowupToBase ⁻¹ᵁ Ucompl).toScheme,
        ((I.blowupToBase ∣_ Ucompl) x).1 = I.blowupToBase x.1 := fun x ↦
      congrArg (fun g : (I.blowupToBase ⁻¹ᵁ Ucompl).toScheme ⟶ W ↦ g x)
        (morphismRestrict_ι I.blowupToBase Ucompl)
    have hinj := (I.blowupToBase ∣_ Ucompl).homeomorph.injective
    let x₁ : (I.blowupToBase ⁻¹ᵁ Ucompl).toScheme := ⟨η₁, hη₁U⟩
    let x₂ : (I.blowupToBase ⁻¹ᵁ Ucompl).toScheme := ⟨η₂, hη₂U⟩
    have heq_sub : x₁ = x₂ := hinj (Subtype.ext (by
      change ((I.blowupToBase ∣_ Ucompl) x₁).1 = ((I.blowupToBase ∣_ Ucompl) x₂).1
      rw [hbase_eq x₁, hbase_eq x₂]; exact himg_eq))
    exact hne (congrArg Subtype.val heq_sub)

end DisjointEquimultipleCurves

end AlgebraicGeometry

