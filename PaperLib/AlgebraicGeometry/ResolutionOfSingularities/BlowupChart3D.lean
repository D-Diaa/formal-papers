/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.FinitePointsCenter

import Mathlib.AlgebraicGeometry.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.Scheme.StalkSpecializes
import TauCeti.RingTheory.CohenMacaulay.Height
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.Quotient

/-!
# Blowup Stalk Chart Extraction and Local Hypersurface Bridge Helpers

This module complements `FinitePointsCenter.lean` by providing:

1. **Stalk chart extraction** (`stalkIso_of_notMem_support`, `exists_pointStep_chart_data`,
   `exists_curveStep_chart_data`): extracting explicit affine blowup chart rings, maximal ideals,
   local ring homomorphisms matching `(I.blowupToBase.stalkMap w').hom`, strict-transform
   factorizations `φ f = u * φ a ^ m * f'`, and exceptional-divisor equations
   `(I.comap I.blowupToBase).stalkIdeal w' = Ideal.span {φ a}`.
2. **Local hypersurface bridge helpers**:
   - `no_heightTwo_equimultiple_of_zeroDim`: a 0-dimensional equimultiple locus rules out all
     height-2 equimultiple primes at any stalk.
   - `isN1_quotient_prime_of_isProper_specComplete`: height-2 prime quotients of 3D stalks on
     proper regular models over a complete Noetherian local base are N-1.
   - `permissible_regularCurve_of_maxMult`: any regular curve inside a closed maximal-multiplicity
     locus is a permissible center with constant multiplicity `m` and regular height-2 stalk
     ideals at all 3D points.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing TauCeti
open TauCeti.AlgebraicGeometry reesAlgebra

namespace AlgebraicGeometry

/-! ### Section 1: Stalk Chart Extraction for No-Op, Point, and Curve Steps -/

section StalkChartExtraction

/-- Composition of `germ ≫ stalkMap f w' ≫ stalkCongr ≫ stalkMap ψ q` via `subst hψq`. -/
private theorem germ_stalkMap_comp_stalkCongr {W Y Z : Scheme.{u}} (f : Y ⟶ W) (ψ : Z ⟶ Y)
    {w' : Y} {q : Z} (hψq : ψ q = w') (U : W.Opens) (hwU : f w' ∈ U) :
    W.presheaf.germ U (f w') hwU ≫ f.stalkMap w' ≫
      (Y.presheaf.stalkCongr (Inseparable.of_eq hψq.symm)).hom ≫ ψ.stalkMap q =
    (ψ ≫ f).app U ≫ Z.presheaf.germ ((ψ ≫ f) ⁻¹ᵁ U) q (by change f (ψ q) ∈ U; rwa [hψq]) := by
  subst hψq
  have h : Y.presheaf.germ (f ⁻¹ᵁ U) (ψ q) hwU ≫ ψ.stalkMap q =
      ψ.app (f ⁻¹ᵁ U) ≫ Z.presheaf.germ (ψ ⁻¹ᵁ (f ⁻¹ᵁ U)) q hwU :=
    Scheme.Hom.germ_stalkMap ψ (f ⁻¹ᵁ U) q hwU
  have h1 : W.presheaf.germ U (f (ψ q)) hwU ≫ f.stalkMap (ψ q) ≫
        (Y.presheaf.stalkCongr Inseparable.rfl).hom ≫ ψ.stalkMap q =
      f.app U ≫ Y.presheaf.germ (f ⁻¹ᵁ U) (ψ q) hwU ≫ ψ.stalkMap q := by
    rw [Scheme.Hom.germ_stalkMap_assoc]
    simp [TopCat.Presheaf.stalkCongr_hom]
  rw [h1, h, Scheme.Hom.comp_app]
  exact (Category.assoc (f.app U) (ψ.app (f ⁻¹ᵁ U))
    (Z.presheaf.germ (ψ ⁻¹ᵁ (f ⁻¹ᵁ U)) q hwU)).symm

/-- Transport `g.app U ≫ germ` across an equality of scheme morphisms `g₁ = g₂`. -/
private theorem app_comp_germ_of_eq {W Z : Scheme.{u}} {g₁ g₂ : Z ⟶ W} (h : g₁ = g₂)
    (U : W.Opens) (q : Z) (hq : q ∈ g₁ ⁻¹ᵁ U) :
    g₁.app U ≫ Z.presheaf.germ (g₁ ⁻¹ᵁ U) q hq =
      g₂.app U ≫ Z.presheaf.germ (g₂ ⁻¹ᵁ U) q (h ▸ hq) := by
  subst h; rfl

/-- Expand `(g₁ ≫ g₂).app U ≫ germ` cleanly without implicit-transparency mismatch on opens. -/
private theorem comp_app_germ_eq {W Y Z : Scheme.{u}} (g₁ : Z ⟶ Y) (g₂ : Y ⟶ W)
    (U : W.Opens) (q : Z) (hq : q ∈ (g₁ ≫ g₂) ⁻¹ᵁ U) :
    (g₁ ≫ g₂).app U ≫ Z.presheaf.germ ((g₁ ≫ g₂) ⁻¹ᵁ U) q hq =
      g₂.app U ≫ g₁.app (g₂ ⁻¹ᵁ U) ≫ Z.presheaf.germ (g₁ ⁻¹ᵁ (g₂ ⁻¹ᵁ U)) q hq :=
  Category.assoc (g₂.app U) (g₁.app (g₂ ⁻¹ᵁ U)) (Z.presheaf.germ (g₁ ⁻¹ᵁ (g₂ ⁻¹ᵁ U)) q hq)

/-- Naturality of `Spec.map φ` on restriction from `⊤` followed by `germ`. -/
private theorem spec_map_app_germ_eq {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (V : (Spec A).Opens) (q : Spec B) (hq : q ∈ Spec.map φ ⁻¹ᵁ V) :
    (Spec A).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫ (Spec.map φ).app V ≫
      (Spec B).presheaf.germ (Spec.map φ ⁻¹ᵁ V) q hq =
    (Spec.map φ).appTop ≫ (Spec B).presheaf.germ ⊤ q (Opens.mem_top q) := by
  rw [← Category.assoc, (Spec.map φ).naturality (homOfLE (le_top : V ≤ ⊤)).op, Category.assoc,
    TopCat.Presheaf.germ_res]
  rfl

/-- Generic stalk-map compatibility: if `ψ ≫ f = Spec.map (ofHom α) ≫ W.fromSpecStalk (f w')`
and `ψ q = w'`, then composing `f.stalkMap w'` with `ψ.stalkMap q ≫ Spec.stalkIso` yields
`(algebraMap B (Localization.AtPrime q.asIdeal)).comp α`. -/
private theorem stalkMap_comp_specStalkIso_eq_of_comp_fromSpecStalk
    {W Y : Scheme.{u}} {B : Type u} [CommRing B] (f : Y ⟶ W) (w' : Y)
    (α : W.presheaf.stalk (f w') →+* B) (ψ : Spec (.of B) ⟶ Y)
    (hcomp : ψ ≫ f = Spec.map (CommRingCat.ofHom α) ≫ W.fromSpecStalk (f w'))
    (q : PrimeSpectrum B) (hψq : ψ q = w') :
    (f.stalkMap w' ≫ (Y.presheaf.stalkCongr (Inseparable.of_eq hψq.symm)).hom ≫
      ψ.stalkMap q ≫ (Spec.stalkIso (.of B) q).hom).hom =
      (algebraMap B (Localization.AtPrime q.asIdeal)).comp α := by
  let w := f w'
  let A := W.presheaf.stalk w
  have hcat : f.stalkMap w' ≫ (Y.presheaf.stalkCongr (Inseparable.of_eq hψq.symm)).hom ≫
        ψ.stalkMap q ≫ (Spec.stalkIso (.of B) q).hom =
      CommRingCat.ofHom ((algebraMap B (Localization.AtPrime q.asIdeal)).comp α) := by
    refine TopCat.Presheaf.stalk_hom_ext W.presheaf fun U hwU ↦ ?_
    have hq_pre : q ∈ (ψ ≫ f) ⁻¹ᵁ U := by change f (ψ q) ∈ U; rwa [hψq]
    let φ : A ⟶ .of B := CommRingCat.ofHom α
    have hcomp' : ψ ≫ f = Spec.map φ ≫ W.fromSpecStalk w := hcomp
    have hq_pre2 : q ∈ (Spec.map φ ≫ W.fromSpecStalk w) ⁻¹ᵁ U := hcomp' ▸ hq_pre
    have h1 := congrArg (· ≫ (Spec.stalkIso (.of B) q).hom)
      (germ_stalkMap_comp_stalkCongr f ψ hψq U hwU)
    have h2 := congrArg (· ≫ (Spec.stalkIso (.of B) q).hom)
      (app_comp_germ_of_eq hcomp' U q hq_pre)
    have h3 := congrArg (· ≫ (Spec.stalkIso (.of B) q).hom)
      (comp_app_germ_eq (Spec.map φ) (W.fromSpecStalk w) U q hq_pre2)
    have hnat := congrArg (· ≫ (Spec.stalkIso (.of B) q).hom)
      (spec_map_app_germ_eq φ (W.fromSpecStalk w ⁻¹ᵁ U) q hq_pre2)
    simp only [Category.assoc] at h1 h2 h3 hnat ⊢
    rw [h1, h2, h3, Scheme.fromSpecStalk_app hwU, Category.assoc, Category.assoc, hnat,
      ← Category.assoc (Scheme.ΓSpecIso A).inv, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc, Spec.germ_stalkMapIso_hom, Iso.inv_hom_id_assoc]
    rfl
  exact congrArg CommRingCat.Hom.hom hcat

/-- Transporting `K.stalkIdeal y₂` along `stalkCongr` for `y₁ = y₂` gives `K.stalkIdeal y₁`. -/
private theorem stalkIdeal_map_stalkCongr {Y : Scheme.{u}} (K : Y.IdealSheafData)
    {y₁ y₂ : Y} (h : y₁ = y₂) :
    (K.stalkIdeal y₂).map
        (Y.presheaf.stalkCongr (Inseparable.of_eq h.symm)).commRingCatIsoToRingEquiv.toRingHom =
      K.stalkIdeal y₁ := by
  subst h; simp

/-- Fundamental stalk-map compatibility on an affine blowup chart: composing
`I.blowupToBase.stalkMap w'` with `blowupStalkChartAffineEquiv I w ha q` yields the canonical
ring homomorphism `A → B → Localization.AtPrime q.asIdeal`. -/
private theorem blowupStalkChartAffineEquiv_comp_stalkMap {W : Scheme.{u}} (I : W.IdealSheafData)
    {w' : I.blowup} {a : W.presheaf.stalk (I.blowupToBase w')}
    (ha : a ∈ I.stalkIdeal (I.blowupToBase w'))
    (q : PrimeSpectrum ((I.stalkIdeal (I.blowupToBase w')).affineBlowup a (Localization.Away a)))
    (hψq : (affineBlowupι (Localization.Away a) ha ≫
      blowupStalkChart I (I.blowupToBase w')) q = w') :
    let w := I.blowupToBase w'
    let A := W.presheaf.stalk w
    let B := (I.stalkIdeal w).affineBlowup a (Localization.Away a)
    let e :=
      (I.blowup.presheaf.stalkCongr (Inseparable.of_eq hψq.symm)).commRingCatIsoToRingEquiv.trans
        (blowupStalkChartAffineEquiv I w ha q)
    e.toRingHom.comp (I.blowupToBase.stalkMap w').hom =
      (algebraMap B (Localization.AtPrime q.asIdeal)).comp (algebraMap A B) := by
  intro w A B e
  let ψ : Spec (.of B) ⟶ I.blowup := affineBlowupι (Localization.Away a) ha ≫ blowupStalkChart I w
  have hcomp : ψ ≫ I.blowupToBase =
      Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ W.fromSpecStalk w := by
    dsimp only [ψ]
    rw [Category.assoc, blowupStalkChart_comp_blowupToBase, toSpecCoeff_reesAlgebra,
      ← Category.assoc, affineBlowupι_toSpecZero]
  exact stalkMap_comp_specStalkIso_eq_of_comp_fromSpecStalk I.blowupToBase w'
    (algebraMap A B) ψ hcomp q hψq

/-- **No-op stalk isomorphism outside `I.support`**: if `w' : I.blowup` maps to
`w := I.blowupToBase w' ∉ I.support`, then `(I.blowupToBase.stalkMap w').hom` is a ring isomorphism
transporting `ι.ker.stalkIdeal w` to `(I.blowupMap ι).ker.stalkIdeal w'` and every `J.stalkIdeal w`
to `(J.comap I.blowupToBase).stalkIdeal w'`. -/
theorem stalkIso_of_notMem_support {W X : Scheme.{u}} [IsNoetherian W]
    (ι : X ⟶ W) [IsClosedImmersion ι] (I : W.IdealSheafData)
    {w' : I.blowup} (hw : I.blowupToBase w' ∉ (I.support : Set W)) :
    ∃ e : W.presheaf.stalk (I.blowupToBase w') ≃+* I.blowup.presheaf.stalk w',
      e.toRingHom = (I.blowupToBase.stalkMap w').hom ∧
      (ι.ker.stalkIdeal (I.blowupToBase w')).map e.toRingHom = (I.blowupMap ι).ker.stalkIdeal w' ∧
      ∀ J : W.IdealSheafData,
        (J.stalkIdeal (I.blowupToBase w')).map e.toRingHom =
          (J.comap I.blowupToBase).stalkIdeal w' := by
  let w := I.blowupToBase w'
  let Ucompl : W.Opens := I.support.compl
  have hdisj : Disjoint (Ucompl : Set W) (I.support : Set W) := disjoint_compl_left
  have _ : IsIso (I.blowupToBase ∣_ Ucompl) :=
    I.isIso_blowupToBase_restrict_of_disjoint_support hdisj
  have hiso : IsIso (I.blowupToBase.stalkMap w') :=
    isIso_stalkMap_of_isIso_morphismRestrict I.blowupToBase (U := Ucompl) hw
  let e : W.presheaf.stalk w ≃+* I.blowup.presheaf.stalk w' :=
    (@asIso _ _ _ _ _ hiso).commRingCatIsoToRingEquiv
  have he_hom : e.toRingHom = (I.blowupToBase.stalkMap w').hom := rfl
  refine ⟨e, he_hom, ?_, fun J ↦ (Scheme.IdealSheafData.stalkIdeal_comap J I.blowupToBase w').symm⟩
  let A := W.presheaf.stalk w
  have htop : I.stalkIdeal w = ⊤ := by
    by_contra hne
    exact hw ((mem_support_iff_stalkIdeal_ne_top I w).mpr hne)
  have h1_mem : (1 : A) ∈ I.stalkIdeal w := htop ▸ Submodule.mem_top
  have h1_span : Ideal.span (Set.range (fun _ : Unit ↦ (1 : A))) = I.stalkIdeal w := by
    rw [htop]; simp
  obtain ⟨u, hu, -⟩ := exists_blowupStalkChart_eq_of_blowupToBase_eq I w rfl
  obtain ⟨_, q, hqk⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_opensRange_affineBlowupι (I := I.stalkIdeal w) h1_span).ge
      (show u ∈ (⊤ : (Proj (grade (I.stalkIdeal w))).Opens) from trivial))
  let B := (I.stalkIdeal w).affineBlowup (1 : A) (Localization.Away (1 : A))
  let ψ := affineBlowupι (Localization.Away (1 : A)) h1_mem ≫ blowupStalkChart I w
  have hψq : ψ q = w' := by
    change blowupStalkChart I w ((affineBlowupι (Localization.Away (1 : A)) h1_mem) q) = w'
    rw [hqk, hu]
  have _ : q.asIdeal.IsPrime := q.2
  let e_chart : I.blowup.presheaf.stalk w' ≃+* Localization.AtPrime q.asIdeal :=
    (I.blowup.presheaf.stalkCongr (Inseparable.of_eq hψq.symm)).commRingCatIsoToRingEquiv.trans
      (blowupStalkChartAffineEquiv I w h1_mem q)
  have hcompat : e_chart.toRingHom.comp e.toRingHom =
      (algebraMap B (Localization.AtPrime q.asIdeal)).comp (algebraMap A B) :=
    blowupStalkChartAffineEquiv_comp_stalkMap I h1_mem q hψq
  have hA1_bij : Function.Bijective (algebraMap A (Localization.Away (1 : A))) :=
    (IsLocalization.atUnits A (Submonoid.powers (1 : A)) (by
      rintro _ ⟨n, rfl⟩; simp)).bijective
  have hB1_bij : Function.Bijective (algebraMap B (Localization.Away (1 : A))) := by
    refine ⟨Subtype.val_injective, fun y ↦ ?_⟩
    obtain ⟨r, rfl⟩ := hA1_bij.2 y
    exact ⟨algebraMap A B r, rfl⟩
  have hmap_ker : ((I.blowupMap ι).ker.stalkIdeal w').map e_chart.toRingHom =
      (((ι.ker.stalkIdeal w).map (algebraMap A (Localization.Away (1 : A)))).comap
        (algebraMap B (Localization.Away (1 : A)))).map
          (algebraMap B (Localization.AtPrime q.asIdeal)) := by
    let eCongr :=
      (I.blowup.presheaf.stalkCongr (Inseparable.of_eq hψq.symm)).commRingCatIsoToRingEquiv
    have hst := stalkIdeal_strictTransform_affineBlowup_eq ι I w h1_mem q
    have hcongr_ideal : ((I.blowupMap ι).ker.stalkIdeal w').map eCongr.toRingHom =
        (I.blowupMap ι).ker.stalkIdeal (ψ q) :=
      stalkIdeal_map_stalkCongr (I.blowupMap ι).ker hψq
    have hcomp_eq : e_chart.toRingHom =
        (blowupStalkChartAffineEquiv I w h1_mem q).toRingHom.comp eCongr.toRingHom := rfl
    rw [hcomp_eq, ← Ideal.map_map, hcongr_ideal]
    exact hst
  have hsat : ((ι.ker.stalkIdeal w).map (algebraMap A (Localization.Away (1 : A)))).comap
      (algebraMap B (Localization.Away (1 : A))) = (ι.ker.stalkIdeal w).map (algebraMap A B) := by
    have htower : algebraMap A (Localization.Away (1 : A)) =
        (algebraMap B (Localization.Away (1 : A))).comp (algebraMap A B) := by
      ext r; exact IsScalarTower.algebraMap_apply A B (Localization.Away (1 : A)) r
    rw [htower, ← Ideal.map_map]
    exact Ideal.comap_map_of_bijective _ hB1_bij
  rw [hsat, Ideal.map_map, ← hcompat, ← Ideal.map_map] at hmap_ker
  have hback := congrArg (Ideal.map e_chart.symm.toRingHom) hmap_ker
  simp only [Ideal.map_map, ← RingHom.comp_assoc, RingEquiv.symm_toRingHom_comp_toRingHom,
    RingHom.id_comp, Ideal.map_id] at hback
  exact hback.symm

/-- Pure-algebra saturation lemma: if `a_B := algebraMap S B a` is prime in `B`,
`algebraMap S B f = a_B ^ m * f_B`, and `f_B ∉ Ideal.span {a_B}`, then
`((Ideal.span {f}) · S_a) ∩ B = Ideal.span {f_B}`. -/
private theorem saturated_affineBlowup_eq_span' {S : Type u} [CommRing S]
    (I : Ideal S) {a : S} {f : S} {m : ℕ}
    (f_B : I.affineBlowup a (Localization.Away a))
    (hf_eq : algebraMap S _ f = algebraMap S _ a ^ m * f_B)
    (ha_prime : Prime (algebraMap S (I.affineBlowup a (Localization.Away a)) a))
    (hf_not : f_B ∉ Ideal.span {algebraMap S (I.affineBlowup a (Localization.Away a)) a}) :
    let B := I.affineBlowup a (Localization.Away a)
    ((Ideal.span {f}).map (algebraMap S (Localization.Away a))).comap
      (algebraMap B (Localization.Away a)) = Ideal.span {f_B} := by
  intro B
  let aB : B := algebraMap S B a
  have ha_reg : IsRegular aB := Ideal.isRegular_algebraMap_affineBlowup (I := I) (a := a)
  have _ : IsLocalization.Away aB (Localization.Away a) :=
    isLocalization_powers_algebraMap_affineBlowup I a
  apply le_antisymm
  · intro h hh
    rw [Ideal.mem_comap, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hh
    obtain ⟨c, hc⟩ := hh
    obtain ⟨⟨d, ⟨_, k, rfl⟩⟩, hcd⟩ := IsLocalization.surj (Submonoid.powers aB) c
    have hmul : algebraMap B (Localization.Away a) (aB ^ k * h) =
        algebraMap B (Localization.Away a) (algebraMap S B f * d) := by
      rw [map_mul, map_pow, mul_comm (algebraMap B (Localization.Away a) aB ^ k), hc, mul_assoc]
      have hcd' : c * algebraMap B (Localization.Away a) aB ^ k =
          algebraMap B (Localization.Away a) d := by simpa only [map_pow] using hcd
      rw [hcd', map_mul, ← IsScalarTower.algebraMap_apply S B (Localization.Away a)]
    have hmulB : aB ^ k * h = aB ^ m * (f_B * d) := by
      have hinj : Function.Injective (algebraMap B (Localization.Away a)) := Subtype.val_injective
      have h1 := hinj hmul
      rw [hf_eq, mul_assoc] at h1
      exact h1
    rw [Ideal.mem_span_singleton]
    by_cases hkm : k ≤ m
    · have h1 : aB ^ k * h = aB ^ k * (aB ^ (m - k) * (f_B * d)) := by
        calc aB ^ k * h = aB ^ m * (f_B * d) := hmulB
          _ = aB ^ (k + (m - k)) * (f_B * d) := by rw [Nat.add_sub_cancel' hkm]
          _ = aB ^ k * (aB ^ (m - k) * (f_B * d)) := by rw [pow_add, mul_assoc]
      have h2 := (ha_reg.pow k).left h1
      exact ⟨aB ^ (m - k) * d, by rw [h2]; ring⟩
    · have h1 : aB ^ m * (aB ^ (k - m) * h) = aB ^ m * (f_B * d) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega : m ≤ k), hmulB]
      have h2 : aB ^ (k - m) * h = f_B * d := (ha_reg.pow m).left h1
      have hdvd : aB ^ (k - m) ∣ d := by
        have hstep : ∀ n : ℕ, ∀ x : B, aB ^ n ∣ f_B * x → aB ^ n ∣ x := by
          intro n
          induction n with
          | zero => intro x _; exact one_dvd x
          | succ n ih =>
            intro x hx
            have h1' : aB ∣ f_B * x := (dvd_pow_self aB (Nat.succ_ne_zero n)).trans hx
            rcases ha_prime.dvd_or_dvd h1' with hf_dvd | hx_dvd
            · exact absurd (Ideal.mem_span_singleton.mpr hf_dvd) hf_not
            · obtain ⟨x', rfl⟩ := hx_dvd
              have hpow : aB * (aB ^ n) ∣ aB * (f_B * x') := by
                have htmp : aB ^ (n + 1) = aB * aB ^ n := pow_succ' aB n
                rw [← htmp]; simpa [mul_left_comm] using hx
              obtain ⟨q, hq⟩ := hpow
              have hq' : aB ^ n ∣ f_B * x' :=
                ⟨q, ha_reg.left (show aB * (f_B * x') = aB * (aB ^ n * q) by rw [hq, mul_assoc])⟩
              obtain ⟨r, rfl⟩ := ih x' hq'
              exact ⟨r, by rw [pow_succ', mul_assoc]⟩
        exact hstep (k - m) d ⟨h, by rw [h2]⟩
      obtain ⟨d', rfl⟩ := hdvd
      have h3 : aB ^ (k - m) * h = aB ^ (k - m) * (f_B * d') := by rw [h2]; ring
      exact ⟨d', (ha_reg.pow (k - m)).left h3⟩
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton]
    have hu : IsUnit (algebraMap S (Localization.Away a) a ^ m) :=
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a).pow m
    refine ⟨(hu.unit⁻¹ : (Localization.Away a)ˣ), ?_⟩
    have h1 := congrArg (algebraMap B (Localization.Away a)) hf_eq
    rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply S B (Localization.Away a),
      ← IsScalarTower.algebraMap_apply S B (Localization.Away a)] at h1
    calc algebraMap B (Localization.Away a) f_B
        = ((hu.unit⁻¹ : (Localization.Away a)ˣ) : Localization.Away a) *
            (algebraMap S (Localization.Away a) a ^ m *
              algebraMap B (Localization.Away a) f_B) := by
          rw [← mul_assoc, hu.val_inv_mul, one_mul]
      _ = algebraMap S (Localization.Away a) f *
            ((hu.unit⁻¹ : (Localization.Away a)ˣ) : Localization.Away a) := by
          rw [← h1, mul_comm]

/-- Strict transform of `f` on a 3D point blowup chart is not divisible by the exceptional
generator. -/
private theorem strictTransform_pointBlowup_notMem_span' {S : Type u} [CommRing S]
    [IsRegularLocalRing S] (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (j : Fin 3) {f : S} (hf0 : f ≠ 0) :
    let a := paramTuple u v z j
    let B := (maximalIdeal S).affineBlowup a (Localization.Away a)
    ∃ f_B : B,
      algebraMap S B f = algebraMap S B a ^ ordMax f * f_B ∧
      f_B ∉ Ideal.span {algebraMap S B a} := by
  intro a B
  have ha_mem : a ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by fin_cases j <;> simp [a])
  have ha_not2 : a ∉ maximalIdeal S ^ 2 := by
    intro ha2
    have h0 := (initialForm_eq_zero_iff hdim hspan 1 (by rwa [pow_one])).mpr ha2
    have hX := initialForm_eq_of_sub_eval_mem hdim hspan (by rwa [pow_one])
      (P := MvPolynomial.X j) (MvPolynomial.isHomogeneous_X _ j) (by simp [a])
    have hX0 : (MvPolynomial.X j : MvPolynomial (Fin 3) (ResidueField S)) = 0 := by
      simpa [MvPolynomial.map_X] using hX.symm.trans h0
    have hc := congrArg (fun p : MvPolynomial (Fin 3) (ResidueField S) ↦
      p.coeff (Finsupp.single j 1)) hX0
    simp [MvPolynomial.coeff_X] at hc
  have ha0 : a ≠ 0 := fun h0 ↦ ha_not2 (h0 ▸ zero_mem _)
  have hfm : f ∈ maximalIdeal S ^ ordMax f := mem_maximalIdeal_pow_ordMax hf0
  obtain ⟨f_B, ⟨hf_eq, _⟩, _⟩ := existsUnique_strictTransform_pointBlowup hdim hspan j hfm
  refine ⟨f_B, hf_eq, fun hmem ↦ ?_⟩
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨g_B, rfl⟩ := hmem
  obtain ⟨n, y, hy, hgy⟩ := (Ideal.mem_affineBlowup_iff (S := Localization.Away a) ha_mem).mp g_B.2
  have hmul_S : a ^ n * f = a ^ (ordMax f + 1) * y := by
    apply IsLocalization.injective (Localization.Away a)
      (powers_le_nonZeroDivisors_of_noZeroDivisors ha0)
    have h1 := congrArg Subtype.val hf_eq
    change algebraMap S (Localization.Away a) f =
      algebraMap S (Localization.Away a) a ^ ordMax f *
        (algebraMap S (Localization.Away a) a * g_B.1) at h1
    rw [map_mul, map_pow, map_mul, map_pow, h1, ← hgy, pow_succ]
    ring
  have hmul_mem : a ^ n * f ∈ maximalIdeal S ^ (n + ordMax f + 1) := by
    rw [hmul_S, show n + ordMax f + 1 = (ordMax f + 1) + n by omega, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow ha_mem _) hy
  have ha_ord : ordMax a = 1 := (ordMax_eq_iff ha0 1).mpr ⟨by rwa [pow_one], ha_not2⟩
  have han_ord : ∀ k : ℕ, ordMax (a ^ k) = k := fun k ↦ by
    induction k with
    | zero =>
      rw [pow_zero]; exact (ordMax_eq_iff one_ne_zero 0).mpr
        ⟨by simp, fun h ↦ by
          rw [pow_one] at h
          exact (IsLocalRing.maximalIdeal.isMaximal S).ne_top ((Ideal.eq_top_iff_one _).mpr h)⟩
    | succ k ih => rw [pow_succ, ordMax_mul (pow_ne_zero k ha0) ha0, ih, ha_ord]
  have hge := (le_ordMax_iff (mul_ne_zero (pow_ne_zero n ha0) hf0) _).mpr hmul_mem
  rw [ordMax_mul (pow_ne_zero n ha0) hf0, han_ord n] at hge
  omega

/-- Strict transform of `f` on a 3D regular-curve blowup chart is not divisible by the exceptional
generator. -/
private theorem strictTransform_curveBlowup_notMem_span' {S : Type u} [CommRing S]
    [IsRegularLocalRing S] (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) {f : S} (hf0 : f ≠ 0)
    (hf_curve : f ∈ Ideal.span {u, z} ^ ordMax f) :
    let B := (Ideal.span ({u, z} : Set S)).affineBlowup u (Localization.Away u)
    ∃ f_B : B,
      algebraMap S B f = algebraMap S B u ^ ordMax f * f_B ∧
      f_B ∉ Ideal.span {algebraMap S B u} := by
  intro B
  let m := ordMax f
  obtain ⟨f_B, hf_eq, _⟩ := existsUnique_strictTransform_curveBlowup_u hf_curve
  refine ⟨f_B, hf_eq, fun hmem ↦ ?_⟩
  obtain ⟨c, hc_eq⟩ := exists_homog_expansion_pair m hf_curve
  have hzI : z ∈ Ideal.span ({u, z} : Set S) := Ideal.subset_span (by simp)
  let z_B : B := ⟨TauCeti.Localization.divBy z u, Ideal.divBy_mem_affineBlowup hzI⟩
  have hzB_mul : algebraMap S B u * z_B = algebraMap S B z :=
    Subtype.ext (TauCeti.Localization.algebraMap_mul_divBy z u)
  have hfB_sum : f_B = ∑ k : Fin (m + 1), algebraMap S B (c k) * z_B ^ k.1 := by
    apply ((Ideal.isRegular_algebraMap_affineBlowup (I := Ideal.span {u, z}) (a := u)).pow m).left
    dsimp only
    rw [← hf_eq, hc_eq, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_mul, map_pow, map_pow, ← hzB_mul, mul_pow,
      show algebraMap S B u ^ m = algebraMap S B u ^ (m - k.1) * algebraMap S B u ^ k.1 by
        rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)]]
    ring
  have hu_m : u ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
  have hz_m : z ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
  let ψ : B →+* Polynomial (ResidueField S) := curveBlowupFiberHom hdim hspan
  have hψ0 : ψ f_B = 0 := by
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
    have hres_u : residue S u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hu_m
    rw [hg, map_mul, curveBlowupFiberHom_algebraMap, hres_u, map_zero, zero_mul]
  have hψ_sum : ψ f_B = ∑ k : Fin (m + 1), Polynomial.C (residue S (c k)) * Polynomial.X ^ k.1 := by
    rw [hfB_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_pow, curveBlowupFiberHom_algebraMap, curveBlowupFiberHom_divBy_z]
  have hnot : f ∉ maximalIdeal S ^ (m + 1) := notMem_maximalIdeal_pow_ordMax_succ hf0
  apply hnot
  rw [hc_eq]
  refine Ideal.sum_mem _ fun k _ ↦ ?_
  have hcoeff : residue S (c k) = 0 := by
    have h1 := congrArg (fun p : Polynomial (ResidueField S) ↦ p.coeff k.1) (hψ_sum.symm.trans hψ0)
    have hsum : (∑ j : Fin (m + 1), Polynomial.C (residue S (c j)) *
        Polynomial.X ^ j.1).coeff k.1 =
        ∑ j : Fin (m + 1), (Polynomial.C (residue S (c j)) * Polynomial.X ^ j.1).coeff k.1 :=
      map_sum (Polynomial.lcoeff (ResidueField S) k.1) _ _
    rw [Polynomial.coeff_zero, hsum] at h1
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at h1
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ ite_eq_right_iff.mpr fun heq ↦
        absurd heq (Fin.val_ne_of_ne hjk.symm))
      (fun h ↦ absurd (Finset.mem_univ k) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h1
    exact h1
  have hck : c k ∈ maximalIdeal S := (Ideal.Quotient.eq_zero_iff_mem).mp hcoeff
  have hprod : u ^ (m - k.1) * z ^ k.1 ∈ maximalIdeal S ^ m := by
    have h1 : u ^ (m - k.1) ∈ maximalIdeal S ^ (m - k.1) := Ideal.pow_mem_pow hu_m _
    have h2 : z ^ k.1 ∈ maximalIdeal S ^ k.1 := Ideal.pow_mem_pow hz_m _
    have h3 := Ideal.mul_mem_mul h1 h2
    rwa [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)] at h3
  rw [mul_assoc, pow_succ']
  exact Ideal.mul_mem_mul hck hprod

/-- In an integral domain `R`, if `Ideal.span {g} = Ideal.span {f}` and `f ≠ 0`, then `g = u * f`
for a unit `u : R`. -/
private theorem exists_isUnit_mul_of_span_eq {R : Type*} [CommRing R] [IsDomain R] {f g : R}
    (hf0 : f ≠ 0) (h : Ideal.span {g} = Ideal.span {f}) :
    ∃ u : R, IsUnit u ∧ g = u * f := by
  have hg_mem : g ∈ Ideal.span {f} := h ▸ Ideal.mem_span_singleton_self g
  have hf_mem : f ∈ Ideal.span {g} := h.symm ▸ Ideal.mem_span_singleton_self f
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hg_mem
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hf_mem
  have hvu : u * v = 1 := mul_left_cancel₀ hf0 (by
    calc f * (u * v) = (f * u) * v := by ring
      _ = g * v := by rw [← hu]
      _ = f * 1 := by rw [← hv, mul_one])
  exact ⟨u, isUnit_iff_exists_inv.mpr ⟨v, hvu⟩, by rw [hu, mul_comm]⟩

/-- Map a composed `RingEquiv.trans` across two ideal equalities without unfolding concrete rings.
-/
private theorem ideal_map_trans_eq_span {R₁ R₂ R₃ : Type*} [Semiring R₁] [Semiring R₂]
    [Semiring R₃] (e₁ : R₁ ≃+* R₂) (e₂ : R₂ ≃+* R₃)
    {I₁ : Ideal R₁} {I₂ : Ideal R₂} {I₃ : Ideal R₃}
    (h1 : I₁.map e₁.toRingHom = I₂) (h2 : I₂.map e₂.toRingHom = I₃) :
    I₁.map (e₁.trans e₂).toRingHom = I₃ := by
  have hcomp : (e₁.trans e₂).toRingHom = e₂.toRingHom.comp e₁.toRingHom := rfl
  rw [hcomp, ← Ideal.map_map, h1, h2]

/-- Map a principal ideal equality without rewriting inside concrete localization rings. -/
private theorem ideal_map_eq_span_of_eq {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    {K : Ideal R} {x : R} (h : K = Ideal.span {x}) :
    K.map φ = Ideal.span {φ x} := by
  rw [h, Ideal.map_span, Set.image_singleton]

/-- Pull back a principal ideal generator across a ring equivalence. -/
private theorem ideal_eq_span_of_map_equiv {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) {K : Ideal R} {x : S} (h : K.map e.toRingHom = Ideal.span {x}) :
    K = Ideal.span {e.symm x} := by
  have h1 := congrArg (Ideal.map e.symm.toRingHom) h
  rwa [Ideal.map_map, RingEquiv.symm_toRingHom_comp_toRingHom, Ideal.map_id,
    Ideal.map_span, Set.image_singleton] at h1

/-- Invert `e.toRingHom.comp φ₀ = ψ` to `e.symm.toRingHom.comp ψ = φ₀`. -/
private theorem symm_comp_eq_of_comp_eq {A L S : Type*} [Semiring A] [Semiring L] [Semiring S]
    (e : S ≃+* L) (φ₀ : A →+* S) (ψ : A →+* L) (h : e.toRingHom.comp φ₀ = ψ) :
    e.symm.toRingHom.comp ψ = φ₀ := by
  ext r
  have hr : e (φ₀ r) = ψ r := RingHom.congr_fun h r
  change e.symm (ψ r) = φ₀ r
  rw [← hr, e.symm_apply_apply]

/-- Transport strict-transform chart data across an equality `I₁ = I₂` of ideals via `subst`. -/
private theorem transport_strictTransform_data {A : Type u} [CommRing A]
    {I₁ I₂ : Ideal A} (hI : I₁ = I₂) {a f : A} {m : ℕ}
    (h : ∃ f_B : I₂.affineBlowup a (Localization.Away a),
      algebraMap A (I₂.affineBlowup a (Localization.Away a)) f =
        algebraMap A (I₂.affineBlowup a (Localization.Away a)) a ^ m * f_B ∧
      Prime (algebraMap A (I₂.affineBlowup a (Localization.Away a)) a) ∧
      f_B ∉ Ideal.span (Set.singleton (algebraMap A
        (I₂.affineBlowup a (Localization.Away a)) a))) :
    ∃ f_B : I₁.affineBlowup a (Localization.Away a),
      algebraMap A (I₁.affineBlowup a (Localization.Away a)) f =
        algebraMap A (I₁.affineBlowup a (Localization.Away a)) a ^ m * f_B ∧
      Prime (algebraMap A (I₁.affineBlowup a (Localization.Away a)) a) ∧
      f_B ∉ Ideal.span (Set.singleton (algebraMap A
        (I₁.affineBlowup a (Localization.Away a)) a)) := by
  subst hI; exact h

/-- Shared existential payload for stalk-chart extraction in `chart_data_self` and
`chart_data_transport`. -/
private def ChartDataProp {A B S : Type u} [CommRing A] [IsLocalRing A]
    [CommSemiring B] [Algebra A B] [CommRing S] (a f : A) (m : ℕ) (f' : S)
    (φ₀ : A →+* S) (E : Ideal S) : Prop :=
  ∃ (P : Ideal B) (_ : P.IsPrime),
    P.IsMaximal ∧
    P.comap (algebraMap A B) = IsLocalRing.maximalIdeal A ∧
    algebraMap A B a ∈ P ∧
    ∃ (e : Localization.AtPrime P ≃+* S) (u : S),
      let φ : A →+* S :=
        e.toRingHom.comp ((algebraMap B (Localization.AtPrime P)).comp (algebraMap A B))
      IsUnit u ∧ φ = φ₀ ∧ φ f = u * φ a ^ m * f' ∧ E = Ideal.span {φ a}

/-- Transport the stalk-chart extraction conclusion across an equality `I₁ = I₂` via `subst`. -/
private theorem transport_chart_conclusion {A S : Type u} [CommRing A] [IsLocalRing A]
    [CommRing S] {I₁ I₂ : Ideal A} (hI : I₁ = I₂) {a : A} {m : ℕ} {f : A} {f' : S}
    {φ₀ : A →+* S} {E : Ideal S}
    (h : ChartDataProp (B := I₁.affineBlowup a (Localization.Away a)) a f m f' φ₀ E) :
    ChartDataProp (B := I₂.affineBlowup a (Localization.Away a)) a f m f' φ₀ E := by
  subst hI; exact h

/-- Pure-algebra membership: if `a_B` is prime in `B = I.affineBlowup a` and `P` lies over
`maximalIdeal A`, then `a_B ∈ P`. -/
private theorem algebraMap_mem_of_prime_comap_maximalIdeal {A : Type u} [CommRing A]
    [IsLocalRing A] {I : Ideal A} {a : A} (ha : a ∈ I)
    (ha_prime : Prime (algebraMap A (I.affineBlowup a (Localization.Away a)) a))
    {P : Ideal (I.affineBlowup a (Localization.Away a))}
    (hP_over : P.comap (algebraMap A (I.affineBlowup a (Localization.Away a))) = maximalIdeal A) :
    algebraMap A (I.affineBlowup a (Localization.Away a)) a ∈ P := by
  let B := I.affineBlowup a (Localization.Away a)
  rw [← Ideal.mem_comap, hP_over]
  have hI_ne_top : I ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : A) ∈ I := htop ▸ Submodule.mem_top
    have h1_B : algebraMap A B a *
        (⟨TauCeti.Localization.divBy 1 a, Ideal.divBy_mem_affineBlowup h1⟩ : B) = 1 :=
      Subtype.ext (by
        change algebraMap A (Localization.Away a) a *
          TauCeti.Localization.divBy (1 : A) a = 1
        rw [TauCeti.Localization.algebraMap_mul_divBy, map_one])
    exact ha_prime.not_isUnit (isUnit_iff_exists_inv.mpr ⟨_, h1_B⟩)
  exact IsLocalRing.le_maximalIdeal hI_ne_top ha

/-- Abstract assembly of the stalk-chart conclusion from an opaque ring equivalence `e_chart`,
parameterized over `[CommSemiring B]` so `Subalgebra.toCommSemiring` and
`OreLocalization.instSemiring` unify without `whnf` diamond reduction. -/
private theorem chart_data_assemble {A B S : Type u} [CommRing A] [IsLocalRing A]
    [CommSemiring B] [Algebra A B] [CommRing S] [IsDomain S]
    {I : Ideal A} {a f : A} {m : ℕ} {f_B : B} {f' : S} (hf'0 : f' ≠ 0)
    {φ₀ : A →+* S} {K' E : Ideal S}
    (P : Ideal B) [P.IsPrime] (hP_max : P.IsMaximal)
    (hP_over : P.comap (algebraMap A B) = maximalIdeal A)
    (haP : algebraMap A B a ∈ P)
    (e_chart : S ≃+* Localization.AtPrime P)
    (hcompat : e_chart.toRingHom.comp φ₀ =
      (algebraMap B (Localization.AtPrime P)).comp (algebraMap A B))
    (hmap_st : K'.map e_chart.toRingHom = Ideal.span {algebraMap B (Localization.AtPrime P) f_B})
    (hf' : K' = Ideal.span {f'})
    (hf_eq : algebraMap A B f = algebraMap A B a ^ m * f_B)
    (hE_eq : E = I.map φ₀)
    (hIB : I.map (algebraMap A B) = Ideal.span {algebraMap A B a}) :
    ChartDataProp (B := B) a f m f' φ₀ E := by
  have hφ_eq : e_chart.symm.toRingHom.comp
        ((algebraMap B (Localization.AtPrime P)).comp (algebraMap A B)) = φ₀ :=
    symm_comp_eq_of_comp_eq e_chart φ₀ _ hcompat
  have hker_g' : K' = Ideal.span {e_chart.symm (algebraMap B (Localization.AtPrime P) f_B)} :=
    ideal_eq_span_of_map_equiv e_chart hmap_st
  obtain ⟨u, hu_unit, hg'_eq⟩ := exists_isUnit_mul_of_span_eq hf'0 (hker_g'.symm.trans hf')
  let φ : A →+* S :=
    e_chart.symm.toRingHom.comp ((algebraMap B (Localization.AtPrime P)).comp (algebraMap A B))
  have hφ_f : φ f = u * φ a ^ m * f' := by
    simp only [φ, RingHom.comp_apply, hf_eq, map_mul, map_pow]
    have h1 : e_chart.symm.toRingHom (algebraMap B (Localization.AtPrime P) f_B) = u * f' := hg'_eq
    rw [h1]; ring
  have hexc : E = Ideal.span {φ a} := by
    rw [hE_eq, ← hφ_eq]
    dsimp only [φ]
    rw [← Ideal.map_map, ← Ideal.map_map, hIB, Ideal.map_span, Set.image_singleton,
      Ideal.map_span, Set.image_singleton]
    rfl
  exact ⟨P, inferInstance, hP_max, hP_over, haP, e_chart.symm, u, hu_unit, hφ_eq, hφ_f, hexc⟩

/-- Extract stalk-chart data directly for `I.stalkIdeal w` (no `Subalgebra.equivOfEq` needed). -/
private theorem chart_data_self {W : Scheme.{u}} [IsNoetherian W] {X : Scheme.{u}}
    {ι : X ⟶ W} [IsClosedImmersion ι] (I : W.IdealSheafData)
    {w' : I.blowup} (hw'_cl : IsClosed ({w'} : Set I.blowup))
    [IsDomain (I.blowup.presheaf.stalk w')]
    {a : W.presheaf.stalk (I.blowupToBase w')}
    (ha : a ∈ I.stalkIdeal (I.blowupToBase w'))
    (q : PrimeSpectrum ((I.stalkIdeal (I.blowupToBase w')).affineBlowup a (Localization.Away a)))
    (hψq : (affineBlowupι (Localization.Away a) ha ≫
      blowupStalkChart I (I.blowupToBase w')) q = w')
    {m : ℕ} {f : W.presheaf.stalk (I.blowupToBase w')}
    (hf : ι.ker.stalkIdeal (I.blowupToBase w') = Ideal.span {f})
    {f' : I.blowup.presheaf.stalk w'} (hf'0 : f' ≠ 0)
    (hf' : (I.blowupMap ι).ker.stalkIdeal w' = Ideal.span {f'})
    (f_B : (I.stalkIdeal (I.blowupToBase w')).affineBlowup a (Localization.Away a))
    (hf_eq : algebraMap (W.presheaf.stalk (I.blowupToBase w'))
        ((I.stalkIdeal (I.blowupToBase w')).affineBlowup a (Localization.Away a)) f =
      algebraMap (W.presheaf.stalk (I.blowupToBase w'))
        ((I.stalkIdeal (I.blowupToBase w')).affineBlowup a (Localization.Away a)) a ^ m * f_B)
    (ha_prime : Prime (algebraMap (W.presheaf.stalk (I.blowupToBase w'))
      ((I.stalkIdeal (I.blowupToBase w')).affineBlowup a (Localization.Away a)) a))
    (hf_not : f_B ∉ Ideal.span (Set.singleton (algebraMap (W.presheaf.stalk (I.blowupToBase w'))
      ((I.stalkIdeal (I.blowupToBase w')).affineBlowup a (Localization.Away a)) a))) :
    ChartDataProp (B := (I.stalkIdeal (I.blowupToBase w')).affineBlowup a (Localization.Away a))
      a f m f' (I.blowupToBase.stalkMap w').hom ((I.comap I.blowupToBase).stalkIdeal w') := by
  let w := I.blowupToBase w'
  let A := W.presheaf.stalk w
  let B := (I.stalkIdeal w).affineBlowup a (Localization.Away a)
  have _ : q.asIdeal.IsPrime := q.2
  have hq_max : q.asIdeal.IsMaximal :=
    isMaximal_of_closed_blowupStalkChart I w ha q (hψq.symm ▸ hw'_cl)
  have hq_over : q.asIdeal.comap (algebraMap A B) = maximalIdeal A :=
    comap_eq_maximalIdeal_of_blowupStalkChart I ha q hψq
  have haq : algebraMap A B a ∈ q.asIdeal :=
    algebraMap_mem_of_prime_comap_maximalIdeal ha ha_prime hq_over
  let e_chart : I.blowup.presheaf.stalk w' ≃+* Localization.AtPrime q.asIdeal :=
    (I.blowup.presheaf.stalkCongr (Inseparable.of_eq hψq.symm)).commRingCatIsoToRingEquiv.trans
      (blowupStalkChartAffineEquiv I w ha q)
  have hcompat : e_chart.toRingHom.comp (I.blowupToBase.stalkMap w').hom =
      (algebraMap B (Localization.AtPrime q.asIdeal)).comp (algebraMap A B) :=
    blowupStalkChartAffineEquiv_comp_stalkMap I ha q hψq
  have hsat : ((ι.ker.stalkIdeal w).map (algebraMap A (Localization.Away a))).comap
      (algebraMap B (Localization.Away a)) = Ideal.span {f_B} := by
    rw [hf]
    exact saturated_affineBlowup_eq_span' (I.stalkIdeal w) f_B hf_eq ha_prime hf_not
  have hmap_st : ((I.blowupMap ι).ker.stalkIdeal w').map e_chart.toRingHom =
      Ideal.span {algebraMap B (Localization.AtPrime q.asIdeal) f_B} :=
    ideal_map_trans_eq_span
      (I.blowup.presheaf.stalkCongr (Inseparable.of_eq hψq.symm)).commRingCatIsoToRingEquiv
      (blowupStalkChartAffineEquiv I w ha q)
      (stalkIdeal_map_stalkCongr (I.blowupMap ι).ker hψq)
      ((stalkIdeal_strictTransform_affineBlowup_eq ι I w ha q).trans
        (ideal_map_eq_span_of_eq (algebraMap B (Localization.AtPrime q.asIdeal)) hsat))
  exact chart_data_assemble (I := I.stalkIdeal w) hf'0 q.asIdeal hq_max hq_over haq e_chart
    hcompat hmap_st hf' hf_eq (Scheme.IdealSheafData.stalkIdeal_comap I I.blowupToBase w')
    (Ideal.map_algebraMap_affineBlowup (S := Localization.Away a) ha)

/-- Transport chart extraction data across an equality `I.stalkIdeal w = J`, keeping `φ` and `a`
completely intact. -/
private theorem chart_data_transport {W : Scheme.{u}} [IsNoetherian W] {X : Scheme.{u}}
    {ι : X ⟶ W} [IsClosedImmersion ι] (I : W.IdealSheafData)
    {w' : I.blowup} (hw'_cl : IsClosed ({w'} : Set I.blowup))
    [IsDomain (I.blowup.presheaf.stalk w')]
    {J : Ideal (W.presheaf.stalk (I.blowupToBase w'))}
    (hI_eq : I.stalkIdeal (I.blowupToBase w') = J)
    {a : W.presheaf.stalk (I.blowupToBase w')} (ha_J : a ∈ J)
    (q : PrimeSpectrum ((I.stalkIdeal (I.blowupToBase w')).affineBlowup a (Localization.Away a)))
    (hψq : (affineBlowupι (Localization.Away a) (hI_eq.symm ▸ ha_J) ≫
      blowupStalkChart I (I.blowupToBase w')) q = w')
    {m : ℕ} {f : W.presheaf.stalk (I.blowupToBase w')}
    (hf : ι.ker.stalkIdeal (I.blowupToBase w') = Ideal.span {f})
    {f' : I.blowup.presheaf.stalk w'} (hf'0 : f' ≠ 0)
    (hf' : (I.blowupMap ι).ker.stalkIdeal w' = Ideal.span {f'})
    (f_B : J.affineBlowup a (Localization.Away a))
    (hf_eq : algebraMap (W.presheaf.stalk (I.blowupToBase w'))
        (J.affineBlowup a (Localization.Away a)) f =
      algebraMap (W.presheaf.stalk (I.blowupToBase w'))
        (J.affineBlowup a (Localization.Away a)) a ^ m * f_B)
    (ha_prime : Prime (algebraMap (W.presheaf.stalk (I.blowupToBase w'))
      (J.affineBlowup a (Localization.Away a)) a))
    (hf_not : f_B ∉ Ideal.span (Set.singleton (algebraMap (W.presheaf.stalk (I.blowupToBase w'))
      (J.affineBlowup a (Localization.Away a)) a))) :
    ChartDataProp (B := J.affineBlowup a (Localization.Away a))
      a f m f' (I.blowupToBase.stalkMap w').hom ((I.comap I.blowupToBase).stalkIdeal w') := by
  obtain ⟨f_B₁, hf_eq₁, ha_prime₁, hf_not₁⟩ :=
    transport_strictTransform_data hI_eq ⟨f_B, hf_eq, ha_prime, hf_not⟩
  exact transport_chart_conclusion hI_eq
    (chart_data_self I hw'_cl (hI_eq.symm ▸ ha_J) q hψq hf hf'0 hf' f_B₁ hf_eq₁ ha_prime₁ hf_not₁)

/-- **Point-blowup stalk chart extraction**: if `I.stalkIdeal w = maximalIdeal (𝒪_{W, w})` at a
3-dimensional stalk `w = I.blowupToBase w'` with `w'` closed in `I.blowup`, then `𝒪_{I.blowup, w'}`
is isomorphic to `Localization.AtPrime P` on an affine blowup chart `A[𝔪 / a]` (`a ∈ 𝔪 \ 𝔪²`)
with `φ = (I.blowupToBase.stalkMap w').hom`, `φ f = u * φ a ^ m * f'`, and exceptional ideal
`(φ a)`. -/
theorem exists_pointStep_chart_data {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (I : W.IdealSheafData) [IsRegular I.subscheme]
    (hI : I.comap ι ≠ ⊥) {w' : I.blowup} (hw'_cl : IsClosed ({w'} : Set I.blowup))
    (hI_w : I.stalkIdeal (I.blowupToBase w') =
      IsLocalRing.maximalIdeal (W.presheaf.stalk (I.blowupToBase w')))
    (hdim_w : ringKrullDim (W.presheaf.stalk (I.blowupToBase w')) = 3)
    {m : ℕ} (hm : multAt H (I.blowupToBase w') = m)
    {f : W.presheaf.stalk (I.blowupToBase w')}
    (hf : ι.ker.stalkIdeal (I.blowupToBase w') = Ideal.span {f})
    {f' : I.blowup.presheaf.stalk w'}
    (hf' : (I.blowupMap ι).ker.stalkIdeal w' = Ideal.span {f'}) :
    let A := W.presheaf.stalk (I.blowupToBase w')
    ∃ (a : A), a ∈ IsLocalRing.maximalIdeal A ∧ a ∉ IsLocalRing.maximalIdeal A ^ 2 ∧
      let B := (IsLocalRing.maximalIdeal A).affineBlowup a (Localization.Away a)
      ∃ (P : Ideal B) (_ : P.IsPrime), P.IsMaximal ∧
        P.comap (algebraMap A B) = IsLocalRing.maximalIdeal A ∧
        algebraMap A B a ∈ P ∧
        ∃ (e : Localization.AtPrime P ≃+* I.blowup.presheaf.stalk w')
          (u : I.blowup.presheaf.stalk w'),
          let φ : A →+* I.blowup.presheaf.stalk w' :=
            e.toRingHom.comp ((algebraMap B (Localization.AtPrime P)).comp (algebraMap A B))
          IsUnit u ∧
          φ = (I.blowupToBase.stalkMap w').hom ∧
          φ f = u * φ a ^ m * f' ∧
          (I.comap I.blowupToBase).stalkIdeal w' = Ideal.span {φ a} := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ := H.isClosedImmersion
  have _ := H.isIntegralX
  let w := I.blowupToBase w'
  let A := W.presheaf.stalk w
  have _ : IsRegularLocalRing A := H.isRegularW.isRegularLocalRing_stalk w
  have _ : IsRegularLocalRing (I.blowup.presheaf.stalk w') :=
    (H.strictTransform I hI).isRegularW.isRegularLocalRing_stalk w'
  have hf0 : f ≠ 0 := fun h0 ↦ H.ker_stalkIdeal_ne_bot w (by rw [hf, h0, Ideal.span_singleton_zero])
  have hf'0 : f' ≠ 0 := fun h0 ↦
    (H.strictTransform I hI).ker_stalkIdeal_ne_bot w' (by rw [hf', h0, Ideal.span_singleton_zero])
  have hord : ordMax f = m := by rw [← multAt_eq_ordMax H w hf, hm]
  have hsf3 : (maximalIdeal A).spanFinrank = 3 := by
    have h := (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)).trans hdim_w
    exact_mod_cast h
  obtain ⟨s₀, hs₀_card, hs₀_span⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (maximalIdeal A).fg_of_isNoetherianRing
  rw [hsf3] at hs₀_card
  let eFin : Fin 3 ≃ s₀ := (Fintype.equivFinOfCardEq (by simpa using hs₀_card)).symm
  let x : Fin 3 → A := fun j ↦ (eFin j).1
  have hx_span : Ideal.span (Set.range x) = maximalIdeal A := by
    have hrng : Set.range x = (s₀ : Set A) := by
      ext t; simp only [Set.mem_range, Finset.mem_coe, x]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (eFin j).2, fun ht ↦ ⟨eFin.symm ⟨t, ht⟩, by simp⟩⟩
    rw [hrng]; exact hs₀_span
  have hspan3 : Ideal.span ({x 0, x 1, x 2} : Set A) = maximalIdeal A := by
    rw [← hx_span]; congr 1; ext t; simp [Fin.exists_fin_succ]; tauto
  have hx_I : Ideal.span (Set.range x) = I.stalkIdeal w := hx_span.trans hI_w.symm
  obtain ⟨u₀, hu₀, -⟩ := exists_blowupStalkChart_eq_of_blowupToBase_eq I w rfl
  obtain ⟨k, q, hqk⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_opensRange_affineBlowupι (I := I.stalkIdeal w) hx_I).ge
      (show u₀ ∈ (⊤ : (Proj (grade (I.stalkIdeal w))).Opens) from trivial))
  let a : A := x k
  have ha_max : a ∈ maximalIdeal A := hx_span ▸ Ideal.subset_span (Set.mem_range_self k)
  have ha_not2 : a ∉ maximalIdeal A ^ 2 := by
    intro ha2
    have h0 := (initialForm_eq_zero_iff hdim_w hspan3 1 (by rwa [pow_one])).mpr ha2
    have hX := initialForm_eq_of_sub_eval_mem hdim_w hspan3 (by rwa [pow_one])
      (P := MvPolynomial.X k) (MvPolynomial.isHomogeneous_X _ k) (by fin_cases k <;> simp [a])
    have hX0 : (MvPolynomial.X k : MvPolynomial (Fin 3) (ResidueField A)) = 0 := by
      simpa [MvPolynomial.map_X] using hX.symm.trans h0
    have hc := congrArg (fun p : MvPolynomial (Fin 3) (ResidueField A) ↦
      p.coeff (Finsupp.single k 1)) hX0
    simp [MvPolynomial.coeff_X] at hc
  have hf_B_ex : ∃ f_B : (maximalIdeal A).affineBlowup a (Localization.Away a),
      algebraMap A _ f = algebraMap A _ a ^ m * f_B ∧
      f_B ∉ Ideal.span {algebraMap A _ a} := by
    fin_cases k
    · have hres := strictTransform_pointBlowup_notMem_span' hdim_w hspan3 0 hf0
      rw [hord] at hres; exact hres
    · have hres := strictTransform_pointBlowup_notMem_span' hdim_w hspan3 1 hf0
      rw [hord] at hres; exact hres
    · have hres := strictTransform_pointBlowup_notMem_span' hdim_w hspan3 2 hf0
      rw [hord] at hres; exact hres
  obtain ⟨f_B, hf_eq, hf_not⟩ := hf_B_ex
  have hJ_sys : maximalIdeal A = Ideal.span (x '' {j : Fin 3 | (j : ℕ) < 3}) := by
    rw [← hx_span]; congr 1; ext t; simp
  have hsp_prime : (Ideal.span (Set.singleton (algebraMap A
      ((maximalIdeal A).affineBlowup a (Localization.Away a)) a))).IsPrime := by
    let a' : A := x (Fin.castLE le_rfl k)
    have ha'_max : a' ∈ maximalIdeal A := ha_max
    change (Ideal.span (Set.singleton (algebraMap A
      ((maximalIdeal A).affineBlowup a' (Localization.Away a')) a'))).IsPrime
    let B := (maximalIdeal A).affineBlowup a' (Localization.Away a')
    let _ : Algebra (A ⧸ maximalIdeal A) (B ⧸ Ideal.span {algebraMap A B a'}) :=
      IsRegularLocalRing.affineBlowupQuotientAlgebra ha'_max
    let eQuot := IsRegularLocalRing.mvPolynomialAlgEquivAffineBlowupQuotient
      (d := 3) (r := 3) le_rfl hx_span hsf3 hJ_sys k
    have _ : IsDomain (B ⧸ Ideal.span {algebraMap A B a'}) := eQuot.symm.injective.isDomain
    exact (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  have ha_prime : Prime (algebraMap A
      ((maximalIdeal A).affineBlowup a (Localization.Away a)) a) := by
    refine (Ideal.span_singleton_prime ?_).mp hsp_prime
    intro h0
    have h1 : algebraMap A (Localization.Away a) a = 0 := congrArg Subtype.val h0
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a
    rw [h1, isUnit_zero_iff] at hu
    have _ : Subsingleton (Localization.Away a) := subsingleton_of_zero_eq_one hu
    have _ : Subsingleton ((maximalIdeal A).affineBlowup a (Localization.Away a)) :=
      Function.Injective.subsingleton Subtype.val_injective
    exact hsp_prime.ne_top (Subsingleton.elim _ _)
  have hψq : (affineBlowupι (Localization.Away a) (hI_w.symm ▸ ha_max) ≫
      blowupStalkChart I w) q = w' := by
    change blowupStalkChart I w ((affineBlowupι (Localization.Away a) (hI_w.symm ▸ ha_max)) q) = w'
    rw [hqk, hu₀]
  exact ⟨a, ha_max, ha_not2,
    chart_data_transport I hw'_cl hI_w ha_max q hψq hf hf'0 hf' f_B hf_eq ha_prime hf_not⟩

/-- Transport `strictTransform_curveBlowup_notMem_span'` across `hp : p = Ideal.span {u, z}`
without unfolding `affineBlowup`. -/
private theorem strictTransform_curveBlowup_eq_ideal {A : Type u} [CommRing A]
    [IsRegularLocalRing A] (hdim : ringKrullDim A = 3) {u v z : A}
    (hspan : Ideal.span {u, v, z} = maximalIdeal A) {p : Ideal A}
    (hp : p = Ideal.span ({u, z} : Set A)) {f : A} (hf0 : f ≠ 0) (hf_p : f ∈ p ^ ordMax f) :
    let B := p.affineBlowup u (Localization.Away u)
    ∃ f_B : B,
      algebraMap A B f = algebraMap A B u ^ ordMax f * f_B ∧
      f_B ∉ Ideal.span {algebraMap A B u} := by
  subst hp
  exact strictTransform_curveBlowup_notMem_span' hdim hspan hf0 hf_p

/-- **Curve-blowup stalk chart extraction**: if `I.stalkIdeal w = p` is a regular height-2 prime
(`dim (𝒪_{W, w} / p) = 1`) at a 3-dimensional stalk `w = I.blowupToBase w'` with `w'` closed in
`I.blowup` and `f ∈ p ^ m`, then `𝒪_{I.blowup, w'}` is isomorphic to `Localization.AtPrime P` on
an affine blowup chart `A[p / a]` (`a ∈ p \ 𝔪²`) with `φ = (I.blowupToBase.stalkMap w').hom`,
`φ f = u * φ a ^ m * f'`, and exceptional ideal `(φ a)`. -/
theorem exists_curveStep_chart_data {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (I : W.IdealSheafData) [IsRegular I.subscheme]
    (hI : I.comap ι ≠ ⊥) {w' : I.blowup} (hw'_cl : IsClosed ({w'} : Set I.blowup))
    {p : Ideal (W.presheaf.stalk (I.blowupToBase w'))}
    (hI_w : I.stalkIdeal (I.blowupToBase w') = p)
    (hdim_w : ringKrullDim (W.presheaf.stalk (I.blowupToBase w')) = 3)
    (hdim_p : ringKrullDim (W.presheaf.stalk (I.blowupToBase w') ⧸ p) = 1)
    {m : ℕ} (hm : multAt H (I.blowupToBase w') = m)
    {f : W.presheaf.stalk (I.blowupToBase w')}
    (hf : ι.ker.stalkIdeal (I.blowupToBase w') = Ideal.span {f})
    (hf_p : f ∈ p ^ m)
    {f' : I.blowup.presheaf.stalk w'}
    (hf' : (I.blowupMap ι).ker.stalkIdeal w' = Ideal.span {f'}) :
    let A := W.presheaf.stalk (I.blowupToBase w')
    ∃ (a : A), a ∈ p ∧ a ∉ IsLocalRing.maximalIdeal A ^ 2 ∧
      let B := p.affineBlowup a (Localization.Away a)
      ∃ (P : Ideal B) (_ : P.IsPrime), P.IsMaximal ∧
        P.comap (algebraMap A B) = IsLocalRing.maximalIdeal A ∧
        algebraMap A B a ∈ P ∧
        ∃ (e : Localization.AtPrime P ≃+* I.blowup.presheaf.stalk w')
          (u : I.blowup.presheaf.stalk w'),
          let φ : A →+* I.blowup.presheaf.stalk w' :=
            e.toRingHom.comp ((algebraMap B (Localization.AtPrime P)).comp (algebraMap A B))
          IsUnit u ∧
          φ = (I.blowupToBase.stalkMap w').hom ∧
          φ f = u * φ a ^ m * f' ∧
          (I.comap I.blowupToBase).stalkIdeal w' = Ideal.span {φ a} := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ := H.isClosedImmersion
  have _ := H.isIntegralX
  let w := I.blowupToBase w'
  let A := W.presheaf.stalk w
  have _ : IsRegularLocalRing A := H.isRegularW.isRegularLocalRing_stalk w
  have _ : IsRegularLocalRing (I.blowup.presheaf.stalk w') :=
    (H.strictTransform I hI).isRegularW.isRegularLocalRing_stalk w'
  have hf0 : f ≠ 0 := fun h0 ↦ H.ker_stalkIdeal_ne_bot w (by rw [hf, h0, Ideal.span_singleton_zero])
  have hf'0 : f' ≠ 0 := fun h0 ↦
    (H.strictTransform I hI).ker_stalkIdeal_ne_bot w' (by rw [hf', h0, Ideal.span_singleton_zero])
  have hord : ordMax f = m := by rw [← multAt_eq_ordMax H w hf, hm]
  have hp_ne_top : p ≠ ⊤ := fun htop ↦ by
    have _ : Subsingleton (A ⧸ p) := Ideal.Quotient.subsingleton_iff.mpr htop
    have hbot : ringKrullDim (A ⧸ p) = ⊥ := ringKrullDim_eq_bot_of_subsingleton
    rw [hbot] at hdim_p; exact absurd hdim_p (by decide)
  have hw_supp : w ∈ (I.support : Set W) :=
    (mem_support_iff_stalkIdeal_ne_top I w).mpr (hI_w.symm ▸ hp_ne_top)
  have _ : IsRegularLocalRing (A ⧸ p) :=
    hI_w ▸ (isRegular_subscheme_iff_forall_stalk_quotient I).mp ‹IsRegular I.subscheme› w hw_supp
  obtain ⟨d, r, x, hr, hx_span, hx_rank, hJ⟩ := Ideal.exists_regularSystem_of_quotient p
  have hd3 : d = 3 := by
    have h1 : (d : WithBot ℕ∞) = 3 := by
      rw [← hx_rank, _root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := A), hdim_w]
    exact_mod_cast h1
  subst hd3
  have hr2 : r = 2 := by
    have h1 := IsRegularLocalRing.ringKrullDim_quotient_of_regularSystem hr hx_span hx_rank hJ
    rw [hdim_p] at h1
    have h2 : 1 = 3 - r := by exact_mod_cast h1
    omega
  subst hr2
  let s : Fin 2 → A := fun j ↦ x (Fin.castLE hr j)
  have hs_span_p : Ideal.span (Set.range s) = p := by
    rw [hJ]; congr 1; ext t
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, s]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨Fin.castLE hr j, j.2, hj⟩, fun ⟨j, hj, htj⟩ ↦ ⟨⟨j.1, hj⟩, htj⟩⟩
  have hs_span_I : Ideal.span (Set.range s) = I.stalkIdeal w := hs_span_p.trans hI_w.symm
  have hspan3 : Ideal.span ({x 0, x 1, x 2} : Set A) = maximalIdeal A := by
    rw [← hx_span]; congr 1; ext t; simp [Fin.exists_fin_succ]; tauto
  have hp_pair : p = Ideal.span ({x 0, x 1} : Set A) := by
    rw [← hs_span_p]; congr 1; ext t; simp [s, Fin.exists_fin_two]; tauto
  obtain ⟨u₀, hu₀, -⟩ := exists_blowupStalkChart_eq_of_blowupToBase_eq I w rfl
  obtain ⟨k, q, hqk⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_opensRange_affineBlowupι (I := I.stalkIdeal w) hs_span_I).ge
      (show u₀ ∈ (⊤ : (Proj (grade (I.stalkIdeal w))).Opens) from trivial))
  let a : A := s k
  have ha_p : a ∈ p := hs_span_p ▸ Ideal.subset_span (Set.mem_range_self k)
  have ha_not2 : a ∉ maximalIdeal A ^ 2 := by
    intro ha2
    have h0 := (initialForm_eq_zero_iff hdim_w hspan3 1
      (by rw [pow_one]; exact IsLocalRing.le_maximalIdeal hp_ne_top ha_p)).mpr ha2
    have hX := initialForm_eq_of_sub_eval_mem hdim_w hspan3
      (by rw [pow_one]; exact IsLocalRing.le_maximalIdeal hp_ne_top ha_p)
      (P := MvPolynomial.X (Fin.castLE hr k)) (MvPolynomial.isHomogeneous_X _ _)
      (by fin_cases k <;> simp [a, s])
    have hX0 : (MvPolynomial.X (Fin.castLE hr k) : MvPolynomial (Fin 3) (ResidueField A)) = 0 := by
      simpa [MvPolynomial.map_X] using hX.symm.trans h0
    have hc := congrArg (fun q' : MvPolynomial (Fin 3) (ResidueField A) ↦
      q'.coeff (Finsupp.single (Fin.castLE hr k) 1)) hX0
    simp [MvPolynomial.coeff_X] at hc
  have hsp_prime : (Ideal.span
      {algebraMap A (p.affineBlowup a (Localization.Away a)) a}).IsPrime := by
    let B := p.affineBlowup a (Localization.Away a)
    let _ : Algebra (A ⧸ p) (B ⧸ Ideal.span {algebraMap A B a}) :=
      IsRegularLocalRing.affineBlowupQuotientAlgebra ha_p
    let eQuot := IsRegularLocalRing.mvPolynomialAlgEquivAffineBlowupQuotient hr hx_span hx_rank hJ k
    have _ : IsDomain (B ⧸ Ideal.span {algebraMap A B a}) := eQuot.symm.injective.isDomain
    exact (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  have ha_prime : Prime (algebraMap A (p.affineBlowup a (Localization.Away a)) a) := by
    refine (Ideal.span_singleton_prime ?_).mp hsp_prime
    intro h0
    have h1 : algebraMap A (Localization.Away a) a = 0 := congrArg Subtype.val h0
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a
    rw [h1, isUnit_zero_iff] at hu
    have _ : Subsingleton (Localization.Away a) := subsingleton_of_zero_eq_one hu
    have _ : Subsingleton (p.affineBlowup a (Localization.Away a)) :=
      Function.Injective.subsingleton Subtype.val_injective
    exact hsp_prime.ne_top (Subsingleton.elim _ _)
  have hψq : (affineBlowupι (Localization.Away a) (hI_w.symm ▸ ha_p) ≫
      blowupStalkChart I w) q = w' := by
    change blowupStalkChart I w ((affineBlowupι (Localization.Away a) (hI_w.symm ▸ ha_p)) q) = w'
    rw [hqk, hu₀]
  have hf_B_ex : ∃ f_B : p.affineBlowup a (Localization.Away a),
      algebraMap A _ f = algebraMap A _ a ^ m * f_B ∧
      f_B ∉ Ideal.span {algebraMap A _ a} := by
    have hf_p' : f ∈ p ^ ordMax f := hord.symm ▸ hf_p
    fin_cases k
    · have hspan_perm : Ideal.span ({x 0, x 2, x 1} : Set A) = maximalIdeal A := by
        rw [← hspan3]; congr 1; ext t; simp; tauto
      have hres := strictTransform_curveBlowup_eq_ideal hdim_w hspan_perm hp_pair hf0 hf_p'
      rw [hord] at hres
      exact hres
    · have hspan_perm : Ideal.span ({x 1, x 2, x 0} : Set A) = maximalIdeal A := by
        rw [← hspan3]; congr 1; ext t; simp; tauto
      have hp_pair' : p = Ideal.span ({x 1, x 0} : Set A) := by
        rw [hp_pair, Set.pair_comm]
      have hres := strictTransform_curveBlowup_eq_ideal hdim_w hspan_perm hp_pair' hf0 hf_p'
      rw [hord] at hres
      exact hres
  obtain ⟨f_B, hf_eq, hf_not⟩ := hf_B_ex
  exact ⟨a, ha_p, ha_not2,
    chart_data_transport I hw'_cl hI_w ha_p q hψq hf hf'0 hf' f_B hf_eq ha_prime hf_not⟩

end StalkChartExtraction

/-! ### Section 2: Local Hypersurface Bridge Helpers -/

section LocalHypersurfaceBridge

/-- Given a prime `p` of `𝒪_{W, w}`, the point `η := W.fromSpecStalk w ⟨p, _⟩` generalizes `w`
and satisfies `(maximalIdeal 𝒪_{W, η}).comap (stalkSpecializes hsp).hom = p`. -/
private theorem fromSpecStalk_specializes_and_comap {W : Scheme.{u}} (w : W)
    (p : Ideal (W.presheaf.stalk w)) [p.IsPrime] :
    let η : W := W.fromSpecStalk w ⟨p, inferInstance⟩
    ∃ hsp : η ⤳ w,
      (maximalIdeal (W.presheaf.stalk η)).comap (W.presheaf.stalkSpecializes hsp).hom = p := by
  intro η
  have hsp_spec : (⟨p, inferInstance⟩ : Spec (W.presheaf.stalk w)) ⤳
      closedPoint (W.presheaf.stalk w) :=
    IsLocalRing.specializes_closedPoint _
  have hsp : η ⤳ w := by
    have h1 := hsp_spec.map (W.fromSpecStalk w).continuous
    rwa [Scheme.fromSpecStalk_closedPoint] at h1
  refine ⟨hsp, ?_⟩
  obtain ⟨U, hU, hwU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top w)
  have hηU : η ∈ U := hsp.mem_open U.isOpen hwU
  let _ := W.presheaf.algebra_section_stalk ⟨w, hwU⟩
  have _ : IsLocalization.AtPrime (W.presheaf.stalk w) (hU.primeIdealOf ⟨w, hwU⟩).asIdeal :=
    hU.isLocalization_stalk ⟨w, hwU⟩
  have hη_prime : (hU.primeIdealOf ⟨η, hηU⟩).asIdeal = p.comap (W.presheaf.germ U w hwU).hom := by
    have hfac : W.fromSpecStalk w = Spec.map (W.presheaf.germ U w hwU) ≫ hU.fromSpec :=
      (hU.fromSpecStalk_eq_fromSpecStalk hwU).symm
    have hη_eq : hU.fromSpec (Spec.map (W.presheaf.germ U w hwU) ⟨p, inferInstance⟩) =
        hU.fromSpec (hU.primeIdealOf ⟨η, hηU⟩) := by
      rw [hU.fromSpec_primeIdealOf ⟨η, hηU⟩]
      exact (congrArg (fun f : Spec (W.presheaf.stalk w) ⟶ W ↦ f ⟨p, inferInstance⟩) hfac).symm
    exact (congrArg PrimeSpectrum.asIdeal (hU.fromSpec.isOpenEmbedding.injective hη_eq)).symm
  have hcomap_eq :
      ((maximalIdeal (W.presheaf.stalk η)).comap (W.presheaf.stalkSpecializes hsp).hom).comap
        (W.presheaf.germ U w hwU).hom = p.comap (W.presheaf.germ U w hwU).hom := by
    rw [TauCeti.AlgebraicGeometry.Scheme.comap_germ_comap_stalkSpecializes_maximalIdeal hU hwU hsp,
      hη_prime]
  rw [← IsLocalization.map_under (hU.primeIdealOf ⟨w, hwU⟩).asIdeal.primeCompl (W.presheaf.stalk w)
    ((maximalIdeal (W.presheaf.stalk η)).comap (W.presheaf.stalkSpecializes hsp).hom),
    ← IsLocalization.map_under (hU.primeIdealOf ⟨w, hwU⟩).asIdeal.primeCompl (W.presheaf.stalk w) p]
  exact congrArg (Ideal.map (W.presheaf.germ U w hwU).hom) hcomap_eq

/-- Transport `IsLocalization.AtPrime` across an equality of prime ideals. -/
private theorem isLocalization_atPrime_of_eq {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {p q : Ideal R} [p.IsPrime] [q.IsPrime] (h : q = p)
    (hloc : IsLocalization.AtPrime S q) : IsLocalization.AtPrime S p := by
  subst h; exact hloc

/-- On a closed immersion `ι : X ⟶ W`, specialization `η ⤳ w` maps `ι.ker.stalkIdeal w = (f)` to
`ι.ker.stalkIdeal η = (stalkSpecializes hsp f)`. -/
private theorem stalkIdeal_of_specializes_span {W X : Scheme.{u}} {ι : X ⟶ W}
    {η w : W} (hsp : η ⤳ w) {f : W.presheaf.stalk w}
    (hf : ι.ker.stalkIdeal w = Ideal.span {f}) :
    ι.ker.stalkIdeal η = Ideal.span {(W.presheaf.stalkSpecializes hsp).hom f} := by
  obtain ⟨U, hU, hwU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top w)
  have hηU : η ∈ U := hsp.mem_open U.isOpen hwU
  rw [ι.ker.stalkIdeal_eq_map_germ ⟨U, hU⟩ η hηU]
  have hcomp : (W.presheaf.germ U η hηU).hom =
      (W.presheaf.stalkSpecializes hsp).hom.comp (W.presheaf.germ U w hwU).hom := by
    ext t
    exact (ConcreteCategory.congr_hom (W.presheaf.germ_stalkSpecializes hwU hsp) t).symm
  rw [hcomp, ← Ideal.map_map, ← ι.ker.stalkIdeal_eq_map_germ ⟨U, hU⟩ w hwU, hf,
    Ideal.map_span, Set.image_singleton]

/-- Transporting the maximal ideal of a local ring along a ring equivalence yields the maximal
ideal of the target. -/
private theorem map_maximalIdeal_ringEquiv {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (e : R ≃+* S) :
    (maximalIdeal R).map e.toRingHom = maximalIdeal S :=
  IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective

/-- **No height-2 equimultiple curves in a 0-dimensional equimultiple locus**: if every point of
`equimultipleLocus H m` is closed in `W`, then at any point `w : W` with `ι.ker.stalkIdeal w = (f)`
and any prime `p` of `𝒪_{W, w}` with `dim (𝒪_{W, w} / p) = 1`, `f ∉ (p · (𝒪_{W, w})_p)^m`. -/
theorem no_heightTwo_equimultiple_of_zeroDim {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) {m : ℕ}
    (hzero : ∀ η ∈ equimultipleLocus H m, IsClosed ({η} : Set W))
    {w : W} {f : W.presheaf.stalk w} (hf : ι.ker.stalkIdeal w = Ideal.span {f})
    (p : Ideal (W.presheaf.stalk w)) [p.IsPrime]
    (hp_dim : ringKrullDim (W.presheaf.stalk w ⧸ p) = 1) :
    algebraMap (W.presheaf.stalk w) (Localization.AtPrime p) f ∉
      (p.map (algebraMap (W.presheaf.stalk w) (Localization.AtPrime p))) ^ m := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  let A := W.presheaf.stalk w
  let η : W := W.fromSpecStalk w ⟨p, inferInstance⟩
  obtain ⟨hsp, hcomap⟩ := fromSpecStalk_specializes_and_comap w p
  have hp_ne_max : p ≠ maximalIdeal A := fun heq ↦ by
    have _ : p.IsMaximal := heq ▸ IsLocalRing.maximalIdeal.isMaximal A
    let _ : Field (A ⧸ p) := Ideal.Quotient.field p
    have h0 : ringKrullDim (A ⧸ p) = 0 := ringKrullDim_eq_zero_of_field (A ⧸ p)
    rw [h0] at hp_dim; exact absurd hp_dim (by decide)
  have hη_ne_w : η ≠ w := fun heq ↦ hp_ne_max (by
    have h1 := TauCeti.AlgebraicGeometry.Scheme.comap_stalkSpecializes_maximalIdeal_eq_iff hsp
    exact hcomap.symm.trans (h1.mpr heq))
  have hη_not_cl : ¬ IsClosed ({η} : Set W) := fun hcl ↦ hη_ne_w (by
    have hw_mem : w ∈ closure ({η} : Set W) := specializes_iff_mem_closure.mp hsp
    rw [hcl.closure_eq, Set.mem_singleton_iff] at hw_mem
    exact hw_mem.symm)
  have hη_not_eq : η ∉ equimultipleLocus H m := fun hmem ↦ hη_not_cl (hzero η hmem)
  have hmult_lt : multAt H η < m := by
    rw [mem_equimultipleLocus_iff] at hη_not_eq; omega
  let _ : Algebra A (W.presheaf.stalk η) := (W.presheaf.stalkSpecializes hsp).hom.toAlgebra
  have hloc_η : IsLocalization.AtPrime (W.presheaf.stalk η) p :=
    isLocalization_atPrime_of_eq hcomap
      (TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes hsp)
  let eLoc : Localization.AtPrime p ≃ₐ[A] W.presheaf.stalk η :=
    IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) (W.presheaf.stalk η)
  have hf_span_η : ι.ker.stalkIdeal η = Ideal.span {(W.presheaf.stalkSpecializes hsp).hom f} :=
    stalkIdeal_of_specializes_span hsp hf
  have hfη0 : (W.presheaf.stalkSpecializes hsp).hom f ≠ 0 := fun h0 ↦
    H.ker_stalkIdeal_ne_bot η (by rw [hf_span_η, h0, Ideal.span_singleton_zero])
  intro hmem_loc
  have hmem_η : (W.presheaf.stalkSpecializes hsp).hom f ∈
      maximalIdeal (W.presheaf.stalk η) ^ m := by
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p)] at hmem_loc
    have h1 := Ideal.mem_map_of_mem eLoc.toRingEquiv.toRingHom hmem_loc
    rw [Ideal.map_pow, map_maximalIdeal_ringEquiv eLoc.toRingEquiv] at h1
    have hcomm : eLoc (algebraMap A (Localization.AtPrime p) f) =
        (W.presheaf.stalkSpecializes hsp).hom f := eLoc.commutes f
    rwa [← hcomm]
  have hle : m ≤ multAt H η := by
    rw [multAt_eq_ordMax H η hf_span_η]
    exact (le_ordMax_iff hfη0 m).mpr hmem_η
  omega

/-- Auxiliary transport of `IsN1` along a ring equivalence. -/
private theorem isN1_of_ringEquiv' {R S : Type u} [CommRing R] [IsDomain R] [CommRing S]
    [TauCeti.Ring.IsN1 R] (e : R ≃+* S) : TauCeti.Ring.IsN1 S := by
  let _ : Algebra R S := e.toRingHom.toAlgebra
  have _ : IsLocalization (⊥ : Submonoid R) S :=
    ⟨fun ⟨x, hx⟩ ↦ by
        change IsUnit (e x); rw [Submonoid.mem_bot.mp hx, map_one]; exact isUnit_one,
     fun y ↦ ⟨(e.symm y, 1), by
        change y * e 1 = e (e.symm y); rw [map_one, mul_one, e.apply_symm_apply]⟩,
     fun {x₁ x₂} h ↦ ⟨1, by
        rw [OneMemClass.coe_one, one_mul, one_mul]; exact e.injective h⟩⟩
  exact TauCeti.Ring.isN1_of_isLocalization (⊥ : Submonoid R) S

/-- Closed subscheme of a Noetherian scheme is Noetherian. -/
private theorem isNoetherian_subscheme' {W : Scheme.{u}} [IsNoetherian W]
    (I : W.IdealSheafData) : IsNoetherian I.subscheme := by
  have _ : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  have _ : CompactSpace I.subscheme :=
    ⟨I.subschemeι.isClosedEmbedding.isCompact_iff.mpr (by
      rw [Set.image_univ]; exact I.subschemeι.isClosedEmbedding.isClosed_range.isCompact)⟩
  exact ⟨⟩

/-- Strict monotonicity of coheight along a proper specialization in a scheme of dimension `≤ 3`.
-/
private theorem coheight_lt_of_specializes_ne' {W : Scheme.{u}}
    (hdimW : topologicalKrullDim W ≤ 3) {x y : W} (hxy : x ⤳ y) (hne : x ≠ y) :
    Order.coheight x < Order.coheight y := by
  have hco_le : Order.coheight x ≤ 3 := WithBot.coe_le_coe.mp
    ((TauCeti.coheight_le_topologicalKrullDim x).trans hdimW)
  have hlt : y < x := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hxy)
    (fun hyx ↦ hne (hxy.antisymm (Scheme.le_iff_specializes.mp hyx)).eq)
  exact Order.coheight_strictAnti hlt (hco_le.trans_lt (by decide))

/-- For `η : W` with `Order.coheight η = 2` on a scheme of Krull dimension `≤ 3`, the reduced
curve `(vanishingIdeal ⟨closure {η}, _⟩).subscheme` has Krull dimension `≤ 1`. -/
private theorem topologicalKrullDim_curve_le_one' {W : Scheme.{u}}
    (hdimW : topologicalKrullDim W ≤ 3) {η : W} (hη : Order.coheight η = 2) :
    topologicalKrullDim (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({η} : Set W), isClosed_closure⟩).subscheme ≤ 1 := by
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩
  let C := I.subscheme
  let j := I.subschemeι
  have hco_le : ∀ y : W, Order.coheight y ≤ 3 := fun y ↦ WithBot.coe_le_coe.mp
    ((TauCeti.coheight_le_topologicalKrullDim y).trans hdimW)
  rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
  refine iSup_le fun c ↦ ?_
  suffices hco : Order.coheight c ≤ 1 by exact WithBot.coe_le_coe.mpr hco
  rw [Order.coheight_le_iff]
  intro l _
  by_contra hgt
  have hl_len : 2 ≤ l.length := by
    have hlt1 : (1 : ℕ∞) < (l.length : ℕ∞) := not_le.mp hgt
    have : 1 < l.length := by exact_mod_cast hlt1
    omega
  let c₀ : C := l ⟨0, by omega⟩
  let c₁ : C := l ⟨1, by omega⟩
  let c₂ : C := l ⟨2, by omega⟩
  have h01 : c₀ < c₁ := l.strictMono (show (⟨0, by omega⟩ : Fin (l.length + 1)) < ⟨1, by omega⟩ from
    Nat.zero_lt_one)
  have h12 : c₁ < c₂ := l.strictMono (show (⟨1, by omega⟩ : Fin (l.length + 1)) < ⟨2, by omega⟩ from
    Nat.lt_succ_self 1)
  have hsp21 : j c₂ ⤳ j c₁ := (Scheme.le_iff_specializes.mp h12.le).map j.continuous
  have hsp10 : j c₁ ⤳ j c₀ := (Scheme.le_iff_specializes.mp h01.le).map j.continuous
  have hne21 : j c₂ ≠ j c₁ := fun h ↦ h12.ne' (j.isClosedEmbedding.injective h)
  have hne10 : j c₁ ≠ j c₀ := fun h ↦ h01.ne' (j.isClosedEmbedding.injective h)
  have hjc₂_mem : j c₂ ∈ closure ({η} : Set W) := by
    have : j c₂ ∈ Set.range j := ⟨c₂, rfl⟩
    rwa [Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal] at this
  have hco2 : (2 : ℕ∞) ≤ Order.coheight (j c₂) :=
    hη ▸ Order.coheight_anti (Scheme.le_iff_specializes.mpr
      (specializes_iff_mem_closure.mpr hjc₂_mem))
  have hco1 : (3 : ℕ∞) ≤ Order.coheight (j c₁) :=
    Order.succ_le_of_lt (hco2.trans_lt (coheight_lt_of_specializes_ne' hdimW hsp21 hne21))
  have hco0 : (4 : ℕ∞) ≤ Order.coheight (j c₀) :=
    Order.succ_le_of_lt (hco1.trans_lt (coheight_lt_of_specializes_ne' hdimW hsp10 hne10))
  exact absurd (hco0.trans (hco_le (j c₀))) (by decide)

/-- **N-1 property for height-2 prime quotients on proper models over a complete local base**: if
`π : W ⟶ Spec (.of S)` is proper (`S` complete Noetherian local), `W` is Noetherian regular of
Krull dimension `≤ 3`, `w : W` has 3D stalk, and `p` is a prime of `𝒪_{W, w}` with
`dim (𝒪_{W, w} / p) = 1`, then `𝒪_{W, w} / p` is N-1. -/
theorem isN1_quotient_prime_of_isProper_specComplete {W : Scheme.{u}} [IsNoetherian W]
    [IsRegular W] (hdimW : topologicalKrullDim W ≤ 3)
    {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    [IsAdicComplete (IsLocalRing.maximalIdeal S) S]
    (π : W ⟶ Spec (.of S)) [IsProper π]
    {w : W} (hdim_w : ringKrullDim (W.presheaf.stalk w) = 3)
    (p : Ideal (W.presheaf.stalk w)) [p.IsPrime]
    (hp_dim : ringKrullDim (W.presheaf.stalk w ⧸ p) = 1) :
    TauCeti.Ring.IsN1 (W.presheaf.stalk w ⧸ p) := by
  let A := W.presheaf.stalk w
  have _ : IsRegularLocalRing A := ‹IsRegular W›.isRegularLocalRing_stalk w
  let η : W := W.fromSpecStalk w ⟨p, inferInstance⟩
  obtain ⟨hsp, hcomap⟩ := fromSpecStalk_specializes_and_comap w p
  let _ : Algebra A (W.presheaf.stalk η) := (W.presheaf.stalkSpecializes hsp).hom.toAlgebra
  have hloc_η : IsLocalization.AtPrime (W.presheaf.stalk η) p :=
    isLocalization_atPrime_of_eq hcomap
      (TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes hsp)
  have hcm : Module.IsCohenMacaulay A A := IsRegularLocalRing.isCohenMacaulay
  have hht_add := hcm.height_add_ringKrullDim_quotient p
  rw [hp_dim, hdim_w] at hht_add
  have hht2 : p.height = 2 := by
    cases hh : p.height with
    | top =>
      rw [hh] at hht_add
      have htop : (⊤ : WithBot ℕ∞) = 3 := by simpa using hht_add
      exact absurd htop (by decide)
    | coe n =>
      rw [hh] at hht_add
      have hcast : ((n + 1 : ℕ) : WithBot ℕ∞) = (3 : ℕ) := by simpa using hht_add
      have hn : n + 1 = 3 := by exact_mod_cast hcast
      have : n = 2 := by omega
      subst this; rfl
  have hco_η : Order.coheight η = 2 := by
    have hdim_η : ringKrullDim (W.presheaf.stalk η) = 2 := by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (W.presheaf.stalk η), hht2]; rfl
    rw [ringKrullDim_stalk_eq_coheight η] at hdim_η
    exact WithBot.coe_injective hdim_η
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩
  let C := I.subscheme
  let j := I.subschemeι
  have _ : IsNoetherian C := isNoetherian_subscheme' I
  have hdimC : topologicalKrullDim C ≤ 1 := topologicalKrullDim_curve_le_one' hdimW hco_η
  obtain ⟨c, hc⟩ : w ∈ Set.range j := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact specializes_iff_mem_closure.mp hsp
  have _ : TauCeti.Ring.IsN1 (C.presheaf.stalk c) :=
    isN1_stalk_of_isProper_specComplete hdimC (j ≫ π) c
  have hIw_eq : I.stalkIdeal w = p := by
    obtain ⟨U, hU, hwU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top w)
    rw [I.stalkIdeal_eq_map_germ ⟨U, hU⟩ w hwU,
      Scheme.IdealSheafData.map_ideal_vanishingIdeal_closure_singleton_of_specializes
        (U := ⟨U, hU⟩) hwU hsp, hcomap]
  let eC : (A ⧸ p) ≃+* C.presheaf.stalk c := by
    have h1 := stalkQuotEquiv j c
    rw [hc, Scheme.IdealSheafData.ker_subschemeι I, hIw_eq] at h1
    exact h1
  have _ : IsDomain (A ⧸ p) := (Ideal.Quotient.isDomain_iff_prime p).mpr inferInstance
  have _ : IsDomain (C.presheaf.stalk c) := eC.symm.toMulEquiv.isDomain (A ⧸ p)
  exact isN1_of_ringEquiv' eC.symm

/-- **Permissibility of a regular curve inside the maximal-multiplicity locus**: if `m` bounds
`multAt H` globally, `equimultipleLocus H m` is closed, `η` is a coheight-2 point in
`equimultipleLocus H m`, and `I := vanishingIdeal ⟨closure {η}, _⟩` has regular subscheme, then
`I.comap ι ≠ ⊥`, `multAt H w = m` along `I.support`, `I` is permissible, and at every 3D stalk
`w ∈ I.support` the stalk ideal `I.stalkIdeal w` is a regular height-2 prime with 1D quotient. -/
theorem permissible_regularCurve_of_maxMult {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) {m : ℕ}
    (hmax : ∀ w : W, multAt H w ≤ m)
    (hclosed : IsClosed (equimultipleLocus H m))
    {η : W} (hη : Order.coheight η = 2) (hη_mem : η ∈ equimultipleLocus H m)
    [IsRegular (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({η} : Set W), isClosed_closure⟩).subscheme] :
    let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩
    I.comap ι ≠ ⊥ ∧
    (∀ w ∈ (I.support : Set W), multAt H w = m) ∧
    (∀ w ∈ (I.support : Set W), ι.ker.stalkIdeal w ≤ I.stalkIdeal w ^ multAt H w) ∧
    (∀ w ∈ (I.support : Set W), ringKrullDim (W.presheaf.stalk w) = 3 →
      (I.stalkIdeal w).IsPrime ∧
      IsRegularLocalRing (W.presheaf.stalk w ⧸ I.stalkIdeal w) ∧
      ringKrullDim (W.presheaf.stalk w ⧸ I.stalkIdeal w) = 1) := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ := H.isClosedImmersion
  have _ := H.isIntegralX
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩
  have hI_ne_bot : I.comap ι ≠ ⊥ := by
    refine comap_ne_bot_of_forall_coheight_ge_two H I fun w hw ↦ ?_
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hw
    exact hη ▸ Order.coheight_anti (Scheme.le_iff_specializes.mpr
      (specializes_iff_mem_closure.mpr hw))
  have hmult_eq : ∀ w ∈ (I.support : Set W), multAt H w = m := fun w hw ↦ by
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hw
    have hw_eq : w ∈ equimultipleLocus H m :=
      (hclosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hη_mem)) hw
    exact le_antisymm (hmax w) hw_eq
  have hstalk_curve : ∀ w ∈ (I.support : Set W), w ≠ η →
      (I.stalkIdeal w).IsPrime ∧
      IsRegularLocalRing (W.presheaf.stalk w ⧸ I.stalkIdeal w) ∧
      ringKrullDim (W.presheaf.stalk w ⧸ I.stalkIdeal w) = 1 ∧
      ringKrullDim (W.presheaf.stalk w) = 3 := fun w hw hne ↦ by
    have hw_cl : w ∈ closure ({η} : Set W) := by
      rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hw
    have hsp : η ⤳ w := specializes_iff_mem_closure.mpr hw_cl
    have hIw_eq : I.stalkIdeal w =
        (maximalIdeal (W.presheaf.stalk η)).comap (W.presheaf.stalkSpecializes hsp).hom := by
      obtain ⟨U, hU, hwU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top w)
      rw [I.stalkIdeal_eq_map_germ ⟨U, hU⟩ w hwU]
      exact Scheme.IdealSheafData.map_ideal_vanishingIdeal_closure_singleton_of_specializes
        (U := ⟨U, hU⟩) hwU hsp
    have hprime : (I.stalkIdeal w).IsPrime := by
      rw [hIw_eq]; exact (maximalIdeal.isMaximal _).isPrime.comap _
    have hreg_q : IsRegularLocalRing (W.presheaf.stalk w ⧸ I.stalkIdeal w) :=
      (isRegular_subscheme_iff_forall_stalk_quotient I).mp inferInstance w hw
    let C := I.subscheme
    let j := I.subschemeι
    obtain ⟨c, hc⟩ : w ∈ Set.range j := by
      rwa [Scheme.IdealSheafData.range_subschemeι]
    let eC : (W.presheaf.stalk w ⧸ I.stalkIdeal w) ≃+* C.presheaf.stalk c := by
      have h1 := stalkQuotEquiv j c
      rw [hc, Scheme.IdealSheafData.ker_subschemeι I] at h1
      exact h1
    have hdimC : topologicalKrullDim C ≤ 1 := topologicalKrullDim_curve_le_one' H.dimW hη
    have hc_ne_gen : c ≠ genericPoint C := fun h ↦ hne (by
      rw [← hc, h, Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton])
    have hdim_q : ringKrullDim (W.presheaf.stalk w ⧸ I.stalkIdeal w) = 1 := by
      rw [ringKrullDim_eq_of_ringEquiv eC, ringKrullDim_stalk_eq_coheight]
      have hle1 : Order.coheight c ≤ 1 := WithBot.coe_le_coe.mp
        ((TauCeti.coheight_le_topologicalKrullDim c).trans hdimC)
      have hge1 : 1 ≤ Order.coheight c := by
        rw [Order.one_le_iff_pos, Order.coheight_pos]
        intro hmax_c
        have hle_gen : c ≤ genericPoint C :=
          Scheme.le_iff_specializes.mpr (genericPoint_specializes c)
        exact hc_ne_gen ((genericPoint_specializes c).antisymm
          (Scheme.le_iff_specializes.mp (hmax_c hle_gen))).eq.symm
      rw [le_antisymm hle1 hge1]; rfl
    have hdim_w : ringKrullDim (W.presheaf.stalk w) = 3 := by
      have hco_le : Order.coheight w ≤ 3 := WithBot.coe_le_coe.mp
        ((TauCeti.coheight_le_topologicalKrullDim w).trans H.dimW)
      have hlt : Order.coheight η < Order.coheight w :=
        coheight_lt_of_specializes_ne' H.dimW hsp (Ne.symm hne)
      rw [hη] at hlt
      have hco3 : Order.coheight w = 3 := le_antisymm hco_le (Order.succ_le_of_lt hlt)
      rw [ringKrullDim_stalk_eq_coheight w, hco3]; rfl
    exact ⟨hprime, hreg_q, hdim_q, hdim_w⟩
  refine ⟨hI_ne_bot, hmult_eq, ?_, fun w hw hdim_w ↦ ?_⟩
  · intro w hw
    rw [hmult_eq w hw]
    obtain ⟨f, hf⟩ := H.locallyPrincipal w
    have hf0 : f ≠ 0 := fun h0 ↦
      H.ker_stalkIdeal_ne_bot w (by rw [hf, h0, Ideal.span_singleton_zero])
    rw [hf, Ideal.span_singleton_le_iff_mem]
    by_cases hwη : w = η
    · subst hwη
      have hIη : I.stalkIdeal w = maximalIdeal (W.presheaf.stalk w) := by
        obtain ⟨U, hU, hwU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top w)
        rw [I.stalkIdeal_eq_map_germ ⟨U, hU⟩ w hwU,
          Scheme.IdealSheafData.map_ideal_vanishingIdeal_closure_singleton_of_specializes
            (U := ⟨U, hU⟩) hwU specializes_rfl]
        simp
      rw [hIη]
      have hord : ordMax f = m := by rw [← multAt_eq_ordMax H w hf, hmult_eq w hw]
      exact hord ▸ mem_maximalIdeal_pow_ordMax hf0
    · obtain ⟨hprime, hreg_q, -, -⟩ := hstalk_curve w hw hwη
      have _ : IsRegularLocalRing (W.presheaf.stalk w) := H.isRegularW.isRegularLocalRing_stalk w
      have _ := hprime
      have _ := hreg_q
      have hw_cl : w ∈ closure ({η} : Set W) := by
        rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hw
      have hsp : η ⤳ w := specializes_iff_mem_closure.mpr hw_cl
      have hIw_comap : I.stalkIdeal w =
          (maximalIdeal (W.presheaf.stalk η)).comap (W.presheaf.stalkSpecializes hsp).hom := by
        obtain ⟨U, hU, hwU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top w)
        rw [I.stalkIdeal_eq_map_germ ⟨U, hU⟩ w hwU]
        exact Scheme.IdealSheafData.map_ideal_vanishingIdeal_closure_singleton_of_specializes
          (U := ⟨U, hU⟩) hwU hsp
      let _ : Algebra (W.presheaf.stalk w) (W.presheaf.stalk η) :=
        (W.presheaf.stalkSpecializes hsp).hom.toAlgebra
      have _ : IsLocalization.AtPrime (W.presheaf.stalk η) (I.stalkIdeal w) :=
        isLocalization_atPrime_of_eq hIw_comap.symm
          (TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes hsp)
      let eLoc : W.presheaf.stalk η ≃ₐ[W.presheaf.stalk w] Localization.AtPrime (I.stalkIdeal w) :=
        IsLocalization.algEquiv (I.stalkIdeal w).primeCompl (W.presheaf.stalk η)
          (Localization.AtPrime (I.stalkIdeal w))
      have hf_span_η : ι.ker.stalkIdeal η = Ideal.span {(W.presheaf.stalkSpecializes hsp).hom f} :=
        stalkIdeal_of_specializes_span hsp hf
      have hfη0 : (W.presheaf.stalkSpecializes hsp).hom f ≠ 0 := fun h0 ↦
        H.ker_stalkIdeal_ne_bot η (by rw [hf_span_η, h0, Ideal.span_singleton_zero])
      have hf_η_mem : (W.presheaf.stalkSpecializes hsp).hom f ∈
          maximalIdeal (W.presheaf.stalk η) ^ m := by
        have hord_η : m ≤ ordMax ((W.presheaf.stalkSpecializes hsp).hom f) :=
          (multAt_eq_ordMax H η hf_span_η) ▸ hη_mem
        exact Ideal.pow_le_pow_right hord_η (mem_maximalIdeal_pow_ordMax hfη0)
      have hf_loc : algebraMap (W.presheaf.stalk w) (Localization.AtPrime (I.stalkIdeal w)) f ∈
          ((I.stalkIdeal w).map (algebraMap (W.presheaf.stalk w)
            (Localization.AtPrime (I.stalkIdeal w)))) ^ m := by
        rw [IsLocalization.AtPrime.map_eq_maximalIdeal (I.stalkIdeal w) _,
          ← map_maximalIdeal_ringEquiv eLoc.toRingEquiv, ← Ideal.map_pow, ← eLoc.commutes f]
        exact Ideal.mem_map_of_mem eLoc.toRingEquiv.toRingHom hf_η_mem
      exact PaperLib.AlgebraicGeometry.mem_pow_of_isRegularLocalRing_quotient
        (I.stalkIdeal w) hf_loc
  · have hne : w ≠ η := fun heq ↦ by
      rw [heq, ringKrullDim_stalk_eq_coheight η, hη] at hdim_w
      exact absurd hdim_w (by decide)
    obtain ⟨h1, h2, h3, -⟩ := hstalk_curve w hw hne
    exact ⟨h1, h2, h3⟩

end LocalHypersurfaceBridge

end AlgebraicGeometry
