/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SpaceCurvePhase

import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Scheme.StalkSpecializes
import TauCeti.RingTheory.RegularLocalRing.Quotient

/-!
# Regular-Curve Blowup Regularity and Uniqueness for 3D Hypersurfaces

This module proves the global scheme-theoretic regularity and uniqueness theorems for blowing up a
regular equimultiple curve `η` of maximum multiplicity `m ≥ 2` on a 3-dimensional embedded
hypersurface `H : EmbeddedHypersurface W X ι`:

1. `curveBlowup_exceptional_curves_regular`: blowing up `I = vanishingIdeal (closure {η})` creates
   no vertical equimultiple curve over closed points of `closure {η}`, at most one exceptional
   equimultiple curve `η'` over `η`, and every such `η'` is regular (`IsRegularCurve I.blowup η'`).
2. `regularCurveBlowup_preserves_allEquimultipleCurvesRegular`: blowing up any regular equimultiple
   curve preserves `multAt ≤ m`, `EquidimThree`, and `AllEquimultipleCurvesRegular _ m`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing TauCeti
open TauCeti.AlgebraicGeometry TauCeti.Localization reesAlgebra

namespace AlgebraicGeometry

/-! ### Section 1: Pure-Ring Chart Transport Helpers -/

section PureRingHelpers

/-- Ring isomorphism between affine blowups of equal ideals `I = J` at the same element `a`. -/
private noncomputable def affineBlowupEquivOfEq' {R : Type u} [CommRing R] {I J : Ideal R}
    (h : I = J) (a : R) :
    I.affineBlowup a (Localization.Away a) ≃+* J.affineBlowup a (Localization.Away a) :=
  h ▸ RingEquiv.refl _

private theorem affineBlowupEquivOfEq'_val {R : Type u} [CommRing R] {I J : Ideal R}
    (h : I = J) (a : R) (b : I.affineBlowup a (Localization.Away a)) :
    (affineBlowupEquivOfEq' h a b).1 = b.1 := by
  subst h; rfl

private theorem affineBlowupEquivOfEq'_algebraMap {R : Type u} [CommRing R] {I J : Ideal R}
    (h : I = J) (a r : R) :
    affineBlowupEquivOfEq' h a (algebraMap R _ r) = algebraMap R _ r := by
  subst h; rfl

/-- Ring isomorphism `Localization.AtPrime q ≃+* Localization.AtPrime (q.map e)`. -/
private noncomputable def locAtPrimeEquiv {B₁ B₂ : Type u} [CommRing B₁] [CommRing B₂]
    (e : B₁ ≃+* B₂) (q : Ideal B₁) [q.IsPrime] [(q.map e.toRingHom).IsPrime] :
    Localization.AtPrime q ≃+* Localization.AtPrime (q.map e.toRingHom) :=
  IsLocalization.ringEquivOfRingEquiv (M := q.primeCompl) (T := (q.map e.toRingHom).primeCompl)
    (Localization.AtPrime q) (Localization.AtPrime (q.map e.toRingHom)) e (by
      ext b; constructor
      · rintro ⟨x, hx, rfl⟩
        change e x ∉ q.map e.toRingHom
        rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
        rintro ⟨y, hy, hyx⟩; exact hx (e.injective hyx ▸ hy)
      · intro hb
        refine ⟨e.symm b, fun hmem ↦ hb ?_, e.apply_symm_apply b⟩
        rw [← e.apply_symm_apply b]; exact Ideal.mem_map_of_mem e.toRingHom hmem)

private theorem locAtPrimeEquiv_comp_algebraMap {B₁ B₂ : Type u} [CommRing B₁] [CommRing B₂]
    (e : B₁ ≃+* B₂) (q : Ideal B₁) [q.IsPrime] [(q.map e.toRingHom).IsPrime] :
    (locAtPrimeEquiv e q).toRingHom.comp (algebraMap B₁ (Localization.AtPrime q)) =
    (algebraMap B₂ (Localization.AtPrime (q.map e.toRingHom))).comp e.toRingHom := by
  ext b
  change locAtPrimeEquiv e q (algebraMap B₁ (Localization.AtPrime q) b) =
    algebraMap B₂ (Localization.AtPrime (q.map e.toRingHom)) (e b)
  exact IsLocalization.ringEquivOfRingEquiv_eq _ b

private theorem ideal_map_trans {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃]
    (e₁ : R₁ ≃+* R₂) (e₂ : R₂ ≃+* R₃) {J : Ideal R₁} {K : Ideal R₂}
    (h : J.map e₁.toRingHom = K) :
    J.map (e₁.trans e₂).toRingHom = K.map e₂.toRingHom := by
  change J.map (e₂.toRingHom.comp e₁.toRingHom) = _
  rw [← Ideal.map_map, h]

private theorem ideal_map_span_single {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂) {J : Ideal R₁} {x : R₁} (h : J = Ideal.span {x}) :
    J.map e.toRingHom = Ideal.span {e x} := by
  rw [h, Ideal.map_span, Set.image_singleton]; rfl

private theorem isPrime_span_equiv {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂) {J : Ideal R₁} [J.IsPrime] {x : R₁} (h : J = Ideal.span {x}) :
    (Ideal.span {e x}).IsPrime :=
  ideal_map_span_single e h ▸ Ideal.map_isPrime_of_equiv e

private theorem ideal_map_loc_affineBlowup_equiv {S : Type u} [CommRing S] {I₁ I₂ : Ideal S}
    {a : S} (eB : I₁.affineBlowup a (Localization.Away a) ≃+*
      I₂.affineBlowup a (Localization.Away a))
    (heB_val : ∀ b, (eB b).1 = b.1)
    (q : Ideal (I₁.affineBlowup a (Localization.Away a))) [q.IsPrime]
    [(q.map eB.toRingHom).IsPrime] (J : Ideal (Localization.Away a)) :
    ((J.comap (algebraMap (I₁.affineBlowup a (Localization.Away a)) (Localization.Away a))).map
      (algebraMap (I₁.affineBlowup a (Localization.Away a)) (Localization.AtPrime q))).map
      (locAtPrimeEquiv eB q).toRingHom =
    (J.comap (algebraMap (I₂.affineBlowup a (Localization.Away a)) (Localization.Away a))).map
      (algebraMap (I₂.affineBlowup a (Localization.Away a))
        (Localization.AtPrime (q.map eB.toRingHom))) := by
  rw [Ideal.map_map, locAtPrimeEquiv_comp_algebraMap eB q, ← Ideal.map_map]
  congr 1; ext x
  rw [Ideal.mem_map_iff_of_surjective eB.toRingHom eB.surjective]
  exact ⟨fun ⟨b, hb, hbx⟩ ↦ by
      have hval : x.1 = b.1 := by rw [← hbx]; exact heB_val b
      change x.1 ∈ J; rw [hval]; exact hb,
    fun hx ↦ ⟨eB.symm x, by
      have hval : (eB.symm x).1 = x.1 := by rw [← heB_val, eB.apply_symm_apply]
      change (eB.symm x).1 ∈ J; rw [hval]; exact hx, eB.apply_symm_apply x⟩⟩

private theorem ideal_map_loc_eq_map {B₁ B₂ : Type u} [CommRing B₁] [CommRing B₂]
    (eB : B₁ ≃+* B₂) (q Q : Ideal B₁) [Q.IsPrime] [(Q.map eB.toRingHom).IsPrime] :
    (q.map (algebraMap B₁ (Localization.AtPrime Q))).map (locAtPrimeEquiv eB Q).toRingHom =
      (q.map eB.toRingHom).map (algebraMap B₂ (Localization.AtPrime (Q.map eB.toRingHom))) := by
  rw [Ideal.map_map, locAtPrimeEquiv_comp_algebraMap eB Q, ← Ideal.map_map]

/-- Any 2-dimensional regular local ring `R` has a 2-element regular system of parameters. -/
private theorem exists_span_two_eq_maximalIdeal {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 2) :
    ∃ x y : R, Ideal.span {x, y} = maximalIdeal R := by
  let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field (maximalIdeal R)
  obtain ⟨size, _, gen, _, hspan_gen, hrank, _⟩ :=
    Ideal.exists_regularSystem_of_quotient (maximalIdeal R)
  have hsize : size = 2 := hrank.symm.trans (spanFinrank_maximalIdeal_eq_two hdim)
  subst hsize
  refine ⟨gen 0, gen 1, ?_⟩
  rw [← hspan_gen]; congr 1; ext t
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  exact ⟨fun h ↦ by rcases h with rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩],
    fun ⟨i, hi⟩ ↦ by
      fin_cases i
      · exact Or.inl hi.symm
      · exact Or.inr hi.symm⟩

/-- On the `u`-chart of the blowup of a 3D regular local ring along `Ideal.span {u, z}`,
`Ideal.span {algebraMap S B u}` is prime. -/
private theorem isPrime_span_u_curveBlowup {S : Type u} [CommRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) :
    (Ideal.span (Set.singleton (algebraMap S
      ((Ideal.span {u, z}).affineBlowup u (Localization.Away u)) u))).IsPrime := by
  let B := (Ideal.span {u, z}).affineBlowup u (Localization.Away u)
  have ⟨hregD, _, _, _⟩ := span_pair_dim3_props hdim hspan
  have _ : IsRegularLocalRing (S ⧸ Ideal.span {u, z}) := hregD
  have _ : IsDomain (S ⧸ Ideal.span {u, z}) := inferInstance
  have e := curveBlowupQuotEquiv hdim hspan
  have _ : IsDomain (B ⧸ Ideal.span {algebraMap S B u}) := e.toMulEquiv.isDomain _
  exact (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance

/-- On the `x`-chart of the point blowup of a 2D regular local ring `R` with
`Ideal.span {x, y} = maximalIdeal R`, `B` is regular and `Ideal.span {algebraMap R B x}` is
prime. -/
private theorem isRegular_and_isPrime_span_dim2_pointBlowup {R : Type u} [CommRing R]
    [IsRegularLocalRing R] (hdim : ringKrullDim R = 2) {x y : R}
    (hspan : Ideal.span {x, y} = maximalIdeal R) :
    let B := (maximalIdeal R).affineBlowup x (Localization.Away x)
    IsRegularRing B ∧ (Ideal.span (Set.singleton (algebraMap R B x))).IsPrime := by
  let B := (maximalIdeal R).affineBlowup x (Localization.Away x)
  refine ⟨IsRegularLocalRing.isRegularRing_affineBlowup_of_regularSystem (le_refl 2)
      (span_range_pairTuple hspan) (spanFinrank_maximalIdeal_eq_two hdim)
      (span_image_lt_two_pairTuple hspan) (0 : Fin 2), ?_⟩
  change (Ideal.span {algebraMap R B x}).IsPrime
  rw [← pointBlowupDim2FiberHom_ker hdim hspan]
  exact RingHom.ker_isPrime _

private theorem ordMax_eq_zero_of_isUnit {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {x : R} (hx : IsUnit x) : ordMax x = 0 := by
  by_contra hne0
  have hmem := mem_maximalIdeal_pow_ordMax hx.ne_zero
  exact (maximalIdeal.isMaximal R).ne_top
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.pow_le_self hne0 hmem) hx)

/-- If `J_S ≤ maximalIdeal S`, `a ∈ J_S \ maximalIdeal S ^ 2`, and `f = a^(ordMax f) * f_B` in
`J_S.affineBlowup a`, then `f_B ∉ Ideal.span {algebraMap S _ a}`. -/
private theorem strictTransform_notMem_span_exceptional {S : Type u} [CommRing S]
    [IsRegularLocalRing S] {J_S : Ideal S} (hJ_le : J_S ≤ maximalIdeal S)
    {a : S} (ha_J : a ∈ J_S) (ha_not_sq : a ∉ maximalIdeal S ^ 2)
    {f : S} (hf0 : f ≠ 0) {f_B : J_S.affineBlowup a (Localization.Away a)}
    (hf_eq : algebraMap S _ f = algebraMap S _ a ^ ordMax f * f_B) :
    f_B ∉ Ideal.span {algebraMap S (J_S.affineBlowup a (Localization.Away a)) a} := by
  intro hmem
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
  obtain ⟨k, y, hy, hky⟩ := (Ideal.mem_affineBlowup_iff ha_J).mp g.2
  have ha0 : a ≠ 0 := fun h0 ↦ ha_not_sq (h0 ▸ Ideal.zero_mem _)
  have hpow_nz : Submonoid.powers a ≤ nonZeroDivisors S := by
    rintro _ ⟨n, rfl⟩; exact pow_mem (mem_nonZeroDivisors_of_ne_zero ha0) n
  have hloc_eq : algebraMap S (Localization.Away a) (a ^ k * f) =
      algebraMap S (Localization.Away a) (a ^ (ordMax f + 1) * y) := by
    have hval := congrArg Subtype.val hf_eq
    have hgval := congrArg Subtype.val hg
    change algebraMap S (Localization.Away a) f =
      algebraMap S (Localization.Away a) a ^ ordMax f * f_B.1 at hval
    change f_B.1 = algebraMap S (Localization.Away a) a * g.1 at hgval
    rw [map_mul, map_pow, hval, hgval, map_mul, map_pow, pow_succ, ← hky]
    ring
  have hS_eq : a ^ k * f = a ^ (ordMax f + 1) * y :=
    IsLocalization.injective (Localization.Away a) hpow_nz hloc_eq
  have hmem_pow : a ^ k * f ∈ maximalIdeal S ^ (ordMax f + 1 + k) := by
    rw [hS_eq, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hJ_le ha_J) _)
      (Ideal.pow_right_mono hJ_le k hy)
  have ha_ord : ordMax a = 1 := by
    have hge1 : 1 ≤ ordMax a := (le_ordMax_iff ha0 1).mpr (by simpa using hJ_le ha_J)
    have hlt2 : ordMax a < 2 := by
      by_contra hge2; push Not at hge2
      exact ha_not_sq (Ideal.pow_le_pow_right hge2 (mem_maximalIdeal_pow_ordMax ha0))
    omega
  have hord_pow : ∀ n : ℕ, ordMax (a ^ n) = n := by
    intro n; induction n with
    | zero => rw [pow_zero]; exact ordMax_eq_zero_of_isUnit isUnit_one
    | succ n ih => rw [pow_succ, ordMax_mul (pow_ne_zero n ha0) ha0, ih, ha_ord]
  have hle := (le_ordMax_iff (mul_ne_zero (pow_ne_zero k ha0) hf0) _).mpr hmem_pow
  rw [ordMax_mul (pow_ne_zero k ha0) hf0, hord_pow k] at hle
  omega

/-- One-equiv pure-ring `ordMax` identification for any affine blowup chart `B_M = J_S.affineBlowup
a`. Passing `e : R ≃+* Localization.AtPrime q_M` as an abstract parameter keeps kernel checking
instant. -/
private theorem affineBlowup_ordMax_of_chart_equiv {S R : Type u} [CommRing S]
    [IsRegularLocalRing S] [CommRing R] [IsRegularLocalRing R]
    {J_S : Ideal S} (hJ_le : J_S ≤ maximalIdeal S) {a : S} (ha_J : a ∈ J_S)
    (ha_not_sq : a ∉ maximalIdeal S ^ 2)
    (hreg_BM : IsRegularRing (J_S.affineBlowup a (Localization.Away a)))
    (ha_span_prime : (Ideal.span (Set.singleton (algebraMap S
      (J_S.affineBlowup a (Localization.Away a)) a))).IsPrime)
    {f : S} (hf0 : f ≠ 0) (hf_prime : (Ideal.span {f}).IsPrime)
    {f_B : J_S.affineBlowup a (Localization.Away a)}
    (hf_eq : algebraMap S _ f = algebraMap S _ a ^ ordMax f * f_B)
    (q_M : Ideal (J_S.affineBlowup a (Localization.Away a))) [q_M.IsPrime]
    (e : R ≃+* Localization.AtPrime q_M) {f' : R} (hf'0 : f' ≠ 0)
    (hJT_prin : (((Ideal.span {f}).map (algebraMap S (Localization.Away a))).comap
      (algebraMap (J_S.affineBlowup a (Localization.Away a)) (Localization.Away a))).map
      (algebraMap _ (Localization.AtPrime q_M)) = Ideal.span {e f'})
    (hJT_prime : (Ideal.span {e f'}).IsPrime) :
    ordMax (algebraMap _ (Localization.AtPrime q_M) f_B) = ordMax f' := by
  let B_M := J_S.affineBlowup a (Localization.Away a)
  have _ : IsRegularRing B_M := hreg_BM
  have _ : IsNoetherianRing B_M := inferInstance
  have _ : IsRegularLocalRing (Localization.AtPrime q_M) := isRegularRing_iff.mp hreg_BM q_M
  have ha0 : a ≠ 0 := fun h0 ↦ ha_not_sq (h0 ▸ Ideal.zero_mem _)
  have hpow_nz : Submonoid.powers a ≤ nonZeroDivisors S := by
    rintro _ ⟨n, rfl⟩; exact pow_mem (mem_nonZeroDivisors_of_ne_zero ha0) n
  have _ : IsDomain (Localization.Away a) := IsLocalization.isDomain_localization hpow_nz
  have _ : IsDomain B_M := Subalgebra.isDomain B_M
  have hfB_not : f_B ∉ Ideal.span {algebraMap S B_M a} :=
    strictTransform_notMem_span_exceptional hJ_le ha_J ha_not_sq hf0 hf_eq
  have he_f'0 : e f' ≠ 0 := fun h0 ↦ hf'0 (e.injective (h0.trans (map_zero _).symm))
  obtain ⟨_, hspan_eq, _, _, _⟩ :=
    saturated_localization_eq_span_strictTransform ha_J hf_prime ha_span_prime hf_eq hfB_not
      q_M he_f'0 hJT_prin hJT_prime
  have hfB_loc0 : algebraMap B_M (Localization.AtPrime q_M) f_B ≠ 0 := fun h0 ↦ by
    have hbot : Ideal.span {e f'} = ⊥ := by
      rw [hspan_eq, h0, Ideal.span_singleton_zero]
    exact he_f'0 (Ideal.span_singleton_eq_bot.mp hbot)
  exact (ordMax_eq_of_span_eq hfB_loc0 hspan_eq.symm).trans (ordMax_ringEquiv e hf'0)

/-- Universal two-equiv pure-ring `ordMax` identification for any affine blowup chart `B_M =
J_S.affineBlowup a`. -/
private theorem affineBlowup_ordMax_of_two_equivs {S R : Type u} [CommRing S]
    [IsRegularLocalRing S] [CommRing R] [IsRegularLocalRing R]
    {I_S J_S : Ideal S} (hJ_le : J_S ≤ maximalIdeal S) {a : S} (ha_J : a ∈ J_S)
    (ha_not_sq : a ∉ maximalIdeal S ^ 2)
    (hreg_BM : IsRegularRing (J_S.affineBlowup a (Localization.Away a)))
    (ha_span_prime : (Ideal.span (Set.singleton (algebraMap S
      (J_S.affineBlowup a (Localization.Away a)) a))).IsPrime)
    {f : S} (hf0 : f ≠ 0) (hf_prime : (Ideal.span {f}).IsPrime)
    {f_B : J_S.affineBlowup a (Localization.Away a)}
    (hf_eq : algebraMap S _ f = algebraMap S _ a ^ ordMax f * f_B)
    {q : Ideal (I_S.affineBlowup a (Localization.Away a))} [q.IsPrime]
    (eB : I_S.affineBlowup a (Localization.Away a) ≃+*
      J_S.affineBlowup a (Localization.Away a))
    (heB_val : ∀ b, (eB b).1 = b.1)
    (e_st : R ≃+* Localization.AtPrime q)
    {J : Ideal R} [J.IsPrime] {f' : R} (hf' : J = Ideal.span {f'}) (hf'0 : f' ≠ 0)
    (hJT_I : J.map e_st.toRingHom =
      (((Ideal.span {f}).map (algebraMap S (Localization.Away a))).comap
        (algebraMap (I_S.affineBlowup a (Localization.Away a)) (Localization.Away a))).map
        (algebraMap _ (Localization.AtPrime q))) :
    have _ : (q.map eB.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv eB
    ordMax (algebraMap _ (Localization.AtPrime (q.map eB.toRingHom)) f_B) = ordMax f' := by
  have _ : (q.map eB.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv eB
  let eLoc := locAtPrimeEquiv eB q
  let eTot : R ≃+* Localization.AtPrime (q.map eB.toRingHom) := e_st.trans eLoc
  have hJT_M := (ideal_map_trans e_st eLoc hJT_I).trans
    (ideal_map_loc_affineBlowup_equiv eB heB_val q _)
  have hJT_prin := hJT_M.symm.trans (ideal_map_span_single eTot hf')
  have hJT_prime := isPrime_span_equiv eTot hf'
  exact affineBlowup_ordMax_of_chart_equiv hJ_le ha_J ha_not_sq hreg_BM ha_span_prime hf0 hf_prime
    hf_eq (q.map eB.toRingHom) eTot hf'0 hJT_prin hJT_prime

/-- Transport `IsRegularLocalRing` on a localization quotient across `e_st : R ≃+*
Localization.AtPrime Q` and `eB : B₁ ≃+* B₂`. -/
private theorem isRegularLocalRing_quotient_of_two_equivs {R B₁ B₂ : Type u} [CommRing R]
    [CommRing B₁] [CommRing B₂] {J : Ideal R} {q Q : Ideal B₁} [Q.IsPrime]
    (e_st : R ≃+* Localization.AtPrime Q)
    (hJ : J.map e_st.toRingHom = q.map (algebraMap B₁ (Localization.AtPrime Q)))
    (eB : B₁ ≃+* B₂)
    (hreg : have _ : (Q.map eB.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv eB
      IsRegularLocalRing (Localization.AtPrime (Q.map eB.toRingHom) ⧸
        (q.map eB.toRingHom).map
          (algebraMap B₂ (Localization.AtPrime (Q.map eB.toRingHom))))) :
    IsRegularLocalRing (R ⧸ J) := by
  have _ : (Q.map eB.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv eB
  let eLoc := locAtPrimeEquiv eB Q
  have hmap : J.map (e_st.trans eLoc).toRingHom =
      (q.map eB.toRingHom).map (algebraMap B₂ (Localization.AtPrime (Q.map eB.toRingHom))) :=
    (ideal_map_trans e_st eLoc hJ).trans (ideal_map_loc_eq_map eB q Q)
  let eQuot := Ideal.quotientEquiv J _ (e_st.trans eLoc) hmap.symm
  exact .of_ringEquiv eQuot.symm

/-- In a 2D regular local ring `R` with `Ideal.span {a, b} = maximalIdeal R`, `a ∉ 𝔪^2`. -/
private theorem notMem_maximalIdeal_sq_of_span_two {R : Type u} [CommRing R]
    [IsRegularLocalRing R] (hdim : ringKrullDim R = 2) {a b : R}
    (hab : Ideal.span {a, b} = maximalIdeal R) : a ∉ maximalIdeal R ^ 2 := by
  intro ha_sq
  have hle_b : maximalIdeal R ≤ Ideal.span {b} ⊔ maximalIdeal R ^ 2 := by
    calc maximalIdeal R = Ideal.span {a, b} := hab.symm
      _ ≤ Ideal.span {b} ⊔ maximalIdeal R ^ 2 := by
        rw [Ideal.span_le]
        rintro t (rfl | rfl)
        · exact Ideal.mem_sup_right ha_sq
        · exact Ideal.mem_sup_left (Ideal.subset_span rfl)
  have hmax_le : maximalIdeal R ≤ Ideal.span {b} :=
    Submodule.le_of_le_smul_of_le_jacobson (I := maximalIdeal R) (IsNoetherian.noetherian _)
      (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal])
      (by rwa [smul_eq_mul, ← pow_two])
  have hEq : maximalIdeal R = Ideal.span {b} :=
    le_antisymm hmax_le ((Ideal.span_singleton_le_iff_mem _).mpr
      (hab ▸ Ideal.subset_span (by simp)))
  have hrank : (maximalIdeal R).spanFinrank ≤ 1 := by
    rw [hEq]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans (by simp)
  have h2 := spanFinrank_maximalIdeal_eq_two hdim
  omega

end PureRingHelpers

/-! ### Section 2: Regular-Curve Blowup Regularity and Uniqueness -/

section RegularCurveBlowup

/-- Permissibility and regular-parameter stalk equations along a regular equimultiple curve `η`. -/
private theorem regularCurve_stalk_props {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) {m : ℕ}
    (hmax : ∀ w : W, multAt H w ≤ m) {η : W} (hη : η ∈ equimultipleCurves H m)
    (hreg : IsRegularCurve W η) :
    let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩
    (∀ w ∈ (I.support : Set W), ι.ker.stalkIdeal w ≤ I.stalkIdeal w ^ multAt H w) ∧
    (∀ w ∈ closure ({η} : Set W), w ≠ η →
      ringKrullDim (W.presheaf.stalk w) = 3 ∧
      multAt H w = m ∧
      (∃ u v z : W.presheaf.stalk w,
        Ideal.span {u, v, z} = maximalIdeal (W.presheaf.stalk w) ∧
        I.stalkIdeal w = Ideal.span {u, z}) ∧
      ∀ {f : W.presheaf.stalk w}, ι.ker.stalkIdeal w = Ideal.span {f} →
        f ∈ I.stalkIdeal w ^ m ∧ ordMax f = m) := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ := H.isClosedImmersion
  have _ := H.isIntegralX
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩
  have hsupp_eq : (I.support : Set W) = closure ({η} : Set W) :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have hmult_η : multAt H η = m := le_antisymm (hmax η) hη.1
  have hstrict : ∀ w ∈ closure ({η} : Set W), w ≠ η →
      ringKrullDim (W.presheaf.stalk w) = 3 ∧
      multAt H w = m ∧
      (∃ u v z : W.presheaf.stalk w,
        Ideal.span {u, v, z} = maximalIdeal (W.presheaf.stalk w) ∧
        I.stalkIdeal w = Ideal.span {u, z}) ∧
      ∀ {f : W.presheaf.stalk w}, ι.ker.stalkIdeal w = Ideal.span {f} →
        f ∈ I.stalkIdeal w ^ m ∧ ordMax f = m := by
    intro w hw hne
    have hsp : η ⤳ w := specializes_iff_mem_closure.mpr hw
    have ⟨_, hdim_w, _, hp_dim⟩ :=
      coheight_and_dim_quotient_of_specializes_curve H.dimW hη.2 hsp hne
    let S := W.presheaf.stalk w
    have _ : IsRegularLocalRing S := H.isRegularW.isRegularLocalRing_stalk w
    have _ : IsRegularLocalRing (S ⧸ I.stalkIdeal w) :=
      (isRegularCurve_iff_forall_ne η).mp hreg w hw hne
    obtain ⟨u, v, z, hspan, hIw⟩ :=
      exists_regularSystem_of_isRegularLocalRing_quotient_dim3 hdim_w (I.stalkIdeal w) hp_dim
    have hp_eq : I.stalkIdeal w =
        (maximalIdeal (W.presheaf.stalk η)).comap (W.presheaf.stalkSpecializes hsp).hom :=
      stalkIdeal_vanishingIdeal_closure_singleton_of_specializes hsp
    have hp_prime : (I.stalkIdeal w).IsPrime := hp_eq ▸ (maximalIdeal.isMaximal _).isPrime.comap _
    have _ : (I.stalkIdeal w).IsPrime := hp_prime
    let _ : Algebra S (W.presheaf.stalk η) := (W.presheaf.stalkSpecializes hsp).hom.toAlgebra
    have hloc : IsLocalization.AtPrime (W.presheaf.stalk η) (I.stalkIdeal w) := by
      have hloc0 : IsLocalization.AtPrime (W.presheaf.stalk η) _ :=
        Scheme.isLocalization_stalkSpecializes hsp
      have hsub : (I.stalkIdeal w).primeCompl =
          ((maximalIdeal (W.presheaf.stalk η)).comap
            (W.presheaf.stalkSpecializes hsp).hom).primeCompl :=
        Submonoid.ext fun x ↦ by
          change x ∉ I.stalkIdeal w ↔ _
          rw [hp_eq]; rfl
      exact show IsLocalization (I.stalkIdeal w).primeCompl (W.presheaf.stalk η) from
        hsub.symm ▸ hloc0
    have hf_prop : ∀ {f : S}, ι.ker.stalkIdeal w = Ideal.span {f} →
        f ∈ I.stalkIdeal w ^ m ∧ ordMax f = m := by
      intro f hf
      have hf0 : f ≠ 0 := fun h0 ↦
        H.ker_stalkIdeal_ne_bot w (by rw [hf, h0, Ideal.span_singleton_zero])
      let f_η : W.presheaf.stalk η := (W.presheaf.stalkSpecializes hsp).hom f
      have hfη_mem : f_η ∈ ι.ker.stalkIdeal η := by
        obtain ⟨U, hU, hwU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top w)
        have hηU : η ∈ U := hsp.mem_open U.isOpen hwU
        rw [ι.ker.stalkIdeal_eq_map_germ ⟨U, hU⟩ η hηU]
        have hcomp : (W.presheaf.germ U η hηU).hom =
            (W.presheaf.stalkSpecializes hsp).hom.comp (W.presheaf.germ U w hwU).hom := by
          ext t
          exact (ConcreteCategory.congr_hom (W.presheaf.germ_stalkSpecializes hwU hsp) t).symm
        rw [hcomp, ← Ideal.map_map, ← ι.ker.stalkIdeal_eq_map_germ ⟨U, hU⟩ w hwU]
        exact Ideal.mem_map_of_mem _ (hf ▸ Ideal.subset_span (Set.mem_singleton f))
      obtain ⟨g_η, hg_η⟩ := H.locallyPrincipal η
      have hg_η0 : g_η ≠ 0 := fun h0 ↦
        H.ker_stalkIdeal_ne_bot η (by rw [hg_η, h0, Ideal.span_singleton_zero])
      have hord_g : ordMax g_η = m := by rw [← multAt_eq_ordMax H η hg_η, hmult_η]
      have hfη_pow : f_η ∈ maximalIdeal (W.presheaf.stalk η) ^ m := by
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hg_η ▸ hfη_mem)
        rw [hc]; exact Ideal.mul_mem_right c _ (hord_g ▸ mem_maximalIdeal_pow_ordMax hg_η0)
      let eAlg := IsLocalization.algEquiv (I.stalkIdeal w).primeCompl
        (W.presheaf.stalk η) (Localization.AtPrime (I.stalkIdeal w))
      let eL : W.presheaf.stalk η ≃+* Localization.AtPrime (I.stalkIdeal w) := eAlg.toRingEquiv
      have heL_alg : ∀ r : S,
          eL ((W.presheaf.stalkSpecializes hsp).hom r) =
            algebraMap S (Localization.AtPrime (I.stalkIdeal w)) r := fun r ↦ eAlg.commutes r
      have hf_loc : algebraMap S (Localization.AtPrime (I.stalkIdeal w)) f ∈
          ((I.stalkIdeal w).map (algebraMap S (Localization.AtPrime (I.stalkIdeal w)))) ^ m := by
        rw [← heL_alg f, IsLocalization.AtPrime.map_eq_maximalIdeal]
        have hmax_eq : (maximalIdeal (W.presheaf.stalk η)).map eL.toRingHom =
            maximalIdeal (Localization.AtPrime (I.stalkIdeal w)) := by
          ext x; simp only [Ideal.mem_map_iff_of_surjective eL.toRingHom eL.surjective,
            mem_maximalIdeal, mem_nonunits_iff]
          exact ⟨fun ⟨a, ha, hax⟩ hu ↦ ha (by
              have : eL.symm x = a := by rw [← hax]; exact eL.symm_apply_apply a
              rw [← this]; exact hu.map eL.symm.toRingHom),
            fun hx ↦ ⟨eL.symm x, fun hu ↦ hx (by
              rw [← eL.apply_symm_apply x]; exact hu.map eL.toRingHom), eL.apply_symm_apply x⟩⟩
        rw [← hmax_eq, ← Ideal.map_pow]
        exact Ideal.mem_map_of_mem eL.toRingHom hfη_pow
      have hf_Iw : f ∈ I.stalkIdeal w ^ m :=
        PaperLib.AlgebraicGeometry.mem_pow_of_isRegularLocalRing_quotient (I.stalkIdeal w) hf_loc
      have hf_max : f ∈ maximalIdeal S ^ m :=
        Ideal.pow_right_mono (IsLocalRing.le_maximalIdeal hp_prime.ne_top) m hf_Iw
      have hord_ge : m ≤ ordMax f := (le_ordMax_iff hf0 m).mpr hf_max
      have hord_le : ordMax f ≤ m := by rw [← multAt_eq_ordMax H w hf]; exact hmax w
      exact ⟨hf_Iw, le_antisymm hord_le hord_ge⟩
    obtain ⟨f, hf⟩ := H.locallyPrincipal w
    have hmult_w : multAt H w = m := by
      rw [multAt_eq_ordMax H w hf]; exact (hf_prop hf).2
    exact ⟨hdim_w, hmult_w, ⟨u, v, z, hspan, hIw⟩, hf_prop⟩
  refine ⟨fun w hw ↦ ?_, hstrict⟩
  rw [hsupp_eq] at hw
  obtain ⟨f, hf⟩ := H.locallyPrincipal w
  rw [hf, Ideal.span_singleton_le_iff_mem]
  by_cases hweq : w = η
  · subst hweq
    have hf0 : f ≠ 0 := fun h0 ↦
      H.ker_stalkIdeal_ne_bot w (by rw [hf, h0, Ideal.span_singleton_zero])
    rw [stalkIdeal_vanishingIdeal_closure_singleton_self, multAt_eq_ordMax H w hf]
    exact mem_maximalIdeal_pow_ordMax hf0
  · obtain ⟨_, hmw, _, hfp⟩ := hstrict w hw hweq
    rw [hmw]; exact (hfp hf).1

/-- The vanishing ideal of a curve `closure {η}` (`Order.coheight η = 2`) pulls back to a nonzero
ideal sheaf on the embedded hypersurface `X`. -/
theorem vanishingIdeal_curve_comap_ne_bot {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) {η : W} (hη : Order.coheight η = 2) :
    (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({η} : Set W), isClosed_closure⟩).comap ι ≠ ⊥ :=
  comap_ne_bot_of_forall_coheight_ge_two H _ fun _ hw ↦ by
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hw
    exact hη ▸ Order.coheight_anti (Scheme.le_iff_specializes.mpr
      (specializes_iff_mem_closure.mpr hw))

/-- On a 3D regular-curve blowup along `I = vanishingIdeal (closure {η})`, no equimultiple curve
`η'` of maximum multiplicity `m ≥ 2` can lie over a closed point `y ∈ closure {η} \ {η}`. -/
private theorem curveBlowup_no_vertical_equimultipleCurve {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) {m : ℕ} (hm : 2 ≤ m)
    (hmax : ∀ w : W, multAt H w ≤ m) {η : W} (hη : η ∈ equimultipleCurves H m)
    (hreg : IsRegularCurve W η) :
    let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩
    have _ : IsRegular I.subscheme := (isRegularCurve_iff_isRegular W η).mp hreg
    have hI : I.comap ι ≠ ⊥ := vanishingIdeal_curve_comap_ne_bot H hη.2
    ∀ η' ∈ equimultipleCurves (H.strictTransform I hI) m,
      I.blowupToBase η' ∈ closure ({η} : Set W) → I.blowupToBase η' = η := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ := H.isClosedImmersion
  have _ := H.isIntegralX
  intro I _ hI η' hη' hy_cl
  let H' := H.strictTransform I hI
  have ⟨_, _, _, _⟩ : IsNoetherian I.blowup ∧ IsRegular I.blowup ∧
      IsIntegral (I.comap ι).blowup ∧ IsClosedImmersion (I.blowupMap ι) :=
    ⟨H'.isNoetherianW, H'.isRegularW, H'.isIntegralX, H'.isClosedImmersion⟩
  obtain ⟨_, hstrict⟩ := regularCurve_stalk_props H hmax hη hreg
  by_contra hne
  let y := I.blowupToBase η'
  obtain ⟨hdimy, _, ⟨u, v, z, hspan, hIy⟩, hfp⟩ := hstrict y hy_cl hne
  let S := W.presheaf.stalk y
  have _ : IsRegularLocalRing S := H.isRegularW.isRegularLocalRing_stalk y
  obtain ⟨f, hf⟩ := H.locallyPrincipal y
  have hf0 : f ≠ 0 := fun h0 ↦ H.ker_stalkIdeal_ne_bot y (by rw [hf, h0, Ideal.span_singleton_zero])
  obtain ⟨hf_Im, hord_f⟩ := hfp hf
  have hη'_range : η' ∈ Set.range (I.blowupMap ι) :=
    equimultipleLocus_subset_range H' (by omega : 1 ≤ m) hη'.1
  have hy_range : y ∈ Set.range ι := by
    obtain ⟨z', hz'⟩ := hη'_range
    refine ⟨(I.comap ι).blowupToBase z', ?_⟩
    change ((I.comap ι).blowupToBase ≫ ι) z' = y
    rw [← I.blowupMap_blowupToBase]
    change I.blowupToBase (I.blowupMap ι z') = y
    rw [hz']
  have hf_prime : (Ideal.span {f}).IsPrime := hf ▸ isPrime_stalkIdeal_of_mem_range ι hy_range
  obtain ⟨u₀, hu₀, -⟩ :=
    exists_blowupStalkChart_eq_of_blowupToBase_eq I y (rfl : I.blowupToBase η' = y)
  have hs_span : Ideal.span (Set.range (pairTuple u z)) = I.stalkIdeal y := by
    rw [hIy]; congr 1; ext a
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
      IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    change (u = a ∨ z = a) ↔ (a = u ∨ a = z); tauto
  obtain ⟨k, q₀, hqk⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_opensRange_affineBlowupι (I := I.stalkIdeal y) hs_span).ge
      (show u₀ ∈ (⊤ : (Proj (grade (I.stalkIdeal y))).Opens) from trivial))
  suffices hchart : ∀ {u' z' : S}, Ideal.span {u', v, z'} = maximalIdeal S →
      I.stalkIdeal y = Ideal.span {u', z'} →
      ∀ (hu' : u' ∈ I.stalkIdeal y)
        (q : Spec (.of ((I.stalkIdeal y).affineBlowup u' (Localization.Away u')))),
        (affineBlowupι (Localization.Away u') hu' ≫ blowupStalkChart I y) q = η' → False by
    match k, q₀, hqk with
    | 0, q₀, hqk =>
      let q' : Spec (.of ((I.stalkIdeal y).affineBlowup u (Localization.Away u))) := q₀
      exact hchart hspan hIy (hIy ▸ Ideal.subset_span (by simp)) q' (by
        change blowupStalkChart I y (affineBlowupι (Localization.Away u) _ q') = η'
        exact (congrArg (blowupStalkChart I y) hqk).trans hu₀)
    | 1, q₀, hqk =>
      let q' : Spec (.of ((I.stalkIdeal y).affineBlowup z (Localization.Away z))) := q₀
      exact hchart (by rw [← hspan]; congr 1; ext x; simp only [Set.mem_insert_iff,
          Set.mem_singleton_iff]; tauto)
        (by rw [hIy]; congr 1; ext x; simp only [Set.mem_insert_iff,
          Set.mem_singleton_iff]; tauto) (hIy ▸ Ideal.subset_span (by simp)) q' (by
        change blowupStalkChart I y (affineBlowupι (Localization.Away z) _ q') = η'
        exact (congrArg (blowupStalkChart I y) hqk).trans hu₀)
  intro u' z' hspan' hIy' hu' q hψq
  let B_I := (I.stalkIdeal y).affineBlowup u' (Localization.Away u')
  let B_M := (Ideal.span {u', z'}).affineBlowup u' (Localization.Away u')
  let eB : B_I ≃+* B_M := affineBlowupEquivOfEq' hIy' u'
  have _ : q.asIdeal.IsPrime := q.2
  have _ : (q.asIdeal.map eB.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv eB
  have hf_uz' : f ∈ Ideal.span {u', z'} ^ ordMax f := by rw [hord_f, ← hIy']; exact hf_Im
  obtain ⟨f_B, hf_eq, _⟩ := existsUnique_strictTransform_curveBlowup_u hf_uz'
  have hq_over_I : q.asIdeal.comap (algebraMap S B_I) = maximalIdeal S := by
    let ψ : Spec (.of B_I) ⟶ I.blowup :=
      affineBlowupι (Localization.Away u') hu' ≫ blowupStalkChart I y
    have hcomp_base : ψ ≫ I.blowupToBase =
        Spec.map (CommRingCat.ofHom (algebraMap S B_I)) ≫ W.fromSpecStalk y := by
      dsimp only [ψ]
      rw [Category.assoc, blowupStalkChart_comp_blowupToBase, ← Category.assoc,
        toSpecCoeff_reesAlgebra, affineBlowupι_toSpecZero]
    have hpt : W.fromSpecStalk y (Spec.map (CommRingCat.ofHom (algebraMap S B_I)) q) =
        W.fromSpecStalk y (closedPoint S) := by
      rw [Scheme.fromSpecStalk_closedPoint]
      change (Spec.map (CommRingCat.ofHom (algebraMap S B_I)) ≫ W.fromSpecStalk y) q = y
      rw [← hcomp_base]; change I.blowupToBase (ψ q) = y; rw [hψq]
    exact congrArg PrimeSpectrum.asIdeal ((W.fromSpecStalk y).isEmbedding.injective hpt)
  have hq_over_M : (q.asIdeal.map eB.toRingHom).comap (algebraMap S B_M) = maximalIdeal S := by
    ext r; simp only [Ideal.mem_comap]
    have hr : r ∈ maximalIdeal S ↔ algebraMap S B_I r ∈ q.asIdeal := by rw [← hq_over_I]; rfl
    rw [hr, ← affineBlowupEquivOfEq'_algebraMap hIy' u' r]
    exact ⟨fun h ↦ by
      obtain ⟨b, hb, heq⟩ := (Ideal.mem_map_iff_of_surjective eB.toRingHom eB.surjective).mp h
      exact eB.injective heq ▸ hb, fun h ↦ Ideal.mem_map_of_mem eB.toRingHom h⟩
  have hdim_q : ringKrullDim (Localization.AtPrime (q.asIdeal.map eB.toRingHom)) = 2 := by
    have eTot : I.blowup.presheaf.stalk ((affineBlowupι (Localization.Away u') hu' ≫
        blowupStalkChart I y) q) ≃+* Localization.AtPrime (q.asIdeal.map eB.toRingHom) :=
      (blowupStalkChartAffineEquiv I y hu' q).trans (locAtPrimeEquiv eB q.asIdeal)
    rw [← ringKrullDim_eq_of_ringEquiv eTot, hψq, ringKrullDim_stalk_eq_coheight, hη'.2]; rfl
  have hord_q : ordMax (algebraMap B_M
      (Localization.AtPrime (q.asIdeal.map eB.toRingHom)) f_B) = multAt H' η' := by
    rw [← hψq]
    let ψ := affineBlowupι (Localization.Away u') hu' ≫ blowupStalkChart I y
    have _ : IsRegularLocalRing (I.blowup.presheaf.stalk (ψ q)) :=
      H'.isRegularW.isRegularLocalRing_stalk (ψ q)
    have _ : ((I.blowupMap ι).ker.stalkIdeal (ψ q)).IsPrime :=
      isPrime_stalkIdeal_of_mem_range (I.blowupMap ι) (hψq.symm ▸ hη'_range)
    obtain ⟨f', hf'⟩ := H'.locallyPrincipal (ψ q)
    have hf'0 : f' ≠ 0 := fun h0 ↦
      H'.ker_stalkIdeal_ne_bot (ψ q) (by rw [hf', h0, Ideal.span_singleton_zero])
    have hJT_I := stalkIdeal_strictTransform_affineBlowup_eq ι I y hu' q
    rw [hf] at hJT_I
    rw [multAt_eq_ordMax H' (ψ q) hf']
    exact affineBlowup_ordMax_of_two_equivs
      (Ideal.span_le.mpr (by
        rintro x (rfl | rfl) <;> exact hspan' ▸ Ideal.subset_span (by simp)))
      (Ideal.subset_span (by simp))
      (notMem_maximalIdeal_sq_of_span_three hdimy hspan')
      (isRegularRing_curveBlowup_u hdimy hspan') (isPrime_span_u_curveBlowup hdimy hspan')
      hf0 hf_prime hf_eq eB (affineBlowupEquivOfEq'_val hIy' u')
      (blowupStalkChartAffineEquiv I y hu' q) hf' hf'0 hJT_I
  have hfB_not : f_B ∉ q.asIdeal.map eB.toRingHom :=
    curveBlowup_dim3_fiber_prime_notMem hdimy hspan' hf0 hf_uz' hf_eq
      (q.asIdeal.map eB.toRingHom) hq_over_M hdim_q
  have hfB_unit : IsUnit (algebraMap B_M
      (Localization.AtPrime (q.asIdeal.map eB.toRingHom)) f_B) :=
    IsLocalization.map_units (M := (q.asIdeal.map eB.toRingHom).primeCompl) _ ⟨f_B, hfB_not⟩
  have _ : IsNoetherianRing B_M := (isRegularRing_curveBlowup_u hdimy hspan').1
  have hord0 : ordMax (algebraMap B_M
      (Localization.AtPrime (q.asIdeal.map eB.toRingHom)) f_B) = 0 :=
    ordMax_eq_zero_of_isUnit hfB_unit
  have hge : m ≤ multAt H' η' := hη'.1
  omega

/-- Pure-ring regularity transport for `curveBlowup_chart_section_regular`. -/
private theorem isRegular_curveBlowup_of_two_equivs {S R : Type u} [CommRing S]
    [IsRegularLocalRing S] [CommRing R] (hdimy : ringKrullDim S = 3)
    {u' v z' : S} (hspan' : Ideal.span {u', v, z'} = maximalIdeal S)
    {I_S : Ideal S} {f : S} (hf0 : f ≠ 0) (hord2 : 2 ≤ ordMax f)
    (hf_uz' : f ∈ Ideal.span {u', z'} ^ ordMax f)
    {f_B : (Ideal.span {u', z'}).affineBlowup u' (Localization.Away u')}
    (hf_eq : algebraMap S _ f = algebraMap S _ u' ^ ordMax f * f_B)
    {q Q : Ideal (I_S.affineBlowup u' (Localization.Away u'))} [q.IsPrime] [Q.IsPrime]
    (hqQ : q ≤ Q)
    (eB : I_S.affineBlowup u' (Localization.Away u') ≃+*
      (Ideal.span {u', z'}).affineBlowup u' (Localization.Away u'))
    (hq_over_M : (q.map eB.toRingHom).comap (algebraMap S _) = Ideal.span {u', z'})
    (hQ_over_M : (Q.map eB.toRingHom).comap (algebraMap S _) = maximalIdeal S)
    (hdim_q : have _ : (q.map eB.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv eB
      ringKrullDim (Localization.AtPrime (q.map eB.toRingHom)) = 2)
    (hord_q : have _ : (q.map eB.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv eB
      ordMax (algebraMap _ (Localization.AtPrime (q.map eB.toRingHom)) f_B) = ordMax f)
    {J : Ideal R} (e_st : R ≃+* Localization.AtPrime Q)
    (hJ : J.map e_st.toRingHom = q.map (algebraMap _ (Localization.AtPrime Q))) :
    IsRegularLocalRing (R ⧸ J) := by
  have _ : (q.map eB.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv eB
  have _ : (Q.map eB.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv eB
  have hreg_M := curveBlowup_dim3_equimultiple_section_regular hdimy hspan' hf0 (by omega)
    hf_uz' hf_eq (q.map eB.toRingHom) (Q.map eB.toRingHom) (Ideal.map_mono hqQ)
    hq_over_M hQ_over_M hdim_q hord_q
  exact isRegularLocalRing_quotient_of_two_equivs e_st hJ eB hreg_M

/-- Identify `ordMax` of the curve-blowup strict transform `f_B` at `q.map eB` with
`multAt H' η'`. -/
private theorem curveBlowup_chart_ordMax {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (I : W.IdealSheafData) [IsRegular I.subscheme]
    (hI : I.comap ι ≠ ⊥) {y : W}
    (hdimy : ringKrullDim (W.presheaf.stalk y) = 3)
    {u' v z' : W.presheaf.stalk y}
    (hspan' : Ideal.span {u', v, z'} = maximalIdeal (W.presheaf.stalk y))
    (hIy' : I.stalkIdeal y = Ideal.span {u', z'})
    {f : W.presheaf.stalk y} (hf : ι.ker.stalkIdeal y = Ideal.span {f})
    (hf_prime : (Ideal.span {f}).IsPrime)
    {f_B : (Ideal.span {u', z'}).affineBlowup u' (Localization.Away u')}
    (hf_eq : algebraMap _ _ f = algebraMap _ _ u' ^ ordMax f * f_B)
    {η' : I.blowup} (hη'_range : η' ∈ Set.range (I.blowupMap ι))
    (hu' : u' ∈ I.stalkIdeal y)
    (q : PrimeSpectrum ((I.stalkIdeal y).affineBlowup u' (Localization.Away u')))
    (hψq : (affineBlowupι (Localization.Away u') hu' ≫ blowupStalkChart I y) q = η') :
    let eB := affineBlowupEquivOfEq' hIy' u'
    have _ : q.asIdeal.IsPrime := q.2
    have _ : (q.asIdeal.map eB.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv eB
    ordMax (algebraMap _ (Localization.AtPrime (q.asIdeal.map eB.toRingHom)) f_B) =
      multAt (H.strictTransform I hI) η' := by
  subst hψq
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ := H.isClosedImmersion
  have _ := H.isIntegralX
  let H' := H.strictTransform I hI
  have _ := H'.isNoetherianW
  have _ := H'.isRegularW
  have _ := H'.isIntegralX
  have _ := H'.isClosedImmersion
  let ψ := affineBlowupι (Localization.Away u') hu' ≫ blowupStalkChart I y
  have _ : IsRegularLocalRing (W.presheaf.stalk y) := H.isRegularW.isRegularLocalRing_stalk y
  have _ : IsRegularLocalRing (I.blowup.presheaf.stalk (ψ q)) :=
    H'.isRegularW.isRegularLocalRing_stalk (ψ q)
  have _ : q.asIdeal.IsPrime := q.2
  have _ : ((I.blowupMap ι).ker.stalkIdeal (ψ q)).IsPrime :=
    isPrime_stalkIdeal_of_mem_range (I.blowupMap ι) hη'_range
  have hf0 : f ≠ 0 := fun h0 ↦ H.ker_stalkIdeal_ne_bot y (by rw [hf, h0, Ideal.span_singleton_zero])
  obtain ⟨f', hf'⟩ := H'.locallyPrincipal (ψ q)
  have hf'0 : f' ≠ 0 := fun h0 ↦
    H'.ker_stalkIdeal_ne_bot (ψ q) (by rw [hf', h0, Ideal.span_singleton_zero])
  have hJT_I := stalkIdeal_strictTransform_affineBlowup_eq ι I y hu' q
  rw [hf] at hJT_I
  rw [multAt_eq_ordMax H' (ψ q) hf']
  exact affineBlowup_ordMax_of_two_equivs
    (Ideal.span_le.mpr (by
      rintro x (rfl | rfl) <;> exact hspan' ▸ Ideal.subset_span (by simp)))
    (Ideal.subset_span (by simp))
    (notMem_maximalIdeal_sq_of_span_three hdimy hspan')
    (isRegularRing_curveBlowup_u hdimy hspan') (isPrime_span_u_curveBlowup hdimy hspan')
    hf0 hf_prime hf_eq (affineBlowupEquivOfEq' hIy' u')
    (affineBlowupEquivOfEq'_val hIy' u') (blowupStalkChartAffineEquiv I y hu' q) hf' hf'0 hJT_I

/-- Chart-local regularity step for `curveBlowup_exceptional_curve_regular`: on the `u'`-chart
over a closed point `y ∈ closure {η}`, shows that `closure {η'}` is regular at `w' = ψ Q`. -/
private theorem curveBlowup_chart_section_regular {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (I : W.IdealSheafData) [IsRegular I.subscheme]
    (hI : I.comap ι ≠ ⊥) {m : ℕ} (hm : 2 ≤ m) {η y : W}
    (hsp_base : η ⤳ y) (hdimy : ringKrullDim (W.presheaf.stalk y) = 3)
    {u' v z' : W.presheaf.stalk y}
    (hspan' : Ideal.span {u', v, z'} = maximalIdeal (W.presheaf.stalk y))
    (hIy' : I.stalkIdeal y = Ideal.span {u', z'})
    (hp_eq : I.stalkIdeal y =
      (maximalIdeal (W.presheaf.stalk η)).comap (W.presheaf.stalkSpecializes hsp_base).hom)
    {f : W.presheaf.stalk y} (hf : ι.ker.stalkIdeal y = Ideal.span {f})
    (hf_prime : (Ideal.span {f}).IsPrime) (hf_uz' : f ∈ Ideal.span {u', z'} ^ ordMax f)
    (hord_f : ordMax f = m) {η' w' : I.blowup}
    (hη'_co : Order.coheight η' = 2) (hη'_mult : multAt (H.strictTransform I hI) η' = m)
    (hη'_range : η' ∈ Set.range (I.blowupMap ι)) (hπ : I.blowupToBase η' = η)
    (hsp : η' ⤳ w') (hw'_base : I.blowupToBase w' = y)
    (hu' : u' ∈ I.stalkIdeal y)
    (Q : Spec (.of ((I.stalkIdeal y).affineBlowup u' (Localization.Away u'))))
    (hψQ : (affineBlowupι (Localization.Away u') hu' ≫ blowupStalkChart I y) Q = w') :
    IsRegularLocalRing (I.blowup.presheaf.stalk w' ⧸
      (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({η'} : Set I.blowup), isClosed_closure⟩).stalkIdeal w') := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ := H.isClosedImmersion
  have _ := H.isIntegralX
  let S := W.presheaf.stalk y
  have _ : IsRegularLocalRing S := H.isRegularW.isRegularLocalRing_stalk y
  have hf0 : f ≠ 0 := fun h0 ↦ H.ker_stalkIdeal_ne_bot y (by rw [hf, h0, Ideal.span_singleton_zero])
  let B_I := (I.stalkIdeal y).affineBlowup u' (Localization.Away u')
  let B_M := (Ideal.span {u', z'}).affineBlowup u' (Localization.Away u')
  let eB : B_I ≃+* B_M := affineBlowupEquivOfEq' hIy' u'
  let ψ_sch : Spec (.of B_I) ⟶ I.blowup :=
    affineBlowupι (Localization.Away u') hu' ≫ blowupStalkChart I y
  have hiso_ψ : IsIso (ψ_sch.stalkMap Q) := by
    dsimp only [ψ_sch]; rw [Scheme.Hom.stalkMap_comp]
    exact isIso_comp_of (isIso_stalkMap_blowupStalkChart I y _) inferInstance
  obtain ⟨q, hq_prime, hqQ, hψq, hmap_stalk⟩ :=
    exists_prime_le_of_specializes_of_isIso_stalkMap ψ_sch Q (hψQ.symm ▸ hsp)
  have _ : q.IsPrime := hq_prime
  have _ : Q.asIdeal.IsPrime := Q.2
  have _ : (q.map eB.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv eB
  have _ : (Q.asIdeal.map eB.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv eB
  have hcomp_base : ψ_sch ≫ I.blowupToBase =
      Spec.map (CommRingCat.ofHom (algebraMap S B_I)) ≫ W.fromSpecStalk y := by
    dsimp only [ψ_sch]
    rw [Category.assoc, blowupStalkChart_comp_blowupToBase, ← Category.assoc,
      toSpecCoeff_reesAlgebra, affineBlowupι_toSpecZero]
  have hfrom_inj : Function.Injective (W.fromSpecStalk y) :=
    (W.fromSpecStalk y).isEmbedding.injective
  have hQ_over_I : Q.asIdeal.comap (algebraMap S B_I) = maximalIdeal S := by
    have hpt : W.fromSpecStalk y (Spec.map (CommRingCat.ofHom (algebraMap S B_I)) Q) =
        W.fromSpecStalk y (closedPoint S) := by
      rw [Scheme.fromSpecStalk_closedPoint]
      change (Spec.map (CommRingCat.ofHom (algebraMap S B_I)) ≫ W.fromSpecStalk y) Q = y
      rw [← hcomp_base]; change I.blowupToBase (ψ_sch Q) = y; rw [hψQ, hw'_base]
    exact congrArg PrimeSpectrum.asIdeal (hfrom_inj hpt)
  have hq_over_I : q.comap (algebraMap S B_I) = I.stalkIdeal y := by
    have _ : (I.stalkIdeal y).IsPrime := hp_eq ▸ (maximalIdeal.isMaximal _).isPrime.comap _
    have hpt : (Spec.map (CommRingCat.ofHom (algebraMap S B_I)) ≫ W.fromSpecStalk y)
        ⟨q, hq_prime⟩ = η := by
      rw [← hcomp_base]; change I.blowupToBase (ψ_sch ⟨q, hq_prime⟩) = η; rw [hψq, hπ]
    have hfrom_p : W.fromSpecStalk y ⟨I.stalkIdeal y, inferInstance⟩ = η := by
      have hsp_eq := congrArg (fun g : Spec (W.presheaf.stalk η) ⟶ W ↦
        g (closedPoint (W.presheaf.stalk η)))
        (Scheme.SpecMap_stalkSpecializes_fromSpecStalk hsp_base)
      rw [Scheme.fromSpecStalk_closedPoint] at hsp_eq
      have hp_spec : Spec.map (W.presheaf.stalkSpecializes hsp_base)
          (closedPoint (W.presheaf.stalk η)) = ⟨I.stalkIdeal y, inferInstance⟩ :=
        PrimeSpectrum.ext hp_eq.symm
      rw [← hp_spec]; exact hsp_eq
    exact congrArg PrimeSpectrum.asIdeal (hfrom_inj (hpt.trans hfrom_p.symm))
  have hQ_over_M : (Q.asIdeal.map eB.toRingHom).comap (algebraMap S B_M) = maximalIdeal S := by
    ext r; simp only [Ideal.mem_comap]
    have hr : r ∈ maximalIdeal S ↔ algebraMap S B_I r ∈ Q.asIdeal := by rw [← hQ_over_I]; rfl
    rw [hr, ← affineBlowupEquivOfEq'_algebraMap hIy' u' r]
    exact ⟨fun h ↦ by
      obtain ⟨b, hb, heq⟩ := (Ideal.mem_map_iff_of_surjective eB.toRingHom eB.surjective).mp h
      exact eB.injective heq ▸ hb, fun h ↦ Ideal.mem_map_of_mem eB.toRingHom h⟩
  have hq_over_M : (q.map eB.toRingHom).comap (algebraMap S B_M) = Ideal.span {u', z'} := by
    ext r; simp only [Ideal.mem_comap]
    have hr : r ∈ Ideal.span {u', z'} ↔ algebraMap S B_I r ∈ q := by
      rw [← hIy', ← hq_over_I]; rfl
    rw [hr, ← affineBlowupEquivOfEq'_algebraMap hIy' u' r]
    exact ⟨fun h ↦ by
      obtain ⟨b, hb, heq⟩ := (Ideal.mem_map_iff_of_surjective eB.toRingHom eB.surjective).mp h
      exact eB.injective heq ▸ hb, fun h ↦ Ideal.mem_map_of_mem eB.toRingHom h⟩
  have hdim_q : ringKrullDim (Localization.AtPrime (q.map eB.toRingHom)) = 2 := by
    let eTot : I.blowup.presheaf.stalk (ψ_sch ⟨q, hq_prime⟩) ≃+*
        Localization.AtPrime (q.map eB.toRingHom) :=
      (blowupStalkChartAffineEquiv I y hu' ⟨q, hq_prime⟩).trans (locAtPrimeEquiv eB q)
    rw [← ringKrullDim_eq_of_ringEquiv eTot, hψq, ringKrullDim_stalk_eq_coheight, hη'_co]; rfl
  obtain ⟨f_B, hf_eq, _⟩ := existsUnique_strictTransform_curveBlowup_u hf_uz'
  have hord_q : ordMax (algebraMap B_M (Localization.AtPrime (q.map eB.toRingHom)) f_B) =
      ordMax f :=
    (curveBlowup_chart_ordMax H I hI hdimy hspan' hIy' hf hf_prime hf_eq hη'_range hu'
      ⟨q, hq_prime⟩ hψq).trans (hη'_mult.trans hord_f.symm)
  rw [← hψQ]
  exact isRegular_curveBlowup_of_two_equivs hdimy hspan' hf0 (by omega) hf_uz' hf_eq hqQ eB
    hq_over_M hQ_over_M hdim_q hord_q _ hmap_stalk

/-- Regularity of any exceptional equimultiple curve `η'` lying over a regular equimultiple curve
`η` under the blowup along `I = vanishingIdeal (closure {η})`. -/
private theorem curveBlowup_exceptional_curve_regular {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (hEq3 : EquidimThree W) {m : ℕ} (hm : 2 ≤ m)
    (hmax : ∀ w : W, multAt H w ≤ m) {η : W} (hη : η ∈ equimultipleCurves H m)
    (hreg : IsRegularCurve W η) :
    let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩
    have _ : IsRegular I.subscheme := (isRegularCurve_iff_isRegular W η).mp hreg
    have hI : I.comap ι ≠ ⊥ := vanishingIdeal_curve_comap_ne_bot H hη.2
    ∀ η' ∈ equimultipleCurves (H.strictTransform I hI) m,
      I.blowupToBase η' = η → IsRegularCurve I.blowup η' := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ := H.isClosedImmersion
  have _ := H.isIntegralX
  intro I _ hI η' hη' hπ
  let H' := H.strictTransform I hI
  have _ := H'.isNoetherianW
  have _ := H'.isRegularW
  obtain ⟨hperm, hstrict⟩ := regularCurve_stalk_props H hmax hη hreg
  rw [isRegularCurve_iff_forall_ne]
  intro w' hw'_cl hw'_ne
  have hsp : η' ⤳ w' := specializes_iff_mem_closure.mpr hw'_cl
  have ⟨_, _, hw'_closed, _⟩ :=
    coheight_and_dim_quotient_of_specializes_curve H'.dimW hη'.2 hsp hw'_ne
  let y := I.blowupToBase w'
  have hsp_base : η ⤳ y := hπ ▸ hsp.map I.blowupToBase.continuous
  have hy_cl : y ∈ closure ({η} : Set W) := specializes_iff_mem_closure.mp hsp_base
  have hy_closed : IsClosed ({y} : Set W) := by
    simpa [Set.image_singleton] using (isClosedMap_blowupToBase I) {w'} hw'_closed
  have hy_ne : y ≠ η := fun heq ↦ by
    have hdim3 : ringKrullDim (W.presheaf.stalk y) = 3 := hEq3 y hy_closed
    rw [heq, ringKrullDim_stalk_eq_coheight, hη.2] at hdim3
    exact absurd hdim3 (by decide)
  obtain ⟨hdimy, _, ⟨u, v, z, hspan, hIy⟩, hfp⟩ := hstrict y hy_cl hy_ne
  obtain ⟨f, hf⟩ := H.locallyPrincipal y
  obtain ⟨hf_Im, hord_f⟩ := hfp hf
  have hη'_range : η' ∈ Set.range (I.blowupMap ι) :=
    equimultipleLocus_subset_range H' (by omega : 1 ≤ m) hη'.1
  have hy_range : y ∈ Set.range ι := by
    obtain ⟨z', hz'⟩ := hη'_range
    have hη_range : η ∈ Set.range ι := by
      refine ⟨(I.comap ι).blowupToBase z', ?_⟩
      change ((I.comap ι).blowupToBase ≫ ι) z' = η
      rw [← I.blowupMap_blowupToBase]
      change I.blowupToBase (I.blowupMap ι z') = η
      rw [hz', hπ]
    exact (ι.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr hη_range)) hy_cl
  have hf_prime : (Ideal.span {f}).IsPrime := hf ▸ isPrime_stalkIdeal_of_mem_range ι hy_range
  have hmult_eq : multAt H' η' = m := by
    have hle := (hπ ▸ multAt_strictTransform_le_of_isRegular_subscheme H I hI hperm η').trans
      (hmax η)
    have hge : m ≤ multAt H' η' := hη'.1
    omega
  have hp_eq : I.stalkIdeal y =
      (maximalIdeal (W.presheaf.stalk η)).comap (W.presheaf.stalkSpecializes hsp_base).hom :=
    stalkIdeal_vanishingIdeal_closure_singleton_of_specializes hsp_base
  obtain ⟨u₀, hu₀, -⟩ :=
    exists_blowupStalkChart_eq_of_blowupToBase_eq I y (rfl : I.blowupToBase w' = y)
  have hs_span : Ideal.span (Set.range (pairTuple u z)) = I.stalkIdeal y := by
    rw [hIy]; congr 1; ext a
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
      IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    change (u = a ∨ z = a) ↔ (a = u ∨ a = z); tauto
  obtain ⟨k, Q₀, hQk⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_opensRange_affineBlowupι (I := I.stalkIdeal y) hs_span).ge
      (show u₀ ∈ (⊤ : (Proj (grade (I.stalkIdeal y))).Opens) from trivial))
  match k, Q₀, hQk with
  | 0, Q₀, hQk =>
    let Q' : Spec (.of ((I.stalkIdeal y).affineBlowup u (Localization.Away u))) := Q₀
    exact curveBlowup_chart_section_regular H I hI hm hsp_base hdimy hspan hIy hp_eq hf hf_prime
      (by rw [hord_f, ← hIy]; exact hf_Im) hord_f hη'.2 hmult_eq hη'_range hπ hsp rfl
      (hIy ▸ Ideal.subset_span (by simp)) Q' (by
        change blowupStalkChart I y (affineBlowupι (Localization.Away u) _ Q') = w'
        exact (congrArg (blowupStalkChart I y) hQk).trans hu₀)
  | 1, Q₀, hQk =>
    let Q' : Spec (.of ((I.stalkIdeal y).affineBlowup z (Localization.Away z))) := Q₀
    have hspan_sw : Ideal.span {z, v, u} = maximalIdeal (W.presheaf.stalk y) := by
      rw [← hspan]; congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hIy_sw : I.stalkIdeal y = Ideal.span {z, u} := by
      rw [hIy]; congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact curveBlowup_chart_section_regular H I hI hm hsp_base hdimy hspan_sw hIy_sw hp_eq hf
      hf_prime (by rw [hord_f, ← hIy_sw]; exact hf_Im) hord_f hη'.2 hmult_eq hη'_range hπ hsp rfl
      (hIy ▸ Ideal.subset_span (by simp)) Q' (by
        change blowupStalkChart I y (affineBlowupι (Localization.Away z) _ Q') = w'
        exact (congrArg (blowupStalkChart I y) hQk).trans hu₀)

/-- Chart fiber classification at the generic point `η` of a blown-up regular curve: extracts the
linear root `α` on an affine chart `a ∈ {x, y}` over `η`. -/
private theorem dim2_chart_classification_of_stalk {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (I : W.IdealSheafData) [IsRegular I.subscheme]
    (hI : I.comap ι ≠ ⊥) {m : ℕ} (hm : 2 ≤ m) (hmax : ∀ w : W, multAt H w ≤ m)
    (hperm : ∀ w ∈ (I.support : Set W), ι.ker.stalkIdeal w ≤ I.stalkIdeal w ^ multAt H w)
    {η : W} (hη : η ∈ equimultipleCurves H m)
    (hIη : I.stalkIdeal η = maximalIdeal (W.presheaf.stalk η))
    (hdimR : ringKrullDim (W.presheaf.stalk η) = 2)
    {a b : W.presheaf.stalk η} (hab : Ideal.span {a, b} = maximalIdeal (W.presheaf.stalk η))
    (ha_I : a ∈ I.stalkIdeal η)
    {f : W.presheaf.stalk η} (hf : ι.ker.stalkIdeal η = Ideal.span {f})
    {f_Ba : (maximalIdeal (W.presheaf.stalk η)).affineBlowup a (Localization.Away a)}
    (hfa : algebraMap (W.presheaf.stalk η) _ f = algebraMap _ _ a ^ ordMax f * f_Ba)
    {η' : I.blowup} (hη' : η' ∈ equimultipleCurves (H.strictTransform I hI) m)
    (hπ : I.blowupToBase η' = η)
    (q : Spec (.of ((I.stalkIdeal η).affineBlowup a (Localization.Away a))))
    (hψq : (affineBlowupι (Localization.Away a) ha_I ≫ blowupStalkChart I η) q = η') :
    let R := W.presheaf.stalk η
    have _ : IsRegularLocalRing R := H.isRegularW.isRegularLocalRing_stalk η
    ∃ α c₀ : ResidueField R, c₀ ≠ 0 ∧
      (q.asIdeal.map (affineBlowupEquivOfEq' hIη a).toRingHom).map
        (pointBlowupDim2FiberHom hdimR hab) =
          Ideal.span {Polynomial.X - Polynomial.C α} ∧
      pointBlowupDim2FiberHom hdimR hab f_Ba =
        Polynomial.C c₀ * (Polynomial.X - Polynomial.C α) ^ ordMax f ∧
      RingHom.ker (pointBlowupDim2FiberHom hdimR hab) ≤
        q.asIdeal.map (affineBlowupEquivOfEq' hIη a).toRingHom := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ := H.isClosedImmersion
  have _ := H.isIntegralX
  let H' := H.strictTransform I hI
  have _ := H'.isNoetherianW
  have _ := H'.isRegularW
  have _ := H'.isIntegralX
  have _ := H'.isClosedImmersion
  let R := W.presheaf.stalk η
  have _ : IsRegularLocalRing R := H.isRegularW.isRegularLocalRing_stalk η
  let B_I := (I.stalkIdeal η).affineBlowup a (Localization.Away a)
  let B_M := (maximalIdeal R).affineBlowup a (Localization.Away a)
  let eB : B_I ≃+* B_M := affineBlowupEquivOfEq' hIη a
  have _ : q.asIdeal.IsPrime := q.2
  have _ : (q.asIdeal.map eB.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv eB
  have hf0 : f ≠ 0 := fun h0 ↦ H.ker_stalkIdeal_ne_bot η (by rw [hf, h0, Ideal.span_singleton_zero])
  have hord_f : ordMax f = m := by
    rw [← multAt_eq_ordMax H η hf]; exact le_antisymm (hmax η) hη.1
  have hη_range : η ∈ Set.range ι := equimultipleLocus_subset_range H (by omega : 1 ≤ m) hη.1
  have hf_prime : (Ideal.span {f}).IsPrime := hf ▸ isPrime_stalkIdeal_of_mem_range ι hη_range
  have hq_over_I : q.asIdeal.comap (algebraMap R B_I) = maximalIdeal R := by
    let ψ := affineBlowupι (Localization.Away a) ha_I ≫ blowupStalkChart I η
    have hcomp_base : ψ ≫ I.blowupToBase =
        Spec.map (CommRingCat.ofHom (algebraMap R B_I)) ≫ W.fromSpecStalk η := by
      dsimp only [ψ]
      rw [Category.assoc, blowupStalkChart_comp_blowupToBase, ← Category.assoc,
        toSpecCoeff_reesAlgebra, affineBlowupι_toSpecZero]
    have hpt : W.fromSpecStalk η (Spec.map (CommRingCat.ofHom (algebraMap R B_I)) q) =
        W.fromSpecStalk η (closedPoint R) := by
      rw [Scheme.fromSpecStalk_closedPoint]
      change (Spec.map (CommRingCat.ofHom (algebraMap R B_I)) ≫ W.fromSpecStalk η) q = η
      rw [← hcomp_base]; change I.blowupToBase (ψ q) = η; rw [hψq, hπ]
    exact congrArg PrimeSpectrum.asIdeal ((W.fromSpecStalk η).isEmbedding.injective hpt)
  have hq_over_M : (q.asIdeal.map eB.toRingHom).comap (algebraMap R B_M) = maximalIdeal R := by
    ext r; simp only [Ideal.mem_comap]
    have hr : r ∈ maximalIdeal R ↔ algebraMap R B_I r ∈ q.asIdeal := by rw [← hq_over_I]; rfl
    rw [hr, ← affineBlowupEquivOfEq'_algebraMap hIη a r]
    exact ⟨fun h ↦ by
      obtain ⟨t, ht, heq⟩ := (Ideal.mem_map_iff_of_surjective eB.toRingHom eB.surjective).mp h
      exact eB.injective heq ▸ ht, fun h ↦ Ideal.mem_map_of_mem eB.toRingHom h⟩
  have hdim_q : ringKrullDim (Localization.AtPrime (q.asIdeal.map eB.toRingHom)) = 2 := by
    let eTot : I.blowup.presheaf.stalk ((affineBlowupι (Localization.Away a) ha_I ≫
        blowupStalkChart I η) q) ≃+* Localization.AtPrime (q.asIdeal.map eB.toRingHom) :=
      (blowupStalkChartAffineEquiv I η ha_I q).trans (locAtPrimeEquiv eB q.asIdeal)
    rw [← ringKrullDim_eq_of_ringEquiv eTot, hψq, ringKrullDim_stalk_eq_coheight, hη'.2]; rfl
  have hmult_eq : multAt H' η' = ordMax f := by
    have hle := (hπ ▸ multAt_strictTransform_le_of_isRegular_subscheme H I hI hperm η').trans
      (hmax η)
    have hge : m ≤ multAt H' η' := hη'.1
    omega
  have hord_q : ordMax (algebraMap B_M (Localization.AtPrime (q.asIdeal.map eB.toRingHom)) f_Ba) =
      ordMax f := by
    rw [← hmult_eq]; subst hψq
    let ψ := affineBlowupι (Localization.Away a) ha_I ≫ blowupStalkChart I η
    have _ : IsRegularLocalRing (I.blowup.presheaf.stalk (ψ q)) :=
      H'.isRegularW.isRegularLocalRing_stalk (ψ q)
    have hη'_range := equimultipleLocus_subset_range H' (by omega : 1 ≤ m) hη'.1
    have _ : ((I.blowupMap ι).ker.stalkIdeal (ψ q)).IsPrime :=
      isPrime_stalkIdeal_of_mem_range (I.blowupMap ι) hη'_range
    obtain ⟨f', hf'⟩ := H'.locallyPrincipal (ψ q)
    have hf'0 : f' ≠ 0 := fun h0 ↦
      H'.ker_stalkIdeal_ne_bot (ψ q) (by rw [hf', h0, Ideal.span_singleton_zero])
    have hJT_I := stalkIdeal_strictTransform_affineBlowup_eq ι I η ha_I q
    rw [hf] at hJT_I
    rw [multAt_eq_ordMax H' (ψ q) hf']
    obtain ⟨hregB, hprime_a⟩ := isRegular_and_isPrime_span_dim2_pointBlowup hdimR hab
    exact affineBlowup_ordMax_of_two_equivs le_rfl (hab ▸ Ideal.subset_span (by simp))
      (notMem_maximalIdeal_sq_of_span_two hdimR hab) hregB hprime_a
      hf0 hf_prime hfa eB (affineBlowupEquivOfEq'_val hIη a)
      (blowupStalkChartAffineEquiv I η ha_I q) hf' hf'0 hJT_I
  obtain ⟨α, c₀, _, hc₀, _, hmap_eq, hf_eq', _⟩ :=
    pointBlowup_dim2_chart_classification hdimR hab hf0 (by omega) hfa
      (q.asIdeal.map eB.toRingHom) hq_over_M hdim_q hord_q
  refine ⟨α, c₀, hc₀, hmap_eq, hf_eq', ?_⟩
  rw [pointBlowupDim2FiberHom_ker hdimR hab, Ideal.span_singleton_le_iff_mem]
  have ha_m : a ∈ maximalIdeal R := hab ▸ Ideal.subset_span (by simp)
  rw [← affineBlowupEquivOfEq'_algebraMap hIη a a]
  exact Ideal.mem_map_of_mem eB.toRingHom (by rw [← hq_over_I] at ha_m; exact ha_m)

/-- Uniqueness of the exceptional equimultiple curve over `η` under a regular-curve blowup. -/
private theorem curveBlowup_exceptional_curve_unique {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) {m : ℕ} (hm : 2 ≤ m)
    (hmax : ∀ w : W, multAt H w ≤ m) {η : W} (hη : η ∈ equimultipleCurves H m)
    (hreg : IsRegularCurve W η) :
    let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩
    have _ : IsRegular I.subscheme := (isRegularCurve_iff_isRegular W η).mp hreg
    have hI : I.comap ι ≠ ⊥ := vanishingIdeal_curve_comap_ne_bot H hη.2
    ∀ η₁' ∈ equimultipleCurves (H.strictTransform I hI) m,
      ∀ η₂' ∈ equimultipleCurves (H.strictTransform I hI) m,
      I.blowupToBase η₁' = η → I.blowupToBase η₂' = η → η₁' = η₂' := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ := H.isClosedImmersion
  have _ := H.isIntegralX
  intro I _ hI
  let H' := H.strictTransform I hI
  obtain ⟨hperm, _⟩ := regularCurve_stalk_props H hmax hη hreg
  let R := W.presheaf.stalk η
  have _ : IsRegularLocalRing R := H.isRegularW.isRegularLocalRing_stalk η
  have hdimR : ringKrullDim R = 2 := by rw [ringKrullDim_stalk_eq_coheight, hη.2]; rfl
  have hIη : I.stalkIdeal η = maximalIdeal R :=
    stalkIdeal_vanishingIdeal_closure_singleton_self η
  obtain ⟨x, y, hspan⟩ := exists_span_two_eq_maximalIdeal hdimR
  have hspan_swap : Ideal.span {y, x} = maximalIdeal R := by
    rw [← hspan]; congr 1; ext a; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm]
  obtain ⟨f, hf⟩ := H.locallyPrincipal η
  have hf0 : f ≠ 0 := fun h0 ↦ H.ker_stalkIdeal_ne_bot η (by rw [hf, h0, Ideal.span_singleton_zero])
  have hord_f : ordMax f = m := by
    rw [← multAt_eq_ordMax H η hf]; exact le_antisymm (hmax η) hη.1
  obtain ⟨f_Bx0, hfx0, _⟩ :=
    existsUnique_strictTransform_curveBlowup_u (hspan.symm ▸ mem_maximalIdeal_pow_ordMax hf0)
  obtain ⟨f_By0, hfy0, _⟩ :=
    existsUnique_strictTransform_curveBlowup_u (hspan_swap.symm ▸ mem_maximalIdeal_pow_ordMax hf0)
  let f_Bx : (maximalIdeal R).affineBlowup x (Localization.Away x) :=
    affineBlowupEquivOfEq' hspan x f_Bx0
  let f_By : (maximalIdeal R).affineBlowup y (Localization.Away y) :=
    affineBlowupEquivOfEq' hspan_swap y f_By0
  have hfx : algebraMap R _ f = algebraMap R _ x ^ ordMax f * f_Bx := by
    apply Subtype.ext
    simpa [f_Bx, affineBlowupEquivOfEq'_val] using congrArg Subtype.val hfx0
  have hfy : algebraMap R _ f = algebraMap R _ y ^ ordMax f * f_By := by
    apply Subtype.ext
    simpa [f_By, affineBlowupEquivOfEq'_val] using congrArg Subtype.val hfy0
  have hsame : ∀ {a b : R} (hab : Ideal.span {a, b} = maximalIdeal R) (ha_I : a ∈ I.stalkIdeal η)
      {f_Ba : (maximalIdeal R).affineBlowup a (Localization.Away a)}
      (_ : algebraMap R _ f = algebraMap R _ a ^ ordMax f * f_Ba)
      {η₁' η₂' : I.blowup} (_ : η₁' ∈ equimultipleCurves H' m) (_ : η₂' ∈ equimultipleCurves H' m)
      (_ : I.blowupToBase η₁' = η) (_ : I.blowupToBase η₂' = η)
      (q₁ q₂ : Spec (.of ((I.stalkIdeal η).affineBlowup a (Localization.Away a)))),
      (affineBlowupι (Localization.Away a) ha_I ≫ blowupStalkChart I η) q₁ = η₁' →
      (affineBlowupι (Localization.Away a) ha_I ≫ blowupStalkChart I η) q₂ = η₂' →
      η₁' = η₂' := by
    intro a b hab ha_I f_Ba hfa η₁' η₂' hη₁' hη₂' hπ₁ hπ₂ q₁ q₂ hψ₁ hψ₂
    obtain ⟨α₁, _, _, hmap₁, hf₁, hker₁⟩ :=
      dim2_chart_classification_of_stalk H I hI hm hmax hperm hη hIη hdimR hab ha_I hf hfa hη₁'
        hπ₁ q₁ hψ₁
    obtain ⟨α₂, c₂, hc₂, hmap₂, hf₂, hker₂⟩ :=
      dim2_chart_classification_of_stalk H I hI hm hmax hperm hη hIη hdimR hab ha_I hf hfa hη₂'
        hπ₂ q₂ hψ₂
    have hα_eq : α₁ = α₂ := by
      have hev := congrArg (Polynomial.eval α₁) (hf₁.symm.trans hf₂)
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, sub_self, zero_pow (by omega : ordMax f ≠ 0), mul_zero] at hev
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hev.symm).resolve_left hc₂))
    subst hα_eq
    let eB := affineBlowupEquivOfEq' hIη a
    have hsurj := pointBlowupDim2FiberHom_surjective hdimR hab
    have hqM_eq : q₁.asIdeal.map eB.toRingHom = q₂.asIdeal.map eB.toRingHom := by
      rw [← comap_map_of_surjective_ker_le hsurj hker₁,
        ← comap_map_of_surjective_ker_le hsurj hker₂, hmap₁, hmap₂]
    have hq_eq : q₁ = q₂ := PrimeSpectrum.ext <| by
      ext t
      have ht : eB t ∈ q₁.asIdeal.map eB.toRingHom ↔ eB t ∈ q₂.asIdeal.map eB.toRingHom := by
        rw [hqM_eq]
      simp only [Ideal.mem_map_iff_of_surjective eB.toRingHom eB.surjective] at ht
      exact ⟨fun h ↦ by obtain ⟨s, hs, hst⟩ := ht.mp ⟨t, h, rfl⟩; exact eB.injective hst ▸ hs,
        fun h ↦ by obtain ⟨s, hs, hst⟩ := ht.mpr ⟨t, h, rfl⟩; exact eB.injective hst ▸ hs⟩
    rw [← hψ₁, ← hψ₂, hq_eq]
  have hx_I : x ∈ I.stalkIdeal η := hIη ▸ hspan ▸ Ideal.subset_span (by simp)
  have hy_I : y ∈ I.stalkIdeal η := hIη ▸ hspan ▸ Ideal.subset_span (by simp)
  have hcross : ∀ {η_x η_y : I.blowup} (_ : η_x ∈ equimultipleCurves H' m)
      (_ : η_y ∈ equimultipleCurves H' m) (_ : I.blowupToBase η_x = η)
      (_ : I.blowupToBase η_y = η)
      (q_x : Spec (.of ((I.stalkIdeal η).affineBlowup x (Localization.Away x))))
      (q_y : Spec (.of ((I.stalkIdeal η).affineBlowup y (Localization.Away y)))),
      (affineBlowupι (Localization.Away x) hx_I ≫ blowupStalkChart I η) q_x = η_x →
      (affineBlowupι (Localization.Away y) hy_I ≫ blowupStalkChart I η) q_y = η_y →
      η_x = η_y := by
    intro η_x η_y hηx hηy hπx hπy q_x q_y hψx hψy
    obtain ⟨α, _, _, hmapx, hfx_eq, _⟩ :=
      dim2_chart_classification_of_stalk H I hI hm hmax hperm hη hIη hdimR hspan hx_I hf hfx hηx
        hπx q_x hψx
    obtain ⟨_, c₁, hc₁, _, hfy_eq, _⟩ :=
      dim2_chart_classification_of_stalk H I hI hm hmax hperm hη hIη hdimR hspan_swap hy_I hf hfy
        hηy hπy q_y hψy
    have hα_ne : α ≠ 0 :=
      pointBlowup_dim2_cross_chart_ne_zero hdimR hspan hf0 (by omega) hfx hfy hc₁ hfx_eq hfy_eq
    have hdiv_not : (⟨divBy y x, Ideal.divBy_mem_affineBlowup hy_I⟩ :
        (I.stalkIdeal η).affineBlowup x (Localization.Away x)) ∉ q_x.asIdeal := by
      intro hmem
      have hmemM : (⟨divBy y x, Ideal.divBy_mem_affineBlowup
          (hspan ▸ Ideal.subset_span (by simp))⟩ :
          (maximalIdeal R).affineBlowup x (Localization.Away x)) ∈
          q_x.asIdeal.map (affineBlowupEquivOfEq' hIη x).toRingHom := by
        have heq : affineBlowupEquivOfEq' hIη x ⟨divBy y x, Ideal.divBy_mem_affineBlowup hy_I⟩ =
            ⟨divBy y x, Ideal.divBy_mem_affineBlowup (hspan ▸ Ideal.subset_span (by simp))⟩ :=
          Subtype.ext (affineBlowupEquivOfEq'_val hIη x _)
        rw [← heq]; exact Ideal.mem_map_of_mem _ hmem
      have hX_mem : Polynomial.X ∈ Ideal.span {Polynomial.X - Polynomial.C α} := by
        rw [← hmapx, ← pointBlowupDim2FiberHom_divBy hdimR hspan]
        exact Ideal.mem_map_of_mem _ hmemM
      obtain ⟨P, hP⟩ := Ideal.mem_span_singleton.mp hX_mem
      have hev := congrArg (Polynomial.eval α) hP
      simp only [Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
        sub_self, zero_mul] at hev
      exact hα_ne hev
    obtain ⟨q_x', hqx'⟩ := (mem_range_affineBlowupι_iff hx_I hy_I q_x).mpr hdiv_not
    exact hsame hspan_swap hy_I hfy hηx hηy hπx hπy q_x' q_y
      (by change blowupStalkChart I η (affineBlowupι (Localization.Away y) hy_I q_x') = η_x
          rw [hqx']; exact hψx) hψy
  intro η₁' hη₁' η₂' hη₂' hπ₁ hπ₂
  have hs_span : Ideal.span (Set.range (pairTuple x y)) = I.stalkIdeal η := by
    rw [hIη, ← hspan]; congr 1; ext a
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
      IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    change (x = a ∨ y = a) ↔ (a = x ∨ a = y); tauto
  obtain ⟨u₁, hu₁, -⟩ := exists_blowupStalkChart_eq_of_blowupToBase_eq I η hπ₁
  obtain ⟨u₂, hu₂, -⟩ := exists_blowupStalkChart_eq_of_blowupToBase_eq I η hπ₂
  obtain ⟨k₁, q₁, hq₁⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_opensRange_affineBlowupι (I := I.stalkIdeal η) hs_span).ge
      (show u₁ ∈ (⊤ : (Proj (grade (I.stalkIdeal η))).Opens) from trivial))
  obtain ⟨k₂, q₂, hq₂⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_opensRange_affineBlowupι (I := I.stalkIdeal η) hs_span).ge
      (show u₂ ∈ (⊤ : (Proj (grade (I.stalkIdeal η))).Opens) from trivial))
  match k₁, q₁, hq₁, k₂, q₂, hq₂ with
  | 0, q₁, hq₁, 0, q₂, hq₂ =>
    exact hsame hspan hx_I hfx hη₁' hη₂' hπ₁ hπ₂ q₁ q₂
      ((congrArg (blowupStalkChart I η) hq₁).trans hu₁)
      ((congrArg (blowupStalkChart I η) hq₂).trans hu₂)
  | 1, q₁, hq₁, 1, q₂, hq₂ =>
    exact hsame hspan_swap hy_I hfy hη₁' hη₂' hπ₁ hπ₂ q₁ q₂
      ((congrArg (blowupStalkChart I η) hq₁).trans hu₁)
      ((congrArg (blowupStalkChart I η) hq₂).trans hu₂)
  | 0, q₁, hq₁, 1, q₂, hq₂ =>
    exact hcross hη₁' hη₂' hπ₁ hπ₂ q₁ q₂
      ((congrArg (blowupStalkChart I η) hq₁).trans hu₁)
      ((congrArg (blowupStalkChart I η) hq₂).trans hu₂)
  | 1, q₁, hq₁, 0, q₂, hq₂ =>
    exact (hcross hη₂' hη₁' hπ₂ hπ₁ q₂ q₁
      ((congrArg (blowupStalkChart I η) hq₂).trans hu₂)
      ((congrArg (blowupStalkChart I η) hq₁).trans hu₁)).symm

/-- **Regular-curve blowup regularity and uniqueness**: blowing up a regular equimultiple curve `η`
of maximum multiplicity `m ≥ 2` creates no vertical equimultiple curve over closed points of
`closure {η}`, at most one exceptional equimultiple curve `η'` over `η`, and every such `η'` is
regular. -/
theorem curveBlowup_exceptional_curves_regular {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (hEq3 : EquidimThree W) {m : ℕ} (hm : 2 ≤ m)
    (hmax : ∀ w : W, multAt H w ≤ m) {η : W} (hη : η ∈ equimultipleCurves H m)
    (hreg : IsRegularCurve W η) :
    let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩
    have _ : IsRegular I.subscheme := (isRegularCurve_iff_isRegular W η).mp hreg
    have hI : I.comap ι ≠ ⊥ := vanishingIdeal_curve_comap_ne_bot H hη.2
    let H' := H.strictTransform I hI
    (∀ η' ∈ equimultipleCurves H' m, I.blowupToBase η' ∈ closure ({η} : Set W) →
      I.blowupToBase η' = η ∧ IsRegularCurve I.blowup η') ∧
    (∀ η₁' ∈ equimultipleCurves H' m, ∀ η₂' ∈ equimultipleCurves H' m,
      I.blowupToBase η₁' = η → I.blowupToBase η₂' = η → η₁' = η₂') := by
  refine ⟨fun η' hη' hmem ↦ ?_,
    curveBlowup_exceptional_curve_unique H hm hmax hη hreg⟩
  have hπ := curveBlowup_no_vertical_equimultipleCurve H hm hmax hη hreg η' hη' hmem
  exact ⟨hπ, curveBlowup_exceptional_curve_regular H hEq3 hm hmax hη hreg η' hη' hπ⟩

/-- **Regular-curve blowup preserves `AllEquimultipleCurvesRegular`**: blowing up any regular
equimultiple curve `η ∈ equimultipleCurves H m` preserves `multAt ≤ m`, `EquidimThree`, and
`AllEquimultipleCurvesRegular _ m`. -/
theorem regularCurveBlowup_preserves_allEquimultipleCurvesRegular {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (hEq3 : EquidimThree W) {m : ℕ} (hm : 2 ≤ m)
    (hmax : ∀ w : W, multAt H w ≤ m) (hall : AllEquimultipleCurvesRegular H m)
    {η : W} (hη : η ∈ equimultipleCurves H m) :
    let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩
    have _ : IsRegular I.subscheme := (isRegularCurve_iff_isRegular W η).mp (hall η hη)
    have hI : I.comap ι ≠ ⊥ := vanishingIdeal_curve_comap_ne_bot H hη.2
    let H' := H.strictTransform I hI
    (∀ w' : I.blowup, multAt H' w' ≤ m) ∧
    EquidimThree I.blowup ∧
    AllEquimultipleCurvesRegular H' m := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have hreg := hall η hη
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩
  have _ : IsRegular I.subscheme := (isRegularCurve_iff_isRegular W η).mp hreg
  have hI : I.comap ι ≠ ⊥ := vanishingIdeal_curve_comap_ne_bot H hη.2
  let H' := H.strictTransform I hI
  obtain ⟨hperm, _⟩ := regularCurve_stalk_props H hmax hη hreg
  refine ⟨fun w' ↦ (multAt_strictTransform_le_of_isRegular_subscheme H I hI hperm w').trans
      (hmax _), hEq3.blowup I, fun η' hη' ↦ ?_⟩
  by_cases hmem : I.blowupToBase η' ∈ closure ({η} : Set W)
  · exact ((curveBlowup_exceptional_curves_regular H hEq3 hm hmax hη hreg).1 η' hη' hmem).2
  · have hnot_supp : I.blowupToBase η' ∉ (I.support : Set W) := by
      rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    have hIso_st : IsIso (I.blowupToBase.stalkMap η') :=
      isIso_stalkMap_of_isIso_morphismRestrict I.blowupToBase (U := I.support.compl) hnot_supp
    have hco_base : Order.coheight (I.blowupToBase η') = 2 := by
      have hdim_eq : ringKrullDim (W.presheaf.stalk (I.blowupToBase η')) =
          ringKrullDim (I.blowup.presheaf.stalk η') :=
        ringKrullDim_eq_of_ringEquiv (@asIso _ _ _ _ _ hIso_st).commRingCatIsoToRingEquiv
      rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight, hη'.2] at hdim_eq
      exact WithBot.coe_injective hdim_eq
    have hmult_base : multAt H (I.blowupToBase η') = multAt H' η' :=
      (multAt_strictTransform_eq_of_notMem_support H I hI hnot_supp).symm
    have hbase_mem : I.blowupToBase η' ∈ equimultipleCurves H m :=
      ⟨by change m ≤ multAt H (I.blowupToBase η'); rw [hmult_base]; exact hη'.1, hco_base⟩
    exact isRegularCurve_strictTransform_of_notMem_support H.dimW I hco_base hnot_supp
      (hall _ hbase_mem)

end RegularCurveBlowup

end AlgebraicGeometry
