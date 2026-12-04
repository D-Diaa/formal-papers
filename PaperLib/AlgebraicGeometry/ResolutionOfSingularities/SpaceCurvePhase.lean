/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SpaceCurveLocus

import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
import TauCeti.AlgebraicGeometry.Scheme.StalkSpecializes
import TauCeti.RingTheory.RegularLocalRing.Quotient

/-!
# Point and Finite-Points Blowup Regularity of Space Curves

This module proves that blowing up a closed point or any finite closed set `Z ⊆ equimultipleLocus
H m` of closed points on a 3-dimensional embedded hypersurface creates at most one equimultiple
curve of multiplicity `m` in each fiber `π⁻¹(y)` (`y ∈ Z`), and every such exceptional curve is
regular (`IsRegularCurve I.blowup η'`).
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing TauCeti
open TauCeti.AlgebraicGeometry TauCeti.Localization reesAlgebra MvPolynomial

namespace AlgebraicGeometry

section PointBlowupCurves

/-- Ring isomorphism between affine blowups of equal ideals `I = J` at the same element `a`. -/
private noncomputable def affineBlowupEquivOfEq {R : Type u} [CommRing R] {I J : Ideal R}
    (h : I = J) (a : R) :
    I.affineBlowup a (Localization.Away a) ≃+* J.affineBlowup a (Localization.Away a) :=
  h ▸ RingEquiv.refl _

private theorem affineBlowupEquivOfEq_val {R : Type u} [CommRing R] {I J : Ideal R}
    (h : I = J) (a : R) (b : I.affineBlowup a (Localization.Away a)) :
    (affineBlowupEquivOfEq h a b).1 = b.1 := by
  subst h; rfl

private theorem affineBlowupEquivOfEq_algebraMap {R : Type u} [CommRing R] {I J : Ideal R}
    (h : I = J) (a r : R) :
    affineBlowupEquivOfEq h a (algebraMap R _ r) = algebraMap R _ r := by
  subst h; rfl

/-- Ring isomorphism between `Localization.AtPrime q` and `Localization.AtPrime (q.map e)`. -/
private noncomputable def localizationAtPrimeEquivOfRingEquiv {B₁ B₂ : Type u} [CommRing B₁]
    [CommRing B₂] (e : B₁ ≃+* B₂) (q : Ideal B₁) [q.IsPrime]
    [hprime : (q.map e.toRingHom).IsPrime] :
    Localization.AtPrime q ≃+* Localization.AtPrime (q.map e.toRingHom) :=
  IsLocalization.ringEquivOfRingEquiv (M := q.primeCompl) (T := (q.map e.toRingHom).primeCompl)
    (Localization.AtPrime q) (Localization.AtPrime (q.map e.toRingHom)) e (by
      ext b
      constructor
      · rintro ⟨x, hx, rfl⟩
        change e x ∉ q.map e.toRingHom
        rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
        rintro ⟨y, hy, hyx⟩
        exact hx (e.injective hyx ▸ hy)
      · intro hb
        refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
        intro hmem
        exact hb (by rw [← e.apply_symm_apply b]; exact Ideal.mem_map_of_mem e.toRingHom hmem))

private theorem localizationAtPrimeEquivOfRingEquiv_comp_algebraMap {B₁ B₂ : Type u} [CommRing B₁]
    [CommRing B₂] (e : B₁ ≃+* B₂) (q : Ideal B₁) [q.IsPrime]
    [hprime : (q.map e.toRingHom).IsPrime] :
    (localizationAtPrimeEquivOfRingEquiv e q).toRingHom.comp
      (algebraMap B₁ (Localization.AtPrime q)) =
    (algebraMap B₂ (Localization.AtPrime (q.map e.toRingHom))).comp e.toRingHom := by
  ext b
  change localizationAtPrimeEquivOfRingEquiv e q (algebraMap B₁ (Localization.AtPrime q) b) =
    algebraMap B₂ (Localization.AtPrime (q.map e.toRingHom)) (e b)
  exact IsLocalization.ringEquivOfRingEquiv_eq _ b

private theorem ideal_map_ringEquiv_trans {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂]
    [CommRing R₃] (e₁ : R₁ ≃+* R₂) (e₂ : R₂ ≃+* R₃) (J : Ideal R₁) :
    J.map (e₁.trans e₂).toRingHom = (J.map e₁.toRingHom).map e₂.toRingHom := by
  change J.map (e₂.toRingHom.comp e₁.toRingHom) = _
  exact (Ideal.map_map e₁.toRingHom e₂.toRingHom).symm

private theorem ideal_map_trans_eq {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂]
    [CommRing R₃] (e₁ : R₁ ≃+* R₂) (e₂ : R₂ ≃+* R₃) {J : Ideal R₁} {K : Ideal R₂}
    (h : J.map e₁.toRingHom = K) :
    J.map (e₁.trans e₂).toRingHom = K.map e₂.toRingHom := by
  rw [ideal_map_ringEquiv_trans, h]

private theorem ideal_map_span_singleton {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂) {J : Ideal R₁} {x : R₁} (h : J = Ideal.span {x}) :
    J.map e.toRingHom = Ideal.span {e x} := by
  rw [h, Ideal.map_span, Set.image_singleton]; rfl

private theorem isPrime_span_ringEquiv {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂) {J : Ideal R₁} [J.IsPrime] {x : R₁} (h : J = Ideal.span {x}) :
    (Ideal.span {e x}).IsPrime :=
  ideal_map_span_singleton e h ▸ Ideal.map_isPrime_of_equiv e

/-- Transporting a saturated comap ideal in `Localization.AtPrime q` across an isomorphism
`eB : I₁.affineBlowup a ≃+* I₂.affineBlowup a` preserving `Subtype.val`. -/
private theorem ideal_map_localization_equiv {S : Type u} [CommRing S] {I₁ I₂ : Ideal S} {a : S}
    (eB : I₁.affineBlowup a (Localization.Away a) ≃+* I₂.affineBlowup a (Localization.Away a))
    (heB_val : ∀ b, (eB b).1 = b.1)
    (q : Ideal (I₁.affineBlowup a (Localization.Away a))) [q.IsPrime]
    [(q.map eB.toRingHom).IsPrime] (J : Ideal (Localization.Away a)) :
    ((J.comap (algebraMap (I₁.affineBlowup a (Localization.Away a)) (Localization.Away a))).map
      (algebraMap (I₁.affineBlowup a (Localization.Away a)) (Localization.AtPrime q))).map
      (localizationAtPrimeEquivOfRingEquiv eB q).toRingHom =
    (J.comap (algebraMap (I₂.affineBlowup a (Localization.Away a)) (Localization.Away a))).map
      (algebraMap (I₂.affineBlowup a (Localization.Away a))
        (Localization.AtPrime (q.map eB.toRingHom))) := by
  rw [Ideal.map_map, localizationAtPrimeEquivOfRingEquiv_comp_algebraMap eB q, ← Ideal.map_map]
  congr 1
  ext x
  rw [Ideal.mem_map_iff_of_surjective eB.toRingHom eB.surjective]
  exact ⟨fun ⟨b, hb, hbx⟩ ↦ by
      have hval : x.1 = b.1 := by rw [← hbx]; exact heB_val b
      change x.1 ∈ J; rw [hval]; exact hb,
    fun hx ↦ ⟨eB.symm x, by
      have hval : (eB.symm x).1 = x.1 := by rw [← heB_val, eB.apply_symm_apply]
      change (eB.symm x).1 ∈ J; rw [hval]; exact hx, eB.apply_symm_apply x⟩⟩

/-- If `e : R ≃+* Localization.AtPrime Q` maps `J` to `q.map algebraMap`, and `φ : B →+* k[T]`
is surjective with `ker φ = q ≤ Q`, then `R ⧸ J` is a regular local ring. -/
private theorem isRegularLocalRing_quotient_of_equiv_surjective {R B k : Type u} [CommRing R]
    [CommRing B] [Field k] {J : Ideal R} {q Q : Ideal B} [Q.IsPrime]
    (e : R ≃+* Localization.AtPrime Q)
    (hJ : J.map e.toRingHom = q.map (algebraMap B (Localization.AtPrime Q)))
    (φ : B →+* Polynomial k) (hφ_surj : Function.Surjective φ)
    (hker : RingHom.ker φ = q) (hqQ : q ≤ Q) :
    IsRegularLocalRing (R ⧸ J) := by
  have hker_le : RingHom.ker φ ≤ Q := hker.le.trans hqQ
  have _ : (Q.map φ).IsPrime := isPrime_map_of_surjective_ker_le hφ_surj hker_le
  obtain ⟨eLoc⟩ := localization_quotient_equiv_of_surjective φ hφ_surj Q hker_le
  have _ : IsRegularLocalRing (Localization.AtPrime (Q.map φ)) :=
    isRegularRing_iff.mp inferInstance (Q.map φ)
  have hq_loc_eq : q.map (algebraMap B (Localization.AtPrime Q)) =
      (RingHom.ker φ).map (algebraMap B (Localization.AtPrime Q)) := by rw [hker]
  let eFinal : (R ⧸ J) ≃+* Localization.AtPrime (Q.map φ) :=
    ((Ideal.quotientEquiv J _ e hJ.symm).trans (Ideal.quotEquivOfEq hq_loc_eq)).trans eLoc
  exact .of_ringEquiv eFinal.symm

/-- Any 3-dimensional regular local ring `S` has a 3-element regular system of parameters. -/
private theorem exists_span_three_eq_maximalIdeal {S : Type u} [CommRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) :
    ∃ u v z : S, Ideal.span {u, v, z} = maximalIdeal S := by
  let _ : Field (S ⧸ maximalIdeal S) := Ideal.Quotient.field (maximalIdeal S)
  obtain ⟨size, _, gen, _, hspan_gen, hrank, _⟩ :=
    Ideal.exists_regularSystem_of_quotient (maximalIdeal S)
  have hsize : size = 3 := hrank.symm.trans (spanFinrank_maximalIdeal_eq_three hdim)
  subst hsize
  refine ⟨gen 0, gen 1, gen 2, ?_⟩
  rw [← hspan_gen]; congr 1; ext t
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩],
    fun ⟨i, hi⟩ ↦ by
      fin_cases i
      · exact Or.inl hi.symm
      · exact Or.inr (Or.inl hi.symm)
      · exact Or.inr (Or.inr hi.symm)⟩

/-- In any integral domain, if `p` is prime, `p ^ n ∣ x * y`, and `¬ p ∣ y`, then `p ^ n ∣ x`. -/
private theorem pow_dvd_of_pow_dvd_mul_of_not_dvd {R : Type*} [CommRing R] [IsDomain R]
    {p x y : R} (hp : Prime p) (hpy : ¬ p ∣ y) :
    ∀ n : ℕ, p ^ n ∣ x * y → p ^ n ∣ x
  | 0, _ => by simp
  | n + 1, hdvd => by
    have hp_xy : p ∣ x * y := dvd_trans ⟨p ^ n, by rw [pow_succ']⟩ hdvd
    obtain ⟨x', rfl⟩ := (hp.dvd_or_dvd hp_xy).resolve_right hpy
    have hrest : p ^ n ∣ x' * y := by
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨c, mul_left_cancel₀ hp.ne_zero ?_⟩
      calc p * (x' * y) = p * x' * y := by ring
        _ = p ^ (n + 1) * c := hc
        _ = p * (p ^ n * c) := by rw [pow_succ']; ring
    obtain ⟨d, hd⟩ := pow_dvd_of_pow_dvd_mul_of_not_dvd hp hpy n hrest
    exact ⟨d, by rw [hd, pow_succ']; ring⟩

private theorem dehomog2_apply_eq {k : Type*} [Field k] (g : MvPolynomial (Fin 3) k) :
    dehomog2 k g =
      aeval (![MvPolynomial.X 0, MvPolynomial.X 1, (1 : MvPolynomial (Fin 2) k)]) g :=
  rfl

/-- If `F ∈ k[X₀, X₁, X₂]` is nonzero and homogeneous of degree `m`, then for every chart
`j : Fin 3`, `dehomogChart k j F ≠ 0` and `(dehomogChart k j F).totalDegree ≤ m`. -/
private theorem dehomogChart_ne_zero_and_totalDegree_le {k : Type*} [Field k]
    {m : ℕ} {F : MvPolynomial (Fin 3) k} (hF : F.IsHomogeneous m) (hF0 : F ≠ 0) (j : Fin 3) :
    dehomogChart k j F ≠ 0 ∧ (dehomogChart k j F).totalDegree ≤ m := by
  let F' : MvPolynomial (Fin 3) k := rename (Equiv.swap j 2) F
  have hF' : F'.IsHomogeneous m := hF.rename_isHomogeneous
  have hF'0 : F' ≠ 0 := fun h0 ↦ hF0 <| by
    have h1 := congrArg (rename (Equiv.swap j 2)) h0
    have hcomp : (⇑(Equiv.swap j 2) ∘ ⇑(Equiv.swap j 2)) = id :=
      funext (Equiv.swap_apply_self j 2)
    simpa [F', rename_rename, hcomp] using h1
  have hmon : ∀ (u : Fin 3 →₀ ℕ) (c : k),
      dehomog2 k (monomial u c) =
        monomial (Finsupp.single 0 (u 0) + Finsupp.single 1 (u 1)) c := fun u c ↦ by
    rw [dehomog2_apply_eq, aeval_monomial, algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (![MvPolynomial.X 0, MvPolynomial.X 1, (1 : MvPolynomial (Fin 2) k)] :
      Fin 3 → MvPolynomial (Fin 2) k) 2 = 1 from rfl, one_pow, mul_one]
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_two]
    simp [Finsupp.add_apply]
  constructor
  · change dehomog2 k F' ≠ 0
    obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr (support_eq_empty.not.mpr hF'0)
    have hs_deg : s 0 + s 1 + s 2 = m := by
      have := hF' (mem_support_iff.mp hs)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
    let t : Fin 2 →₀ ℕ := Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1)
    have hcoeff : (dehomog2 k F').coeff t = F'.coeff s := by
      conv_lhs => rw [F'.as_sum]
      rw [map_sum, coeff_sum, Finset.sum_eq_single s]
      · rw [hmon, coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      · intro u hu hus
        rw [hmon, coeff_monomial]
        refine ite_eq_right_iff.mpr fun heq ↦ False.elim <| hus ?_
        have hu0 : u 0 = s 0 := by
          simpa [t, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] using
            congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
        have hu1 : u 1 = s 1 := by
          simpa [t, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] using
            congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
        have hu_deg : u 0 + u 1 + u 2 = m := by
          have := hF' (mem_support_iff.mp hu)
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
        have hu2 : u 2 = s 2 := by omega
        ext i; fin_cases i <;> assumption
      · intro hs_not; exact absurd hs hs_not
    intro h0
    have hzero : F'.coeff s = 0 := by rw [← hcoeff, h0]; simp
    exact (mem_support_iff.mp hs) hzero
  · change (dehomog2 k F').totalDegree ≤ m
    rw [F'.as_sum, map_sum]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun u hu ↦ ?_)
    rw [hmon]
    refine (totalDegree_monomial_le _ _).trans ?_
    have hu_deg : u 0 + u 1 + u 2 = m := by
      have := hF' (mem_support_iff.mp hu)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    simp [Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    omega

/-- Local 3D point-blowup chart classification of a height-2 equimultiple prime:
if `f ≠ 0`, `m = ordMax f ≥ 1`, `algebraMap S B f = a^m * f_B`, and `q` is a height-2 prime of
`B = (maximalIdeal S).affineBlowup a` lying over `maximalIdeal S` with `ordMax (algebraMap B
(AtPrime q) f_B) = m`, then there exist `L : Fin 3 → ResidueField S` (`L ≠ 0`) and `c ≠ 0` such
that `q.map ψ = Ideal.span {dehomogChart k j (lipLinF L)}`, `initialForm f = C c * (lipLinF L)^m`,
and `dehomogChart k j (lipLinF L) = C a₀ * X 0 + C a₁ * X 1 + C a₂` with `a₀ ≠ 0 ∨ a₁ ≠ 0`. -/
private theorem pointBlowup_dim3_curvePrime_linear {S : Type u} [CommRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (j : Fin 3) {f : S} (hf0 : f ≠ 0) (hm : 1 ≤ ordMax f)
    {f_B : (maximalIdeal S).affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j))}
    (hf_eq : algebraMap S _ f = algebraMap S _ (paramTuple u v z j) ^ ordMax f * f_B)
    (q : Ideal ((maximalIdeal S).affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j))))
    [q.IsPrime]
    (hq_over : q.comap (algebraMap S _) = maximalIdeal S)
    (hq_dim2 : ringKrullDim (Localization.AtPrime q) = 2)
    (hord_q : ordMax (algebraMap _ (Localization.AtPrime q) f_B) = ordMax f) :
    let a := paramTuple u v z j
    let B := (maximalIdeal S).affineBlowup a (Localization.Away a)
    let ψ : B →+* MvPolynomial (Fin 2) (ResidueField S) :=
      (pointBlowupQuotEquiv hdim hspan j).toRingHom.comp
        (Ideal.Quotient.mk (Ideal.span {algebraMap S B a}))
    ∃ (L : Fin 3 → ResidueField S) (c : ResidueField S),
      L ≠ 0 ∧ c ≠ 0 ∧
      q.map ψ = Ideal.span {dehomogChart (ResidueField S) j (lipLinF L)} ∧
      initialForm hdim hspan (ordMax f) (mem_maximalIdeal_pow_ordMax hf0) =
        MvPolynomial.C c * (lipLinF L) ^ ordMax f ∧
      (dehomogChart (ResidueField S) j (lipLinF L)).totalDegree = 1 := by
  let a := paramTuple u v z j
  let B := (maximalIdeal S).affineBlowup a (Localization.Away a)
  let k := ResidueField S
  let e := pointBlowupQuotEquiv hdim hspan j
  let ψ : B →+* MvPolynomial (Fin 2) k :=
    e.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {algebraMap S B a}))
  let m := ordMax f
  let F := initialForm hdim hspan m (mem_maximalIdeal_pow_ordMax hf0)
  have _ : IsRegularRing B := isRegularRing_pointBlowup hdim hspan j
  have _ : IsRegularLocalRing (Localization.AtPrime q) :=
    isRegularRing_iff.mp (isRegularRing_pointBlowup hdim hspan j) q
  have hsurj : Function.Surjective ψ := e.surjective.comp Ideal.Quotient.mk_surjective
  have hker_eq : RingHom.ker ψ = Ideal.span {algebraMap S B a} := by
    ext b
    change e (Ideal.Quotient.mk (Ideal.span {algebraMap S B a}) b) = 0 ↔ _
    rw [map_eq_zero_iff _ e.injective, Ideal.Quotient.eq_zero_iff_mem]
  have ha_mem_q : algebraMap S B a ∈ q := by
    rw [← Ideal.mem_comap, hq_over]
    exact span_range_paramTuple hspan ▸ Ideal.subset_span ⟨j, rfl⟩
  have hker_le : RingHom.ker ψ ≤ q := by
    rw [hker_eq, Ideal.span_singleton_le_iff_mem]; exact ha_mem_q
  have hP_prime : (q.map ψ).IsPrime := isPrime_map_of_surjective_ker_le hsurj hker_le
  have _ : (q.map ψ).IsPrime := hP_prime
  have hq_ht2 : q.height = 2 := by
    have h1 := IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q)
    rw [hq_dim2] at h1
    exact WithBot.coe_injective (by simpa using h1.symm)
  have ha0 : a ≠ 0 := by
    have hpow : a ∉ maximalIdeal S ^ 2 := by
      fin_cases j
      · exact notMem_maximalIdeal_sq_of_span_three hdim hspan
      · exact notMem_maximalIdeal_sq_of_span_three hdim (u := v) (v := u) (z := z) (by
          rw [← hspan]; congr 1; ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto)
      · exact notMem_maximalIdeal_sq_of_span_three hdim (u := z) (v := v) (z := u) (by
          rw [← hspan]; congr 1; ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto)
    exact fun h0 ↦ hpow (h0 ▸ zero_mem _)
  have hpow_nz : Submonoid.powers a ≤ nonZeroDivisors S := fun _ ⟨n, hn⟩ ↦
    hn ▸ pow_mem (mem_nonZeroDivisors_of_ne_zero ha0) n
  have _ : IsDomain (Localization.Away a) := IsLocalization.isDomain_localization hpow_nz
  have _ : IsDomain B := Subalgebra.isDomain B
  have haB0 : algebraMap S B a ≠ 0 := fun h0 ↦
    ha0 (IsLocalization.injective (Localization.Away a) hpow_nz
      ((congrArg Subtype.val h0).trans (map_zero _).symm))
  have hker_prime : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  have _ : (RingHom.ker ψ).IsPrime := hker_prime
  have hbot_lt_ker : (⊥ : Ideal B) < RingHom.ker ψ :=
    bot_lt_iff_ne_bot.mpr fun h0 ↦
      haB0 (Ideal.mem_bot.mp (h0 ▸ hker_eq.symm ▸ Ideal.mem_span_singleton_self _))
  have hP_ne_bot : q.map ψ ≠ ⊥ := fun hbot ↦ by
    have hq_eq : q = RingHom.ker ψ := by
      rw [← comap_map_of_surjective_ker_le hsurj hker_le, hbot]; rfl
    have hht1 : (RingHom.ker ψ).height ≤ 1 := by
      rw [hker_eq]
      have hmin : Ideal.span {algebraMap S B a} ∈ (Ideal.span {algebraMap S B a}).minimalPrimes :=
        ⟨⟨hker_eq ▸ hker_prime, le_rfl⟩, fun _ ⟨_, hle⟩ _ ↦ hle⟩
      exact (Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes _ _ hmin).trans (by
        simpa using Submodule.spanRank_span_le_card ({algebraMap S B a} : Set B))
    rw [hq_eq] at hq_ht2
    exact absurd (hq_ht2.symm.le.trans hht1) (by decide)
  have hP_not_max : ¬ (q.map ψ).IsMaximal := fun hmax ↦ by
    have hht2_P : (q.map ψ).height = 2 := by
      have h := MvPolynomial.height_eq_natCard_of_isMaximal (k := k) (q.map ψ)
      rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at h
    have hord : Order.height (⟨q.map ψ, hP_prime⟩ : PrimeSpectrum (MvPolynomial (Fin 2) k)) =
        (1 : ℕ) + 1 := by rw [← PrimeSpectrum.height_eq_orderHeight]; exact hht2_P
    obtain ⟨_, ⟨p₁, hp₁_lt, hp₁_ht⟩, _⟩ := Order.height_eq_coe_add_one_iff.mp hord
    have hp₁_ne : p₁.asIdeal ≠ ⊥ :=
      Ideal.ne_bot_of_height_eq_one ((PrimeSpectrum.height_eq_orderHeight p₁).trans hp₁_ht)
    have hcomap_q : (q.map ψ).comap ψ = q := comap_map_of_surjective_ker_le hsurj hker_le
    have hcomap_p₁ : p₁.asIdeal.comap ψ < q := by
      refine lt_of_le_of_ne (hcomap_q ▸ Ideal.comap_mono hp₁_lt.le) fun hEq ↦ hp₁_lt.ne ?_
      have hmap_eq := congrArg (Ideal.map ψ) hEq
      rw [Ideal.map_comap_of_surjective ψ hsurj] at hmap_eq
      exact PrimeSpectrum.ext hmap_eq
    have hker_lt : RingHom.ker ψ < p₁.asIdeal.comap ψ := by
      refine lt_of_le_of_ne
        (fun b hb ↦ by rw [Ideal.mem_comap, RingHom.mem_ker.mp hb]; exact p₁.asIdeal.zero_mem)
        fun hEq ↦ hp₁_ne ?_
      have hmap_eq := congrArg (Ideal.map ψ) hEq
      rw [Ideal.map_comap_of_surjective ψ hsurj] at hmap_eq
      rw [← hmap_eq, eq_bot_iff, Ideal.map_le_iff_le_comap]
      intro b hb; rw [Ideal.mem_comap, Ideal.mem_bot]; exact RingHom.mem_ker.mp hb
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt_ker
    have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hker_lt
    have h3 := Ideal.height_add_one_le_of_lt_of_isPrime hcomap_p₁
    have hge3 : (3 : ℕ∞) ≤ q.height := calc (3 : ℕ∞) = 0 + 1 + 1 + 1 := by decide
      _ ≤ (⊥ : Ideal B).height + 1 + 1 + 1 := by gcongr; exact bot_le
      _ ≤ (RingHom.ker ψ).height + 1 + 1 := by gcongr
      _ ≤ (p₁.asIdeal.comap ψ).height + 1 := by gcongr
      _ ≤ q.height := h3
    rw [hq_ht2] at hge3; exact absurd hge3 (by decide)
  have hP_ht1 : ∀ Q : Ideal (MvPolynomial (Fin 2) k), Q.IsPrime → Q ≠ ⊥ → Q ≤ q.map ψ →
      Q = q.map ψ := fun Q hQ hQ0 hQP ↦ by
    by_contra hne
    have hlt_QP : Q < q.map ψ := lt_of_le_of_ne hQP hne
    obtain ⟨M, hM_max, hPM⟩ := Ideal.exists_le_maximal (q.map ψ) hP_prime.ne_top
    have hlt_PM : q.map ψ < M := lt_of_le_of_ne hPM fun hEq ↦ hP_not_max (hEq ▸ hM_max)
    have hM_ht2 : M.height = 2 := by
      have h := MvPolynomial.height_eq_natCard_of_isMaximal (k := k) M
      rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at h
    have hlt_0Q : (⊥ : Ideal (MvPolynomial (Fin 2) k)) < Q := bot_lt_iff_ne_bot.mpr hQ0
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt_0Q
    have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt_QP
    have h3 := Ideal.height_add_one_le_of_lt_of_isPrime hlt_PM
    have hge3 : (3 : ℕ∞) ≤ M.height := calc (3 : ℕ∞) = 0 + 1 + 1 + 1 := by decide
      _ ≤ (⊥ : Ideal (MvPolynomial (Fin 2) k)).height + 1 + 1 + 1 := by gcongr; exact bot_le
      _ ≤ Q.height + 1 + 1 := by gcongr
      _ ≤ (q.map ψ).height + 1 := by gcongr
      _ ≤ M.height := h3
    rw [hM_ht2] at hge3; exact absurd hge3 (by decide)
  obtain ⟨G, hG_irred, hG_deg, hP_span⟩ :=
    exists_irreducible_span_of_height_one_mvPoly2 (q.map ψ) hP_ne_bot hP_ht1
  have hψ_fB : ψ f_B = dehomogChart k j F := by
    obtain ⟨f_B', ⟨hf_eq', hψ'⟩, _⟩ :=
      existsUnique_strictTransform_pointBlowup hdim hspan j (mem_maximalIdeal_pow_ordMax hf0)
    have heq : f_B = f_B' := by
      apply ((Ideal.isRegular_algebraMap_affineBlowup (I := maximalIdeal S) (a := a)).pow m).left
      exact hf_eq.symm.trans hf_eq'
    rw [heq]; exact hψ'
  have hF_hom : F.IsHomogeneous m :=
    initialForm_isHomogeneous hdim hspan m (mem_maximalIdeal_pow_ordMax hf0)
  have hF_ne0 : F ≠ 0 := fun h0 ↦
    notMem_maximalIdeal_pow_ordMax_succ hf0
      ((initialForm_eq_zero_iff hdim hspan m (mem_maximalIdeal_pow_ordMax hf0)).mp h0)
  obtain ⟨hdehom_ne0, hdehom_deg⟩ := dehomogChart_ne_zero_and_totalDegree_le hF_hom hF_ne0 j
  have hGm_dvd : G ^ m ∣ dehomogChart k j F := by
    have hfB_loc : algebraMap B (Localization.AtPrime q) f_B ∈
        maximalIdeal (Localization.AtPrime q) ^ m := by
      have hfB_loc0 : algebraMap B (Localization.AtPrime q) f_B ≠ 0 := fun h0 ↦ by
        have hfB0 : f_B = 0 := IsLocalization.injective (Localization.AtPrime q)
          q.primeCompl_le_nonZeroDivisors (h0.trans (map_zero _).symm)
        exact hdehom_ne0 (by rw [← hψ_fB, hfB0, map_zero])
      have hord_mem := mem_maximalIdeal_pow_ordMax hfB_loc0
      rwa [hord_q] at hord_mem
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q (Localization.AtPrime q),
      ← Ideal.map_pow] at hfB_loc
    obtain ⟨⟨b, s⟩, hmk⟩ := (IsLocalization.mem_map_algebraMap_iff q.primeCompl
      (Localization.AtPrime q)).mp hfB_loc
    have hsb_B : f_B * s.1 = b.1 :=
      IsLocalization.injective (Localization.AtPrime q) q.primeCompl_le_nonZeroDivisors
        (by simpa [map_mul] using hmk)
    have hfs : G ^ m ∣ dehomogChart k j F * ψ s.1 := by
      rw [← hψ_fB, ← map_mul, hsb_B, ← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow,
        ← hP_span, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem ψ b.2
    have hG_not_s : ¬ G ∣ ψ s.1 := fun hdvd ↦ by
      have hmem : s.1 ∈ (q.map ψ).comap ψ := by
        change ψ s.1 ∈ q.map ψ; rw [hP_span]; exact Ideal.mem_span_singleton.mpr hdvd
      have hq_eq : (q.map ψ).comap ψ = q := comap_map_of_surjective_ker_le hsurj hker_le
      exact s.2 (hq_eq.le hmem)
    exact pow_dvd_of_pow_dvd_mul_of_not_dvd
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hG_irred) hG_not_s m hfs
  obtain ⟨hG_deg1, c, hc0, hdehom_eq⟩ :=
    totalDegree_eq_one_and_eq_C_mul_pow_of_pow_dvd hG_deg hm hdehom_ne0 hdehom_deg hGm_dvd
  obtain ⟨L, hL0, hL_dehom, hF_eq⟩ :=
    exists_linForm_of_dehomogChart_eq_C_mul_pow hF_hom j hG_deg1 hdehom_eq
  exact ⟨L, c, hL0, hc0, by rw [hP_span, hL_dehom], hF_eq, by rw [hL_dehom]; exact hG_deg1⟩

/-- Cross-chart non-containment for a linear form `lipLinF L` (`L : Fin 3 → k`): if
`dehomogChart k j₁ (lipLinF L)` has total degree `1`, `dehomogChart k j₂ (lipLinF L)`
is not a unit, and `Equiv.swap j₂ 2 r.castSucc = j₁`, then `X r ∉ Ideal.span {dehomogChart k j₂
(lipLinF L)}`. -/
private theorem not_mem_span_dehomogChart_X {k : Type*} [Field k]
    {L : Fin 3 → k} {j₁ j₂ : Fin 3}
    (hdeg1 : (dehomogChart k j₁ (lipLinF L)).totalDegree = 1)
    (hnot_u : ¬ IsUnit (dehomogChart k j₂ (lipLinF L)))
    (r : Fin 2) (hr : Equiv.swap j₂ 2 (Fin.castSucc r) = j₁) :
    MvPolynomial.X r ∉ Ideal.span {dehomogChart k j₂ (lipLinF L)} := by
  have hdehom_eval : ∀ j : Fin 3,
      dehomogChart k j (lipLinF L) =
        MvPolynomial.C (L (Equiv.swap j 2 0)) * MvPolynomial.X 0 +
        MvPolynomial.C (L (Equiv.swap j 2 1)) * MvPolynomial.X 1 +
        MvPolynomial.C (L (Equiv.swap j 2 2)) := fun j ↦ by
    change dehomog2 k
      (rename (Equiv.swap j 2) (∑ i : Fin 3, MvPolynomial.C (L i) * MvPolynomial.X i)) = _
    rw [dehomog2_apply_eq]
    simp only [map_sum, map_mul, rename_C, rename_X]
    rw [← Equiv.sum_comp (Equiv.swap j 2)]
    simp only [Equiv.swap_apply_self, Fin.sum_univ_three, aeval_C, aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, algebraMap_eq]
    rw [show (![MvPolynomial.X 0, MvPolynomial.X 1, (1 : MvPolynomial (Fin 2) k)] :
      Fin 3 → MvPolynomial (Fin 2) k) 2 = 1 from rfl, mul_one]
  intro hmem
  obtain ⟨P, hP⟩ := Ideal.mem_span_singleton.mp hmem
  let r' : Fin 2 := if r = 0 then 1 else 0
  let φ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k :=
    aeval (fun i : Fin 2 ↦ if i = r then (0 : Polynomial k) else Polynomial.X)
  have hφ0 : φ (dehomogChart k j₂ (lipLinF L)) * φ P = 0 := by
    rw [← map_mul, ← hP]; simp [φ]
  rcases mul_eq_zero.mp hφ0 with hG0 | hP0
  · rw [hdehom_eval j₂] at hG0
    have hcoeff_r' : L (Equiv.swap j₂ 2 (Fin.castSucc r')) = 0 := by
      have h1 := congrArg (fun p : Polynomial k ↦ p.coeff 1) hG0
      fin_cases r <;> simpa [φ, r'] using h1
    have hcoeff_2 : L (Equiv.swap j₂ 2 2) = 0 := by
      have h1 := congrArg (fun p : Polynomial k ↦ p.coeff 0) hG0
      fin_cases r <;> simpa [φ, Equiv.swap_apply_right] using h1
    have hL_zero : ∀ i : Fin 3, i ≠ j₁ → L i = 0 := fun i hi ↦ by
      have hne_r : Equiv.swap j₂ 2 i ≠ Fin.castSucc r := fun heq ↦ hi <| by
        rw [← hr, ← heq, Equiv.swap_apply_self]
      have hcases : Equiv.swap j₂ 2 i = Fin.castSucc r' ∨ Equiv.swap j₂ 2 i = 2 := by
        fin_cases r
        · dsimp only [r']
          generalize Equiv.swap j₂ 2 i = t at hne_r ⊢
          fin_cases t
          · exact absurd rfl hne_r
          · exact Or.inl rfl
          · exact Or.inr rfl
        · dsimp only [r']
          generalize Equiv.swap j₂ 2 i = t at hne_r ⊢
          fin_cases t
          · exact Or.inl rfl
          · exact absurd rfl hne_r
          · exact Or.inr rfl
      rcases hcases with h1 | h2
      · rw [← Equiv.swap_apply_self j₂ 2 i, h1]; exact hcoeff_r'
      · rw [← Equiv.swap_apply_self j₂ 2 i, h2]; exact hcoeff_2
    obtain ⟨a₀, a₁, a₂, hne, hlin1⟩ := eq_linear_of_totalDegree_eq_one hdeg1
    have heq1 := hlin1.symm.trans (hdehom_eval j₁)
    have hs10 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := fun h ↦ by
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
    have hs00 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
    have hs01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := hs10.symm
    have hs01z : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
    have h0_eq : a₀ = L (Equiv.swap j₁ 2 0) := by
      have := congrArg (fun p : MvPolynomial (Fin 2) k ↦ p.coeff (Finsupp.single 0 1)) heq1
      simpa [MvPolynomial.coeff_X, hs10, hs00] using this
    have h1_eq : a₁ = L (Equiv.swap j₁ 2 1) := by
      have := congrArg (fun p : MvPolynomial (Fin 2) k ↦ p.coeff (Finsupp.single 1 1)) heq1
      simpa [MvPolynomial.coeff_X, hs01, hs01z] using this
    have hne0 : Equiv.swap j₁ 2 0 ≠ j₁ := fun h ↦ by
      have := congrArg (Equiv.swap j₁ 2) h; simp at this
    have hne1 : Equiv.swap j₁ 2 1 ≠ j₁ := fun h ↦ by
      have := congrArg (Equiv.swap j₁ 2) h; simp at this
    exact hne.elim (fun h ↦ h (h0_eq.trans (hL_zero _ hne0)))
      (fun h ↦ h (h1_eq.trans (hL_zero _ hne1)))
  · have hP_mem : P ∈ Ideal.span {MvPolynomial.X r} := by
      rw [Ideal.mem_span_singleton]
      have hdiv : ∀ (p : MvPolynomial (Fin 2) k), φ p = 0 → MvPolynomial.X r ∣ p := by
        intro p hp
        have hswap_div : ∀ q : MvPolynomial (Fin 2) k,
            aeval (fun i : Fin 2 ↦ if i = 0 then (0 : Polynomial k) else Polynomial.X) q = 0 →
            MvPolynomial.X (0 : Fin 2) ∣ q := fun q hq ↦ by
          have h0_eval : (finSuccEquiv k 1 q).coeff 0 = 0 := by
            let ev1 : MvPolynomial (Fin 1) k →+* Polynomial k :=
              (aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial k))).toRingHom
            have hcomp : ∀ g : MvPolynomial (Fin 2) k,
                aeval (fun i : Fin 2 ↦ if i = 0 then (0 : Polynomial k) else Polynomial.X) g =
                Polynomial.eval 0 (Polynomial.map ev1 (finSuccEquiv k 1 g)) := fun g ↦ by
              induction g using MvPolynomial.induction_on with
              | C c =>
                have h1 : finSuccEquiv k 1 (C c) = Polynomial.C (C c) := by
                  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_apply,
                    MvPolynomial.algebraMap_eq]
                rw [aeval_C, h1, Polynomial.map_C, Polynomial.eval_C]
                simp [ev1]
              | add a b ha hb => simp [ha, hb]
              | mul_X a i ha =>
                match i with
                | 0 => simp [finSuccEquiv_X_zero]
                | 1 =>
                  rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, ha]
                  have hX1 : finSuccEquiv k 1 (MvPolynomial.X (1 : Fin 2)) =
                      Polynomial.C (MvPolynomial.X 0) :=
                    finSuccEquiv_X_succ (j := (0 : Fin 1))
                  rw [hX1, Polynomial.map_C, Polynomial.eval_C]
                  simp [ev1]
            rw [hcomp q, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at hq
            let e0 : MvPolynomial (Fin 1) k ≃ₐ[k] Polynomial k :=
              (finSuccEquiv k 0).trans (Polynomial.mapAlgEquiv (isEmptyAlgEquiv k (Fin 0)))
            have he0 : ∀ g : MvPolynomial (Fin 1) k, ev1 g = e0 g := fun g ↦ by
              induction g using MvPolynomial.induction_on with
              | C c =>
                have h1 : e0 (C c) = Polynomial.C c := by
                  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_eq]
                rw [h1]; simp [ev1]
              | add a b ha hb => simp [ha, hb]
              | mul_X a i ha =>
                have hi : i = 0 := Subsingleton.elim i 0
                subst hi
                rw [map_mul, map_mul, ha]
                congr 1
                simp [ev1, e0, finSuccEquiv_X_zero]
            rw [he0] at hq
            exact e0.injective (hq.trans (map_zero e0).symm)
          obtain ⟨q₁, hq₁⟩ := Polynomial.X_dvd_iff.mpr h0_eval
          refine ⟨(finSuccEquiv k 1).symm q₁, ?_⟩
          apply (finSuccEquiv k 1).injective
          rw [map_mul, finSuccEquiv_X_zero, AlgEquiv.apply_symm_apply]; exact hq₁
        fin_cases r
        · exact hswap_div p hp
        · let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
          have hren : aeval (fun i : Fin 2 ↦ if i = 0 then (0 : Polynomial k) else Polynomial.X)
              (rename σ p) = 0 := by
            rw [aeval_rename]
            have hfn : (fun i : Fin 2 ↦ if i = 0 then (0 : Polynomial k) else Polynomial.X) ∘ σ =
                fun i : Fin 2 ↦ if i = 1 then (0 : Polynomial k) else Polynomial.X := by
              ext i; fin_cases i <;> simp [σ]
            rw [hfn]
            exact hp
          obtain ⟨q₁, hq₁⟩ := hswap_div (rename σ p) hren
          refine ⟨rename σ q₁, ?_⟩
          have h2 := congrArg (rename σ) hq₁
          have hcomp : (⇑σ ∘ ⇑σ) = id := funext (Equiv.swap_apply_self 0 1)
          simpa [rename_rename, hcomp, map_mul, rename_X, σ] using h2
      exact hdiv P hP0
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP_mem
    have h1 : dehomogChart k j₂ (lipLinF L) * Q = 1 :=
      mul_left_cancel₀ (MvPolynomial.X_ne_zero r) (by
        calc MvPolynomial.X r * (dehomogChart k j₂ (lipLinF L) * Q)
            = dehomogChart k j₂ (lipLinF L) * (MvPolynomial.X r * Q) := by ring
          _ = MvPolynomial.X r := hP.symm
          _ = MvPolynomial.X r * 1 := (mul_one _).symm)
    exact hnot_u ⟨⟨dehomogChart k j₂ (lipLinF L), Q, h1,
      (mul_comm Q (dehomogChart k j₂ (lipLinF L))).trans h1⟩, rfl⟩

/-- Abstract-ring step for `pointBlowup_chart_ordMax_and_dim`: identifies `ordMax` of the strict
transform in `Localization.AtPrime q_M` with `ordMax f'` under a ring isomorphism `eTot`. -/
private theorem pointBlowup_ordMax_of_chart_equiv {S : Type u} [CommRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (j : Fin 3) {f : S} (hf0 : f ≠ 0) (hf_prime : (Ideal.span {f}).IsPrime)
    {f_B : (maximalIdeal S).affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j))}
    (hf_eq : algebraMap S _ f = algebraMap S _ (paramTuple u v z j) ^ ordMax f * f_B)
    (q_M : Ideal ((maximalIdeal S).affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j))))
    [q_M.IsPrime]
    {R' : Type u} [CommRing R'] [IsRegularLocalRing R']
    (eTot : R' ≃+* Localization.AtPrime q_M) {f' : R'} (hf'0 : f' ≠ 0)
    (hJT_prin :
      (((Ideal.span {f}).map (algebraMap S (Localization.Away (paramTuple u v z j)))).comap
        (algebraMap ((maximalIdeal S).affineBlowup (paramTuple u v z j)
          (Localization.Away (paramTuple u v z j))) (Localization.Away (paramTuple u v z j)))).map
        (algebraMap _ (Localization.AtPrime q_M)) = Ideal.span {eTot f'})
    (hJT_prime : (Ideal.span {eTot f'}).IsPrime) :
    ordMax (algebraMap _ (Localization.AtPrime q_M) f_B) = ordMax f' := by
  let a := paramTuple u v z j
  let B_M := (maximalIdeal S).affineBlowup a (Localization.Away a)
  have _ : IsRegularRing B_M := isRegularRing_pointBlowup hdim hspan j
  have _ : IsRegularLocalRing (Localization.AtPrime q_M) :=
    isRegularRing_iff.mp (isRegularRing_pointBlowup hdim hspan j) q_M
  have ha_M : a ∈ maximalIdeal S := span_range_paramTuple hspan ▸ Ideal.subset_span ⟨j, rfl⟩
  have ha_span_prime : (Ideal.span {algebraMap S B_M a}).IsPrime := by
    have _ : IsDomain (B_M ⧸ Ideal.span {algebraMap S B_M a}) :=
      (pointBlowupQuotEquiv hdim hspan j).toMulEquiv.isDomain_iff.mpr inferInstance
    exact (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  have hf_not_a : f_B ∉ Ideal.span {algebraMap S B_M a} := by
    intro hmem
    have hψ_fB : pointBlowupQuotEquiv hdim hspan j
        (Ideal.Quotient.mk (Ideal.span {algebraMap S B_M a}) f_B) =
        dehomogChart (ResidueField S) j
          (initialForm hdim hspan (ordMax f) (mem_maximalIdeal_pow_ordMax hf0)) := by
      obtain ⟨f_B', ⟨hf_eq', hψ'⟩, _⟩ :=
        existsUnique_strictTransform_pointBlowup hdim hspan j (mem_maximalIdeal_pow_ordMax hf0)
      have heq : f_B = f_B' := by
        apply ((Ideal.isRegular_algebraMap_affineBlowup (I := maximalIdeal S) (a := a)).pow
          (ordMax f)).left
        exact hf_eq.symm.trans hf_eq'
      rw [heq]; exact hψ'
    have h0 : dehomogChart (ResidueField S) j
        (initialForm hdim hspan (ordMax f) (mem_maximalIdeal_pow_ordMax hf0)) = 0 := by
      rw [← hψ_fB, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
    have hF_ne0 : initialForm hdim hspan (ordMax f) (mem_maximalIdeal_pow_ordMax hf0) ≠ 0 :=
      fun hF0 ↦ notMem_maximalIdeal_pow_ordMax_succ hf0
        ((initialForm_eq_zero_iff hdim hspan (ordMax f) (mem_maximalIdeal_pow_ordMax hf0)).mp hF0)
    exact (dehomogChart_ne_zero_and_totalDegree_le
      (initialForm_isHomogeneous hdim hspan (ordMax f) (mem_maximalIdeal_pow_ordMax hf0))
      hF_ne0 j).1 h0
  have ha0 : a ≠ 0 := by
    have hpow : a ∉ maximalIdeal S ^ 2 := by
      fin_cases j
      · exact notMem_maximalIdeal_sq_of_span_three hdim hspan
      · exact notMem_maximalIdeal_sq_of_span_three hdim (u := v) (v := u) (z := z) (by
          rw [← hspan]; congr 1; ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto)
      · exact notMem_maximalIdeal_sq_of_span_three hdim (u := z) (v := v) (z := u) (by
          rw [← hspan]; congr 1; ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto)
    exact fun h0 ↦ hpow (h0 ▸ zero_mem _)
  have hpow_nz : Submonoid.powers a ≤ nonZeroDivisors S := fun _ ⟨n, hn⟩ ↦
    hn ▸ pow_mem (mem_nonZeroDivisors_of_ne_zero ha0) n
  have _ : IsDomain (Localization.Away a) := IsLocalization.isDomain_localization hpow_nz
  have _ : IsDomain B_M := Subalgebra.isDomain B_M
  have _ : IsNoetherianRing B_M :=
    let _ : IsRegularRing B_M := isRegularRing_pointBlowup hdim hspan j
    inferInstance
  have he_f'0 : eTot f' ≠ 0 := fun h0 ↦ hf'0 (eTot.injective (h0.trans (map_zero _).symm))
  obtain ⟨_, hspan_eq, _, _, _⟩ :=
    saturated_localization_eq_span_strictTransform ha_M hf_prime ha_span_prime hf_eq hf_not_a
      q_M he_f'0 hJT_prin hJT_prime
  rw [← ordMax_ringEquiv eTot hf'0]
  exact (ordMax_eq_of_span_eq he_f'0 hspan_eq).symm

/-- Any prime `p` on an affine blowup chart over `y` whose image lies over `y` pulls back to
`maximalIdeal (W.presheaf.stalk y)`. -/
private theorem comap_eq_maximalIdeal_of_affineBlowupι_eq {W : Scheme.{u}} (I : W.IdealSheafData)
    {y : W} {a : W.presheaf.stalk y} (ha : a ∈ I.stalkIdeal y) {η' : I.blowup}
    (p : PrimeSpectrum ((I.stalkIdeal y).affineBlowup a (Localization.Away a)))
    (hp : (affineBlowupι (Localization.Away a) ha ≫ blowupStalkChart I y) p = η')
    (hπ : I.blowupToBase η' = y) :
    p.asIdeal.comap (algebraMap (W.presheaf.stalk y)
      ((I.stalkIdeal y).affineBlowup a (Localization.Away a))) =
      maximalIdeal (W.presheaf.stalk y) := by
  let S := W.presheaf.stalk y
  let B_I := (I.stalkIdeal y).affineBlowup a (Localization.Away a)
  have hcomp : (affineBlowupι (Localization.Away a) ha ≫ blowupStalkChart I y) ≫ I.blowupToBase =
      Spec.map (CommRingCat.ofHom (algebraMap S B_I)) ≫ W.fromSpecStalk y := by
    rw [Category.assoc, blowupStalkChart_comp_blowupToBase, toSpecCoeff_reesAlgebra,
      ← Category.assoc, affineBlowupι_toSpecZero]
  have hpt : W.fromSpecStalk y (Spec.map (CommRingCat.ofHom (algebraMap S B_I)) p) =
      W.fromSpecStalk y (closedPoint S) := by
    rw [Scheme.fromSpecStalk_closedPoint]
    change (Spec.map (CommRingCat.ofHom (algebraMap S B_I)) ≫ W.fromSpecStalk y) p = y
    rw [← hcomp]
    change I.blowupToBase ((affineBlowupι (Localization.Away a) ha ≫ blowupStalkChart I y) p) = y
    rw [hp, hπ]
  exact congrArg PrimeSpectrum.asIdeal ((W.fromSpecStalk y).isEmbedding.injective hpt)

/-- Pullback and localization Krull dimension of a prime `q` on a point-blowup chart over `y`,
transported across any ring isomorphism `eB : B_I ≃+* B_M`. -/
private theorem pointBlowup_chart_over_and_dim {W : Scheme.{u}} (I : W.IdealSheafData)
    {y : W} {u v z : W.presheaf.stalk y} (j : Fin 3)
    {η' : I.blowup} (q : PrimeSpectrum ((I.stalkIdeal y).affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j))))
    (ha_I : paramTuple u v z j ∈ I.stalkIdeal y)
    (hψq : (affineBlowupι (Localization.Away (paramTuple u v z j)) ha_I ≫
      blowupStalkChart I y) q = η')
    (hπ : I.blowupToBase η' = y)
    (eB : ((I.stalkIdeal y).affineBlowup (paramTuple u v z j)
        (Localization.Away (paramTuple u v z j))) ≃+*
      ((maximalIdeal (W.presheaf.stalk y)).affineBlowup (paramTuple u v z j)
        (Localization.Away (paramTuple u v z j))))
    (heB_alg : ∀ r : W.presheaf.stalk y, eB (algebraMap _ _ r) = algebraMap _ _ r) :
    have _ : q.asIdeal.IsPrime := q.2
    have _ : (q.asIdeal.map eB.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv eB
    (q.asIdeal.map eB.toRingHom).comap (algebraMap (W.presheaf.stalk y) _) =
      maximalIdeal (W.presheaf.stalk y) ∧
    ringKrullDim (Localization.AtPrime (q.asIdeal.map eB.toRingHom)) =
      ringKrullDim (I.blowup.presheaf.stalk η') := by
  subst hψq
  let S := W.presheaf.stalk y
  let a := paramTuple u v z j
  let B_I := (I.stalkIdeal y).affineBlowup a (Localization.Away a)
  let B_M := (maximalIdeal S).affineBlowup a (Localization.Away a)
  have _ : q.asIdeal.IsPrime := q.2
  have _ : (q.asIdeal.map eB.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv eB
  have hq_over_I : q.asIdeal.comap (algebraMap S B_I) = maximalIdeal S :=
    comap_eq_maximalIdeal_of_affineBlowupι_eq I ha_I q rfl hπ
  have hq_over_M : (q.asIdeal.map eB.toRingHom).comap (algebraMap S B_M) = maximalIdeal S := by
    ext r; simp only [Ideal.mem_comap]
    have hr_iff : r ∈ maximalIdeal S ↔ algebraMap S B_I r ∈ q.asIdeal := by
      rw [← hq_over_I]; rfl
    rw [hr_iff, ← heB_alg r]
    exact ⟨fun h ↦ by
      obtain ⟨b, hb, heq⟩ := (Ideal.mem_map_iff_of_surjective eB.toRingHom eB.surjective).mp h
      exact eB.injective heq ▸ hb,
      fun h ↦ Ideal.mem_map_of_mem eB.toRingHom h⟩
  let eTot : I.blowup.presheaf.stalk
      ((affineBlowupι (Localization.Away a) ha_I ≫ blowupStalkChart I y) q) ≃+*
      Localization.AtPrime (q.asIdeal.map eB.toRingHom) :=
    (blowupStalkChartAffineEquiv I y ha_I q).trans
      (localizationAtPrimeEquivOfRingEquiv eB q.asIdeal)
  exact ⟨hq_over_M, (ringKrullDim_eq_of_ringEquiv eTot).symm⟩

/-- Pure-ring version of `pointBlowup_chart_ordMax`: composes `e_st : R ≃+* B_I_q` with
`eB : B_I ≃+* B_M` and reduces to `pointBlowup_ordMax_of_chart_equiv` with all rings abstract. -/
private theorem pointBlowup_ordMax_of_two_equivs {S R : Type u} [CommRing S] [IsRegularLocalRing S]
    [CommRing R] [IsRegularLocalRing R] (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (j : Fin 3) {I_S : Ideal S}
    {f : S} (hf0 : f ≠ 0) (hf_prime : (Ideal.span {f}).IsPrime)
    {f_B : (maximalIdeal S).affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j))}
    (hf_eq : algebraMap S _ f = algebraMap S _ (paramTuple u v z j) ^ ordMax f * f_B)
    {q : Ideal (I_S.affineBlowup (paramTuple u v z j) (Localization.Away (paramTuple u v z j)))}
    [q.IsPrime]
    (eB : I_S.affineBlowup (paramTuple u v z j) (Localization.Away (paramTuple u v z j)) ≃+*
      (maximalIdeal S).affineBlowup (paramTuple u v z j) (Localization.Away (paramTuple u v z j)))
    (heB_val : ∀ b, (eB b).1 = b.1)
    (e_st : R ≃+* Localization.AtPrime q)
    {J : Ideal R} [J.IsPrime] {f' : R} (hf' : J = Ideal.span {f'}) (hf'0 : f' ≠ 0)
    (hJT_I : J.map e_st.toRingHom =
      (((Ideal.span {f}).map (algebraMap S (Localization.Away (paramTuple u v z j)))).comap
        (algebraMap (I_S.affineBlowup (paramTuple u v z j)
          (Localization.Away (paramTuple u v z j))) (Localization.Away (paramTuple u v z j)))).map
        (algebraMap _ (Localization.AtPrime q))) :
    have _ : (q.map eB.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv eB
    ordMax (algebraMap _ (Localization.AtPrime (q.map eB.toRingHom)) f_B) = ordMax f' := by
  have _ : (q.map eB.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv eB
  let eLoc := localizationAtPrimeEquivOfRingEquiv eB q
  let eTot : R ≃+* Localization.AtPrime (q.map eB.toRingHom) := e_st.trans eLoc
  have hJT_M := (ideal_map_trans_eq e_st eLoc hJT_I).trans
    (ideal_map_localization_equiv eB heB_val q _)
  have hJT_prin := hJT_M.symm.trans (ideal_map_span_singleton eTot hf')
  have hJT_prime := isPrime_span_ringEquiv eTot hf'
  exact pointBlowup_ordMax_of_chart_equiv hdim hspan j hf0 hf_prime hf_eq
    (q.map eB.toRingHom) eTot hf'0 hJT_prin hJT_prime

/-- Identify `ordMax` of the strict transform `f_B` at `q.map eB` with `multAt (H.strictTransform I
hI) η'`. -/
private theorem pointBlowup_chart_ordMax {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (I : W.IdealSheafData) [IsRegular I.subscheme]
    (hI : I.comap ι ≠ ⊥) {y : W}
    (hdimy : ringKrullDim (W.presheaf.stalk y) = 3)
    {u v z : W.presheaf.stalk y} (hspan : Ideal.span {u, v, z} = maximalIdeal (W.presheaf.stalk y))
    (j : Fin 3) {f : W.presheaf.stalk y} (hf : ι.ker.stalkIdeal y = Ideal.span {f})
    {f_B : (maximalIdeal (W.presheaf.stalk y)).affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j))}
    (hf_eq : algebraMap _ _ f = algebraMap _ _ (paramTuple u v z j) ^ ordMax f * f_B)
    {η' : I.blowup} (q : PrimeSpectrum ((I.stalkIdeal y).affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j))))
    (ha_I : paramTuple u v z j ∈ I.stalkIdeal y)
    (hψq : (affineBlowupι (Localization.Away (paramTuple u v z j)) ha_I ≫
      blowupStalkChart I y) q = η')
    (hπ : I.blowupToBase η' = y)
    (hη'_range : η' ∈ Set.range (I.blowupMap ι))
    (eB : ((I.stalkIdeal y).affineBlowup (paramTuple u v z j)
        (Localization.Away (paramTuple u v z j))) ≃+*
      ((maximalIdeal (W.presheaf.stalk y)).affineBlowup (paramTuple u v z j)
        (Localization.Away (paramTuple u v z j))))
    (heB_val : ∀ b, (eB b).1 = b.1) :
    have _ : q.asIdeal.IsPrime := q.2
    have _ : (q.asIdeal.map eB.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv eB
    ordMax (algebraMap _ (Localization.AtPrime (q.asIdeal.map eB.toRingHom)) f_B) =
      multAt (H.strictTransform I hI) η' := by
  subst hψq
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ := H.isClosedImmersion
  have _ := H.isIntegralX
  have _ := (H.strictTransform I hI).isNoetherianW
  have _ := (H.strictTransform I hI).isRegularW
  have _ := (H.strictTransform I hI).isIntegralX
  have _ := (H.strictTransform I hI).isClosedImmersion
  let a := paramTuple u v z j
  let ψ := affineBlowupι (Localization.Away a) ha_I ≫ blowupStalkChart I y
  have _ : IsRegularLocalRing (W.presheaf.stalk y) := H.isRegularW.isRegularLocalRing_stalk y
  have _ : IsRegularLocalRing (I.blowup.presheaf.stalk (ψ q)) :=
    (H.strictTransform I hI).isRegularW.isRegularLocalRing_stalk (ψ q)
  have _ : q.asIdeal.IsPrime := q.2
  have _ : ((I.blowupMap ι).ker.stalkIdeal (ψ q)).IsPrime :=
    isPrime_stalkIdeal_of_mem_range (I.blowupMap ι) hη'_range
  have hf0 : f ≠ 0 := fun h0 ↦ H.ker_stalkIdeal_ne_bot y (by rw [hf, h0, Ideal.span_singleton_zero])
  have hy_range : y ∈ Set.range ι := by
    obtain ⟨z', hz'⟩ := hη'_range
    refine ⟨(I.comap ι).blowupToBase z', ?_⟩
    change ((I.comap ι).blowupToBase ≫ ι) z' = y
    rw [← I.blowupMap_blowupToBase]
    change I.blowupToBase (I.blowupMap ι z') = y
    rw [hz', hπ]
  have hf_prime : (Ideal.span {f}).IsPrime := hf ▸ isPrime_stalkIdeal_of_mem_range ι hy_range
  obtain ⟨f', hf'⟩ := (H.strictTransform I hI).locallyPrincipal (ψ q)
  have hf'0 : f' ≠ 0 := fun h0 ↦
    (H.strictTransform I hI).ker_stalkIdeal_ne_bot (ψ q)
      (by rw [hf', h0, Ideal.span_singleton_zero])
  have hJT_I := stalkIdeal_strictTransform_affineBlowup_eq ι I y ha_I q
  rw [hf] at hJT_I
  rw [multAt_eq_ordMax (H.strictTransform I hI) (ψ q) hf']
  exact pointBlowup_ordMax_of_two_equivs hdimy hspan j hf0 hf_prime hf_eq eB heB_val
    (blowupStalkChartAffineEquiv I y ha_I q) hf' hf'0 hJT_I

/-- Linear chart data for an equimultiple curve `η'` lying over a closed point `y` along any
ring isomorphism `eB : B_I ≃+* B_M` preserving `Subtype.val` and `algebraMap`. -/
private theorem closedPointIdeal_chart_data {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (I : W.IdealSheafData) [IsRegular I.subscheme]
    (hI : I.comap ι ≠ ⊥) {m : ℕ} (hm : 2 ≤ m) (hmax : ∀ w : W, multAt H w ≤ m)
    (hperm : ∀ w ∈ (I.support : Set W), ι.ker.stalkIdeal w ≤ I.stalkIdeal w ^ multAt H w)
    {y : W} (hdimy : ringKrullDim (W.presheaf.stalk y) = 3)
    {u v z : W.presheaf.stalk y} (hspan : Ideal.span {u, v, z} = maximalIdeal (W.presheaf.stalk y))
    {f : W.presheaf.stalk y} (hf : ι.ker.stalkIdeal y = Ideal.span {f}) (hf0 : f ≠ 0)
    (hord : ordMax f = m) (j : Fin 3)
    {η' : I.blowup} (hη' : η' ∈ equimultipleCurves (H.strictTransform I hI) m)
    (hπ : I.blowupToBase η' = y)
    (q : PrimeSpectrum ((I.stalkIdeal y).affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j))))
    (ha_I : paramTuple u v z j ∈ I.stalkIdeal y)
    (hψq : (affineBlowupι (Localization.Away (paramTuple u v z j)) ha_I ≫
      blowupStalkChart I y) q = η')
    (eB : ((I.stalkIdeal y).affineBlowup (paramTuple u v z j)
        (Localization.Away (paramTuple u v z j))) ≃+*
      ((maximalIdeal (W.presheaf.stalk y)).affineBlowup (paramTuple u v z j)
        (Localization.Away (paramTuple u v z j))))
    (heB_val : ∀ b, (eB b).1 = b.1)
    (heB_alg : ∀ r : W.presheaf.stalk y, eB (algebraMap _ _ r) = algebraMap _ _ r) :
    let S := W.presheaf.stalk y
    let a := paramTuple u v z j
    let B_M := (maximalIdeal S).affineBlowup a (Localization.Away a)
    have _ : IsRegularLocalRing S := H.isRegularW.isRegularLocalRing_stalk y
    let ψ_M : B_M →+* MvPolynomial (Fin 2) (ResidueField S) :=
      (pointBlowupQuotEquiv hdimy hspan j).toRingHom.comp
        (Ideal.Quotient.mk (Ideal.span {algebraMap S B_M a}))
    ∃ (L : Fin 3 → ResidueField S) (c : ResidueField S),
      L ≠ 0 ∧ c ≠ 0 ∧
      (q.asIdeal.map eB.toRingHom).map ψ_M =
        Ideal.span {dehomogChart (ResidueField S) j (lipLinF L)} ∧
      initialForm hdimy hspan (ordMax f) (mem_maximalIdeal_pow_ordMax hf0) =
        MvPolynomial.C c * (lipLinF L) ^ ordMax f ∧
      (dehomogChart (ResidueField S) j (lipLinF L)).totalDegree = 1 := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ := H.isClosedImmersion
  have _ := H.isIntegralX
  have _ : IsRegularLocalRing (W.presheaf.stalk y) := H.isRegularW.isRegularLocalRing_stalk y
  let H' := H.strictTransform I hI
  obtain ⟨f_B, ⟨hf_eq, _⟩, _⟩ :=
    existsUnique_strictTransform_pointBlowup hdimy hspan j (mem_maximalIdeal_pow_ordMax hf0)
  have hη'_range : η' ∈ Set.range (I.blowupMap ι) :=
    equimultipleLocus_subset_range H' (by omega : 1 ≤ m) hη'.1
  obtain ⟨hq_over, hdim_q⟩ :=
    pointBlowup_chart_over_and_dim I j q ha_I hψq hπ eB heB_alg
  have hord_q :=
    pointBlowup_chart_ordMax H I hI hdimy hspan j hf hf_eq q ha_I hψq hπ hη'_range eB heB_val
  have hmult_eq : multAt H' η' = m := by
    have hle : multAt H' η' ≤ multAt H y :=
      hπ ▸ multAt_strictTransform_le_of_isRegular_subscheme H I hI hperm η'
    exact le_antisymm (hle.trans (hmax y)) hη'.1
  have _ := H'.isNoetherianW
  have _ := H'.isRegularW
  let q_M := q.asIdeal.map eB.toRingHom
  have _ : q.asIdeal.IsPrime := q.2
  have _ : q_M.IsPrime := Ideal.map_isPrime_of_equiv eB
  have _ : IsRegularRing ((maximalIdeal (W.presheaf.stalk y)).affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j))) := isRegularRing_pointBlowup hdimy hspan j
  have _ : IsRegularLocalRing (Localization.AtPrime q_M) := isRegularRing_iff.mp inferInstance q_M
  have hdim_q2 : ringKrullDim (Localization.AtPrime q_M) = 2 := by
    rw [hdim_q, ringKrullDim_stalk_eq_coheight, hη'.2]; rfl
  have hord_q' : ordMax (algebraMap _ (Localization.AtPrime q_M) f_B) = ordMax f := by
    rw [hord_q, hmult_eq, hord]
  exact pointBlowup_dim3_curvePrime_linear hdimy hspan j hf0 (by omega) hf_eq q_M hq_over
    hdim_q2 hord_q'

/-- Regularity half of the closed-points blowup theorem for any ideal sheaf `I` supported on closed
points of `equimultipleLocus H m` whose stalk ideals at support points are maximal. -/
private theorem closedPointsIdeal_exceptional_curve_regular {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (hEq3 : EquidimThree W)
    {m : ℕ} (hm : 2 ≤ m) (hmax : ∀ w : W, multAt H w ≤ m)
    (I : W.IdealSheafData) [IsRegular I.subscheme] (hI : I.comap ι ≠ ⊥)
    (hsupp_closed : ∀ y ∈ (I.support : Set W), IsClosed ({y} : Set W))
    (hsupp_sub : (I.support : Set W) ⊆ equimultipleLocus H m)
    (hstalk : ∀ y ∈ (I.support : Set W), I.stalkIdeal y = maximalIdeal (W.presheaf.stalk y))
    (hperm : ∀ w ∈ (I.support : Set W), ι.ker.stalkIdeal w ≤ I.stalkIdeal w ^ multAt H w)
    {η' : I.blowup} (hη' : η' ∈ equimultipleCurves (H.strictTransform I hI) m)
    (hy_supp : I.blowupToBase η' ∈ (I.support : Set W)) :
    IsRegularCurve I.blowup η' := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ := (H.strictTransform I hI).isNoetherianW
  have _ := (H.strictTransform I hI).isRegularW
  let y := I.blowupToBase η'
  have _ : IsRegularLocalRing (W.presheaf.stalk y) := H.isRegularW.isRegularLocalRing_stalk y
  have hIy : I.stalkIdeal y = maximalIdeal (W.presheaf.stalk y) := hstalk y hy_supp
  have hdimy : ringKrullDim (W.presheaf.stalk y) = 3 := hEq3 y (hsupp_closed y hy_supp)
  obtain ⟨u, v, z, hspan⟩ := exists_span_three_eq_maximalIdeal hdimy
  obtain ⟨f, hf⟩ := H.locallyPrincipal y
  have hf0 : f ≠ 0 := fun h0 ↦ H.ker_stalkIdeal_ne_bot y (by rw [hf, h0, Ideal.span_singleton_zero])
  have hord : ordMax f = m := by
    rw [← multAt_eq_ordMax H y hf]; exact le_antisymm (hmax y) (hsupp_sub hy_supp)
  rw [isRegularCurve_iff_forall_ne]
  intro w' hw'_cl _
  have hsp : η' ⤳ w' := specializes_iff_mem_closure.mpr hw'_cl
  have hw'_base : I.blowupToBase w' = y := by
    have hsp_y : y ⤳ I.blowupToBase w' := hsp.map I.blowupToBase.continuous
    exact Set.mem_singleton_iff.mp ((hsupp_closed y hy_supp).closure_eq ▸
      specializes_iff_mem_closure.mp hsp_y)
  obtain ⟨u₀, hu₀, -⟩ := exists_blowupStalkChart_eq_of_blowupToBase_eq I y hw'_base
  have hs_span : Ideal.span (Set.range (paramTuple u v z)) = I.stalkIdeal y :=
    (span_range_paramTuple hspan).trans hIy.symm
  obtain ⟨j, Q, hQj⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_opensRange_affineBlowupι (I := I.stalkIdeal y) hs_span).ge
      (show u₀ ∈ (⊤ : (Proj (grade (I.stalkIdeal y))).Opens) from trivial))
  let a := paramTuple u v z j
  have ha_I : a ∈ I.stalkIdeal y := hs_span ▸ Ideal.subset_span ⟨j, rfl⟩
  let B_I := (I.stalkIdeal y).affineBlowup a (Localization.Away a)
  let ψ_sch : Spec (.of B_I) ⟶ I.blowup :=
    affineBlowupι (Localization.Away a) ha_I ≫ blowupStalkChart I y
  have hψQ : ψ_sch Q = w' := by
    change blowupStalkChart I y (affineBlowupι (Localization.Away a) ha_I Q) = w'
    rw [hQj, hu₀]
  have hiso_ψ : IsIso (ψ_sch.stalkMap Q) := by
    dsimp only [ψ_sch]; rw [Scheme.Hom.stalkMap_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_stalkMap_blowupStalkChart I y _) inferInstance
  obtain ⟨q, hq_prime, hqQ, hψq, hmap_stalk⟩ :=
    exists_prime_le_of_specializes_of_isIso_stalkMap ψ_sch Q (hψQ.symm ▸ hsp)
  let B_M := (maximalIdeal (W.presheaf.stalk y)).affineBlowup a (Localization.Away a)
  let eB : B_I ≃+* B_M := affineBlowupEquivOfEq hIy a
  let ψ_M : B_M →+* MvPolynomial (Fin 2) (ResidueField (W.presheaf.stalk y)) :=
    (pointBlowupQuotEquiv hdimy hspan j).toRingHom.comp
      (Ideal.Quotient.mk (Ideal.span {algebraMap (W.presheaf.stalk y) B_M a}))
  obtain ⟨L, _, _, _, hq_map, _, hdeg1⟩ :=
    closedPointIdeal_chart_data H I hI hm hmax hperm hdimy hspan hf hf0 hord j hη' rfl
      ⟨q, hq_prime⟩ ha_I hψq eB (affineBlowupEquivOfEq_val hIy a)
      (affineBlowupEquivOfEq_algebraMap hIy a)
  obtain ⟨eQuot⟩ := ringEquiv_quotient_linear_mvPoly2 hdeg1
  let g_lin : MvPolynomial (Fin 2) (ResidueField (W.presheaf.stalk y)) :=
    dehomogChart (ResidueField (W.presheaf.stalk y)) j (lipLinF L)
  let φ : B_I →+* Polynomial (ResidueField (W.presheaf.stalk y)) :=
    eQuot.toRingHom.comp ((Ideal.Quotient.mk (Ideal.span {g_lin})).comp (ψ_M.comp eB.toRingHom))
  have hφ_surj : Function.Surjective φ :=
    eQuot.surjective.comp (Ideal.Quotient.mk_surjective.comp
      (((pointBlowupQuotEquiv hdimy hspan j).surjective.comp Ideal.Quotient.mk_surjective).comp
        eB.surjective))
  have hker_φ : RingHom.ker φ = q := by
    have hψM_surj : Function.Surjective ψ_M :=
      (pointBlowupQuotEquiv hdimy hspan j).surjective.comp Ideal.Quotient.mk_surjective
    have hker_ψM : RingHom.ker ψ_M = Ideal.span {algebraMap (W.presheaf.stalk y) B_M a} := by
      ext b
      change pointBlowupQuotEquiv hdimy hspan j
        (Ideal.Quotient.mk (Ideal.span {algebraMap _ B_M a}) b) = 0 ↔ _
      rw [map_eq_zero_iff _ (pointBlowupQuotEquiv hdimy hspan j).injective,
        Ideal.Quotient.eq_zero_iff_mem]
    have ha_qM : algebraMap (W.presheaf.stalk y) B_M a ∈ q.map eB.toRingHom := by
      have hq_over_I : q.comap (algebraMap (W.presheaf.stalk y) B_I) =
          maximalIdeal (W.presheaf.stalk y) :=
        comap_eq_maximalIdeal_of_affineBlowupι_eq I ha_I ⟨q, hq_prime⟩ hψq rfl
      have haqI : algebraMap (W.presheaf.stalk y) B_I a ∈ q := by
        rw [← Ideal.mem_comap, hq_over_I]
        exact span_range_paramTuple hspan ▸ Ideal.subset_span ⟨j, rfl⟩
      rw [← affineBlowupEquivOfEq_algebraMap hIy a a]
      exact Ideal.mem_map_of_mem eB.toRingHom haqI
    have hker_le_qM : RingHom.ker ψ_M ≤ q.map eB.toRingHom := by
      rw [hker_ψM, Ideal.span_singleton_le_iff_mem]; exact ha_qM
    ext b
    change eQuot (Ideal.Quotient.mk _ (ψ_M (eB b))) = 0 ↔ b ∈ q
    rw [map_eq_zero_iff _ eQuot.injective, Ideal.Quotient.eq_zero_iff_mem]
    change ψ_M (eB b) ∈ Ideal.span {g_lin} ↔ b ∈ q
    dsimp only [g_lin]; rw [← hq_map]
    have h1 : ψ_M (eB b) ∈ (q.map eB.toRingHom).map ψ_M ↔ eB b ∈ q.map eB.toRingHom :=
      SetLike.ext_iff.mp (comap_map_of_surjective_ker_le hψM_surj hker_le_qM) (eB b)
    rw [h1, Ideal.mem_map_iff_of_surjective eB.toRingHom eB.surjective]
    exact ⟨fun ⟨x, hx, hxb⟩ ↦ eB.injective hxb ▸ hx, fun hb ↦ ⟨b, hb, rfl⟩⟩
  have _ : Q.asIdeal.IsPrime := Q.2
  rw [← hψQ]
  exact isRegularLocalRing_quotient_of_equiv_surjective _ hmap_stalk φ hφ_surj hker_φ hqQ

/-- Uniqueness half of the closed-points blowup theorem: at most one equimultiple curve of
multiplicity `m` lies in the fiber `π⁻¹(y)` over each closed point `y ∈ I.support`. -/
private theorem closedPointsIdeal_exceptional_curve_unique {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (hEq3 : EquidimThree W)
    {m : ℕ} (hm : 2 ≤ m) (hmax : ∀ w : W, multAt H w ≤ m)
    (I : W.IdealSheafData) [IsRegular I.subscheme] (hI : I.comap ι ≠ ⊥)
    (hsupp_closed : ∀ y ∈ (I.support : Set W), IsClosed ({y} : Set W))
    (hsupp_sub : (I.support : Set W) ⊆ equimultipleLocus H m)
    (hstalk : ∀ y ∈ (I.support : Set W), I.stalkIdeal y = maximalIdeal (W.presheaf.stalk y))
    (hperm : ∀ w ∈ (I.support : Set W), ι.ker.stalkIdeal w ≤ I.stalkIdeal w ^ multAt H w)
    {y : W} (hy_supp : y ∈ (I.support : Set W))
    {η₁' η₂' : I.blowup}
    (hη₁' : η₁' ∈ equimultipleCurves (H.strictTransform I hI) m)
    (hη₂' : η₂' ∈ equimultipleCurves (H.strictTransform I hI) m)
    (hπ₁ : I.blowupToBase η₁' = y) (hπ₂ : I.blowupToBase η₂' = y) :
    η₁' = η₂' := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ : IsRegularLocalRing (W.presheaf.stalk y) := H.isRegularW.isRegularLocalRing_stalk y
  have hIy : I.stalkIdeal y = maximalIdeal (W.presheaf.stalk y) := hstalk y hy_supp
  have hdimy : ringKrullDim (W.presheaf.stalk y) = 3 := hEq3 y (hsupp_closed y hy_supp)
  obtain ⟨u, v, z, hspan⟩ := exists_span_three_eq_maximalIdeal hdimy
  obtain ⟨f, hf⟩ := H.locallyPrincipal y
  have hf0 : f ≠ 0 := fun h0 ↦ H.ker_stalkIdeal_ne_bot y (by rw [hf, h0, Ideal.span_singleton_zero])
  have hord : ordMax f = m := by
    rw [← multAt_eq_ordMax H y hf]; exact le_antisymm (hmax y) (hsupp_sub hy_supp)
  have hs_span : Ideal.span (Set.range (paramTuple u v z)) = I.stalkIdeal y :=
    (span_range_paramTuple hspan).trans hIy.symm
  obtain ⟨u₁, hu₁, -⟩ := exists_blowupStalkChart_eq_of_blowupToBase_eq I y hπ₁
  obtain ⟨u₂, hu₂, -⟩ := exists_blowupStalkChart_eq_of_blowupToBase_eq I y hπ₂
  obtain ⟨j₁, q₁, hq₁⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_opensRange_affineBlowupι (I := I.stalkIdeal y) hs_span).ge
      (show u₁ ∈ (⊤ : (Proj (grade (I.stalkIdeal y))).Opens) from trivial))
  obtain ⟨j₂, q₂, hq₂⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_opensRange_affineBlowupι (I := I.stalkIdeal y) hs_span).ge
      (show u₂ ∈ (⊤ : (Proj (grade (I.stalkIdeal y))).Opens) from trivial))
  have hsame_chart : ∀ (j : Fin 3) (ha_I : paramTuple u v z j ∈ I.stalkIdeal y)
      (p₁ p₂ : PrimeSpectrum ((I.stalkIdeal y).affineBlowup (paramTuple u v z j)
        (Localization.Away (paramTuple u v z j)))),
      (affineBlowupι (Localization.Away (paramTuple u v z j)) ha_I ≫
        blowupStalkChart I y) p₁ = η₁' →
      (affineBlowupι (Localization.Away (paramTuple u v z j)) ha_I ≫
        blowupStalkChart I y) p₂ = η₂' → η₁' = η₂' := by
    intro j ha_I p₁ p₂ hp₁ hp₂
    let a := paramTuple u v z j
    let B_I := (I.stalkIdeal y).affineBlowup a (Localization.Away a)
    let B_M := (maximalIdeal (W.presheaf.stalk y)).affineBlowup a (Localization.Away a)
    let eB : B_I ≃+* B_M := affineBlowupEquivOfEq hIy a
    let ψ_M : B_M →+* MvPolynomial (Fin 2) (ResidueField (W.presheaf.stalk y)) :=
      (pointBlowupQuotEquiv hdimy hspan j).toRingHom.comp
        (Ideal.Quotient.mk (Ideal.span {algebraMap (W.presheaf.stalk y) B_M a}))
    obtain ⟨L₁, _, hL₁, _, hmap₁, hF₁, _⟩ :=
      closedPointIdeal_chart_data H I hI hm hmax hperm hdimy hspan hf hf0 hord j hη₁' hπ₁
        p₁ ha_I hp₁ eB (affineBlowupEquivOfEq_val hIy a) (affineBlowupEquivOfEq_algebraMap hIy a)
    obtain ⟨L₂, c₂, hL₂, hc₂, hmap₂, hF₂, _⟩ :=
      closedPointIdeal_chart_data H I hI hm hmax hperm hdimy hspan hf hf0 hord j hη₂' hπ₂
        p₂ ha_I hp₂ eB (affineBlowupEquivOfEq_val hIy a) (affineBlowupEquivOfEq_algebraMap hIy a)
    obtain ⟨lam, hlam, hL_eq⟩ :=
      exists_smul_eq_of_linForm_pow_eq hL₁ hL₂ hc₂ (by omega) (hF₁.symm.trans hF₂)
    have hlin_smul : lipLinF L₂ = MvPolynomial.C lam * lipLinF L₁ := by
      rw [hL_eq]
      change ∑ i : Fin 3, MvPolynomial.C (lam * L₁ i) * MvPolynomial.X i =
        MvPolynomial.C lam * ∑ i : Fin 3, MvPolynomial.C (L₁ i) * MvPolynomial.X i
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, mul_assoc]
    have hmap_eq : (p₁.asIdeal.map eB.toRingHom).map ψ_M =
        (p₂.asIdeal.map eB.toRingHom).map ψ_M := by
      rw [hmap₁, hmap₂, hlin_smul, map_mul]
      have hC : dehomogChart (ResidueField (W.presheaf.stalk y)) j (MvPolynomial.C lam) =
          MvPolynomial.C lam := by
        rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
      rw [hC]
      exact (Ideal.span_singleton_mul_left_unit
        ((isUnit_iff_ne_zero.mpr hlam).map MvPolynomial.C) _).symm
    have hψM_surj : Function.Surjective ψ_M :=
      (pointBlowupQuotEquiv hdimy hspan j).surjective.comp Ideal.Quotient.mk_surjective
    have hker_ψM : RingHom.ker ψ_M = Ideal.span {algebraMap (W.presheaf.stalk y) B_M a} := by
      ext b
      change pointBlowupQuotEquiv hdimy hspan j
        (Ideal.Quotient.mk (Ideal.span {algebraMap _ B_M a}) b) = 0 ↔ _
      rw [map_eq_zero_iff _ (pointBlowupQuotEquiv hdimy hspan j).injective,
        Ideal.Quotient.eq_zero_iff_mem]
    have hker_le_p : ∀ (p : PrimeSpectrum B_I) (η'' : I.blowup),
        (affineBlowupι (Localization.Away a) ha_I ≫ blowupStalkChart I y) p = η'' →
        I.blowupToBase η'' = y → RingHom.ker ψ_M ≤ p.asIdeal.map eB.toRingHom := by
      intro p η'' hp hπ''
      rw [hker_ψM, Ideal.span_singleton_le_iff_mem]
      have hp_over := comap_eq_maximalIdeal_of_affineBlowupι_eq I ha_I p hp hπ''
      rw [← affineBlowupEquivOfEq_algebraMap hIy a a]
      exact Ideal.mem_map_of_mem eB.toRingHom (by
        rw [← Ideal.mem_comap, hp_over]
        exact span_range_paramTuple hspan ▸ Ideal.subset_span ⟨j, rfl⟩)
    have hM_eq : p₁.asIdeal.map eB.toRingHom = p₂.asIdeal.map eB.toRingHom := by
      rw [← comap_map_of_surjective_ker_le hψM_surj (hker_le_p p₁ η₁' hp₁ hπ₁),
        ← comap_map_of_surjective_ker_le hψM_surj (hker_le_p p₂ η₂' hp₂ hπ₂), hmap_eq]
    have hp_eq : p₁ = p₂ := PrimeSpectrum.ext <| by
      ext b
      have h1 := SetLike.ext_iff.mp hM_eq (eB b)
      simp only [Ideal.mem_map_iff_of_surjective eB.toRingHom eB.surjective] at h1
      exact ⟨fun hb ↦ by obtain ⟨x, hx, hxb⟩ := h1.mp ⟨b, hb, rfl⟩; exact eB.injective hxb ▸ hx,
        fun hb ↦ by obtain ⟨x, hx, hxb⟩ := h1.mpr ⟨b, hb, rfl⟩; exact eB.injective hxb ▸ hx⟩
    rw [← hp₁, ← hp₂, hp_eq]
  have ha₁ : paramTuple u v z j₁ ∈ I.stalkIdeal y := hs_span ▸ Ideal.subset_span ⟨j₁, rfl⟩
  have ha₂ : paramTuple u v z j₂ ∈ I.stalkIdeal y := hs_span ▸ Ideal.subset_span ⟨j₂, rfl⟩
  have hψ₁ : (affineBlowupι (Localization.Away (paramTuple u v z j₁)) ha₁ ≫
      blowupStalkChart I y) q₁ = η₁' := by
    change blowupStalkChart I y
      (affineBlowupι (Localization.Away (paramTuple u v z j₁)) ha₁ q₁) = η₁'
    rw [hq₁, hu₁]
  have hψ₂ : (affineBlowupι (Localization.Away (paramTuple u v z j₂)) ha₂ ≫
      blowupStalkChart I y) q₂ = η₂' := by
    change blowupStalkChart I y
      (affineBlowupι (Localization.Away (paramTuple u v z j₂)) ha₂ q₂) = η₂'
    rw [hq₂, hu₂]
  by_cases hj : j₁ = j₂
  · subst hj; exact hsame_chart j₁ ha₁ q₁ q₂ hψ₁ hψ₂
  · let a₁ := paramTuple u v z j₁
    let a₂ := paramTuple u v z j₂
    let eB₁ := affineBlowupEquivOfEq hIy a₁
    let eB₂ := affineBlowupEquivOfEq hIy a₂
    obtain ⟨L₁, _, hL₁, _, _, hF₁, hdeg₁⟩ :=
      closedPointIdeal_chart_data H I hI hm hmax hperm hdimy hspan hf hf0 hord j₁ hη₁' hπ₁
        q₁ ha₁ hψ₁ eB₁ (affineBlowupEquivOfEq_val hIy a₁)
        (affineBlowupEquivOfEq_algebraMap hIy a₁)
    obtain ⟨L₂, c₂, hL₂, hc₂, hmap₂, hF₂, _⟩ :=
      closedPointIdeal_chart_data H I hI hm hmax hperm hdimy hspan hf hf0 hord j₂ hη₂' hπ₂
        q₂ ha₂ hψ₂ eB₂ (affineBlowupEquivOfEq_val hIy a₂)
        (affineBlowupEquivOfEq_algebraMap hIy a₂)
    obtain ⟨lam, hlam, hL_eq⟩ :=
      exists_smul_eq_of_linForm_pow_eq hL₁ hL₂ hc₂ (by omega) (hF₁.symm.trans hF₂)
    have hswap_lt : (Equiv.swap j₂ 2 j₁).1 < 2 := by
      have hne2 : Equiv.swap j₂ 2 j₁ ≠ 2 := fun h ↦ hj <| by
        have := congrArg (Equiv.swap j₂ 2) h; simpa using this
      have hlt3 := (Equiv.swap j₂ 2 j₁).2
      have hval_ne : (Equiv.swap j₂ 2 j₁).1 ≠ 2 := fun h ↦ hne2 (Fin.ext h)
      omega
    let r : Fin 2 := ⟨(Equiv.swap j₂ 2 j₁).1, hswap_lt⟩
    have hr : Equiv.swap j₂ 2 (Fin.castSucc r) = j₁ := by
      have h1 : Fin.castSucc r = Equiv.swap j₂ 2 j₁ := Fin.ext rfl
      rw [h1, Equiv.swap_apply_self]
    let B_I₂ := (I.stalkIdeal y).affineBlowup a₂ (Localization.Away a₂)
    let B_M₂ := (maximalIdeal (W.presheaf.stalk y)).affineBlowup a₂ (Localization.Away a₂)
    let ψ_M₂ : B_M₂ →+* MvPolynomial (Fin 2) (ResidueField (W.presheaf.stalk y)) :=
      (pointBlowupQuotEquiv hdimy hspan j₂).toRingHom.comp
        (Ideal.Quotient.mk (Ideal.span {algebraMap (W.presheaf.stalk y) B_M₂ a₂}))
    have hdeg₁_L₂ :
        (dehomogChart (ResidueField (W.presheaf.stalk y)) j₁ (lipLinF L₂)).totalDegree = 1 := by
      have hlin_smul : lipLinF L₂ = MvPolynomial.C lam * lipLinF L₁ := by
        rw [hL_eq]
        change ∑ i : Fin 3, MvPolynomial.C (lam * L₁ i) * MvPolynomial.X i =
          MvPolynomial.C lam * ∑ i : Fin 3, MvPolynomial.C (L₁ i) * MvPolynomial.X i
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, mul_assoc]
      rw [hlin_smul, map_mul]
      have hC : dehomogChart (ResidueField (W.presheaf.stalk y)) j₁ (MvPolynomial.C lam) =
          MvPolynomial.C lam := by
        rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
      rw [hC, ← MvPolynomial.smul_eq_C_mul]
      have hsmul : (lam • dehomogChart (ResidueField (W.presheaf.stalk y)) j₁
          (lipLinF L₁)).totalDegree =
          (dehomogChart (ResidueField (W.presheaf.stalk y)) j₁ (lipLinF L₁)).totalDegree :=
        le_antisymm (MvPolynomial.totalDegree_smul_le lam _) (by
          have h := MvPolynomial.totalDegree_smul_le lam⁻¹
            (lam • dehomogChart (ResidueField (W.presheaf.stalk y)) j₁ (lipLinF L₁))
          rwa [inv_smul_smul₀ hlam] at h)
      rw [hsmul]; exact hdeg₁
    have hnot_u : ¬ IsUnit (dehomogChart (ResidueField (W.presheaf.stalk y)) j₂ (lipLinF L₂)) := by
      intro hu
      have htop : (q₂.asIdeal.map eB₂.toRingHom).map ψ_M₂ = ⊤ :=
        hmap₂ ▸ Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_singleton_self _) hu
      have hψM₂_surj : Function.Surjective ψ_M₂ :=
        (pointBlowupQuotEquiv hdimy hspan j₂).surjective.comp Ideal.Quotient.mk_surjective
      have hq₂_over := comap_eq_maximalIdeal_of_affineBlowupι_eq I ha₂ q₂ hψ₂ hπ₂
      have hker_le : RingHom.ker ψ_M₂ ≤ q₂.asIdeal.map eB₂.toRingHom := by
        intro b hb
        have hb' : b ∈ Ideal.span {algebraMap (W.presheaf.stalk y) B_M₂ a₂} := by
          have : pointBlowupQuotEquiv hdimy hspan j₂ (Ideal.Quotient.mk _ b) = 0 := hb
          rwa [map_eq_zero_iff _ (pointBlowupQuotEquiv hdimy hspan j₂).injective,
            Ideal.Quotient.eq_zero_iff_mem] at this
        refine (Ideal.span_singleton_le_iff_mem _).mpr ?_ hb'
        rw [← affineBlowupEquivOfEq_algebraMap hIy a₂ a₂]
        exact Ideal.mem_map_of_mem eB₂.toRingHom (by
          rw [← Ideal.mem_comap, hq₂_over]
          exact span_range_paramTuple hspan ▸ Ideal.subset_span ⟨j₂, rfl⟩)
      have _ : q₂.asIdeal.IsPrime := q₂.2
      have _ : (q₂.asIdeal.map eB₂.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv eB₂
      exact (isPrime_map_of_surjective_ker_le hψM₂_surj hker_le).ne_top htop
    have hXr_not : (MvPolynomial.X r : MvPolynomial (Fin 2) (ResidueField (W.presheaf.stalk y))) ∉
        Ideal.span {dehomogChart (ResidueField (W.presheaf.stalk y)) j₂ (lipLinF L₂)} :=
      not_mem_span_dehomogChart_X hdeg₁_L₂ hnot_u r hr
    have hdiv_not : (⟨divBy (paramTuple u v z j₁) a₂, Ideal.divBy_mem_affineBlowup ha₁⟩ : B_I₂) ∉
        q₂.asIdeal := by
      intro hmem
      apply hXr_not
      rw [← hmap₂]
      have h1 : ψ_M₂ (eB₂ ⟨divBy (paramTuple u v z j₁) a₂, Ideal.divBy_mem_affineBlowup ha₁⟩) ∈
          (q₂.asIdeal.map eB₂.toRingHom).map ψ_M₂ :=
        Ideal.mem_map_of_mem ψ_M₂ (Ideal.mem_map_of_mem eB₂.toRingHom hmem)
      have heq_el : eB₂ ⟨divBy (paramTuple u v z j₁) a₂, Ideal.divBy_mem_affineBlowup ha₁⟩ =
          ⟨divBy (paramTuple u v z (Equiv.swap j₂ 2 (Fin.castSucc r))) a₂,
            Ideal.divBy_mem_affineBlowup
              (span_range_paramTuple hspan ▸ Ideal.subset_span ⟨_, rfl⟩)⟩ :=
        Subtype.ext (by rw [affineBlowupEquivOfEq_val, hr])
      rw [heq_el] at h1
      have hdiv_eq := pointBlowupQuotEquiv_divBy hdimy hspan j₂ r
      simpa [ψ_M₂] using hdiv_eq ▸ h1
    obtain ⟨q₂', hq₂'⟩ := (mem_range_affineBlowupι_iff ha₂ ha₁ q₂).mpr hdiv_not
    refine hsame_chart j₁ ha₁ q₁ q₂' hψ₁ ?_
    change blowupStalkChart I y (affineBlowupι (Localization.Away (paramTuple u v z j₁)) ha₁ q₂') =
      η₂'
    rw [hq₂', hq₂, hu₂]

/-- **Finite closed points blowup — regularity and uniqueness of exceptional equimultiple curves**:
if `Z : Closeds W` is a closed set of closed points contained in `equimultipleLocus H m`
(`2 ≤ m = max mult`), then blowing up `I := vanishingIdeal Z` creates at most one equimultiple
curve of multiplicity `m` in each fiber `π⁻¹(y)` (`y ∈ Z`), and every such exceptional curve is
regular (`IsRegularCurve I.blowup η'`). -/
theorem finitePointsBlowup_exceptional_curves_regular {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (hEq3 : EquidimThree W)
    {m : ℕ} (hm : 2 ≤ m) (hmax : ∀ w : W, multAt H w ≤ m)
    (Z : Closeds W) (hZ_closed : ∀ y ∈ (Z : Set W), IsClosed ({y} : Set W))
    (hZ_sub : (Z : Set W) ⊆ equimultipleLocus H m) :
    have _ := H.isNoetherianW
    have _ := H.isRegularW
    have _ : IsRegular (Scheme.IdealSheafData.vanishingIdeal Z).subscheme :=
      isRegular_subscheme_vanishingIdeal_finiteClosedPoints Z hZ_closed
    have hI : (Scheme.IdealSheafData.vanishingIdeal Z).comap ι ≠ ⊥ :=
      comap_ne_bot_vanishingIdeal_of_subset_equimultipleLocus H hm Z hZ_sub
    let I := Scheme.IdealSheafData.vanishingIdeal Z
    let H' := H.strictTransform I hI
    (∀ η' ∈ equimultipleCurves H' m, I.blowupToBase η' ∈ (Z : Set W) →
      IsRegularCurve I.blowup η') ∧
    (∀ y ∈ (Z : Set W), ∀ η₁' ∈ equimultipleCurves H' m, ∀ η₂' ∈ equimultipleCurves H' m,
      I.blowupToBase η₁' = y → I.blowupToBase η₂' = y → η₁' = η₂') := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ : IsRegular (Scheme.IdealSheafData.vanishingIdeal Z).subscheme :=
    isRegular_subscheme_vanishingIdeal_finiteClosedPoints Z hZ_closed
  have hI : (Scheme.IdealSheafData.vanishingIdeal Z).comap ι ≠ ⊥ :=
    comap_ne_bot_vanishingIdeal_of_subset_equimultipleLocus H hm Z hZ_sub
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  have hsupp_eq : (I.support : Set W) = (Z : Set W) :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal Z
  have hsupp_closed : ∀ y ∈ (I.support : Set W), IsClosed ({y} : Set W) :=
    fun y hy ↦ hZ_closed y (hsupp_eq ▸ hy)
  have hsupp_sub : (I.support : Set W) ⊆ equimultipleLocus H m := hsupp_eq ▸ hZ_sub
  have hstalk : ∀ y ∈ (I.support : Set W), I.stalkIdeal y = maximalIdeal (W.presheaf.stalk y) :=
    fun y hy ↦ stalkIdeal_vanishingIdeal_finiteClosedPoints_of_mem Z hZ_closed (hsupp_eq ▸ hy)
  have hperm := permissible_vanishingIdeal_finiteClosedPoints H Z hZ_closed
  exact ⟨fun η' hη' hyZ ↦
      closedPointsIdeal_exceptional_curve_regular H hEq3 hm hmax I hI hsupp_closed hsupp_sub
        hstalk hperm hη' (hsupp_eq.symm ▸ hyZ),
    fun y hyZ η₁' h₁ η₂' h₂ hπ₁ hπ₂ ↦
      closedPointsIdeal_exceptional_curve_unique H hEq3 hm hmax I hI hsupp_closed hsupp_sub
        hstalk hperm (hsupp_eq.symm ▸ hyZ) h₁ h₂ hπ₁ hπ₂⟩

/-- **Single closed-point blowup — regularity and uniqueness of exceptional equimultiple curves**:
corollary for `I = pointIdeal W y hy`. -/
theorem pointBlowup_exceptional_curves_regular {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (hEq3 : EquidimThree W)
    {m : ℕ} (hm : 2 ≤ m) (hmax : ∀ w : W, multAt H w ≤ m)
    {y : W} (hy : IsClosed ({y} : Set W)) (hy_mem : y ∈ equimultipleLocus H m) :
    have _ := H.isNoetherianW
    have _ := H.isRegularW
    have _ : IsRegular (pointIdeal W y hy).subscheme := isRegular_subscheme_pointIdeal hy
    have hI : (pointIdeal W y hy).comap ι ≠ ⊥ :=
      comap_ne_bot_of_forall_coheight_ge_two H (pointIdeal W y hy) fun w hw ↦ by
        rw [support_pointIdeal] at hw; subst hw
        exact PaperLib.AlgebraicGeometry.coheight_ge_two_of_mem_equimultipleLocus H hm hy_mem
    let I := pointIdeal W y hy
    let H' := H.strictTransform I hI
    (∀ η' ∈ equimultipleCurves H' m, I.blowupToBase η' = y →
      IsRegularCurve I.blowup η') ∧
    (∀ η₁' ∈ equimultipleCurves H' m, ∀ η₂' ∈ equimultipleCurves H' m,
      I.blowupToBase η₁' = y → I.blowupToBase η₂' = y → η₁' = η₂') := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ : IsRegular (pointIdeal W y hy).subscheme := isRegular_subscheme_pointIdeal hy
  have hI : (pointIdeal W y hy).comap ι ≠ ⊥ :=
    comap_ne_bot_of_forall_coheight_ge_two H (pointIdeal W y hy) fun w hw ↦ by
      rw [support_pointIdeal] at hw; subst hw
      exact PaperLib.AlgebraicGeometry.coheight_ge_two_of_mem_equimultipleLocus H hm hy_mem
  let I := pointIdeal W y hy
  have hsupp_eq : (I.support : Set W) = {y} := support_pointIdeal W y hy
  have hsupp_closed : ∀ z ∈ (I.support : Set W), IsClosed ({z} : Set W) := by
    intro z hz; rw [hsupp_eq] at hz; subst hz; exact hy
  have hsupp_sub : (I.support : Set W) ⊆ equimultipleLocus H m := by
    rw [hsupp_eq]; exact Set.singleton_subset_iff.mpr hy_mem
  have hstalk : ∀ z ∈ (I.support : Set W), I.stalkIdeal z = maximalIdeal (W.presheaf.stalk z) := by
    intro z hz; rw [hsupp_eq] at hz; subst hz; exact stalkIdeal_pointIdeal_self W z hy
  have hperm : ∀ w ∈ (I.support : Set W), ι.ker.stalkIdeal w ≤ I.stalkIdeal w ^ multAt H w := by
    intro w hw
    rw [hstalk w hw]
    have _ : IsRegularLocalRing (W.presheaf.stalk w) := H.isRegularW.isRegularLocalRing_stalk w
    obtain ⟨f, hf⟩ := H.locallyPrincipal w
    have hf0 : f ≠ 0 := fun h0 ↦
      H.ker_stalkIdeal_ne_bot w (by rw [hf, h0, Ideal.span_singleton_zero])
    rw [hf, Ideal.span_singleton_le_iff_mem, multAt_eq_ordMax H w hf]
    exact mem_maximalIdeal_pow_ordMax hf0
  exact ⟨fun η' hη' hπ ↦
      closedPointsIdeal_exceptional_curve_regular H hEq3 hm hmax I hI hsupp_closed hsupp_sub
        hstalk hperm hη' (by rw [hsupp_eq, hπ]; exact Set.mem_singleton y),
    fun η₁' h₁ η₂' h₂ hπ₁ hπ₂ ↦
      closedPointsIdeal_exceptional_curve_unique H hEq3 hm hmax I hI hsupp_closed hsupp_sub
        hstalk hperm (by rw [hsupp_eq]; exact Set.mem_singleton y) h₁ h₂ hπ₁ hπ₂⟩

end PointBlowupCurves

end AlgebraicGeometry
