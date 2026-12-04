/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.BlowupChart3D
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.FinitePointsCenter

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
# Exceptional Transversality, No Vertical Equimultiple Curves, and Disjointness

This module establishes the geometric invariants of equimultiple curves along point and curve
blowups of 3-dimensional embedded hypersurfaces:

1. **Regular parameter extension** (`extend_regParam_dim_three`, `extend_regParam_curve_dim_three`):
   extending a single regular parameter `a ∈ 𝔪 \ 𝔪²` (or `a ∈ p \ 𝔪²` for a regular height-2 prime)
   to a full 3-element regular system of parameters.
2. **Exceptional transversality** (`notMem_pow_succ_quotient_of_pointBlowup`,
   `notMem_pow_succ_quotient_of_curveBlowup`): on every chart of a 3D point blowup or permissible
   curve blowup, the strict transform reduced modulo the exceptional parameter cannot lie in
   `𝔪^(m + 1)`.
3. **Uniqueness of equimultiple curve inside a regular divisor**
   (`eq_of_mem_prime_pow_mod_regParam`): in a 3D regular local ring `A`, at most one height-2 prime
   containing a regular parameter `e` can satisfy `f ∈ p^m` when `f mod e ∉ 𝔪^(m + 1)`.
4. **No vertical equimultiple curves** (`notMem_equimultipleLocus_vertical_curveBlowup`): after
   blowing up a regular equimultiple curve `C = closure {η}`, every coheight-2 equimultiple curve
   on the blowup maps to a coheight-2 equimultiple curve on the base (no vertical `ℙ¹` fiber can
   be equimultiple).
5. **Pairwise disjointness permanence** (in `ExceptionalCurveDisjoint`):
   after blowing up a 0-dimensional equimultiple locus, all equimultiple curves lie in the
   exceptional divisor and have pairwise disjoint closures; this pairwise disjointness is preserved
   under arbitrary sequences of regular equimultiple curve blowups and forces every active curve
   center to contain the immediately preceding exceptional divisor.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing TauCeti
open TauCeti.AlgebraicGeometry TauCeti.Localization reesAlgebra

namespace AlgebraicGeometry

/-! ### Section 1: Regular Parameter Extension & Exceptional Transversality -/

section RegularParameterExtension

/-- In a 3D regular local ring `A`, any `a ∈ 𝔪 \ 𝔪²` extends to a 3-element regular system of
parameters `(a, y, z)`. -/
theorem extend_regParam_dim_three {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hdim : ringKrullDim A = 3) {a : A}
    (ha_m : a ∈ maximalIdeal A) (ha_2 : a ∉ maximalIdeal A ^ 2) :
    ∃ y z : A, Ideal.span ({a, y, z} : Set A) = maximalIdeal A := by
  let π : A →+* A ⧸ Ideal.span {a} := Ideal.Quotient.mk (Ideal.span {a})
  have ha0 : a ≠ 0 := fun h0 ↦ ha_2 (by rw [h0]; exact zero_mem _)
  have _ : IsRegularLocalRing (A ⧸ Ideal.span {a}) :=
    TauCeti.IsRegularLocalRing.quotient_span_singleton ha_m ha_2
  have hadd := TauCeti.IsRegularLocalRing.spanFinrank_maximalIdeal_quotient_span_singleton_add_one
    ha0
  have hsf3 : (maximalIdeal A).spanFinrank = 3 := by
    have h := (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)).trans hdim
    exact_mod_cast h
  have hsf2 : (maximalIdeal (A ⧸ Ideal.span {a})).spanFinrank = 2 := by omega
  obtain ⟨s, hs_card, hs_span⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (maximalIdeal (A ⧸ Ideal.span {a})).fg_of_isNoetherianRing
  rw [hsf2] at hs_card
  let eFin : Fin 2 ≃ s := (Fintype.equivFinOfCardEq (by simpa using hs_card)).symm
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (eFin 0).1
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (eFin 1).1
  refine ⟨y, z, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    rintro t (rfl | rfl | rfl)
    · exact ha_m
    · have hy_m : π t ∈ maximalIdeal (A ⧸ Ideal.span {a}) :=
        hy.symm ▸ hs_span ▸ Ideal.subset_span (eFin 0).property
      by_contra hnu
      exact IsLocalRing.notMem_maximalIdeal.mpr
        ((IsLocalRing.notMem_maximalIdeal.mp hnu).map π) hy_m
    · have hz_m : π t ∈ maximalIdeal (A ⧸ Ideal.span {a}) :=
        hz.symm ▸ hs_span ▸ Ideal.subset_span (eFin 1).property
      by_contra hnu
      exact IsLocalRing.notMem_maximalIdeal.mpr
        ((IsLocalRing.notMem_maximalIdeal.mp hnu).map π) hz_m
  · intro t ht
    have ht_q : π t ∈ maximalIdeal (A ⧸ Ideal.span {a}) := by
      rw [← IsLocalRing.map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective]
      exact Ideal.mem_map_of_mem π ht
    have hspan_yz : Ideal.span ({π y, π z} : Set (A ⧸ Ideal.span {a})) =
        maximalIdeal (A ⧸ Ideal.span {a}) := by
      rw [← hs_span]; congr 1; ext q
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe]
      constructor
      · rintro (rfl | rfl)
        · exact hy.symm ▸ (eFin 0).2
        · exact hz.symm ▸ (eFin 1).2
      · intro hq
        have hfin := Fin.exists_fin_two.mp ⟨eFin.symm ⟨q, hq⟩, rfl⟩
        rcases hfin with h0 | h1
        · left
          have hq0 : q = (eFin 0).1 := by
            simpa using congrArg (fun i ↦ (eFin i).1) h0
          exact hq0.trans hy.symm
        · right
          have hq1 : q = (eFin 1).1 := by
            simpa using congrArg (fun i ↦ (eFin i).1) h1
          exact hq1.trans hz.symm
    rw [← hspan_yz, Ideal.mem_span_pair] at ht_q
    obtain ⟨c₁, c₂, hc⟩ := ht_q
    obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective c₁
    obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective c₂
    have hsub : t - (r₁ * y + r₂ * z) ∈ Ideal.span {a} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add, map_mul, map_mul]
      exact sub_eq_zero.mpr hc.symm
    obtain ⟨r₀, hr₀⟩ := Ideal.mem_span_singleton.mp hsub
    have hteq : t = a * r₀ + r₁ * y + r₂ * z := by linear_combination hr₀
    rw [hteq]
    exact Ideal.add_mem _ (Ideal.add_mem _
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

/-- In a 3D regular local ring `A`, for a prime `p` with `A ⧸ p` regular of dimension 1 and
`a ∈ p \ 𝔪²`, there exist `v, z : A` such that `p = Ideal.span {a, z}` and
`Ideal.span {a, v, z} = maximalIdeal A`. -/
theorem extend_regParam_curve_dim_three {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hdim : ringKrullDim A = 3) {p : Ideal A} [p.IsPrime]
    [IsRegularLocalRing (A ⧸ p)] (hdim_p : ringKrullDim (A ⧸ p) = 1)
    {a : A} (ha_p : a ∈ p) (ha_2 : a ∉ maximalIdeal A ^ 2) :
    ∃ v z : A, p = Ideal.span ({a, z} : Set A) ∧
      Ideal.span ({a, v, z} : Set A) = maximalIdeal A := by
  have ha_m : a ∈ maximalIdeal A := IsLocalRing.le_maximalIdeal ‹p.IsPrime›.ne_top ha_p
  have ha0 : a ≠ 0 := fun h0 ↦ ha_2 (by rw [h0]; exact zero_mem _)
  let π : A →+* A ⧸ Ideal.span {a} := Ideal.Quotient.mk (Ideal.span {a})
  have _ : IsRegularLocalRing (A ⧸ Ideal.span {a}) :=
    TauCeti.IsRegularLocalRing.quotient_span_singleton ha_m ha_2
  have hsf3 : (maximalIdeal A).spanFinrank = 3 := by
    have h := (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)).trans hdim
    exact_mod_cast h
  have hadd := TauCeti.IsRegularLocalRing.spanFinrank_maximalIdeal_quotient_span_singleton_add_one
    ha0
  have hdim_q : ringKrullDim (A ⧸ Ideal.span {a}) = 2 := by
    rw [← _root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := A ⧸ Ideal.span {a})]
    have : (maximalIdeal (A ⧸ Ideal.span {a})).spanFinrank = 2 := by omega
    rw [this]; rfl
  let pBar : Ideal (A ⧸ Ideal.span {a}) := p.map π
  have hker_le : RingHom.ker π ≤ p := by
    rw [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem]; exact ha_p
  have _ : pBar.IsPrime := isPrime_map_of_surjective_ker_le Ideal.Quotient.mk_surjective hker_le
  have hpBar_ne_max : pBar ≠ maximalIdeal (A ⧸ Ideal.span {a}) := by
    intro heq
    have _ : pBar.IsMaximal := heq ▸ IsLocalRing.maximalIdeal.isMaximal _
    have hp_max : p.IsMaximal := by
      have hcom : pBar.comap π = p :=
        comap_map_of_surjective_ker_le Ideal.Quotient.mk_surjective hker_le
      rw [← hcom]
      exact Ideal.comap_isMaximal_of_surjective π Ideal.Quotient.mk_surjective
    let _ : Field (A ⧸ p) := Ideal.Quotient.field p
    have h0 : ringKrullDim (A ⧸ p) = 0 := ringKrullDim_eq_zero_of_field (A ⧸ p)
    rw [h0] at hdim_p; exact absurd hdim_p (by decide)
  have hpBar_princ : pBar.IsPrincipal :=
    TauCeti.IsRegularLocalRing.isPrincipal_of_ne_maximalIdeal hdim_q.le hpBar_ne_max
  obtain ⟨zBar, hzBar⟩ := hpBar_princ.principal
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective zBar
  have hz_p : z ∈ p := by
    have hcom : pBar.comap π = p :=
      comap_map_of_surjective_ker_le Ideal.Quotient.mk_surjective hker_le
    rw [← hcom, Ideal.mem_comap, hzBar]
    exact Ideal.subset_span rfl
  have hp_eq : p = Ideal.span ({a, z} : Set A) := by
    refine le_antisymm ?_ (Ideal.span_le.mpr (by rintro _ (rfl | rfl) <;> assumption))
    intro t ht
    have ht_q : π t ∈ Ideal.span {π z} := by
      change π t ∈ (A ⧸ Ideal.span {a}) ∙ π z
      rw [← hzBar]
      exact Ideal.mem_map_of_mem π ht
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp ht_q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    have hsub : t - z * r ∈ Ideal.span {a} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul]
      exact sub_eq_zero.mpr hc
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hsub
    have hteq : t = a * s + z * r := by linear_combination hs
    rw [hteq]
    exact Ideal.add_mem _
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  -- Lift a uniformizer `v` of the 1D regular local ring `A ⧸ p`.
  have hsf1 : (maximalIdeal (A ⧸ p)).spanFinrank = 1 := by
    have h := (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := A ⧸ p)).trans hdim_p
    exact_mod_cast h
  obtain ⟨sv, hsv_card, hsv_span⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (maximalIdeal (A ⧸ p)).fg_of_isNoetherianRing
  rw [hsf1] at hsv_card
  obtain ⟨vBar, hvBar_eq⟩ := Finset.card_eq_one.mp hsv_card
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective vBar
  have hv_m : v ∈ maximalIdeal A := by
    have hvBar_m : Ideal.Quotient.mk p v ∈ maximalIdeal (A ⧸ p) := by
      rw [← hsv_span, hvBar_eq]; exact Ideal.subset_span (by simp)
    by_contra hnu
    exact IsLocalRing.notMem_maximalIdeal.mpr
      ((IsLocalRing.notMem_maximalIdeal.mp hnu).map (Ideal.Quotient.mk p)) hvBar_m
  refine ⟨v, z, hp_eq, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    rintro _ (rfl | rfl | rfl)
    · exact ha_m
    · exact hv_m
    · exact IsLocalRing.le_maximalIdeal ‹p.IsPrime›.ne_top hz_p
  · intro t ht
    have ht_q : Ideal.Quotient.mk p t ∈ Ideal.span {Ideal.Quotient.mk p v} := by
      have h1 : Ideal.Quotient.mk p t ∈ maximalIdeal (A ⧸ p) := by
        rw [← IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk p)
          Ideal.Quotient.mk_surjective]
        exact Ideal.mem_map_of_mem _ ht
      rwa [← hsv_span, hvBar_eq, Finset.coe_singleton] at h1
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp ht_q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    have hsub : t - v * r ∈ p := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul]
      exact sub_eq_zero.mpr hc
    rw [hp_eq, Ideal.mem_span_pair] at hsub
    obtain ⟨c₁, c₂, hc'⟩ := hsub
    have hteq : t = c₁ * a + v * r + c₂ * z := by linear_combination -hc'
    rw [hteq]
    exact Ideal.add_mem _ (Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

/-- Helper: if `algebraMap B (Localization.AtPrime Q) g ∈ maximalIdeal ^ n ⊔ Ideal.span {a_loc}`,
then there exists `r ∉ Q` with `r * g ∈ Q ^ n ⊔ Ideal.span {a_B}`. -/
private theorem exists_notMem_mul_mem_pow_sup_span {B : Type*} [CommRing B]
    (Q : Ideal B) [Q.IsPrime] {a_B g : B} {n : ℕ}
    (hmem : algebraMap B (Localization.AtPrime Q) g ∈
      maximalIdeal (Localization.AtPrime Q) ^ n ⊔
        Ideal.span {algebraMap B (Localization.AtPrime Q) a_B}) :
    ∃ r ∈ Q.primeCompl, r * g ∈ Q ^ n ⊔ Ideal.span {a_B} := by
  let L := Localization.AtPrime Q
  let aL : L := algebraMap B L a_B
  have hmap_eq : (Q ^ n ⊔ Ideal.span {a_B}).map (algebraMap B L) =
      maximalIdeal L ^ n ⊔ Ideal.span {aL} := by
    rw [Ideal.map_sup, Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal Q L,
      Ideal.map_span, Set.image_singleton]
  have hsup : algebraMap B L g ∈ (Q ^ n ⊔ Ideal.span {a_B}).map (algebraMap B L) :=
    hmap_eq.symm ▸ hmem
  rw [IsLocalization.mem_map_algebraMap_iff Q.primeCompl L] at hsup
  obtain ⟨⟨⟨y, hy⟩, s⟩, heq⟩ := hsup
  have heq' : (s : B) * g - y ∈ RingHom.ker (algebraMap B L) := by
    rw [RingHom.mem_ker, map_sub, map_mul, ← heq, mul_comm, sub_self]
  obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff Q.primeCompl L _).mp heq'
  refine ⟨t * s, Q.primeCompl.mul_mem t.2 s.2, ?_⟩
  have hmul : (t : B) * ((s : B) * g) = (t : B) * y := by
    have : (t : B) * ((s : B) * g - y) = 0 := by simpa [Algebra.smul_def] using ht
    linear_combination this
  rw [mul_assoc, hmul]
  exact Ideal.mul_mem_left _ _ hy

/-- **Exceptional transversality on a 3D point-blowup chart**: if `f ∈ S` is nonzero of order
`m = ordMax f`, `a ∈ 𝔪 \ 𝔪²`, `B = 𝔪.affineBlowup a`, `algebraMap S B f = a ^ m * f_B`,
and `Q ⊂ B` is a prime lying over `𝔪`, then `f_B` does NOT lie in
`maximalIdeal B_Q ^ (m + 1) ⊔ Ideal.span {a}`. -/
theorem notMem_pow_succ_quotient_of_pointBlowup {S : Type u} [CommRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {a : S} (ha_m : a ∈ maximalIdeal S)
    (ha_2 : a ∉ maximalIdeal S ^ 2) {f : S} (hf0 : f ≠ 0)
    {f_B : (maximalIdeal S).affineBlowup a (Localization.Away a)}
    (hf_eq : algebraMap S _ f = algebraMap S _ a ^ ordMax f * f_B)
    (Q : Ideal ((maximalIdeal S).affineBlowup a (Localization.Away a))) [Q.IsPrime]
    (hQ_over : Q.comap (algebraMap S _) = maximalIdeal S) :
    let B := (maximalIdeal S).affineBlowup a (Localization.Away a)
    let L := Localization.AtPrime Q
    let eL : L := algebraMap B L (algebraMap S B a)
    algebraMap B L f_B ∉ maximalIdeal L ^ (ordMax f + 1) ⊔ Ideal.span {eL} := by
  intro B L eL hmem
  obtain ⟨y, z, hspan⟩ := extend_regParam_dim_three hdim ha_m ha_2
  let m := ordMax f
  have hf_mem : f ∈ maximalIdeal S ^ m := mem_maximalIdeal_pow_ordMax hf0
  have hF0 : initialForm hdim hspan m hf_mem ≠ 0 := by
    rw [Ne, initialForm_eq_zero_iff]; exact notMem_maximalIdeal_pow_ordMax_succ hf0
  have hF_hom := initialForm_isHomogeneous hdim hspan m hf_mem
  obtain ⟨g_B, ⟨hg_eq, hg_img⟩, _⟩ :=
    existsUnique_strictTransform_pointBlowup hdim hspan (0 : Fin 3) hf_mem
  have hfB_eq : f_B = g_B :=
    ((Ideal.isRegular_algebraMap_affineBlowup (I := maximalIdeal S) (a := a)).pow m).left
      (hf_eq.symm.trans hg_eq)
  subst hfB_eq
  obtain ⟨r, hrQ, hrg⟩ := exists_notMem_mul_mem_pow_sup_span Q hmem
  let ψ : B →+* MvPolynomial (Fin 2) (ResidueField S) :=
    (pointBlowupQuotEquiv hdim hspan (0 : Fin 3)).toRingHom.comp
      (Ideal.Quotient.mk (Ideal.span {algebraMap S B a}))
  have hψ_surj : Function.Surjective ψ :=
    (pointBlowupQuotEquiv hdim hspan (0 : Fin 3)).surjective.comp Ideal.Quotient.mk_surjective
  have hker_eq : RingHom.ker ψ = Ideal.span {algebraMap S B a} := by
    ext b
    exact (map_eq_zero_iff (pointBlowupQuotEquiv hdim hspan (0 : Fin 3))
      (pointBlowupQuotEquiv hdim hspan (0 : Fin 3)).injective).trans
      Ideal.Quotient.eq_zero_iff_mem
  have haQ : algebraMap S B a ∈ Q := by
    rw [← Ideal.mem_comap, hQ_over]; exact ha_m
  have hker_le : RingHom.ker ψ ≤ Q := by
    rw [hker_eq, Ideal.span_singleton_le_iff_mem]; exact haQ
  have _ : (Q.map ψ).IsPrime := isPrime_map_of_surjective_ker_le hψ_surj hker_le
  have h𝔫_comap : (Q.map ψ).comap ψ = Q := comap_map_of_surjective_ker_le hψ_surj hker_le
  have hψr_not : ψ r ∉ Q.map ψ := fun h ↦ hrQ (h𝔫_comap ▸ h)
  have hψrg : ψ r * ψ f_B ∈ (Q.map ψ) ^ (m + 1) := by
    have h1 := Ideal.mem_map_of_mem ψ hrg
    rw [map_mul, Ideal.map_sup, Ideal.map_pow, Ideal.map_span, Set.image_singleton] at h1
    have hψa : ψ (algebraMap S B a) = 0 := by
      rw [← RingHom.mem_ker, hker_eq]; exact Ideal.subset_span rfl
    rwa [hψa, Ideal.span_singleton_zero, sup_bot_eq] at h1
  have hdeg : (dehomogChart (ResidueField S) (0 : Fin 3)
      (initialForm hdim hspan m hf_mem)).totalDegree ≤ m := by
    -- Compute total degree directly from homogeneity of `initialForm`.
    let F := initialForm hdim hspan m hf_mem
    have hF_hom' : F.IsHomogeneous m := hF_hom
    change (MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2),
      (1 : MvPolynomial (Fin 2) (ResidueField S))]
      (MvPolynomial.rename (Equiv.swap (0 : Fin 3) 2) F)).totalDegree ≤ m
    refine Finset.sup_le fun d hd_supp ↦ ?_
    by_contra hgt
    have hd : m < d.sum (fun _ e ↦ e) := Nat.lt_of_not_ge hgt
    refine MvPolynomial.mem_support_iff.mp hd_supp ?_
    have hsum : (MvPolynomial.rename (Equiv.swap (0 : Fin 3) 2) F).IsHomogeneous m := by
      rw [F.as_sum, map_sum]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
      rw [MvPolynomial.rename_monomial]
      intro t ht
      rw [MvPolynomial.coeff_monomial] at ht
      split_ifs at ht with hts
      · subst hts
        have hdeg := hF_hom' (MvPolynomial.mem_support_iff.mp hs)
        rwa [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp),
          ← Finsupp.weight_apply]
      · exact absurd rfl ht
    set F' := MvPolynomial.rename (Equiv.swap (0 : Fin 3) 2) F
    conv_lhs => rw [F'.as_sum, map_sum]
    rw [show (∑ x ∈ F'.support, MvPolynomial.aeval
          ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2),
            (1 : MvPolynomial (Fin 2) (ResidueField S))]
          (MvPolynomial.monomial x (F'.coeff x))).coeff d =
        ∑ x ∈ F'.support, (MvPolynomial.aeval
          ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2),
            (1 : MvPolynomial (Fin 2) (ResidueField S))]
          (MvPolynomial.monomial x (F'.coeff x))).coeff d from
      map_sum (MvPolynomial.lcoeff (σ := Fin 2) (ResidueField S) d) _ _]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_pow, mul_one]
    have hmon : MvPolynomial.C (F'.coeff s) *
        ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ResidueField S)) ^ s 0 *
         (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ResidueField S)) ^ s 1) =
        MvPolynomial.monomial (Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1)) (F'.coeff s) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two]
      simp [Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    rw [hmon, MvPolynomial.coeff_monomial]
    refine ite_eq_right_iff.mpr fun heq ↦ False.elim ?_
    have hs_deg : s 0 + s 1 + s 2 = m := by
      have := hsum (MvPolynomial.mem_support_iff.mp hs)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
    have hd_sum : d 0 + d 1 = s 0 + s 1 := by
      have h0 := congrArg (fun g : Fin 2 →₀ ℕ ↦ g 0) heq
      have h1 := congrArg (fun g : Fin 2 →₀ ℕ ↦ g 1) heq
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at h0 h1
      omega
    have hd_gt : m < d 0 + d 1 := by
      simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using hd
    omega
  have hne0 : dehomogChart (ResidueField S) (0 : Fin 3) (initialForm hdim hspan m hf_mem) ≠ 0 := by
    intro h0
    -- `initialForm` is homogeneous of degree `m`, so `dehomogChart = 0` forces `initialForm = 0`.
    let F' := MvPolynomial.rename (Equiv.swap (0 : Fin 3) 2) (initialForm hdim hspan m hf_mem)
    have hF'0 : F' ≠ 0 := fun h' ↦ hF0 <| by
      have h1 := congrArg (MvPolynomial.rename (Equiv.swap (0 : Fin 3) 2)) h'
      have hcomp : (⇑(Equiv.swap (0 : Fin 3) 2) ∘ ⇑(Equiv.swap (0 : Fin 3) 2)) = id :=
        funext fun i ↦ by fin_cases i <;> rfl
      rw [map_zero, MvPolynomial.rename_rename, hcomp, MvPolynomial.rename_id] at h1
      exact h1
    have hF'_hom : F'.IsHomogeneous m := by
      change (MvPolynomial.rename (Equiv.swap (0 : Fin 3) 2)
        (initialForm hdim hspan m hf_mem)).IsHomogeneous m
      rw [(initialForm hdim hspan m hf_mem).as_sum, map_sum]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
      rw [MvPolynomial.rename_monomial]
      intro t ht; rw [MvPolynomial.coeff_monomial] at ht
      split_ifs at ht with hts
      · subst hts
        have := hF_hom (MvPolynomial.mem_support_iff.mp hs)
        rwa [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp),
          ← Finsupp.weight_apply]
      · exact absurd rfl ht
    obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hF'0)
    have hs_deg : s 0 + s 1 + s 2 = m := by
      have := hF'_hom (MvPolynomial.mem_support_iff.mp hs)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
    let s2 : Fin 2 →₀ ℕ := Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1)
    have hcoeff : (dehomogChart (ResidueField S) (0 : Fin 3)
        (initialForm hdim hspan m hf_mem)).coeff s2 = F'.coeff s := by
      change (MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2),
        (1 : MvPolynomial (Fin 2) (ResidueField S))] F').coeff s2 = F'.coeff s
      conv_lhs => rw [F'.as_sum, map_sum]
      rw [show (∑ x ∈ F'.support, MvPolynomial.aeval
            ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2),
              (1 : MvPolynomial (Fin 2) (ResidueField S))]
            (MvPolynomial.monomial x (F'.coeff x))).coeff s2 =
          ∑ x ∈ F'.support, (MvPolynomial.aeval
            ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2),
              (1 : MvPolynomial (Fin 2) (ResidueField S))]
            (MvPolynomial.monomial x (F'.coeff x))).coeff s2 from
        map_sum (MvPolynomial.lcoeff (σ := Fin 2) (ResidueField S) s2) _ _]
      refine (Finset.sum_eq_single s (fun u hu hus ↦ ?_) (fun hnot ↦ absurd hs hnot)).trans ?_
      · have hu_deg : u 0 + u 1 + u 2 = m := by
          have := hF'_hom (MvPolynomial.mem_support_iff.mp hu)
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
        rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, one_pow, mul_one]
        have hmon : MvPolynomial.C (F'.coeff u) *
            ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ResidueField S)) ^ u 0 *
             (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ResidueField S)) ^ u 1) =
            MvPolynomial.monomial (Finsupp.single 0 (u 0) + Finsupp.single 1 (u 1))
              (F'.coeff u) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_two]
          simp [Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        rw [hmon, MvPolynomial.coeff_monomial]
        refine ite_eq_right_iff.mpr fun heq ↦ False.elim <| hus ?_
        have h0' : u 0 = s 0 := by
          simpa [s2, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] using
            congrArg (fun g : Fin 2 →₀ ℕ ↦ g 0) heq
        have h1' : u 1 = s 1 := by
          simpa [s2, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] using
            congrArg (fun g : Fin 2 →₀ ℕ ↦ g 1) heq
        ext i; fin_cases i
        · exact h0'
        · exact h1'
        · change u 2 = s 2; omega
      · rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, one_pow, mul_one]
        have hmon : MvPolynomial.C (F'.coeff s) *
            ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ResidueField S)) ^ s 0 *
             (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ResidueField S)) ^ s 1) =
            MvPolynomial.monomial s2 (F'.coeff s) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_two]
          simp [s2, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        rw [hmon, MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [h0] at hcoeff
    exact MvPolynomial.mem_support_iff.mp hs (by simpa using hcoeff.symm)
  exact mul_not_mem_pow_succ_of_totalDegree_le hne0 hdeg (Q.map ψ) hψr_not
    ((hg_img : ψ f_B = _) ▸ hψrg)

/-- **Exceptional transversality on a 3D curve-blowup chart**: if `f ∈ S` is nonzero of order
`m = ordMax f`, `p = Ideal.span {u, z}` with `Ideal.span {u, v, z} = maximalIdeal S`, `f ∈ p^m`,
`B = p.affineBlowup u`, `algebraMap S B f = algebraMap S B u ^ m * f_B`, and `Q ⊂ B` is a prime
lying over `maximalIdeal S`, then `f_B` does NOT lie in
`maximalIdeal B_Q ^ (m + 1) ⊔ Ideal.span {u}`. -/
theorem notMem_pow_succ_quotient_of_curveBlowup {S : Type u} [CommRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {f : S} (hf0 : f ≠ 0) (hf_curve : f ∈ Ideal.span {u, z} ^ ordMax f)
    {f_B : (Ideal.span {u, z}).affineBlowup u (Localization.Away u)}
    (hf_eq : algebraMap S _ f = algebraMap S _ u ^ ordMax f * f_B)
    (Q : Ideal ((Ideal.span {u, z}).affineBlowup u (Localization.Away u))) [Q.IsPrime]
    (hQ_over : Q.comap (algebraMap S _) = maximalIdeal S) :
    let B := (Ideal.span {u, z}).affineBlowup u (Localization.Away u)
    let L := Localization.AtPrime Q
    let eL : L := algebraMap B L (algebraMap S B u)
    algebraMap B L f_B ∉ maximalIdeal L ^ (ordMax f + 1) ⊔ Ideal.span {eL} := by
  classical
  intro B L eL hmem
  let I : Ideal S := Ideal.span {u, z}
  let m := ordMax f
  have hzI : z ∈ I := Ideal.subset_span (by simp)
  have hf_not : f ∉ maximalIdeal S ^ (m + 1) := notMem_maximalIdeal_pow_ordMax_succ hf0
  obtain ⟨c, hc_eq⟩ := exists_homog_expansion_pair m hf_curve
  let z_B : B := ⟨divBy z u, Ideal.divBy_mem_affineBlowup hzI⟩
  have hzB_mul : algebraMap S B u * z_B = algebraMap S B z := Subtype.ext (algebraMap_mul_divBy z u)
  have hfB_sum : f_B = ∑ k : Fin (m + 1), algebraMap S B (c k) * z_B ^ k.1 := by
    apply ((Ideal.isRegular_algebraMap_affineBlowup (I := I) (a := u)).pow m).left
    dsimp only
    rw [← hf_eq, hc_eq, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_mul, map_pow, map_pow, ← hzB_mul, mul_pow,
      show algebraMap S B u ^ m = algebraMap S B u ^ (m - k.1) * algebraMap S B u ^ k.1 by
        rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)]]
    ring
  let ψ := curveBlowupFiberHom hdim hspan
  have hψ_fB : ψ f_B = ∑ k : Fin (m + 1), Polynomial.C (residue S (c k)) * Polynomial.X ^ k.1 := by
    rw [hfB_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_pow, curveBlowupFiberHom_algebraMap, curveBlowupFiberHom_divBy_z]
  have hψ_ne : ψ f_B ≠ 0 := by
    intro h0; apply hf_not; rw [hc_eq]
    refine Ideal.sum_mem _ fun k _ ↦ ?_
    have hck_res : residue S (c k) = 0 := by
      have hcoeff :=
        congrArg (fun p : Polynomial (ResidueField S) ↦ p.coeff k.1) (hψ_fB.symm.trans h0)
      have hcsum : (∑ x : Fin (m + 1), Polynomial.C (residue S (c x)) *
            Polynomial.X ^ x.1).coeff k.1 =
          ∑ x : Fin (m + 1), (Polynomial.C (residue S (c x)) * Polynomial.X ^ x.1).coeff k.1 :=
        map_sum (Polynomial.lcoeff (ResidueField S) k.1) _ _
      rw [Polynomial.coeff_zero, hcsum] at hcoeff
      rw [Finset.sum_eq_single k (fun l _ hlk ↦ by
        rw [Polynomial.coeff_C_mul_X_pow]
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hlk (Fin.ext h.symm)))
        (fun h ↦ absurd (Finset.mem_univ k) h),
        Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hcoeff
      exact hcoeff
    have hck_m : c k ∈ maximalIdeal S := Ideal.Quotient.eq_zero_iff_mem.mp hck_res
    have hu_m : u ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
    have hz_m : z ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
    have hmem_add : c k * u ^ (m - k.1) * z ^ k.1 ∈ maximalIdeal S ^ (1 + (m - k.1) + k.1) := by
      rw [pow_add, pow_add, pow_one]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hck_m (Ideal.pow_mem_pow hu_m _))
        (Ideal.pow_mem_pow hz_m _)
    have hpow_eq : maximalIdeal S ^ (1 + (m - k.1) + k.1) = maximalIdeal S ^ (m + 1) :=
      congrArg (maximalIdeal S ^ ·) (by omega)
    exact hpow_eq ▸ hmem_add
  have hψ_deg : (ψ f_B).natDegree ≤ m := by
    rw [hψ_fB]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ k.2)
  obtain ⟨r, hrQ, hrg⟩ := exists_notMem_mul_mem_pow_sup_span Q hmem
  have hψ_surj := curveBlowupFiberHom_surjective hdim hspan
  have hker := curveBlowupFiberHom_ker_le hdim hspan Q hQ_over
  have h𝔫_comap := comap_map_of_surjective_ker_le hψ_surj hker
  have h𝔫_prime := isPrime_map_of_surjective_ker_le hψ_surj hker
  have hψu : ψ (algebraMap S B u) = 0 := by
    rw [curveBlowupFiberHom_algebraMap]
    have hu_m : u ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
    rw [(IsLocalRing.residue_eq_zero_iff u).mpr hu_m, map_zero]
  have hψrg : ψ r * ψ f_B ∈ (Q.map ψ) ^ (m + 1) := by
    have h1 := Ideal.mem_map_of_mem ψ hrg
    rwa [map_mul, Ideal.map_sup, Ideal.map_pow, Ideal.map_span, Set.image_singleton, hψu,
      Ideal.span_singleton_zero, sup_bot_eq] at h1
  have hψr_not : ψ r ∉ Q.map ψ := fun h ↦ hrQ (h𝔫_comap ▸ h)
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (Q.map ψ)
  have hg' : Q.map ψ = Ideal.span {g} := hg
  rw [hg', Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hψrg
  by_cases hg0 : g = 0
  · rw [hg0, zero_pow (Nat.succ_ne_zero m), zero_dvd_iff, mul_eq_zero] at hψrg
    exact hψrg.elim (fun hr0 ↦ hψr_not (by rw [hr0]; exact (Q.map ψ).zero_mem)) hψ_ne
  · have hspan_prime : (Ideal.span {g}).IsPrime := hg' ▸ h𝔫_prime
    have hg_prime : Prime g := (Ideal.span_singleton_prime hg0).mp hspan_prime
    have hnot_dvd : ¬ g ∣ ψ r := fun h ↦ hψr_not (by rw [hg', Ideal.mem_span_singleton]; exact h)
    have hdvd_pow : g ^ (m + 1) ∣ ψ f_B :=
      ((hg_prime.irreducible.coprime_iff_not_dvd.mpr hnot_dvd).pow_left).dvd_of_dvd_mul_left hψrg
    have hg_deg : 1 ≤ g.natDegree := by
      by_contra hlt
      obtain ⟨c0, rfl⟩ := Polynomial.natDegree_eq_zero.mp (by omega : g.natDegree = 0)
      exact hg_prime.not_isUnit
        ((isUnit_iff_ne_zero.mpr (fun h ↦ hg0 (by simp [h]))).map Polynomial.C)
    have hdeg_le : (g ^ (m + 1)).natDegree ≤ (ψ f_B).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd_pow hψ_ne
    rw [Polynomial.natDegree_pow] at hdeg_le
    have : m + 1 ≤ (m + 1) * g.natDegree := Nat.le_mul_of_pos_right _ hg_deg
    omega

/-- Helper: in any domain, if `Prime p`, `Prime q`, `¬ q ∣ p`, `p ^ m ∣ x`, and `q ^ m ∣ x`, then
`p ^ m * q ^ m ∣ x`. -/
private theorem pow_mul_pow_dvd_of_prime {R : Type*} [CommRing R] [IsDomain R]
    {p q x : R} (hq : Prime q) (hndvd : ¬ q ∣ p) {m : ℕ}
    (hp_dvd : p ^ m ∣ x) (hq_dvd : q ^ m ∣ x) : p ^ m * q ^ m ∣ x := by
  obtain ⟨r, rfl⟩ := hp_dvd
  suffices h : q ^ m ∣ r by
    obtain ⟨s, rfl⟩ := h
    exact ⟨s, by ring⟩
  have hstep : ∀ k : ℕ, ∀ y : R, q ^ k ∣ p ^ m * y → q ^ k ∣ y := fun k ↦ by
    induction k with
    | zero => intro y _; rw [pow_zero]; exact one_dvd y
    | succ k ih =>
      intro y hy
      have h1 : q ∣ p ^ m * y := (dvd_pow_self q (Nat.succ_ne_zero k)).trans hy
      rcases hq.dvd_or_dvd h1 with hqp | hqy
      · exact absurd (hq.dvd_of_dvd_pow hqp) hndvd
      · obtain ⟨y', rfl⟩ := hqy
        have hk : q ^ k ∣ p ^ m * y' := by
          obtain ⟨t, ht⟩ := hy
          refine ⟨t, mul_left_cancel₀ hq.ne_zero ?_⟩
          calc q * (p ^ m * y') = p ^ m * (q * y') := by ring
            _ = q ^ (k + 1) * t := ht
            _ = q * (q ^ k * t) := by rw [pow_succ']; ring
        obtain ⟨t', rfl⟩ := ih y' hk
        exact ⟨t', by rw [pow_succ', mul_assoc]⟩
  exact hstep m r hq_dvd

/-- **Uniqueness of equimultiple curve inside a regular divisor**: in a 3D regular local ring `A`,
if `e ∈ 𝔪 \ 𝔪²`, `1 ≤ m`, `f ∉ 𝔪 ^ (m + 1) ⊔ (e)`, and `p₁, p₂` are two height-2 primes
(`dim (A/p_i) = 1`) containing `e` with `f ∈ 𝔪_{A_{p_i}} ^ m`, then `p₁ = p₂`. -/
theorem eq_of_mem_prime_pow_mod_regParam {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hdim : ringKrullDim A = 3) {e : A} (he_m : e ∈ maximalIdeal A)
    (he_2 : e ∉ maximalIdeal A ^ 2) {m : ℕ} (hm : 1 ≤ m) {f : A}
    (hf_not : f ∉ maximalIdeal A ^ (m + 1) ⊔ Ideal.span {e})
    {p₁ p₂ : Ideal A} [p₁.IsPrime] [p₂.IsPrime]
    (hdim₁ : ringKrullDim (A ⧸ p₁) = 1) (hdim₂ : ringKrullDim (A ⧸ p₂) = 1)
    (he₁ : e ∈ p₁) (he₂ : e ∈ p₂)
    (hf₁ : algebraMap A (Localization.AtPrime p₁) f ∈
      maximalIdeal (Localization.AtPrime p₁) ^ m)
    (hf₂ : algebraMap A (Localization.AtPrime p₂) f ∈
      maximalIdeal (Localization.AtPrime p₂) ^ m) :
    p₁ = p₂ := by
  let R := A ⧸ Ideal.span {e}
  let π : A →+* R := Ideal.Quotient.mk (Ideal.span {e})
  have he0 : e ≠ 0 := fun h0 ↦ he_2 (by rw [h0]; exact zero_mem _)
  have _ : IsRegularLocalRing R := TauCeti.IsRegularLocalRing.quotient_span_singleton he_m he_2
  have hsf3 : (maximalIdeal A).spanFinrank = 3 := by
    have h := (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)).trans hdim
    exact_mod_cast h
  have hadd := TauCeti.IsRegularLocalRing.spanFinrank_maximalIdeal_quotient_span_singleton_add_one
    he0
  have hdimR : ringKrullDim R = 2 := by
    rw [← _root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)]
    have hsfR : (maximalIdeal R).spanFinrank = 2 := by
      change (maximalIdeal (A ⧸ Ideal.span {e})).spanFinrank = 2
      omega
    rw [hsfR]; rfl
  let q₁ : Ideal R := p₁.map π
  let q₂ : Ideal R := p₂.map π
  have hker₁ : RingHom.ker π ≤ p₁ := by
    rw [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem]; exact he₁
  have hker₂ : RingHom.ker π ≤ p₂ := by
    rw [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem]; exact he₂
  have _ : q₁.IsPrime := isPrime_map_of_surjective_ker_le Ideal.Quotient.mk_surjective hker₁
  have _ : q₂.IsPrime := isPrime_map_of_surjective_ker_le Ideal.Quotient.mk_surjective hker₂
  have hcom₁ : q₁.comap π = p₁ := comap_map_of_surjective_ker_le Ideal.Quotient.mk_surjective hker₁
  have hcom₂ : q₂.comap π = p₂ := comap_map_of_surjective_ker_le Ideal.Quotient.mk_surjective hker₂
  have hq_ne_max : ∀ (p : Ideal A) [p.IsPrime], ringKrullDim (A ⧸ p) = 1 →
      RingHom.ker π ≤ p → p.map π ≠ maximalIdeal R := by
    intro p _ hdp hker heq
    have _ : (p.map π).IsMaximal := heq ▸ IsLocalRing.maximalIdeal.isMaximal R
    have hp_max : p.IsMaximal := by
      rw [← comap_map_of_surjective_ker_le Ideal.Quotient.mk_surjective hker]
      exact Ideal.comap_isMaximal_of_surjective π Ideal.Quotient.mk_surjective
    let _ : Field (A ⧸ p) := Ideal.Quotient.field p
    have h0 : ringKrullDim (A ⧸ p) = 0 := ringKrullDim_eq_zero_of_field (A ⧸ p)
    rw [h0] at hdp; exact absurd hdp (by decide)
  have hq_ne_bot : ∀ (p : Ideal A) [p.IsPrime], ringKrullDim (A ⧸ p) = 1 →
      RingHom.ker π ≤ p → p.map π ≠ ⊥ := by
    intro p _ hdp hker hbot
    have hpe : p = Ideal.span {e} := by
      have hc := comap_map_of_surjective_ker_le Ideal.Quotient.mk_surjective hker
      rw [hbot, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at hc
      exact hc.symm
    rw [hpe, hdimR] at hdp
    exact absurd hdp (by decide)
  have hq₁_princ := TauCeti.IsRegularLocalRing.isPrincipal_of_ne_maximalIdeal hdimR.le
    (hq_ne_max p₁ hdim₁ hker₁)
  have hq₂_princ := TauCeti.IsRegularLocalRing.isPrincipal_of_ne_maximalIdeal hdimR.le
    (hq_ne_max p₂ hdim₂ hker₂)
  obtain ⟨h₁, hh₁⟩ := hq₁_princ.principal
  obtain ⟨h₂, hh₂⟩ := hq₂_princ.principal
  have hh₁' : q₁ = Ideal.span {h₁} := hh₁
  have hh₂' : q₂ = Ideal.span {h₂} := hh₂
  have hh₁0 : h₁ ≠ 0 := fun h0 ↦
    hq_ne_bot p₁ hdim₁ hker₁ (by change q₁ = ⊥; rw [hh₁', h0, Ideal.span_singleton_zero])
  have hh₂0 : h₂ ≠ 0 := fun h0 ↦
    hq_ne_bot p₂ hdim₂ hker₂ (by change q₂ = ⊥; rw [hh₂', h0, Ideal.span_singleton_zero])
  have hh₁_prime : Prime h₁ := (Ideal.span_singleton_prime hh₁0).mp (hh₁' ▸ ‹q₁.IsPrime›)
  have hh₂_prime : Prime h₂ := (Ideal.span_singleton_prime hh₂0).mp (hh₂' ▸ ‹q₂.IsPrime›)
  have hh₁_m : h₁ ∈ maximalIdeal R :=
    IsLocalRing.le_maximalIdeal ‹q₁.IsPrime›.ne_top (by rw [hh₁']; exact Ideal.subset_span rfl)
  have hh₂_m : h₂ ∈ maximalIdeal R :=
    IsLocalRing.le_maximalIdeal ‹q₂.IsPrime›.ne_top (by rw [hh₂']; exact Ideal.subset_span rfl)
  have hpow_dvd_of_loc : ∀ (p : Ideal A) [p.IsPrime] {h : R} (hh_prime : Prime h),
      p.map π = Ideal.span {h} → (p.map π).comap π = p →
      algebraMap A (Localization.AtPrime p) f ∈ maximalIdeal (Localization.AtPrime p) ^ m →
      h ^ m ∣ π f := by
    intro p _ h hh_prime hmap hcom hloc
    obtain ⟨s, hs, hsf⟩ := exists_notMem_mul_mem_pow_of_mem_loc_pow p hloc
    have hmul_mem : π s * π f ∈ Ideal.span {h} ^ m := by
      rw [← map_mul, ← hmap, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem π hsf
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmul_mem
    have hndvd_s : ¬ h ∣ π s := fun hdvd ↦ hs <| by
      rw [← hcom, Ideal.mem_comap, hmap, Ideal.mem_span_singleton]; exact hdvd
    have hstep : ∀ k : ℕ, ∀ y : R, h ^ k ∣ π s * y → h ^ k ∣ y := fun k ↦ by
      induction k with
      | zero => intro y _; rw [pow_zero]; exact one_dvd y
      | succ k ih =>
        intro y hy
        have h1 : h ∣ π s * y := (dvd_pow_self h (Nat.succ_ne_zero k)).trans hy
        rcases hh_prime.dvd_or_dvd h1 with hs' | hy'
        · exact absurd hs' hndvd_s
        · obtain ⟨y', rfl⟩ := hy'
          have hk : h ^ k ∣ π s * y' := by
            obtain ⟨t, ht⟩ := hy
            refine ⟨t, mul_left_cancel₀ hh_prime.ne_zero ?_⟩
            calc h * (π s * y') = π s * (h * y') := by ring
              _ = h ^ (k + 1) * t := ht
              _ = h * (h ^ k * t) := by rw [pow_succ']; ring
          obtain ⟨t', rfl⟩ := ih y' hk
          exact ⟨t', by rw [pow_succ', mul_assoc]⟩
    exact hstep m (π f) hmul_mem
  have hdvd₁ : h₁ ^ m ∣ π f := hpow_dvd_of_loc p₁ hh₁_prime hh₁' hcom₁ hf₁
  have hdvd₂ : h₂ ^ m ∣ π f := hpow_dvd_of_loc p₂ hh₂_prime hh₂' hcom₂ hf₂
  by_contra hne
  have hq_ne : q₁ ≠ q₂ := fun heq ↦ hne (by rw [← hcom₁, ← hcom₂, heq])
  have hndvd : ¬ h₂ ∣ h₁ := by
    intro hdvd
    have hle : q₁ ≤ q₂ := by
      rw [hh₁', hh₂', Ideal.span_singleton_le_span_singleton]; exact hdvd
    have hlt_max : q₂ < maximalIdeal R :=
      lt_of_le_of_ne (IsLocalRing.le_maximalIdeal ‹q₂.IsPrime›.ne_top) (hq_ne_max p₂ hdim₂ hker₂)
    have hbot_lt : (⊥ : Ideal R) < q₁ := bot_lt_iff_ne_bot.mpr (hq_ne_bot p₁ hdim₁ hker₁)
    have hq₁_lt : q₁ < q₂ := lt_of_le_of_ne hle hq_ne
    let ch : LTSeries (PrimeSpectrum R) :=
      { length := 3
        toFun := fun i ↦ match i with
          | ⟨0, _⟩ => ⟨⊥, Ideal.isPrime_bot⟩
          | ⟨1, _⟩ => ⟨q₁, inferInstance⟩
          | ⟨2, _⟩ => ⟨q₂, inferInstance⟩
          | ⟨3, _⟩ => ⟨maximalIdeal R, inferInstance⟩
        step := fun i ↦ by
          fin_cases i
          · exact hbot_lt
          · exact hq₁_lt
          · exact hlt_max }
    have hge3 : (3 : WithBot ℕ∞) ≤ ringKrullDim R :=
      (WithBot.coe_le_coe.mpr (Order.length_le_height_last (p := ch))).trans
        (Order.height_le_krullDim ch.last)
    rw [hdimR] at hge3
    exact absurd hge3 (by decide)
  have hprod_dvd : h₁ ^ m * h₂ ^ m ∣ π f := pow_mul_pow_dvd_of_prime hh₂_prime hndvd hdvd₁ hdvd₂
  obtain ⟨t, ht⟩ := hprod_dvd
  have hmem_2m : π f ∈ maximalIdeal R ^ (m + m) := by
    rw [ht, pow_add]
    exact Ideal.mul_mem_right t _
      (Ideal.mul_mem_mul (Ideal.pow_mem_pow hh₁_m m) (Ideal.pow_mem_pow hh₂_m m))
  have hmem_m1 : π f ∈ maximalIdeal R ^ (m + 1) :=
    Ideal.pow_le_pow_right (by omega : m + 1 ≤ m + m) hmem_2m
  have hmap_max : maximalIdeal R = (maximalIdeal A).map π :=
    (IsLocalRing.map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective).symm
  rw [hmap_max, ← Ideal.map_pow] at hmem_m1
  have hpre : f ∈ ((maximalIdeal A ^ (m + 1)).map π).comap π := hmem_m1
  rw [Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker] at hpre
  exact hf_not hpre

/-- **Regularity of an equimultiple curve inside a regular divisor**: in a 3D regular local ring
`(A, 𝔪)`, if `e ∈ 𝔪 \ 𝔪²`, `2 ≤ m`, `f ∉ 𝔪 ^ (m + 1) ⊔ (e)`, and `p` is a height-2 prime
(`dim (A ⧸ p) = 1`) containing `e` with `f ∈ (p · A_p)^m`, then `A ⧸ p` is a regular local ring. -/
theorem isRegularLocalRing_quotient_of_mem_prime_pow_mod_regParam {A : Type u} [CommRing A]
    [IsRegularLocalRing A] (hdim : ringKrullDim A = 3)
    {e f : A} (he_m : e ∈ maximalIdeal A) (he_2 : e ∉ maximalIdeal A ^ 2)
    {m : ℕ} (hm : 2 ≤ m) (hf_not : f ∉ maximalIdeal A ^ (m + 1) ⊔ Ideal.span {e})
    {p : Ideal A} [p.IsPrime] (hdim_p : ringKrullDim (A ⧸ p) = 1) (he_p : e ∈ p)
    (hf_p : algebraMap A (Localization.AtPrime p) f ∈
      maximalIdeal (Localization.AtPrime p) ^ m) :
    IsRegularLocalRing (A ⧸ p) := by
  let R := A ⧸ Ideal.span {e}
  let π : A →+* R := Ideal.Quotient.mk (Ideal.span {e})
  have he0 : e ≠ 0 := fun h0 ↦ he_2 (by rw [h0]; exact zero_mem _)
  have _ : IsRegularLocalRing R := TauCeti.IsRegularLocalRing.quotient_span_singleton he_m he_2
  have hsf3 : (maximalIdeal A).spanFinrank = 3 := by
    have h := (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)).trans hdim
    exact_mod_cast h
  have hadd := TauCeti.IsRegularLocalRing.spanFinrank_maximalIdeal_quotient_span_singleton_add_one
    he0
  have hdimR : ringKrullDim R = 2 := by
    rw [← _root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)]
    have hsfR : (maximalIdeal R).spanFinrank = 2 := by
      change (maximalIdeal (A ⧸ Ideal.span {e})).spanFinrank = 2
      omega
    rw [hsfR]; rfl
  let q : Ideal R := p.map π
  have hker : RingHom.ker π ≤ p := by
    rw [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem]; exact he_p
  have _ : q.IsPrime := isPrime_map_of_surjective_ker_le Ideal.Quotient.mk_surjective hker
  have hcom : q.comap π = p := comap_map_of_surjective_ker_le Ideal.Quotient.mk_surjective hker
  have hq_ne_max : q ≠ maximalIdeal R := by
    intro heq
    have _ : q.IsMaximal := heq ▸ IsLocalRing.maximalIdeal.isMaximal R
    have _ : p.IsMaximal :=
      hcom ▸ Ideal.comap_isMaximal_of_surjective π Ideal.Quotient.mk_surjective
    let _ : Field (A ⧸ p) := Ideal.Quotient.field p
    have h0 : ringKrullDim (A ⧸ p) = 0 := ringKrullDim_eq_zero_of_field (A ⧸ p)
    rw [h0] at hdim_p; exact absurd hdim_p (by decide)
  have hq_ne_bot : q ≠ ⊥ := by
    intro hbot
    have hpe : p = Ideal.span {e} := by
      have hc := hcom
      rw [hbot, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at hc
      exact hc.symm
    rw [hpe, hdimR] at hdim_p
    exact absurd hdim_p (by decide)
  obtain ⟨h, hh⟩ :=
    (TauCeti.IsRegularLocalRing.isPrincipal_of_ne_maximalIdeal hdimR.le hq_ne_max).principal
  have hh' : q = Ideal.span {h} := hh
  have hh0 : h ≠ 0 := fun h0 ↦ hq_ne_bot (by rw [hh', h0, Ideal.span_singleton_zero])
  have hh_prime : Prime h := (Ideal.span_singleton_prime hh0).mp (hh' ▸ ‹q.IsPrime›)
  have hh_m : h ∈ maximalIdeal R :=
    IsLocalRing.le_maximalIdeal ‹q.IsPrime›.ne_top (by rw [hh']; exact Ideal.subset_span rfl)
  have hdvd : h ^ m ∣ π f := by
    obtain ⟨s, hs, hsf⟩ := exists_notMem_mul_mem_pow_of_mem_loc_pow p hf_p
    have hmul_mem : π s * π f ∈ Ideal.span {h} ^ m := by
      rw [← map_mul, ← hh', ← Ideal.map_pow]; exact Ideal.mem_map_of_mem π hsf
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmul_mem
    have hndvd_s : ¬ h ∣ π s := fun hd ↦ hs <| by
      rw [← hcom, Ideal.mem_comap, hh', Ideal.mem_span_singleton]; exact hd
    have hstep : ∀ k : ℕ, ∀ y : R, h ^ k ∣ π s * y → h ^ k ∣ y := fun k ↦ by
      induction k with
      | zero => intro y _; rw [pow_zero]; exact one_dvd y
      | succ k ih =>
        intro y hy
        have h1 : h ∣ π s * y := (dvd_pow_self h (Nat.succ_ne_zero k)).trans hy
        rcases hh_prime.dvd_or_dvd h1 with hs' | hy'
        · exact absurd hs' hndvd_s
        · obtain ⟨y', rfl⟩ := hy'
          have hk : h ^ k ∣ π s * y' := by
            obtain ⟨t, ht⟩ := hy
            refine ⟨t, mul_left_cancel₀ hh_prime.ne_zero ?_⟩
            calc h * (π s * y') = π s * (h * y') := by ring
              _ = h ^ (k + 1) * t := ht
              _ = h * (h ^ k * t) := by rw [pow_succ']; ring
          obtain ⟨t', rfl⟩ := ih y' hk
          exact ⟨t', by rw [pow_succ', mul_assoc]⟩
    exact hstep m (π f) hmul_mem
  have hh_2 : h ∉ maximalIdeal R ^ 2 := by
    intro h2
    obtain ⟨t, ht⟩ := hdvd
    have hmem_2m : π f ∈ maximalIdeal R ^ (2 * m) := by
      rw [ht, pow_mul]
      exact Ideal.mul_mem_right t _ (Ideal.pow_mem_pow h2 m)
    have hmem_m1 : π f ∈ maximalIdeal R ^ (m + 1) :=
      Ideal.pow_le_pow_right (by omega : m + 1 ≤ 2 * m) hmem_2m
    have hmap_max : maximalIdeal R = (maximalIdeal A).map π :=
      (IsLocalRing.map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective).symm
    rw [hmap_max, ← Ideal.map_pow] at hmem_m1
    have hpre : f ∈ ((maximalIdeal A ^ (m + 1)).map π).comap π := hmem_m1
    rw [Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker] at hpre
    exact hf_not hpre
  have _ : IsRegularLocalRing (R ⧸ Ideal.span {h}) :=
    TauCeti.IsRegularLocalRing.quotient_span_singleton hh_m hh_2
  let e1 : (R ⧸ Ideal.span {h}) ≃+* (R ⧸ q) := Ideal.quotEquivOfEq hh'.symm
  let e2 : (R ⧸ q) ≃+* (A ⧸ p) :=
    DoubleQuot.quotQuotEquivQuotOfLE ((Ideal.span_singleton_le_iff_mem p).mpr he_p)
  exact IsRegularLocalRing.of_ringEquiv (e1.trans e2)

end RegularParameterExtension

/-! ### Section 2: No Vertical Equimultiple Curves in a Curve Blowup -/

section NoVerticalCurves

/-- Auxiliary: strict monotonicity of coheight along a proper specialization on a scheme of
dimension `≤ 3`. -/
private theorem coheight_lt_of_specializes_ne_ecd {W : Scheme.{u}}
    (hdimW : topologicalKrullDim W ≤ 3) {x y : W} (hxy : x ⤳ y) (hne : x ≠ y) :
    Order.coheight x < Order.coheight y := by
  have hco_le : Order.coheight x ≤ 3 := WithBot.coe_le_coe.mp
    ((TauCeti.coheight_le_topologicalKrullDim x).trans hdimW)
  have hlt : y < x := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hxy)
    (fun hyx ↦ hne (hxy.antisymm (Scheme.le_iff_specializes.mp hyx)).eq)
  exact Order.coheight_strictAnti hlt (hco_le.trans_lt (by decide))

/-- Auxiliary: `S ⧸ (u, z)` is a regular local ring (hence a domain) for a 3D regular system of
parameters `{u, v, z}`. -/
theorem isRegularLocalRing_quotient_pair {S : Type u} [CommRing S]
    [IsRegularLocalRing S] (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) :
    IsRegularLocalRing (S ⧸ Ideal.span ({u, z} : Set S)) := by
  have hsf3 : (maximalIdeal S).spanFinrank = 3 := by
    have h := (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).trans hdim
    exact_mod_cast h
  have hrange : Ideal.span (Set.range ![u, z, v]) = maximalIdeal S := by
    rw [← hspan]; congr 1; ext t
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
  have hJ : Ideal.span ({u, z} : Set S) =
      Ideal.span (![u, z, v] '' {j : Fin 3 | (j : ℕ) < 2}) := by
    congr 1; ext t
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      fin_cases i
      · left; rfl
      · right; rfl
      · exact absurd hi (by decide)
  exact IsRegularLocalRing.isRegularLocalRing_quotient_of_regularSystem
    (show 2 ≤ 3 by decide) hrange hsf3 hJ

/-- Auxiliary: on the `u`-chart of the blowup of a 3D regular local ring along `(u, z)`, the
exceptional principal ideal `(u)` is prime. -/
private theorem isPrime_span_curveBlowup_u {S : Type u} [CommRing S]
    [IsRegularLocalRing S] (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) :
    let B := (Ideal.span ({u, z} : Set S)).affineBlowup u (Localization.Away u)
    (Ideal.span {algebraMap S B u}).IsPrime := by
  intro B
  have _ : IsRegularLocalRing (S ⧸ Ideal.span ({u, z} : Set S)) :=
    isRegularLocalRing_quotient_pair hdim hspan
  have hdom : IsDomain (B ⧸ Ideal.span {algebraMap S B u}) :=
    (curveBlowupQuotEquiv hdim hspan).injective.isDomain
  exact (Ideal.Quotient.isDomain_iff_prime _).mp hdom

/-- Auxiliary: on a regular curve blowup chart `B = (u, z).affineBlowup u` of a 3D regular local
ring `S`, any prime `Q` of `B` lying over `maximalIdeal S` with `ringKrullDim (B_Q) = 2` satisfies
`f_B ∉ Q` whenever `f ∈ (u, z)^m`, `m = ordMax f`, and `algebraMap S B f = u^m * f_B`. -/
private theorem notMem_prime_dim_two_of_curveBlowup {S : Type u} [CommRing S]
    [IsRegularLocalRing S] (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) {f : S} (hf0 : f ≠ 0)
    (hf_curve : f ∈ Ideal.span {u, z} ^ ordMax f)
    {f_B : (Ideal.span {u, z}).affineBlowup u (Localization.Away u)}
    (hf_eq : algebraMap S _ f = algebraMap S _ u ^ ordMax f * f_B)
    (Q : Ideal ((Ideal.span {u, z}).affineBlowup u (Localization.Away u))) [Q.IsPrime]
    (hQ_over : Q.comap (algebraMap S _) = maximalIdeal S)
    (hQ_dim : ringKrullDim (Localization.AtPrime Q) = 2) :
    f_B ∉ Q := by
  classical
  let I : Ideal S := Ideal.span {u, z}
  let B := I.affineBlowup u (Localization.Away u)
  let m := ordMax f
  have hzI : z ∈ I := Ideal.subset_span (by simp)
  have hf_not : f ∉ maximalIdeal S ^ (m + 1) := notMem_maximalIdeal_pow_ordMax_succ hf0
  obtain ⟨c, hc_eq⟩ := exists_homog_expansion_pair m hf_curve
  let z_B : B := ⟨divBy z u, Ideal.divBy_mem_affineBlowup hzI⟩
  have hzB_mul : algebraMap S B u * z_B = algebraMap S B z := Subtype.ext (algebraMap_mul_divBy z u)
  have hfB_sum : f_B = ∑ k : Fin (m + 1), algebraMap S B (c k) * z_B ^ k.1 := by
    apply ((Ideal.isRegular_algebraMap_affineBlowup (I := I) (a := u)).pow m).left
    dsimp only
    rw [← hf_eq, hc_eq, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_mul, map_pow, map_pow, ← hzB_mul, mul_pow,
      show algebraMap S B u ^ m = algebraMap S B u ^ (m - k.1) * algebraMap S B u ^ k.1 by
        rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)]]
    ring
  let ψ := curveBlowupFiberHom hdim hspan
  have hψ_fB : ψ f_B = ∑ k : Fin (m + 1), Polynomial.C (residue S (c k)) * Polynomial.X ^ k.1 := by
    rw [hfB_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_pow, curveBlowupFiberHom_algebraMap, curveBlowupFiberHom_divBy_z]
  have hψ_ne : ψ f_B ≠ 0 := by
    intro h0; apply hf_not; rw [hc_eq]
    refine Ideal.sum_mem _ fun k _ ↦ ?_
    have hck_res : residue S (c k) = 0 := by
      have hcoeff :=
        congrArg (fun p : Polynomial (ResidueField S) ↦ p.coeff k.1) (hψ_fB.symm.trans h0)
      have hcsum : (∑ x : Fin (m + 1), Polynomial.C (residue S (c x)) *
            Polynomial.X ^ x.1).coeff k.1 =
          ∑ x : Fin (m + 1), (Polynomial.C (residue S (c x)) * Polynomial.X ^ x.1).coeff k.1 :=
        map_sum (Polynomial.lcoeff (ResidueField S) k.1) _ _
      rw [Polynomial.coeff_zero, hcsum] at hcoeff
      rw [Finset.sum_eq_single k (fun l _ hlk ↦ by
        rw [Polynomial.coeff_C_mul_X_pow]
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hlk (Fin.ext h.symm)))
        (fun h ↦ absurd (Finset.mem_univ k) h),
        Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hcoeff
      exact hcoeff
    have hck_m : c k ∈ maximalIdeal S := Ideal.Quotient.eq_zero_iff_mem.mp hck_res
    have hu_m : u ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
    have hz_m : z ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
    have hmem_add : c k * u ^ (m - k.1) * z ^ k.1 ∈ maximalIdeal S ^ (1 + (m - k.1) + k.1) := by
      rw [pow_add, pow_add, pow_one]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hck_m (Ideal.pow_mem_pow hu_m _))
        (Ideal.pow_mem_pow hz_m _)
    have hpow_eq : maximalIdeal S ^ (1 + (m - k.1) + k.1) = maximalIdeal S ^ (m + 1) :=
      congrArg (maximalIdeal S ^ ·) (by omega)
    exact hpow_eq ▸ hmem_add
  have hker := curveBlowupFiberHom_ker_le hdim hspan Q hQ_over
  have hker_prime : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  have hQ_eq_ker : Q = RingHom.ker ψ := by
    by_contra hne
    have hker_lt : RingHom.ker ψ < Q := lt_of_le_of_ne hker (Ne.symm hne)
    let P₁ : Ideal B := Ideal.span {algebraMap S B u}
    have hP₁_prime : P₁.IsPrime := isPrime_span_curveBlowup_u hdim hspan
    have hu0 : algebraMap S B u ≠ 0 := by
      intro h0
      have h1 : algebraMap S (Localization.Away u) u = 0 := congrArg Subtype.val h0
      have hunit := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away u) u
      rw [h1, isUnit_zero_iff] at hunit
      have _ : Subsingleton (Localization.Away u) := subsingleton_of_zero_eq_one hunit
      have _ : Subsingleton B := Function.Injective.subsingleton Subtype.val_injective
      exact ‹Q.IsPrime›.ne_top (Subsingleton.elim _ _)
    have hbot_lt_P₁ : (⊥ : Ideal B) < P₁ := bot_lt_iff_ne_bot.mpr fun h0 ↦ hu0 (by
      have : algebraMap S B u ∈ (⊥ : Ideal B) := h0 ▸ Ideal.subset_span rfl
      exact Ideal.mem_bot.mp this)
    have hP₁_le_ker : P₁ ≤ RingHom.ker ψ := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, curveBlowupFiberHom_algebraMap]
      have hu_m : u ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
      rw [(IsLocalRing.residue_eq_zero_iff u).mpr hu_m, map_zero]
    have hv_not_P₁ : algebraMap S B v ∉ P₁ := by
      intro hvP₁
      have hmk0 : Ideal.Quotient.mk P₁ (algebraMap S B v) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hvP₁
      have hC0 := congrArg (curveBlowupQuotEquiv hdim hspan) hmk0
      rw [map_zero, curveBlowupQuotEquiv_algebraMap] at hC0
      have hv_in_I : v ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (MvPolynomial.C_eq_zero.mp hC0)
      have hmax_eq : maximalIdeal S = I := by
        refine le_antisymm ?_ (Ideal.span_le.mpr (by
          rintro _ (rfl | rfl) <;> exact hspan ▸ Ideal.subset_span (by simp)))
        rw [← hspan, Ideal.span_le]
        rintro _ (rfl | rfl | rfl)
        · exact Ideal.subset_span (by simp)
        · exact hv_in_I
        · exact Ideal.subset_span (by simp)
      have hsf3 : (maximalIdeal S).spanFinrank = 3 := by
        have h := (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).trans hdim
        exact_mod_cast h
      have hsf_le2 : (maximalIdeal S).spanFinrank ≤ 2 := by
        rw [hmax_eq]
        have h1 : I = Ideal.span (({u, z} : Finset S) : Set S) := by simp [I]
        rw [h1]
        have h2 := Submodule.spanFinrank_span_le_ncard_of_finite
          (R := S) (Finset.finite_toSet ({u, z} : Finset S))
        rw [Set.ncard_coe_finset] at h2
        exact h2.trans Finset.card_le_two
      omega
    have hv_in_ker : algebraMap S B v ∈ RingHom.ker ψ := by
      rw [RingHom.mem_ker, curveBlowupFiberHom_algebraMap]
      have hv_m : v ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
      rw [(IsLocalRing.residue_eq_zero_iff v).mpr hv_m, map_zero]
    have hP₁_lt_ker : P₁ < RingHom.ker ψ :=
      lt_of_le_of_ne hP₁_le_ker (fun heq ↦ hv_not_P₁ (heq ▸ hv_in_ker))
    have hQ_ht3 : (3 : ℕ∞) ≤ Q.height := by
      have _ : Nontrivial B := nontrivial_of_ne _ _ hu0
      let ch : LTSeries (PrimeSpectrum B) :=
        { length := 3
          toFun := fun i ↦ match i with
            | ⟨0, _⟩ => ⟨⊥, Ideal.isPrime_bot⟩
            | ⟨1, _⟩ => ⟨P₁, hP₁_prime⟩
            | ⟨2, _⟩ => ⟨RingHom.ker ψ, hker_prime⟩
            | ⟨3, _⟩ => ⟨Q, inferInstance⟩
          step := fun i ↦ by
            fin_cases i
            · exact hbot_lt_P₁
            · exact hP₁_lt_ker
            · exact hker_lt }
      have hlast : ch.last = ⟨Q, inferInstance⟩ := rfl
      have hlen : (3 : ℕ∞) ≤ Order.height (⟨Q, inferInstance⟩ : PrimeSpectrum B) := by
        rw [← hlast]; exact Order.length_le_height_last (p := ch)
      rw [← PrimeSpectrum.height_eq_orderHeight (⟨Q, inferInstance⟩ : PrimeSpectrum B)] at hlen
      exact hlen
    have hdim_ge3 : (3 : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime Q) := by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q)]
      exact WithBot.coe_le_coe.mpr hQ_ht3
    rw [hQ_dim] at hdim_ge3
    exact absurd hdim_ge3 (by decide)
  intro hfQ
  rw [hQ_eq_ker, RingHom.mem_ker] at hfQ
  exact hψ_ne hfQ

/-- Pure-algebra saturation lemma for `notMem_equimultipleLocus_vertical_curveBlowup_chart`: on
`B = J.affineBlowup u` where `J = Ideal.span {u, z}`, the strict-transform ideal of `(f)` is
generated by an element `f_B ∉ qJ` whenever `qJ` lies over `maximalIdeal A` with
`ringKrullDim (Localization.AtPrime qJ) = 2`. -/
private theorem exists_strictTransform_sat_notMem_prime_curveBlowup {A : Type u} [CommRing A]
    [IsRegularLocalRing A] (hdim_w : ringKrullDim A = 3) {f u v z : A} (hf0 : f ≠ 0)
    (hf_uz : f ∈ Ideal.span ({u, z} : Set A) ^ ordMax f)
    (hspan_uz : Ideal.span ({u, v, z} : Set A) = maximalIdeal A)
    (J : Ideal A) (hJ : J = Ideal.span ({u, z} : Set A))
    (qJ : Ideal (J.affineBlowup u (Localization.Away u))) [qJ.IsPrime]
    (hqJ_over : qJ.comap (algebraMap A _) = maximalIdeal A)
    (hqJ_dim : ringKrullDim (Localization.AtPrime qJ) = 2) :
    ∃ f_B : J.affineBlowup u (Localization.Away u),
      ((Ideal.span {f}).map (algebraMap A (Localization.Away u))).comap
        (algebraMap (J.affineBlowup u (Localization.Away u)) (Localization.Away u)) =
        Ideal.span {f_B} ∧
      f_B ∉ qJ := by
  subst hJ
  obtain ⟨f_B, hfB_eq, _⟩ := existsUnique_strictTransform_curveBlowup_u hf_uz
  have hfB_not_q : f_B ∉ qJ :=
    notMem_prime_dim_two_of_curveBlowup hdim_w hspan_uz hf0 hf_uz hfB_eq qJ hqJ_over hqJ_dim
  let B0 := (Ideal.span ({u, z} : Set A)).affineBlowup u (Localization.Away u)
  have hu_prime : Prime (algebraMap A B0 u) := by
    have hsp : (Ideal.span {algebraMap A B0 u}).IsPrime :=
      isPrime_span_curveBlowup_u hdim_w hspan_uz
    refine (Ideal.span_singleton_prime ?_).mp hsp
    intro h0
    have h1 : algebraMap A (Localization.Away u) u = 0 := congrArg Subtype.val h0
    have hunit := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away u) u
    rw [h1, isUnit_zero_iff] at hunit
    have _ : Subsingleton (Localization.Away u) := subsingleton_of_zero_eq_one hunit
    have _ : Subsingleton B0 := Function.Injective.subsingleton Subtype.val_injective
    exact hsp.ne_top (Subsingleton.elim _ _)
  have hfB_not_u : f_B ∉ Ideal.span {algebraMap A B0 u} := by
    intro hmem_u
    have hu_in_q : algebraMap A B0 u ∈ qJ := by
      rw [← Ideal.mem_comap, hqJ_over]; exact hspan_uz ▸ Ideal.subset_span (by simp)
    exact hfB_not_q ((Ideal.span_singleton_le_iff_mem qJ).mpr hu_in_q hmem_u)
  have hsat : ((Ideal.span {f}).map (algebraMap A (Localization.Away u))).comap
      (algebraMap B0 (Localization.Away u)) = Ideal.span {f_B} := by
    refine le_antisymm ?_ ?_
    · intro x hx
      rw [Ideal.mem_comap, Ideal.map_span, Set.image_singleton,
        Ideal.mem_span_singleton] at hx
      obtain ⟨y, hy⟩ := hx
      obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers u) y
      have heq_loc : algebraMap B0 (Localization.Away u) (algebraMap A B0 u ^ n * x) =
          algebraMap B0 (Localization.Away u) (algebraMap A B0 f * algebraMap A B0 r) := by
        have h1 : algebraMap B0 (Localization.Away u) x *
              algebraMap A (Localization.Away u) (u ^ n) =
            algebraMap A (Localization.Away u) f *
              (y * algebraMap A (Localization.Away u) (u ^ n)) := by
          rw [hy]; ring
        have hr' : y * algebraMap A (Localization.Away u) (u ^ n) =
            algebraMap A (Localization.Away u) r := by simpa using hr
        rw [hr'] at h1
        simpa [map_mul, map_pow, mul_comm, mul_left_comm, mul_assoc] using h1
      have heq_B : algebraMap A B0 u ^ n * x =
          algebraMap A B0 u ^ ordMax f * (f_B * algebraMap A B0 r) := by
        have hinj : Function.Injective (algebraMap B0 (Localization.Away u)) :=
          Subtype.val_injective
        rw [← mul_assoc, ← hfB_eq]
        exact hinj heq_loc
      have hstep : ∀ k : ℕ, ∀ y : B0, f_B ∣ algebraMap A B0 u ^ k * y → f_B ∣ y := fun k ↦ by
        induction k with
        | zero => intro y hy; simpa using hy
        | succ k ih =>
          intro y hy
          obtain ⟨t, ht⟩ := hy
          have h1 : algebraMap A B0 u ∣ f_B * t := by
            refine ⟨algebraMap A B0 u ^ k * y, ?_⟩
            calc f_B * t = algebraMap A B0 u ^ (k + 1) * y := ht.symm
              _ = algebraMap A B0 u * (algebraMap A B0 u ^ k * y) := by rw [pow_succ', mul_assoc]
          rcases hu_prime.dvd_or_dvd h1 with hu_fB | hu_t
          · exact absurd (Ideal.mem_span_singleton.mpr hu_fB) hfB_not_u
          · obtain ⟨t', rfl⟩ := hu_t
            refine ih y ⟨t', mul_left_cancel₀ hu_prime.ne_zero ?_⟩
            calc algebraMap A B0 u * (algebraMap A B0 u ^ k * y)
                  = algebraMap A B0 u ^ (k + 1) * y := by rw [pow_succ', mul_assoc]
              _ = f_B * (algebraMap A B0 u * t') := ht
              _ = algebraMap A B0 u * (f_B * t') := by ring
      exact Ideal.mem_span_singleton.mpr
        (hstep n x ⟨algebraMap A B0 u ^ ordMax f * algebraMap A B0 r, by rw [heq_B]; ring⟩)
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, Ideal.map_span,
        Set.image_singleton, Ideal.mem_span_singleton]
      have hunit := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away u) u
      obtain ⟨inv_u, hinv⟩ := (hunit.pow (ordMax f)).exists_right_inv
      refine ⟨inv_u, ?_⟩
      have hval : algebraMap A (Localization.Away u) f =
          algebraMap A (Localization.Away u) u ^ ordMax f * (f_B : Localization.Away u) :=
        congrArg Subtype.val hfB_eq
      calc (f_B : Localization.Away u)
            = (f_B : Localization.Away u) *
                (algebraMap A (Localization.Away u) u ^ ordMax f * inv_u) := by
                  rw [hinv, mul_one]
        _ = (algebraMap A (Localization.Away u) u ^ ordMax f *
                (f_B : Localization.Away u)) * inv_u := by ring
        _ = algebraMap A (Localization.Away u) f * inv_u := by rw [hval]
  exact ⟨f_B, hsat, hfB_not_q⟩

/-- Auxiliary: if `J.map e = ⊤` for a ring isomorphism `e`, then `J = ⊤`. -/
private theorem ideal_eq_top_of_map_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) {J : Ideal R} (h : J.map e.toRingHom = ⊤) : J = ⊤ := by
  have h1 := congrArg (Ideal.map e.symm.toRingHom) h
  have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := by ext x; simp
  rwa [Ideal.map_map, hcomp, Ideal.map_id, Ideal.map_top] at h1

/-- Chart-level contradiction for `notMem_equimultipleLocus_vertical_curveBlowup`: if a coheight-2
equimultiple point `η'` lies in the affine blowup chart `u` over a 3D closed point `w` of a
regular equimultiple curve `I.stalkIdeal w = Ideal.span {u, z}`, we obtain `False`. -/
private theorem notMem_equimultipleLocus_vertical_curveBlowup_chart {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (I : W.IdealSheafData) [IsRegular I.subscheme]
    (hI : I.comap ι ≠ ⊥)
    {m : ℕ} (hm : 1 ≤ m) {w : W} (hdim_w : ringKrullDim (W.presheaf.stalk w) = 3)
    {f : W.presheaf.stalk w} (hf : ι.ker.stalkIdeal w = Ideal.span {f}) (hf0 : f ≠ 0)
    (hord_f : ordMax f = m) (hf_p : f ∈ I.stalkIdeal w ^ m)
    {u v z : W.presheaf.stalk w}
    (hp_uz : I.stalkIdeal w = Ideal.span ({u, z} : Set (W.presheaf.stalk w)))
    (hspan_uz : Ideal.span ({u, v, z} : Set (W.presheaf.stalk w)) =
      maximalIdeal (W.presheaf.stalk w))
    {η' : I.blowup} (hη'_co : Order.coheight η' = 2)
    (hη'_mem : η' ∈ equimultipleLocus (H.strictTransform I hI) m)
    (hu_p : u ∈ I.stalkIdeal w)
    (q : PrimeSpectrum ((I.stalkIdeal w).affineBlowup u (Localization.Away u)))
    (hψq : (affineBlowupι (Localization.Away u) hu_p ≫ blowupStalkChart I w) q = η')
    (hq_over : q.asIdeal.comap
      (algebraMap (W.presheaf.stalk w) ((I.stalkIdeal w).affineBlowup u (Localization.Away u))) =
      maximalIdeal (W.presheaf.stalk w)) :
    False := by
  subst hψq
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ := H.isClosedImmersion
  have _ := H.isIntegralX
  let H' := H.strictTransform I hI
  have _ := H'.isNoetherianW
  have _ := H'.isRegularW
  have _ : IsRegularLocalRing (W.presheaf.stalk w) := H.isRegularW.isRegularLocalRing_stalk w
  have hq_dim : ringKrullDim (Localization.AtPrime q.asIdeal) = 2 := by
    rw [← ringKrullDim_eq_of_ringEquiv (blowupStalkChartAffineEquiv I w hu_p q),
      ringKrullDim_stalk_eq_coheight _, hη'_co]
    rfl
  have hker_eq := stalkIdeal_strictTransform_affineBlowup_eq ι I w hu_p q
  have hf_uz : f ∈ Ideal.span ({u, z} : Set (W.presheaf.stalk w)) ^ ordMax f := by
    rw [hord_f, ← hp_uz]; exact hf_p
  obtain ⟨f_B, hsat, hfB_not_q⟩ :=
    exists_strictTransform_sat_notMem_prime_curveBlowup hdim_w hf0 hf_uz hspan_uz
      (I.stalkIdeal w) hp_uz q.asIdeal hq_over hq_dim
  have hker_top : ((I.blowupMap ι).ker.stalkIdeal
      ((affineBlowupι (Localization.Away u) hu_p ≫ blowupStalkChart I w) q)).map
      (blowupStalkChartAffineEquiv I w hu_p q).toRingHom = ⊤ := by
    rw [hker_eq, hf, hsat, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]
    exact IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime q.asIdeal)
      q.asIdeal f_B |>.mpr hfB_not_q
  have hker_η'_top : (I.blowupMap ι).ker.stalkIdeal
      ((affineBlowupι (Localization.Away u) hu_p ≫ blowupStalkChart I w) q) = ⊤ :=
    ideal_eq_top_of_map_ringEquiv (blowupStalkChartAffineEquiv I w hu_p q) hker_top
  have hnot_range :
      ((affineBlowupι (Localization.Away u) hu_p ≫ blowupStalkChart I w) q) ∉
        Set.range (I.blowupMap ι) := by
    have _ : IsClosedImmersion (I.blowupMap ι) := H'.isClosedImmersion
    rw [← (I.blowupMap ι).isClosedEmbedding.isClosed_range.closure_eq,
      ← Scheme.Hom.support_ker (f := I.blowupMap ι),
      mem_support_iff_stalkIdeal_ne_top, not_not]
    exact hker_η'_top
  have hmult0 : multAt H' _ = 0 := (multAt_eq_zero_iff H' _).mpr hnot_range
  have hle : m ≤ multAt H' _ := (mem_equimultipleLocus_iff H' m _).mp hη'_mem
  omega

/-- **No-Vertical-Equimultiple-Curve Theorem**: when blowing up a regular equimultiple curve
`I = vanishingIdeal ⟨closure {η}, isClosed_closure⟩` (`Order.coheight η = 2`,
`η ∈ equimultipleLocus H m`, `1 ≤ m`, `∀ w, multAt H w ≤ m`, `IsClosed (equimultipleLocus H m)`),
every coheight-2 equimultiple curve `η' ∈ equimultipleLocus (H.strictTransform I hI) m` maps to a
coheight-2 equimultiple curve `I.blowupToBase η' ∈ equimultipleLocus H m`. -/
theorem notMem_equimultipleLocus_vertical_curveBlowup {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) {m : ℕ} (hm : 1 ≤ m)
    (hmax : ∀ w : W, multAt H w ≤ m) (hclosed : IsClosed (equimultipleLocus H m))
    {η : W} (hη : Order.coheight η = 2) (hη_mem : η ∈ equimultipleLocus H m)
    [IsRegular (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({η} : Set W), isClosed_closure⟩).subscheme]
    (hI : (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({η} : Set W), isClosed_closure⟩).comap ι ≠ ⊥)
    {η' : (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({η} : Set W), isClosed_closure⟩).blowup}
    (hη'_co : Order.coheight η' = 2)
    (hη'_mem : η' ∈ equimultipleLocus (H.strictTransform
      (Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩) hI) m) :
    let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩
    Order.coheight (I.blowupToBase η') = 2 ∧ I.blowupToBase η' ∈ equimultipleLocus H m := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ := H.isClosedImmersion
  have _ := H.isIntegralX
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩
  let H' := H.strictTransform I hI
  let w : W := I.blowupToBase η'
  by_cases hw_supp : w ∈ (I.support : Set W)
  · by_cases hw_eq : w = η
    · refine ⟨?_, ?_⟩
      · change Order.coheight w = 2; rw [hw_eq]; exact hη
      · change w ∈ equimultipleLocus H m; rw [hw_eq]; exact hη_mem
    · exfalso
      have hw_cl : w ∈ closure ({η} : Set W) := by
        rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hw_supp
      have hsp : η ⤳ w := specializes_iff_mem_closure.mpr hw_cl
      have hco_gt : (2 : ℕ∞) < Order.coheight w :=
        hη ▸ coheight_lt_of_specializes_ne_ecd H.dimW hsp (Ne.symm hw_eq)
      have hco_le : Order.coheight w ≤ 3 := WithBot.coe_le_coe.mp
        ((TauCeti.coheight_le_topologicalKrullDim w).trans H.dimW)
      have hco_w : Order.coheight w = 3 := le_antisymm hco_le (Order.succ_le_of_lt hco_gt)
      have hdim_w : ringKrullDim (W.presheaf.stalk w) = 3 := by
        rw [ringKrullDim_stalk_eq_coheight w, hco_w]; rfl
      have hperm := permissible_regularCurve_of_maxMult H hmax hclosed hη hη_mem
      have hmult_w : multAt H w = m := hperm.2.1 w hw_supp
      have hle_pow : ι.ker.stalkIdeal w ≤ I.stalkIdeal w ^ m := by
        rw [← hmult_w]; exact hperm.2.2.1 w hw_supp
      obtain ⟨hp_prime, hp_reg, hdim_p⟩ := hperm.2.2.2 w hw_supp hdim_w
      let A := W.presheaf.stalk w
      let p := I.stalkIdeal w
      have _ : IsRegularLocalRing A := H.isRegularW.isRegularLocalRing_stalk w
      have _ : p.IsPrime := hp_prime
      have _ : IsRegularLocalRing (A ⧸ p) := hp_reg
      obtain ⟨f, hf⟩ := H.locallyPrincipal w
      have hf0 : f ≠ 0 :=
        fun h0 ↦ H.ker_stalkIdeal_ne_bot w (by rw [hf, h0, Ideal.span_singleton_zero])
      have hf_p : f ∈ p ^ m := hle_pow (hf ▸ Ideal.subset_span rfl)
      have hord_f : ordMax f = m := by rw [← multAt_eq_ordMax H w hf, hmult_w]
      obtain ⟨a₀, ha₀_p, ha₀_2⟩ : ∃ a₀ ∈ p, a₀ ∉ maximalIdeal A ^ 2 := by
        have hp_ne_bot : p ≠ ⊥ := fun hbot ↦ by
          have hdimA : ringKrullDim (A ⧸ p) = 3 := by
            rw [hbot, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A), hdim_w]
          rw [hdimA] at hdim_p; exact absurd hdim_p (by decide)
        obtain ⟨x, hx_p, hx_2⟩ := Ideal.exists_mem_notMem_maximalIdeal_sq_of_quotient p hp_ne_bot
        exact ⟨x, hx_p, hx_2⟩
      obtain ⟨v₀, z₀, hp_eq0, hspan0⟩ := extend_regParam_curve_dim_three hdim_w hdim_p ha₀_p ha₀_2
      have hp_eq0' : p = Ideal.span ({a₀, z₀} : Set A) := hp_eq0
      let gens : Fin 2 → A
        | 0 => a₀
        | 1 => z₀
      have hgens_span : Ideal.span (Set.range gens) = p := by
        rw [hp_eq0']; congr 1; ext t
        simp [gens, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      obtain ⟨u₀, hu₀, -⟩ := exists_blowupStalkChart_eq_of_blowupToBase_eq I w rfl
      obtain ⟨idx, q, hqk⟩ := TopologicalSpace.Opens.mem_iSup.mp
        ((iSup_opensRange_affineBlowupι (I := p) hgens_span).ge
          (show u₀ ∈ (⊤ : (Proj (grade p)).Opens) from trivial))
      match idx, q, hqk with
      | 0, q, hqk =>
        have hψq : (affineBlowupι (Localization.Away a₀) ha₀_p ≫ blowupStalkChart I w) q = η' := by
          change blowupStalkChart I w ((affineBlowupι (Localization.Away a₀) _) q) = η'
          rw [hqk, hu₀]
        have hq_over := comap_eq_maximalIdeal_of_blowupStalkChart I ha₀_p q hψq
        exact notMem_equimultipleLocus_vertical_curveBlowup_chart H I hI hm hdim_w hf hf0 hord_f
          hf_p hp_eq0' hspan0 hη'_co hη'_mem ha₀_p q hψq hq_over
      | 1, q, hqk =>
        have hz₀_p : z₀ ∈ p := by rw [hp_eq0']; exact Ideal.subset_span (by simp)
        have hp_swap : p = Ideal.span ({z₀, a₀} : Set A) := by
          rw [hp_eq0', Set.pair_comm]
        have hspan_swap : Ideal.span ({z₀, v₀, a₀} : Set A) = maximalIdeal A := by
          rw [← hspan0]; congr 1; ext t; simp; tauto
        have hψq : (affineBlowupι (Localization.Away z₀) hz₀_p ≫ blowupStalkChart I w) q = η' := by
          change blowupStalkChart I w ((affineBlowupι (Localization.Away z₀) _) q) = η'
          rw [hqk, hu₀]
        have hq_over := comap_eq_maximalIdeal_of_blowupStalkChart I hz₀_p q hψq
        exact notMem_equimultipleLocus_vertical_curveBlowup_chart H I hI hm hdim_w hf hf0 hord_f
          hf_p hp_swap hspan_swap hη'_co hη'_mem hz₀_p q hψq hq_over
  · obtain ⟨e, -, -, -⟩ := stalkIso_of_notMem_support ι I hw_supp
    have hco_w : Order.coheight w = 2 := by
      have hdim_eq :
          ringKrullDim (W.presheaf.stalk w) = ringKrullDim (I.blowup.presheaf.stalk η') :=
        ringKrullDim_eq_of_ringEquiv e
      rw [ringKrullDim_stalk_eq_coheight w, ringKrullDim_stalk_eq_coheight η', hη'_co] at hdim_eq
      exact WithBot.coe_injective hdim_eq
    have hmult_eq : multAt H' η' = multAt H w :=
      multAt_strictTransform_eq_of_notMem_support H I hI hw_supp
    have hw_mem : w ∈ equimultipleLocus H m := by
      rw [mem_equimultipleLocus_iff, ← hmult_eq]
      exact (mem_equimultipleLocus_iff H' m η').mp hη'_mem
    exact ⟨hco_w, hw_mem⟩

end NoVerticalCurves

end AlgebraicGeometry
