/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.ArtinLFunction
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.FieldTheory.Galois.Abelian.Basic
public import TauCeti.FieldTheory.GaloisGroups.Discriminant.Field
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
public import TauCeti.NumberTheory.LFunctions.Hecke.Primitive
public import TauCeti.NumberTheory.NumberField.Index.Basic

import PaperLib.NumberTheory.NumberField.IndexForm.FieldIndex
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import TauCeti.NumberTheory.NumberField.Discriminant.OfIntegralBasis
import TauCeti.NumberTheory.NumberField.Discriminant.Stickelberger
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# S₃ Galois Closure and Discriminant Structure for Cubic Fields of Negative Discriminant

Let `K / ℚ` be a cubic number field with `NumberField.discr K < 0`. Its Galois closure `L / ℚ`
cannot have order `3` because every Galois number field of odd degree over `ℚ` is totally real,
so `Gal(L / ℚ) ≃ S₃`, containing a unique imaginary quadratic discriminant subfield `F ⊆ L`
with `discr K = discr F * m ^ 2` (`m ≥ 1`) and a faithful cubic Artin character `ψ` of `F`.

## Main definitions

* `PaperLib.NumberField.galEquivPerm3`: isomorphism
  `Gal(P.SplittingField / ℚ) ≃* Equiv.Perm (Fin 3)`.

## Main results

* `PaperLib.NumberField.dedekindZetaCoeff_eq_of_algEquiv`: `ℚ`-isomorphic number fields share the
  same Dedekind zeta coefficients.
* `PaperLib.NumberField.card_gal_splittingField_cubic`,
  `PaperLib.NumberField.mem_fixingSubgroup_discrField_iff`: `S₃` Galois closure structure and
  characterization of the alternating fixing subgroup.
* `PaperLib.NumberField.cubic_discrField_properties`,
  `PaperLib.NumberField.cubic_discr_eq_discrField_mul_sq`: imaginary quadratic discriminant
  subfield `F` and discriminant index factorization `discr K = discr F * m ^ 2`.
* `PaperLib.NumberField.exists_cubic_galoisChar`,
  `PaperLib.NumberField.isAbelianGalois_of_card_three`,
  `PaperLib.NumberField.primitiveArtinCharacter_cubic_props`: faithful cubic Galois and induced
  primitive Artin ray-class characters.

## References

* E. Hecke (1927), *Zur Theorie der elliptischen Modulfunktionen*, Math. Ann. 97, 210–242.
* J.-P. Serre (1977), *Modular forms of weight one and Galois representations*, in *Algebraic
  Number Fields* (ed. A. Fröhlich), Academic Press, pp. 193–268, §5.2.
-/

public noncomputable section

open NumberField Polynomial
open scoped IntermediateField NumberField

namespace PaperLib.NumberField

/-- The Dedekind zeta coefficients of isomorphic number fields agree. -/
theorem dedekindZetaCoeff_eq_of_algEquiv {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃ₐ[ℚ] L) (n : ℕ) :
    TauCeti.dedekindZetaCoeff K n = TauCeti.dedekindZetaCoeff L n := by
  by_cases hn : n = 0
  · subst hn; simp [TauCeti.dedekindZetaCoeff_zero]
  · have h := TauCeti.normCoeff_map (K := K) (L := L) e.toRingEquiv 1 n
    rw [TauCeti.IdealArithmeticFunction.map_one, TauCeti.normCoeff_one_apply,
      TauCeti.normCoeff_one_apply, ite_eq_right hn, ite_eq_right hn] at h
    exact Nat.cast_injective (R := ℂ) h.symm

private lemma isTotallyReal_of_odd_finrank_of_isGalois (K : Type*) [Field K] [NumberField K]
    (hodd : Odd (Module.finrank ℚ K)) [IsGalois ℚ K] : IsTotallyReal K := by
  classical
  have hsum := InfinitePlace.card_add_two_mul_card_eq_rank K
  have hr1_ne : InfinitePlace.nrRealPlaces K ≠ 0 := fun h0 ↦ by
    rw [h0, zero_add] at hsum
    exact Nat.not_even_iff_odd.mpr hodd ⟨InfinitePlace.nrComplexPlaces K, by omega⟩
  obtain ⟨⟨w₀, hw₀⟩⟩ := Fintype.card_pos_iff.mp (by
    simpa [InfinitePlace.nrRealPlaces] using Nat.pos_of_ne_zero hr1_ne)
  refine IsTotallyReal.mk fun w ↦ ?_
  let e₀ := w₀.embedding.toRatAlgHom.equivFieldRange
  have : Normal ℚ w₀.embedding.toRatAlgHom.fieldRange := Normal.of_algEquiv e₀
  have hrange : (w.embedding.toRatAlgHom.comp e₀.symm.toAlgHom).fieldRange =
      w₀.embedding.toRatAlgHom.fieldRange := AlgHom.fieldRange_of_normal _
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  ext x
  obtain ⟨y, hy⟩ : w.embedding x ∈ w₀.embedding.toRatAlgHom.fieldRange := by
    rw [← hrange]
    exact ⟨e₀ x, by change w.embedding (e₀.symm (e₀ x)) = w.embedding x; rw [e₀.symm_apply_apply]⟩
  simpa [ComplexEmbedding.conjugate_coe_eq, ← hy] using
    RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hw₀)) y

private lemma not_isGalois_of_finrank_eq_three_of_discr_lt_zero (K : Type*) [Field K]
    [NumberField K] (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0) :
    ¬ IsGalois ℚ K := by
  intro _
  have : IsTotallyReal K :=
    isTotallyReal_of_odd_finrank_of_isGalois K (by rw [hdeg]; exact ⟨1, rfl⟩)
  have hsign := NumberField.sign_discr K
  rw [IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero] at hsign
  exact not_lt_of_gt (Int.sign_eq_one_iff_pos.mp hsign) hdisc

private lemma isFundamentalDiscr_mul_sq_of_discr_eq (dF dK : ℤ) (q : ℚ) (hq : q ≠ 0)
    (hdF : Int.IsFundamentalDiscr dF) (hdK_mod : dK % 4 = 0 ∨ dK % 4 = 1)
    (hrel : (dK : ℚ) = (dF : ℚ) * q ^ 2) :
    ∃ m : ℕ, 1 ≤ m ∧ dK = dF * (m : ℤ) ^ 2 := by
  let u : ℤ := q.num; let v : ℕ := q.den
  have hv_pos : 0 < v := q.pos
  have hu_ne : u ≠ 0 := Rat.num_ne_zero.mpr hq
  have hcop : u.natAbs.Coprime v := q.reduced
  have hrel_int : dK * (v : ℤ) ^ 2 = dF * u ^ 2 := by
    have hvq : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv_pos.ne'
    have hq_eq : q = (u : ℚ) / (v : ℚ) := (Rat.num_div_den q).symm
    exact_mod_cast show (dK : ℚ) * (v : ℚ) ^ 2 = (dF : ℚ) * (u : ℚ) ^ 2 by
      rw [hrel, hq_eq, div_pow, mul_div_assoc', div_mul_cancel₀ _ (pow_ne_zero 2 hvq)]
  have hv_sq_dvd : (v : ℤ) ^ 2 ∣ dF :=
    ((Int.isCoprime_iff_nat_coprime.mpr
      (by simpa using hcop.symm)).pow_left.pow_right).dvd_of_dvd_mul_right
      ⟨dK, by rw [← hrel_int]; ring⟩
  have hv_eq_one : v = 1 := by
    by_contra hv1
    let p : ℕ := v.minFac
    have hp_prime : p.Prime := Nat.minFac_prime hv1
    have hp_dvd : p ∣ v := Nat.minFac_dvd v
    have hodd_dvd : ∀ r : ℕ, r.Prime → Odd r → r ∣ v → False := fun r hrp hrodd hrd ↦ by
      obtain ⟨t, ht⟩ := Int.natCast_dvd_natCast.mpr hrd
      exact (Int.isFundamentalDiscr_def.mp hdF).2.2 r hrp hrodd
        (dvd_trans ⟨t ^ 2, by rw [ht]; ring⟩ hv_sq_dvd)
    rcases hp_prime.eq_two_or_odd' with hp2 | hp_odd
    · rw [hp2] at hp_dvd
      have hu_odd : Odd u := Int.odd_iff.mpr <| by
        have h1 : ¬ 2 ∣ u.natAbs :=
          fun h1 ↦ Nat.not_coprime_of_dvd_of_dvd (by norm_num) h1 hp_dvd hcop
        omega
      by_cases h4v : 4 ∣ v
      · obtain ⟨k, hk⟩ := Int.natCast_dvd_natCast.mpr h4v
        have h16 : (16 : ℤ) ∣ dF := dvd_trans ⟨k ^ 2, by rw [hk]; ring⟩ hv_sq_dvd
        obtain ⟨x, hx⟩ : (4 : ℤ) ∣ dF := dvd_trans (by norm_num) h16
        obtain ⟨y, hy⟩ := h16
        exact ((Int.isFundamentalDiscr_def.mp hdF).2.1 x hx).1 ⟨y, by linarith⟩
      · obtain ⟨k, hk⟩ := hp_dvd
        have hk1 : k = 1 := by
          by_contra hk_ne
          have : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hv_pos.ne' (by simp [hk, hk0])
          let r := k.minFac; have hrp : r.Prime := Nat.minFac_prime (by omega)
          rcases hrp.eq_two_or_odd' with hr2 | hrodd
          · have h2d : 2 ∣ k := by rw [← hr2]; exact Nat.minFac_dvd k
            obtain ⟨t, ht⟩ := h2d
            exact h4v ⟨t, by omega⟩
          · exact hodd_dvd r hrp hrodd (dvd_trans (Nat.minFac_dvd k) ⟨2, by rw [hk, mul_comm]⟩)
        have hv2 : v = 2 := by rw [hk, hk1, mul_one]
        rw [hv2] at hv_sq_dvd hrel_int
        obtain ⟨x, hx⟩ := hv_sq_dvd
        have hdk_eq : dK = x * u ^ 2 :=
          mul_right_cancel₀ (by norm_num : (4 : ℤ) ≠ 0)
            (by linear_combination hrel_int + u ^ 2 * hx)
        have hu2_mod : u ^ 2 % 4 = 1 := by
          obtain ⟨m, hm⟩ := hu_odd
          have hsq : u ^ 2 = 4 * (m * m + m) + 1 := by rw [hm]; ring
          omega
        have hx_mod : dK % 4 = x % 4 := by
          rw [hdk_eq, Int.mul_emod, hu2_mod, mul_one, Int.emod_emod]
        have hx_bad := (Int.isFundamentalDiscr_def.mp hdF).2.1 x hx; omega
    · exact hodd_dvd p hp_prime hp_odd hp_dvd
  have hq_int : q = (u : ℚ) := by
    nth_rw 1 [← Rat.num_div_den q]
    rw [show (v : ℚ) = 1 from by exact_mod_cast hv_eq_one, div_one]
  have hdK_int : dK = dF * u ^ 2 := by exact_mod_cast (hq_int ▸ hrel)
  exact ⟨u.natAbs, Int.natAbs_pos.mpr hu_ne, by rw [hdK_int, Int.natAbs_sq]⟩

private lemma perm3_sign_eq_one_of_cube_eq_one (σ : Equiv.Perm (Fin 3))
    (h3 : σ ^ 3 = 1) : Equiv.Perm.sign σ = 1 := by revert σ h3; decide

/-- The Galois group of the splitting field of an irreducible rational cubic polynomial with a
negative-discriminant cubic root subfield has order `6`. -/
theorem card_gal_splittingField_cubic (P : ℚ[X]) (hPi : Irreducible P)
    (hPdeg : P.natDegree = 3) (K₀ : IntermediateField ℚ P.SplittingField)
    (hK₀_deg : Module.finrank ℚ K₀ = 3)
    (hK₀_disc :
      have : NumberField P.SplittingField := ⟨⟩
      NumberField.discr K₀ < 0) :
    Nat.card (P.SplittingField ≃ₐ[ℚ] P.SplittingField) = 6 := by
  classical
  have : NumberField P.SplittingField := ⟨⟩
  have hP_sep := hPi.separable
  have hL_splits := Polynomial.SplittingField.splits P
  have _ : Fact ((P.map (algebraMap ℚ P.SplittingField)).Splits) := ⟨hL_splits⟩
  have _ : IsGalois ℚ P.SplittingField := IsGalois.of_separable_splitting_field hP_sep
  have hcard_roots : Fintype.card (P.rootSet P.SplittingField) = 3 := by
    rw [Polynomial.card_rootSet_eq_natDegree hP_sep hL_splits, hPdeg]
  have hdvd6 : Nat.card (P.SplittingField ≃ₐ[ℚ] P.SplittingField) ∣ 6 := by
    let _ : Fintype (Polynomial.Gal.galActionHom P P.SplittingField).range := Fintype.ofFinite _
    have h1 := Nat.card_congr
      (Equiv.ofInjective _ (Polynomial.Gal.galActionHom_injective P P.SplittingField))
    have h2 : Nat.card (Polynomial.Gal.galActionHom P P.SplittingField).range ∣ 6 := by
      simpa [Nat.card_eq_fintype_card, Fintype.card_perm, hcard_roots, Nat.factorial] using
        Subgroup.card_subgroup_dvd_card (Polynomial.Gal.galActionHom P P.SplittingField).range
    change Nat.card P.Gal ∣ 6; rwa [h1]
  have hdvd_finrank : 3 ∣ Nat.card (P.SplittingField ≃ₐ[ℚ] P.SplittingField) := by
    rw [IsGalois.card_aut_eq_finrank ℚ P.SplittingField, ← hK₀_deg]
    exact ⟨_, (Module.finrank_mul_finrank ℚ K₀ P.SplittingField).symm⟩
  have hne3 : Nat.card (P.SplittingField ≃ₐ[ℚ] P.SplittingField) ≠ 3 := fun h3 ↦ by
    have hfinL : Module.finrank ℚ P.SplittingField = 3 := by
      rw [← IsGalois.card_aut_eq_finrank ℚ P.SplittingField, h3]
    have hmul := Module.finrank_mul_finrank ℚ K₀ P.SplittingField
    have hfinK₀L : Module.finrank K₀ P.SplittingField = 1 := by
      rw [hK₀_deg, hfinL] at hmul; omega
    have eK₀ : K₀ ≃ₐ[ℚ] P.SplittingField :=
      (IntermediateField.equivOfEq (IntermediateField.finrank_eq_one_iff_eq_top.mp hfinK₀L)).trans
        IntermediateField.topEquiv
    exact not_isGalois_of_finrank_eq_three_of_discr_lt_zero K₀ hK₀_deg hK₀_disc
      (IsGalois.of_algEquiv eK₀.symm)
  have hpos : 0 < Nat.card (P.SplittingField ≃ₐ[ℚ] P.SplittingField) := Nat.card_pos
  have hle6 := Nat.le_of_dvd (by norm_num) hdvd6
  obtain ⟨k, hk⟩ := hdvd_finrank
  have hk2 : k ≤ 2 := by nlinarith
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp_all

/-- Explicit isomorphism `Gal(P.SplittingField / ℚ) ≃* Equiv.Perm (Fin 3)` when the Galois group of
an irreducible rational cubic `P` has order `6`. -/
def galEquivPerm3 (P : ℚ[X]) (hPi : Irreducible P) (hPdeg : P.natDegree = 3)
    (hcard : Nat.card (P.SplittingField ≃ₐ[ℚ] P.SplittingField) = 6) :
    (P.SplittingField ≃ₐ[ℚ] P.SplittingField) ≃* Equiv.Perm (Fin 3) := by
  classical
  have hL_splits := Polynomial.SplittingField.splits P
  have _ : Fact ((P.map (algebraMap ℚ P.SplittingField)).Splits) := ⟨hL_splits⟩
  have hcard_roots : Fintype.card (P.rootSet P.SplittingField) = 3 := by
    rw [Polynomial.card_rootSet_eq_natDegree hPi.separable hL_splits, hPdeg]
  have e_root : P.rootSet P.SplittingField ≃ Fin 3 :=
    Fintype.equivOfCardEq (by simp [hcard_roots])
  have hbij : Function.Bijective (Polynomial.Gal.galActionHom P P.SplittingField) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨Polynomial.Gal.galActionHom_injective P P.SplittingField, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    change Nat.card (P.SplittingField ≃ₐ[ℚ] P.SplittingField) =
      Nat.card (Equiv.Perm (P.rootSet P.SplittingField))
    rw [hcard, Nat.card_eq_fintype_card, Fintype.card_perm, hcard_roots]; decide
  exact (MulEquiv.ofBijective _ hbij).trans (Equiv.permCongrHom e_root)

/-- For a monic irreducible rational polynomial `P` with `P.discr < 0`, the discriminant subfield
`TauCeti.discrField P P.SplittingField` is an imaginary quadratic Galois number field of negative
discriminant. -/
theorem cubic_discrField_properties (P : ℚ[X]) (hPm : P.Monic) (hPi : Irreducible P)
    (hPdisc : P.discr < 0) :
    have : NumberField P.SplittingField := ⟨⟩
    let F := TauCeti.discrField P P.SplittingField
    Module.finrank ℚ F = 2 ∧ IsGalois ℚ F ∧ NumberField.InfinitePlace.nrComplexPlaces F = 1 ∧
      NumberField.InfinitePlace.nrRealPlaces F = 0 ∧ NumberField.discr F < 0 := by
  have : NumberField P.SplittingField := ⟨⟩
  let L := P.SplittingField; let F := TauCeti.discrField P L
  have hcard_roots := Polynomial.card_rootSet_eq_natDegree hPi.separable
    (Polynomial.SplittingField.splits P)
  let e_root : Fin P.natDegree ≃ P.rootSet L :=
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_roots])).symm
  let δ : L := TauCeti.discrSqrt e_root
  have hδ_sq : δ ^ 2 = algebraMap ℚ L P.discr := Polynomial.Monic.discrSqrt_sq hPm e_root
  have hnonsq : ¬ IsSquare P.discr := fun ⟨r, hr⟩ ↦ not_le_of_gt hPdisc (hr ▸ mul_self_nonneg r)
  have hfin2 := TauCeti.finrank_discrField_eq_two hδ_sq hnonsq
  have hgalF := TauCeti.isGalois_discrField (f := P) (E := L) (by norm_num : ringChar ℚ ≠ 2)
  have hδ_mem : δ ∈ F := by
    change δ ∈ TauCeti.discrField P L
    rw [TauCeti.discrField_eq_adjoin_simple hδ_sq]
    exact IntermediateField.mem_adjoin_simple_self ℚ δ
  have _ := NumberField.isTotallyComplex_of_sq_ratCast_of_neg
    (Subtype.ext hδ_sq : (⟨δ, hδ_mem⟩ : F) ^ 2 = algebraMap ℚ F P.discr) hPdisc
  have hnC := NumberField.InfinitePlace.nrComplexPlaces_eq_one_of_finrank_eq_two hfin2
  have hnR : NumberField.InfinitePlace.nrRealPlaces F = 0 := by
    have hsum := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F
    rw [hnC, hfin2] at hsum; omega
  have hdiscF : NumberField.discr F < 0 := by
    have hnot : ¬ (0 < NumberField.discr F) := by
      rw [← NumberField.InfinitePlace.even_nrComplexPlaces_iff_zero_lt_discr, hnC]; decide
    exact lt_of_le_of_ne (not_lt.mp hnot) (NumberField.discr_ne_zero F)
  exact ⟨hfin2, hgalF, hnC, hnR, hdiscF⟩

/-- For an integral primitive element `θ` of `K` with minimal polynomial `P` of negative
discriminant, `discr K = discr (discrField P P.SplittingField) * m ^ 2` for some `m ≥ 1`. -/
theorem cubic_discr_eq_discrField_mul_sq (K : Type*) [Field K] [NumberField K]
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K) (P : ℚ[X])
    (hP_eq : P = minpoly ℚ (θ.1 : K)) (hPm : P.Monic) (hPi : Irreducible P) (hPdisc : P.discr < 0) :
    have : NumberField P.SplittingField := ⟨⟩
    let F := TauCeti.discrField P P.SplittingField
    ∃ m : ℕ, 1 ≤ m ∧ NumberField.discr K = NumberField.discr F * (m : ℤ) ^ 2 := by
  have : NumberField P.SplittingField := ⟨⟩
  let L := P.SplittingField; let F := TauCeti.discrField P L
  rcases cubic_discrField_properties P hPm hPi hPdisc with ⟨hfin2, _, _, _, hdiscF⟩
  have hcard_roots := Polynomial.card_rootSet_eq_natDegree hPi.separable
    (Polynomial.SplittingField.splits P)
  let e_root : Fin P.natDegree ≃ P.rootSet L :=
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_roots])).symm
  let δ : L := TauCeti.discrSqrt e_root
  have hδ_sq : δ ^ 2 = algebraMap ℚ L P.discr := Polynomial.Monic.discrSqrt_sq hPm e_root
  have hδ_mem : δ ∈ F := by
    change δ ∈ TauCeti.discrField P L
    rw [TauCeti.discrField_eq_adjoin_simple hδ_sq]
    exact IntermediateField.mem_adjoin_simple_self ℚ δ
  let δF : F := ⟨δ, hδ_mem⟩
  have hδF_sq : δF ^ 2 = algebraMap ℚ F P.discr := Subtype.ext hδ_sq
  have hδF_not_rat : δF ∉ (⊥ : IntermediateField ℚ F) := fun hmem ↦ by
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem
    have hq2 : q ^ 2 = P.discr := (algebraMap ℚ F).injective (by rw [map_pow, hq, hδF_sq])
    exact not_le_of_gt hPdisc (hq2 ▸ sq_nonneg q)
  obtain ⟨η, hη⟩ := TauCeti.Multiquadratic.exists_sq_eq_discr (K := ↥F) hfin2
  have hli : LinearIndependent ℚ ![ (1 : F), δF ] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc' : (c 0 : F) + (c 1 : F) * δF = 0 := by
      simpa [Fin.sum_univ_two, Algebra.smul_def] using hc
    have hc1 : c 1 = 0 := by
      by_contra h1
      have h1F : (c 1 : F) ≠ 0 := by simpa using (algebraMap ℚ F).injective.ne h1
      exact hδF_not_rat (IntermediateField.mem_bot.mpr ⟨-c 0 / c 1, mul_left_cancel₀ h1F <| by
        rw [show (algebraMap ℚ F) (-c 0 / c 1) = -(c 0 : F) / (c 1 : F) by
          rw [map_div₀, map_neg]; rfl]
        field_simp; linear_combination -hc'⟩)
    have hc0 : c 0 = 0 := (algebraMap ℚ F).injective (by simpa [hc1] using hc')
    intro i; fin_cases i <;> assumption
  have hspan : Submodule.span ℚ (Set.range ![ (1 : F), δF ]) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, hfin2])
  obtain ⟨f, hf⟩ :=
    (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hspan ▸ Submodule.mem_top : η ∈ _)
  let a : ℚ := f 0; let c : ℚ := f 1
  have hη_eq : η = (a : F) + (c : F) * δF := by
    rw [← hf, Fin.sum_univ_two]; simp [a, c, Algebra.smul_def]
  have hδF_sq' : δF ^ 2 = (P.discr : F) := by simpa [Rat.cast_def] using hδF_sq
  have hη_sq : η ^ 2 = ((a ^ 2 + c ^ 2 * P.discr : ℚ) : F) + ((2 * a * c : ℚ) : F) * δF := by
    rw [hη_eq, add_sq, mul_pow, hδF_sq']; push_cast; ring
  have hcoeff : (a ^ 2 + c ^ 2 * P.discr - NumberField.discr F : ℚ) • (1 : F) +
      (2 * a * c : ℚ) • δF = 0 := by
    have hsub : η ^ 2 - ((NumberField.discr F : ℚ) : F) = 0 := sub_eq_zero.mpr (by simpa using hη)
    rw [hη_sq] at hsub
    rw [Algebra.smul_def, Algebra.smul_def, mul_one]
    change ((a ^ 2 + c ^ 2 * P.discr - NumberField.discr F : ℚ) : F) +
      ((2 * a * c : ℚ) : F) * δF = 0
    rw [← hsub]; push_cast; ring
  have hcv := Fintype.linearIndependent_iff.mp hli
    ![a ^ 2 + c ^ 2 * P.discr - NumberField.discr F, 2 * a * c]
    (by simpa [Fin.sum_univ_two] using hcoeff)
  have h0 : a ^ 2 + c ^ 2 * P.discr - NumberField.discr F = 0 := by simpa using hcv 0
  have h1 : 2 * a * c = 0 := by simpa using hcv 1
  have ha0 : a = 0 := by
    rcases mul_eq_zero.mp h1 with h2a | hc0
    · exact (mul_eq_zero.mp h2a).resolve_left two_ne_zero
    · exfalso
      have ha2 : a ^ 2 = NumberField.discr F := by rw [hc0] at h0; linear_combination h0
      exact not_lt_of_ge (ha2 ▸ sq_nonneg a) (Int.cast_lt.mpr hdiscF)
  have hc_ne : c ≠ 0 := fun hc0 ↦ NumberField.discr_ne_zero F (Int.cast_injective (α := ℚ) <| by
    rw [ha0, hc0] at h0; linear_combination -h0)
  have hc2P : c ^ 2 * P.discr = NumberField.discr F := by rw [ha0] at h0; linear_combination h0
  have hP_map : P = (minpoly ℤ θ.1).map (Int.castRingHom ℚ) := by
    rw [hP_eq]; simpa using minpoly.isIntegrallyClosed_eq_field_fractions (R := ℤ) (K := ℚ)
      (L := K) (Algebra.IsIntegral.isIntegral θ.1)
  have hP_discr_eq : P.discr = (θ.index : ℚ) ^ 2 * (NumberField.discr K : ℚ) := by
    rw [hP_map, Polynomial.Monic.discr_map (minpoly.monic (Algebra.IsIntegral.isIntegral θ.1))
      (Int.castRingHom ℚ),
      TauCeti.NumberField.IntegralPrimitiveElement.discr_minpoly_eq_index_sq_mul_discr]; simp
  let q : ℚ := (c * θ.index)⁻¹
  have hq_ne : q ≠ 0 := inv_ne_zero (mul_ne_zero hc_ne (Nat.cast_ne_zero.mpr θ.index_pos.ne'))
  have hrel : (NumberField.discr K : ℚ) = (NumberField.discr F : ℚ) * q ^ 2 := by
    have hidx : (θ.index : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr θ.index_pos.ne'
    rw [← hc2P, hP_discr_eq]; dsimp only [q]; field_simp
  exact isFundamentalDiscr_mul_sq_of_discr_eq (NumberField.discr F) (NumberField.discr K) q hq_ne
    (TauCeti.Multiquadratic.isFundamentalDiscr_discr hfin2)
    (TauCeti.NumberField.discr_emod_four_eq_zero_or_one K) hrel

/-- Existence of a faithful cubic character `Gal(L / F) →* ℂˣ` for a Galois extension of order
`3`. -/
theorem exists_cubic_galoisChar (F L : Type*) [Field F]
    [Field L] [Algebra F L]
    (hcard : Nat.card (L ≃ₐ[F] L) = 3) :
    ∃ ψ₀ : (L ≃ₐ[F] L) →* ℂˣ, Function.Injective ψ₀ ∧ ψ₀ ≠ 1 ∧ ψ₀ ^ 3 = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : IsCyclic (L ≃ₐ[F] L) := isCyclic_of_prime_card hcard
  let _ : CommGroup (L ≃ₐ[F] L) := IsCyclic.commGroup
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := L ≃ₐ[F] L)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hζ : IsPrimitiveRoot ζ 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  let uζ : ℂˣ := Units.mk0 ζ (hζ.ne_zero (by norm_num))
  have huζ3 : uζ ^ 3 = 1 := Units.ext (by simpa [uζ] using hζ.pow_eq_one)
  let ψ₀ : (L ≃ₐ[F] L) →* ℂˣ := monoidHomOfForallMemZpowers hg (g' := uζ)
    (by rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard]; exact orderOf_dvd_of_pow_eq_one huζ3)
  have hψ₀g : ψ₀ g = uζ := monoidHomOfForallMemZpowers_apply_gen hg _
  refine ⟨ψ₀, ?_, fun h1 ↦ by
      have hζ1 : ζ = 1 := by
        have hu : uζ = 1 := hψ₀g.symm.trans (by rw [h1, MonoidHom.one_apply])
        simpa [uζ] using congrArg (fun u : ℂˣ ↦ (u : ℂ)) hu
      exact hζ.ne_one (by norm_num) hζ1, ?_⟩
  · rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro x hx; obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
    rw [MonoidHom.mem_ker, map_zpow, hψ₀g] at hx
    obtain ⟨m, hm⟩ := (hζ.zpow_eq_one_iff_dvd k).mp (by simpa [uζ] using congrArg Units.val hx)
    rw [hm, zpow_mul, zpow_natCast, show g ^ 3 = 1 from hcard ▸ pow_card_eq_one', one_zpow]
  · refine MonoidHom.ext fun x ↦ ?_
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
    have hpow : (uζ ^ k) ^ (3 : ℕ) = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, huζ3, one_zpow]
    rw [MonoidHom.pow_apply, map_zpow, hψ₀g, hpow, MonoidHom.one_apply]

/-- Every Galois extension `L / F` of degree `3` is abelian. -/
theorem isAbelianGalois_of_card_three (F L : Type*) [Field F]
    [Field L] [Algebra F L] [IsGalois F L]
    (hcard : Nat.card (L ≃ₐ[F] L) = 3) : IsAbelianGalois F L := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : IsCyclic (L ≃ₐ[F] L) := isCyclic_of_prime_card hcard
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := L ≃ₐ[F] L)
  have : IsMulCommutative (L ≃ₐ[F] L) := ⟨⟨fun a b ↦ by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg a)
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg b)
    exact zpow_mul_comm g m n⟩⟩
  exact ⟨⟩

/-- Basic properties of the primitive Artin ray-class character associated to a faithful cubic
Galois character of an imaginary quadratic extension `L / F`. -/
theorem primitiveArtinCharacter_cubic_props (F L : Type) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsAbelianGalois F L]
    (hnR : NumberField.InfinitePlace.nrRealPlaces F = 0)
    {ψ₀ : (L ≃ₐ[F] L) →* ℂˣ} (hinj : Function.Injective ψ₀)
    (hne : ψ₀ ≠ 1) (hcube : ψ₀ ^ 3 = 1) :
    let ψ := TauCeti.ClassFieldTheory.primitiveArtinCharacter F L ψ₀
    ψ ≠ 1 ∧ ψ.character ^ 3 = 1 ∧ ψ.conductor.infinitePart = ∅ ∧
      ψ.conductor = TauCeti.ClassFieldTheory.abelianConductor F L := by
  classical
  intro ψ
  refine ⟨mt (TauCeti.ClassFieldTheory.primitiveArtinCharacter_eq_one_iff (K := F) (L := L)).mp hne,
    ?_, ?_, TauCeti.ClassFieldTheory.conductor_primitiveArtinCharacter_of_injective hinj⟩
  · apply TauCeti.GlobalNumberFields.HeckeCharacter.ofRayClassCharacter_injective ψ.conductor
    rw [map_pow, map_one,
      TauCeti.ClassFieldTheory.ofRayClassCharacter_character_primitiveArtinCharacter,
      ← map_pow, hcube, map_one]
  · have : IsEmpty {w : InfinitePlace F // w.IsReal} := by
      rw [← Fintype.card_eq_zero_iff]; simpa [NumberField.InfinitePlace.nrRealPlaces] using hnR
    exact Finset.eq_empty_of_forall_notMem fun w _ ↦ IsEmpty.false w

/-- An element of `Gal(P.SplittingField / ℚ)` fixes `TauCeti.discrField P P.SplittingField` if
and only if its permutation on the three roots has sign `1`. -/
theorem mem_fixingSubgroup_discrField_iff (P : ℚ[X]) (hPm : P.Monic)
    (hPi : Irreducible P) (hPdeg : P.natDegree = 3) (hPdisc : P.discr < 0)
    (hcard : Nat.card (P.SplittingField ≃ₐ[ℚ] P.SplittingField) = 6)
    (g : P.SplittingField ≃ₐ[ℚ] P.SplittingField) :
    g ∈ (TauCeti.discrField P P.SplittingField).fixingSubgroup ↔
      Equiv.Perm.sign (galEquivPerm3 P hPi hPdeg hcard g) = 1 := by
  classical
  let L := P.SplittingField
  have _ : IsGalois ℚ L := IsGalois.of_separable_splitting_field hPi.separable
  let eG := galEquivPerm3 P hPi hPdeg hcard
  let A₃ := (TauCeti.discrField P L).fixingSubgroup
  let sgnKer : Subgroup (L ≃ₐ[ℚ] L) := (Equiv.Perm.sign.comp eG.toMonoidHom).ker
  have hfin2 := (cubic_discrField_properties P hPm hPi hPdisc).1
  have hcardA₃ : Nat.card A₃ = 3 := by
    have hmul := Module.finrank_mul_finrank ℚ (TauCeti.discrField P L) L
    rw [IsGalois.card_fixingSubgroup_eq_finrank]
    have hfinL : Module.finrank ℚ L = 6 := by rw [← IsGalois.card_aut_eq_finrank ℚ L, hcard]
    rw [hfin2, hfinL] at hmul; omega
  have hle : A₃ ≤ sgnKer := fun x hx ↦ perm3_sign_eq_one_of_cube_eq_one (eG x) <| by
    have hx3 : x ^ 3 = 1 :=
      congrArg Subtype.val (hcardA₃ ▸ pow_card_eq_one' : (⟨x, hx⟩ : A₃) ^ 3 = 1)
    rw [← map_pow, hx3, map_one]
  have hcardSgn : Nat.card sgnKer = 3 := by
    have h1 : Nat.card sgnKer = Nat.card (Equiv.Perm.sign (α := Fin 3)).ker :=
      Nat.card_congr
        { toFun := fun x ↦ ⟨eG x.1, x.2⟩
          invFun := fun y ↦ ⟨eG.symm y.1, by
            change Equiv.Perm.sign (eG (eG.symm y.1)) = 1
            rw [eG.apply_symm_apply]; exact y.2⟩
          left_inv := fun x ↦ Subtype.ext (eG.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (eG.apply_symm_apply y.1) }
    exact h1.trans (by rw [Nat.card_eq_fintype_card]; decide)
  change g ∈ A₃ ↔ g ∈ sgnKer
  rw [Subgroup.eq_of_le_of_card_ge hle (by rw [hcardA₃, hcardSgn])]

end PaperLib.NumberField
