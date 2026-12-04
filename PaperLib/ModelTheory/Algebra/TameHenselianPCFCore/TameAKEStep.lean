module

public import PaperLib.ModelTheory.Algebra.TameHenselianPCFCore.TameAKEAlg

import PaperLib.ModelTheory.Algebra.TameHenselianPCFCore.OstrowskiTame

/-!
# Transcendental Residue Step and Residue-Enlargement Theorem for Equal-Characteristic-Zero AKE

This module proves the transcendental single-element residue extension step and combines it with the
algebraic step from `TameAKEAlg` to prove `exists_partialIso_extend_res`: any `PartialIso` state
between countable Henselian divisible subfields can be extended to absorb any countable elementary
subfield of the coefficient field, all under standard Lean axioms.
-/

public section

universe u v w

open FirstOrder FirstOrder.Language IsLocalRing Polynomial ValuationSubring Cardinal

open FirstOrder.ValuedField
open PaperLib.ValuationSubring

namespace PaperLib.FirstOrder.ValuedField

/-! ### 1. Transcendental Residue Extension Step -/

section ResidueTransStep

private lemma res_trans_K {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    {kA : Subfield K} {kB : Subfield L} (hkA : (kA : Set K) ⊆ A)
    {kE' : ElemSub kA} {kF' : ElemSub kB}
    {ek' : elemSubToSubfield kE' ≃+* elemSubToSubfield kF'} {E₀ : Subfield K}
    (st : ResState A B kA kB kE' kF' ek' E₀) (t : elemSubToSubfield kE')
    (ht_int : ¬ IsIntegral st.C t.1) :
    ∀ Q : (ResidueField (A.comap st.E.subtype))[X], Q ≠ 0 →
      Q.eval₂ (residueMapOfComap (rfl : A.comap st.E.subtype = A.comap st.E.subtype))
        (residue A ⟨t.1.1, hkA t.1.2⟩) ≠ 0 := by
  classical
  let A₀ : ValuationSubring st.E := A.comap st.E.subtype
  let eC : st.C ≃+* ResidueField A₀ := coeffSubfieldResEquiv hkA st.hCE st.hres
  intro Q hQ0 hQev; apply ht_int
  let Q_C : st.C[X] := Q.map eC.symm.toRingHom
  refine IsAlgebraic.isIntegral ⟨Q_C, map_ne_zero hQ0, ?_⟩
  by_contra hne
  have hval1 := valuation_eq_one_of_mem_coeffField hkA (aeval t.1 Q_C).2
    (fun h0 ↦ hne (Subtype.ext h0))
  have hres0 : residue A ⟨(aeval t.1 Q_C : kA).1, hkA (aeval t.1 Q_C).2⟩ = 0 := by
    rw [← hQev]
    rw [show Q = Q_C.map eC.toRingHom by simp only [Q_C, map_map]; ext i; simp, eval₂_map]
    have hgen : ∀ R : st.C[X],
        residue A ⟨(R.eval₂ st.C.subtype t.1 : kA).1, hkA (R.eval₂ st.C.subtype t.1).2⟩ =
          R.eval₂ ((residueMapOfComap (rfl : A.comap st.E.subtype = A₀)).comp eC.toRingHom)
            (residue A ⟨t.1.1, hkA t.1.2⟩) := fun R ↦ by
      induction R using Polynomial.induction_on' with
      | add p q hp hq =>
        simp only [eval₂_add]
        change residue A (⟨(p.eval₂ st.C.subtype t.1 : kA).1, hkA (p.eval₂ st.C.subtype t.1).2⟩ +
          ⟨(q.eval₂ st.C.subtype t.1 : kA).1, hkA (q.eval₂ st.C.subtype t.1).2⟩) = _
        rw [map_add, hp, hq]
      | monomial n c =>
        simp only [eval₂_monomial]
        change residue A (⟨c.1.1, hkA c.1.2⟩ * ⟨t.1.1, hkA t.1.2⟩ ^ n) = _
        rw [map_mul, map_pow]; congr 1
        change residue A ⟨c.1.1, hkA c.1.2⟩ = residueMapOfComap _ (eC c)
        rw [coeffSubfieldResEquiv_apply, residueMapOfComap_residue]; rfl
    exact hgen Q_C
  exact ne_of_lt ((A.mem_nonunits_iff).mp (coe_mem_nonunits_iff.mpr
    ((residue_eq_zero_iff _).mp hres0))) hval1

private lemma res_trans_L {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    {kA : Subfield K} {kB : Subfield L} (hkA : (kA : Set K) ⊆ A) (hkB : (kB : Set L) ⊆ B)
    {kE' : ElemSub kA} {kF' : ElemSub kB}
    {ek' : elemSubToSubfield kE' ≃+* elemSubToSubfield kF'} {E₀ : Subfield K}
    (st : ResState A B kA kB kE' kF' ek' E₀) (t : elemSubToSubfield kE')
    (ht_int : ¬ IsIntegral st.C t.1) :
    ∀ Q : (ResidueField (B.comap st.F.subtype))[X], Q ≠ 0 →
      Q.eval₂ (residueMapOfComap (rfl : B.comap st.F.subtype = B.comap st.F.subtype))
        (residue B ⟨(ek' t).1.1, hkB (ek' t).1.2⟩) ≠ 0 := by
  classical
  let A₀ : ValuationSubring st.E := A.comap st.E.subtype
  let B₀ : ValuationSubring st.F := B.comap st.F.subtype
  let eC : st.C ≃+* ResidueField A₀ := coeffSubfieldResEquiv hkA st.hCE st.hres
  intro Q hQ0 hQev
  let e_res : ResidueField A₀ ≃+* ResidueField B₀ :=
    RingEquiv.ofBijective (residueMapOfComap st.val)
      ⟨(residueMapOfComap st.val).injective, fun r ↦ by
        obtain ⟨y, rfl⟩ := residue_surjective r
        have hxA : (st.f.symm y.1 : K) ∈ A := (SetLike.ext_iff.mp st.val (st.f.symm y.1)).mp
          (by simp [ValuationSubring.mem_comap])
        refine ⟨residue A₀ ⟨st.f.symm y.1, hxA⟩, ?_⟩
        rw [residueMapOfComap_residue]; congr 1; exact Subtype.ext (st.f.apply_symm_apply y.1)⟩
  let Q_C : st.C[X] := (Q.map e_res.symm.toRingHom).map eC.symm.toRingHom
  rw [show Q = Q_C.map (e_res.toRingHom.comp eC.toRingHom) by
    simp only [Q_C, map_map]; ext i; simp, eval₂_map] at hQev
  have hval0 : aeval (ek' t) (Q_C.map (ek'.toRingHom.comp (Subfield.inclusion st.hCk))) = 0 := by
    by_contra hne
    let valL : elemSubToSubfield kF' :=
      aeval (ek' t) (Q_C.map (ek'.toRingHom.comp (Subfield.inclusion st.hCk)))
    have hval1 := valuation_eq_one_of_mem_coeffField hkB valL.1.2
      (fun h0 ↦ hne (Subtype.ext (Subtype.ext h0)))
    have hres0 : residue B ⟨valL.1.1, hkB valL.1.2⟩ = 0 := by
      rw [← hQev]
      have hgen : ∀ R : st.C[X],
          residue B ⟨(aeval (ek' t) (R.map (ek'.toRingHom.comp (Subfield.inclusion st.hCk)))).1.1,
            hkB (aeval (ek' t) (R.map (ek'.toRingHom.comp (Subfield.inclusion st.hCk)))).1.2⟩ =
          R.eval₂ ((residueMapOfComap (rfl : B.comap st.F.subtype = B₀)).comp
            (e_res.toRingHom.comp eC.toRingHom)) (residue B ⟨(ek' t).1.1, hkB (ek' t).1.2⟩) := by
        intro R
        induction R using Polynomial.induction_on' with
        | add p q hp hq =>
          simp only [Polynomial.map_add, map_add, eval₂_add]
          change residue B (⟨_, hkB (aeval (ek' t) (p.map _)).1.2⟩ +
            ⟨_, hkB (aeval (ek' t) (q.map _)).1.2⟩) = _
          rw [map_add, hp, hq]
        | monomial n c =>
          simp only [map_monomial, aeval_monomial, eval₂_monomial]
          change residue B (⟨(ek' ⟨c.1, st.hCk c.2⟩).1.1, hkB (ek' ⟨c.1, st.hCk c.2⟩).1.2⟩ *
            ⟨(ek' t).1.1, hkB (ek' t).1.2⟩ ^ n) = _
          rw [map_mul, map_pow]; congr 1
          change residue B _ = residueMapOfComap _ (e_res (eC c))
          rw [coeffSubfieldResEquiv_apply]
          have hct : e_res (residue A₀ ⟨⟨c.1.1, st.hCE c⟩, hkA c.1.2⟩) =
              residue B₀ ⟨⟨(ek' ⟨c.1, st.hCk c.2⟩).1.1, by
                rw [← st.hfe c]; exact (st.f ⟨c.1.1, st.hCE c⟩).2⟩,
                hkB (ek' ⟨c.1, st.hCk c.2⟩).1.2⟩ := by
            change residueMapOfComap st.val _ = _
            rw [residueMapOfComap_residue]; congr 1; apply Subtype.ext; apply Subtype.ext
            exact st.hfe c
          rw [hct, residueMapOfComap_residue]; rfl
      exact hgen Q_C
    exact ne_of_lt ((B.mem_nonunits_iff).mp (coe_mem_nonunits_iff.mpr
      ((residue_eq_zero_iff _).mp hres0))) hval1
  have h1 : ek' (aeval t (Q_C.map (Subfield.inclusion st.hCk))) = 0 := by
    change ek'.toRingHom (aeval t (Q_C.map (Subfield.inclusion st.hCk))) = 0
    rw [aeval_def, hom_eval₂, eval₂_map]
    have h2 := hval0; rw [aeval_def, eval₂_map] at h2; simpa [RingHom.comp_assoc] using h2
  have h2 : aeval t (Q_C.map (Subfield.inclusion st.hCk)) = 0 :=
    ek'.injective (h1.trans (map_zero ek').symm)
  have h0' : aeval t.1 Q_C = 0 := by
    have h3 := congrArg (elemSubToSubfield kE').subtype h2
    rw [aeval_def, hom_eval₂, eval₂_map, map_zero] at h3
    rw [show ((elemSubToSubfield kE').subtype.comp
      (algebraMap (elemSubToSubfield kE') (elemSubToSubfield kE'))).comp
        (Subfield.inclusion st.hCk) = algebraMap st.C kA from RingHom.ext fun _ ↦ rfl] at h3
    rw [aeval_def]; exact h3
  exact ht_int (IsAlgebraic.isIntegral ⟨Q_C, map_ne_zero (map_ne_zero hQ0), h0'⟩)

private lemma res_trans_poly_approx {K : Type u} [_root_.Field K]
    {A : ValuationSubring K} {kA : Subfield K} (hkA : (kA : Set K) ⊆ A)
    {E : Subfield K} {C : Subfield kA}
    (hres : ∀ z : E, (z : K) ∈ A → ∃ c : C, A.valuation ((z : K) - c.1.1) < 1)
    (t : kA) (R : E[X]) (hRA : ∀ i, ((R.coeff i : E) : K) ∈ A) :
    ∃ R_C : C[X], (∀ i, A.valuation (((R.coeff i : E) : K) - (R_C.coeff i).1.1) < 1) ∧
      A.valuation (aeval (t : K) R - (aeval t R_C : kA).1) < 1 := by
  classical
  choose a ha using fun i ↦ hres (R.coeff i) (hRA i)
  let R_C : C[X] := ∑ i ∈ Finset.range (R.natDegree + 1), monomial i (a i)
  have hcoeff : ∀ i, R_C.coeff i = if i < R.natDegree + 1 then a i else 0 := fun i ↦ by
    change (lcoeff C i) R_C = _
    simp only [R_C, map_sum, lcoeff_apply, coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq', Finset.mem_range]
  refine ⟨R_C, fun i ↦ ?_, ?_⟩
  · rw [hcoeff]; by_cases hi : i < R.natDegree + 1
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim]; exact ha i
    · rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim, coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  · have hsum : ((aeval t R_C : kA) : K) =
        ∑ i ∈ Finset.range (R.natDegree + 1), (a i).1.1 * (t : K) ^ i := by
      change kA.subtype (aeval t R_C) = _
      simp only [R_C, map_sum, aeval_monomial, map_mul, map_pow]
      rfl
    have h1 : aeval (t : K) R - (aeval t R_C : kA).1 =
        ∑ i ∈ Finset.range (R.natDegree + 1),
          (((R.coeff i : E) : K) - (a i).1.1) * (t : K) ^ i := by
      rw [aeval_eq_sum_range, hsum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Algebra.smul_def, sub_mul]; rfl
    rw [h1]; refine Valuation.map_sum_lt A.valuation one_ne_zero fun i _ ↦ ?_
    rw [map_mul, map_pow]
    exact (mul_le_mul' le_rfl (pow_le_one' ((A.valuation_le_one_iff _).mpr (hkA t.2))
      i)).trans_lt (by simpa using ha i)

private lemma res_trans_adjoin_res {K : Type u} [_root_.Field K]
    {A : ValuationSubring K} {kA : Subfield K} (hkA : (kA : Set K) ⊆ A)
    {E : Subfield K} {C : Subfield kA}
    (hres : ∀ z : E, (z : K) ∈ A → ∃ c : C, A.valuation ((z : K) - c.1.1) < 1)
    {t : kA} (ht_int : ¬ IsIntegral C t)
    (htrK : ∀ Q : (ResidueField (A.comap E.subtype))[X], Q ≠ 0 →
      Q.eval₂ (residueMapOfComap (rfl : A.comap E.subtype = A.comap E.subtype))
        (residue A ⟨(t : K), hkA t.2⟩) ≠ 0)
    (z : (IntermediateField.adjoin E ({(t : K)} : Set K)).toSubfield) (hzA : (z : K) ∈ A) :
    ∃ c : (IntermediateField.adjoin C ({t} : Set kA)).toSubfield,
      A.valuation ((z : K) - c.1.1) < 1 := by
  classical
  let C' : Subfield kA := (IntermediateField.adjoin C ({t} : Set kA)).toSubfield
  let A₀ : ValuationSubring E := A.comap E.subtype
  obtain ⟨P, Q, hQt, hz_div⟩ := exists_aeval_div_of_mem_adjoin_eq z.2
  by_cases hP : P = 0; · exact ⟨0, by rw [hz_div, hP, map_zero, zero_div]; simp⟩
  have hQ : Q ≠ 0 := fun h0 ↦ hQt (by simp [h0])
  obtain ⟨j, hj, hQmax⟩ := Q.support.exists_max_image
    (fun i ↦ A.valuation ((Q.coeff i : E) : K)) (support_nonempty.mpr hQ)
  let c := Q.coeff j; have hc0 : c ≠ 0 := mem_support_iff.mp hj
  have hcK0 : (c : K) ≠ 0 := fun h0 ↦ hc0 (Subtype.ext h0)
  have hvc : 0 < A.valuation (c : K) := zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr hcK0)
  have hQ_val : A.valuation (aeval (t : K) Q) = A.valuation (c : K) := by
    rw [valuation_aeval_eq_sup_of_residue_transcendental (rfl : A.comap E.subtype = A₀)
      (hkA t.2) htrK Q]
    exact le_antisymm (Finset.sup_le hQmax)
      (Finset.le_sup (f := fun i ↦ A.valuation ((Q.coeff i : E) : K)) hj)
  have hQ1A : ∀ i, (((Polynomial.C c⁻¹ * Q).coeff i : E) : K) ∈ A := fun i ↦ by
    rw [coeff_C_mul, ← A.valuation_le_one_iff, Subfield.coe_mul, Subfield.coe_inv, map_mul,
      map_inv₀, inv_mul_le_iff₀ hvc, mul_one]
    by_cases hi : Q.coeff i = 0; · simp [hi]
    exact hQmax i (mem_support_iff.mpr hi)
  have hP1A : ∀ i, (((Polynomial.C c⁻¹ * P).coeff i : E) : K) ∈ A := fun i ↦ by
    rw [coeff_C_mul, ← A.valuation_le_one_iff, Subfield.coe_mul, Subfield.coe_inv, map_mul,
      map_inv₀, inv_mul_le_iff₀ hvc, mul_one]
    by_cases hi : P.coeff i = 0; · simp [hi]
    have hP_le_Q : A.valuation (aeval (t : K) P) ≤ A.valuation (aeval (t : K) Q) := by
      rw [← div_le_one₀ (zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr hQt)), ← map_div₀, ← hz_div]
      exact (A.valuation_le_one_iff _).mpr hzA
    refine le_trans ?_ (hP_le_Q.trans_eq hQ_val)
    rw [valuation_aeval_eq_sup_of_residue_transcendental (rfl : A.comap E.subtype = A₀)
      (hkA t.2) htrK P]
    exact Finset.le_sup (f :=
      fun k ↦ A.valuation ((P.coeff k : E) : K)) (mem_support_iff.mpr hi)
  obtain ⟨P_C, -, hPdiff⟩ := res_trans_poly_approx hkA hres t (Polynomial.C c⁻¹ * P) hP1A
  obtain ⟨Q_C, hQcoeff, hQdiff⟩ := res_trans_poly_approx hkA hres t (Polynomial.C c⁻¹ * Q) hQ1A
  have hQC_ne : Q_C ≠ 0 := fun h0 ↦ by
    have hlt := hQcoeff j; rw [h0, coeff_zero, coeff_C_mul, inv_mul_cancel₀ hc0] at hlt
    simp at hlt
  have hQC_ev_ne : aeval t Q_C ≠ 0 := fun h0 ↦ ht_int (IsAlgebraic.isIntegral ⟨Q_C, hQC_ne, h0⟩)
  have hQC_val1 : A.valuation ((aeval t Q_C : kA) : K) = 1 :=
    valuation_eq_one_of_mem_coeffField hkA (aeval t Q_C).2 (fun h0 ↦ hQC_ev_ne (Subtype.ext h0))
  have hQ1_val1 : A.valuation (aeval (t : K) (Polynomial.C c⁻¹ * Q)) = 1 := by
    rw [map_mul, aeval_C, map_mul]
    change A.valuation (c : K)⁻¹ * A.valuation (aeval (t : K) Q) = 1
    rw [map_inv₀, hQ_val, inv_mul_cancel₀ hvc.ne']
  have hQ1_ne : aeval (t : K) (Polynomial.C c⁻¹ * Q) ≠ 0 :=
    A.valuation.ne_zero_iff.mp (by rw [hQ1_val1]; exact one_ne_zero)
  refine ⟨⟨aeval t P_C / aeval t Q_C,
    C'.div_mem (aeval_mem_adjoin_single P_C) (aeval_mem_adjoin_single Q_C)⟩, ?_⟩
  have hz_eq2 : (z : K) =
      aeval (t : K) (Polynomial.C c⁻¹ * P) / aeval (t : K) (Polynomial.C c⁻¹ * Q) := by
    rw [hz_div, map_mul, map_mul, aeval_C]
    change _ = ((c : K)⁻¹ * _) / ((c : K)⁻¹ * _); rw [mul_div_mul_left _ _ (inv_ne_zero hcK0)]
  rw [hz_eq2]
  have hQC_neK : ((aeval t Q_C : kA) : K) ≠ 0 := fun h0 ↦ hQC_ev_ne (Subtype.ext h0)
  change A.valuation (aeval (t : K) (Polynomial.C c⁻¹ * P) / aeval (t : K) (Polynomial.C c⁻¹ * Q) -
      (aeval t P_C : kA).1 / (aeval t Q_C : kA).1) < 1
  rw [div_sub_div _ _ hQ1_ne hQC_neK, map_div₀, A.valuation.map_mul, hQ1_val1, hQC_val1, mul_one,
    div_one, show aeval (t : K) (Polynomial.C c⁻¹ * P) * (aeval t Q_C : kA).1 -
      aeval (t : K) (Polynomial.C c⁻¹ * Q) * (aeval t P_C : kA).1 =
      (aeval (t : K) (Polynomial.C c⁻¹ * P) - (aeval t P_C : kA).1) * (aeval t Q_C : kA).1 -
      (aeval (t : K) (Polynomial.C c⁻¹ * Q) - (aeval t Q_C : kA).1) * (aeval t P_C : kA).1 by ring]
  refine (A.valuation.map_sub _ _).trans_lt (max_lt ?_ ?_)
  · rw [map_mul, hQC_val1, mul_one]; exact hPdiff
  · rw [map_mul]
    exact (mul_le_mul' le_rfl ((A.valuation_le_one_iff _).mpr (hkA (aeval t P_C).2))).trans_lt
      (by simpa using hQdiff)

private lemma res_step_trans {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    [HenselianLocalRing A] [HenselianLocalRing B] [CharZero K]
    {kA : Subfield K} {kB : Subfield L} (hkA : (kA : Set K) ⊆ A) (hkB : (kB : Set L) ⊆ B)
    {kE' : ElemSub kA} {kF' : ElemSub kB}
    {ek' : elemSubToSubfield kE' ≃+* elemSubToSubfield kF'} {E₀ : Subfield K}
    (st : ResState A B kA kB kE' kF' ek' E₀) (t : elemSubToSubfield kE')
    (ht_int : ¬ IsIntegral st.C t.1) :
    ∃ (st' : ResState A B kA kB kE' kF' ek' E₀) (hEE' : st.E ≤ st'.E),
      st.F ≤ st'.F ∧ st.C ≤ st'.C ∧ t.1 ∈ st'.C ∧
      ∀ x : st.E, (st'.f ⟨x.1, hEE' x.2⟩ : L) = (st.f x : L) := by
  classical
  have _ : Countable st.E := st.cnt
  let tK : K := t.1.1; let tL : L := (ek' t).1.1
  let C' : Subfield kA := (IntermediateField.adjoin st.C ({t.1} : Set kA)).toSubfield
  have hCC' : st.C ≤ C' := fun c hc ↦
    IntermediateField.algebraMap_mem (IntermediateField.adjoin st.C {t.1}) (⟨c, hc⟩ : st.C)
  have htC' : t.1 ∈ C' := IntermediateField.subset_adjoin st.C {t.1} (Set.mem_singleton t.1)
  have hC'_le : C' ≤ elemSubToSubfield kE' := adjoin_subfield_le st.hCk t.2
  let A₀ : ValuationSubring st.E := A.comap st.E.subtype
  let B₀ : ValuationSubring st.F := B.comap st.F.subtype
  have htrK := res_trans_K hkA st t ht_int
  have htrL := res_trans_L hkA hkB st t ht_int
  obtain ⟨g₀, hg₀_E, hg₀_t, hg₀_val⟩ := exists_ringEquiv_adjoin_of_residue_transcendental
    (rfl : A.comap st.E.subtype = A₀) (rfl : B.comap st.F.subtype = B₀) st.f st.val (hkA t.1.2)
    htrK (hkB (ek' t).1.2) htrL
  let E_t : Subfield K := (IntermediateField.adjoin st.E ({tK} : Set K)).toSubfield
  obtain ⟨E_h, F_h, g_h, hEt_Eh, hFt_Fh, hEh_alg, _, hg_h_ext, hg_h_comap, hH_Eh, hEh_val,
    hEh_res⟩ := exists_henselization_iso g₀ (by ext z; exact (hg₀_val z).symm)
  have hEE' : st.E ≤ E_h := fun x hx ↦
    hEt_Eh (IntermediateField.algebraMap_mem (IntermediateField.adjoin st.E {tK}) (⟨x, hx⟩ : st.E))
  have hFF' : st.F ≤ F_h := fun y hy ↦
    hFt_Fh (IntermediateField.algebraMap_mem (IntermediateField.adjoin st.F {tL}) (⟨y, hy⟩ : st.F))
  have hgh_E : ∀ x : st.E, (g_h ⟨x.1, hEE' x.2⟩ : L) = (st.f x : L) := fun x ↦
    (hg_h_ext ⟨x.1, IntermediateField.algebraMap_mem (IntermediateField.adjoin st.E {tK}) x⟩).trans
      (hg₀_E x)
  have htK_Eh : tK ∈ E_h :=
    hEt_Eh (IntermediateField.subset_adjoin st.E {tK} (Set.mem_singleton tK))
  have hgh_t : (g_h ⟨tK, htK_Eh⟩ : L) = tL :=
    (hg_h_ext ⟨tK, IntermediateField.subset_adjoin st.E {tK} (Set.mem_singleton tK)⟩).trans hg₀_t
  have hC'_E' : ∀ c : C', (c.1 : K) ∈ E_h := fun c ↦
    adjoin_subfield_le (M := E_h.comap kA.subtype) (fun a ha ↦ hEE' (st.hCE ⟨a, ha⟩)) htK_Eh c.2
  have hC'_f' : ∀ c : C', (g_h ⟨c.1.1, hC'_E' c⟩ : L) = (ek' ⟨c.1, hC'_le c.2⟩).1.1 := fun c ↦
    extend_eq_on_coeff_adjoin ek' g_h st.hCk (fun a ↦ hEE' (st.hCE a)) htK_Eh
      (fun a ↦ (hgh_E ⟨a.1.1, st.hCE a⟩).trans (st.hfe a)) hgh_t c.2 (hC'_E' c) (hC'_le c.2)
  have _ : Countable E_t := countable_adjoin_singleton st.E tK
  have _ : Countable (relAlgClosure K E_t) := countable_relAlgClosure E_t
  have hEh_cnt : Countable E_h := Function.Injective.countable
    (f := fun x : E_h ↦ (⟨x.1, hEh_alg x.2⟩ : relAlgClosure K E_t))
    fun _ _ h ↦ Subtype.ext (congrArg (fun u : relAlgClosure K E_t ↦ (u : K)) h)
  refine ⟨{
    E := E_h, F := F_h, f := g_h, C := C', cnt := hEh_cnt, val := hg_h_comap, hens := hH_Eh
    hCk := hC'_le, hCE := hC'_E', hfe := hC'_f'
    sameVal := fun z ↦ by
      obtain ⟨z₀, hz₀⟩ := hEh_val z
      obtain ⟨c, hc⟩ := exists_valuation_eq_of_residue_transcendental
        (rfl : A.comap st.E.subtype = A₀) (hkA t.1.2) htrK z₀.2
      obtain ⟨x₀, hx₀⟩ := st.sameVal c; exact ⟨x₀, (hz₀.trans hc).trans hx₀⟩
    hres := fun z hzA ↦ by
      obtain ⟨z₀, hz₀A, hz₀_lt⟩ := hEh_res z hzA
      obtain ⟨c, hc⟩ := res_trans_adjoin_res hkA st.hres ht_int htrK z₀ hz₀A; refine ⟨c, ?_⟩
      rw [show (z : K) - c.1.1 = ((z : K) - z₀.1) + (z₀.1 - c.1.1) by ring]
      exact (A.valuation.map_add _ _).trans_lt (max_lt hz₀_lt hc) },
    hEE', hFF', hCC', htC', hgh_E⟩

/-- Residue-enlargement step: extend a `PartialIso` state `t` to absorb any
countable elementary subfield `kE' ≥ t.kE` of the coefficient field `kA`. -/
theorem exists_partialIso_extend_res
    {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    [HenselianLocalRing A] [HenselianLocalRing B] [CharZero K]
    (hsatB : @Language.IsLambdaSaturated Language.valuedRing L (valStructure B) (Order.succ ℵ₀))
    {kA : Subfield K} {kB : Subfield L} (hkA : (kA : Set K) ⊆ A) (hkB : (kB : Set L) ⊆ B)
    (eA : kA ≃+* ResidueField A) (eB : kB ≃+* ResidueField B)
    (t : PartialIso A B kA kB) (kE' : ElemSub kA) [Countable kE'] (hkEE' : t.kE ≤ kE') :
    ∃ t' : PartialIso A B kA kB, t.le t' ∧ kE' ≤ t'.kE := by
  classical
  have _ : Countable t.E := t.cnt
  have _ : Countable t.kE := Function.Injective.countable
    (f := fun c : t.kE ↦ (⟨c.1.1, t.hE ⟨c.1, mem_elemSubToSubfield_iff.mpr c.2⟩⟩ : t.E))
    (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun u : t.E ↦ (u : K)) h)))
  have _ : Nonempty t.kE := ⟨⟨0, mem_elemSubToSubfield_iff.mp (elemSubToSubfield t.kE).zero_mem⟩⟩
  obtain ⟨enumE, henumE⟩ := exists_surjective_nat t.kE
  let I := ULift.{v} ℕ; let r₀ : I → t.kE := fun i ↦ enumE i.down
  let r : I → kE' := fun i ↦ ⟨(r₀ i).1, hkEE' (r₀ i).2⟩
  let s : I → kB := fun i ↦ (t.ek ⟨(r₀ i).1, mem_elemSubToSubfield_iff.mpr (r₀ i).2⟩).1
  obtain ⟨kF', ek', hek'⟩ := exists_elemEmbed_of_REq hsatB eA eB kE' r s
    (ringTupleElemEquiv_of_elemSub_equiv t.kE t.kF t.ek r₀)
  have hkFF' : t.kF ≤ kF' := fun d hd ↦ by
    let c := t.ek.symm ⟨d, mem_elemSubToSubfield_iff.mpr hd⟩
    obtain ⟨n, hn⟩ := henumE ⟨c.1, mem_elemSubToSubfield_iff.mp c.2⟩
    have h2 : (r (ULift.up n)).1 = c.1 := congrArg Subtype.val hn
    have h3 : s (ULift.up n) = d := by
      change (t.ek ⟨(enumE n).1, _⟩).1 = d
      rw [show (⟨(enumE n).1, _⟩ : elemSubToSubfield t.kE) = c from Subtype.ext h2]
      exact congrArg (fun u : elemSubToSubfield t.kF ↦ (u : kB))
        (t.ek.apply_symm_apply ⟨d, mem_elemSubToSubfield_iff.mpr hd⟩)
    rw [← h3, ← hek' (ULift.up n)]; exact mem_elemSubToSubfield_iff.mp (ek' _).2
  have hek'_ext : ∀ c : elemSubToSubfield t.kE,
      (ek' ⟨c.1, mem_elemSubToSubfield_iff.mpr (hkEE' (mem_elemSubToSubfield_iff.mp c.2))⟩ : kB) =
        (t.ek c : kB) := fun c ↦ by
    obtain ⟨n, hn⟩ := henumE ⟨c.1, mem_elemSubToSubfield_iff.mp c.2⟩
    have h2 : (r (ULift.up n)).1 = c.1 := congrArg Subtype.val hn
    have h3 : s (ULift.up n) = (t.ek c).1 := by dsimp only [s, r₀]; congr 2; exact Subtype.ext h2
    exact (congrArg (fun u : elemSubToSubfield kE' ↦ (ek' u : kB)) (Subtype.ext h2)).symm.trans
      ((hek' (ULift.up n)).trans h3)
  have _ : Countable (elemSubToSubfield kE') := Function.Injective.countable
    (f := fun c : elemSubToSubfield kE' ↦ (⟨c.1, mem_elemSubToSubfield_iff.mp c.2⟩ : kE'))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun u : kE' ↦ (u : kA)) h))
  obtain ⟨u, hu⟩ := exists_surjective_nat (elemSubToSubfield kE')
  let st₀ : ResState A B kA kB kE' kF' ek' t.E :=
    { E := t.E, F := t.F, f := t.f, C := elemSubToSubfield t.kE, cnt := t.cnt, val := t.val
      hens := t.hens, sameVal := fun z ↦ ⟨z, rfl⟩
      hCk := fun c hc ↦ mem_elemSubToSubfield_iff.mpr (hkEE' (mem_elemSubToSubfield_iff.mp hc))
      hCE := t.hE, hfe := fun c ↦ (t.hfe c).trans (congrArg Subtype.val (hek'_ext c).symm)
      hres := t.hres }
  have hstep1 : ∀ (st : ResState A B kA kB kE' kF' ek' t.E) (x : elemSubToSubfield kE'),
      ∃ (st' : ResState A B kA kB kE' kF' ek' t.E) (hEE' : st.E ≤ st'.E),
        st.F ≤ st'.F ∧ st.C ≤ st'.C ∧ x.1 ∈ st'.C ∧
        ∀ y : st.E, (st'.f ⟨y.1, hEE' y.2⟩ : L) = (st.f y : L) := fun st x ↦
    if hi : IsIntegral st.C x.1 then exists_resState_extend_alg hkA st x hi
    else res_step_trans hkA hkB st x hi
  let seq : ℕ → ResState A B kA kB kE' kF' ek' t.E :=
    Nat.rec st₀ fun n st ↦ Classical.choose (hstep1 st (u n))
  have hseq := fun n ↦ Classical.choose_spec (hstep1 (seq n) (u n))
  have hEm : Monotone fun n ↦ (seq n).E := monotone_nat_of_le_succ fun n ↦ (hseq n).choose
  have hFm : Monotone fun n ↦ (seq n).F := monotone_nat_of_le_succ fun n ↦ (hseq n).choose_spec.1
  let E' : Subfield K := ⨆ n, (seq n).E; let F' : Subfield L := ⨆ n, (seq n).F
  let f' : E' ≃+* F' := subfieldRingEquivISupNat (fun n ↦ (seq n).E) (fun n ↦ (seq n).F)
    hEm hFm (fun n ↦ (seq n).f) (fun n x ↦ (hseq n).choose_spec.2.2.2 x)
  have hE'_kE' : ∀ c : elemSubToSubfield kE', (c.1 : K) ∈ E' := fun c ↦ by
    obtain ⟨n, hn⟩ := hu c
    exact (Subfield.mem_iSup_of_directed hEm.directed_le).mpr
      ⟨n + 1, (seq (n + 1)).hCE ⟨c.1, hn ▸ (hseq n).choose_spec.2.2.1⟩⟩
  have hF'_kF' : ∀ d : elemSubToSubfield kF', (d.1 : L) ∈ F' := fun d ↦ by
    let c := ek'.symm d; obtain ⟨n, hn⟩ := hu c
    have hcC : c.1 ∈ (seq (n + 1)).C := hn ▸ (hseq n).choose_spec.2.2.1
    have hd_eq : (d.1 : L) = ((seq (n + 1)).f ⟨c.1.1, (seq (n + 1)).hCE ⟨c.1, hcC⟩⟩ : L) := by
      rw [(seq (n + 1)).hfe ⟨c.1, hcC⟩]
      exact congrArg (fun z : elemSubToSubfield kF' ↦ (z.1 : L)) (ek'.apply_symm_apply d).symm
    rw [hd_eq]; exact (Subfield.mem_iSup_of_directed hFm.directed_le).mpr
      ⟨n + 1, ((seq (n + 1)).f _).2⟩
  let t' : PartialIso A B kA kB :=
    { E := E', F := F', f := f'
      cnt := countable_iSup_nat (fun n ↦ (seq n).E) hEm (fun n ↦ (seq n).cnt)
      val := by
        ext z; obtain ⟨n, hn⟩ := (Subfield.mem_iSup_of_directed hEm.directed_le).mp z.2
        change (f' ⟨z.1, (Subfield.mem_iSup_of_directed hEm.directed_le).mpr ⟨n, hn⟩⟩ : L) ∈ B ↔
          (z : K) ∈ A
        dsimp only [f']
        rw [subfieldRingEquivISupNat_apply (fun m ↦ (seq m).E) (fun m ↦ (seq m).F) hEm hFm
          (fun m ↦ (seq m).f) (fun m x ↦ (hseq m).choose_spec.2.2.2 x) n ⟨z.1, hn⟩]
        exact SetLike.ext_iff.mp (seq n).val ⟨z.1, hn⟩
      hens := henselianLocalRing_iSup_nat hEm (fun n ↦ (seq n).hens)
      div := isDivisibleValueGroup_of_exists_val_eq (le_iSup (fun n ↦ (seq n).E) 0) t.div fun z ↦ by
        obtain ⟨n, hn⟩ := (Subfield.mem_iSup_of_directed hEm.directed_le).mp z.2
        exact (seq n).sameVal ⟨z.1, hn⟩
      kE := kE', kF := kF', hE := hE'_kE', hF := hF'_kF', ek := ek'
      hfe := fun c ↦ by
        obtain ⟨n, hn⟩ := hu c; have hcC : c.1 ∈ (seq (n + 1)).C := hn ▸ (hseq n).choose_spec.2.2.1
        dsimp only [f']
        exact (subfieldRingEquivISupNat_apply (fun m ↦ (seq m).E) (fun m ↦ (seq m).F) hEm hFm
          (fun m ↦ (seq m).f) (fun m x ↦ (hseq m).choose_spec.2.2.2 x) (n + 1)
          ⟨c.1.1, (seq (n + 1)).hCE ⟨c.1, hcC⟩⟩).trans ((seq (n + 1)).hfe ⟨c.1, hcC⟩)
      hres := fun z hzA ↦ by
        obtain ⟨n, hn⟩ := (Subfield.mem_iSup_of_directed hEm.directed_le).mp z.2
        obtain ⟨c, hc⟩ := (seq n).hres ⟨z.1, hn⟩ hzA; exact ⟨⟨c.1, (seq n).hCk c.2⟩, hc⟩ }
  exact ⟨t', PartialIso.le_iff.mpr ⟨le_iSup (fun n ↦ (seq n).E) 0, le_iSup (fun n ↦ (seq n).F) 0,
    hkEE', hkFF', fun x ↦ subfieldRingEquivISupNat_apply (fun m ↦ (seq m).E) (fun m ↦ (seq m).F)
      hEm hFm (fun m ↦ (seq m).f) (fun m y ↦ (hseq m).choose_spec.2.2.2 y) 0 x⟩, le_rfl⟩

end ResidueTransStep

end PaperLib.FirstOrder.ValuedField
