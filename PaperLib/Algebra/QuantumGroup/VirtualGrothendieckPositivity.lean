/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.VirtualGrothendieckRing

import Mathlib.Tactic.Ring

/-!
# Dominant-Monomial Separation, Canonical Bases, and Positivity in Virtual Grothendieck Rings

This module develops structure, uniqueness, canonical-basis, and positivity theorems for the
quantum virtual Grothendieck ring `QuantizedCartan.frakKq` inside `QuantizedCartan.QuantumX`:

1. **Screening commutation pairings and relations**: exact alternating pairings against screening
   exponents (`negUcalNForm_single_scrBExp_general`, `negUcalNForm_scrBExp_scrBExp`) and
   `q`-commutation relations for screening generators (`monomial_mul_screeningGen_of_off`,
   `screeningGen_mul_screeningGen_of_two_lt`, `screeningGen_mul_screeningGen_step_two`).
2. **PBW span, dominant-monomial separation, and `F_q` uniqueness**: `i`-dominance (`IsIDominant`),
   ordered screening products (`pbwLeadExp`, `pbwProd`), Nakajima-maximal dominance in `frakKiq`
   and `frakKq`, dominant-monomial separation (`eq_of_mem_frakKq_of_dominant_coeff_eq`), and
   `IsFqBasisElem` uniqueness, automatic bar-invariance, and support bounds.
3. **Kazhdan--Lusztig canonical basis uniqueness**: strictly negative Laurent polynomials
   (`IsStrictlyNegLaurent`) and uniqueness/structure of `IsCanonicalBasisElem`.
4. **Quantum positivity, specialization, and real elements**: bar-invariance of
   `IsQuantumPositive`, positivity of screening products, nonnegativity/faithfulness of
   `evalOneXHom`, and `IsRealQuantumElem`.

All proofs use standard Lean axioms.

## References

* David Hernandez, *Algebraic approach to `q,t`-characters*, Advances in Mathematics **187**
  (2003), no. 1, 1–52, DOI `10.1016/j.aim.2003.07.016`.
* Hiraku Nakajima, *Quiver varieties and `t`-analogs of `q`-characters of quantum affine
  algebras*, Annals of Mathematics **160** (2004), no. 3, 1057–1097,
  DOI `10.4007/annals.2004.160.1057`.
* Il-Seung Jang, Kyu-Hwan Lee, and Se-jin Oh, *Quantization of virtual Grothendieck rings and
  their structure including quantum cluster algebras*, Communications in Mathematical Physics
  **405** (2024), no. 7, DOI `10.1007/s00220-024-05037-z`.
* Christian Kassel, *Quantum Groups*, Graduate Texts in Mathematics **155**, Springer-Verlag,
  New York, 1995, DOI `10.1007/978-1-4612-0783-2`, ISBN `0-387-94370-6`.
* James E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Graduate Texts in
  Mathematics **9**, Springer-Verlag, New York-Berlin, 1972,
  DOI `10.1007/978-1-4612-6398-2`.
-/

public section

namespace PaperLib.QuantizedCartan

open _root_.QuantizedCartan QuantumTorus QuantumTorus.LatticeTorus LaurentPolynomial MulOpposite

/-! ### 1. Exact Screening Commutation Pairings and Screening-Generator Relations -/

section ScreeningRelations

variable {I : Type*}

private theorem laurentTUnit_zpow_val (k : ℤ) :
    ((LatticeTorus.laurentTUnit ^ k : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      LaurentPolynomial.T k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ _ ih =>
    rw [zpow_add, zpow_one, Units.val_mul, ih,
      show (laurentTUnit : LaurentPolynomial ℤ) = T 1 by rfl, ← T_add]
  | pred _ ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, ih,
      show ((laurentTUnit⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T (-1) by rfl,
      ← T_add]

private theorem monomial_comm_qX [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (u v : hDynkin0 I ε →₀ ℤ) :
    (LatticeTorus.monomial u : QuantumX A ε) * (LatticeTorus.monomial v : QuantumX A ε) =
      (LaurentPolynomial.T (-2 * negUcalNForm A ε u v) : LaurentPolynomial ℤ) •
        ((LatticeTorus.monomial v : QuantumX A ε) * (LatticeTorus.monomial u : QuantumX A ε)) := by
  rw [monomial_comm (isAlternatingForm_negUcalNForm A ε) u v, laurentTUnit_zpow_val]

private theorem tusfb_recurrence [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (j i : I) (m : ℤ) :
    tusfb A j i (m + 1) + tusfb A j i (m - 1) +
      ∑ k ∈ Finset.univ.filter (fun k : I ↦ k ≠ i ∧ A.cartan k i < 0),
        A.cartan k i * tusfb A j k m =
      if m = 0 ∧ j = i then (A.symmetrizer j : ℤ) else 0 := by
  have hsum_off : (∑ k ∈ Finset.univ.filter (fun k : I ↦ k ≠ i ∧ A.cartan k i < 0),
        A.cartan k i * tusfb A j k m) = ∑ k : I, tusfb A j k m * offDiagCartan A k i := by
    have h0 : ∑ k ∈ Finset.univ.filter (fun k : I ↦ ¬(k ≠ i ∧ A.cartan k i < 0)),
        tusfb A j k m * offDiagCartan A k i = 0 := Finset.sum_eq_zero fun k hk ↦ by
      by_cases hki : k = i
      · subst hki; simp
      · rw [offDiagCartan_of_ne A hki, le_antisymm (A.offDiag_nonpos k i hki)
          (not_lt.mp fun hlt ↦ (Finset.mem_filter.mp hk).2 ⟨hki, hlt⟩), mul_zero]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : I ↦ k ≠ i ∧ A.cartan k i < 0)
      (fun k ↦ tusfb A j k m * offDiagCartan A k i), h0, add_zero]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [offDiagCartan_of_ne A (Finset.mem_filter.mp hk).2.1, mul_comm]
  rw [hsum_off]
  by_cases hm0 : m < 0
  · rw [tusfb_zero_of_le_zero A j i (by omega), tusfb_zero_of_le_zero A j i (by omega),
      Finset.sum_eq_zero (fun k _ ↦ by rw [tusfb_zero_of_le_zero A j k (by omega), zero_mul]),
      add_zero, add_zero, ite_eq_right (fun h ↦ by omega)]
  · by_cases hmz : m = 0
    · subst hmz; rw [show (0 : ℤ) + 1 = 1 by ring, show (0 : ℤ) - 1 = -1 by ring, tusfb_one,
        tusfb_zero_of_le_zero A j i (by omega),
        Finset.sum_eq_zero (fun k _ ↦ by rw [tusfb_zero_of_le_zero A j k le_rfl, zero_mul])]
      by_cases hji : j = i <;> simp [hji]
    · rw [ite_eq_right (fun h ↦ hmz h.1)]
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = (n : ℤ) + 1 := ⟨(m - 1).toNat, by omega⟩
      have h2 : tusfb A j i (((n : ℤ) + 1) - 1) = (A.symmetrizer j : ℤ) * cInvMatrix A n j i := by
        by_cases hn0 : n = 0
        · subst hn0; simp
        · rw [tusfb_pos A j i (by omega), show (((n : ℤ) + 1) - 1).toNat = n by omega]
      have h3 : (∑ k : I, tusfb A j k ((n : ℤ) + 1) * offDiagCartan A k i) =
          (A.symmetrizer j : ℤ) * (cInvMatrix A (n + 1) * offDiagCartan A) j i := by
        rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [tusfb_pos A j k (by omega), show ((n : ℤ) + 1).toNat = n + 1 by omega]; ring
      rw [tusfb_pos A j i (by omega), show (((n : ℤ) + 1) + 1).toNat = n + 2 by omega, h2, h3,
        cInvMatrix_succ_succ, offDiagCartan_commute_cInvMatrix]
      simp only [Matrix.sub_apply, Matrix.neg_apply]; ring

/-- Exact alternating pairing between any unit basis vector `Finsupp.single x 1` and any
screening exponent `scrBExp A ε hε i p hp`. -/
theorem negUcalNForm_single_scrBExp_general [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (x : hDynkin0 I ε) (i : I) (p : ℤ) (hp : ((p + 1 : ℤ) : ZMod 2) = ε i) :
    negUcalNForm A ε (Finsupp.single x 1) (scrBExp A ε hε i p hp) =
      if x.1 = (i, p - 1) then 2 * (A.symmetrizer i : ℤ)
      else if x.1 = (i, p + 1) then -2 * (A.symmetrizer i : ℤ)
      else 0 := by
  classical
  set j := x.1.1; set s := x.1.2; set u := s - p
  set F := Finset.univ.filter (fun k : I ↦ k ≠ i ∧ A.cartan k i < 0)
  rw [scrBExp_def, map_add, map_add, map_sum, negUcalNForm_single, hDynkin0.mk_fst,
    negUcalNForm_single, hDynkin0.mk_fst, Finset.sum_congr rfl fun k hk ↦ by
      rw [dite_eq_left (Finset.mem_filter.mp hk).2, negUcalNForm_single, hDynkin0.mk_fst]]
  simp only [one_mul]
  let E : ℤ → ℤ := fun m ↦
    tusfb A j i (m + 1) + tusfb A j i (m - 1) + ∑ k ∈ F, A.cartan k i * tusfb A j k m
  have hmain : -ucalN A j s i (p - 1) + -ucalN A j s i (p + 1) +
      ∑ k ∈ F, -(A.cartan k i * ucalN A j s k p) =
      -(E (u - 1) - E (u + 1) + E (-u + 1) - E (-u - 1)) := by
    have hsum_E : (∑ k ∈ F, -(A.cartan k i * ucalN A j s k p)) =
        -((∑ k ∈ F, A.cartan k i * tusfb A j k (u - 1)) -
          (∑ k ∈ F, A.cartan k i * tusfb A j k (u + 1)) +
          (∑ k ∈ F, A.cartan k i * tusfb A j k (-u + 1)) -
          (∑ k ∈ F, A.cartan k i * tusfb A j k (-u - 1))) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ucalN_def, show s - p - 1 = u - 1 by omega, show p - s - 1 = -u - 1 by omega,
        show s - p + 1 = u + 1 by omega, show p - s + 1 = -u + 1 by omega]; ring
    rw [hsum_E]; dsimp only [E]
    rw [ucalN_def, ucalN_def, show s - (p - 1) - 1 = u by omega,
      show p - 1 - s - 1 = -u - 2 by omega, show s - (p - 1) + 1 = u + 2 by omega,
      show p - 1 - s + 1 = -u by omega, show s - (p + 1) - 1 = u - 2 by omega,
      show p + 1 - s - 1 = -u by omega, show s - (p + 1) + 1 = u by omega,
      show p + 1 - s + 1 = -u + 2 by omega, show u - 1 + 1 = u by omega,
      show u - 1 - 1 = u - 2 by omega, show u + 1 + 1 = u + 2 by omega,
      show u + 1 - 1 = u by omega, show -u + 1 + 1 = -u + 2 by omega,
      show -u + 1 - 1 = -u by omega, show -u - 1 + 1 = -u by omega,
      show -u - 1 - 1 = -u - 2 by omega]; ring
  rw [hmain]; dsimp only [E]
  rw [tusfb_recurrence A j i, tusfb_recurrence A j i, tusfb_recurrence A j i,
    tusfb_recurrence A j i]
  by_cases hji : j = i
  · subst hji
    have hx1 : x.1 = (j, p - 1) ↔ u = -1 := by
      dsimp only [u, s, j]; simp only [Prod.ext_iff, true_and]; omega
    have hx2 : x.1 = (j, p + 1) ↔ u = 1 := by
      dsimp only [u, s, j]; simp only [Prod.ext_iff, true_and]; omega
    simp only [hx1, hx2]; split_ifs <;> simp_all <;> omega
  · rw [ite_eq_right (fun h ↦ hji (congrArg Prod.fst h)),
      ite_eq_right (fun h ↦ hji (congrArg Prod.fst h))]; simp [hji]

/-- Exact alternating pairing between two screening exponents at the same vertex `i`. -/
theorem negUcalNForm_scrBExp_scrBExp [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) (p s : ℤ) (hp : ((p + 1 : ℤ) : ZMod 2) = ε i)
    (hs : ((s + 1 : ℤ) : ZMod 2) = ε i) :
    negUcalNForm A ε (scrBExp A ε hε i p hp) (scrBExp A ε hε i s hs) =
      if s = p + 2 then 2 * (A.symmetrizer i : ℤ)
      else if p = s + 2 then -2 * (A.symmetrizer i : ℤ)
      else 0 := by
  classical
  rw [scrBExp_def A ε hε i p hp]
  simp only [map_add, LinearMap.add_apply, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  rw [Finset.sum_eq_zero fun j hj ↦ ?_, add_zero, negUcalNForm_single_scrBExp_general,
    negUcalNForm_single_scrBExp_general]
  · simp only [hDynkin0.mk_fst]; split_ifs <;> simp_all <;> omega
  · have hjf := (Finset.mem_filter.mp hj).2
    rw [dite_eq_left hjf, show ∀ (y : hDynkin0 I ε) (k : ℤ), Finsupp.single y k =
        k • Finsupp.single y 1 from fun y k ↦ by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
      map_smul, LinearMap.smul_apply, negUcalNForm_single_scrBExp_general, hDynkin0.mk_fst,
      ite_eq_right (fun h ↦ hjf.1 (congrArg Prod.fst h)),
      ite_eq_right (fun h ↦ hjf.1 (congrArg Prod.fst h)), smul_zero]

private theorem negUcalNForm_off_scrBExp [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    {u : hDynkin0 I ε →₀ ℤ} {i : I} (hu : ∀ x ∈ u.support, x.1.1 ≠ i)
    (p : ℤ) (hp : ((p + 1 : ℤ) : ZMod 2) = ε i) :
    negUcalNForm A ε u (scrBExp A ε hε i p hp) = 0 := by
  rw [← Finsupp.sum_single u, Finsupp.sum, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [show Finsupp.single x (u x) = u x • Finsupp.single x 1 by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one],
    map_smul, LinearMap.smul_apply, negUcalNForm_single_scrBExp_general,
    ite_eq_right (fun h ↦ hu x hx (congrArg Prod.fst h)),
    ite_eq_right (fun h ↦ hu x hx (congrArg Prod.fst h)), smul_zero]

/-- A monomial supported away from vertex `i` `q`-commutes with `screeningGen A ε hε i p hp`. -/
theorem monomial_mul_screeningGen_of_off [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    {u : hDynkin0 I ε →₀ ℤ} {i : I} (hu : ∀ x ∈ u.support, x.1.1 ≠ i)
    (p : ℤ) (hp : (p : ZMod 2) = ε i) :
    (LatticeTorus.monomial u : QuantumX A ε) * screeningGen A ε hε i p hp =
      (LaurentPolynomial.T (-2 * negUcalNForm A ε u (Finsupp.single (hDynkin0.mk i p hp) 1)) :
        LaurentPolynomial ℤ) • (screeningGen A ε hε i p hp * LatticeTorus.monomial u) := by
  set hp' : ((p + 1 + 1 : ℤ) : ZMod 2) = ε i :=
    (show p + 1 + 1 = p + 2 by omega) ▸ (hDynkin0_add_two_iff ε i p).mpr hp
  set b := scrBExp A ε hε i (p + 1) hp'; set e1 := Finsupp.single (hDynkin0.mk i p hp) (1 : ℤ)
  have hcomm_b : (monomial u : QuantumX A ε) * monomial (-b) = monomial (-b) * monomial u := by
    rw [monomial_comm_qX A ε u (-b), map_neg, negUcalNForm_off_scrBExp A ε hε hu,
      neg_zero, mul_zero, T_zero, one_smul]
  rw [screeningGen_def, mul_add, mul_one, mul_add, add_mul, smul_add, tX_def, barInvMonomial_def]
  refine congrArg₂ (· + ·) (monomial_comm_qX A ε u e1) ?_
  simp only [mul_smul_comm, smul_mul_assoc]
  rw [smul_comm (T (-2 * negUcalNForm A ε u e1) : LaurentPolynomial ℤ),
    smul_comm (T (-2 * negUcalNForm A ε u e1) : LaurentPolynomial ℤ)]
  congr 2
  rw [← mul_assoc, monomial_comm_qX A ε u e1, smul_mul_assoc, mul_assoc, hcomm_b, ← mul_assoc]

private theorem monomial_single_comm_single [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (i : I) {p s : ℤ}
    (hp : (p : ZMod 2) = ε i) (hs : (s : ZMod 2) = ε i) :
    (LatticeTorus.monomial (Finsupp.single (hDynkin0.mk i s hs) 1) : QuantumX A ε) *
      LatticeTorus.monomial (Finsupp.single (hDynkin0.mk i p hp) 1) =
    (LaurentPolynomial.T (2 * ucalN A i s i p) : LaurentPolynomial ℤ) •
      (LatticeTorus.monomial (Finsupp.single (hDynkin0.mk i p hp) 1) *
        LatticeTorus.monomial (Finsupp.single (hDynkin0.mk i s hs) 1)) := by
  rw [monomial_comm_qX, show negUcalNForm A ε (Finsupp.single (hDynkin0.mk i s hs) 1)
    (Finsupp.single (hDynkin0.mk i p hp) 1) = -ucalN A i s i p by
      rw [negUcalNForm_single, hDynkin0.mk_fst, hDynkin0.mk_fst]; ring,
    show -2 * -ucalN A i s i p = 2 * ucalN A i s i p by ring]

private theorem monomial_single_comm_negScrBExp_zero [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε) (i : I)
    {p s : ℤ} (hs : (s : ZMod 2) = ε i) (hp' : ((p + 1 + 1 : ℤ) : ZMod 2) = ε i)
    (h1 : s ≠ p) (h2 : s ≠ p + 2) :
    (LatticeTorus.monomial (Finsupp.single (hDynkin0.mk i s hs) 1) : QuantumX A ε) *
      LatticeTorus.monomial (-scrBExp A ε hε i (p + 1) hp') =
    LatticeTorus.monomial (-scrBExp A ε hε i (p + 1) hp') *
      LatticeTorus.monomial (Finsupp.single (hDynkin0.mk i s hs) 1) := by
  rw [monomial_comm_qX, map_neg, negUcalNForm_single_scrBExp_general, hDynkin0.mk_fst,
    ite_eq_right (fun h ↦ h1 (by have := congrArg Prod.snd h; omega)),
    ite_eq_right (fun h ↦ h2 (by have := congrArg Prod.snd h; omega)),
    neg_zero, mul_zero, LaurentPolynomial.T_zero, one_smul]

/-- Screening generators at vertex `i` with `p + 2 < s` `q`-commute. -/
theorem screeningGen_mul_screeningGen_of_two_lt [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) {p s : ℤ} (hp : (p : ZMod 2) = ε i) (hs : (s : ZMod 2) = ε i) (hlt : p + 2 < s) :
    screeningGen A ε hε i s hs * screeningGen A ε hε i p hp =
      (LaurentPolynomial.T (2 * ucalN A i s i p) : LaurentPolynomial ℤ) •
        (screeningGen A ε hε i p hp * screeningGen A ε hε i s hs) := by
  set hp' : ((p + 1 + 1 : ℤ) : ZMod 2) = ε i :=
    (show p + 1 + 1 = p + 2 by omega) ▸ (hDynkin0_add_two_iff ε i p).mpr hp
  set hs' : ((s + 1 + 1 : ℤ) : ZMod 2) = ε i :=
    (show s + 1 + 1 = s + 2 by omega) ▸ (hDynkin0_add_two_iff ε i s).mpr hs
  set bp := scrBExp A ε hε i (p + 1) hp'; set bs := scrBExp A ε hε i (s + 1) hs'
  set ep := Finsupp.single (hDynkin0.mk i p hp) (1 : ℤ)
  set es := Finsupp.single (hDynkin0.mk i s hs) (1 : ℤ)
  set c : ℤ := 2 * ucalN A i s i p
  let M : (hDynkin0 I ε →₀ ℤ) → QuantumX A ε := LatticeTorus.monomial
  have hxs_xp : M es * M ep = (T c : LaurentPolynomial ℤ) • (M ep * M es) :=
    monomial_single_comm_single A ε i hp hs
  have hxs_bp : M es * M (-bp) = M (-bp) * M es :=
    monomial_single_comm_negScrBExp_zero A ε hε i hs hp' (by omega) (by omega)
  have hxp_bs : M (-bs) * M ep = M ep * M (-bs) :=
    (monomial_single_comm_negScrBExp_zero A ε hε i hp hs' (by omega) (by omega)).symm
  have hbs_bp : M (-bs) * M (-bp) = M (-bp) * M (-bs) := by
    rw [monomial_comm_qX A ε (-bs) (-bp), show negUcalNForm A ε (-bs) (-bp) =
      negUcalNForm A ε bs bp by simp]; dsimp only [bs, bp]
    rw [negUcalNForm_scrBExp_scrBExp, ite_eq_right (by omega : p + 1 ≠ s + 1 + 2),
      ite_eq_right (by omega : s + 1 ≠ p + 1 + 2), mul_zero, T_zero, one_smul]
  have ht2 : M es * M (-bs) * M ep = (T c : LaurentPolynomial ℤ) • (M ep * (M es * M (-bs))) := by
    rw [mul_assoc, hxp_bs, ← mul_assoc, hxs_xp, smul_mul_assoc, mul_assoc]
  have ht3 : M es * (M ep * M (-bp)) = (T c : LaurentPolynomial ℤ) • (M ep * M (-bp) * M es) := by
    rw [← mul_assoc, hxs_xp, smul_mul_assoc, mul_assoc, hxs_bp, ← mul_assoc]
  have ht4 : M es * M (-bs) * (M ep * M (-bp)) =
      (T c : LaurentPolynomial ℤ) • (M ep * M (-bp) * (M es * M (-bs))) := by
    rw [mul_assoc (M es), ← mul_assoc (M (-bs)), hxp_bs, ← mul_assoc, ← mul_assoc (M es),
      mul_assoc (M es * M ep), hbs_bp, hxs_xp, smul_mul_assoc]
    simp only [mul_assoc, ← mul_assoc (M es) (M (-bp)), hxs_bp]
  rw [screeningGen_def, screeningGen_def]
  simp only [tX_def, barInvMonomial_def, mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc,
    smul_add]
  dsimp only [M] at hxs_xp ht2 ht3 ht4
  rw [hxs_xp, ht2, ht3, ht4]; simp only [smul_smul, ← T_add]; rw [add_add_add_comm]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (by congr 2; ring))
    (congrArg₂ (· + ·) (by congr 2; ring) (by congr 2; ring))

/-- Adjacent-height commutator relation for `screeningGen i (p + 2)` and `screeningGen i p`:
their `q`-commutator is a `LaurentPolynomial ℤ`-multiple of a monomial supported away from `i`. -/
theorem screeningGen_mul_screeningGen_step_two [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) (p : ℤ) (hp : (p : ZMod 2) = ε i) (hp2 : ((p + 2 : ℤ) : ZMod 2) = ε i) :
    ∃ (c_off : LaurentPolynomial ℤ) (u_off : hDynkin0 I ε →₀ ℤ),
      (∀ x ∈ u_off.support, x.1.1 ≠ i) ∧
      screeningGen A ε hε i (p + 2) hp2 * screeningGen A ε hε i p hp =
        (LaurentPolynomial.T (2 * ucalN A i (p + 2) i p) : LaurentPolynomial ℤ) •
          (screeningGen A ε hε i p hp * screeningGen A ε hε i (p + 2) hp2) +
        c_off • LatticeTorus.monomial u_off := by
  set hp' : ((p + 1 + 1 : ℤ) : ZMod 2) = ε i :=
    (show p + 1 + 1 = p + 2 by omega) ▸ (hDynkin0_add_two_iff ε i p).mpr hp
  set hp2' : ((p + 2 + 1 + 1 : ℤ) : ZMod 2) = ε i :=
    (show p + 2 + 1 + 1 = p + 2 + 2 by omega) ▸ (hDynkin0_add_two_iff ε i (p + 2)).mpr hp2
  set b0 := scrBExp A ε hε i (p + 1) hp'; set b1 := scrBExp A ε hε i (p + 2 + 1) hp2'
  set e0 := Finsupp.single (hDynkin0.mk i p hp) (1 : ℤ)
  set e1 := Finsupp.single (hDynkin0.mk i (p + 2) hp2) (1 : ℤ)
  set d : ℤ := (A.symmetrizer i : ℤ); set c : ℤ := 2 * ucalN A i (p + 2) i p
  let M : (hDynkin0 I ε →₀ ℤ) → QuantumX A ε := LatticeTorus.monomial
  have hx1_x0 : M e1 * M e0 = (T c : LaurentPolynomial ℤ) • (M e0 * M e1) :=
    monomial_single_comm_single A ε i hp hp2
  have hm_e1_b0 : M e1 * M (-b0) = (T (-4 * d) : LaurentPolynomial ℤ) • (M (-b0) * M e1) := by
    rw [monomial_comm_qX A ε e1 (-b0), map_neg]; dsimp only [e1, b0]
    rw [negUcalNForm_single_scrBExp_general, hDynkin0.mk_fst,
      ite_eq_right (fun h ↦ by have := congrArg Prod.snd h; omega),
      ite_eq_left (by simp only [Prod.ext_iff, true_and]; omega)]
    congr 2; dsimp only [d]; ring
  have hm_b1_e0 : M (-b1) * M e0 = M e0 * M (-b1) :=
    (monomial_single_comm_negScrBExp_zero A ε hε i hp hp2' (by omega) (by omega)).symm
  have hm_b1_b0 : M (-b1) * M (-b0) = (T (4 * d) : LaurentPolynomial ℤ) • (M (-b0) * M (-b1)) := by
    rw [monomial_comm_qX A ε (-b1) (-b0), show negUcalNForm A ε (-b1) (-b0) =
      negUcalNForm A ε b1 b0 by simp]; dsimp only [b1, b0]
    rw [negUcalNForm_scrBExp_scrBExp, ite_eq_right (by omega : p + 1 ≠ p + 2 + 1 + 2),
      ite_eq_left (by omega : p + 2 + 1 = p + 1 + 2)]; congr 2; dsimp only [d]; ring
  have ht2 : M e1 * M (-b1) * M e0 = (T c : LaurentPolynomial ℤ) • (M e0 * (M e1 * M (-b1))) := by
    rw [mul_assoc, hm_b1_e0, ← mul_assoc, hx1_x0, smul_mul_assoc, mul_assoc]
  have ht3 : M e1 * M (-b1) * (M e0 * M (-b0)) =
      (T c : LaurentPolynomial ℤ) • (M e0 * M (-b0) * (M e1 * M (-b1))) := by
    rw [mul_assoc (M e1), ← mul_assoc (M (-b1)), hm_b1_e0, ← mul_assoc, ← mul_assoc (M e1),
      mul_assoc (M e1 * M e0), hm_b1_b0, hx1_x0]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← T_add, mul_assoc,
      ← mul_assoc (M e1) (M (-b0)), hm_e1_b0]
    rw [show 4 * d + (c + -4 * d) = c by ring]
  have ht4 : M e1 * (M e0 * M (-b0)) =
      (T (c - 4 * d) : LaurentPolynomial ℤ) • (M e0 * M (-b0) * M e1) := by
    rw [← mul_assoc, hx1_x0, smul_mul_assoc, mul_assoc, hm_e1_b0, mul_smul_comm, smul_smul,
      ← T_add, ← mul_assoc, show c + -4 * d = c - 4 * d by ring]
  set u_off : hDynkin0 I ε →₀ ℤ := e0 + (-b0) + e1
  have hu_off_supp : ∀ x ∈ u_off.support, x.1.1 ≠ i := fun x hx hxi ↦
    Finsupp.mem_support_iff.mp hx <| by
      change e0 x + -b0 x + e1 x = 0; dsimp only [e0, e1, b0]
      rw [scrBExp_apply, show p + 1 - 1 = p by omega, show p + 1 + 1 = p + 2 by omega,
        ite_eq_right (fun h : x.1.2 = p + 1 ∧ x.1.1 ≠ i ∧ A.cartan x.1.1 i < 0 ↦ h.2.1 hxi),
        add_zero]
      simp only [Finsupp.single_apply, Subtype.ext_iff, hDynkin0.mk_fst, eq_comm]; ring
  set s0 : ℤ := (-b0).sum fun a n ↦ (A.symmetrizer a.1.1 : ℤ) * n
  set s1 : ℤ := (-b1).sum fun a n ↦ (A.symmetrizer a.1.1 : ℤ) * n
  set w0 : ℤ := -negUcalNForm A ε e0 (-b0) - negUcalNForm A ε (e0 + (-b0)) e1
  set k_off : ℤ := w0 + (-2 * d + s0)
  have hprod_off : M e0 * M (-b0) * M e1 = (T w0 : LaurentPolynomial ℤ) • M u_off := by
    dsimp only [M, u_off, w0]
    rw [LatticeTorus.monomial_mul_monomial, smul_mul_assoc, LatticeTorus.monomial_mul_monomial,
      laurentTUnit_zpow_val, laurentTUnit_zpow_val, smul_smul, ← T_add]; congr 2
  have h_off : (T (c - 4 * d + k_off) : LaurentPolynomial ℤ) • M u_off -
      (T (c + k_off) : LaurentPolynomial ℤ) • M u_off =
      (T (-2 * d + (s0 + (c - 4 * d))) : LaurentPolynomial ℤ) • (M e0 * M (-b0) * M e1) -
      (T (c + (-2 * d + s0)) : LaurentPolynomial ℤ) • (M e0 * M (-b0) * M e1) := by
    rw [hprod_off]; simp only [smul_smul, ← T_add]
    rw [show c - 4 * d + k_off = -2 * d + (s0 + (c - 4 * d)) + w0 by dsimp only [k_off]; ring,
      show c + k_off = c + (-2 * d + s0) + w0 by dsimp only [k_off]; ring]
  refine ⟨T (c - 4 * d + k_off) - T (c + k_off), u_off, hu_off_supp, ?_⟩
  rw [screeningGen_def, screeningGen_def]
  simp only [tX_def, barInvMonomial_def, mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc]
  dsimp only [M, e0, e1, b0, b1, s0, s1] at hx1_x0 ht2 ht3 ht4 h_off
  rw [hx1_x0, ht2, ht3, ht4]; simp only [smul_add, smul_smul, ← T_add, sub_smul,
    show (A.symmetrizer i : ℤ) = d from rfl]
  rw [h_off, show -2 * d + (s0 + (-2 * d + (s1 + c))) = c + (-2 * d + (s1 + (-2 * d + s0))) by ring,
    show -2 * d + (s1 + c) = c + (-2 * d + s1) by ring]; abel

end ScreeningRelations

/-! ### 2. PBW Decomposition of `frakKiq`, Dominant-Monomial Separation, and Uniqueness of `F_q` -/

section DominantSeparation

variable {I : Type*}

private theorem nakajimaLE_refl [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (u : hDynkin0 I ε →₀ ℤ) : nakajimaLE A ε hε u u :=
  (nakajimaPartialOrder_le_iff A ε hε u u).mp ((nakajimaPartialOrder A ε hε).le_refl u)

private theorem nakajimaLE_trans [Fintype I] [DecidableEq I]
    {A : TauCeti.SymmetrizableDatum I} {ε : I → ZMod 2} {hε : IsBipartiteParity A ε}
    {u v w : hDynkin0 I ε →₀ ℤ} (h1 : nakajimaLE A ε hε u v) (h2 : nakajimaLE A ε hε v w) :
    nakajimaLE A ε hε u w :=
  (nakajimaPartialOrder_le_iff A ε hε u w).mp ((nakajimaPartialOrder A ε hε).le_trans u v w
    ((nakajimaPartialOrder_le_iff A ε hε u v).mpr h1)
    ((nakajimaPartialOrder_le_iff A ε hε v w).mpr h2))

private theorem nakajimaLE_antisymm [Fintype I] [DecidableEq I]
    {A : TauCeti.SymmetrizableDatum I} {ε : I → ZMod 2} {hε : IsBipartiteParity A ε}
    {u v : hDynkin0 I ε →₀ ℤ} (h1 : nakajimaLE A ε hε u v) (h2 : nakajimaLE A ε hε v u) : u = v :=
  (nakajimaPartialOrder A ε hε).le_antisymm u v
    ((nakajimaPartialOrder_le_iff A ε hε u v).mpr h1)
    ((nakajimaPartialOrder_le_iff A ε hε v u).mpr h2)

private theorem nakajimaLE_add_eq [Fintype I] [DecidableEq I]
    {A : TauCeti.SymmetrizableDatum I} {ε : I → ZMod 2} {hε : IsBipartiteParity A ε}
    {a u₀ b v₀ : hDynkin0 I ε →₀ ℤ} (ha : nakajimaLE A ε hε a u₀) (hb : nakajimaLE A ε hε b v₀)
    (heq : a + b = u₀ + v₀) : a = u₀ ∧ b = v₀ := by
  have hba : a - u₀ = v₀ - b := by rw [sub_eq_sub_iff_add_eq_add, heq, add_comm]
  have hau : a = u₀ := nakajimaLE_antisymm ha
    ((nakajimaLE_iff A ε hε u₀ a).mpr (hba ▸ (nakajimaLE_iff A ε hε b v₀).mp hb))
  exact ⟨hau, add_left_cancel (hau ▸ heq)⟩

/-- An exponent vector `u : hDynkin0 I ε →₀ ℤ` is `i`-dominant if `0 ≤ u x` at every coordinate
`x` with `x.1.1 = i`. -/
def IsIDominant (I : Type*) (ε : I → ZMod 2) (i : I) (u : hDynkin0 I ε →₀ ℤ) : Prop :=
  ∀ x : hDynkin0 I ε, x.1.1 = i → 0 ≤ u x

/-- Characterization of `IsIDominant I ε i u`. -/
theorem isIDominant_iff (I : Type*) (ε : I → ZMod 2) (i : I) (u : hDynkin0 I ε →₀ ℤ) :
    IsIDominant I ε i u ↔ ∀ x : hDynkin0 I ε, x.1.1 = i → 0 ≤ u x := Iff.rfl

private def IsOffVertex (I : Type*) (ε : I → ZMod 2) (i : I) (u : hDynkin0 I ε →₀ ℤ) : Prop :=
  ∀ x ∈ u.support, x.1.1 ≠ i

/-- Leading exponent `∑ p ∈ L, single (i, p) 1` of an ordered product of screening generators at
vertex `i`. -/
noncomputable def pbwLeadExp (I : Type*) (ε : I → ZMod 2) (i : I)
    (L : List { p : ℤ // (p : ZMod 2) = ε i }) : hDynkin0 I ε →₀ ℤ :=
  (L.map (fun p ↦ Finsupp.single (hDynkin0.mk i p.1 p.2) 1)).sum

/-- Empty-list evaluation of `pbwLeadExp`. -/
@[simp] theorem pbwLeadExp_nil (I : Type*) (ε : I → ZMod 2) (i : I) :
    pbwLeadExp I ε i [] = 0 := by with_unfolding_all rfl

/-- Cons evaluation of `pbwLeadExp`. -/
@[simp] theorem pbwLeadExp_cons (I : Type*) (ε : I → ZMod 2) (i : I)
    (p : { p : ℤ // (p : ZMod 2) = ε i }) (L : List { p : ℤ // (p : ZMod 2) = ε i }) :
    pbwLeadExp I ε i (p :: L) =
      Finsupp.single (hDynkin0.mk i p.1 p.2) 1 + pbwLeadExp I ε i L := by with_unfolding_all rfl

/-- Ordered product `∏ p ∈ L, screeningGen A ε hε i p.1 p.2` in `QuantumX A ε`. -/
noncomputable def pbwProd [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε) (i : I)
    (L : List { p : ℤ // (p : ZMod 2) = ε i }) : QuantumX A ε :=
  (L.map (fun p ↦ screeningGen A ε hε i p.1 p.2)).prod

/-- Empty-list evaluation of `pbwProd`. -/
@[simp] theorem pbwProd_nil [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε) (i : I) :
    pbwProd A ε hε i [] = 1 := by with_unfolding_all rfl

/-- Cons evaluation of `pbwProd`. -/
@[simp] theorem pbwProd_cons [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε) (i : I)
    (p : { p : ℤ // (p : ZMod 2) = ε i }) (L : List { p : ℤ // (p : ZMod 2) = ε i }) :
    pbwProd A ε hε i (p :: L) =
      screeningGen A ε hε i p.1 p.2 * pbwProd A ε hε i L := by with_unfolding_all rfl

private noncomputable def pbwSpan [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) (P : List { p : ℤ // (p : ZMod 2) = ε i } → Prop) :
    Submodule (LaurentPolynomial ℤ) (QuantumX A ε) :=
  Submodule.span (LaurentPolynomial ℤ)
    { f : QuantumX A ε | ∃ (u : hDynkin0 I ε →₀ ℤ) (L : List { p : ℤ // (p : ZMod 2) = ε i }),
      IsOffVertex I ε i u ∧ L.Pairwise (fun a b ↦ a.1 ≤ b.1) ∧ P L ∧
      f = LatticeTorus.monomial u * pbwProd A ε hε i L }

private noncomputable def pbwSubmoduleGe [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε) (i : I)
    (b : ℤ) := pbwSpan A ε hε i (fun L ↦ ∀ x ∈ L, b ≤ x.1)

private noncomputable def pbwSubmodule [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε) (i : I) :=
  pbwSpan A ε hε i (fun _ ↦ True)

private theorem pbwSpan_mono [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) {P Q : List { p : ℤ // (p : ZMod 2) = ε i } → Prop} (h : ∀ L, P L → Q L) :
    pbwSpan A ε hε i P ≤ pbwSpan A ε hε i Q :=
  Submodule.span_mono fun _ ⟨u, L, hu, hL, hP, hf⟩ ↦ ⟨u, L, hu, hL, h L hP, hf⟩

private theorem isOffVertex_add {ε : I → ZMod 2} {i : I} {u v : hDynkin0 I ε →₀ ℤ}
    (hu : IsOffVertex I ε i u) (hv : IsOffVertex I ε i v) : IsOffVertex I ε i (u + v) :=
  fun y hy hxi ↦ Finsupp.mem_support_iff.mp hy <| by
    rw [Finsupp.add_apply, Finsupp.notMem_support_iff.mp (fun h ↦ hu y h hxi),
      Finsupp.notMem_support_iff.mp (fun h ↦ hv y h hxi), add_zero]

private theorem monomial_mul_mem_pbwSpan [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    {i : I} {u : hDynkin0 I ε →₀ ℤ} (hu : IsOffVertex I ε i u)
    {P : List { p : ℤ // (p : ZMod 2) = ε i } → Prop}
    {g : QuantumX A ε} (hg : g ∈ pbwSpan A ε hε i P) :
    (LatticeTorus.monomial u : QuantumX A ε) * g ∈ pbwSpan A ε hε i P := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨v, L, hv, hL, hP, rfl⟩
    rw [← mul_assoc, monomial_mul_monomial, laurentTUnit_zpow_val, smul_mul_assoc]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨u + v, L, isOffVertex_add hu hv, hL, hP, rfl⟩)
  | zero => simp
  | add _ _ _ _ ih1 ih2 => rw [mul_add]; exact Submodule.add_mem _ ih1 ih2
  | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih

private theorem screeningGen_mul_monomial_of_off [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    {u : hDynkin0 I ε →₀ ℤ} {i : I} (hu : IsOffVertex I ε i u) (p : ℤ) (hp : (p : ZMod 2) = ε i) :
    screeningGen A ε hε i p hp * (LatticeTorus.monomial u : QuantumX A ε) =
      (LaurentPolynomial.T (2 * negUcalNForm A ε u (Finsupp.single (hDynkin0.mk i p hp) 1)) :
        LaurentPolynomial ℤ) • (LatticeTorus.monomial u * screeningGen A ε hε i p hp) := by
  rw [monomial_mul_screeningGen_of_off A ε hε hu p hp, smul_smul, ← T_add,
    show 2 * negUcalNForm A ε u (Finsupp.single (hDynkin0.mk i p hp) 1) +
      -2 * negUcalNForm A ε u (Finsupp.single (hDynkin0.mk i p hp) 1) = 0 by ring, T_zero, one_smul]

private theorem screeningGen_mul_pbwProd_mem_pbwSubmoduleGe [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε) (i : I) :
    ∀ (L : List { p : ℤ // (p : ZMod 2) = ε i }) (b : ℤ) (p : { p : ℤ // (p : ZMod 2) = ε i }),
      b ≤ p.1 → L.Pairwise (fun x y ↦ x.1 ≤ y.1) → (∀ x ∈ L, b ≤ x.1) →
      screeningGen A ε hε i p.1 p.2 * pbwProd A ε hε i L ∈ pbwSubmoduleGe A ε hε i b := by
  intro L; induction L with
  | nil =>
    intro b p hbp _ _; rw [pbwProd_nil, mul_one]
    exact Submodule.subset_span ⟨0, [p], fun x hx ↦ by simp at hx, List.pairwise_singleton _ _,
      fun x hx ↦ (List.mem_singleton.mp hx) ▸ hbp, by simp [← LatticeTorus.one_def]⟩
  | cons q L' ih =>
    intro b p hbp hqL hqLb
    have hbq : b ≤ q.1 := hqLb q List.mem_cons_self
    have ⟨hq_le, hL'⟩ := List.pairwise_cons.mp hqL
    by_cases hpq : p.1 ≤ q.1
    · exact Submodule.subset_span ⟨0, p :: q :: L', fun x hx ↦ by simp at hx,
        List.pairwise_cons.mpr ⟨fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hpq)
          (fun hx' ↦ le_trans hpq (hq_le x hx')), hqL⟩,
        fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hbp) (hqLb x),
        by simp only [pbwProd_cons, ← LatticeTorus.one_def, one_mul]⟩
    · have hih := ih q.1 p (le_of_lt (lt_of_not_ge hpq)) hL' hq_le
      have hleft_q : ∀ g ∈ pbwSubmoduleGe A ε hε i q.1,
          screeningGen A ε hε i q.1 q.2 * g ∈ pbwSubmoduleGe A ε hε i q.1 := fun g hg ↦ by
        induction hg using Submodule.span_induction with
        | mem _ hy =>
          rcases hy with ⟨u, M, hu, hM, hMq, rfl⟩
          rw [← mul_assoc, screeningGen_mul_monomial_of_off A ε hε hu q.1 q.2, smul_mul_assoc,
            mul_assoc]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, q :: M, hu,
            List.pairwise_cons.mpr ⟨hMq, hM⟩,
            fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ le_rfl) (hMq x), rfl⟩)
        | zero => simp
        | add _ _ _ _ ih1 ih2 => rw [mul_add]; exact Submodule.add_mem _ ih1 ih2
        | smul c _ _ ihg => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ihg
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (p.1 - q.1) 2).mp
          (by rw [Int.cast_sub, p.2, q.2, sub_self]) with ⟨k, hk⟩
      have hmono : pbwSubmoduleGe A ε hε i q.1 ≤ pbwSubmoduleGe A ε hε i b :=
        pbwSpan_mono A ε hε i fun _ h x hx ↦ le_trans hbq (h x hx)
      by_cases hstep : p.1 = q.1 + 2
      · have hp2_pf : ((q.1 + 2 : ℤ) : ZMod 2) = ε i := hstep ▸ p.2
        have hscr_eq : screeningGen A ε hε i p.1 p.2 = screeningGen A ε hε i (q.1 + 2) hp2_pf := by
          rcases p with ⟨pv, hpv⟩; dsimp only at hstep; subst hstep; rfl
        obtain ⟨c_off, u_off, hu_off, hrel⟩ :=
          screeningGen_mul_screeningGen_step_two A ε hε i q.1 q.2 hp2_pf
        rw [pbwProd_cons, ← mul_assoc, hscr_eq, hrel, add_mul, smul_mul_assoc, mul_assoc,
          smul_mul_assoc]
        exact hmono (Submodule.add_mem _ (Submodule.smul_mem _ _ (hleft_q _ (by rwa [← hscr_eq])))
          (Submodule.smul_mem _ _ (monomial_mul_mem_pbwSpan A ε hε hu_off
            (Submodule.subset_span ⟨0, L', fun x hx ↦ by simp at hx, hL', hq_le,
              by rw [← LatticeTorus.one_def, one_mul]⟩))))
      · rw [pbwProd_cons, ← mul_assoc,
          screeningGen_mul_screeningGen_of_two_lt A ε hε i q.2 p.2 (by omega),
          smul_mul_assoc, mul_assoc]
        exact hmono (Submodule.smul_mem _ _ (hleft_q _ hih))

private theorem list_foldr_min_le {α : Type*} (f : α → ℤ) (p : ℤ) :
    ∀ (L : List α), ∀ y ∈ L, L.foldr (fun x acc ↦ min (f x) acc) p ≤ f y := fun L ↦ by
  induction L with
  | nil => intro _ hy; simp at hy
  | cons _ _ ih =>
    intro y hy; exact (List.mem_cons.mp hy).elim (fun h ↦ h ▸ min_le_left _ _)
      (fun hy' ↦ le_trans (min_le_right _ _) (ih y hy'))

private theorem screeningGen_mul_mem_pbwSubmodule [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) (p : ℤ) (hp : (p : ZMod 2) = ε i) {g : QuantumX A ε}
    (hg : g ∈ pbwSubmodule A ε hε i) : screeningGen A ε hε i p hp * g ∈ pbwSubmodule A ε hε i := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨u, L, hu, hL, _, rfl⟩
    rw [← mul_assoc, screeningGen_mul_monomial_of_off A ε hε hu p hp, smul_mul_assoc, mul_assoc]
    set b : ℤ := min p (L.foldr (fun y acc ↦ min y.1 acc) p)
    exact Submodule.smul_mem _ _ (pbwSpan_mono A ε hε i (fun _ _ ↦ trivial)
      (monomial_mul_mem_pbwSpan A ε hε hu
        (screeningGen_mul_pbwProd_mem_pbwSubmoduleGe A ε hε i L b ⟨p, hp⟩ (min_le_left _ _) hL
          (fun y hy ↦ le_trans (min_le_right _ _) (list_foldr_min_le Subtype.val p L y hy)))))
  | zero => simp
  | add _ _ _ _ ih1 ih2 => rw [mul_add]; exact Submodule.add_mem _ ih1 ih2
  | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih

private theorem frakKiq_le_pbwSubmodule [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) : (frakKiq A ε hε i).toSubmodule ≤ pbwSubmodule A ε hε i := by
  have hone : (1 : QuantumX A ε) ∈ pbwSubmodule A ε hε i := Submodule.subset_span
    ⟨0, [], fun x hx ↦ by simp at hx, List.Pairwise.nil, trivial, by simp [← LatticeTorus.one_def]⟩
  let multAlg : Subalgebra (LaurentPolynomial ℤ) (QuantumX A ε) :=
    { carrier := { f | f ∈ pbwSubmodule A ε hε i ∧
        ∀ g ∈ pbwSubmodule A ε hε i, f * g ∈ pbwSubmodule A ε hε i }
      zero_mem' := ⟨Submodule.zero_mem _, fun _ _ ↦ by simp⟩
      one_mem' := ⟨hone, fun g hg ↦ by simpa using hg⟩
      add_mem' := fun hf hg ↦ ⟨Submodule.add_mem _ hf.1 hg.1, fun h hh ↦ by
        rw [add_mul]; exact Submodule.add_mem _ (hf.2 h hh) (hg.2 h hh)⟩
      mul_mem' := fun hf hg ↦ ⟨hf.2 _ hg.1, fun h hh ↦ by
        rw [mul_assoc]; exact hf.2 _ (hg.2 h hh)⟩
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]; exact ⟨Submodule.smul_mem _ c hone, fun g hg ↦ by
          rw [smul_mul_assoc, one_mul]; exact Submodule.smul_mem _ c hg⟩ }
  have hsingle : ∀ (y : hDynkin0 I ε) (hyi : y.1.1 ≠ i) (k : ℤ),
      (LatticeTorus.monomial (Finsupp.single y k) : QuantumX A ε) ∈ multAlg := fun y hyi k ↦
    have hy : IsOffVertex I ε i (Finsupp.single y k) := fun x hx ↦
      (Finset.mem_singleton.mp (Finsupp.support_single_subset hx)).symm ▸ hyi
    ⟨Submodule.subset_span ⟨Finsupp.single y k, [], hy, List.Pairwise.nil, trivial, by simp⟩,
      fun g hg ↦ monomial_mul_mem_pbwSpan A ε hε hy hg⟩
  have hle : frakKiq A ε hε i ≤ multAlg := by
    rw [frakKiq_def, Algebra.adjoin_le_iff]; rintro f (⟨p, hp, rfl⟩ | ⟨y, hyi, rfl | rfl⟩)
    · exact ⟨Submodule.subset_span ⟨0, [⟨p, hp⟩], fun x hx ↦ by simp at hx,
        List.pairwise_singleton _ _, trivial, by simp [← LatticeTorus.one_def]⟩,
        fun g hg ↦ screeningGen_mul_mem_pbwSubmodule A ε hε i p hp hg⟩
    · rw [tX_def]; exact hsingle y hyi 1
    · rw [show ((tXUnit A ε y)⁻¹ : (QuantumX A ε)ˣ).val =
          (LatticeTorus.monomial (Finsupp.single y (-1)) : QuantumX A ε) by
        rw [tXUnit_def, LatticeTorus.val_inv_monomialUnit, Finsupp.single_neg]]
      exact hsingle y hyi (-1)
  exact fun f hf ↦ (hle hf).1

private theorem coeff_mul_triangular [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    {f g : QuantumX A ε} {u₀ v₀ : hDynkin0 I ε →₀ ℤ}
    (hf_supp : ∀ u, LatticeTorus.coeff u f ≠ 0 → nakajimaLE A ε hε u u₀)
    (hg_supp : ∀ v, LatticeTorus.coeff v g ≠ 0 → nakajimaLE A ε hε v v₀) :
    (∀ w, LatticeTorus.coeff w (f * g) ≠ 0 → nakajimaLE A ε hε w (u₀ + v₀)) ∧
      LatticeTorus.coeff (u₀ + v₀) (f * g) =
        LatticeTorus.coeff u₀ f * LatticeTorus.coeff v₀ g *
          (LaurentPolynomial.T (-negUcalNForm A ε u₀ v₀) : LaurentPolynomial ℤ) := by
  classical
  have hcoeff_mul : ∀ w, LatticeTorus.coeff w (f * g) =
      ∑ a ∈ f.toFinsupp.support, ∑ b ∈ g.toFinsupp.support,
        if a + b = w then f.toFinsupp a * g.toFinsupp b *
          (T (-negUcalNForm A ε a b) : LaurentPolynomial ℤ) else 0 := fun w ↦ by
    rw [LatticeTorus.coeff_def, LatticeTorus.mul_def, Finsupp.sum_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finsupp.sum_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [Finsupp.single_apply, laurentTUnit_zpow_val]
  refine ⟨fun w hw ↦ ?_, ?_⟩
  · rw [hcoeff_mul] at hw; by_contra hnot
    refine hw (Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_)
    split_ifs with hab
    · exfalso; apply hnot; subst hab
      rw [nakajimaLE_iff, show (u₀ + v₀) - (a + b) = (u₀ - a) + (v₀ - b) by abel]
      exact (scrBSubmonoid A ε hε).add_mem
        ((nakajimaLE_iff A ε hε a u₀).mp (hf_supp a (Finsupp.mem_support_iff.mp ha)))
        ((nakajimaLE_iff A ε hε b v₀).mp (hg_supp b (Finsupp.mem_support_iff.mp hb)))
    · rfl
  · rw [hcoeff_mul]
    have hkill : ∀ a ∈ f.toFinsupp.support, ∀ b ∈ g.toFinsupp.support,
        a + b = u₀ + v₀ → a = u₀ ∧ b = v₀ := fun a ha b hb hab ↦
      nakajimaLE_add_eq (hf_supp a (Finsupp.mem_support_iff.mp ha))
        (hg_supp b (Finsupp.mem_support_iff.mp hb)) hab
    by_cases huf : u₀ ∈ f.toFinsupp.support
    · by_cases hvg : v₀ ∈ g.toFinsupp.support
      · rw [Finset.sum_eq_single u₀ (fun a ha hau ↦ Finset.sum_eq_zero fun b hb ↦
              ite_eq_right fun hab ↦ hau (hkill a ha b hb hab).1) (fun h ↦ absurd huf h),
          Finset.sum_eq_single v₀ (fun b hb hbv ↦
              ite_eq_right fun hab ↦ hbv (hkill u₀ huf b hb hab).2) (fun h ↦ absurd hvg h)]
        simp [LatticeTorus.coeff_def]
      · rw [LatticeTorus.coeff_def (a := v₀), Finsupp.notMem_support_iff.mp hvg, mul_zero, zero_mul]
        exact Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦
          ite_eq_right fun hab ↦ hvg ((hkill a ha b hb hab).2 ▸ hb)
    · rw [LatticeTorus.coeff_def (a := u₀), Finsupp.notMem_support_iff.mp huf, zero_mul, zero_mul]
      exact Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦
        ite_eq_right fun hab ↦ huf ((hkill a ha b hb hab).1 ▸ ha)

private theorem screeningGen_triangular [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) (p : ℤ) (hp : (p : ZMod 2) = ε i) :
    (∀ u, LatticeTorus.coeff u (screeningGen A ε hε i p hp) ≠ 0 →
        nakajimaLE A ε hε u (Finsupp.single (hDynkin0.mk i p hp) 1)) ∧
      LatticeTorus.coeff (Finsupp.single (hDynkin0.mk i p hp) 1)
        (screeningGen A ε hε i p hp) = 1 := by
  classical
  set hp' : ((p + 1 + 1 : ℤ) : ZMod 2) = ε i :=
    (show p + 1 + 1 = p + 2 by omega) ▸ (hDynkin0_add_two_iff ε i p).mpr hp
  set b := scrBExp A ε hε i (p + 1) hp'
  set e := Finsupp.single (hDynkin0.mk i p hp) (1 : ℤ)
  rw [screeningGen_def, mul_add, mul_one, tX_def, barInvMonomial_def, mul_smul_comm,
    mul_smul_comm, LatticeTorus.monomial_mul_monomial, laurentTUnit_zpow_val, smul_smul,
    smul_smul, ← T_add, ← T_add]
  have hne : e + -b ≠ e := fun h ↦ by
    have hb0 : b = 0 := neg_eq_zero.mp (add_left_cancel (by simpa only [add_zero] using h))
    have h1 : b (hDynkin0.mk i (p + 1 + 1) hp') = 1 := by
      dsimp only [b]; rw [scrBExp_apply, hDynkin0.mk_fst,
        ite_eq_right (fun h' ↦ by have := congrArg Prod.snd h'; omega), ite_eq_left rfl,
        ite_eq_right (fun h' ↦ h'.2.1 rfl)]; ring
    rw [hb0] at h1; simp at h1
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · simp only [map_add, LinearMap.map_smul, LatticeTorus.coeff_monomial, smul_eq_mul] at hu
    by_cases h1 : e = u
    · exact h1 ▸ nakajimaLE_refl A ε hε _
    · by_cases h2 : e + -b = u
      · rw [← h2, nakajimaLE_iff, show e - (e + -b) = b by abel, scrBSubmonoid_def]
        exact AddSubmonoid.subset_closure ⟨i, p + 1, hp', rfl⟩
      · dsimp only [e, b] at h1 h2; exact absurd (by simp [h1, h2]) hu
  · simp only [map_add, LinearMap.map_smul, LatticeTorus.coeff_monomial, smul_eq_mul]
    rw [ite_eq_left rfl, ite_eq_right hne, mul_zero, add_zero]

private theorem pbwProd_triangular [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) (L : List { p : ℤ // (p : ZMod 2) = ε i }) :
    (∀ u, LatticeTorus.coeff u (pbwProd A ε hε i L) ≠ 0 →
        nakajimaLE A ε hε u (pbwLeadExp I ε i L)) ∧
      ∃ k : ℤ, LatticeTorus.coeff (pbwLeadExp I ε i L) (pbwProd A ε hε i L) =
        LaurentPolynomial.T k := by
  induction L with
  | nil =>
    refine ⟨fun u hu ↦ ?_, 0, by simp⟩
    simp only [pbwProd_nil, LatticeTorus.coeff_one] at hu; split_ifs at hu with h
    · rw [h, pbwLeadExp_nil]; exact nakajimaLE_refl A ε hε _
    · contradiction
  | cons p L' ih =>
    rw [pbwProd_cons, pbwLeadExp_cons]
    have hs := screeningGen_triangular A ε hε i p.1 p.2
    have hmul := coeff_mul_triangular A ε hε hs.1 ih.1
    rcases ih.2 with ⟨k, hk⟩
    exact ⟨hmul.1, k + -negUcalNForm A ε (Finsupp.single (hDynkin0.mk i p.1 p.2) 1)
      (pbwLeadExp I ε i L'), by rw [hmul.2, hs.2, hk, one_mul, ← LaurentPolynomial.T_add]⟩

private theorem pbw_elem_triangular [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) (u : hDynkin0 I ε →₀ ℤ) (L : List { p : ℤ // (p : ZMod 2) = ε i }) :
    (∀ v, LatticeTorus.coeff v ((LatticeTorus.monomial u : QuantumX A ε) * pbwProd A ε hε i L) ≠ 0 →
        nakajimaLE A ε hε v (u + pbwLeadExp I ε i L)) ∧
      ∃ k : ℤ, LatticeTorus.coeff (u + pbwLeadExp I ε i L)
        ((LatticeTorus.monomial u : QuantumX A ε) * pbwProd A ε hε i L) =
          LaurentPolynomial.T k := by
  have hu : ∀ v, LatticeTorus.coeff v (LatticeTorus.monomial u : QuantumX A ε) ≠ 0 →
      nakajimaLE A ε hε v u := fun v hv ↦ by
    by_cases huv : u = v
    · exact huv ▸ nakajimaLE_refl A ε hε _
    · exact absurd (LatticeTorus.coeff_monomial_of_ne huv) hv
  have hp := pbwProd_triangular A ε hε i L
  have hmul := coeff_mul_triangular A ε hε hu hp.1
  rcases hp.2 with ⟨k, hk⟩
  exact ⟨hmul.1, k + -negUcalNForm A ε u (pbwLeadExp I ε i L), by
    rw [hmul.2, LatticeTorus.coeff_monomial_self, one_mul, hk, ← LaurentPolynomial.T_add]⟩

private theorem pbwLeadExp_apply_ne {ε : I → ZMod 2} {i : I}
    (L : List { p : ℤ // (p : ZMod 2) = ε i }) {x : hDynkin0 I ε} (hx : x.1.1 ≠ i) :
    pbwLeadExp I ε i L x = 0 := by
  classical
  induction L with
  | nil => rw [pbwLeadExp_nil, Finsupp.zero_apply]
  | cons p L' ih =>
    rw [pbwLeadExp_cons, Finsupp.add_apply, Finsupp.single_apply, ite_eq_right fun h ↦ absurd (by
      have h1 := congrArg (fun z : hDynkin0 I ε ↦ z.1.1) h
      simp only [hDynkin0.mk_fst] at h1; exact h1.symm) hx, zero_add, ih]

private theorem pbwLeadExp_apply_mk {ε : I → ZMod 2} {i : I}
    (L : List { p : ℤ // (p : ZMod 2) = ε i }) (p : { p : ℤ // (p : ZMod 2) = ε i }) :
    pbwLeadExp I ε i L (hDynkin0.mk i p.1 p.2) = (L.count p : ℤ) := by
  classical
  induction L with
  | nil => rw [pbwLeadExp_nil, Finsupp.zero_apply, List.count_nil]; rfl
  | cons q L' ih =>
    rw [pbwLeadExp_cons, Finsupp.add_apply, List.count_cons, ih]
    by_cases hqp : q = p
    · subst hqp; simp only [Finsupp.single_eq_same, beq_self_eq_true, ↓reduceIte, Nat.cast_add,
        Nat.cast_one, add_comm]
    · rw [Finsupp.single_apply, ite_eq_right fun h ↦ absurd (Subtype.ext (by
        have h1 := congrArg (fun z : hDynkin0 I ε ↦ z.1.2) h
        simp only [hDynkin0.mk_fst] at h1; exact h1)) hqp, zero_add, beq_false_of_ne hqp]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]

private theorem pbwLead_isIDominant {ε : I → ZMod 2} {i : I}
    (u : hDynkin0 I ε →₀ ℤ) (hu : IsOffVertex I ε i u)
    (L : List { p : ℤ // (p : ZMod 2) = ε i }) :
    IsIDominant I ε i (u + pbwLeadExp I ε i L) := fun x hx ↦ by
  rw [Finsupp.add_apply, Finsupp.notMem_support_iff.mp (fun h ↦ hu x h hx), zero_add]
  set q : { p : ℤ // (p : ZMod 2) = ε i } := ⟨x.1.2, hx ▸ x.2⟩
  rw [show x = hDynkin0.mk i q.1 q.2 from
      Subtype.ext (by rw [hDynkin0.mk_fst]; exact Prod.ext hx rfl),
    pbwLeadExp_apply_mk]
  exact Int.natCast_nonneg _

private theorem pbw_key_inj {ε : I → ZMod 2} {i : I}
    {u₁ u₂ : hDynkin0 I ε →₀ ℤ} (hu₁ : IsOffVertex I ε i u₁) (hu₂ : IsOffVertex I ε i u₂)
    {L₁ L₂ : List { p : ℤ // (p : ZMod 2) = ε i }}
    (hL₁ : L₁.Pairwise (fun a b ↦ a.1 ≤ b.1)) (hL₂ : L₂.Pairwise (fun a b ↦ a.1 ≤ b.1))
    (heq : u₁ + pbwLeadExp I ε i L₁ = u₂ + pbwLeadExp I ε i L₂) : u₁ = u₂ ∧ L₁ = L₂ := by
  classical
  have hu_eq : u₁ = u₂ := by
    ext x; by_cases hxi : x.1.1 = i
    · rw [Finsupp.notMem_support_iff.mp fun hx ↦ hu₁ x hx hxi,
        Finsupp.notMem_support_iff.mp fun hx ↦ hu₂ x hx hxi]
    · simpa [pbwLeadExp_apply_ne _ hxi] using congrArg (fun f : hDynkin0 I ε →₀ ℤ ↦ f x) heq
  subst hu_eq
  have hperm : L₁.Perm L₂ := List.perm_iff_count.mpr fun p ↦ by
    have h := congrArg (fun f : hDynkin0 I ε →₀ ℤ ↦ f (hDynkin0.mk i p.1 p.2)) (add_left_cancel heq)
    rw [pbwLeadExp_apply_mk, pbwLeadExp_apply_mk] at h; exact Int.ofNat.inj h
  exact ⟨rfl, hperm.eq_of_pairwise (fun {a b} _ _ h1 h2 ↦ Subtype.ext (le_antisymm h1 h2)) hL₁ hL₂⟩

private theorem exists_finset_maximal_nakajima [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    {α : Type*} (S : Finset α) (φ : α → hDynkin0 I ε →₀ ℤ) {a₀ : α} (ha₀ : a₀ ∈ S) :
    ∃ m ∈ S, nakajimaLE A ε hε (φ a₀) (φ m) ∧
      ∀ b ∈ S, nakajimaLE A ε hε (φ m) (φ b) → φ b = φ m := by
  classical
  obtain ⟨m, hm_mem, hm_min⟩ := Finset.exists_min_image
    (S.filter (fun b ↦ nakajimaLE A ε hε (φ a₀) (φ b)))
    (fun a ↦ (S.filter (fun b ↦ nakajimaLE A ε hε (φ a) (φ b))).card)
    ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, nakajimaLE_refl A ε hε _⟩⟩
  have ⟨hmS, hle0⟩ := Finset.mem_filter.mp hm_mem
  refine ⟨m, hmS, hle0, fun b hbS hmb ↦ ?_⟩
  have heq_set := Finset.eq_of_subset_of_card_le
    (fun c hc ↦ by rw [Finset.mem_filter] at hc ⊢; exact ⟨hc.1, nakajimaLE_trans hmb hc.2⟩)
    (hm_min b (Finset.mem_filter.mpr ⟨hbS, nakajimaLE_trans hle0 hmb⟩))
  exact nakajimaLE_antisymm (Finset.mem_filter.mp (Eq.mpr (congrArg (m ∈ ·) heq_set)
    (Finset.mem_filter.mpr ⟨hmS, nakajimaLE_refl A ε hε _⟩))).2 hmb

private noncomputable def pbwKey {ε : I → ZMod 2} (i : I)
    (P : (hDynkin0 I ε →₀ ℤ) × List { p : ℤ // (p : ZMod 2) = ε i }) := P.1 + pbwLeadExp I ε i P.2

private noncomputable def pbwBasisElt [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε) (i : I)
    (P : (hDynkin0 I ε →₀ ℤ) × List { p : ℤ // (p : ZMod 2) = ε i }) : QuantumX A ε :=
  LatticeTorus.monomial P.1 * pbwProd A ε hε i P.2

private theorem mem_pbwSubmodule_iff_finset_sum [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) {f : QuantumX A ε} (hf : f ∈ pbwSubmodule A ε hε i) :
    ∃ (S : Finset ((hDynkin0 I ε →₀ ℤ) × List { p : ℤ // (p : ZMod 2) = ε i }))
      (c : ((hDynkin0 I ε →₀ ℤ) × List { p : ℤ // (p : ZMod 2) = ε i }) → LaurentPolynomial ℤ),
      (∀ P ∈ S, IsOffVertex I ε i P.1 ∧ P.2.Pairwise (fun a b ↦ a.1 ≤ b.1) ∧ c P ≠ 0) ∧
      f = ∑ P ∈ S, c P • pbwBasisElt A ε hε i P := by
  classical
  let valid : (hDynkin0 I ε →₀ ℤ) × List { p : ℤ // (p : ZMod 2) = ε i } → Prop :=
    fun P ↦ IsOffVertex I ε i P.1 ∧ P.2.Pairwise (fun a b ↦ a.1 ≤ b.1)
  have hmem_span : f ∈ Submodule.span (LaurentPolynomial ℤ)
      (Set.range fun P : { P // valid P } ↦ pbwBasisElt A ε hε i P.1) := by
    rwa [show (Set.range fun P : { P // valid P } ↦ pbwBasisElt A ε hε i P.1) =
        { g : QuantumX A ε | ∃ u L, IsOffVertex I ε i u ∧ L.Pairwise (fun a b ↦ a.1 ≤ b.1) ∧
          True ∧ g = LatticeTorus.monomial u * pbwProd A ε hε i L } from Set.ext fun g ↦
      ⟨fun ⟨⟨⟨u, L⟩, hu, hL⟩, h⟩ ↦ ⟨u, L, hu, hL, trivial, h.symm⟩,
       fun ⟨u, L, hu, hL, _, h⟩ ↦ ⟨⟨(u, L), hu, hL⟩, h.symm⟩⟩]
  rcases (Finsupp.mem_span_range_iff_exists_finsupp.mp hmem_span) with ⟨φ, hφ⟩
  refine ⟨φ.support.map ⟨Subtype.val, Subtype.val_injective⟩,
    fun P ↦ if h : valid P then φ ⟨P, h⟩ else 0, fun P hP ↦ ?_, ?_⟩
  · rcases Finset.mem_map.mp hP with ⟨⟨P', hP'⟩, hmem, rfl⟩
    simp only [Function.Embedding.coeFn_mk] at *; rw [dite_eq_left hP']
    exact ⟨hP'.1, hP'.2, Finsupp.mem_support_iff.mp hmem⟩
  · rw [← hφ, Finsupp.sum, Finset.sum_map]
    exact Finset.sum_congr rfl fun P _ ↦ by simp [dite_eq_left P.2]

/-- Every Nakajima-maximal exponent in the support of `f ∈ frakKiq A ε hε i` is `i`-dominant. -/
theorem isIDominant_of_maximal_mem_frakKiq [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) {f : QuantumX A ε} (hf : f ∈ frakKiq A ε hε i)
    {u : hDynkin0 I ε →₀ ℤ} (hu_supp : u ∈ f.toFinsupp.support)
    (hu_max : ∀ v ∈ f.toFinsupp.support, nakajimaLE A ε hε u v → v = u) :
    IsIDominant I ε i u := by
  obtain ⟨S, c, hS, rfl⟩ :=
    mem_pbwSubmodule_iff_finset_sum A ε hε i (frakKiq_le_pbwSubmodule A ε hε i hf)
  have hu_nz : coeff u (∑ P ∈ S, c P • pbwBasisElt A ε hε i P) ≠ 0 :=
    Finsupp.mem_support_iff.mp hu_supp
  rw [map_sum] at hu_nz; obtain ⟨P₀, hP₀, hcoeff₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu_nz
  rw [LinearMap.map_smul, smul_eq_mul, mul_ne_zero_iff] at hcoeff₀
  have hP₀_le := (pbw_elem_triangular A ε hε i P₀.1 P₀.2).1 u hcoeff₀.2
  obtain ⟨P_max, hP_max_mem, hP₀_max, hP_max_top⟩ :=
    exists_finset_maximal_nakajima A ε hε S (pbwKey i) hP₀
  have hcoeff_max : coeff (pbwKey i P_max) (∑ P ∈ S, c P • pbwBasisElt A ε hε i P) ≠ 0 := by
    rw [map_sum, Finset.sum_eq_single P_max (fun P hPS hPP ↦ by
      rw [LinearMap.map_smul, smul_eq_mul]
      by_cases hc : coeff (pbwKey i P_max) (pbwBasisElt A ε hε i P) = 0
      · rw [hc, mul_zero]
      · obtain ⟨hu_eq, hL_eq⟩ := pbw_key_inj (hS P hPS).1 (hS P_max hP_max_mem).1
          (hS P hPS).2.1 (hS P_max hP_max_mem).2.1
          (hP_max_top P hPS ((pbw_elem_triangular A ε hε i P.1 P.2).1 (pbwKey i P_max) hc))
        exact absurd (Prod.ext hu_eq hL_eq) hPP) (fun hnot ↦ absurd hP_max_mem hnot)]
    obtain ⟨k, hk⟩ := (pbw_elem_triangular A ε hε i P_max.1 P_max.2).2
    rw [LinearMap.map_smul, smul_eq_mul, pbwKey, pbwBasisElt, hk]
    exact mul_ne_zero (hS P_max hP_max_mem).2.2 fun h0 ↦ by
      have := congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff k) h0; simp at this
  rw [← hu_max (pbwKey i P_max) (Finsupp.mem_support_iff.mpr hcoeff_max)
    (nakajimaLE_trans hP₀_le hP₀_max)]
  exact pbwLead_isIDominant P_max.1 (hS P_max hP_max_mem).1 P_max.2

/-- Every Nakajima-maximal exponent in the support of `f ∈ frakKq A ε hε` belongs to
`dominantMonomialSubmonoid I ε`. -/
theorem mem_dominantMonomialSubmonoid_of_maximal_mem_frakKq [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    {f : QuantumX A ε} (hf : f ∈ frakKq A ε hε)
    {u : hDynkin0 I ε →₀ ℤ} (hu_supp : u ∈ f.toFinsupp.support)
    (hu_max : ∀ v ∈ f.toFinsupp.support, nakajimaLE A ε hε u v → v = u) :
    u ∈ dominantMonomialSubmonoid I ε := by
  rw [mem_dominantMonomialSubmonoid_iff]; intro x; rw [frakKq_def, Algebra.mem_iInf] at hf
  exact isIDominant_of_maximal_mem_frakKiq A ε hε x.1.1 (hf x.1.1) hu_supp hu_max x rfl

/-- Every nonzero element of `frakKq A ε hε` contains at least one dominant monomial in its
support. -/
theorem exists_dominant_coeff_ne_zero_of_mem_frakKq [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    {f : QuantumX A ε} (hf : f ∈ frakKq A ε hε) (hne : f ≠ 0) :
    ∃ m : DominantMonomial I ε, LatticeTorus.coeff m.1 f ≠ 0 := by
  obtain ⟨u₀, hu₀⟩ : f.toFinsupp.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
    hne (ext_coeff fun u ↦ by
      rw [coeff_def, map_zero]; exact Finsupp.notMem_support_iff.mp (hemp ▸ Finset.notMem_empty u))
  obtain ⟨u, hu_supp, _, hu_max⟩ :=
    exists_finset_maximal_nakajima A ε hε f.toFinsupp.support id hu₀
  exact ⟨⟨u, mem_dominantMonomialSubmonoid_of_maximal_mem_frakKq A ε hε hf hu_supp hu_max⟩,
    Finsupp.mem_support_iff.mp hu_supp⟩

/-- Dominant-monomial separation in `frakKq`: an element `f ∈ frakKq A ε hε` whose dominant
monomial coefficients all vanish must be `0`. -/
theorem eq_zero_of_mem_frakKq_of_dominant_coeff_eq_zero [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    {f : QuantumX A ε} (hf : f ∈ frakKq A ε hε)
    (hdom : ∀ m : DominantMonomial I ε, LatticeTorus.coeff m.1 f = 0) : f = 0 := by
  by_contra hne
  obtain ⟨m, hm⟩ := exists_dominant_coeff_ne_zero_of_mem_frakKq A ε hε hf hne; exact hm (hdom m)

/-- Two elements of `frakKq A ε hε` with identical coefficients on all dominant monomials are
equal. -/
theorem eq_of_mem_frakKq_of_dominant_coeff_eq [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    {f g : QuantumX A ε} (hf : f ∈ frakKq A ε hε) (hg : g ∈ frakKq A ε hε)
    (hdom : ∀ m : DominantMonomial I ε, LatticeTorus.coeff m.1 f = LatticeTorus.coeff m.1 g) :
    f = g :=
  sub_eq_zero.mp (eq_zero_of_mem_frakKq_of_dominant_coeff_eq_zero A ε hε
    ((frakKq A ε hε).sub_mem hf hg) fun m ↦ by rw [map_sub, hdom m, sub_self])

private theorem unop_finset_sum {α M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → Mᵐᵒᵖ) : unop (∑ a ∈ s, f a) = ∑ a ∈ s, unop (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, unop_add, ih, Finset.sum_insert ha]

/-- Coefficient action of the twisted bar anti-involution on `QuantumX A ε`. -/
theorem coeff_barAnti [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2)
    (f : QuantumX A ε) (u : hDynkin0 I ε →₀ ℤ) :
    LatticeTorus.coeff u (unop (barAntiEquiv A ε f)) =
      (LaurentPolynomial.T (barTwistMap A ε u) : LaurentPolynomial ℤ) *
        LaurentPolynomial.barEquiv ℤ (LatticeTorus.coeff u f) := by
  conv_lhs => rw [eq_sum_toFinsupp f]
  rw [Finsupp.sum, map_sum, unop_finset_sum, map_sum, Finset.sum_eq_single u]
  · rw [barAnti_smul, barAnti_monomial, smul_smul, LinearMap.map_smul, coeff_monomial_self,
      smul_eq_mul, mul_one, mul_comm, coeff_def]
  · intro a _ hau; rw [barAnti_smul, barAnti_monomial, smul_smul, LinearMap.map_smul,
      coeff_monomial_of_ne hau, smul_zero]
  · intro hu; rw [Finsupp.notMem_support_iff.mp hu, zero_smul, map_zero, unop_zero, map_zero]

/-- Specification of the dominant-monomial basis element `F_q(m)` in the quantum virtual
Grothendieck ring `frakKq A ε hε`: `f ∈ frakKq A ε hε`, `f` matches `barInvMonomial A ε m.1`
at `m.1`, and `m` is the unique dominant monomial appearing in `f`. -/
def IsFqBasisElem [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (m : DominantMonomial I ε) (f : QuantumX A ε) : Prop :=
  f ∈ frakKq A ε hε ∧
    LatticeTorus.coeff m.1 f = LatticeTorus.coeff m.1 (barInvMonomial A ε m.1) ∧
    ∀ u : DominantMonomial I ε, LatticeTorus.coeff u.1 f ≠ 0 → u = m

/-- Characterization of `IsFqBasisElem A ε hε m f`. -/
theorem isFqBasisElem_iff [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (m : DominantMonomial I ε) (f : QuantumX A ε) :
    IsFqBasisElem A ε hε m f ↔
      f ∈ frakKq A ε hε ∧
        LatticeTorus.coeff m.1 f = LatticeTorus.coeff m.1 (barInvMonomial A ε m.1) ∧
        ∀ u : DominantMonomial I ε, LatticeTorus.coeff u.1 f ≠ 0 → u = m := Iff.rfl

/-- Uniqueness of `F_q(m)`: any two elements satisfying `IsFqBasisElem A ε hε m` coincide. -/
theorem IsFqBasisElem.unique [Fintype I] [DecidableEq I]
    {A : TauCeti.SymmetrizableDatum I} {ε : I → ZMod 2} {hε : IsBipartiteParity A ε}
    {m : DominantMonomial I ε} {f g : QuantumX A ε}
    (hf : IsFqBasisElem A ε hε m f) (hg : IsFqBasisElem A ε hε m g) : f = g :=
  eq_of_mem_frakKq_of_dominant_coeff_eq A ε hε hf.1 hg.1 fun u ↦ by
    by_cases hum : u = m
    · subst hum; rw [hf.2.1, hg.2.1]
    · rw [not_not.mp fun h ↦ hum (hf.2.2 u h), not_not.mp fun h ↦ hum (hg.2.2 u h)]

/-- Every `f` satisfying `IsFqBasisElem A ε hε m f` is automatically bar-invariant. -/
theorem IsFqBasisElem.barInv [Fintype I] [DecidableEq I]
    {A : TauCeti.SymmetrizableDatum I} {ε : I → ZMod 2} {hε : IsBipartiteParity A ε}
    {m : DominantMonomial I ε} {f : QuantumX A ε} (hf : IsFqBasisElem A ε hε m f) :
    unop (barAntiEquiv A ε f) = f :=
  IsFqBasisElem.unique ⟨barAnti_mem_frakKq A ε hε hf.1,
    by rw [coeff_barAnti, hf.2.1, ← coeff_barAnti,
      congrArg (LatticeTorus.coeff m.1) (barAnti_barInvMonomial A ε m.1)],
    fun u hu ↦ hf.2.2 u fun h0 ↦ hu (by rw [coeff_barAnti, h0, map_zero, mul_zero])⟩ hf

/-- Every exponent in the support of `f` satisfying `IsFqBasisElem A ε hε m f` is bounded above
by `m.1` in the Nakajima partial order. -/
theorem IsFqBasisElem.support_le [Fintype I] [DecidableEq I]
    {A : TauCeti.SymmetrizableDatum I} {ε : I → ZMod 2} {hε : IsBipartiteParity A ε}
    {m : DominantMonomial I ε} {f : QuantumX A ε} (hf : IsFqBasisElem A ε hε m f) :
    ∀ u : hDynkin0 I ε →₀ ℤ, LatticeTorus.coeff u f ≠ 0 → nakajimaLE A ε hε u m.1 := fun u hu ↦ by
  obtain ⟨v, hv_supp, huv, hv_max⟩ :=
    exists_finset_maximal_nakajima A ε hε f.toFinsupp.support id (Finsupp.mem_support_iff.mpr hu)
  have hvm := hf.2.2 ⟨v, mem_dominantMonomialSubmonoid_of_maximal_mem_frakKq A ε hε hf.1
    hv_supp hv_max⟩ (Finsupp.mem_support_iff.mp hv_supp)
  exact (congrArg Subtype.val hvm) ▸ huv

/-- Base case: `1` satisfies `IsFqBasisElem` at the trivial dominant monomial `0`. -/
theorem isFqBasisElem_zero_one [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε) :
    IsFqBasisElem A ε hε 0 (1 : QuantumX A ε) := by
  refine ⟨(frakKq A ε hε).one_mem, ?_, fun u hu ↦ ?_⟩
  · rw [show (0 : DominantMonomial I ε).1 = 0 from rfl, show barInvMonomial A ε 0 = 1 by
      rw [barInvMonomial_def]; simp [one_def]]
  · rw [coeff_one] at hu; split_ifs at hu with h
    · exact Subtype.ext h
    · exact absurd rfl hu

end DominantSeparation

/-! ### 3. Kazhdan--Lusztig Canonical Basis Characterization and Uniqueness -/

section CanonicalBasis

variable {I : Type*}

/-- A Laurent polynomial `p : LaurentPolynomial ℤ` lies in `T⁻¹ ℤ[T⁻¹]` (`IsStrictlyNegLaurent`)
when `p.coeff k = 0` for all `k ≥ 0`. -/
def IsStrictlyNegLaurent (p : LaurentPolynomial ℤ) : Prop := ∀ k : ℤ, 0 ≤ k → p.coeff k = 0

/-- Characterization of `IsStrictlyNegLaurent p`. -/
theorem isStrictlyNegLaurent_iff (p : LaurentPolynomial ℤ) :
    IsStrictlyNegLaurent p ↔ ∀ k : ℤ, 0 ≤ k → p.coeff k = 0 := Iff.rfl

/-- Zero is strictly negative as a Laurent polynomial. -/
@[simp] theorem IsStrictlyNegLaurent.zero : IsStrictlyNegLaurent (0 : LaurentPolynomial ℤ) :=
  fun _ _ ↦ rfl

/-- Sums of strictly negative Laurent polynomials are strictly negative. -/
theorem IsStrictlyNegLaurent.add {p q : LaurentPolynomial ℤ}
    (hp : IsStrictlyNegLaurent p) (hq : IsStrictlyNegLaurent q) : IsStrictlyNegLaurent (p + q) :=
  fun k hk ↦ by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp k hk, hq k hk, add_zero]

/-- Negatives of strictly negative Laurent polynomials are strictly negative. -/
theorem IsStrictlyNegLaurent.neg {p : LaurentPolynomial ℤ} (hp : IsStrictlyNegLaurent p) :
    IsStrictlyNegLaurent (-p) :=
  fun k hk ↦ by rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, hp k hk, neg_zero]

/-- Differences of strictly negative Laurent polynomials are strictly negative. -/
theorem IsStrictlyNegLaurent.sub {p q : LaurentPolynomial ℤ}
    (hp : IsStrictlyNegLaurent p) (hq : IsStrictlyNegLaurent q) : IsStrictlyNegLaurent (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg

/-- Any bar-invariant Laurent polynomial in `T⁻¹ ℤ[T⁻¹]` is zero. -/
theorem IsStrictlyNegLaurent.eq_zero_of_barEquiv_eq {p : LaurentPolynomial ℤ}
    (hp : IsStrictlyNegLaurent p) (hbar : LaurentPolynomial.barEquiv ℤ p = p) : p = 0 := by
  ext k; by_cases hk : 0 ≤ k
  · rw [hp k hk]; rfl
  · have hc := congrArg (fun q : LaurentPolynomial ℤ ↦ q.coeff (-k)) hbar
    rw [barEquiv_coeff, neg_neg] at hc; change p.coeff k = 0; rw [hc, hp (-k) (by omega)]

/-- Kazhdan--Lusztig canonical basis specification for `f` at dominant monomial `m` relative to
a reference basis/standard-module family `E : DominantMonomial I ε → QuantumX A ε`: `f` is
bar-invariant and differs from `E m` by a finite `T⁻¹ ℤ[T⁻¹]`-linear combination of `E u` with
`u < m` in the Nakajima partial order. -/
def IsCanonicalBasisElem [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (E : DominantMonomial I ε → QuantumX A ε) (m : DominantMonomial I ε) (f : QuantumX A ε) :
    Prop :=
  unop (barAntiEquiv A ε f) = f ∧
    ∃ (S : Finset (DominantMonomial I ε)) (P : DominantMonomial I ε → LaurentPolynomial ℤ),
      (∀ u ∈ S, nakajimaLE A ε hε u.1 m.1 ∧ u ≠ m) ∧
      (∀ u ∈ S, IsStrictlyNegLaurent (P u)) ∧ f = E m + ∑ u ∈ S, P u • E u

/-- Characterization of `IsCanonicalBasisElem A ε hε E m f`. -/
theorem isCanonicalBasisElem_iff [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (E : DominantMonomial I ε → QuantumX A ε) (m : DominantMonomial I ε) (f : QuantumX A ε) :
    IsCanonicalBasisElem A ε hε E m f ↔
      unop (barAntiEquiv A ε f) = f ∧
        ∃ (S : Finset (DominantMonomial I ε)) (P : DominantMonomial I ε → LaurentPolynomial ℤ),
          (∀ u ∈ S, nakajimaLE A ε hε u.1 m.1 ∧ u ≠ m) ∧
          (∀ u ∈ S, IsStrictlyNegLaurent (P u)) ∧ f = E m + ∑ u ∈ S, P u • E u := Iff.rfl

/-- Kazhdan--Lusztig canonical basis uniqueness: relative to any Nakajima-triangular family `E`
matching `barInvMonomial` at its diagonal entries, at most one canonical basis element exists for
each `m`. -/
theorem IsCanonicalBasisElem.unique [Fintype I] [DecidableEq I]
    {A : TauCeti.SymmetrizableDatum I} {ε : I → ZMod 2} {hε : IsBipartiteParity A ε}
    {E : DominantMonomial I ε → QuantumX A ε}
    (hE_lead : ∀ u : DominantMonomial I ε,
      LatticeTorus.coeff u.1 (E u) = LatticeTorus.coeff u.1 (barInvMonomial A ε u.1))
    (hE_supp : ∀ (u : DominantMonomial I ε) (v : hDynkin0 I ε →₀ ℤ),
      LatticeTorus.coeff v (E u) ≠ 0 → nakajimaLE A ε hε v u.1)
    {m : DominantMonomial I ε} {f g : QuantumX A ε}
    (hf : IsCanonicalBasisElem A ε hε E m f) (hg : IsCanonicalBasisElem A ε hε E m g) : f = g := by
  classical
  rcases hf with ⟨hf_bar, S₁, P₁, _, hP₁, hf_eq⟩
  rcases hg with ⟨hg_bar, S₂, P₂, _, hP₂, hg_eq⟩
  let P₁' : DominantMonomial I ε → LaurentPolynomial ℤ := fun u ↦ if u ∈ S₁ then P₁ u else 0
  let P₂' : DominantMonomial I ε → LaurentPolynomial ℤ := fun u ↦ if u ∈ S₂ then P₂ u else 0
  let Q : DominantMonomial I ε → LaurentPolynomial ℤ := fun u ↦ P₁' u - P₂' u
  have hQ_neg : ∀ u, IsStrictlyNegLaurent (Q u) := fun u ↦ IsStrictlyNegLaurent.sub
    (by by_cases hu : u ∈ S₁ <;> simp [P₁', hu, hP₁])
    (by by_cases hu : u ∈ S₂ <;> simp [P₂', hu, hP₂])
  let S : Finset (DominantMonomial I ε) := (S₁ ∪ S₂).filter (fun u ↦ Q u ≠ 0)
  have hfg : f - g = ∑ u ∈ S, Q u • E u := by
    have hsum : ∀ (A B : Finset (DominantMonomial I ε))
        (F : DominantMonomial I ε → LaurentPolynomial ℤ), A ⊆ B →
        (∑ u ∈ A, F u • E u) = ∑ u ∈ B, (if u ∈ A then F u else 0) • E u := fun A B F hAB ↦ by
      rw [← Finset.sum_subset hAB fun u _ hnu ↦ by rw [ite_eq_right hnu, zero_smul]]
      exact Finset.sum_congr rfl fun u hu ↦ by rw [ite_eq_left hu]
    rw [hf_eq, hg_eq, add_sub_add_left_eq_sub, hsum S₁ _ P₁ Finset.subset_union_left,
      hsum S₂ _ P₂ Finset.subset_union_right, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun u _ ↦ (sub_smul (P₁' u) (P₂' u) (E u)).symm]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnu ↦ ?_).symm
    change Q u • E u = 0
    rw [show Q u = 0 by by_contra hnz; exact hnu (Finset.mem_filter.mpr ⟨hu, hnz⟩), zero_smul]
  by_cases hS_ne : S.Nonempty
  · exfalso; rcases hS_ne with ⟨u_init, hu_init⟩
    obtain ⟨u₀, hu₀_mem, _, hu₀_max⟩ :=
      exists_finset_maximal_nakajima A ε hε S (fun u : DominantMonomial I ε ↦ u.1) hu_init
    have hcoeff_fg : LatticeTorus.coeff u₀.1 (f - g) =
        Q u₀ * LatticeTorus.coeff u₀.1 (barInvMonomial A ε u₀.1) := by
      rw [hfg, map_sum, Finset.sum_eq_single u₀ (fun u huS huu ↦ by
        rw [LinearMap.map_smul, smul_eq_mul]
        by_cases hc : LatticeTorus.coeff u₀.1 (E u) = 0
        · rw [hc, mul_zero]
        · exact absurd (Subtype.ext (hu₀_max u huS (hE_supp u u₀.1 hc))) huu)
        (fun hnot ↦ absurd hu₀_mem hnot), LinearMap.map_smul, smul_eq_mul, hE_lead u₀]
    have hc_bar := congrArg (LatticeTorus.coeff u₀.1)
      (show unop (barAntiEquiv A ε (f - g)) = f - g by rw [map_sub, unop_sub, hf_bar, hg_bar])
    set s₀ : ℤ := u₀.1.sum fun a n ↦ (A.symmetrizer a.1.1 : ℤ) * n
    have htw : barTwistMap A ε u₀.1 = 2 * s₀ := by
      dsimp only [s₀]; rw [barTwistMap_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [coeff_barAnti, hcoeff_fg, barInvMonomial_def, LinearMap.map_smul,
      LatticeTorus.coeff_monomial_self, smul_eq_mul, mul_one,
      show (u₀.1.sum fun a n ↦ (A.symmetrizer a.1.1 : ℤ) * n) = s₀ from rfl, htw, map_mul,
      LaurentPolynomial.barEquiv_T, ← mul_assoc, mul_comm (T (2 * s₀)),
      mul_assoc, ← T_add, show 2 * s₀ + -s₀ = s₀ by ring] at hc_bar
    exact (Finset.mem_filter.mp hu₀_mem).2 (IsStrictlyNegLaurent.eq_zero_of_barEquiv_eq (hQ_neg u₀)
      (by simpa only [mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one] using
        congrArg (· * T (-s₀)) hc_bar))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS_ne, Finset.sum_empty] at hfg
    exact sub_eq_zero.mp hfg

/-- Canonical basis uniqueness relative to any `F_q`-basis family satisfying `IsFqBasisElem`. -/
theorem IsCanonicalBasisElem.unique_of_isFqBasisElem [Fintype I] [DecidableEq I]
    {A : TauCeti.SymmetrizableDatum I} {ε : I → ZMod 2} {hε : IsBipartiteParity A ε}
    {F_q : DominantMonomial I ε → QuantumX A ε}
    (hFq : ∀ u : DominantMonomial I ε, IsFqBasisElem A ε hε u (F_q u))
    {m : DominantMonomial I ε} {f g : QuantumX A ε}
    (hf : IsCanonicalBasisElem A ε hε F_q m f) (hg : IsCanonicalBasisElem A ε hε F_q m g) : f = g :=
  IsCanonicalBasisElem.unique (fun u ↦ (hFq u).2.1) (fun u v hv ↦ (hFq u).support_le v hv) hf hg

/-- Any canonical basis element relative to a family inside `frakKq A ε hε` lies in
`frakKq A ε hε`. -/
theorem IsCanonicalBasisElem.mem_frakKq [Fintype I] [DecidableEq I]
    {A : TauCeti.SymmetrizableDatum I} {ε : I → ZMod 2} {hε : IsBipartiteParity A ε}
    {E : DominantMonomial I ε → QuantumX A ε}
    (hE : ∀ u : DominantMonomial I ε, E u ∈ frakKq A ε hε) {m : DominantMonomial I ε}
    {f : QuantumX A ε} (hf : IsCanonicalBasisElem A ε hε E m f) : f ∈ frakKq A ε hε :=
  let ⟨_, _, P, _, _, hfeq⟩ := hf
  hfeq ▸ (frakKq A ε hε).add_mem (hE m)
    (Subalgebra.sum_mem (frakKq A ε hε) fun u _ ↦ (frakKq A ε hε).smul_mem (hE u) (P u))

/-- Every canonical basis element relative to a Nakajima-triangular family `E` inherits the
leading coefficient `barInvMonomial A ε m.1` at `m.1`. -/
theorem IsCanonicalBasisElem.coeff_self [Fintype I] [DecidableEq I]
    {A : TauCeti.SymmetrizableDatum I} {ε : I → ZMod 2} {hε : IsBipartiteParity A ε}
    {E : DominantMonomial I ε → QuantumX A ε}
    (hE_lead : ∀ u : DominantMonomial I ε,
      LatticeTorus.coeff u.1 (E u) = LatticeTorus.coeff u.1 (barInvMonomial A ε u.1))
    (hE_supp : ∀ (u : DominantMonomial I ε) (v : hDynkin0 I ε →₀ ℤ),
      LatticeTorus.coeff v (E u) ≠ 0 → nakajimaLE A ε hε v u.1)
    {m : DominantMonomial I ε} {f : QuantumX A ε} (hf : IsCanonicalBasisElem A ε hε E m f) :
    LatticeTorus.coeff m.1 f = LatticeTorus.coeff m.1 (barInvMonomial A ε m.1) := by
  rcases hf with ⟨_, S, P, hS_lt, _, rfl⟩
  rw [map_add, map_sum, hE_lead m, Finset.sum_eq_zero fun u hu ↦ ?_, add_zero]
  rw [LinearMap.map_smul, smul_eq_mul]
  by_cases hc : coeff m.1 (E u) = 0
  · rw [hc, mul_zero]
  · exact absurd (Subtype.ext (nakajimaLE_antisymm (hS_lt u hu).1 (hE_supp u m.1 hc)))
      (hS_lt u hu).2

/-- Every canonical basis element relative to a Nakajima-triangular family `E` has support
bounded above by `m.1` in the Nakajima partial order. -/
theorem IsCanonicalBasisElem.support_le [Fintype I] [DecidableEq I]
    {A : TauCeti.SymmetrizableDatum I} {ε : I → ZMod 2} {hε : IsBipartiteParity A ε}
    {E : DominantMonomial I ε → QuantumX A ε}
    (hE_supp : ∀ (u : DominantMonomial I ε) (v : hDynkin0 I ε →₀ ℤ),
      LatticeTorus.coeff v (E u) ≠ 0 → nakajimaLE A ε hε v u.1)
    {m : DominantMonomial I ε} {f : QuantumX A ε} (hf : IsCanonicalBasisElem A ε hε E m f) :
    ∀ v : hDynkin0 I ε →₀ ℤ, LatticeTorus.coeff v f ≠ 0 → nakajimaLE A ε hε v m.1 := by
  rcases hf with ⟨_, S, P, hS_lt, _, rfl⟩; intro v hv; rw [map_add, map_sum] at hv
  by_cases hEm : coeff v (E m) ≠ 0
  · exact hE_supp m v hEm
  · rw [not_not.mp hEm, zero_add] at hv
    obtain ⟨u, huS, hu_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    rw [LinearMap.map_smul, smul_eq_mul, mul_ne_zero_iff] at hu_nz
    exact nakajimaLE_trans (hE_supp u v hu_nz.2) (hS_lt u huS).1

end CanonicalBasis

/-! ### 4. Quantum Positivity, Specialization, and Real Quantum Elements -/

section PositivityAndRealness

variable {I : Type*}

/-- Quantum positivity is invariant under the twisted bar anti-involution. -/
theorem isQuantumPositive_barAnti_iff [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (f : QuantumX A ε) :
    IsQuantumPositive A ε (unop (barAntiEquiv A ε f)) ↔ IsQuantumPositive A ε f := by
  have hstep : ∀ g : QuantumX A ε, IsQuantumPositive A ε g →
      IsQuantumPositive A ε (unop (barAntiEquiv A ε g)) := fun g hg ↦ by
    rw [isQuantumPositive_iff] at hg ⊢; intro u; rw [coeff_barAnti]
    exact (IsPositive.T (barTwistMap A ε u)).mul ((IsPositive.barEquiv _).mpr (hg u))
  refine ⟨fun h ↦ ?_, hstep f⟩
  have hinv : unop (barAntiEquiv A ε (unop (barAntiEquiv A ε f))) = f := ext_coeff fun u ↦ by
    rw [coeff_barAnti, coeff_barAnti, map_mul, barEquiv_T, barEquiv_barEquiv, ← mul_assoc,
      ← T_add, add_neg_cancel, T_zero, one_mul]
  simpa only [hinv] using hstep _ h

/-- Every screening generator `screeningGen A ε hε i p hp` is quantum positive. -/
theorem isQuantumPositive_screeningGen [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) (p : ℤ) (hp : (p : ZMod 2) = ε i) :
    IsQuantumPositive A ε (screeningGen A ε hε i p hp) := by
  rw [screeningGen_def]; exact (IsQuantumPositive.tX A ε _).mul ((IsQuantumPositive.one A ε).add
    (IsQuantumPositive.smul (IsPositive.T _) (IsQuantumPositive.barInvMonomial A ε _)))

/-- Every ordered product `pbwProd A ε hε i L` of screening generators is quantum positive. -/
theorem isQuantumPositive_pbwProd [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) (L : List { p : ℤ // (p : ZMod 2) = ε i }) :
    IsQuantumPositive A ε (pbwProd A ε hε i L) := by
  induction L with
  | nil => exact IsQuantumPositive.one A ε
  | cons p _ ih => rw [pbwProd_cons]; exact (isQuantumPositive_screeningGen A ε hε i p.1 p.2).mul ih

/-- Every coefficient of the classical specialization `evalOneXHom A ε f` of a quantum-positive
element `f` is nonnegative. -/
theorem coeff_evalOneXHom_nonneg_of_isQuantumPositive [Fintype I] [DecidableEq I]
    {A : TauCeti.SymmetrizableDatum I} {ε : I → ZMod 2} {f : QuantumX A ε}
    (hf : IsQuantumPositive A ε f) (u : hDynkin0 I ε →₀ ℤ) :
    0 ≤ LatticeTorus.coeff u (evalOneXHom A ε f) := by
  rw [evalOneXHom_apply, coeff_ofFinsupp, Finsupp.mapRange_apply, evalOneHom_eq_sum]
  exact Finset.sum_nonneg fun n _ ↦ (isPositive_iff.mp ((isQuantumPositive_iff A ε f).mp hf u)) n

/-- For a quantum-positive element `f`, a coefficient of `evalOneXHom A ε f` vanishes if and only
if the corresponding quantum coefficient vanishes. -/
theorem coeff_evalOneXHom_eq_zero_iff_of_isQuantumPositive [Fintype I] [DecidableEq I]
    {A : TauCeti.SymmetrizableDatum I} {ε : I → ZMod 2} {f : QuantumX A ε}
    (hf : IsQuantumPositive A ε f) (u : hDynkin0 I ε →₀ ℤ) :
    LatticeTorus.coeff u (evalOneXHom A ε f) = 0 ↔ LatticeTorus.coeff u f = 0 := by
  rw [evalOneXHom_apply, coeff_ofFinsupp, Finsupp.mapRange_apply, evalOneHom_eq_sum]
  have hnonneg : ∀ n : ℤ, 0 ≤ (f.toFinsupp u).coeff n :=
    isPositive_iff.mp ((isQuantumPositive_iff A ε f).mp hf u)
  refine ⟨fun hsum ↦ ?_, fun h0 ↦ by rw [coeff_def] at h0; rw [h0]; simp⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg fun n _ ↦ hnonneg n] at hsum; ext n
  exact if hn : n ∈ (f.toFinsupp u).coeff.support then hsum n hn
    else Finsupp.notMem_support_iff.mp hn

/-- A quantum-positive element specializes to `0` at `T = 1` if and only if it is `0`. -/
theorem evalOneXHom_eq_zero_iff_of_isQuantumPositive [Fintype I] [DecidableEq I]
    {A : TauCeti.SymmetrizableDatum I} {ε : I → ZMod 2} {f : QuantumX A ε}
    (hf : IsQuantumPositive A ε f) : evalOneXHom A ε f = 0 ↔ f = 0 :=
  ⟨fun h0 ↦ ext_coeff fun u ↦ (coeff_evalOneXHom_eq_zero_iff_of_isQuantumPositive hf u).mp
    (by rw [h0]; rfl), fun h0 ↦ by rw [h0, map_zero]⟩

/-- Every nonzero quantum-positive element `f ∈ frakKq A ε hε` has a strictly positive integer
coefficient at some dominant monomial in its classical specialization `evalOneXHom A ε f`. -/
theorem exists_dominant_coeff_pos_evalOneXHom_of_mem_frakKq [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    {f : QuantumX A ε} (hf_mem : f ∈ frakKq A ε hε) (hf_pos : IsQuantumPositive A ε f)
    (hne : f ≠ 0) : ∃ m : DominantMonomial I ε, 0 < LatticeTorus.coeff m.1 (evalOneXHom A ε f) := by
  obtain ⟨m, hm⟩ := exists_dominant_coeff_ne_zero_of_mem_frakKq A ε hε hf_mem hne
  exact ⟨m, lt_of_le_of_ne (coeff_evalOneXHom_nonneg_of_isQuantumPositive hf_pos m.1)
    (Ne.symm fun h0 ↦ hm ((coeff_evalOneXHom_eq_zero_iff_of_isQuantumPositive hf_pos m.1).mp h0))⟩

/-- Realness predicate on quantum torus elements: `f` is real relative to `fSq` if
`f ^ 2 = T a • fSq` for some `a : ℤ`. -/
def IsRealQuantumElem [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (f fSq : QuantumX A ε) : Prop :=
  ∃ a : ℤ, f ^ 2 = (LaurentPolynomial.T a : LaurentPolynomial ℤ) • fSq

/-- Characterization of `IsRealQuantumElem A ε f fSq`. -/
theorem isRealQuantumElem_iff [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (f fSq : QuantumX A ε) :
    IsRealQuantumElem A ε f fSq ↔
      ∃ a : ℤ, f ^ 2 = (LaurentPolynomial.T a : LaurentPolynomial ℤ) • fSq := Iff.rfl

/-- Every bar-invariant monomial `barInvMonomial A ε u` is real relative to
`barInvMonomial A ε (2 • u)`. -/
theorem isRealQuantumElem_barInvMonomial [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (u : hDynkin0 I ε →₀ ℤ) :
    IsRealQuantumElem A ε (barInvMonomial A ε u) (barInvMonomial A ε (2 • u)) :=
  ⟨0, by
    rw [T_zero, one_smul, sq, barInvMonomial_def, barInvMonomial_def, smul_mul_assoc, mul_smul_comm,
      monomial_mul_monomial, (isAlternatingForm_negUcalNForm A ε) u, neg_zero, zpow_zero,
      Units.val_one, one_smul, smul_smul, ← T_add, two_nsmul,
      Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _)]⟩

/-- The twisted bar anti-involution preserves realness of quantum elements. -/
theorem IsRealQuantumElem.barAnti [Fintype I] [DecidableEq I]
    {A : TauCeti.SymmetrizableDatum I} {ε : I → ZMod 2} {f fSq : QuantumX A ε}
    (h : IsRealQuantumElem A ε f fSq) :
    IsRealQuantumElem A ε (unop (barAntiEquiv A ε f)) (unop (barAntiEquiv A ε fSq)) :=
  let ⟨a, ha⟩ := h; ⟨-a, by rw [sq, ← unop_mul, ← map_mul, ← sq, ha, barAnti_smul, barEquiv_T]⟩

/-- If `f` is real relative to `fSq` and both `f` and `fSq` are bar-invariant with `fSq ≠ 0`,
then `f ^ 2 = fSq`. -/
theorem IsRealQuantumElem.sq_eq_of_barInv [Fintype I] [DecidableEq I]
    {A : TauCeti.SymmetrizableDatum I} {ε : I → ZMod 2} {f fSq : QuantumX A ε}
    (h : IsRealQuantumElem A ε f fSq)
    (hf : unop (barAntiEquiv A ε f) = f) (hfSq : unop (barAntiEquiv A ε fSq) = fSq)
    (hne : fSq ≠ 0) : f ^ 2 = fSq := by
  rcases h with ⟨a, ha⟩
  have hTa : (T a - T (-a) : LaurentPolynomial ℤ) • fSq = 0 := by
    rw [sub_smul, ← ha, show (T (-a) : LaurentPolynomial ℤ) • fSq = f ^ 2 by
      rw [← hfSq, ← barEquiv_T, ← barAnti_smul, ← ha, sq, map_mul, unop_mul, hf, ← sq], sub_self]
  obtain ⟨u, hu⟩ : ∃ u, coeff u fSq ≠ 0 := by
    by_contra h0; push Not at h0; exact hne (ext_coeff fun u ↦ by rw [h0 u, map_zero])
  rcases (mul_eq_zero.mp <| by
    simpa only [LinearMap.map_smul, map_zero, smul_eq_mul] using congrArg (coeff u) hTa) with
    hT0 | hu0
  · have hc0 := congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff a) (sub_eq_zero.mp hT0)
    rw [T_apply, T_apply, ite_eq_left rfl] at hc0
    have ha_eq : a = 0 := by
      by_contra hne_a; rw [ite_eq_right (show -a ≠ a by omega)] at hc0; exact one_ne_zero hc0
    rw [ha, ha_eq, T_zero, one_smul]
  · exact absurd hu0 hu

/-- If `f` is quantum positive and real relative to `fSq`, then `fSq` is quantum positive. -/
theorem IsRealQuantumElem.isQuantumPositive_sq [Fintype I] [DecidableEq I]
    {A : TauCeti.SymmetrizableDatum I} {ε : I → ZMod 2} {f fSq : QuantumX A ε}
    (h : IsRealQuantumElem A ε f fSq) (hf : IsQuantumPositive A ε f) :
    IsQuantumPositive A ε fSq := by
  rcases h with ⟨a, ha⟩
  have hsmul := IsQuantumPositive.smul (IsPositive.T (-a))
    (show IsQuantumPositive A ε (f ^ 2) by rw [sq]; exact hf.mul hf)
  rwa [ha, smul_smul, ← T_add, neg_add_cancel, T_zero, one_smul] at hsmul

/-- Specialization of a real relation at `T = 1` gives
`(evalOneXHom A ε f) ^ 2 = evalOneXHom A ε fSq`. -/
theorem IsRealQuantumElem.evalOneXHom [Fintype I] [DecidableEq I]
    {A : TauCeti.SymmetrizableDatum I} {ε : I → ZMod 2} {f fSq : QuantumX A ε}
    (h : IsRealQuantumElem A ε f fSq) :
    (evalOneXHom A ε f) ^ 2 = evalOneXHom A ε fSq := by
  rcases h with ⟨_, ha⟩; rw [← map_pow, ha, evalOneXHom_smul, evalOneHom_T, one_smul]

end PositivityAndRealness

/-! ### 5. Non-Vacuity Checks -/

section NonVacuity

private theorem b2_bipartite : IsBipartiteParity b2Datum ![0, 1] :=
  (isBipartiteParity_iff b2Datum ![0, 1]).mpr fun i j hij _ ↦ by
    fin_cases i <;> fin_cases j <;> simp_all

private example :
    let x0 : hDynkin0 (Fin 2) ![0, 1] := hDynkin0.mk 0 2 (by decide)
    let x1 : hDynkin0 (Fin 2) ![0, 1] := hDynkin0.mk 1 1 (by decide)
    let u : hDynkin0 (Fin 2) ![0, 1] →₀ ℤ := Finsupp.single x0 1 + Finsupp.single x1 (-1)
    let L : List { p : ℤ // (p : ZMod 2) = (![0, 1] : Fin 2 → ZMod 2) 1 } :=
      [⟨1, by decide⟩, ⟨3, by decide⟩]
    let u_off : hDynkin0 (Fin 2) ![0, 1] →₀ ℤ := Finsupp.single x0 1
    IsIDominant (Fin 2) ![0, 1] 0 u ∧ ¬IsIDominant (Fin 2) ![0, 1] 1 u ∧
      IsQuantumPositive b2Datum ![0, 1] (pbwProd b2Datum ![0, 1] b2_bipartite 1 L) ∧
      (monomial u_off : QuantumX b2Datum ![0, 1]) *
          screeningGen b2Datum ![0, 1] b2_bipartite 1 1 (by decide) =
        (T (-4) : LaurentPolynomial ℤ) •
          (screeningGen b2Datum ![0, 1] b2_bipartite 1 1 (by decide) * monomial u_off) := by
  intro x0 x1 u L u_off
  have hne : x0 ≠ x1 := fun h ↦ by
    have hc := congrArg (fun z : hDynkin0 (Fin 2) ![0, 1] ↦ z.1.1) h
    simp only [x0, x1, hDynkin0.mk_fst] at hc; exact absurd hc (by decide)
  refine ⟨fun x hx ↦ ?_, fun h ↦ ?_, isQuantumPositive_pbwProd b2Datum ![0, 1] b2_bipartite 1 L, ?_⟩
  · have h2 : x1 ≠ x := fun h ↦ by
      have hc := congrArg (fun z : hDynkin0 (Fin 2) ![0, 1] ↦ z.1.1) h
      simp only [x1, hDynkin0.mk_fst, hx] at hc; exact absurd hc (by decide)
    dsimp only [u]; rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply,
      ite_eq_right h2]; split_ifs <;> omega
  · have h1 := h x1 (by simp only [x1, hDynkin0.mk_fst])
    dsimp only [u] at h1
    rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right hne, Finsupp.single_eq_same] at h1
    omega
  · have hoff : ∀ x ∈ u_off.support, x.1.1 ≠ (1 : Fin 2) := fun x hx h1 ↦ by
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hx), hDynkin0.mk_fst] at h1
      exact absurd h1 (by decide)
    rw [monomial_mul_screeningGen_of_off b2Datum ![0, 1] b2_bipartite hoff 1 (by decide)]
    congr 2; dsimp only [u_off]
    rw [negUcalNForm_single, hDynkin0.mk_fst, hDynkin0.mk_fst, ucalN_b2_zero_two_one_one]; ring

private example :
    let hε : IsBipartiteParity a1Datum ![0] :=
      (isBipartiteParity_iff a1Datum ![0]).mpr fun i j hij _ ↦ absurd (Subsingleton.elim i j) hij
    let h0 : ((0 : ℤ) : ZMod 2) = (![0] : Fin 1 → ZMod 2) 0 := by decide
    let m : DominantMonomial (Fin 1) ![0] := ⟨Finsupp.single (hDynkin0.mk 0 0 h0) 1,
      (mem_dominantMonomialSubmonoid_iff _).mpr fun x ↦ by
        rw [Finsupp.single_apply]; split_ifs <;> omega⟩
    let f : QuantumX a1Datum ![0] :=
      (T 1 : LaurentPolynomial ℤ) • screeningGen a1Datum ![0] hε 0 0 h0
    IsFqBasisElem b2Datum ![0, 1] b2_bipartite 0 (1 : QuantumX b2Datum ![0, 1]) ∧
      IsFqBasisElem a1Datum ![0] hε m f ∧ IsQuantumPositive a1Datum ![0] f := by
  intro hε h0 m f
  refine ⟨isFqBasisElem_zero_one b2Datum ![0, 1] b2_bipartite, ⟨?_, ?_, ?_⟩,
    IsQuantumPositive.smul (IsPositive.T 1) (isQuantumPositive_screeningGen a1Datum ![0] hε 0 0 h0)⟩
  · rw [frakKq_def, Algebra.mem_iInf]; intro i; rw [Subsingleton.elim i 0]
    exact (frakKiq a1Datum ![0] hε 0).smul_mem
      (by rw [frakKiq_def]; exact Algebra.subset_adjoin (Or.inl ⟨0, h0, rfl⟩)) _
  · dsimp only [f]; rw [barInvMonomial_def, LinearMap.map_smul, LinearMap.map_smul,
      (screeningGen_triangular a1Datum ![0] hε 0 0 h0).2, coeff_monomial_self]
    congr 2; dsimp only [m]
    rw [Finsupp.sum_single_index (mul_zero _), hDynkin0.mk_fst, a1Datum_symmetrizer]; ring
  · intro u hu; dsimp only [f] at hu
    have hx := (mul_ne_zero_iff.mp (by rwa [LinearMap.map_smul, smul_eq_mul] at hu)).2
    rw [screeningGen_def, mul_add, mul_one, tX_def, barInvMonomial_def, mul_smul_comm,
      mul_smul_comm, monomial_mul_monomial, laurentTUnit_zpow_val, smul_smul, smul_smul, ← T_add,
      ← T_add] at hx
    simp only [map_add, LinearMap.map_smul, coeff_monomial, smul_eq_mul] at hx
    by_cases h1 : Finsupp.single (hDynkin0.mk 0 0 h0) (1 : ℤ) = u.1
    · exact Subtype.ext h1.symm
    · rw [ite_eq_right h1, zero_add] at hx; split_ifs at hx with h2
      · have hp' : ((0 + 1 + 1 : ℤ) : ZMod 2) = (![0] : Fin 1 → ZMod 2) 0 := by decide
        have hval := (mem_dominantMonomialSubmonoid_iff _).mp u.2 (hDynkin0.mk 0 2 hp')
        rw [← h2] at hval; simp only [Finsupp.add_apply, Finsupp.neg_apply, scrBExp_apply,
          Finsupp.single_apply, Subtype.ext_iff, hDynkin0.mk_fst] at hval; norm_num at hval
      · simp at hx

private example :
    let p : LaurentPolynomial ℤ := T (-1)
    let m₀ : DominantMonomial (Fin 2) ![0, 1] := ⟨Finsupp.single (hDynkin0.mk 1 1 (by decide)) 2,
      (mem_dominantMonomialSubmonoid_iff _).mpr fun x ↦ by
        rw [Finsupp.single_apply]; split_ifs <;> omega⟩
    let m₁ : DominantMonomial (Fin 2) ![0, 1] :=
      ⟨Finsupp.single (hDynkin0.mk 0 0 (by decide)) 1 +
          Finsupp.single (hDynkin0.mk 0 2 (by decide)) 1,
        (mem_dominantMonomialSubmonoid_iff _).mpr fun x ↦ by
          rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]; split_ifs <;> omega⟩
    let E : DominantMonomial (Fin 2) ![0, 1] → QuantumX b2Datum ![0, 1] := fun u ↦
      if u = m₁ then barInvMonomial b2Datum ![0, 1] m₁.1 - p • barInvMonomial b2Datum ![0, 1] m₀.1
      else barInvMonomial b2Datum ![0, 1] u.1
    IsStrictlyNegLaurent p ∧ p ≠ 0 ∧
      IsCanonicalBasisElem b2Datum ![0, 1] b2_bipartite E m₁ (barInvMonomial b2Datum ![0, 1] m₁.1) ∧
      IsRealQuantumElem b2Datum ![0, 1]
        ((T 2 : LaurentPolynomial ℤ) • barInvMonomial b2Datum ![0, 1] m₁.1)
        (barInvMonomial b2Datum ![0, 1] (2 • m₁.1)) := by
  intro p m₀ m₁ E
  have hm_ne : m₀ ≠ m₁ := fun h ↦ by
    have h0 := congrArg
      (fun u : DominantMonomial (Fin 2) ![0, 1] ↦ u.1 (hDynkin0.mk 0 0 (by decide))) h
    dsimp only [m₀, m₁] at h0; simp only [Finsupp.add_apply, Finsupp.single_apply,
      Subtype.ext_iff, hDynkin0.mk_fst, Prod.mk.injEq] at h0; norm_num at h0
  have hp_neg : IsStrictlyNegLaurent p := fun k hk ↦ by
    dsimp only [p]; rw [T_apply, ite_eq_right (by omega)]
  have hp_nz : p ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun q : LaurentPolynomial ℤ ↦ q.coeff (-1)) h0
    dsimp only [p] at hc; simp at hc
  have hle : nakajimaLE b2Datum ![0, 1] b2_bipartite m₀.1 m₁.1 := by
    rw [nakajimaLE_iff, scrBSubmonoid_def]
    refine AddSubmonoid.subset_closure ⟨0, 1, by decide, ?_⟩
    ext x; dsimp only [m₁, m₀]; rw [Finsupp.sub_apply, Finsupp.add_apply, scrBExp_apply]
    simp only [Finsupp.single_apply, Subtype.ext_iff, hDynkin0.mk_fst, b2Datum_cartan]
    rcases x with ⟨⟨j, s⟩, hj⟩; fin_cases j <;> simp <;> split_ifs <;> omega
  refine ⟨hp_neg, hp_nz, ⟨barAnti_barInvMonomial b2Datum ![0, 1] m₁.1, {m₀}, fun _ ↦ p,
    fun u hu ↦ (Finset.mem_singleton.mp hu) ▸ ⟨hle, hm_ne⟩, fun _ _ ↦ hp_neg, ?_⟩, ⟨4, ?_⟩⟩
  · dsimp only [E]; rw [ite_eq_left rfl, Finset.sum_singleton, ite_eq_right hm_ne]; abel
  · rw [smul_pow, sq (T 2), ← T_add, show (2 : ℤ) + 2 = 4 by rfl]; congr 1
    have hsum : (m₁.1 + m₁.1).sum (fun a n ↦ (b2Datum.symmetrizer a.1.1 : ℤ) * n) =
        m₁.1.sum (fun a n ↦ (b2Datum.symmetrizer a.1.1 : ℤ) * n) +
          m₁.1.sum (fun a n ↦ (b2Datum.symmetrizer a.1.1 : ℤ) * n) :=
      Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _)
    rw [sq, barInvMonomial_def, barInvMonomial_def, smul_mul_assoc, mul_smul_comm,
      monomial_mul_monomial, (isAlternatingForm_negUcalNForm b2Datum ![0, 1]) m₁.1, neg_zero,
      zpow_zero, Units.val_one, one_smul, smul_smul, ← T_add, two_nsmul, hsum]

end NonVacuity

end PaperLib.QuantizedCartan
