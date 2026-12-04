/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Approximation.PadeDeterminant

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Exact Padé Determinants for Rational Series and Pole-Clearing Lower Bounds

This module proves exact determinantal identities for reduced rational power series
`A * B⁻¹` and asymptotic lower bounds on `‖det A_m^{(q)}(g)‖` under meromorphic-plus-analytic
decompositions `g = A * B⁻¹ + h`, under standard Lean axioms:

1. `PaperLib.PowerSeries.det_padeAMatrix_rational_ne_zero`: nonvanishing of
   `(padeAMatrix a_r m q).det` for every `m` with `q ≤ m + 1` when
   `B = ∏ i, (1 - lam i * X)`, `deg A < q`, and `IsCoprime A B`.
2. `PaperLib.PowerSeries.padeDenPoly_rational_eq` &
   `PaperLib.PowerSeries.det_padeAMatrix_succ_rational_eq`: exact recovery
   `padeDenPoly a_r m q = B` and the step recurrence
   `det A_{m+1}^{(q)}(r) = (∏ i, lam i) * det A_m^{(q)}(r)`.
3. `PaperLib.PowerSeries.norm_det_padeAMatrix_rational_eq`: exact geometric growth
   `‖det A_m^{(q)}(r)‖ = c * (∏ i, ‖lam i‖)^m` (`c > 0`, `q ≤ m`).
4. `PaperLib.PowerSeries.norm_det_padeAMatrix_q_lower`: when `g = A * B⁻¹ + h_ser` with
   `1 < ‖lam i‖` antitone and `‖h_ser.coeff n‖ = O((1 + ε)^n)` for every `ε > 0`, there exist
   `c > 0` and `M₀ : ℕ` with `c * (∏ i, ‖lam i‖)^m ≤ ‖det A_m^{(q)}(g)‖` for all `m ≥ M₀`.

## Main results

* `PaperLib.PowerSeries.det_padeAMatrix_rational_ne_zero`
* `PaperLib.PowerSeries.padeDenPoly_rational_eq`
* `PaperLib.PowerSeries.det_padeAMatrix_succ_rational_eq`
* `PaperLib.PowerSeries.norm_det_padeAMatrix_rational_eq`
* `PaperLib.PowerSeries.norm_det_padeAMatrix_q_lower`

## References

* A. Edrei, *Angular distribution of the zeros of Padé polynomials*, J. Approx. Theory **24**
  (1978), no. 3, 251–265.
* G. A. Baker, Jr. and P. Graves-Morris, *Padé Approximants*, 2nd ed., Encyclopedia of Mathematics
  and its Applications **59**, Cambridge University Press, 1996.
-/

public section

open scoped Matrix Polynomial PowerSeries

open PaperLib PowerSeries

namespace PaperLib.PowerSeries

private lemma coeff_sum_monomial_fin_rat {R : Type*} [CommRing R] {N : ℕ} (v : Fin N → R)
    (k : ℕ) :
    (∑ j : Fin N, Polynomial.monomial (j : ℕ) (v j)).coeff k =
      if hk : k < N then v ⟨k, hk⟩ else 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply]
  by_cases hk : k < N
  · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj; exact ite_eq_right (fun h ↦ hj (Fin.ext h))
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right hk]
    exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)

private lemma coeff_last_prod_one_sub_C_mul_X {R : Type*} [CommRing R] :
    ∀ {q : ℕ} (lam : Fin q → R),
      (∏ i : Fin q, (1 - Polynomial.C (lam i) * Polynomial.X)).coeff q =
        (-1 : R) ^ q * ∏ i : Fin q, lam i
  | 0, _ => by simp
  | q + 1, lam => by
    have hdeg_le :
        (∏ i : Fin q, (1 - Polynomial.C (lam i.castSucc) * Polynomial.X)).natDegree ≤ q :=
      (Polynomial.natDegree_prod_le _ _).trans (by
        refine (Finset.sum_le_sum fun i _ ↦ (Polynomial.natDegree_sub_le _ _).trans
          (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans
            Polynomial.natDegree_X_le))).trans (by simp))
    rw [Fin.prod_univ_castSucc, mul_sub, mul_one, Polynomial.coeff_sub,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdeg_le), zero_sub,
      ← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
      coeff_last_prod_one_sub_C_mul_X (fun i ↦ lam i.castSucc), pow_succ',
      Fin.prod_univ_castSucc]
    ring

private lemma natDegree_prod_one_sub_C_mul_X_ring {K : Type*} [Field K] {q : ℕ}
    {lam : Fin q → K} (hlam : ∀ i : Fin q, lam i ≠ 0) :
    (∏ i : Fin q, (1 - Polynomial.C (lam i) * Polynomial.X)).natDegree = q := by
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin q)),
      (1 - Polynomial.C (lam i) * Polynomial.X) ≠ 0 := fun i _ h ↦ by
    have h0 := congrArg (fun p : K[X] ↦ p.eval 0) h; simp at h0
  rw [Polynomial.natDegree_prod _ _ hne]
  have hdeg : ∀ i : Fin q, (1 - Polynomial.C (lam i) * Polynomial.X).natDegree = 1 := fun i ↦ by
    have hform : 1 - Polynomial.C (lam i) * Polynomial.X =
        Polynomial.C (-lam i) * Polynomial.X + Polynomial.C 1 := by
      rw [map_neg, neg_mul, sub_eq_add_neg, add_comm, map_one]
    rw [hform, Polynomial.natDegree_add_C,
      Polynomial.natDegree_C_mul_X _ (neg_ne_zero.mpr (hlam i))]
  simp [hdeg]

/-- For a reduced rational series `r = A * B⁻¹` with `B = ∏ i, (1 - lam i * X)` (`lam i ≠ 0`),
`deg A < q` (or `q = 0, A = 0`), and `IsCoprime A B`, the Toeplitz matrix `A_m^{(q)}(r)` is
nonsingular for every `m` with `q ≤ m + 1`. -/
theorem det_padeAMatrix_rational_ne_zero {K : Type*} [Field K] {q m : ℕ}
    {lam : Fin q → K} (hlam : ∀ i : Fin q, lam i ≠ 0) {A B : K[X]}
    (hB : B = ∏ i : Fin q, (1 - Polynomial.C (lam i) * Polynomial.X))
    (hA : (q = 0 ∧ A = 0) ∨ (1 ≤ q ∧ A.natDegree < q))
    (hcop : IsCoprime A B) (hm : q ≤ m + 1) :
    (padeAMatrix (fun j ↦ ((A : K⟦X⟧) * (B : K⟦X⟧)⁻¹).coeff j) m q).det ≠ 0 := by
  by_cases hq0 : q = 0
  · subst hq0; simp
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
  have hA_deg : A.natDegree < q := hA.elim (fun h ↦ absurd h.1 hq0) And.right
  have hB_eval0 : B.eval 0 = 1 := by simp [hB, Polynomial.eval_prod]
  have hB_deg : B.natDegree = q := hB ▸ natDegree_prod_one_sub_C_mul_X_ring hlam
  have hB_ne : B ≠ 0 := fun h ↦ by
    have := hB_eval0; rw [h, Polynomial.eval_zero] at this; exact zero_ne_one this
  let r_ser : K⟦X⟧ := (A : K⟦X⟧) * (B : K⟦X⟧)⁻¹
  let a_r : ℕ → K := fun j ↦ r_ser.coeff j
  have ha_mk : mk a_r = r_ser := PowerSeries.ext fun j ↦ PowerSeries.coeff_mk j _
  intro hdet0
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let qVec : Fin (q + 1) → K := Fin.cons 0 v
  let Q : K[X] := ∑ j : Fin (q + 1), Polynomial.monomial (j : ℕ) (qVec j)
  have hQ_deg : Q.natDegree ≤ q := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    dsimp [Q]; rw [coeff_sum_monomial_fin_rat, dite_eq_right (by omega)]
  have hQ_coeff : ∀ j : Fin (q + 1), Q.coeff (j : ℕ) = qVec j := fun j ↦ by
    dsimp [Q]; rw [coeff_sum_monomial_fin_rat, dite_eq_left j.isLt]
  have hQ_eval0 : Q.eval 0 = 0 := by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hQ_coeff 0
  have hQ_ne : Q ≠ 0 := fun h ↦ hv_ne (funext fun j ↦ by
    have hj := hQ_coeff j.succ; rw [h, Polynomial.coeff_zero] at hj; exact hj.symm)
  have hT_mul : padeTMatrix a_r m q *ᵥ qVec = 0 := by
    ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, show qVec 0 = 0 from rfl,
      mul_zero, zero_add]
    have hsum : (∑ j : Fin q, padeTMatrix a_r m q i j.succ * qVec j.succ) =
        (padeAMatrix a_r m q *ᵥ v) i := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← padeTMatrix_submatrix_succ]; rfl
    rw [hsum, hv_mul, Pi.zero_apply]
  let P : K[X] := ∑ i : Fin (m + 1),
    Polynomial.monomial (i : ℕ) ((padeCMatrix a_r m q *ᵥ qVec) i)
  have hP_deg : P.natDegree ≤ m := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    dsimp [P]; rw [coeff_sum_monomial_fin_rat, dite_eq_right (by omega)]
  have hC_mul : padeCMatrix a_r m q *ᵥ qVec = fun i : Fin (m + 1) ↦ P.coeff i :=
    funext fun i ↦ by dsimp [P]; rw [coeff_sum_monomial_fin_rat, dite_eq_left i.isLt]
  have hQ_vec : (fun j : Fin (q + 1) ↦ Q.coeff (j : ℕ)) = qVec := funext hQ_coeff
  have hvan := (coeff_mul_mk_sub_eq_zero_iff_mulVec a_r hP_deg hQ_deg).mpr
    ⟨hQ_vec ▸ hC_mul, hQ_vec ▸ hT_mul⟩
  have hB_coeff0 : constantCoeff (B : K⟦X⟧) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero,
      hB_eval0]
    exact one_ne_zero
  have hBr : (B : K⟦X⟧) * r_ser = (A : K⟦X⟧) := by
    dsimp [r_ser]; rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hB_coeff0, mul_one]
  let R : K[X] := Q * A - B * P
  have hR_coe : (R : K⟦X⟧) = (B : K⟦X⟧) * ((Q : K⟦X⟧) * mk a_r - (P : K⟦X⟧)) := by
    dsimp [R]; rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul, ha_mk, mul_sub,
      mul_left_comm (B : K⟦X⟧) (Q : K⟦X⟧) r_ser, hBr, mul_comm (Q : K⟦X⟧) (A : K⟦X⟧)]
  have hR_coeff : ∀ k < m + q + 1, R.coeff k = 0 := fun k hk ↦ by
    rw [← Polynomial.coeff_coe R k, hR_coe, PowerSeries.coeff_mul]
    exact Finset.sum_eq_zero fun x hx ↦ by
      rw [Finset.mem_antidiagonal] at hx; rw [hvan x.2 (by omega), mul_zero]
  have hR_deg : R.natDegree ≤ m + q := (Polynomial.natDegree_sub_le _ _).trans (max_le
    (Polynomial.natDegree_mul_le.trans (by omega))
    (Polynomial.natDegree_mul_le.trans (by rw [hB_deg]; omega)))
  have hR_zero : R = 0 := by
    ext k; by_cases hk : k ≤ R.natDegree
    · exact hR_coeff k (by omega)
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨c, hc⟩ := hcop.symm.dvd_of_dvd_mul_right ⟨P, sub_eq_zero.mp hR_zero⟩
  have hc_ne : c ≠ 0 := fun h ↦ hQ_ne (by rw [hc, h, mul_zero])
  have hc_deg : c.natDegree = 0 := by
    have hq_eq : Q.natDegree = q + c.natDegree := by
      rw [hc, Polynomial.natDegree_mul hB_ne hc_ne, hB_deg]
    omega
  have hc_eval0 : c.eval 0 ≠ 0 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hc_deg, Polynomial.eval_C]
    intro h0; exact hc_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hc_deg, h0, map_zero])
  exact hc_eval0 (by rwa [hc, Polynomial.eval_mul, hB_eval0, one_mul] at hQ_eval0)

/-- Exact identity `padeDenPoly a_r m q = B` for a reduced rational series `A * B⁻¹` when
`q ≤ m + 1`. -/
theorem padeDenPoly_rational_eq {K : Type*} [Field K] {q m : ℕ}
    {lam : Fin q → K} (hlam : ∀ i : Fin q, lam i ≠ 0) {A B : K[X]}
    (hB : B = ∏ i : Fin q, (1 - Polynomial.C (lam i) * Polynomial.X))
    (hA : (q = 0 ∧ A = 0) ∨ (1 ≤ q ∧ A.natDegree < q))
    (hcop : IsCoprime A B) (hm : q ≤ m + 1) :
    padeDenPoly (fun j ↦ ((A : K⟦X⟧) * (B : K⟦X⟧)⁻¹).coeff j) m q = B := by
  let r_ser : K⟦X⟧ := (A : K⟦X⟧) * (B : K⟦X⟧)⁻¹
  let a_r : ℕ → K := fun j ↦ r_ser.coeff j
  have ha_mk : mk a_r = r_ser := PowerSeries.ext fun j ↦ PowerSeries.coeff_mk j _
  have hdet := det_padeAMatrix_rational_ne_zero hlam hB hA hcop hm
  have hB_eval0 : B.eval 0 = 1 := by simp [hB, Polynomial.eval_prod]
  have hB_coeff0 : constantCoeff (B : K⟦X⟧) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero,
      hB_eval0]
    exact one_ne_zero
  have hBr : (B : K⟦X⟧) * r_ser = (A : K⟦X⟧) := by
    dsimp [r_ser]; rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hB_coeff0, mul_one]
  have hA_deg : A.natDegree ≤ m := by
    rcases hA with ⟨rfl, rfl⟩ | ⟨_, h⟩
    · simp
    · omega
  have hB_deg : B.natDegree ≤ q := by
    by_cases hq0 : q = 0
    · subst hq0; subst hB; simp
    · exact (hB ▸ natDegree_prod_one_sub_C_mul_X_ring hlam).le
  have hFrob : IsFrobeniusPadeApprox (mk a_r) m q A B := ⟨hA_deg, hB_deg, fun h ↦ by
    have := hB_eval0; rw [h, Polynomial.eval_zero] at this; exact zero_ne_one this,
    fun k _ ↦ by rw [ha_mk, hBr, sub_self, map_zero]⟩
  have huniq := eq_smul_padeDenPoly_of_isFrobeniusPadeApprox hdet hFrob
  rw [hB_eval0, one_smul] at huniq
  exact huniq.symm

/-- Exact step relation `det A_{m+1}^{(q)} = (∏ i, lam i) * det A_m^{(q)}` for rational series.
-/
theorem det_padeAMatrix_succ_rational_eq {K : Type*} [Field K] {q m : ℕ}
    {lam : Fin q → K} (hlam : ∀ i : Fin q, lam i ≠ 0) {A B : K[X]}
    (hB : B = ∏ i : Fin q, (1 - Polynomial.C (lam i) * Polynomial.X))
    (hA : (q = 0 ∧ A = 0) ∨ (1 ≤ q ∧ A.natDegree < q))
    (hcop : IsCoprime A B) (hm : q ≤ m + 1) :
    (padeAMatrix (fun j ↦ ((A : K⟦X⟧) * (B : K⟦X⟧)⁻¹).coeff j) (m + 1) q).det =
      (∏ i : Fin q, lam i) *
        (padeAMatrix (fun j ↦ ((A : K⟦X⟧) * (B : K⟦X⟧)⁻¹).coeff j) m q).det := by
  have hdet := det_padeAMatrix_rational_ne_zero hlam hB hA hcop hm
  have hcoeff := congrArg (fun p : K[X] ↦ p.coeff q)
    (padeDenPoly_rational_eq hlam hB hA hcop hm)
  rw [coeff_n_padeDenPoly] at hcoeff
  conv_rhs at hcoeff => rw [hB]
  rw [coeff_last_prod_one_sub_C_mul_X] at hcoeff
  have hsign : (-1 : K) ^ q ≠ 0 := pow_ne_zero q (neg_ne_zero.mpr one_ne_zero)
  exact mul_left_cancel₀ hsign (by linear_combination (div_eq_iff hdet).mp hcoeff)

/-- Exact closed form for `‖(padeAMatrix a_r m q).det‖` over any `[NormedField K]` when
`q ≤ m`. -/
theorem norm_det_padeAMatrix_rational_eq {K : Type*} [NormedField K] {q : ℕ}
    {lam : Fin q → K} (hlam : ∀ i : Fin q, lam i ≠ 0) {A B : K[X]}
    (hB : B = ∏ i : Fin q, (1 - Polynomial.C (lam i) * Polynomial.X))
    (hA : (q = 0 ∧ A = 0) ∨ (1 ≤ q ∧ A.natDegree < q)) (hcop : IsCoprime A B) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, q ≤ m →
      ‖(padeAMatrix (fun j ↦ ((A : K⟦X⟧) * (B : K⟦X⟧)⁻¹).coeff j) m q).det‖ =
        c * (∏ i : Fin q, ‖lam i‖) ^ m := by
  let a_r : ℕ → K := fun j ↦ ((A : K⟦X⟧) * (B : K⟦X⟧)⁻¹).coeff j
  have hdet_q : (padeAMatrix a_r q q).det ≠ 0 :=
    det_padeAMatrix_rational_ne_zero hlam hB hA hcop (Nat.le_succ q)
  have hpi_ne : (∏ i : Fin q, ‖lam i‖) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ norm_ne_zero_iff.mpr (hlam i)
  have hpi_pos : 0 < ∏ i : Fin q, ‖lam i‖ :=
    Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr (hlam i)
  refine ⟨‖(padeAMatrix a_r q q).det‖ / (∏ i : Fin q, ‖lam i‖) ^ q,
    div_pos (norm_pos_iff.mpr hdet_q) (pow_pos hpi_pos q), fun m hm ↦ ?_⟩
  have hdet_pow : ∀ s : ℕ,
      (padeAMatrix a_r (q + s) q).det = (∏ i : Fin q, lam i) ^ s * (padeAMatrix a_r q q).det := by
    intro s; induction s with
    | zero => simp
    | succ s ih =>
      rw [← add_assoc, det_padeAMatrix_succ_rational_eq hlam hB hA hcop (by omega), ih, pow_succ']
      ring
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [hdet_pow s, norm_mul, norm_pow, norm_prod, pow_add]
  field_simp [hpi_ne]

private lemma det_add_eq_sum_row_subset {R : Type*} [CommRing R] {q : ℕ}
    (A B : Matrix (Fin q) (Fin q) R) :
    (A + B).det = ∑ S : Finset (Fin q),
      (Matrix.of fun i j : Fin q ↦ if i ∈ S then A i j else B i j).det := by
  simp only [Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin q),
      (∏ j : Fin q, (A + B) (σ j) j) = ∑ S : Finset (Fin q),
        ∏ j : Fin q, if σ j ∈ S then A (σ j) j else B (σ j) j := fun σ ↦ by
    have hcomp : (∏ j : Fin q, (A + B) (σ j) j) =
        ∏ i : Fin q, (A i (σ.symm i) + B i (σ.symm i)) := by
      rw [← Equiv.prod_comp σ.symm (fun j ↦ (A + B) (σ j) j)]
      simp only [Equiv.apply_symm_apply, Matrix.add_apply]
    rw [hcomp]
    have hadd : (∏ i : Fin q, (A i (σ.symm i) + B i (σ.symm i))) =
        ∑ S ∈ (Finset.univ : Finset (Fin q)).powerset,
          ∏ i : Fin q, if i ∈ S then A i (σ.symm i) else B i (σ.symm i) := by
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
      congr 1; congr 1
      ext i; simp [Finset.mem_sdiff]
    rw [hadd, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← Equiv.prod_comp σ.symm (fun j ↦ if σ j ∈ S then A (σ j) j else B (σ j) j)]
    simp only [Equiv.apply_symm_apply]
  simp_rw [hterm, Finset.smul_sum]
  exact Finset.sum_comm

private lemma norm_coeff_poly_mul_le {K : Type*} [NormedField K] (P : K[X]) {a : ℕ → K}
    {C β : ℝ} (hC : 0 ≤ C) (hβ : 1 ≤ β) (ha : ∀ n, ‖a n‖ ≤ C * β ^ n) (n : ℕ) :
    ‖((P : K⟦X⟧) * mk a).coeff n‖ ≤ (P.l1Norm * C) * β ^ n := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [Polynomial.coeff_coe, coeff_mk]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ‖P.coeff k * a (n - k)‖ ≤ ‖P.coeff k‖ * (C * β ^ n) := fun k _ ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      ((ha (n - k)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hβ (Nat.sub_le n k)) hC))
      (norm_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hsum : (∑ k ∈ Finset.range (n + 1), ‖P.coeff k‖) ≤ P.l1Norm := by
    rw [Polynomial.l1Norm_eq_sum_support, ← Finset.sum_filter_of_ne (p := (· ∈ P.support))
      fun k _ hk ↦ Polynomial.mem_support_iff.mpr (norm_ne_zero_iff.mp hk)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hk ↦ (Finset.mem_filter.mp hk).2)
      fun _ _ _ ↦ norm_nonneg _
  exact (mul_le_mul_of_nonneg_right hsum
    (mul_nonneg hC (pow_nonneg (zero_le_one.trans hβ) n))).trans_eq (by ring)

private lemma mul_padeAMatrix_eq_coeff {K : Type*} [Field K] {q m : ℕ} (hm : q ≤ m)
    (b : ℕ → K) (B_row : Fin q → K[X])
    (hdeg : ∀ i : Fin q, (B_row i).natDegree ≤ (i : ℕ)) :
    let L : Matrix (Fin q) (Fin q) K :=
      Matrix.of fun i r ↦ if (r : ℕ) ≤ (i : ℕ) then (B_row i).coeff ((i : ℕ) - (r : ℕ)) else 0
    ∀ i j : Fin q, (L * padeAMatrix b m q) i j =
      ((B_row i : K⟦X⟧) * mk b).coeff (m + (i : ℕ) - (j : ℕ)) := by
  intro L i j
  let N := m + (i : ℕ) - (j : ℕ)
  have hiN : (i : ℕ) ≤ N := by omega
  rw [Matrix.mul_apply, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  dsimp only
  have h1 : (∑ t ∈ Finset.range (N + 1), (B_row i : K⟦X⟧).coeff t * (mk b).coeff (N - t)) =
      ∑ t ∈ Finset.range ((i : ℕ) + 1), (B_row i).coeff t * b (N - t) := by
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hiN))]
    · exact Finset.sum_congr rfl fun t _ ↦ by rw [Polynomial.coeff_coe, coeff_mk]
    · intro t _ hti; rw [Finset.mem_range] at hti
      rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (hdeg i) (not_lt.mp hti)), zero_mul]
  rw [h1, ← Fin.sum_univ_eq_sum_range]
  have h2 : (∑ r : Fin q, L i r * padeAMatrix b m q r j) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin q ↦ (r : ℕ) ≤ (i : ℕ)),
        (B_row i).coeff ((i : ℕ) - (r : ℕ)) * b (m + (r : ℕ) - (j : ℕ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun r : Fin q ↦ (r : ℕ) ≤ (i : ℕ))]
    have h0 : ∑ r ∈ Finset.univ.filter (fun r : Fin q ↦ ¬ (r : ℕ) ≤ (i : ℕ)),
        L i r * padeAMatrix b m q r j = 0 := Finset.sum_eq_zero fun r hr ↦ by
      dsimp [L]
      rw [ite_eq_right (Finset.mem_filter.mp hr).2, zero_mul]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hri : (r : ℕ) ≤ (i : ℕ) := (Finset.mem_filter.mp hr).2
    have hnn : (0 : ℤ) ≤ (m : ℤ) + (r : ℕ) - (j : ℕ) := by omega
    have hnat : ((m : ℤ) + (r : ℕ) - (j : ℕ)).toNat = m + (r : ℕ) - (j : ℕ) := by omega
    dsimp [L]
    rw [ite_eq_left hri, seqCoeff_of_nonneg b hnn, hnat]
  rw [h2]
  refine Finset.sum_bij (fun r hr ↦ ⟨(i : ℕ) - (r : ℕ), by
    have := (Finset.mem_filter.mp hr).2; omega⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun r₁ hr₁ r₂ hr₂ heq ↦ by
      have h1 := (Finset.mem_filter.mp hr₁).2; have h2 := (Finset.mem_filter.mp hr₂).2
      have hval := congrArg Fin.val heq; ext; dsimp at hval; omega)
    (fun t _ ↦ ⟨⟨(i : ℕ) - (t : ℕ), by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.sub_le _ _⟩, by ext; dsimp; omega⟩)
    fun r hr ↦ by
      have hri := (Finset.mem_filter.mp hr).2
      have hsub : N - ((i : ℕ) - (r : ℕ)) = m + (r : ℕ) - (j : ℕ) := by dsimp [N]; omega
      simp [hsub]

/-- Asymptotic lower bound on `‖det A_m^{(q)}(g)‖` when `g = A * B⁻¹ + h_ser` has `q` poles
`lam` (`1 < ‖lam i‖`, `‖lam i‖` antitone) and `h_ser` has subexponential coefficient growth
`(1 + ε)^n` for every `ε > 0`. -/
theorem norm_det_padeAMatrix_q_lower {K : Type*} [NormedField K] {g h_ser : K⟦X⟧} {q : ℕ}
    {lam : Fin q → K} (hlam_anti : ∀ i j : Fin q, i ≤ j → ‖lam j‖ ≤ ‖lam i‖)
    (hlam_gt1 : ∀ i : Fin q, 1 < ‖lam i‖) {A B : K[X]}
    (hB : B = ∏ i : Fin q, (1 - Polynomial.C (lam i) * Polynomial.X))
    (hA : (q = 0 ∧ A = 0) ∨ (1 ≤ q ∧ A.natDegree < q)) (hcop : IsCoprime A B)
    (hg : g = (A : K⟦X⟧) * (B : K⟦X⟧)⁻¹ + h_ser)
    (hh : ∀ ε > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖h_ser.coeff n‖ ≤ C * (1 + ε) ^ n) :
    ∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℕ, ∀ m ≥ M₀,
      c * (∏ i : Fin q, ‖lam i‖) ^ m ≤ ‖(padeAMatrix (fun j ↦ g.coeff j) m q).det‖ := by
  by_cases hq0 : q = 0
  · subst hq0; exact ⟨1, one_pos, 0, fun m _ ↦ by simp⟩
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
  have hlam_ne : ∀ i : Fin q, lam i ≠ 0 := fun i h ↦ by
    have := hlam_gt1 i; rw [h, norm_zero] at this; linarith
  let r_ser : K⟦X⟧ := (A : K⟦X⟧) * (B : K⟦X⟧)⁻¹
  let a_r : ℕ → K := fun j ↦ r_ser.coeff j
  let a_h : ℕ → K := fun j ↦ h_ser.coeff j
  let a_g : ℕ → K := fun j ↦ g.coeff j
  obtain ⟨c_r, hc_r_pos, hc_r_eq⟩ := norm_det_padeAMatrix_rational_eq hlam_ne hB hA hcop
  let μ : ℝ := ‖lam ⟨q - 1, Nat.sub_lt hq1 zero_lt_one⟩‖
  have hμ1 : 1 < μ := hlam_gt1 _
  have hμ_le : ∀ i : Fin q, μ ≤ ‖lam i‖ := fun i ↦
    hlam_anti i ⟨q - 1, Nat.sub_lt hq1 zero_lt_one⟩ (Nat.le_sub_one_of_lt i.isLt)
  have ht_q : Filter.Tendsto (fun x : ℝ ↦ (1 + x) ^ q) (nhds 0) (nhds 1) := by
    have h1 : Filter.Tendsto (fun x : ℝ ↦ (1 + x) ^ q) (nhds 0) (nhds ((1 + (0 : ℝ)) ^ q)) :=
      (tendsto_const_nhds.add Filter.tendsto_id).pow q
    simpa using h1
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhds_nhds.mp ht_q (μ - 1) (sub_pos.mpr hμ1)
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hε_pow : (1 + ε) ^ q < μ := by
    have hdist := hδ_lt (by rw [Real.dist_eq, sub_zero, abs_of_pos hε]; exact half_lt_self hδ)
    rw [Real.dist_eq] at hdist; linarith [(abs_lt.mp hdist).2]
  let B_row : Fin q → K[X] := fun i ↦
    ∏ t : Fin (i : ℕ), (1 - Polynomial.C (lam ⟨t, t.isLt.trans i.isLt⟩) * Polynomial.X)
  have hB_row_deg : ∀ i : Fin q, (B_row i).natDegree ≤ (i : ℕ) := fun i ↦
    (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun t _ ↦
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))).trans (by simp))
  have hB_row_0 : ∀ i : Fin q, (B_row i).coeff 0 = 1 := fun i ↦ by
    rw [Polynomial.coeff_zero_eq_eval_zero]; simp [B_row, Polynomial.eval_prod]
  let L : Matrix (Fin q) (Fin q) K := Matrix.of fun i r ↦
    if (r : ℕ) ≤ (i : ℕ) then (B_row i).coeff ((i : ℕ) - (r : ℕ)) else 0
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L fun _ _ h ↦ ite_eq_right (not_le_of_gt h)]
    exact Finset.prod_eq_one fun i _ ↦ by simp [L, hB_row_0]
  have hr_bd : ∀ i : Fin q, ∃ C_i : ℝ, 0 ≤ C_i ∧ ∀ n : ℕ,
      ‖((B_row i : K⟦X⟧) * mk a_r).coeff n‖ ≤ C_i * ((1 + ε) * ‖lam i‖) ^ n := by
    intro i
    let L_list : List K := List.ofFn fun t : Fin (q - (i : ℕ)) ↦
      lam ⟨(i : ℕ) + (t : ℕ), by omega⟩
    let C_tail : K[X] := (L_list.map fun ν ↦ 1 - Polynomial.C ν * Polynomial.X).prod
    have hsplit : B = C_tail * B_row i := by
      dsimp [C_tail, L_list, B_row]
      rw [hB, List.map_ofFn, List.prod_ofFn]
      have hprod : (∏ t : Fin q, (1 - Polynomial.C (lam t) * Polynomial.X)) =
          (∏ t : Fin (i : ℕ), (1 - Polynomial.C (lam ⟨t, t.isLt.trans i.isLt⟩) * Polynomial.X)) *
          ∏ t : Fin (q - (i : ℕ)),
            (1 - Polynomial.C (lam ⟨(i : ℕ) + (t : ℕ), by omega⟩) * Polynomial.X) := by
        rw [← Equiv.prod_comp (finCongr (Nat.add_sub_of_le i.isLt.le)), Fin.prod_univ_add]; rfl
      rw [hprod, mul_comm]; rfl
    have hBr : (B : K⟦X⟧) * mk a_r = (A : K⟦X⟧) := by
      have ha_mk : mk a_r = r_ser := PowerSeries.ext fun j ↦ PowerSeries.coeff_mk j _
      have hB_coeff0 : constantCoeff (B : K⟦X⟧) ≠ 0 := by
        rw [← coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]
        simp [hB, Polynomial.eval_prod]
      rw [ha_mk]; dsimp [r_ser]; rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hB_coeff0, mul_one]
    have hmul : (C_tail : K⟦X⟧) * ((B_row i : K⟦X⟧) * mk a_r) = (A : K⟦X⟧) := by
      rw [← mul_assoc, ← Polynomial.coe_mul, ← hsplit, hBr]
    let α := ‖lam i‖; let β := (1 + ε) * α
    have hα1 : 1 < α := hlam_gt1 i
    have hαβ : α < β := lt_mul_of_one_lt_left (zero_lt_one.trans hα1) (lt_add_of_pos_right 1 hε)
    have hA_deg : A.natDegree < q := hA.elim (fun h ↦ absurd h.1 hq0) And.right
    let M_A : ℝ := ∑ k ∈ Finset.range q, ‖A.coeff k‖
    have hMA : 0 ≤ M_A := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hAbd : ∀ n : ℕ, ‖(A : K⟦X⟧).coeff n‖ ≤ M_A * β ^ n := fun n ↦ by
      rw [Polynomial.coeff_coe]
      by_cases hn : n < q
      · exact (Finset.single_le_sum (fun k _ ↦ norm_nonneg (A.coeff k))
          (Finset.mem_range.mpr hn)).trans
          (le_mul_of_one_le_right hMA (one_le_pow₀ (hα1.trans hαβ).le))
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]
        exact mul_nonneg hMA (pow_nonneg (zero_lt_one.trans (hα1.trans hαβ)).le n)
    have hμ_list : ∀ ν ∈ L_list, ‖ν‖ ≤ α := fun ν hν ↦ by
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hν
      exact hlam_anti i ⟨(i : ℕ) + (t : ℕ), by omega⟩ (Nat.le_add_right _ _)
    have hden_pos : 0 < 1 - α / β :=
      sub_pos.mpr ((div_lt_one (zero_lt_one.trans (hα1.trans hαβ))).mpr hαβ)
    exact ⟨M_A * (1 - α / β)⁻¹ ^ L_list.length,
      mul_nonneg hMA (pow_nonneg (inv_nonneg.mpr hden_pos.le) _),
      norm_coeff_le_of_list_prod_one_sub_mul_eq L_list rfl hmul hMA (zero_lt_one.trans hα1).le
        hαβ hμ_list hAbd⟩
  choose C_r hCr_nn hCr_bd using hr_bd
  obtain ⟨C_h0, hCh0_nn, hCh0_bd⟩ := hh ε hε
  let C_h : Fin q → ℝ := fun i ↦ (B_row i).l1Norm * C_h0
  have hCh_bd : ∀ i : Fin q, ∀ n : ℕ,
      ‖((B_row i : K⟦X⟧) * mk a_h).coeff n‖ ≤ C_h i * (1 + ε) ^ n := fun i n ↦
    norm_coeff_poly_mul_le (B_row i) hCh0_nn (by linarith) hCh0_bd n
  let Pi_q : ℝ := ∏ i : Fin q, ‖lam i‖
  have hPi_pos : 0 < Pi_q := Finset.prod_pos fun i _ ↦ zero_lt_one.trans (hlam_gt1 i)
  let θ : ℝ := (1 + ε) ^ q / μ
  have hθ0 : 0 ≤ θ := div_nonneg (pow_nonneg (by linarith) q) (zero_lt_one.trans hμ1).le
  have hθ1 : θ < 1 := (div_lt_one (zero_lt_one.trans hμ1)).mpr hε_pow
  let R_row : Fin q → ℝ := fun i ↦
    max (C_r i * ((1 + ε) * ‖lam i‖) ^ q) (C_h i * (1 + ε) ^ q)
  have hR_nn : ∀ i : Fin q, 0 ≤ R_row i := fun i ↦
    (mul_nonneg (hCr_nn i) (pow_nonneg (by have := hlam_gt1 i; positivity) q)).trans
      (le_max_left _ _)
  let C_err : ℝ := (2 ^ q) * (Nat.factorial q : ℝ) * (∏ i : Fin q, R_row i)
  have hCerr_nn : 0 ≤ C_err := mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
    (Finset.prod_nonneg fun i _ ↦ hR_nn i)
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).const_mul C_err) (c_r / 2) (half_pos hc_r_pos)
  refine ⟨c_r / 2, half_pos hc_r_pos, max q M₁, fun m hm ↦ ?_⟩
  have hqm : q ≤ m := (le_max_left q M₁).trans hm
  have hM1m : M₁ ≤ m := (le_max_right q M₁).trans hm
  let M_r := padeAMatrix a_r m q; let M_h := padeAMatrix a_h m q; let M_g := padeAMatrix a_g m q
  have hMg_eq : M_g = M_r + M_h := Matrix.ext fun i j ↦ by
    have hnn : (0 : ℤ) ≤ (m : ℤ) + (i : ℕ) - (j : ℕ) := by omega
    simp [M_g, M_r, M_h, a_g, a_r, a_h, r_ser, hg, seqCoeff_of_nonneg _ hnn]
  have hdet_g : M_g.det = (L * M_r + L * M_h).det := by
    rw [hMg_eq, ← Matrix.mul_add, Matrix.det_mul, hL_det, one_mul]
  let M_sub : Finset (Fin q) → Matrix (Fin q) (Fin q) K := fun S ↦
    Matrix.of fun i j : Fin q ↦ if i ∈ S then (L * M_r) i j else (L * M_h) i j
  have hMr_det : (M_sub Finset.univ).det = M_r.det := by
    have hmat : M_sub Finset.univ = L * M_r := by ext i j; simp [M_sub]
    rw [hmat, Matrix.det_mul, hL_det, one_mul]
  have hdet_decomp : M_g.det =
      M_r.det + ∑ S ∈ Finset.univ.erase (Finset.univ : Finset (Fin q)), (M_sub S).det := by
    rw [hdet_g, det_add_eq_sum_row_subset,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ Finset.univ), hMr_det]
  have hS_bd : ∀ S ∈ Finset.univ.erase (Finset.univ : Finset (Fin q)),
      ‖(M_sub S).det‖ ≤ (Nat.factorial q : ℝ) * (∏ i : Fin q, R_row i) * θ ^ m * Pi_q ^ m :=
    fun S hS ↦ by
      have hS_ne : S ≠ Finset.univ := (Finset.mem_erase.mp hS).1
      rw [Matrix.det_apply]; refine (norm_sum_le _ _).trans ?_
      have hσ_bd : ∀ σ : Equiv.Perm (Fin q),
          ‖Equiv.Perm.sign σ • ∏ j : Fin q, M_sub S (σ j) j‖ ≤
            (∏ i : Fin q, R_row i) * θ ^ m * Pi_q ^ m := fun σ ↦ by
        have hsign : ∀ x : K, ‖Equiv.Perm.sign σ • x‖ = ‖x‖ := fun x ↦ by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, norm_prod]
        have hfac : ∀ j : Fin q,
            ‖M_sub S (σ j) j‖ ≤
              R_row (σ j) * (if σ j ∈ S then (1 + ε) * ‖lam (σ j)‖ else 1 + ε) ^ m := fun j ↦ by
          have hexp : m + ((σ j : Fin q) : ℕ) - (j : ℕ) ≤ m + q := by omega
          by_cases hmem : σ j ∈ S
          · rw [show M_sub S (σ j) j = (L * M_r) (σ j) j from ite_eq_left hmem,
              ite_eq_left hmem, mul_padeAMatrix_eq_coeff hqm a_r B_row hB_row_deg]
            have hpow : ((1 + ε) * ‖lam (σ j)‖) ^ (m + ((σ j : Fin q) : ℕ) - (j : ℕ)) ≤
                ((1 + ε) * ‖lam (σ j)‖) ^ q * ((1 + ε) * ‖lam (σ j)‖) ^ m := by
              rw [← pow_add]; refine pow_le_pow_right₀ ?_ (by omega)
              have := hlam_gt1 (σ j); nlinarith
            have hbase_nn : 0 ≤ (1 + ε) * ‖lam (σ j)‖ := by
              have := hlam_gt1 (σ j); positivity
            refine (hCr_bd (σ j) _).trans ((mul_le_mul_of_nonneg_left hpow (hCr_nn (σ j))).trans ?_)
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hbase_nn m)
          · rw [show M_sub S (σ j) j = (L * M_h) (σ j) j from ite_eq_right hmem,
              ite_eq_right hmem, mul_padeAMatrix_eq_coeff hqm a_h B_row hB_row_deg]
            have hpow : (1 + ε) ^ (m + ((σ j : Fin q) : ℕ) - (j : ℕ)) ≤
                (1 + ε) ^ q * (1 + ε) ^ m := by
              rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by omega)
            refine (hCh_bd (σ j) _).trans ((mul_le_mul_of_nonneg_left hpow
              (mul_nonneg (B_row (σ j)).l1Norm_nonneg hCh0_nn)).trans ?_)
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (by linarith) m)
        refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hfac j).trans ?_
        rw [Finset.prod_mul_distrib, Equiv.prod_comp σ R_row,
          Equiv.prod_comp σ (fun i ↦ (if i ∈ S then (1 + ε) * ‖lam i‖ else 1 + ε) ^ m),
          Finset.prod_pow]
        have hT_ne : (Finset.univ \ S).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro hemp
          exact hS_ne ((Finset.sdiff_eq_empty_iff_subset.mp hemp).antisymm' (Finset.subset_univ _))
        obtain ⟨i₀, hi₀⟩ := hT_ne
        have hμ_prod : μ ≤ ∏ i ∈ Finset.univ \ S, ‖lam i‖ := by
          have h1 : ∀ s : Finset (Fin q), 1 ≤ ∏ i ∈ s, ‖lam i‖ := fun s ↦ by
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha]
              exact one_le_mul_of_one_le_of_one_le (hlam_gt1 a).le ih
          rw [← Finset.mul_prod_erase (Finset.univ \ S) (fun i ↦ ‖lam i‖) hi₀]
          calc
            μ = μ * 1 := (mul_one μ).symm
            _ ≤ ‖lam i₀‖ * ∏ i ∈ (Finset.univ \ S).erase i₀, ‖lam i‖ :=
              mul_le_mul (hμ_le i₀) (h1 _) zero_le_one (zero_lt_one.trans (hlam_gt1 i₀)).le
        have hbase_le : (∏ i : Fin q, if i ∈ S then (1 + ε) * ‖lam i‖ else 1 + ε) ≤ θ * Pi_q := by
          rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
            ← Finset.sdiff_eq_filter]
          have hfac_eq : (∏ i ∈ S, (1 + ε) * ‖lam i‖) * (∏ _i ∈ Finset.univ \ S, (1 + ε)) =
              (1 + ε) ^ q * (∏ i ∈ S, ‖lam i‖) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, mul_assoc,
              mul_comm (∏ i ∈ S, ‖lam i‖), ← mul_assoc, ← pow_add, add_comm S.card,
              Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_fin]
          rw [hfac_eq, show Pi_q = (∏ i ∈ S, ‖lam i‖) * ∏ i ∈ Finset.univ \ S, ‖lam i‖ from
            (Finset.prod_mul_prod_compl S fun i ↦ ‖lam i‖).symm]
          have hdiv1 : 1 ≤ (∏ i ∈ Finset.univ \ S, ‖lam i‖) / μ :=
            (one_le_div (zero_lt_one.trans hμ1)).mpr hμ_prod
          calc
            (1 + ε) ^ q * ∏ i ∈ S, ‖lam i‖
                = ((1 + ε) ^ q * ∏ i ∈ S, ‖lam i‖) * 1 := (mul_one _).symm
            _ ≤ ((1 + ε) ^ q * ∏ i ∈ S, ‖lam i‖) * ((∏ i ∈ Finset.univ \ S, ‖lam i‖) / μ) :=
              mul_le_mul_of_nonneg_left hdiv1
                (mul_nonneg (pow_nonneg (by linarith) q)
                  (Finset.prod_nonneg fun i _ ↦ norm_nonneg _))
            _ = θ * ((∏ i ∈ S, ‖lam i‖) * ∏ i ∈ Finset.univ \ S, ‖lam i‖) := by
              dsimp [θ]; ring
        have hpow_le : (∏ i : Fin q, if i ∈ S then (1 + ε) * ‖lam i‖ else 1 + ε) ^ m ≤
            (θ * Pi_q) ^ m := pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ by
          split_ifs <;> positivity) hbase_le m
        rw [mul_pow] at hpow_le
        exact (mul_le_mul_of_nonneg_left hpow_le (Finset.prod_nonneg fun i _ ↦ hR_nn i)).trans_eq
          (by ring)
      refine (Finset.sum_le_sum fun σ _ ↦ hσ_bd σ).trans ?_
      simp [Fintype.card_perm, Fintype.card_fin, mul_assoc]
  have hsum_bd :
      ‖∑ S ∈ Finset.univ.erase (Finset.univ : Finset (Fin q)), (M_sub S).det‖ ≤
        (C_err * θ ^ m) * Pi_q ^ m := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hS_bd).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.erase (Finset.univ : Finset (Fin q))).card : ℝ) ≤ (2 : ℝ) ^ q := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_fin])
    have hrest_nn : 0 ≤ (Nat.factorial q : ℝ) * (∏ i : Fin q, R_row i) * θ ^ m * Pi_q ^ m :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (Finset.prod_nonneg fun i _ ↦ hR_nn i)) (pow_nonneg hθ0 m)) (pow_nonneg hPi_pos.le m)
    exact (mul_le_mul_of_nonneg_right hcard hrest_nn).trans_eq (by dsimp [C_err]; ring)
  have hCerr_lt : C_err * θ ^ m < c_r / 2 := by
    have hd := hM₁ m hM1m
    rwa [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg (mul_nonneg hCerr_nn (pow_nonneg hθ0 m))]
      at hd
  have hE_le :
      ‖∑ S ∈ Finset.univ.erase (Finset.univ : Finset (Fin q)), (M_sub S).det‖ ≤
        (c_r / 2) * Pi_q ^ m :=
    hsum_bd.trans (mul_le_mul_of_nonneg_right hCerr_lt.le (pow_nonneg hPi_pos.le m))
  have hrev := norm_sub_le M_g.det
    (∑ S ∈ Finset.univ.erase (Finset.univ : Finset (Fin q)), (M_sub S).det)
  have hMr_sub : M_g.det - ∑ S ∈ Finset.univ.erase (Finset.univ : Finset (Fin q)), (M_sub S).det =
      M_r.det := by rw [hdet_decomp]; ring
  rw [hMr_sub, show ‖M_r.det‖ = c_r * Pi_q ^ m from hc_r_eq m hqm] at hrev
  change c_r / 2 * Pi_q ^ m ≤ ‖M_g.det‖
  linarith

end PaperLib.PowerSeries
