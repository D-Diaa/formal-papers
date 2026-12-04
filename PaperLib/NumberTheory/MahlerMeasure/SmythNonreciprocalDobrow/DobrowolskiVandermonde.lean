/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.FieldTheory.Minpoly.Basic

import Mathlib.Algebra.CharP.Quotient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.NumberField.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.Polynomial.HasseDerivBound
import TauCeti.LinearAlgebra.Matrix.ConfluentVandermonde

/-!
# Confluent Vandermonde Prime Bounds and Logarithmic Monotonicity

Algebraic-number-theoretic and analytic machinery for the Cantor–Straus proof of Dobrowolski's
theorem on the Mahler measure of non-cyclotomic algebraic integers. All results are proved
unconditionally under standard Lean axioms.

## Main results

* `PaperLib.NumberTheory.MahlerMeasure.log_log_div_log_antitoneOn`: antitoneness of
  `x ↦ Real.log (Real.log x) / Real.log x` on `[16, ∞)`.
* `PaperLib.NumberTheory.MahlerMeasure.dobrowolski_confluentVandermonde_inequality`:
  Galois-invariant squared confluent Vandermonde determinant, modulo-`p` Frobenius divisibility, and
  Hadamard–Hasse derivative norm bounds for the conjugate matrix at `α_i` (with multiplicity `t`)
  and `α_i^p` (for primes `p ∈ S` with `[ℚ(α^p) : ℚ] = [ℚ(α) : ℚ]`).

## References

* D. G. Cantor and E. G. Straus, *On a conjecture of D. H. Lehmer*, Acta Arith. **42** (1982),
  97–100, doi:10.4064/aa-42-1-97-100.
* E. Dobrowolski, *On a question of Lehmer and the number of irreducible factors of a polynomial*,
  Acta Arith. **34** (1979), 391–401, doi:10.4064/aa-34-4-391-401.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
  doi:10.1017/CBO9780511542879.
* G. Everest and T. Ward, *Heights of Polynomials and Entropy in Algebraic Dynamics*, Springer
  (1999), doi:10.1007/978-1-4471-3898-3.
* C. Smyth, *The Mahler measure of algebraic numbers: a survey*, in *Number Theory and
  Polynomials*, LMS Lecture Note Ser. **352** (2008), 322–349, doi:10.1017/CBO9780511721274.021.

## Tags

Mahler measure, Dobrowolski's theorem, Cantor--Straus proof, confluent Vandermonde, Hadamard bound
-/

public section

open Complex Polynomial Set
open scoped BigOperators Nat

namespace PaperLib.NumberTheory.MahlerMeasure

/-- The function `x ↦ Real.log (Real.log x) / Real.log x` is antitone on `[16, ∞)`. -/
theorem log_log_div_log_antitoneOn :
    AntitoneOn (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x) (Set.Ici (16 : ℝ)) := by
  have hexp_lt_log16 : Real.exp 1 < Real.log 16 := by
    have h4 : Real.exp 1 < 4 * Real.log 2 := by
      linarith only [Real.exp_one_lt_d9, Real.log_two_gt_d9]
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith only [h4, h16]
  have hlog_pos : ∀ x ∈ Set.Ici (16 : ℝ), 0 < Real.log x := fun x hx ↦ by
    have hle : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    linarith only [Real.exp_pos 1, hexp_lt_log16, hle]
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x) (Set.Ici 16) := by
    have hlog_cont : ContinuousOn Real.log (Set.Ici (16 : ℝ)) :=
      Real.continuousOn_log.mono fun x hx ↦ by
        simp only [Set.mem_Ici, Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢
        linarith only [hx]
    have hloglog_cont : ContinuousOn (fun x : ℝ ↦ Real.log (Real.log x)) (Set.Ici 16) :=
      Real.continuousOn_log.comp hlog_cont fun x hx ↦ by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact (hlog_pos x hx).ne'
    exact hloglog_cont.div hlog_cont fun x hx ↦ (hlog_pos x hx).ne'
  refine antitoneOn_of_deriv_nonpos (convex_Ici 16) hcont (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [interior_Ici] at hx
    have hx16 : x ∈ Set.Ici (16 : ℝ) := hx.le
    have hx0 : x ≠ 0 := by linarith only [hx.out]
    have hx1 : x ≠ 1 := by linarith only [hx.out]
    have hxm1 : x ≠ -1 := by linarith only [hx.out]
    have h1 := (Real.hasDerivAt_log_log hx0 hx1 hxm1).div (Real.hasDerivAt_log hx0)
      (hlog_pos x hx16).ne'
    exact h1.differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hx
    have hx16 : x ∈ Set.Ici (16 : ℝ) := hx.le
    have hx_pos : 0 < x := by linarith only [hx.out]
    have hx1 : x ≠ 1 := by linarith only [hx.out]
    have hxm1 : x ≠ -1 := by linarith only [hx.out]
    have hlog_x := hlog_pos x hx16
    have hderiv : HasDerivAt (fun t : ℝ ↦ Real.log (Real.log t) / Real.log t)
        ((x⁻¹ / Real.log x * Real.log x - Real.log (Real.log x) * x⁻¹) / Real.log x ^ 2) x :=
      (Real.hasDerivAt_log_log hx_pos.ne' hx1 hxm1).div
        (Real.hasDerivAt_log hx_pos.ne') hlog_x.ne'
    rw [hderiv.deriv]
    have hexp_lt : Real.exp 1 < Real.log x := by
      have hle : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx16
      linarith only [hexp_lt_log16, hle]
    have h1_lt : 1 < Real.log (Real.log x) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hexp_lt
    have hnum_eq : (x⁻¹ / Real.log x * Real.log x - Real.log (Real.log x) * x⁻¹) / Real.log x ^ 2 =
        (1 - Real.log (Real.log x)) / (x * Real.log x ^ 2) := by
      field_simp [hx_pos.ne', hlog_x.ne']
    rw [hnum_eq]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith only [h1_lt])
      (mul_nonneg hx_pos.le (sq_nonneg _))

private lemma eval_map_intCast_pow_prime_eq_zero_mod {R : Type*} [CommRing R]
    {p : ℕ} [Fact p.Prime] [CharP R p] (P : ℤ[X]) {y : R}
    (hy : (P.map (Int.castRingHom R)).eval y = 0) :
    (P.map (Int.castRingHom R)).eval (y ^ p) = 0 := by
  have hint_pow : ∀ k : ℤ, (k : R) ^ p = (k : R) := fun k ↦ by
    let psi : ZMod p →+* R := ZMod.castHom (dvd_refl p) R
    have hk : (k : R) = psi (k : ZMod p) := (map_intCast psi k).symm
    rw [hk, ← map_pow, ZMod.pow_card]
  have heval_sum : ∀ z : R, (P.map (Int.castRingHom R)).eval z =
      ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : R) * z ^ i := fun z ↦ by
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
    simp only [Int.coe_castRingHom]
  rw [heval_sum (y ^ p)]
  have hterm : ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : R) * (y ^ p) ^ i =
      ∑ i ∈ Finset.range (P.natDegree + 1), ((P.coeff i : R) * y ^ i) ^ p := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, hint_pow (P.coeff i), ← pow_mul, mul_comm p i, pow_mul]
  rw [hterm, ← sum_pow_char, ← heval_sum y, hy, zero_pow (Fact.out : p.Prime).ne_zero]

private lemma natCast_mem_nonunits_ringOfIntegers {L : Type*} [Field L] [NumberField L]
    {p : ℕ} (hp : p.Prime) : (p : NumberField.RingOfIntegers L) ∈ nonunits
      (NumberField.RingOfIntegers L) := by
  rw [mem_nonunits_iff]
  rintro ⟨u, hu⟩
  let v : NumberField.RingOfIntegers L := (u⁻¹ : (NumberField.RingOfIntegers L)ˣ)
  have hu_eq : (u : NumberField.RingOfIntegers L) = (p : NumberField.RingOfIntegers L) := hu
  have hmul : (v : L) * (p : L) = 1 := by
    have h1 : (v * (u : NumberField.RingOfIntegers L)) = 1 := by
      dsimp [v]
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h2 : ((v * (p : NumberField.RingOfIntegers L) : NumberField.RingOfIntegers L) : L) = 1 :=
      by rw [← hu_eq, h1]; simp
    simpa [NumberField.RingOfIntegers.coe_eq_algebraMap] using h2
  have hinv_eq : (v : L) = algebraMap ℚ L (p : ℚ)⁻¹ := by
    have : (v : L) = (p : L)⁻¹ := eq_inv_of_mul_eq_one_left hmul
    rw [this]; simp
  have hint : IsIntegral ℤ (algebraMap ℚ L (p : ℚ)⁻¹) := by
    rw [← hinv_eq]
    exact NumberField.RingOfIntegers.isIntegral_coe v
  have hint_rat : IsIntegral ℤ (p : ℚ)⁻¹ :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := L)).mp hint
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_rat
  have hk_mul : (k : ℚ) * (p : ℚ) = 1 := by
    change ((algebraMap ℤ ℚ) k) * (p : ℚ) = 1
    rw [hk, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero)]
  have hkz : k * (p : ℤ) = 1 := Int.cast_injective (α := ℚ) (by push_cast; exact hk_mul)
  have hdvd : (p : ℤ) ∣ 1 := ⟨k, by linarith only [hkz]⟩
  have hp1 := Int.le_of_dvd zero_lt_one hdvd
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  linarith only [hp1, hp2]

private lemma pow_ne_pow_of_galois {L : Type*} [Field L] [Algebra ℚ L] [Normal ℚ L]
    [FiniteDimensional ℚ L] [IsGalois ℚ L] {x y : L} (hx_alg : IsAlgebraic ℚ x) (hx0 : x ≠ 0)
    (hx_ord : ¬ IsOfFinOrder x) (hmin : minpoly ℚ y = minpoly ℚ x) {p q : ℕ}
    (hpq : p ≠ q) (heq : x ^ p = y ^ q) : False := by
  have haev : Polynomial.aeval y (minpoly ℚ x) = 0 := by
    rw [← hmin]; exact minpoly.aeval ℚ y
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' hx_alg haev
  have hcard : 0 < Nat.card (L ≃ₐ[ℚ] L) := by
    rw [IsGalois.card_aut_eq_finrank]; exact Module.finrank_pos
  let _ : Finite (L ≃ₐ[ℚ] L) := Nat.finite_of_card_ne_zero hcard.ne'
  let m := orderOf σ
  have hm_pos : 0 < m := orderOf_pos σ
  have hpow_ind : ∀ r : ℕ, x ^ (p ^ r) = ((σ ^ r) x) ^ (q ^ r) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      calc x ^ (p ^ (r + 1)) = (x ^ (p ^ r)) ^ p := by rw [pow_succ, pow_mul]
        _ = (((σ ^ r) x) ^ (q ^ r)) ^ p := by rw [ih]
        _ = (((σ ^ r) x) ^ p) ^ (q ^ r) := by rw [← pow_mul, mul_comm (q ^ r) p, pow_mul]
        _ = ((σ ^ r) (x ^ p)) ^ (q ^ r) := by rw [map_pow]
        _ = ((σ ^ r) (y ^ q)) ^ (q ^ r) := by rw [heq]
        _ = ((σ ^ r) ((σ x) ^ q)) ^ (q ^ r) := by rw [hσ]
        _ = (((σ ^ (r + 1)) x) ^ q) ^ (q ^ r) := by
            rw [map_pow, pow_succ, AlgEquiv.mul_apply]
        _ = ((σ ^ (r + 1)) x) ^ (q ^ (r + 1)) := by
            rw [← pow_mul, ← pow_succ']
  have hxm : x ^ (p ^ m) = x ^ (q ^ m) := by
    have h1 := hpow_ind m
    rwa [pow_orderOf_eq_one σ, AlgEquiv.one_apply] at h1
  have hne : p ^ m ≠ q ^ m := by
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact (Nat.pow_lt_pow_left hlt hm_pos.ne').ne
    · exact (Nat.pow_lt_pow_left hgt hm_pos.ne').ne'
  have hord_x : IsOfFinOrder x := by
    rw [isOfFinOrder_iff_pow_eq_one]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨q ^ m - p ^ m, Nat.sub_pos_of_lt hlt, ?_⟩
      have hsub : p ^ m + (q ^ m - p ^ m) = q ^ m := Nat.add_sub_cancel' hlt.le
      have hmul : x ^ (p ^ m) * x ^ (q ^ m - p ^ m) = x ^ (p ^ m) * 1 := by
        rw [← pow_add, hsub, mul_one, hxm]
      exact mul_left_cancel₀ (pow_ne_zero _ hx0) hmul
    · refine ⟨p ^ m - q ^ m, Nat.sub_pos_of_lt hgt, ?_⟩
      have hsub : q ^ m + (p ^ m - q ^ m) = p ^ m := Nat.add_sub_cancel' hgt.le
      have hmul : x ^ (q ^ m) * x ^ (p ^ m - q ^ m) = x ^ (q ^ m) * 1 := by
        rw [← pow_add, hsub, mul_one, ← hxm]
      exact mul_left_cancel₀ (pow_ne_zero _ hx0) hmul
  exact hx_ord hord_x

private lemma sum_two_mul_add (t : ℕ) : t + ∑ k ∈ Finset.range t, 2 * k = t ^ 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih]

private lemma minpoly_comp_pow_dvd {α : ℂ} (hα : IsIntegral ℤ α) {p : ℕ}
    (hdeg : (minpoly ℚ (α ^ p)).natDegree = (minpoly ℤ α).natDegree) :
    ∃ R : ℚ[X], Polynomial.aeval (α ^ p) R = α ∧ minpoly ℚ α ∣ R.comp (X ^ p) - X := by
  let P_Q := minpoly ℚ α
  let K₁ := IntermediateField.adjoin ℚ ({α ^ p} : Set ℂ)
  let K₂ := IntermediateField.adjoin ℚ ({α} : Set ℂ)
  have hK_le : K₁ ≤ K₂ :=
    IntermediateField.adjoin_simple_le_iff.mpr
      (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ α) p)
  have hα_q : IsIntegral ℚ α := hα.tower_top
  have hαp_q : IsIntegral ℚ (α ^ p) := (hα.pow p).tower_top
  let _ : FiniteDimensional ℚ K₂ := IntermediateField.adjoin.finiteDimensional hα_q
  have hP_map : (minpoly ℤ α).map (Int.castRingHom ℚ) = P_Q :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' (R := ℤ) (K := ℚ) hα).symm
  have hPQ_deg : P_Q.natDegree = (minpoly ℤ α).natDegree := by
    rw [← hP_map,
      natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective (Int.castRingHom ℚ))]
  have hdim₁ : Module.finrank ℚ K₁ = (minpoly ℤ α).natDegree :=
    (IntermediateField.adjoin.finrank hαp_q).trans hdeg
  have hdim₂ : Module.finrank ℚ K₂ = (minpoly ℤ α).natDegree :=
    (IntermediateField.adjoin.finrank hα_q).trans hPQ_deg
  have hK_eq : K₁ = K₂ := IntermediateField.eq_of_le_of_finrank_eq hK_le (hdim₁.trans hdim₂.symm)
  have hα_in : α ∈ K₁.toSubalgebra := by
    change α ∈ K₁
    rw [hK_eq]
    exact IntermediateField.mem_adjoin_simple_self ℚ α
  have hsub : K₁.toSubalgebra = Algebra.adjoin ℚ ({α ^ p} : Set ℂ) :=
    IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun _ hx ↦ by
      rw [Set.mem_singleton_iff.mp hx]
      exact hαp_q.isAlgebraic
  rw [hsub, Algebra.adjoin_singleton_eq_range_aeval] at hα_in
  obtain ⟨R, hR⟩ := hα_in
  have hR' : Polynomial.aeval (α ^ p) R = α := hR
  refine ⟨R, hR', minpoly.dvd ℚ α ?_⟩
  simp only [map_sub, aeval_X, aeval_comp, aeval_X_pow]
  rw [hR', sub_self]

private lemma nodeL_injective {L : Type*} [Field L] [Algebra ℚ L] [Normal ℚ L]
    [FiniteDimensional ℚ L] [IsGalois ℚ L] {α : ℂ} (hα : IsIntegral ℤ α)
    {S : Finset ℕ} (hS_prime : ∀ p ∈ S, Nat.Prime p)
    (hS_deg : ∀ p ∈ S, (minpoly ℚ (α ^ p)).natDegree = (minpoly ℤ α).natDegree)
    {d : ℕ} (a : Fin d → L) (ha_inj : Function.Injective a)
    (ha_aeval : ∀ i, Polynomial.aeval (a i) (minpoly ℚ α) = 0)
    (ha_min : ∀ i, minpoly ℚ (a i) = minpoly ℚ α)
    (ha_ne0 : ∀ i, a i ≠ 0) (ha_ord : ∀ i, ¬ IsOfFinOrder (a i)) :
    let eS := S.equivFin.symm
    let nodeL : Fin (d + S.card * d) → L := fun r ↦
      match finSumFinEquiv.symm r with
      | Sum.inl i => a i
      | Sum.inr k => let pi := finProdFinEquiv.symm k; a pi.2 ^ (eS pi.1 : ℕ)
    Function.Injective nodeL := by
  intro eS nodeL r₁ r₂ hr
  have ha_alg : ∀ i, IsAlgebraic ℚ (a i) := fun i ↦
    ⟨minpoly ℚ α, minpoly.ne_zero hα.tower_top, ha_aeval i⟩
  have h1 := congrArg id hr
  dsimp [nodeL] at h1
  cases h_r1 : finSumFinEquiv.symm r₁ with
  | inl i₁ =>
    cases h_r2 : finSumFinEquiv.symm r₂ with
    | inl i₂ =>
      rw [h_r1, h_r2] at h1
      have hi := ha_inj h1
      subst hi
      exact finSumFinEquiv.symm.injective (h_r1.trans h_r2.symm)
    | inr k₂ =>
      rw [h_r1, h_r2] at h1
      let p₂ := (eS (finProdFinEquiv.symm k₂).1 : ℕ)
      have hp₂_mem : p₂ ∈ S := (eS (finProdFinEquiv.symm k₂).1).2
      have hp₂_ge2 : 2 ≤ p₂ := (hS_prime p₂ hp₂_mem).two_le
      have hpow1 : a i₁ ^ 1 = a (finProdFinEquiv.symm k₂).2 ^ p₂ := by simpa [p₂] using h1
      exact absurd (pow_ne_pow_of_galois (ha_alg i₁) (ha_ne0 i₁) (ha_ord i₁)
        ((ha_min _).trans (ha_min i₁).symm) (by omega) hpow1) id
  | inr k₁ =>
    cases h_r2 : finSumFinEquiv.symm r₂ with
    | inl i₂ =>
      rw [h_r1, h_r2] at h1
      let p₁ := (eS (finProdFinEquiv.symm k₁).1 : ℕ)
      have hp₁_mem : p₁ ∈ S := (eS (finProdFinEquiv.symm k₁).1).2
      have hp₁_ge2 : 2 ≤ p₁ := (hS_prime p₁ hp₁_mem).two_le
      have hpow1 : a (finProdFinEquiv.symm k₁).2 ^ p₁ = a i₂ ^ 1 := by simpa [p₁] using h1
      exact absurd (pow_ne_pow_of_galois (ha_alg _) (ha_ne0 _) (ha_ord _)
        ((ha_min i₂).trans (ha_min _).symm) (by omega) hpow1) id
    | inr k₂ =>
      rw [h_r1, h_r2] at h1
      set pi₁ := finProdFinEquiv.symm k₁
      set pi₂ := finProdFinEquiv.symm k₂
      by_cases hb : pi₁.1 = pi₂.1
      · have hp_mem : (eS pi₁.1 : ℕ) ∈ S := (eS pi₁.1).2
        obtain ⟨R, _, hRdvd⟩ := minpoly_comp_pow_dvd hα (hS_deg _ hp_mem)
        have ha_R : ∀ i, Polynomial.aeval (a i ^ (eS pi₁.1 : ℕ)) R = a i := fun i ↦ by
          have h0 : Polynomial.aeval (a i) (R.comp (X ^ (eS pi₁.1 : ℕ)) - X) = 0 :=
            aeval_eq_zero_of_dvd_aeval_eq_zero hRdvd (ha_aeval i)
          rw [map_sub, aeval_comp, aeval_X_pow, aeval_X, sub_eq_zero] at h0
          exact h0
        have heq_pow : a pi₁.2 ^ (eS pi₁.1 : ℕ) = a pi₂.2 ^ (eS pi₁.1 : ℕ) := by
          change a pi₁.2 ^ (eS pi₁.1 : ℕ) = a pi₂.2 ^ (eS pi₂.1 : ℕ) at h1
          rwa [← hb] at h1
        have ha_eq : a pi₁.2 = a pi₂.2 := by
          rw [← ha_R pi₁.2, ← ha_R pi₂.2, heq_pow]
        have hi_eq : pi₁.2 = pi₂.2 := ha_inj ha_eq
        have hpi_eq : pi₁ = pi₂ := Prod.ext hb hi_eq
        have hk_eq : k₁ = k₂ := finProdFinEquiv.symm.injective hpi_eq
        subst hk_eq
        exact finSumFinEquiv.symm.injective (h_r1.trans h_r2.symm)
      · have hp_ne : (eS pi₁.1 : ℕ) ≠ (eS pi₂.1 : ℕ) := fun h ↦
          hb (eS.injective (Subtype.ext h))
        exact absurd (pow_ne_pow_of_galois (ha_alg pi₁.2) (ha_ne0 pi₁.2) (ha_ord pi₁.2)
          ((ha_min pi₂.2).trans (ha_min pi₁.2).symm) hp_ne h1) id

private lemma dobrowolski_det_sq_lower_bound {α : ℂ} (hα : IsIntegral ℤ α) (hα0 : α ≠ 0)
    (hord : ¬ IsOfFinOrder α) {S : Finset ℕ} (hS_prime : ∀ p ∈ S, Nat.Prime p)
    (hS_deg : ∀ p ∈ S, (minpoly ℚ (α ^ p)).natDegree = (minpoly ℤ α).natDegree) (t : ℕ) :
    let d := (minpoly ℤ α).natDegree
    let eS := S.equivFin.symm
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (ι : L →ₐ[ℚ] ℂ) (a : Fin d → L),
      (minpoly ℤ α).map (Int.castRingHom ℂ) = ∏ i : Fin d, (X - C (ι (a i))) ∧
      (∏ p ∈ S, (p : ℝ) ^ (2 * d * t)) ≤
        ‖(Matrix.confluentVandermonde
          (fun r : Fin (d + S.card * d) ↦
            match finSumFinEquiv.symm r with
            | Sum.inl i => ι (a i)
            | Sum.inr k => let pi := finProdFinEquiv.symm k; ι (a pi.2) ^ (eS pi.1 : ℕ))
          (fun r : Fin (d + S.card * d) ↦
            match finSumFinEquiv.symm r with
            | Sum.inl _ => t
            | Sum.inr _ => 1)).det‖ ^ 2 := by
  intro d eS
  classical
  set P := minpoly ℤ α
  set P_Q := minpoly ℚ α
  have hP_mon : P.Monic := minpoly.monic hα
  have hP_map : P.map (Int.castRingHom ℚ) = P_Q :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' (R := ℤ) (K := ℚ) hα).symm
  have hPQ_mon : P_Q.Monic := minpoly.monic hα.tower_top
  have hPQ_irr : Irreducible P_Q := minpoly.irreducible hα.tower_top
  have hPQ_sep : P_Q.Separable := hPQ_irr.separable
  have hPQ_deg : P_Q.natDegree = d := by
    rw [← hP_map,
      natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective (Int.castRingHom ℚ))]
  let L := P_Q.SplittingField
  let _ : IsGalois ℚ L := IsGalois.of_separable_splitting_field hPQ_sep
  let _ : NumberField L := ⟨⟩
  have hsplit : (P_Q.map (algebraMap ℚ L)).Splits := Polynomial.SplittingField.splits P_Q
  let rootsL := (P_Q.map (algebraMap ℚ L)).roots
  have hnodup : rootsL.Nodup := Polynomial.nodup_roots (hPQ_sep.map (f := algebraMap ℚ L))
  have hcard_roots : rootsL.card = d := by
    rw [← hsplit.natDegree_eq_card_roots,
      natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℚ L)), hPQ_deg]
  have hcard_finset : rootsL.toFinset.card = d :=
    (Multiset.toFinset_card_of_nodup hnodup).trans hcard_roots
  let eRoots : Fin d ≃ rootsL.toFinset := (rootsL.toFinset.equivFinOfCardEq hcard_finset).symm
  let a : Fin d → L := fun i ↦ (eRoots i : L)
  have ha_inj : Function.Injective a := Subtype.val_injective.comp eRoots.injective
  have ha_aeval : ∀ i, Polynomial.aeval (a i) P_Q = 0 := fun i ↦ by
    have hmem : a i ∈ rootsL := Multiset.mem_toFinset.mp (eRoots i).2
    simpa [Polynomial.IsRoot, Polynomial.eval_map, aeval_def] using isRoot_of_mem_roots hmem
  have ha_aeval_Z : ∀ i, Polynomial.aeval (a i) P = 0 := fun i ↦ by
    have hmap : (P.map (Int.castRingHom ℚ)).map (algebraMap ℚ L) = P_Q.map (algebraMap ℚ L) := by
      rw [hP_map]
    have h1 : (P_Q.map (algebraMap ℚ L)).eval (a i) = 0 := by
      simpa [aeval_def, eval_map] using ha_aeval i
    rw [← hmap, Polynomial.map_map] at h1
    have hcomp : (algebraMap ℚ L).comp (Int.castRingHom ℚ) = algebraMap ℤ L := by
      ext; simp
    rwa [hcomp, eval_map, ← aeval_def] at h1
  have ha_int : ∀ i, IsIntegral ℤ (a i) := fun i ↦ ⟨P, hP_mon, ha_aeval_Z i⟩
  let α_int : Fin d → NumberField.RingOfIntegers L := fun i ↦ ⟨a i, ha_int i⟩
  have ha_min : ∀ i, minpoly ℚ (a i) = P_Q := fun i ↦
    (minpoly.eq_of_irreducible_of_monic hPQ_irr (ha_aeval i) hPQ_mon).symm
  have ha_ne0 : ∀ i, a i ≠ 0 := fun i h0 ↦ by
    have hX : P_Q = minpoly ℚ (0 : L) := (ha_min i).symm.trans (by rw [h0])
    have hα0' : α = 0 := by
      have h := minpoly.aeval ℚ α
      change Polynomial.aeval α P_Q = 0 at h
      rw [hX, minpoly.zero] at h
      simpa using h
    exact hα0 hα0'
  have ha_ord : ∀ i, ¬ IsOfFinOrder (a i) := fun i hi ↦ by
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hi
    have hdvd : P_Q ∣ X ^ n - 1 := by
      rw [← ha_min i]
      refine minpoly.dvd ℚ (a i) ?_
      simp [hpow]
    have hαpow : α ^ n = 1 := by
      have h := aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval ℚ α)
      simpa [sub_eq_zero] using h
    exact hord (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hαpow⟩)
  have hL_eq : P_Q.map (algebraMap ℚ L) = ∏ j : Fin d, (X - C (a j)) := by
    have h1 := hsplit.eq_prod_roots_of_monic (hPQ_mon.map (algebraMap ℚ L))
    have h2 : (rootsL.map fun r ↦ X - C r).prod = ∏ r ∈ rootsL.toFinset, (X - C r) := by
      rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnodup.dedup]
    rw [h1, h2]
    exact (Finset.prod_bij (fun i _ ↦ (eRoots i : L)) (fun i _ ↦ (eRoots i).2)
      (fun _ _ _ _ h ↦ eRoots.injective (Subtype.ext h))
      (fun r hr ↦ ⟨eRoots.symm ⟨r, hr⟩, Finset.mem_univ _, by simp⟩)
      (fun _ _ ↦ rfl)).symm
  -- Step 1: Build the confluent Vandermonde matrix over 𝒪_L and prove its determinant is nonzero.
  let node₀ : Fin (d + S.card * d) → NumberField.RingOfIntegers L := fun r ↦
    match finSumFinEquiv.symm r with
    | Sum.inl i => α_int i
    | Sum.inr k => let pi := finProdFinEquiv.symm k; α_int pi.2 ^ (eS pi.1 : ℕ)
  let mult : Fin (d + S.card * d) → ℕ := fun r ↦
    match finSumFinEquiv.symm r with
    | Sum.inl _ => t
    | Sum.inr _ => 1
  let nodeL : Fin (d + S.card * d) → L := fun r ↦ (node₀ r : L)
  have hnodeL_eq : nodeL = fun r ↦
      match finSumFinEquiv.symm r with
      | Sum.inl i => a i
      | Sum.inr k => let pi := finProdFinEquiv.symm k; a pi.2 ^ (eS pi.1 : ℕ) := by
    ext r
    cases h : finSumFinEquiv.symm r <;> simp [nodeL, node₀, α_int, h] <;> rfl
  have hnodeL_inj : Function.Injective nodeL := by
    rw [hnodeL_eq]
    exact nodeL_injective hα hS_prime hS_deg a ha_inj ha_aeval ha_min ha_ne0 ha_ord
  let V₀ := Matrix.confluentVandermonde node₀ mult
  have hdet_ne0 : V₀.det ≠ 0 := by
    intro h0
    have hL0 : algebraMap (NumberField.RingOfIntegers L) L V₀.det = 0 := by
      rw [h0, map_zero]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.confluentVandermonde_map] at hL0
    exact (Matrix.det_confluentVandermonde_ne_zero hnodeL_inj mult) (by simpa [nodeL] using hL0)
  -- Step 2: Galois invariance of (det V₀)^2 descends it to a nonzero integer D ∈ ℤ.
  have hdet_sq_fixed : ∀ σ : L ≃ₐ[ℚ] L, σ ((V₀.det : L) ^ 2) = (V₀.det : L) ^ 2 := fun σ ↦ by
    have hmem_σ : ∀ i : Fin d, σ (a i) ∈ rootsL.toFinset := fun i ↦ by
      rw [Multiset.mem_toFinset, mem_roots ((hPQ_mon.map (algebraMap ℚ L)).ne_zero)]
      have h1 : Polynomial.aeval (σ (a i)) P_Q = 0 := by
        have h2 := congrArg σ (ha_aeval i)
        rw [Polynomial.aeval_def, map_zero] at h2
        change σ.toRingEquiv.toRingHom (P_Q.eval₂ (algebraMap ℚ L) (a i)) = 0 at h2
        rw [Polynomial.hom_eval₂] at h2
        have hcomp : σ.toRingEquiv.toRingHom.comp (algebraMap ℚ L) = algebraMap ℚ L := by
          ext q; exact σ.commutes q
        rw [hcomp] at h2
        exact h2
      simpa [Polynomial.IsRoot, Polynomial.eval_map, aeval_def] using h1
    let π₀ : Fin d → Fin d := fun i ↦ eRoots.symm ⟨σ (a i), hmem_σ i⟩
    have hπ₀_apply : ∀ i, a (π₀ i) = σ (a i) := fun i ↦ by
      dsimp [a, π₀]
      exact Subtype.ext_iff.mp (eRoots.apply_symm_apply ⟨σ (a i), hmem_σ i⟩)
    have hπ₀_inj : Function.Injective π₀ := fun i₁ i₂ h ↦ by
      have : σ (a i₁) = σ (a i₂) := by rw [← hπ₀_apply i₁, ← hπ₀_apply i₂, h]
      exact ha_inj (σ.injective this)
    let π : Equiv.Perm (Fin d) := Equiv.ofBijective π₀ (Finite.injective_iff_bijective.mp hπ₀_inj)
    have hπ_apply : ∀ i, σ (a i) = a (π i) := fun i ↦ (hπ₀_apply i).symm
    let πR : Equiv.Perm (Fin (S.card * d)) :=
      finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl (Fin S.card)) π).trans
        finProdFinEquiv)
    let τ : Equiv.Perm (Fin (d + S.card * d)) :=
      finSumFinEquiv.symm.trans ((Equiv.sumCongr π πR).trans finSumFinEquiv)
    have hσ_node : (fun r ↦ σ (nodeL r)) = nodeL ∘ τ := by
      ext r
      rw [Function.comp_apply]
      cases h : finSumFinEquiv.symm r with
      | inl i =>
        have hτ : finSumFinEquiv.symm (τ r) = Sum.inl (π i) := by
          simp only [τ, Equiv.trans_apply, Equiv.symm_apply_apply, h, Equiv.sumCongr_apply,
            Sum.map_inl]
        have hl : nodeL r = a i := by simp [nodeL, node₀, α_int, h]; rfl
        have hr : nodeL (τ r) = a (π i) := by simp [nodeL, node₀, α_int, hτ]; rfl
        rw [hl, hr, hπ_apply i]
      | inr k =>
        have hτ : finSumFinEquiv.symm (τ r) = Sum.inr (πR k) := by
          simp only [τ, Equiv.trans_apply, Equiv.symm_apply_apply, h, Equiv.sumCongr_apply,
            Sum.map_inr]
        have hl : nodeL r = a (finProdFinEquiv.symm k).2 ^ (eS (finProdFinEquiv.symm k).1 : ℕ) := by
          dsimp [nodeL, node₀, α_int]
          rw [h]
          rfl
        have hpiR : finProdFinEquiv.symm (πR k) =
            ((finProdFinEquiv.symm k).1, π (finProdFinEquiv.symm k).2) := by
          ext <;> simp [πR]
        have hr : nodeL (τ r) = a (π (finProdFinEquiv.symm k).2) ^
            (eS (finProdFinEquiv.symm k).1 : ℕ) := by
          dsimp [nodeL, node₀, α_int]
          rw [hτ]
          dsimp only
          rw [hpiR]
          rfl
        rw [hl, hr, map_pow, hπ_apply]
    have hmult_τ : mult ∘ τ = mult := by
      ext r
      cases h : finSumFinEquiv.symm r with
      | inl i =>
        have hτ : finSumFinEquiv.symm (τ r) = Sum.inl (π i) := by
          simp only [τ, Equiv.trans_apply, Equiv.symm_apply_apply, h, Equiv.sumCongr_apply,
            Sum.map_inl]
        simp [mult, h, hτ]
      | inr k =>
        have hτ : finSumFinEquiv.symm (τ r) = Sum.inr (πR k) := by
          simp only [τ, Equiv.trans_apply, Equiv.symm_apply_apply, h, Equiv.sumCongr_apply,
            Sum.map_inr]
        simp [mult, h, hτ]
    have hσ_det : σ (V₀.det : L) =
        (Equiv.Perm.sign (Matrix.confluentNodePerm mult τ) : L) * (V₀.det : L) := by
      have h1 : (V₀.det : L) = (Matrix.confluentVandermonde nodeL mult).det := by
        change algebraMap (NumberField.RingOfIntegers L) L V₀.det = _
        rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.confluentVandermonde_map]
      rw [h1]
      change σ.toRingHom (Matrix.confluentVandermonde nodeL mult).det = _
      rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.confluentVandermonde_map]
      change (Matrix.confluentVandermonde (fun r ↦ σ (nodeL r)) mult).det = _
      rw [hσ_node]
      conv_lhs => rw [← hmult_τ]
      rw [Matrix.det_confluentVandermonde_comp]
    have hsgn : ((Equiv.Perm.sign (Matrix.confluentNodePerm mult τ) : ℤ) : L) ^ 2 = 1 := by
      rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one]
    rw [map_pow, hσ_det, mul_pow, hsgn, one_mul]
  obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed ((V₀.det : L) ^ 2)).mpr hdet_sq_fixed
  have hq_int : IsIntegral ℤ q := by
    rw [← isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := L), hq]
    exact NumberField.RingOfIntegers.isIntegral_coe (V₀.det ^ 2)
  obtain ⟨D, hD⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
  have hDL : algebraMap ℤ L D = (V₀.det : L) ^ 2 := by
    have : algebraMap ℤ L D = algebraMap ℚ L (algebraMap ℤ ℚ D) := by simp
    rw [this, hD, hq]
  have hD_int : (D : NumberField.RingOfIntegers L) = V₀.det ^ 2 := by
    apply Subtype.ext
    change (algebraMap (NumberField.RingOfIntegers L) L) (D : NumberField.RingOfIntegers L) =
      (algebraMap (NumberField.RingOfIntegers L) L) (V₀.det ^ 2)
    rw [map_intCast, map_pow]
    exact hDL
  have hD_ne0 : D ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hD_int
    exact hdet_ne0 (eq_zero_of_pow_eq_zero hD_int.symm)
  -- Step 3: Frobenius mod-p divisibility in 𝒪_L / (p) gives ∏ p^(2dt) ∣ D in ℤ.
  have hP_OL_prod : ∀ y : NumberField.RingOfIntegers L,
      (P.map (algebraMap ℤ (NumberField.RingOfIntegers L))).eval y =
        ∏ j : Fin d, (y - α_int j) := fun y ↦ by
    apply Subtype.ext
    have heval_L := congrArg (Polynomial.eval (y : L)) hL_eq
    have hmap : (P.map (Int.castRingHom ℚ)).map (algebraMap ℚ L) = P_Q.map (algebraMap ℚ L) := by
      rw [hP_map]
    rw [eval_prod, ← hmap, Polynomial.map_map] at heval_L
    have hcomp1 : (algebraMap ℚ L).comp (Int.castRingHom ℚ) = algebraMap ℤ L := by
      ext; simp
    have hcomp2 : (algebraMap (NumberField.RingOfIntegers L) L).comp
        (algebraMap ℤ (NumberField.RingOfIntegers L)) = algebraMap ℤ L := by
      ext; simp
    rw [hcomp1] at heval_L
    change (algebraMap (NumberField.RingOfIntegers L) L)
        ((P.map (algebraMap ℤ (NumberField.RingOfIntegers L))).eval y) =
      (algebraMap (NumberField.RingOfIntegers L) L) (∏ j : Fin d, (y - α_int j))
    rw [eval_map, Polynomial.hom_eval₂, hcomp2, ← eval_map, heval_L, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [eval_sub, eval_X, eval_C, map_sub]
    rfl
  have hp_dvd_prod : ∀ b : Fin S.card,
      ((eS b : ℕ) : NumberField.RingOfIntegers L) ^ (d * t) ∣
        ∏ i : Fin d, (∏ j : Fin d, (α_int i ^ (eS b : ℕ) - α_int j)) ^ t := fun b ↦ by
    set p : ℕ := (eS b : ℕ)
    have hp_prime : p.Prime := hS_prime p (eS b).2
    let _ : Fact p.Prime := ⟨hp_prime⟩
    let I : Ideal (NumberField.RingOfIntegers L) := Ideal.span {(p : NumberField.RingOfIntegers L)}
    let _ : CharP (NumberField.RingOfIntegers L ⧸ I) p :=
      CharP.quotient (NumberField.RingOfIntegers L) p (natCast_mem_nonunits_ringOfIntegers hp_prime)
    have h_each : ∀ i : Fin d, (p : NumberField.RingOfIntegers L) ∣
        ∏ j : Fin d, (α_int i ^ p - α_int j) := fun i ↦ by
      rw [← hP_OL_prod (α_int i ^ p), ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
      let π := Ideal.Quotient.mk I
      have hcomp : π.comp (algebraMap ℤ (NumberField.RingOfIntegers L)) =
          Int.castRingHom (NumberField.RingOfIntegers L ⧸ I) := by
        ext; simp
      have h0 : (P.map (algebraMap ℤ (NumberField.RingOfIntegers L))).eval (α_int i) = 0 := by
        apply Subtype.ext
        change (algebraMap (NumberField.RingOfIntegers L) L)
            ((P.map (algebraMap ℤ (NumberField.RingOfIntegers L))).eval (α_int i)) =
          (algebraMap (NumberField.RingOfIntegers L) L) 0
        rw [map_zero, eval_map, Polynomial.hom_eval₂]
        have hcomp2 : (algebraMap (NumberField.RingOfIntegers L) L).comp
            (algebraMap ℤ (NumberField.RingOfIntegers L)) = algebraMap ℤ L := by
          ext; simp
        rw [hcomp2]
        exact ha_aeval_Z i
      have h_mod0 : (P.map (Int.castRingHom (NumberField.RingOfIntegers L ⧸ I))).eval
          (π (α_int i)) = 0 := by
        have hπ0 := congrArg π h0
        rw [map_zero, eval_map, Polynomial.hom_eval₂, hcomp] at hπ0
        rwa [eval_map]
      have h_modp := eval_map_intCast_pow_prime_eq_zero_mod P h_mod0
      rw [← map_pow, eval_map, ← hcomp, ← Polynomial.hom_eval₂, ← eval_map] at h_modp
      exact h_modp
    have h_pow : ∀ i : Fin d, (p : NumberField.RingOfIntegers L) ^ t ∣
        (∏ j : Fin d, (α_int i ^ p - α_int j)) ^ t := fun i ↦ pow_dvd_pow_of_dvd (h_each i) t
    have h_prod := Finset.prod_dvd_prod_of_dvd (s := Finset.univ) _ _ (fun i _ ↦ h_pow i)
    have heq : ((p : NumberField.RingOfIntegers L) ^ (d * t)) =
        ∏ _i : Fin d, (p : NumberField.RingOfIntegers L) ^ t := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
    exact heq ▸ h_prod
  have hcross_dvd : (∏ b : Fin S.card, ∏ i : Fin d,
      (∏ j : Fin d, (α_int i ^ (eS b : ℕ) - α_int j)) ^ t) ∣ V₀.det := by
    rw [Matrix.det_confluentVandermonde]
    have hsplit_u : ∏ u : Fin (d + S.card * d), ∏ v : Fin (d + S.card * d),
        (if u < v then (node₀ v - node₀ u) ^ (mult u * mult v) else 1) =
        (∏ j : Fin d, ∏ v : Fin (d + S.card * d),
          (if Fin.castAdd (S.card * d) j < v then
            (node₀ v - node₀ (Fin.castAdd (S.card * d) j)) ^
              (mult (Fin.castAdd (S.card * d) j) * mult v) else 1)) *
        (∏ k : Fin (S.card * d), ∏ v : Fin (d + S.card * d),
          (if Fin.natAdd d k < v then
            (node₀ v - node₀ (Fin.natAdd d k)) ^
              (mult (Fin.natAdd d k) * mult v) else 1)) :=
      Fin.prod_univ_add fun u ↦ ∏ v : Fin (d + S.card * d),
        if u < v then (node₀ v - node₀ u) ^ (mult u * mult v) else 1
    rw [hsplit_u]
    refine dvd_mul_of_dvd_left ?_ _
    have hsplit_v : ∀ j : Fin d, (∏ v : Fin (d + S.card * d),
        (if Fin.castAdd (S.card * d) j < v then
          (node₀ v - node₀ (Fin.castAdd (S.card * d) j)) ^
            (mult (Fin.castAdd (S.card * d) j) * mult v) else 1)) =
        (∏ j' : Fin d, (if Fin.castAdd (S.card * d) j < Fin.castAdd (S.card * d) j' then
          (node₀ (Fin.castAdd (S.card * d) j') - node₀ (Fin.castAdd (S.card * d) j)) ^
            (mult (Fin.castAdd (S.card * d) j) * mult (Fin.castAdd (S.card * d) j')) else 1)) *
        (∏ k : Fin (S.card * d),
          (α_int (finProdFinEquiv.symm k).2 ^ (eS (finProdFinEquiv.symm k).1 : ℕ) - α_int j) ^ t) :=
      fun j ↦ by
        rw [Fin.prod_univ_add]
        congr 1
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hlt : Fin.castAdd (S.card * d) j < Fin.natAdd d k := by
          rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
          omega
        simp [hlt, node₀, mult, finSumFinEquiv_symm_apply_castAdd,
          finSumFinEquiv_symm_apply_natAdd]
    simp_rw [hsplit_v, Finset.prod_mul_distrib]
    refine dvd_mul_of_dvd_right ?_ _
    conv_rhs => rw [Finset.prod_comm]
    have hreidx : (∏ k : Fin (S.card * d), ∏ j : Fin d,
        (α_int (finProdFinEquiv.symm k).2 ^ (eS (finProdFinEquiv.symm k).1 : ℕ) - α_int j) ^ t) =
        ∏ b : Fin S.card, ∏ i : Fin d, (∏ j : Fin d, (α_int i ^ (eS b : ℕ) - α_int j)) ^ t := by
      rw [Fintype.prod_equiv finProdFinEquiv.symm
        (fun k : Fin (S.card * d) ↦ ∏ j : Fin d,
          (α_int (finProdFinEquiv.symm k).2 ^ (eS (finProdFinEquiv.symm k).1 : ℕ) - α_int j) ^ t)
        (fun pi : Fin S.card × Fin d ↦ ∏ j : Fin d, (α_int pi.2 ^ (eS pi.1 : ℕ) - α_int j) ^ t)
        (fun _ ↦ rfl)]
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun b _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Finset.prod_pow]
    rw [hreidx]
  have hdvd_OL : ((∏ p ∈ S, (p : ℤ) ^ (2 * d * t) : ℤ) : NumberField.RingOfIntegers L) ∣
      (D : NumberField.RingOfIntegers L) := by
    have h1 : (∏ b : Fin S.card, ((eS b : ℕ) : NumberField.RingOfIntegers L) ^ (d * t)) ∣
        V₀.det :=
      (Finset.prod_dvd_prod_of_dvd (s := Finset.univ) _ _ (fun b _ ↦ hp_dvd_prod b)).trans
        hcross_dvd
    have h2 : (∏ b : Fin S.card, ((eS b : ℕ) : NumberField.RingOfIntegers L) ^ (d * t)) ^ 2 ∣
        V₀.det ^ 2 := pow_dvd_pow_of_dvd h1 2
    rw [← hD_int, ← Finset.prod_pow] at h2
    have heq_prod : (∏ b : Fin S.card,
          (((eS b : ℕ) : NumberField.RingOfIntegers L) ^ (d * t)) ^ 2) =
        ((∏ p ∈ S, (p : ℤ) ^ (2 * d * t) : ℤ) : NumberField.RingOfIntegers L) := by
      have hfin : (∏ b : Fin S.card,
            (((eS b : ℕ) : NumberField.RingOfIntegers L) ^ (d * t)) ^ 2) =
          ∏ p ∈ S, ((p : ℤ) ^ (2 * d * t) : NumberField.RingOfIntegers L) := by
        simp_rw [← pow_mul, show d * t * 2 = 2 * d * t by ring]
        refine Finset.prod_bij (fun b _ ↦ (eS b : ℕ)) (fun b _ ↦ (eS b).2)
          (fun _ _ _ _ h ↦ eS.injective (Subtype.ext h))
          (fun p hp ↦ ⟨eS.symm ⟨p, hp⟩, Finset.mem_univ _, by simp⟩)
          (fun b _ ↦ by simp)
      rw [hfin, Int.cast_prod]
      refine Finset.prod_congr rfl fun p _ ↦ by simp
    rwa [heq_prod] at h2
  have hdvd_Z : (∏ p ∈ S, (p : ℤ) ^ (2 * d * t)) ∣ D := by
    obtain ⟨q₀, hq₀⟩ := hdvd_OL
    let M : ℤ := ∏ p ∈ S, (p : ℤ) ^ (2 * d * t)
    have hM_pos : (0 : ℤ) < M :=
      Finset.prod_pos fun p hp ↦ pow_pos (Int.natCast_pos.mpr (hS_prime p hp).pos) _
    have hq_rat : IsIntegral ℤ ((D : ℚ) / (M : ℚ)) := by
      rw [← isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := L), map_div₀]
      have h_alg : algebraMap ℚ L (D : ℚ) / algebraMap ℚ L (M : ℚ) = (q₀ : L) := by
        have hL' : (D : L) = (M : L) * (algebraMap (NumberField.RingOfIntegers L) L q₀) := by
          have := congrArg (algebraMap (NumberField.RingOfIntegers L) L) hq₀
          rw [map_mul, map_intCast, map_intCast] at this
          exact this
        have hML_ne : (M : L) ≠ 0 := Int.cast_ne_zero.mpr hM_pos.ne'
        simpa [NumberField.RingOfIntegers.coe_eq_algebraMap] using
          (eq_div_of_mul_eq hML_ne ((mul_comm _ _).trans hL'.symm)).symm
      rw [h_alg]
      exact NumberField.RingOfIntegers.isIntegral_coe q₀
    obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_rat
    refine ⟨k, Int.cast_injective (α := ℚ) ?_⟩
    have hDM : (D : ℚ) = (M : ℚ) * (k : ℚ) := by
      have hk' : (k : ℚ) = (D : ℚ) / (M : ℚ) := hk
      have hMq_ne : (M : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hM_pos.ne'
      rw [hk', mul_div_cancel₀ _ hMq_ne]
    dsimp [M] at hDM
    push_cast at hDM ⊢
    exact hDM
  -- Step 4: Embed L ↪ ℂ to transfer the integer divisibility lower bound to |det V|^2.
  let ι : L →ₐ[ℚ] ℂ := Polynomial.SplittingField.lift P_Q (IsAlgClosed.splits _)
  refine ⟨L, inferInstance, inferInstance, ι, a, ?_, ?_⟩
  · have hC_eq := congrArg (Polynomial.map ι.toRingHom) hL_eq
    rw [Polynomial.map_map, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap] at hC_eq
    have hmap : (P.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) = P_Q.map (algebraMap ℚ ℂ) := by
      rw [hP_map]
    conv_lhs at hC_eq => rw [← hmap]
    rw [Polynomial.map_map] at hC_eq
    have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by
      ext; simp
    rw [hcomp, Polynomial.map_prod] at hC_eq
    simpa [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using hC_eq
  · have hdvd_nat : (∏ p ∈ S, p ^ (2 * d * t)) ∣ D.natAbs := by
      have h1 : (((∏ p ∈ S, p ^ (2 * d * t)) : ℕ) : ℤ) ∣ D := by simpa using hdvd_Z
      have h2 := Int.natCast_dvd.mp h1
      exact h2
    have hle_nat : (∏ p ∈ S, p ^ (2 * d * t)) ≤ D.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hD_ne0) hdvd_nat
    have hle_real : (∏ p ∈ S, (p : ℝ) ^ (2 * d * t)) ≤ |(D : ℝ)| := by
      have hcast : ((∏ p ∈ S, p ^ (2 * d * t) : ℕ) : ℝ) ≤ (D.natAbs : ℝ) := by
        exact_mod_cast hle_nat
      push_cast at hcast
      have hD_abs : (D.natAbs : ℝ) = |(D : ℝ)| := by
        rcases Int.natAbs_eq D with h | h
        · have hR : (D : ℝ) = (D.natAbs : ℝ) := by simpa using congrArg (Int.cast (R := ℝ)) h
          rw [hR, abs_of_nonneg (Nat.cast_nonneg _)]
        · have hR : (D : ℝ) = -(D.natAbs : ℝ) := by simpa using congrArg (Int.cast (R := ℝ)) h
          rw [hR, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      exact hcast.trans_eq hD_abs
    have hD_norm : |(D : ℝ)| =
      ‖(Matrix.confluentVandermonde (fun r ↦ ι (nodeL r)) mult).det‖ ^ 2 := by
      have hDC : (D : ℂ) = (Matrix.confluentVandermonde (fun r ↦ ι (nodeL r)) mult).det ^ 2 := by
        have h1 : (D : L) = (Matrix.confluentVandermonde nodeL mult).det ^ 2 := by
          have := congrArg (algebraMap (NumberField.RingOfIntegers L) L) hD_int
          rw [map_intCast, map_pow] at this
          rw [this, RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.confluentVandermonde_map]
        have h2 := congrArg ι h1
        rw [map_intCast, map_pow] at h2
        change (D : ℂ) = (ι.toRingHom (Matrix.confluentVandermonde nodeL mult).det) ^ 2 at h2
        rw [RingHom.map_det] at h2
        change (D : ℂ) =
          ((Matrix.confluentVandermonde nodeL mult).map ι.toRingHom).det ^ 2 at h2
        rw [← Matrix.confluentVandermonde_map] at h2
        exact h2
      rw [← Complex.norm_intCast D, hDC, norm_pow]
    have hnode_eq : (fun r ↦ ι (nodeL r)) = fun r ↦
        match finSumFinEquiv.symm r with
        | Sum.inl i => ι (a i)
        | Sum.inr k => let pi := finProdFinEquiv.symm k; ι (a pi.2) ^ (eS pi.1 : ℕ) := by
      ext r
      rw [hnodeL_eq]
      cases h : finSumFinEquiv.symm r <;> simp [h]
    rw [hnode_eq] at hD_norm
    exact hle_real.trans_eq hD_norm

/-- **Cantor–Straus confluent Vandermonde inequality** for Dobrowolski's theorem: if `α : ℂ` is a
nonzero algebraic integer of infinite multiplicative order, `S` is a finite set of primes each
preserving `[ℚ(α^p) : ℚ] = [ℚ(α) : ℚ] = d`, and `1 ≤ t`, then for `N = d * (t + S.card)`,
`t * ∑_{p ∈ S} log p ≤ ((t^2 + S.card) / 2) * log N + (t + S.card) * (t + ∑_{p ∈ S} p) * log M(α)`.
-/
theorem dobrowolski_confluentVandermonde_inequality {α : ℂ}
    (hα : IsIntegral ℤ α) (hα0 : α ≠ 0) (hord : ¬ IsOfFinOrder α)
    {S : Finset ℕ} (hS_prime : ∀ p ∈ S, Nat.Prime p)
    (hS_deg : ∀ p ∈ S, (minpoly ℚ (α ^ p)).natDegree = (minpoly ℤ α).natDegree)
    {t : ℕ} (ht : 1 ≤ t) :
    let d := (minpoly ℤ α).natDegree
    let N := d * (t + S.card)
    (t : ℝ) * ∑ p ∈ S, Real.log (p : ℝ) ≤
      (((t ^ 2 + S.card : ℕ) : ℝ) / 2) * Real.log (N : ℝ) +
        (((t + S.card : ℕ) : ℝ) * ((t : ℝ) + ∑ p ∈ S, (p : ℝ))) *
          ((minpoly ℤ α).map (Int.castRingHom ℂ)).logMahlerMeasure := by
  intro d N
  set P := minpoly ℤ α
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero (minpoly.monic hα) hd_eq
    have haev := minpoly.aeval ℤ α
    change Polynomial.aeval α P = 0 at haev
    rw [hP1, map_one] at haev
    exact one_ne_zero haev
  -- Step 1: Obtain the complex splitting embedding and arithmetic lower bound on ‖det V‖^2.
  obtain ⟨L, _, _, ι, a, hP_prod, hdet_low⟩ :=
    dobrowolski_det_sq_lower_bound hα hα0 hord hS_prime hS_deg t
  let eS := S.equivFin.symm
  let nodeC : Fin (d + S.card * d) → ℂ := fun r ↦
    match finSumFinEquiv.symm r with
    | Sum.inl i => ι (a i)
    | Sum.inr k => let pi := finProdFinEquiv.symm k; ι (a pi.2) ^ (eS pi.1 : ℕ)
  let mult : Fin (d + S.card * d) → ℕ := fun r ↦
    match finSumFinEquiv.symm r with
    | Sum.inl _ => t
    | Sum.inr _ => 1
  have hM_eq : (∑ r : Fin (d + S.card * d), mult r) = N := by
    rw [Fin.sum_univ_add]
    have hL : (∑ i : Fin d, mult (Fin.castAdd (S.card * d) i)) = d * t := by
      simp [mult, finSumFinEquiv_symm_apply_castAdd]
    have hR : (∑ k : Fin (S.card * d), mult (Fin.natAdd d k)) = S.card * d := by
      simp [mult, finSumFinEquiv_symm_apply_natAdd]
    rw [hL, hR]; dsimp [N]; ring
  -- Step 2: Bound ‖det V‖^2 above via Hadamard's inequality and Hasse derivative row bounds.
  let V := Matrix.confluentVandermonde nodeC mult
  have hHad := Matrix.norm_det_le_prod_norm_toLp V
  have hHad_sq : ‖V.det‖ ^ 2 ≤ ∏ ρ : Fin (∑ r, mult r), ‖WithLp.toLp 2 (V ρ)‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hHad 2
    simpa [Finset.prod_pow] using h1
  let A : Fin d → ℝ := fun i ↦ max 1 ‖ι (a i)‖
  have hA_ge1 : ∀ i, 1 ≤ A i := fun i ↦ le_max_left _ _
  have hA_mahler : (∏ i : Fin d, A i) = (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
    have h_roots : (P.map (Int.castRingHom ℂ)).roots = Finset.univ.val.map (fun i ↦ ι (a i)) := by
      rw [hP_prod, Finset.prod_eq_multiset_prod]
      have h_eq : (Finset.univ.val.map fun i ↦ X - C (ι (a i))).prod =
          ((Finset.univ.val.map (fun i ↦ ι (a i))).map (fun z ↦ X - C z)).prod := by
        rw [Multiset.map_map]
        rfl
      rw [h_eq, Polynomial.roots_multiset_prod_X_sub_C]
    have h_mon : (P.map (Int.castRingHom ℂ)).Monic := (minpoly.monic hα).map _
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, h_mon.leadingCoeff, norm_one,
      one_mul, h_roots, Multiset.map_map]
    exact (Finset.prod_eq_multiset_prod Finset.univ fun i ↦ A i).symm
  have hrow_sq : ∀ ρ : Fin (∑ r, mult r),
      ‖WithLp.toLp 2 (V ρ)‖ ^ 2 = ∑ col : Fin (∑ r, mult r), ‖V ρ col‖ ^ 2 := fun ρ ↦
    EuclideanSpace.norm_sq_eq _
  simp_rw [hrow_sq] at hHad_sq
  have hprod_reidx : (∏ ρ : Fin (∑ r, mult r), ∑ col : Fin (∑ r, mult r), ‖V ρ col‖ ^ 2) =
      ∏ r : Fin (d + S.card * d), ∏ k : Fin (mult r),
        ∑ col : Fin (∑ r, mult r),
          ‖(Polynomial.hasseDeriv (k : ℕ) (X ^ (col : ℕ) : ℂ[X])).eval (nodeC r)‖ ^ 2 := by
    rw [← Fintype.prod_equiv finSigmaFinEquiv
      (fun x ↦ ∑ col : Fin (∑ r, mult r), ‖V (finSigmaFinEquiv x) col‖ ^ 2)
      (fun ρ ↦ ∑ col : Fin (∑ r, mult r), ‖V ρ col‖ ^ 2) (fun _ ↦ rfl)]
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun r _ ↦ Finset.prod_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun col _ ↦ ?_
    dsimp [V]
    rw [Matrix.confluentVandermonde_apply]
    exact congrArg (fun p : (r : Fin (d + S.card * d)) × Fin (mult r) ↦
      ‖(Polynomial.hasseDeriv (p.2 : ℕ) (X ^ (col : ℕ) : ℂ[X])).eval (nodeC p.1)‖ ^ 2)
      (Equiv.symm_apply_apply finSigmaFinEquiv ⟨r, k⟩)
  rw [hprod_reidx, Fin.prod_univ_add] at hHad_sq
  have hleft_bd : (∏ i : Fin d, ∏ k : Fin (mult (Fin.castAdd (S.card * d) i)),
      ∑ col : Fin (∑ r, mult r),
        ‖(Polynomial.hasseDeriv (k : ℕ) (X ^ (col : ℕ) : ℂ[X])).eval
          (nodeC (Fin.castAdd (S.card * d) i))‖ ^ 2) ≤
      (N : ℝ) ^ (d * t ^ 2) * (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (2 * t * N) := by
    have h_each_i : ∀ i : Fin d,
        (∏ k : Fin (mult (Fin.castAdd (S.card * d) i)),
          ∑ col : Fin (∑ r, mult r),
            ‖(Polynomial.hasseDeriv (k : ℕ) (X ^ (col : ℕ) : ℂ[X])).eval
              (nodeC (Fin.castAdd (S.card * d) i))‖ ^ 2) ≤
          (N : ℝ) ^ (t ^ 2) * A i ^ (2 * t * N) := fun i ↦ by
      have hm_eq : mult (Fin.castAdd (S.card * d) i) = t := by
        simp [mult, finSumFinEquiv_symm_apply_castAdd]
      have hnode_i : nodeC (Fin.castAdd (S.card * d) i) = ι (a i) := by
        simp [nodeC, finSumFinEquiv_symm_apply_castAdd]
      rw [hnode_i]
      have h_each_k : ∀ k : Fin t,
          (∑ col : Fin (∑ r, mult r),
            ‖(Polynomial.hasseDeriv (k : ℕ) (X ^ (col : ℕ) : ℂ[X])).eval (ι (a i))‖ ^ 2) ≤
            (N : ℝ) * (N : ℝ) ^ (2 * (k : ℕ)) * A i ^ (2 * N) := fun k ↦ by
        rw [Fin.sum_univ_eq_sum_range (fun j ↦
          ‖(Polynomial.hasseDeriv (k : ℕ) (X ^ j : ℂ[X])).eval (ι (a i))‖ ^ 2)]
        have hhs := Polynomial.sum_sq_norm_eval_hasseDeriv_X_pow_le
          (show ‖ι (a i)‖ ≤ A i from le_max_right _ _) (k : ℕ) (Finset.range (∑ r, mult r))
        refine hhs.trans ?_
        have hterm_le : ∀ j ∈ Finset.range (∑ r, mult r),
            ((j.choose (k : ℕ) : ℝ) * A i ^ (j - (k : ℕ))) ^ 2 ≤
              (N : ℝ) ^ (2 * (k : ℕ)) * A i ^ (2 * N) := fun j hj ↦ by
          have hj_lt : j < N := hM_eq ▸ Finset.mem_range.mp hj
          have hch : (j.choose (k : ℕ) : ℝ) ≤ (N : ℝ) ^ (k : ℕ) := by
            have h1 : j.choose (k : ℕ) ≤ j ^ (k : ℕ) := Nat.choose_le_pow j k
            have h2 : j ^ (k : ℕ) ≤ N ^ (k : ℕ) := Nat.pow_le_pow_left hj_lt.le k
            exact_mod_cast h1.trans h2
          have hApow : A i ^ (j - (k : ℕ)) ≤ A i ^ N :=
            pow_le_pow_right₀ (hA_ge1 i) (by omega)
          have hmul : (j.choose (k : ℕ) : ℝ) * A i ^ (j - (k : ℕ)) ≤
              (N : ℝ) ^ (k : ℕ) * A i ^ N :=
            mul_le_mul hch hApow (by positivity) (by positivity)
          have hsq := pow_le_pow_left₀ (by positivity) hmul 2
          simpa [mul_pow, ← pow_mul, mul_comm (k : ℕ) 2, mul_comm N 2] using hsq
        calc ∑ j ∈ Finset.range (∑ r, mult r), ((j.choose (k : ℕ) : ℝ) * A i ^ (j - (k : ℕ))) ^ 2
            ≤ ∑ _j ∈ Finset.range (∑ r, mult r), (N : ℝ) ^ (2 * (k : ℕ)) * A i ^ (2 * N) :=
              Finset.sum_le_sum hterm_le
          _ = (N : ℝ) * (N : ℝ) ^ (2 * (k : ℕ)) * A i ^ (2 * N) := by
              rw [Finset.sum_const, Finset.card_range, hM_eq, nsmul_eq_mul]; ring
      have h_reidx : (∏ k : Fin (mult (Fin.castAdd (S.card * d) i)),
          ∑ col : Fin (∑ r, mult r),
            ‖(Polynomial.hasseDeriv (k : ℕ) (X ^ (col : ℕ) : ℂ[X])).eval (ι (a i))‖ ^ 2) =
          ∏ k : Fin t, ∑ col : Fin (∑ r, mult r),
            ‖(Polynomial.hasseDeriv (k : ℕ) (X ^ (col : ℕ) : ℂ[X])).eval (ι (a i))‖ ^ 2 :=
        Fintype.prod_equiv (finCongr hm_eq) _ _ fun _ ↦ rfl
      rw [h_reidx]
      refine (Finset.prod_le_prod₀ (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        fun k _ ↦ h_each_k k).trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range, ← pow_add,
        sum_two_mul_add t, ← pow_mul]
      congr 2; ring
    calc (∏ i : Fin d, ∏ k : Fin (mult (Fin.castAdd (S.card * d) i)),
          ∑ col : Fin (∑ r, mult r),
            ‖(Polynomial.hasseDeriv (k : ℕ) (X ^ (col : ℕ) : ℂ[X])).eval
              (nodeC (Fin.castAdd (S.card * d) i))‖ ^ 2)
        ≤ ∏ i : Fin d, ((N : ℝ) ^ (t ^ 2) * A i ^ (2 * t * N)) :=
          Finset.prod_le_prod₀ (fun i _ ↦ Finset.prod_nonneg fun k _ ↦
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun i _ ↦ h_each_i i
      _ = (N : ℝ) ^ (d * t ^ 2) * (∏ i : Fin d, A i) ^ (2 * t * N) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← pow_mul, mul_comm (t ^ 2) d, ← Finset.prod_pow]
      _ = (N : ℝ) ^ (d * t ^ 2) * (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (2 * t * N) := by
          rw [hA_mahler]
  have hright_bd : (∏ k : Fin (S.card * d), ∏ k' : Fin (mult (Fin.natAdd d k)),
      ∑ col : Fin (∑ r, mult r),
        ‖(Polynomial.hasseDeriv (k' : ℕ) (X ^ (col : ℕ) : ℂ[X])).eval
          (nodeC (Fin.natAdd d k))‖ ^ 2) ≤
      (N : ℝ) ^ (d * S.card) *
        (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (2 * N * ∑ p ∈ S, p) := by
    have h_each_k : ∀ k : Fin (S.card * d),
        (∏ k' : Fin (mult (Fin.natAdd d k)),
          ∑ col : Fin (∑ r, mult r),
            ‖(Polynomial.hasseDeriv (k' : ℕ) (X ^ (col : ℕ) : ℂ[X])).eval
              (nodeC (Fin.natAdd d k))‖ ^ 2) ≤
          (N : ℝ) * A (finProdFinEquiv.symm k).2 ^ (2 * (eS (finProdFinEquiv.symm k).1 : ℕ) * N) :=
      fun k ↦ by
        have hm_eq : mult (Fin.natAdd d k) = 1 := by
          simp [mult, finSumFinEquiv_symm_apply_natAdd]
        have hnode_k : nodeC (Fin.natAdd d k) =
            ι (a (finProdFinEquiv.symm k).2) ^ (eS (finProdFinEquiv.symm k).1 : ℕ) := by
          simp [nodeC, finSumFinEquiv_symm_apply_natAdd]
        have h_reidx : (∏ k' : Fin (mult (Fin.natAdd d k)),
            ∑ col : Fin (∑ r, mult r),
              ‖(Polynomial.hasseDeriv (k' : ℕ) (X ^ (col : ℕ) : ℂ[X])).eval
                (nodeC (Fin.natAdd d k))‖ ^ 2) =
            ∏ k' : Fin 1, ∑ col : Fin (∑ r, mult r),
              ‖(Polynomial.hasseDeriv (k' : ℕ) (X ^ (col : ℕ) : ℂ[X])).eval
                (nodeC (Fin.natAdd d k))‖ ^ 2 :=
          Fintype.prod_equiv (finCongr hm_eq) _ _ fun _ ↦ rfl
        rw [h_reidx, Fin.prod_univ_one, hnode_k]
        simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Polynomial.hasseDeriv_zero',
          Polynomial.eval_X_pow]
        have hcol_le : ∀ col : Fin (∑ r, mult r),
            ‖(ι (a (finProdFinEquiv.symm k).2) ^ (eS (finProdFinEquiv.symm k).1 : ℕ)) ^
              (col : ℕ)‖ ^ 2 ≤
              A (finProdFinEquiv.symm k).2 ^ (2 * (eS (finProdFinEquiv.symm k).1 : ℕ) * N) :=
          fun col ↦ by
            rw [norm_pow, norm_pow, ← pow_mul, ← pow_mul, ← mul_assoc]
            have h1 : ‖ι (a (finProdFinEquiv.symm k).2)‖ ^
                ((eS (finProdFinEquiv.symm k).1 : ℕ) * (col : ℕ) * 2) ≤
                A (finProdFinEquiv.symm k).2 ^
                  ((eS (finProdFinEquiv.symm k).1 : ℕ) * (col : ℕ) * 2) :=
              pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
            have hcol_lt : (col : ℕ) < N := hM_eq ▸ col.2
            have h2 : A (finProdFinEquiv.symm k).2 ^
                  ((eS (finProdFinEquiv.symm k).1 : ℕ) * (col : ℕ) * 2) ≤
                A (finProdFinEquiv.symm k).2 ^ (2 * (eS (finProdFinEquiv.symm k).1 : ℕ) * N) :=
              pow_le_pow_right₀ (hA_ge1 _) (by nlinarith only [hcol_lt])
            exact h1.trans h2
        calc (∑ col : Fin (∑ r, mult r),
              ‖(ι (a (finProdFinEquiv.symm k).2) ^ (eS (finProdFinEquiv.symm k).1 : ℕ)) ^
                (col : ℕ)‖ ^ 2)
            ≤ ∑ _col : Fin (∑ r, mult r),
                A (finProdFinEquiv.symm k).2 ^ (2 * (eS (finProdFinEquiv.symm k).1 : ℕ) * N) :=
              Finset.sum_le_sum fun col _ ↦ hcol_le col
          _ = (N : ℝ) * A (finProdFinEquiv.symm k).2 ^
                (2 * (eS (finProdFinEquiv.symm k).1 : ℕ) * N) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hM_eq, nsmul_eq_mul]
    calc (∏ k : Fin (S.card * d), ∏ k' : Fin (mult (Fin.natAdd d k)),
          ∑ col : Fin (∑ r, mult r),
            ‖(Polynomial.hasseDeriv (k' : ℕ) (X ^ (col : ℕ) : ℂ[X])).eval
              (nodeC (Fin.natAdd d k))‖ ^ 2)
        ≤ ∏ k : Fin (S.card * d),
            ((N : ℝ) * A (finProdFinEquiv.symm k).2 ^
              (2 * (eS (finProdFinEquiv.symm k).1 : ℕ) * N)) :=
          Finset.prod_le_prod₀ (fun k _ ↦ Finset.prod_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun k _ ↦ h_each_k k
      _ = ∏ pi : Fin S.card × Fin d,
            ((N : ℝ) * A pi.2 ^ (2 * (eS pi.1 : ℕ) * N)) :=
          (Fintype.prod_equiv finProdFinEquiv
            (fun pi : Fin S.card × Fin d ↦
              (N : ℝ) * A pi.2 ^ (2 * (eS pi.1 : ℕ) * N))
            (fun k : Fin (S.card * d) ↦
              (N : ℝ) * A (finProdFinEquiv.symm k).2 ^
                (2 * (eS (finProdFinEquiv.symm k).1 : ℕ) * N))
            (fun _ ↦ by simp)).symm
      _ = ∏ b : Fin S.card, ((N : ℝ) ^ d * (∏ i : Fin d, A i) ^ (2 * (eS b : ℕ) * N)) := by
          rw [Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun b _ ↦ ?_
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Finset.prod_pow]
      _ = (N : ℝ) ^ (d * S.card) *
            (∏ i : Fin d, A i) ^ (2 * N * ∑ b : Fin S.card, (eS b : ℕ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← pow_mul, Finset.prod_pow_eq_pow_sum]
          congr 2
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
      _ = (N : ℝ) ^ (d * S.card) *
            (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (2 * N * ∑ p ∈ S, p) := by
          rw [hA_mahler]
          have hsum_S : (∑ b : Fin S.card, (eS b : ℕ)) = ∑ p ∈ S, p :=
            Finset.sum_bij (fun b _ ↦ (eS b : ℕ)) (fun b _ ↦ (eS b).2)
              (fun _ _ _ _ h ↦ eS.injective (Subtype.ext h))
              (fun p hp ↦ ⟨eS.symm ⟨p, hp⟩, Finset.mem_univ _, by simp⟩)
              (fun _ _ ↦ rfl)
          rw [hsum_S]
  -- Step 3: Combine the arithmetic lower bound and Hadamard upper bound, then take logarithms.
  have hcomb : (∏ p ∈ S, (p : ℝ) ^ (2 * d * t)) ≤
      (N : ℝ) ^ (d * (t ^ 2 + S.card)) *
        (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (2 * d * (t + S.card) * (t + ∑ p ∈ S, p)) := by
    have hmul := mul_le_mul hleft_bd hright_bd
      (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_nonneg (by positivity) (pow_nonneg (Polynomial.mahlerMeasure_nonneg _) _))
    have htot := hdet_low.trans (hHad_sq.trans hmul)
    refine htot.trans_eq ?_
    have h_N : (N : ℝ) ^ (d * t ^ 2) * (N : ℝ) ^ (d * S.card) =
        (N : ℝ) ^ (d * (t ^ 2 + S.card)) := by
      rw [← pow_add, ← Nat.mul_add]
    have h_M : (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (2 * t * N) *
          (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (2 * N * ∑ p ∈ S, p) =
        (P.map (Int.castRingHom ℂ)).mahlerMeasure ^
          (2 * d * (t + S.card) * (t + ∑ p ∈ S, p)) := by
      rw [← pow_add]
      congr 1
      dsimp [N]
      ring
    calc (N : ℝ) ^ (d * t ^ 2) * (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (2 * t * N) *
          ((N : ℝ) ^ (d * S.card) *
            (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (2 * N * ∑ p ∈ S, p))
        = ((N : ℝ) ^ (d * t ^ 2) * (N : ℝ) ^ (d * S.card)) *
            ((P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (2 * t * N) *
              (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (2 * N * ∑ p ∈ S, p)) := by ring
      _ = (N : ℝ) ^ (d * (t ^ 2 + S.card)) *
            (P.map (Int.castRingHom ℂ)).mahlerMeasure ^
              (2 * d * (t + S.card) * (t + ∑ p ∈ S, p)) := by rw [h_N, h_M]
  have hLHS_pos : 0 < (∏ p ∈ S, (p : ℝ) ^ (2 * d * t)) :=
    Finset.prod_pos fun p hp ↦ pow_pos (Nat.cast_pos.mpr (hS_prime p hp).pos) _
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.mul_pos hd_pos (by omega))
  have hM_pos : 0 < (P.map (Int.castRingHom ℂ)).mahlerMeasure :=
    Polynomial.mahlerMeasure_pos_of_ne_zero ((minpoly.monic hα).map (Int.castRingHom ℂ)).ne_zero
  have hlog := Real.log_le_log hLHS_pos hcomb
  rw [Real.log_prod (fun p hp ↦ (pow_pos (Nat.cast_pos.mpr (hS_prime p hp).pos) _).ne'),
    Real.log_mul (pow_pos hN_pos _).ne' (pow_pos hM_pos _).ne'] at hlog
  simp_rw [Real.log_pow] at hlog
  have hlog_lhs : (∑ p ∈ S, ((2 * d * t : ℕ) : ℝ) * Real.log (p : ℝ)) =
      (2 * d : ℝ) * ((t : ℝ) * ∑ p ∈ S, Real.log (p : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    push_cast; ring
  have hlog_rhs : ((d * (t ^ 2 + S.card) : ℕ) : ℝ) * Real.log (N : ℝ) +
      ((2 * d * (t + S.card) * (t + ∑ p ∈ S, p) : ℕ) : ℝ) *
        Real.log (P.map (Int.castRingHom ℂ)).mahlerMeasure =
      (2 * d : ℝ) * ((((t ^ 2 + S.card : ℕ) : ℝ) / 2) * Real.log (N : ℝ) +
        (((t + S.card : ℕ) : ℝ) * ((t : ℝ) + ∑ p ∈ S, (p : ℝ))) *
          (P.map (Int.castRingHom ℂ)).logMahlerMeasure) := by
    rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
    push_cast
    ring
  rw [hlog_lhs, hlog_rhs] at hlog
  exact le_of_mul_le_mul_left hlog (by positivity)

end PaperLib.NumberTheory.MahlerMeasure
