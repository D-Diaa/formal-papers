/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import TauCeti.NumberTheory.Height.MahlerMeasure

import PaperLib.Analysis.Complex.RoucheDisk
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Topology.Order.IntermediateValue

/-!
# Necessity of the Small-Measure Hypothesis in Dubickas's Separation Theorem

This module proves that the small-measure hypothesis (or the additive `-log M(z)` term in the
global Dubickas–Liouville bound) in Dubickas's separation theorem is essential: in every degree
`d ≥ 3` and for every `ε > 0`, an explicit family of monic irreducible trinomial-perturbation
integer polynomials `X^(d-2) (X - 1) (X - q) - 1` produces a nonzero real algebraic unit
`z ∈ (0, 1)` of degree `d` violating `|z - 1| ≥ exp(-(π / 4 + ε) √(d log d log M(z)))`.
All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.NumberField.dubickas_separation_sharpness_large_mahlerMeasure`: explicit algebraic unit
  counterexample family in every degree `d ≥ 3`.

## References

* A. Dubickas, *On algebraic numbers of small measure*,
  Lithuanian Mathematical Journal **35** (1995), 333–342.
-/

open scoped Polynomial Real
open Polynomial (X C)

public section

namespace PaperLib.NumberField

private lemma norm_multiset_prod (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]

private lemma map_intCast_ne_zero {S : Type*} [Ring S] [CharZero S]
    {p : ℤ[X]} (hp : p ≠ 0) : p.map (Int.castRingHom S) ≠ 0 := by
  intro h
  exact hp (Polynomial.map_injective _ (RingHom.injective_int _) (by simpa using h))

private lemma multiset_prod_le_one_of_nonneg {s : Multiset ℝ}
    (h0 : ∀ x ∈ s, 0 ≤ x) (h1 : ∀ x ∈ s, x ≤ 1) : s.prod ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.prod_cons]
    have hs0 : 0 ≤ s.prod := Multiset.prod_nonneg fun x hx ↦ h0 x (Multiset.mem_cons_of_mem hx)
    have hs1 : s.prod ≤ 1 := ih (fun x hx ↦ h0 x (Multiset.mem_cons_of_mem hx))
      (fun x hx ↦ h1 x (Multiset.mem_cons_of_mem hx))
    calc a * s.prod ≤ 1 * s.prod :=
          mul_le_mul_of_nonneg_right (h1 a (Multiset.mem_cons_self _ _)) hs0
      _ = s.prod := one_mul _
      _ ≤ 1 := hs1

private lemma one_sub_two_div_pow_ge {q : ℝ} (_hq : 0 < q) (_h2q : 2 / q ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * (2 / q) ≤ (1 - 2 / q) ^ m := by
  have h_ge : -2 ≤ -(2 / q) := by linarith
  simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow h_ge m

private lemma poly_irreducible_of_roots_erase_norm_lt_one (P : ℤ[X]) (hP_monic : P.Monic)
    (hP_deg : 0 < P.natDegree) (hP_coeff0 : P.coeff 0 = -1) (αd : ℝ) (hαd_ge1 : 1 ≤ αd)
    (hαd_mem : (αd : ℂ) ∈ (P.map (Int.castRingHom ℂ)).roots)
    (hroots_lt1 :
      ∀ w ∈ (P.map (Int.castRingHom ℂ)).roots.erase (αd : ℂ), ‖w‖ < 1) :
    Irreducible P := by
  set Pℂ : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hPℂ_ne : Pℂ ≠ 0 := map_intCast_ne_zero hP_monic.ne_zero
  refine ⟨Polynomial.not_isUnit_of_natDegree_pos P hP_deg, fun A B hAB ↦ ?_⟩
  have hAB_lc : A.leadingCoeff * B.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hAB, hP_monic.leadingCoeff]
  have hA_ne : A ≠ 0 := by rintro rfl; simp at hAB_lc
  have hB_ne : B ≠ 0 := by rintro rfl; simp at hAB_lc
  have hA_unit_lc : IsUnit A.leadingCoeff := IsUnit.of_mul_eq_one _ hAB_lc
  have hB_unit_lc : IsUnit B.leadingCoeff :=
    IsUnit.of_mul_eq_one _ (mul_comm A.leadingCoeff B.leadingCoeff ▸ hAB_lc)
  set Aℂ : ℂ[X] := A.map (Int.castRingHom ℂ)
  set Bℂ : ℂ[X] := B.map (Int.castRingHom ℂ)
  have hAℂ_ne : Aℂ ≠ 0 := map_intCast_ne_zero hA_ne
  have hBℂ_ne : Bℂ ≠ 0 := map_intCast_ne_zero hB_ne
  have hPℂ_mul : Pℂ = Aℂ * Bℂ := by
    simp only [Pℂ, Aℂ, Bℂ, hAB, Polynomial.map_mul]
  have hroots_add : Pℂ.roots = Aℂ.roots + Bℂ.roots := by
    rw [hPℂ_mul, Polynomial.roots_mul (mul_ne_zero hAℂ_ne hBℂ_ne)]
  have key : ∀ C : ℤ[X], C ≠ 0 → IsUnit C.leadingCoeff → C ∣ P →
      (αd : ℂ) ∉ (C.map (Int.castRingHom ℂ)).roots → IsUnit C := by
    intro C hC_ne hC_lc hCdvd hαd_not
    set Cℂ : ℂ[X] := C.map (Int.castRingHom ℂ)
    have hCℂ_ne : Cℂ ≠ 0 := map_intCast_ne_zero hC_ne
    rcases hCdvd with ⟨D, hCD⟩
    have hD_ne : D ≠ 0 := by rintro rfl; simp [hP_monic.ne_zero] at hCD
    set Dℂ : ℂ[X] := D.map (Int.castRingHom ℂ)
    have hDℂ_ne : Dℂ ≠ 0 := map_intCast_ne_zero hD_ne
    have hCDℂ : Pℂ = Cℂ * Dℂ := by simp only [Pℂ, Cℂ, Dℂ, hCD, Polynomial.map_mul]
    have hCD_roots : Pℂ.roots = Cℂ.roots + Dℂ.roots := by
      rw [hCDℂ, Polynomial.roots_mul (mul_ne_zero hCℂ_ne hDℂ_ne)]
    have hC_sub : ∀ w ∈ Cℂ.roots, w ∈ Pℂ.roots.erase (αd : ℂ) := by
      intro w hw
      have hw_ne : w ≠ (αd : ℂ) := fun heq ↦ hαd_not (heq ▸ hw)
      have hw_P : w ∈ Pℂ.roots := by
        rw [hCD_roots]
        exact Multiset.mem_add.mpr (Or.inl hw)
      exact (Multiset.mem_erase_of_ne hw_ne).mpr hw_P
    have hC_lt1 : ∀ w ∈ Cℂ.roots, ‖w‖ < 1 := fun w hw ↦ hroots_lt1 w (hC_sub w hw)
    have hC_deg0 : C.natDegree = 0 := by
      by_contra hdeg_ne
      have hCℂ_deg : 1 ≤ Cℂ.roots.card := by
        rw [(IsAlgClosed.splits Cℂ).natDegree_eq_card_roots.symm,
          Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)]
        omega
      have hCℂ_roots_ne : Cℂ.roots ≠ 0 := by
        intro h0
        rw [h0, Multiset.card_zero] at hCℂ_deg
        omega
      obtain ⟨w₀, hw₀⟩ := Multiset.exists_mem_of_ne_zero hCℂ_roots_ne
      have hsplitC : Cℂ = Polynomial.C Cℂ.leadingCoeff *
          (Cℂ.roots.map fun w ↦ X - Polynomial.C w).prod :=
        (IsAlgClosed.splits Cℂ).eq_prod_roots
      have heval0 : ‖Cℂ.eval 0‖ = ‖Cℂ.leadingCoeff‖ * (Cℂ.roots.map norm).prod := by
        conv_lhs => rw [hsplitC]
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, norm_mul,
          norm_multiset_prod, Multiset.map_map, Multiset.map_map]
        congr 1
        refine congrArg Multiset.prod (Multiset.map_congr rfl fun w _ ↦ ?_)
        simp [Function.comp_def]
      have hC0_abs : ‖Cℂ.eval 0‖ = 1 := by
        have hC0_dvd : C.coeff 0 ∣ P.coeff 0 := by
          have := congrArg (fun p : ℤ[X] ↦ p.coeff 0) hCD
          rw [Polynomial.mul_coeff_zero] at this
          exact ⟨D.coeff 0, this⟩
        rw [hP_coeff0] at hC0_dvd
        have hC0_unit : IsUnit (C.coeff 0) :=
          isUnit_of_dvd_one (by simpa using hC0_dvd.neg_right)
        have hC0_eq : |C.coeff 0| = 1 := Int.isUnit_iff_abs_eq.mp hC0_unit
        have hev : Cℂ.eval 0 = ((C.coeff 0 : ℤ) : ℂ) := by
          simp [Cℂ, Polynomial.coeff_zero_eq_eval_zero]
        rw [hev, Complex.norm_intCast]
        exact_mod_cast hC0_eq
      have hClc_abs : ‖Cℂ.leadingCoeff‖ = 1 := by
        have hClc_eq : Cℂ.leadingCoeff = (C.leadingCoeff : ℂ) := by
          rw [Polynomial.leadingCoeff_map_of_injective (RingHom.injective_int _)]
          simp
        rw [hClc_eq, Complex.norm_intCast]
        exact_mod_cast Int.isUnit_iff_abs_eq.mp hC_lc
      have hprod_lt1 : (Cℂ.roots.map norm).prod < 1 := by
        have hconsC := Multiset.cons_erase hw₀
        have hrest_le1 : ((Cℂ.roots.erase w₀).map norm).prod ≤ 1 := by
          refine multiset_prod_le_one_of_nonneg (fun x hx ↦ ?_) (fun x hx ↦ ?_)
          · rcases Multiset.mem_map.mp hx with ⟨u, _, rfl⟩
            exact norm_nonneg u
          · rcases Multiset.mem_map.mp hx with ⟨u, hu, rfl⟩
            exact (hC_lt1 u (Multiset.mem_of_mem_erase hu)).le
        rw [← hconsC, Multiset.map_cons, Multiset.prod_cons]
        have hw₀_lt1 : ‖w₀‖ < 1 := hC_lt1 w₀ hw₀
        calc ‖w₀‖ * ((Cℂ.roots.erase w₀).map norm).prod
            ≤ ‖w₀‖ * 1 := mul_le_mul_of_nonneg_left hrest_le1 (norm_nonneg w₀)
          _ = ‖w₀‖ := mul_one _
          _ < 1 := hw₀_lt1
      rw [hC0_abs, hClc_abs, one_mul] at heval0
      linarith
    have hC_eq := Polynomial.eq_C_of_natDegree_eq_zero hC_deg0
    rw [hC_eq, Polynomial.leadingCoeff_C] at hC_lc
    rw [hC_eq]
    exact Polynomial.isUnit_C.mpr hC_lc
  have hαd_not_erase : (αd : ℂ) ∉ Pℂ.roots.erase (αd : ℂ) := by
    intro hm
    have hlt1 := hroots_lt1 (αd : ℂ) hm
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le zero_lt_one hαd_ge1)]
      at hlt1
    linarith
  by_cases hαd_A : (αd : ℂ) ∈ Aℂ.roots
  · right
    have hαd_not_B : (αd : ℂ) ∉ Bℂ.roots := by
      intro hαd_B
      have hcons_sub :
          ((αd : ℂ) ::ₘ (Bℂ.roots.erase (αd : ℂ))) + (Aℂ.roots.erase (αd : ℂ)) =
            Pℂ.roots.erase (αd : ℂ) := by
        have h1 : Pℂ.roots = (αd : ℂ) ::ₘ (Pℂ.roots.erase (αd : ℂ)) :=
          (Multiset.cons_erase hαd_mem).symm
        have h2 : Aℂ.roots = (αd : ℂ) ::ₘ (Aℂ.roots.erase (αd : ℂ)) :=
          (Multiset.cons_erase hαd_A).symm
        have h3 : Bℂ.roots = (αd : ℂ) ::ₘ (Bℂ.roots.erase (αd : ℂ)) :=
          (Multiset.cons_erase hαd_B).symm
        have hsum := hroots_add
        rw [h1, h2, h3] at hsum
        have hsum2 : (αd : ℂ) ::ₘ (Pℂ.roots.erase (αd : ℂ)) =
            (αd : ℂ) ::ₘ (((αd : ℂ) ::ₘ (Bℂ.roots.erase (αd : ℂ))) +
              (Aℂ.roots.erase (αd : ℂ))) := by
          rw [hsum, Multiset.cons_add, Multiset.add_cons, Multiset.cons_add,
            Multiset.add_comm (Aℂ.roots.erase _)]
        exact (Multiset.cons_inj_right _ |>.mp hsum2).symm
      have hm : (αd : ℂ) ∈ Pℂ.roots.erase (αd : ℂ) := by
        rw [← hcons_sub]
        exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))
      exact hαd_not_erase hm
    exact key B hB_ne hB_unit_lc ⟨A, by rw [hAB, mul_comm]⟩ hαd_not_B
  · left
    exact key A hA_ne hA_unit_lc ⟨B, hAB⟩ hαd_A

private lemma trinomial_perturb_roots_disk_bound {d q : ℕ} (hd : 3 ≤ d) (hq : 10 * d ≤ q) :
    let P : ℤ[X] := X ^ (d - 2) * (X - 1) * (X - C (q : ℤ)) - 1
    let Pℂ : ℂ[X] := P.map (Int.castRingHom ℂ)
    ∃ z αd : ℝ,
      0 < z ∧ z < 1 ∧ ‖(z : ℂ) - 1‖ < 2 / (q : ℝ) ∧
      (q : ℝ) < αd ∧ αd < (q : ℝ) + 1 ∧
      P.Monic ∧ P.natDegree = d ∧ P.coeff 0 = -1 ∧
      Pℂ ≠ 0 ∧ Pℂ.Monic ∧ Pℂ.natDegree = d ∧
      (z : ℂ) ∈ Pℂ.roots ∧ (αd : ℂ) ∈ Pℂ.roots ∧
      ∀ w ∈ Pℂ.roots.erase (αd : ℂ), ‖w‖ < 1 := by
  intro P Pℂ
  have hq_ge30 : 30 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_ge30R : (30 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge30
  have hq_ge10dR : 10 * (d : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  set Pℝ : ℝ[X] := P.map (Int.castRingHom ℝ)
  set Qℂ : ℂ[X] := X ^ (d - 2) * (X - 1) * (X - C (q : ℂ))
  have hP_eval_eq : ∀ x : ℝ, Pℝ.eval x = x ^ (d - 2) * (x - 1) * (x - (q : ℝ)) - 1 := by
    intro x
    simp [Pℝ, P]
  have hQℂ_eval_eq : ∀ w : ℂ, Qℂ.eval w = w ^ (d - 2) * (w - 1) * (w - (q : ℂ)) := by
    intro w
    simp [Qℂ]
  have hPℂ_eq : Pℂ = Qℂ + (-1 : ℂ[X]) := by
    simp only [Pℂ, P, Qℂ, sub_eq_add_neg]
    simp [Polynomial.map_mul, Polynomial.map_pow]
  have hP_deg_aux : (X ^ (d - 2) * (X - 1) * (X - C (q : ℤ)) : ℤ[X]).Monic ∧
      (X ^ (d - 2) * (X - 1) * (X - C (q : ℤ)) : ℤ[X]).natDegree = d := by
    have hm1 : (X ^ (d - 2) : ℤ[X]).Monic := Polynomial.monic_X_pow (d - 2)
    have hm2 : (X - 1 : ℤ[X]).Monic := Polynomial.monic_X_sub_C 1
    have hm3 : (X - C (q : ℤ) : ℤ[X]).Monic := Polynomial.monic_X_sub_C (q : ℤ)
    have hm : (X ^ (d - 2) * (X - 1) * (X - C (q : ℤ)) : ℤ[X]).Monic :=
      (hm1.mul hm2).mul hm3
    have hdeg12 : ((X ^ (d - 2) : ℤ[X]) * (X - 1)).natDegree = (d - 2) + 1 := by
      rw [hm1.natDegree_mul hm2, Polynomial.natDegree_X_pow, ← Polynomial.C_1,
        Polynomial.natDegree_X_sub_C]
    have hdeg : (X ^ (d - 2) * (X - 1) * (X - C (q : ℤ)) : ℤ[X]).natDegree = d := by
      rw [(hm1.mul hm2).natDegree_mul hm3, hdeg12, Polynomial.natDegree_X_sub_C]
      omega
    exact ⟨hm, hdeg⟩
  have hP_monic : P.Monic := by
    refine hP_deg_aux.1.sub_of_left ?_
    rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hP_deg_aux.1.ne_zero, hP_deg_aux.2]
    exact_mod_cast (by omega : 0 < d)
  have hP_deg : P.natDegree = d := by
    change (X ^ (d - 2) * (X - 1) * (X - C (q : ℤ)) - 1 : ℤ[X]).natDegree = d
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact hP_deg_aux.2
    · rw [hP_deg_aux.2, Polynomial.natDegree_one]
      omega
  have hP_coeff0 : P.coeff 0 = -1 := by
    have hmul0 : (X ^ (d - 2) * (X - 1) * (X - C (q : ℤ)) : ℤ[X]).coeff 0 = 0 := by
      simp only [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, zero_pow (by omega : d - 2 ≠ 0), zero_mul]
    simp only [P, Polynomial.coeff_sub, hmul0, AddMonoidAlgebra.coeff_one_zero, zero_sub]
  have hPℂ_ne : Pℂ ≠ 0 := map_intCast_ne_zero hP_monic.ne_zero
  have hPℂ_monic : Pℂ.Monic := hP_monic.map (Int.castRingHom ℂ)
  have hPℂ_deg : Pℂ.natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _), hP_deg]
  have hPℝ_1 : Pℝ.eval 1 < 0 := by
    rw [hP_eval_eq 1]
    norm_num
  have hbern : (4 / 5 : ℝ) < (1 - 2 / (q : ℝ)) ^ (d - 2) := by
    have h2q : 2 / (q : ℝ) ≤ 1 := by rw [div_le_one hq_pos]; linarith
    have h1 := one_sub_two_div_pow_ge hq_pos h2q (d - 2)
    have hd2_le : ((d - 2 : ℕ) : ℝ) * (2 / (q : ℝ)) < 1 / 5 := by
      have hd2_lt : ((d - 2 : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : d - 2 < d)
      have hmul : (d : ℝ) * (2 / (q : ℝ)) ≤ 1 / 5 := by
        rw [mul_div_assoc', div_le_iff₀ hq_pos]
        linarith
      nlinarith [show 0 < 2 / (q : ℝ) by positivity]
    linarith
  have hPℝ_left : 0 < Pℝ.eval (1 - 2 / (q : ℝ)) := by
    rw [hP_eval_eq (1 - 2 / (q : ℝ))]
    have hfac : (1 - 2 / (q : ℝ) - 1) * (1 - 2 / (q : ℝ) - (q : ℝ)) =
        2 - 2 / (q : ℝ) + 4 / (q : ℝ) ^ 2 := by
      field_simp [hq_pos.ne']
      ring
    rw [mul_assoc, hfac]
    have h29 : (29 / 15 : ℝ) ≤ 2 - 2 / (q : ℝ) + 4 / (q : ℝ) ^ 2 := by
      have h2q : 2 / (q : ℝ) ≤ 1 / 15 := by
        rw [div_le_div_iff₀ hq_pos (by norm_num)]
        linarith
      have h4q : 0 ≤ 4 / (q : ℝ) ^ 2 := by positivity
      linarith
    nlinarith [show (0 : ℝ) < 4 / 5 by norm_num]
  have hle_left : 1 - 2 / (q : ℝ) ≤ 1 := by linarith [show 0 < 2 / (q : ℝ) by positivity]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (Pℝ.eval 1) (Pℝ.eval (1 - 2 / (q : ℝ))) :=
    ⟨hPℝ_1.le, hPℝ_left.le⟩
  obtain ⟨z, hz_Icc, hz_eval⟩ :=
    intermediate_value_Icc' hle_left Pℝ.continuous.continuousOn h0_mem
  have hz_gt_left : 1 - 2 / (q : ℝ) < z := by
    refine lt_of_le_of_ne hz_Icc.1 ?_
    intro heq
    rw [← heq] at hz_eval
    linarith [hPℝ_left]
  have hz_lt1 : z < 1 := by
    refine lt_of_le_of_ne hz_Icc.2 ?_
    intro heq
    rw [heq] at hz_eval
    linarith [hPℝ_1]
  have hz_pos : 0 < z := by
    have : (0 : ℝ) < 1 - 2 / (q : ℝ) := by
      linarith [show 2 / (q : ℝ) < 1 by rw [div_lt_one hq_pos]; linarith]
    linarith
  have hz_dist1 : ‖(z : ℂ) - 1‖ < 2 / (q : ℝ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr hz_lt1)]
    linarith
  have hPℝ_q : Pℝ.eval (q : ℝ) < 0 := by
    rw [hP_eval_eq (q : ℝ)]
    norm_num
  have hPℝ_q1 : 0 < Pℝ.eval ((q : ℝ) + 1) := by
    rw [hP_eval_eq ((q : ℝ) + 1)]
    have hpow : (1 : ℝ) ≤ ((q : ℝ) + 1) ^ (d - 2) :=
      one_le_pow₀ (by linarith)
    nlinarith
  have h0_mem_q : (0 : ℝ) ∈ Set.Icc (Pℝ.eval (q : ℝ)) (Pℝ.eval ((q : ℝ) + 1)) :=
    ⟨hPℝ_q.le, hPℝ_q1.le⟩
  obtain ⟨αd, hαd_Icc, hαd_eval⟩ :=
    intermediate_value_Icc (by linarith : (q : ℝ) ≤ (q : ℝ) + 1)
      Pℝ.continuous.continuousOn h0_mem_q
  have hαd_gt_q : (q : ℝ) < αd := by
    refine lt_of_le_of_ne hαd_Icc.1 ?_
    intro heq
    rw [← heq] at hαd_eval
    linarith [hPℝ_q]
  have hαd_lt_q1 : αd < (q : ℝ) + 1 := by
    refine lt_of_le_of_ne hαd_Icc.2 ?_
    intro heq
    rw [heq] at hαd_eval
    linarith [hPℝ_q1]
  have hPℂ_eval_eq : ∀ w : ℂ, Pℂ.eval w = w ^ (d - 2) * (w - 1) * (w - (q : ℂ)) - 1 := by
    intro w
    rw [hPℂ_eq, Polynomial.eval_add, hQℂ_eval_eq, Polynomial.eval_neg, Polynomial.eval_one]
    ring
  have hz_mem_roots : (z : ℂ) ∈ Pℂ.roots := by
    refine (Polynomial.mem_roots hPℂ_ne).mpr ?_
    rw [Polynomial.IsRoot.def, hPℂ_eval_eq (z : ℂ)]
    have hz_eq : Pℝ.eval z = 0 := hz_eval
    rw [hP_eval_eq z] at hz_eq
    norm_cast
  have hαd_mem_roots : (αd : ℂ) ∈ Pℂ.roots := by
    refine (Polynomial.mem_roots hPℂ_ne).mpr ?_
    rw [Polynomial.IsRoot.def, hPℂ_eval_eq (αd : ℂ)]
    have hαd_eq : Pℝ.eval αd = 0 := hαd_eval
    rw [hP_eval_eq αd] at hαd_eq
    norm_cast
  have hQℂ_roots : Qℂ.roots =
      (d - 2) • {(0 : ℂ)} + {(1 : ℂ), (q : ℂ)} := by
    have h1 : Qℂ = (X ^ (d - 2) : ℂ[X]) * ((X - C (1 : ℂ)) * (X - C (q : ℂ))) := by
      simp only [Qℂ, map_one]; ring
    rw [h1, Polynomial.roots_mul, Polynomial.roots_mul, Polynomial.roots_X_pow,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    · simp
    · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) (Polynomial.X_sub_C_ne_zero (q : ℂ))
    · refine mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) ?_
      exact mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) (Polynomial.X_sub_C_ne_zero (q : ℂ))
  have hcount_big : Pℂ.roots.countP (fun w ↦ ‖w‖ < 1 + 2 / (q : ℝ)) = d - 1 := by
    have hR_pos : 0 < 1 + 2 / (q : ℝ) := by positivity
    have hlt_sphere : ∀ w ∈ Metric.sphere (0 : ℂ) (1 + 2 / (q : ℝ)),
        ‖(-1 : ℂ[X]).eval w‖ < ‖Qℂ.eval w‖ := by
      intro w hw
      have hwnorm : ‖w‖ = 1 + 2 / (q : ℝ) := by
        simpa [Metric.mem_sphere, dist_zero_right] using hw
      have hpow_ge : 1 ≤ ‖w‖ ^ (d - 2) :=
        one_le_pow₀ (by linarith [show 0 < 2 / (q : ℝ) by positivity])
      have hw1_ge : 2 / (q : ℝ) ≤ ‖w - 1‖ := by
        have h := norm_sub_norm_le w 1
        simp only [norm_one] at h
        linarith
      have hwq_ge : (q : ℝ) - 1 - 2 / (q : ℝ) ≤ ‖w - (q : ℂ)‖ := by
        have h := norm_sub_norm_le (q : ℂ) w
        rw [norm_sub_rev (q : ℂ) w, Complex.norm_natCast] at h
        linarith
      have hprod_gt : 1 < ‖w‖ ^ (d - 2) * ‖w - 1‖ * ‖w - (q : ℂ)‖ := by
        have h1 : (2 / (q : ℝ)) * ((q : ℝ) - 1 - 2 / (q : ℝ)) ≤ ‖w - 1‖ * ‖w - (q : ℂ)‖ :=
          mul_le_mul hw1_ge hwq_ge
            (by linarith [show 2 / (q : ℝ) < 1 by rw [div_lt_one hq_pos]; linarith])
            (norm_nonneg _)
        have h2 : 1 < (2 / (q : ℝ)) * ((q : ℝ) - 1 - 2 / (q : ℝ)) := by
          have heq : (2 / (q : ℝ)) * ((q : ℝ) - 1 - 2 / (q : ℝ)) =
              2 - 2 / (q : ℝ) - 4 / (q : ℝ) ^ 2 := by
            field_simp [hq_pos.ne']
            ring
          rw [heq]
          have h2q : 2 / (q : ℝ) ≤ 1 / 15 := by
            rw [div_le_div_iff₀ hq_pos (by norm_num)]; linarith
          have h4q : 4 / (q : ℝ) ^ 2 ≤ 4 / 900 := by
            gcongr
            nlinarith
          linarith
        have h3 : 1 * (‖w - 1‖ * ‖w - (q : ℂ)‖) ≤
            ‖w‖ ^ (d - 2) * (‖w - 1‖ * ‖w - (q : ℂ)‖) :=
          mul_le_mul_of_nonneg_right hpow_ge (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        linarith
      rw [hQℂ_eval_eq, norm_mul, norm_mul, norm_pow]
      simpa using hprod_gt
    have hrou := Polynomial.roots_countP_norm_lt_add_eq hR_pos hlt_sphere
    rw [← hPℂ_eq] at hrou
    simp only [sub_zero] at hrou
    rw [hrou, hQℂ_roots, Multiset.countP_add, Multiset.countP_nsmul]
    rw [show ({(0 : ℂ)} : Multiset ℂ) = (0 : ℂ) ::ₘ 0 from rfl,
      show ({(1 : ℂ), (q : ℂ)} : Multiset ℂ) = (1 : ℂ) ::ₘ (q : ℂ) ::ₘ 0 from rfl]
    simp only [Multiset.countP_cons, Multiset.countP_zero]
    have h0_in : ‖(0 : ℂ)‖ < 1 + 2 / (q : ℝ) := by simpa using hR_pos
    have h1_in : ‖(1 : ℂ)‖ < 1 + 2 / (q : ℝ) := by
      simp only [norm_one, lt_add_iff_pos_right]; positivity
    have hq_out : ¬ ‖(q : ℂ)‖ < 1 + 2 / (q : ℝ) := by
      rw [Complex.norm_natCast, not_lt]
      have : 2 / (q : ℝ) < 1 := by rw [div_lt_one hq_pos]; linarith
      linarith
    simp only [h0_in, h1_in, hq_out, ite_true, ite_false]
    omega
  have hcount_small : Pℂ.roots.countP (fun w ↦ ‖w - 1‖ < 2 / (q : ℝ)) = 1 := by
    have hR_pos : 0 < 2 / (q : ℝ) := by positivity
    have hlt_sphere : ∀ w ∈ Metric.sphere (1 : ℂ) (2 / (q : ℝ)),
        ‖(-1 : ℂ[X]).eval w‖ < ‖Qℂ.eval w‖ := by
      intro w hw
      have hw1 : ‖w - 1‖ = 2 / (q : ℝ) := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
      have hw_ge : 1 - 2 / (q : ℝ) ≤ ‖w‖ := by
        have h := norm_sub_norm_le (1 : ℂ) w
        rw [norm_sub_rev 1 w, norm_one] at h
        linarith
      have hpow_ge : (4 / 5 : ℝ) < ‖w‖ ^ (d - 2) := by
        have h1 : (1 - 2 / (q : ℝ)) ^ (d - 2) ≤ ‖w‖ ^ (d - 2) :=
          pow_le_pow_left₀ (by linarith [show 2 / (q : ℝ) < 1 by rw [div_lt_one hq_pos]; linarith])
            hw_ge (d - 2)
        linarith
      have hw_le : ‖w‖ ≤ 1 + 2 / (q : ℝ) := by
        have heq : w = (w - 1) + 1 := by ring
        calc ‖w‖ = ‖(w - 1) + 1‖ := by rw [← heq]
          _ ≤ ‖w - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ = 1 + 2 / (q : ℝ) := by rw [hw1, norm_one]; ring
      have hwq_ge : (9 / 10 : ℝ) * (q : ℝ) < ‖w - (q : ℂ)‖ := by
        have h := norm_sub_norm_le (q : ℂ) w
        rw [norm_sub_rev (q : ℂ) w, Complex.norm_natCast] at h
        have h2q : 2 / (q : ℝ) < 1 := by rw [div_lt_one hq_pos]; linarith
        linarith
      have hprod_gt : 1 < ‖w‖ ^ (d - 2) * ‖w - 1‖ * ‖w - (q : ℂ)‖ := by
        have h1 : (4 / 5 : ℝ) * (2 / (q : ℝ)) * ((9 / 10 : ℝ) * (q : ℝ)) <
            ‖w‖ ^ (d - 2) * ‖w - 1‖ * ‖w - (q : ℂ)‖ := by
          have hsub1 : (4 / 5 : ℝ) * (2 / (q : ℝ)) < ‖w‖ ^ (d - 2) * ‖w - 1‖ := by
            rw [hw1]
            exact mul_lt_mul_of_pos_right hpow_ge (by positivity)
          exact mul_lt_mul hsub1 hwq_ge.le (by positivity)
            (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
        have hval : (4 / 5 : ℝ) * (2 / (q : ℝ)) * ((9 / 10 : ℝ) * (q : ℝ)) = 36 / 25 := by
          field_simp [hq_pos.ne']
          norm_num
        linarith
      rw [hQℂ_eval_eq, norm_mul, norm_mul, norm_pow]
      simpa using hprod_gt
    have hrou := Polynomial.roots_countP_norm_lt_add_eq hR_pos hlt_sphere
    rw [← hPℂ_eq] at hrou
    rw [hrou, hQℂ_roots, Multiset.countP_add, Multiset.countP_nsmul]
    rw [show ({(0 : ℂ)} : Multiset ℂ) = (0 : ℂ) ::ₘ 0 from rfl,
      show ({(1 : ℂ), (q : ℂ)} : Multiset ℂ) = (1 : ℂ) ::ₘ (q : ℂ) ::ₘ 0 from rfl]
    simp only [Multiset.countP_cons, Multiset.countP_zero]
    have h0_out : ¬ ‖(0 : ℂ) - 1‖ < 2 / (q : ℝ) := by
      simp only [zero_sub, norm_neg, norm_one, not_lt]
      rw [div_le_one hq_pos]; linarith
    have h1_in : ‖(1 : ℂ) - 1‖ < 2 / (q : ℝ) := by
      simp only [sub_self, norm_zero]; positivity
    have hq_out : ¬ ‖(q : ℂ) - 1‖ < 2 / (q : ℝ) := by
      rw [not_lt]
      have h1 : (q : ℝ) - 1 ≤ ‖(q : ℂ) - 1‖ := by
        have h := norm_sub_norm_le (q : ℂ) 1
        simpa [Complex.norm_natCast] using h
      have h2 : 2 / (q : ℝ) ≤ (q : ℝ) - 1 := by
        have : 2 / (q : ℝ) < 1 := by rw [div_lt_one hq_pos]; linarith
        linarith
      linarith
    simp only [h0_out, h1_in, hq_out, ite_true, ite_false]
    norm_num
  have huniq_small : ∀ w ∈ Pℂ.roots, ‖w - 1‖ < 2 / (q : ℝ) → w = (z : ℂ) := by
    intro w hw hw_lt
    by_contra hne
    have h2 : 2 ≤ Pℂ.roots.countP (fun u ↦ ‖u - 1‖ < 2 / (q : ℝ)) := by
      have hcons := Multiset.cons_erase hw
      have hz_erase : (z : ℂ) ∈ Pℂ.roots.erase w :=
        (Multiset.mem_erase_of_ne (Ne.symm hne)).mpr hz_mem_roots
      have hcount_ge1 : 1 ≤ (Pℂ.roots.erase w).countP (fun u ↦ ‖u - 1‖ < 2 / (q : ℝ)) :=
        Multiset.countP_pos.mpr ⟨(z : ℂ), hz_erase, hz_dist1⟩
      rw [← hcons, Multiset.countP_cons]
      simp only [hw_lt, ite_true]
      omega
    omega
  have hroots_disk : ∀ w ∈ Pℂ.roots, ‖w‖ < 1 + 2 / (q : ℝ) → ‖w‖ < 1 := by
    intro w hw hw_lt
    by_contra hge
    push Not at hge
    have hw_eval : Qℂ.eval w = 1 := by
      have hev0 : Pℂ.eval w = 0 := (Polynomial.mem_roots hPℂ_ne).mp hw
      rw [hPℂ_eq, Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_one] at hev0
      exact sub_eq_zero.mp hev0
    have hw_prod : ‖w‖ ^ (d - 2) * ‖w - 1‖ * ‖w - (q : ℂ)‖ = 1 := by
      have h := congrArg norm hw_eval
      rwa [hQℂ_eval_eq, norm_mul, norm_mul, norm_pow, norm_one] at h
    have hw_pow_ge : 1 ≤ ‖w‖ ^ (d - 2) := one_le_pow₀ hge
    have hwq_ge : (q : ℝ) - 1 - 2 / (q : ℝ) ≤ ‖w - (q : ℂ)‖ := by
      have h := norm_sub_norm_le (q : ℂ) w
      rw [norm_sub_rev (q : ℂ) w, Complex.norm_natCast] at h
      linarith
    have hwq_pos : 0 < (q : ℝ) - 1 - 2 / (q : ℝ) := by
      have : 2 / (q : ℝ) < 1 := by rw [div_lt_one hq_pos]; linarith
      linarith
    have hw1_le : ‖w - 1‖ ≤ ((q : ℝ) - 1 - 2 / (q : ℝ))⁻¹ := by
      have h1 : ‖w - 1‖ * ((q : ℝ) - 1 - 2 / (q : ℝ)) ≤ 1 := by
        calc ‖w - 1‖ * ((q : ℝ) - 1 - 2 / (q : ℝ))
            ≤ 1 * (‖w - 1‖ * ‖w - (q : ℂ)‖) := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_left hwq_ge (norm_nonneg _)
          _ ≤ ‖w‖ ^ (d - 2) * (‖w - 1‖ * ‖w - (q : ℂ)‖) :=
              mul_le_mul_of_nonneg_right hw_pow_ge (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = 1 := by linarith [hw_prod]
      calc ‖w - 1‖ = (‖w - 1‖ * ((q : ℝ) - 1 - 2 / (q : ℝ))) *
              ((q : ℝ) - 1 - 2 / (q : ℝ))⁻¹ := (mul_inv_cancel_right₀ hwq_pos.ne' _).symm
        _ ≤ 1 * ((q : ℝ) - 1 - 2 / (q : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ((q : ℝ) - 1 - 2 / (q : ℝ))⁻¹ := one_mul _
    have hinv_lt : ((q : ℝ) - 1 - 2 / (q : ℝ))⁻¹ < 2 / (q : ℝ) := by
      rw [inv_lt_iff_one_lt_mul₀ hwq_pos]
      have h1 : (2 / (q : ℝ)) * ((q : ℝ) - 1 - 2 / (q : ℝ)) =
          2 - 2 / (q : ℝ) - 4 / (q : ℝ) ^ 2 := by
        field_simp [hq_pos.ne']
        ring
      rw [h1]
      have h2q : 2 / (q : ℝ) ≤ 1 / 15 := by
        rw [div_le_div_iff₀ hq_pos (by norm_num)]; linarith
      have h4q : 4 / (q : ℝ) ^ 2 ≤ 4 / 900 := by gcongr; nlinarith
      linarith
    have hw_eq := huniq_small w hw (hw1_le.trans_lt hinv_lt)
    rw [hw_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz_pos] at hge
    linarith
  have hroots_erase_lt1 : ∀ w ∈ Pℂ.roots.erase (αd : ℂ), ‖w‖ < 1 := by
    have hαd_out : ¬ ‖(αd : ℂ)‖ < 1 + 2 / (q : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_trans hq_pos hαd_gt_q), not_lt]
      have : 2 / (q : ℝ) < 1 := by rw [div_lt_one hq_pos]; linarith
      linarith
    have hcard_total : Pℂ.roots.card = d := by
      rw [(IsAlgClosed.splits Pℂ).natDegree_eq_card_roots.symm, hPℂ_deg]
    have hcons := Multiset.cons_erase hαd_mem_roots
    have hcount_erase :
        (Pℂ.roots.erase (αd : ℂ)).countP (fun w ↦ ‖w‖ < 1 + 2 / (q : ℝ)) =
          (Pℂ.roots.erase (αd : ℂ)).card := by
      have h1 : Pℂ.roots.countP (fun w ↦ ‖w‖ < 1 + 2 / (q : ℝ)) =
          (Pℂ.roots.erase (αd : ℂ)).countP (fun w ↦ ‖w‖ < 1 + 2 / (q : ℝ)) := by
        conv_lhs => rw [← hcons, Multiset.countP_cons]
        simp only [hαd_out, ite_false, add_zero]
      have h2 : (Pℂ.roots.erase (αd : ℂ)).card = d - 1 := by
        rw [Multiset.card_erase_of_mem hαd_mem_roots, hcard_total, Nat.pred_eq_sub_one]
      omega
    intro w hw
    have hw_mem : w ∈ Pℂ.roots := Multiset.mem_of_mem_erase hw
    have hw_lt : ‖w‖ < 1 + 2 / (q : ℝ) :=
      Multiset.countP_eq_card.mp hcount_erase w hw
    exact hroots_disk w hw_mem hw_lt
  exact ⟨z, αd, hz_pos, hz_lt1, hz_dist1, hαd_gt_q, hαd_lt_q1, hP_monic, hP_deg, hP_coeff0,
    hPℂ_ne, hPℂ_monic, hPℂ_deg, hz_mem_roots, hαd_mem_roots, hroots_erase_lt1⟩

/-- **Necessity of the small-measure hypothesis**: for every `ε > 0` and every integer `d ≥ 3`,
there exists a nonzero real algebraic unit `z ∈ (0, 1)` of degree `[ℚ(z) : ℚ] = d` (hence not a
root of unity) such that
$$|z - 1| < \exp\Bigl(-\Bigl(\frac{\pi}{4} + \varepsilon\Bigr)\sqrt{d \log d \log M(z)}\Bigr).$$
-/
theorem dubickas_separation_sharpness_large_mahlerMeasure {ε : ℝ} (hε : 0 < ε) {d : ℕ}
    (hd : 3 ≤ d) :
    ∃ z : ℝ, 0 < z ∧ z < 1 ∧
      IsIntegral ℤ (z : ℂ) ∧ IsIntegral ℤ ((z : ℂ)⁻¹) ∧
      IsAlgebraic ℚ (z : ℂ) ∧ (∀ n : ℕ, 0 < n → (z : ℂ) ^ n ≠ 1) ∧
      Module.finrank ℚ (IntermediateField.adjoin ℚ ({(z : ℂ)} : Set ℂ)) = d ∧
      ‖(z : ℂ) - 1‖ <
        Real.exp (-(Real.pi / 4 + ε) *
          Real.sqrt ((d : ℝ) * Real.log (d : ℝ) * Real.log (TauCeti.mahlerMeasure (z : ℂ)))) := by
  set c : ℝ := (Real.pi / 4 + ε) ^ 2 * ((d : ℝ) * Real.log (d : ℝ))
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have hc_pos : 0 < c := by positivity
  set q : ℕ := max (10 * d) (Nat.ceil (Real.exp (max 6 (2 * c))) + 1)
  have hq_ge_10d : 10 * d ≤ q := le_max_left _ _
  have hq_ge30 : 30 ≤ q := by omega
  have hq_ge30R : (30 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge30
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hlogq_gt : max 6 (2 * c) < Real.log (q : ℝ) := by
    have hq_ceil : Nat.ceil (Real.exp (max 6 (2 * c))) + 1 ≤ q := le_max_right _ _
    have hexp_lt : Real.exp (max 6 (2 * c)) < (q : ℝ) := by
      have h1 : Real.exp (max 6 (2 * c)) ≤ (Nat.ceil (Real.exp (max 6 (2 * c))) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (Real.exp (max 6 (2 * c))) : ℝ) + 1 ≤ (q : ℝ) := by
        exact_mod_cast hq_ceil
      linarith
    rw [← Real.log_exp (max 6 (2 * c))]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  set P : ℤ[X] := X ^ (d - 2) * (X - 1) * (X - C (q : ℤ)) - 1
  set Pℂ : ℂ[X] := P.map (Int.castRingHom ℂ)
  obtain ⟨z, αd, hz_pos, hz_lt1, hz_dist1, hαd_gt_q, hαd_lt_q1, hP_monic, hP_deg, hP_coeff0,
    hPℂ_ne, hPℂ_monic, hPℂ_deg, hz_mem_roots, hαd_mem_roots, hroots_erase_lt1⟩ :=
    trinomial_perturb_roots_disk_bound hd hq_ge_10d
  have hP_irr : Irreducible P :=
    poly_irreducible_of_roots_erase_norm_lt_one P hP_monic (by rw [hP_deg]; omega) hP_coeff0
      αd (by linarith) hαd_mem_roots hroots_erase_lt1
  have hz_aevalP : Polynomial.aeval (z : ℂ) P = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact (Polynomial.mem_roots hPℂ_ne).mp hz_mem_roots
  have hz_int : IsIntegral ℤ (z : ℂ) := ⟨P, hP_monic, hz_aevalP⟩
  have hmin_int : minpoly ℤ (z : ℂ) = P := by
    have hdvd : minpoly ℤ (z : ℂ) ∣ P := minpoly.isIntegrallyClosed_dvd hz_int hz_aevalP
    have hassoc : Associated (minpoly ℤ (z : ℂ)) P :=
      (minpoly.irreducible hz_int).associated_of_dvd hP_irr hdvd
    exact Polynomial.eq_of_monic_of_associated (minpoly.monic hz_int) hP_monic hassoc
  have hprim_eq : TauCeti.primitiveMinpoly (z : ℂ) = P := by
    rw [TauCeti.primitiveMinpoly_eq_minpoly_int hz_int, hmin_int]
  have hz_ne0 : (z : ℂ) ≠ 0 := by exact_mod_cast hz_pos.ne'
  have hz_not_rou : ∀ n : ℕ, 0 < n → (z : ℂ) ^ n ≠ 1 := by
    intro n hn hpow
    have hnorm := congrArg norm hpow
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz_pos, norm_one] at hnorm
    have hlt1 : z ^ n < 1 := pow_lt_one₀ hz_pos.le hz_lt1 hn.ne'
    linarith
  have hz_inv_int : IsIntegral ℤ ((z : ℂ)⁻¹) := by
    refine ⟨-P.reverse, ?_, ?_⟩
    · have htr : P.trailingCoeff = P.coeff 0 :=
        Polynomial.trailingCoeff_eq_coeff_zero (by rw [hP_coeff0]; norm_num)
      rw [Polynomial.Monic, Polynomial.leadingCoeff_neg, Polynomial.reverse_leadingCoeff,
        htr, hP_coeff0]
      norm_num
    · have hrev_eval : Polynomial.eval₂ (Int.castRingHom ℂ) ((z : ℂ)⁻¹) P.reverse = 0 := by
        have hmap_rev : P.reverse.map (Int.castRingHom ℂ) = Pℂ.reverse := by
          ext k
          rw [Polynomial.coeff_map, Polynomial.coeff_reverse, Polynomial.coeff_reverse,
            Polynomial.coeff_map, hPℂ_deg, hP_deg]
        rw [Polynomial.eval₂_eq_eval_map, hmap_rev]
        let : Invertible (z : ℂ) := invertibleOfNonzero hz_ne0
        have hrev := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) (z : ℂ) Pℂ
        rw [invOf_eq_inv, Polynomial.eval₂_id, Polynomial.eval₂_id] at hrev
        have hevz : Pℂ.eval (z : ℂ) = 0 := (Polynomial.mem_roots hPℂ_ne).mp hz_mem_roots
        rw [hevz] at hrev
        exact (mul_eq_zero.mp hrev).resolve_right (pow_ne_zero _ hz_ne0)
      rw [Polynomial.eval₂_neg,
        show (algebraMap ℤ ℂ) = Int.castRingHom ℂ from rfl, hrev_eval, neg_zero]
  have hz_alg : IsAlgebraic ℚ (z : ℂ) := hz_int.tower_top.isAlgebraic
  have hfinrank : Module.finrank ℚ (IntermediateField.adjoin ℚ ({(z : ℂ)} : Set ℂ)) = d := by
    rw [IntermediateField.adjoin.finrank hz_alg.isIntegral,
      ← TauCeti.natDegree_primitiveMinpoly (z : ℂ), hprim_eq, hP_deg]
  have hM_eq : TauCeti.mahlerMeasure (z : ℂ) = αd := by
    rw [TauCeti.mahlerMeasure_def, hprim_eq]
    change Pℂ.mahlerMeasure = αd
    rw [Pℂ.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hPℂ_monic.leadingCoeff, norm_one,
      one_mul, ← Multiset.cons_erase hαd_mem_roots, Multiset.map_cons, Multiset.prod_cons]
    have hrest_one : ((Pℂ.roots.erase (αd : ℂ)).map fun w ↦ max 1 ‖w‖).prod = 1 := by
      refine Multiset.prod_eq_one fun x hx ↦ ?_
      rcases Multiset.mem_map.mp hx with ⟨w, hw, rfl⟩
      exact max_eq_left (hroots_erase_lt1 w hw).le
    have hαd_max : max 1 ‖(αd : ℂ)‖ = αd := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_trans hq_pos hαd_gt_q)]
      exact max_eq_right (by linarith)
    rw [hrest_one, mul_one, hαd_max]
  have hlogM_lt : Real.log (TauCeti.mahlerMeasure (z : ℂ)) < (3 / 2 : ℝ) * Real.log (q : ℝ) := by
    rw [hM_eq]
    have hαd_pos : 0 < αd := lt_trans hq_pos hαd_gt_q
    have hαd_lt_2q : αd < 2 * (q : ℝ) := by linarith
    have hlog2q : Real.log (2 * (q : ℝ)) = Real.log 2 + Real.log (q : ℝ) :=
      Real.log_mul two_ne_zero hq_pos.ne'
    have hlogq_ge6 : 6 < Real.log (q : ℝ) := lt_of_le_of_lt (le_max_left 6 (2 * c)) hlogq_gt
    have hlog2_lt : Real.log 2 < (1 / 2 : ℝ) * Real.log (q : ℝ) := by
      linarith [Real.log_two_lt_d9]
    calc Real.log αd
        < Real.log (2 * (q : ℝ)) := Real.log_lt_log hαd_pos hαd_lt_2q
      _ = Real.log 2 + Real.log (q : ℝ) := hlog2q
      _ < (3 / 2 : ℝ) * Real.log (q : ℝ) := by linarith
  have hc_lt : c < (1 / 2 : ℝ) * Real.log (q : ℝ) := by
    have h2c : 2 * c < Real.log (q : ℝ) := lt_of_le_of_lt (le_max_right 6 (2 * c)) hlogq_gt
    linarith
  have hlogM_pos : 0 < Real.log (TauCeti.mahlerMeasure (z : ℂ)) := by
    rw [hM_eq]
    exact Real.log_pos (by linarith)
  have hW_lt : (Real.pi / 4 + ε) *
      Real.sqrt ((d : ℝ) * Real.log (d : ℝ) * Real.log (TauCeti.mahlerMeasure (z : ℂ))) <
      Real.log ((q : ℝ) / 2) := by
    clear * - hε hd_real hlogd_pos hc_pos hc_lt hq_pos hlogq_gt hlogM_lt hlogM_pos
    have hsqrt_eq : (Real.pi / 4 + ε) *
        Real.sqrt ((d : ℝ) * Real.log (d : ℝ) * Real.log (TauCeti.mahlerMeasure (z : ℂ))) =
        Real.sqrt (c * Real.log (TauCeti.mahlerMeasure (z : ℂ))) := by
      have harg : (Real.pi / 4 + ε) ^ 2 *
            ((d : ℝ) * Real.log (d : ℝ) * Real.log (TauCeti.mahlerMeasure (z : ℂ))) =
          c * Real.log (TauCeti.mahlerMeasure (z : ℂ)) := by
        simp only [c]
        ring
      calc (Real.pi / 4 + ε) *
            Real.sqrt ((d : ℝ) * Real.log (d : ℝ) * Real.log (TauCeti.mahlerMeasure (z : ℂ)))
          = Real.sqrt ((Real.pi / 4 + ε) ^ 2) *
              Real.sqrt ((d : ℝ) * Real.log (d : ℝ) *
                Real.log (TauCeti.mahlerMeasure (z : ℂ))) := by
            rw [Real.sqrt_sq (by positivity)]
        _ = Real.sqrt ((Real.pi / 4 + ε) ^ 2 *
              ((d : ℝ) * Real.log (d : ℝ) * Real.log (TauCeti.mahlerMeasure (z : ℂ)))) :=
            (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt (c * Real.log (TauCeti.mahlerMeasure (z : ℂ))) := by rw [harg]
    have hlogq_ge6 : 6 < Real.log (q : ℝ) := lt_of_le_of_lt (le_max_left 6 (2 * c)) hlogq_gt
    have hprod_lt : c * Real.log (TauCeti.mahlerMeasure (z : ℂ)) <
        (3 / 4 : ℝ) * Real.log (q : ℝ) ^ 2 := by
      have h1 : c * Real.log (TauCeti.mahlerMeasure (z : ℂ)) <
          ((1 / 2 : ℝ) * Real.log (q : ℝ)) * ((3 / 2 : ℝ) * Real.log (q : ℝ)) :=
        mul_lt_mul' hc_lt.le hlogM_lt hlogM_pos.le (by linarith)
      linarith [show ((1 / 2 : ℝ) * Real.log (q : ℝ)) * ((3 / 2 : ℝ) * Real.log (q : ℝ)) =
        (3 / 4 : ℝ) * Real.log (q : ℝ) ^ 2 by ring]
    have hsqrt3_lt : Real.sqrt (3 / 4 : ℝ) < 7 / 8 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hlog_div : Real.log ((q : ℝ) / 2) = Real.log (q : ℝ) - Real.log 2 :=
      Real.log_div hq_pos.ne' two_ne_zero
    calc (Real.pi / 4 + ε) *
          Real.sqrt ((d : ℝ) * Real.log (d : ℝ) * Real.log (TauCeti.mahlerMeasure (z : ℂ)))
        = Real.sqrt (c * Real.log (TauCeti.mahlerMeasure (z : ℂ))) := hsqrt_eq
      _ < Real.sqrt ((3 / 4 : ℝ) * Real.log (q : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) hprod_lt
      _ = Real.sqrt (3 / 4 : ℝ) * Real.log (q : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]
      _ < (7 / 8 : ℝ) * Real.log (q : ℝ) := mul_lt_mul_of_pos_right hsqrt3_lt (by linarith)
      _ < Real.log (q : ℝ) - Real.log 2 := by linarith [Real.log_two_lt_d9]
      _ = Real.log ((q : ℝ) / 2) := hlog_div.symm
  have hexp_bound : 2 / (q : ℝ) <
      Real.exp (-(Real.pi / 4 + ε) *
        Real.sqrt ((d : ℝ) * Real.log (d : ℝ) * Real.log (TauCeti.mahlerMeasure (z : ℂ)))) := by
    clear * - hq_pos hW_lt
    have h2q_eq : 2 / (q : ℝ) = Real.exp (-Real.log ((q : ℝ) / 2)) := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rw [h2q_eq, show -(Real.pi / 4 + ε) *
        Real.sqrt ((d : ℝ) * Real.log (d : ℝ) * Real.log (TauCeti.mahlerMeasure (z : ℂ))) =
      -((Real.pi / 4 + ε) *
        Real.sqrt ((d : ℝ) * Real.log (d : ℝ) * Real.log (TauCeti.mahlerMeasure (z : ℂ)))) by ring]
    exact Real.exp_lt_exp.mpr (by linarith)
  exact ⟨z, hz_pos, hz_lt1, hz_int, hz_inv_int, hz_alg, hz_not_rou, hfinrank,
    hz_dist1.trans hexp_bound⟩

end PaperLib.NumberField
