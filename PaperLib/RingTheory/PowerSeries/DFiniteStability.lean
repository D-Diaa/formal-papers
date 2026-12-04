/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.PowerSeries.HadamardBounds
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.PowerSeries.DFinite.Order

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Quantitative Recurrence-to-ODE Bounds and Eventual Stability of D-Finite Series

This module develops quantitative recurrence-to-ODE bounds for P-recursive sequences and D-finite
formal power series over a field `k` of characteristic zero, together with formal integration and
eventual stability of the minimal differential order:

1. **Quantitative recurrence-to-ODE bound (`PowerSeries.exists_ode_bounds_of_pRecursive`)**:
   expanding polynomial recurrence coefficients in the shifted falling-factorial basis turns a
   P-recurrence of order `r` and polynomial degree at most `d` into a nonzero linear differential
   equation of order at most `d + 1` and polynomial coefficient degrees at most `2 * r + d`,
   yielding `PowerSeries.dfiniteOrder_le_of_pRecursive`.
2. **Formal integration and eventual stability (`PowerSeries.formalIntegral`,
   `PowerSeries.IsDFiniteStable`, `PowerSeries.IsEventuallyDFiniteStable`)**: formal integration
   `∫ (∑ aₙ Xⁿ) dX = ∑_{n ≥ 1} (a_{n - 1} / n) Xⁿ` preserves D-finiteness and never decreases
   `PowerSeries.dfiniteOrder`. Iterated formal integrals `gᵢ = (formalIntegral k)^[i] f` satisfy
   `gᵢ = X ^ i * hᵢ` where `coeff m hᵢ = coeff m f * (m! / (m + i)!)`, so the uniform degree/order
   bounds from `Sequence.IsPRecursive.mul_bounds` give a uniform upper bound on `dfiniteOrder k gᵢ`.
   By monotonicity, `dfiniteOrder k gᵢ` eventually stabilizes
   (`PowerSeries.IsDFinite.isEventuallyDFiniteStable`).

## Main declarations

* `PowerSeries.exists_ode_bounds_of_pRecursive`, `PowerSeries.dfiniteOrder_le_of_pRecursive`.
* `PowerSeries.formalIntegral`, `PowerSeries.formalIntegral_def`,
  `PowerSeries.formalIntegral_apply`, `PowerSeries.coeff_formalIntegral_zero`,
  `PowerSeries.coeff_formalIntegral_succ`, `PowerSeries.derivative_formalIntegral`,
  `PowerSeries.IsDFinite.formalIntegral`, `PowerSeries.dfiniteOrder_le_formalIntegral`.
* `PowerSeries.IsDFiniteStable`, `PowerSeries.isDFiniteStable_def`,
  `PowerSeries.IsEventuallyDFiniteStable`, `PowerSeries.isEventuallyDFiniteStable_def`,
  `PowerSeries.IsDFinite.isEventuallyDFiniteStable`.

## References

* M. Kauers and P. Paule, *The Concrete Tetrahedron*, Texts & Monographs in Symbolic Computation,
  Springer, 2011, Section 7.2, p. 149.
* M. Kauers, *Bounds for D-finite closure properties*, Proceedings of ISSAC 2014, ACM, 2014,
  Theorem 8.
-/

public section

open Polynomial

/-! ### Part 1: Quantitative recurrence-to-ODE degree and order bounds -/

namespace PowerSeries

open scoped PowerSeries

section RecToODE

variable {k : Type*} [Field k]

variable (k) in
private noncomputable def shiftedDescPoch (i j : ℕ) : k[X] :=
  (descPochhammer k j).comp (Polynomial.X + Polynomial.C (i : k))

private theorem shiftedDescPoch_natDegree (i j : ℕ) :
    (shiftedDescPoch k i j).natDegree = j := by
  rw [shiftedDescPoch, Polynomial.natDegree_comp, descPochhammer_natDegree]
  have hdeg : (Polynomial.X + Polynomial.C (i : k)).natDegree = 1 := by
    rw [add_comm, Polynomial.natDegree_C_add, Polynomial.natDegree_X]
  rw [hdeg, mul_one]

private theorem shiftedDescPoch_monic (i j : ℕ) :
    (shiftedDescPoch k i j).Monic := by
  rw [shiftedDescPoch]
  refine (monic_descPochhammer k j).comp ?_ (by
    rw [add_comm, Polynomial.natDegree_C_add, Polynomial.natDegree_X]; exact one_ne_zero)
  exact Polynomial.monic_X_add_C (i : k)

private theorem shiftedDescPoch_eval_natCast (i j n : ℕ) :
    (shiftedDescPoch k i j).eval (n : k) = ((n + i).descFactorial j : k) := by
  rw [shiftedDescPoch, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, ← Nat.cast_add, descPochhammer_eval_eq_descFactorial]

private theorem exists_shiftedDescPoch_expansion (i d : ℕ) {Q : k[X]} (hQ : Q.natDegree ≤ d) :
    ∃ c : Fin (d + 1) → k,
      Q = ∑ j : Fin (d + 1), Polynomial.C (c j) * shiftedDescPoch k i j ∧
      (∀ e : Fin (d + 1), Q.natDegree = (e : ℕ) → c e = Q.coeff (e : ℕ)) := by
  induction d generalizing Q with
  | zero =>
    refine ⟨fun _ ↦ Q.coeff 0, ?_, ?_⟩
    · rw [Fin.sum_univ_one, Fin.val_zero, shiftedDescPoch, descPochhammer_zero,
        Polynomial.one_comp, mul_one]
      exact Polynomial.eq_C_of_natDegree_le_zero hQ
    · intro e he
      rw [Fin.fin_one_eq_zero e, Fin.val_zero] at he ⊢
  | succ d ih =>
    set a := Q.coeff (d + 1)
    set Q' := Q - Polynomial.C a * shiftedDescPoch k i (d + 1) with hQ'_def
    have hd := shiftedDescPoch_natDegree (k := k) i (d + 1)
    have hQ' : Q'.natDegree ≤ d := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rcases (Nat.succ_le_of_lt hN).eq_or_lt with rfl | hN
      · have h1 := (shiftedDescPoch_monic (k := k) i (d + 1)).coeff_natDegree
        rw [hd] at h1
        rw [hQ'_def, Polynomial.coeff_sub, Polynomial.coeff_C_mul, h1, mul_one, sub_self]
      · rw [hQ'_def, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_eq_zero_of_natDegree_lt (hQ.trans_lt hN),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact hN), mul_zero, sub_zero]
    obtain ⟨c', hQ'_eq, hc'_deg⟩ := ih hQ'
    refine ⟨Fin.snoc (α := fun _ ↦ k) c' a, ?_, ?_⟩
    · rw [Fin.sum_univ_castSucc, Fin.snoc_last, Fin.val_last]
      simp only [Fin.val_castSucc]
      have hsum : ∑ j : Fin (d + 1), Polynomial.C (Fin.snoc (α := fun _ ↦ k) c' a j.castSucc) *
          shiftedDescPoch k i j = Q' := by
        simpa [Fin.snoc_castSucc] using hQ'_eq.symm
      rw [hsum, hQ'_def, sub_add_cancel]
    · intro e he
      induction e using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        rw [Fin.val_last] at he ⊢
      | cast j =>
        rw [Fin.snoc_castSucc]
        rw [Fin.val_castSucc] at he ⊢
        have hlt : Q.natDegree < d + 1 := he ▸ j.isLt
        have ha0 : a = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
        have hQ'_eq_Q : Q' = Q := by simp [hQ'_def, ha0]
        rw [← hQ'_eq_Q] at he ⊢
        exact hc'_deg j he

private theorem coeff_add_X_pow_mul_iterate_derivative (f : k⟦X⟧) {r i : ℕ} (hi : i ≤ r)
    (j n : ℕ) :
    coeff (n + r) (X ^ (r - i + j) * (d⁄dX)^[j] f) =
      ((n + i).descFactorial j : k) * coeff (n + i) f := by
  rw [coeff_X_pow_mul']
  split_ifs with hle
  · have hsub : n + r - (r - i + j) = n + i - j := by omega
    have hadd : n + i - j + j = n + i := by omega
    rw [hsub, coeff_iterate_derivative_eq_descFactorial, hadd]
  · have hlt : n + i < j := by omega
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul]

private theorem exists_trim_leading_ode {f : k⟦X⟧} {D B : ℕ} {p : Fin (D + 1) → k[X]}
    (hp_ne : p ≠ 0) (hp_deg : ∀ j, (p j).natDegree ≤ B) :
    ∃ (m₀ : ℕ) (a : Fin (m₀ + 1) → k[X]),
      m₀ ≤ D ∧ a (Fin.last m₀) ≠ 0 ∧ (∀ j, (a j).natDegree ≤ B) ∧
      ∑ j, a j • (d⁄dX)^[j] f = ∑ j, p j • (d⁄dX)^[j] f := by
  induction D with
  | zero =>
    refine ⟨0, p, le_rfl, fun h0 ↦ hp_ne (funext fun j ↦ by rwa [Fin.fin_one_eq_zero j]), hp_deg,
      rfl⟩
  | succ D ih =>
    by_cases hlast : p (Fin.last (D + 1)) = 0
    · obtain ⟨m₀, a, hm₀, ha_last, ha_deg, ha_sum⟩ := ih (p := fun j ↦ p j.castSucc)
        (fun h0 ↦ hp_ne (funext (Fin.lastCases hlast fun j ↦ congrFun h0 j)))
        (fun j ↦ hp_deg j.castSucc)
      refine ⟨m₀, a, hm₀.trans (Nat.le_succ D), ha_last, ha_deg, ?_⟩
      rw [ha_sum]
      symm
      rw [Fin.sum_univ_castSucc, hlast, zero_smul, add_zero]
      simp only [Fin.val_castSucc]
    · exact ⟨D + 1, p, le_rfl, hlast, hp_deg, rfl⟩

private theorem degree_one_annihilate_polynomial_smul (R : k[X]) {m₀ : ℕ}
    (a : Fin (m₀ + 1) → k[X]) (f : k⟦X⟧) :
    ∃ p : Fin (m₀ + 2) → k[X],
      p (Fin.last (m₀ + 1)) = R * a (Fin.last m₀) ∧
      (∀ j, (p j).natDegree ≤ max R.natDegree (Polynomial.derivative R).natDegree +
        Finset.univ.sup fun i ↦ max (a i).natDegree (Polynomial.derivative (a i)).natDegree) ∧
      ∑ j, p j • (d⁄dX)^[j] f =
        R • d⁄dX (∑ i, a i • (d⁄dX)^[i] f) -
          Polynomial.derivative R • (∑ i, a i • (d⁄dX)^[i] f) := by
  let aExt : ℕ → k[X] := fun u ↦ if hu : u < m₀ + 1 then a ⟨u, hu⟩ else 0
  let p : Fin (m₀ + 2) → k[X] := fun j ↦
    (if (j : ℕ) = 0 then 0 else R * aExt ((j : ℕ) - 1)) +
      R * Polynomial.derivative (aExt j) - Polynomial.derivative R * aExt j
  refine ⟨p, ?_, ?_, ?_⟩
  · have h1 : aExt (m₀ + 1) = 0 := by simp [aExt]
    have h2 : aExt m₀ = a (Fin.last m₀) := by
      simp only [aExt, Nat.lt_succ_self, ↓reduceDIte]
      rfl
    simp [p, h1, h2]
  · intro j
    set dR := max R.natDegree (Polynomial.derivative R).natDegree
    set dA := Finset.univ.sup fun i ↦ max (a i).natDegree (Polynomial.derivative (a i)).natDegree
    have haExt_deg : ∀ u,
        max (aExt u).natDegree (Polynomial.derivative (aExt u)).natDegree ≤ dA := by
      intro u
      by_cases hu : u < m₀ + 1
      · simp only [aExt, hu, ↓reduceDIte]
        exact Finset.le_sup
          (f := fun i ↦ max (a i).natDegree (Polynomial.derivative (a i)).natDegree)
          (Finset.mem_univ (⟨u, hu⟩ : Fin (m₀ + 1)))
      · simp only [aExt, hu, ↓reduceDIte, Polynomial.natDegree_zero, Polynomial.derivative_zero,
          max_self]
        exact Nat.zero_le _
    have hterm1 : (if (j : ℕ) = 0 then (0 : k[X]) else R * aExt ((j : ℕ) - 1)).natDegree ≤
        dR + dA := by
      split_ifs with hj0
      · simp
      · exact Polynomial.natDegree_mul_le.trans
          (Nat.add_le_add (le_max_left _ _) ((le_max_left _ _).trans (haExt_deg _)))
    have hterm2 : (R * Polynomial.derivative (aExt j)).natDegree ≤ dR + dA :=
      Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add (le_max_left _ _) ((le_max_right _ _).trans (haExt_deg _)))
    have hterm3 : (Polynomial.derivative R * aExt j).natDegree ≤ dR + dA :=
      Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add (le_max_right _ _) ((le_max_left _ _).trans (haExt_deg _)))
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le hterm1 hterm2)) hterm3)
  · have hderiv : d⁄dX (∑ i : Fin (m₀ + 1), a i • (d⁄dX)^[i] f) =
        ∑ i : Fin (m₀ + 1),
          (Polynomial.derivative (a i) • (d⁄dX)^[i] f + a i • (d⁄dX)^[(i : ℕ) + 1] f) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [derivative_polynomial_smul, Function.iterate_succ_apply']
    rw [hderiv, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    have hshift : ∑ i : Fin (m₀ + 1), R • (a i • (d⁄dX)^[(i : ℕ) + 1] f) =
        ∑ j : Fin (m₀ + 2),
          (if (j : ℕ) = 0 then (0 : k[X]) else R * aExt ((j : ℕ) - 1)) • (d⁄dX)^[j] f := by
      symm
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceIte, zero_smul, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [aExt, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, i.isLt, ↓reduceDIte, mul_smul]
    have hrest : ∑ i : Fin (m₀ + 1),
        (R • (Polynomial.derivative (a i) • (d⁄dX)^[i] f) -
          Polynomial.derivative R • (a i • (d⁄dX)^[i] f)) =
        ∑ j : Fin (m₀ + 2),
          (R * Polynomial.derivative (aExt j) - Polynomial.derivative R * aExt j) •
            (d⁄dX)^[j] f := by
      symm
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last]
      have h0 : aExt (m₀ + 1) = 0 := by simp [aExt]
      rw [h0, Polynomial.derivative_zero, mul_zero, mul_zero, sub_self, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [aExt, Fin.val_castSucc, i.isLt, ↓reduceDIte, mul_smul, sub_smul]
    calc ∑ j : Fin (m₀ + 2), p j • (d⁄dX)^[j] f
        = ∑ j : Fin (m₀ + 2),
            ((if (j : ℕ) = 0 then (0 : k[X]) else R * aExt ((j : ℕ) - 1)) • (d⁄dX)^[j] f +
              (R * Polynomial.derivative (aExt j) - Polynomial.derivative R * aExt j) •
                (d⁄dX)^[j] f) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [p]
          rw [sub_smul, add_smul, sub_smul]
          abel
      _ = ∑ j : Fin (m₀ + 2),
            (if (j : ℕ) = 0 then (0 : k[X]) else R * aExt ((j : ℕ) - 1)) • (d⁄dX)^[j] f +
          ∑ j : Fin (m₀ + 2),
            (R * Polynomial.derivative (aExt j) - Polynomial.derivative R * aExt j) •
              (d⁄dX)^[j] f := Finset.sum_add_distrib
      _ = ∑ i : Fin (m₀ + 1), R • (a i • (d⁄dX)^[(i : ℕ) + 1] f) +
          ∑ i : Fin (m₀ + 1),
            (R • (Polynomial.derivative (a i) • (d⁄dX)^[i] f) -
              Polynomial.derivative R • (a i • (d⁄dX)^[i] f)) := by
          rw [hshift, hrest]
      _ = ∑ i : Fin (m₀ + 1),
            (R • (Polynomial.derivative (a i) • (d⁄dX)^[i] f + a i • (d⁄dX)^[(i : ℕ) + 1] f) -
              Polynomial.derivative R • (a i • (d⁄dX)^[i] f)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_add]
          abel

/-- **Quantitative recurrence-to-ODE bound.** If the coefficients of `f : k⟦X⟧` satisfy a linear
polynomial recurrence of order `r` with coefficient degrees at most `d` and nonzero leading
coefficient `qᵣ ≠ 0`, then `f` satisfies a nonzero linear differential equation of order `m ≤ d + 1`
with polynomial coefficients of degree at most `2 * r + d`. -/
theorem exists_ode_bounds_of_pRecursive
    {f : k⟦X⟧} {r d : ℕ} {q : Fin (r + 1) → k[X]}
    (hq_last : q (Fin.last r) ≠ 0) (hq_deg : ∀ i, (q i).natDegree ≤ d)
    (hq_rec : ∀ n : ℕ, ∑ i, (q i).eval (n : k) * coeff (n + i) f = 0) :
    ∃ (m : ℕ) (p : Fin (m + 1) → k[X]),
      m ≤ d + 1 ∧ p (Fin.last m) ≠ 0 ∧
      (∀ j, (p j).natDegree ≤ 2 * r + d) ∧
      ∑ j, p j • (d⁄dX)^[j] f = 0 := by
  classical
  choose c hc_eq hc_deg using fun i : Fin (r + 1) ↦
    exists_shiftedDescPoch_expansion (k := k) i d (hq_deg i)
  let p₀ : Fin (d + 1) → k[X] := fun j ↦
    ∑ i : Fin (r + 1), Polynomial.C (c i j) * Polynomial.X ^ (r - (i : ℕ) + (j : ℕ))
  have hp₀_deg : ∀ j, (p₀ j).natDegree ≤ r + d := fun j ↦
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      Polynomial.natDegree_C_mul_X_pow_le _ _ |>.trans (by have := j.isLt; omega)
  have hp₀_ne : p₀ ≠ 0 := by
    let e : Fin (d + 1) := ⟨(q (Fin.last r)).natDegree, Nat.lt_succ_of_le (hq_deg (Fin.last r))⟩
    intro h0
    have hcoeff := congrArg (·.coeff (r - r + (e : ℕ))) (congrFun h0 e)
    simp only [p₀, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Pi.zero_apply,
      Polynomial.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single (Fin.last r) (fun i _ hi ↦ ite_eq_right fun heq ↦ by
      dsimp only [e] at heq
      have hi_eq : (i : ℕ) = (Fin.last r : ℕ) := by
        have := i.isLt
        simp only [Fin.val_last]
        omega
      exact absurd (Fin.ext hi_eq) hi) (by simp)] at hcoeff
    simp only [Fin.val_last, ↓reduceIte] at hcoeff
    rw [hc_deg (Fin.last r) e rfl] at hcoeff
    exact hq_last (Polynomial.leadingCoeff_eq_zero.mp hcoeff)
  obtain ⟨m₀, a, hm₀, ha_last, ha_deg, ha_sum⟩ := exists_trim_leading_ode (f := f) hp₀_ne hp₀_deg
  set S₀ : k⟦X⟧ := ∑ j, a j • (d⁄dX)^[j] f
  have hS₀_coeff : ∀ n : ℕ, coeff (n + r) S₀ = 0 := by
    intro n
    rw [show S₀ = ∑ j, p₀ j • (d⁄dX)^[j] f from ha_sum, map_sum]
    calc ∑ j : Fin (d + 1), coeff (n + r) (p₀ j • (d⁄dX)^[j] f)
        = ∑ j : Fin (d + 1), ∑ i : Fin (r + 1),
            c i j * (((n + i).descFactorial j : k) * coeff (n + i) f) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [p₀, Finset.sum_smul, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_smul, polynomial_C_smul, polynomial_X_pow_smul, coeff_smul, smul_eq_mul,
            coeff_add_X_pow_mul_iterate_derivative f (Nat.lt_succ_iff.mp i.isLt)]
      _ = ∑ i : Fin (r + 1),
            (∑ j : Fin (d + 1), c i j * (shiftedDescPoch k i j).eval (n : k)) *
              coeff (n + i) f := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [shiftedDescPoch_eval_natCast]
          ring
      _ = ∑ i : Fin (r + 1), (q i).eval (n : k) * coeff (n + i) f := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          conv_rhs => rw [hc_eq i, Polynomial.eval_finsetSum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Polynomial.eval_mul, Polynomial.eval_C]
      _ = 0 := hq_rec n
  let R : k[X] := ∑ u ∈ Finset.range r, Polynomial.monomial u (coeff u S₀)
  have hR_coe : (R : k⟦X⟧) = S₀ := by
    ext M
    rw [Polynomial.coeff_coe]
    simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hM : M < r
    · rw [Finset.sum_eq_single M (fun u _ hu ↦ ite_eq_right hu)
        (fun h ↦ absurd (Finset.mem_range.mpr hM) h), ite_eq_left rfl]
    · have h0 : Finset.sum (Finset.range r) (fun u ↦ if u = M then coeff u S₀ else 0) = 0 :=
        Finset.sum_eq_zero fun u hu ↦ ite_eq_right (by have := Finset.mem_range.mp hu; omega)
      rw [h0, show M = (M - r) + r by omega, hS₀_coeff]
  by_cases hR0 : R = 0
  · refine ⟨m₀, a, hm₀.trans (Nat.le_succ d), ha_last,
      fun j ↦ (ha_deg j).trans (by omega), ?_⟩
    change S₀ = 0
    rw [← hR_coe, hR0, Polynomial.coe_zero]
  · obtain ⟨p, hp_last, hp_deg, hp_sum⟩ := degree_one_annihilate_polynomial_smul R a f
    have hR_deg_lt : R.natDegree < r := by
      rcases eq_or_ne r 0 with rfl | hr0
      · simp [R] at hR0
      · refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        rw [Finset.fold_max_lt r]
        refine ⟨Nat.pos_of_ne_zero hr0, fun u hu ↦ ?_⟩
        exact (Polynomial.natDegree_monomial_le _).trans_lt (Finset.mem_range.mp hu)
    refine ⟨m₀ + 1, p, Nat.add_le_add_right hm₀ 1, by rw [hp_last]; exact mul_ne_zero hR0 ha_last,
      fun j ↦ (hp_deg j).trans ?_, ?_⟩
    · have hdR : max R.natDegree (Polynomial.derivative R).natDegree ≤ r :=
        max_le hR_deg_lt.le
          ((Polynomial.natDegree_derivative_le R).trans ((Nat.sub_le _ _).trans hR_deg_lt.le))
      have hdA : (Finset.univ.sup fun i ↦
          max (a i).natDegree (Polynomial.derivative (a i)).natDegree) ≤ r + d :=
        Finset.sup_le fun i _ ↦
          max_le (ha_deg i)
            ((Polynomial.natDegree_derivative_le (a i)).trans ((Nat.sub_le _ _).trans (ha_deg i)))
      omega
    · rw [hp_sum]
      change R • d⁄dX S₀ - Polynomial.derivative R • S₀ = 0
      rw [← hR_coe, PowerSeries.derivative_coe, Algebra.smul_def, Algebra.smul_def]
      change (R : k⟦X⟧) * (Polynomial.derivative R : k⟦X⟧) -
        (Polynomial.derivative R : k⟦X⟧) * (R : k⟦X⟧) = 0
      ring

/-- Quantitative upper bound on `PowerSeries.dfiniteOrder` from a polynomial recurrence of degree
at most `d`. -/
theorem dfiniteOrder_le_of_pRecursive
    {f : k⟦X⟧} {r d : ℕ} {q : Fin (r + 1) → k[X]}
    (hq_last : q (Fin.last r) ≠ 0) (hq_deg : ∀ i, (q i).natDegree ≤ d)
    (hq_rec : ∀ n : ℕ, ∑ i, (q i).eval (n : k) * coeff (n + i) f = 0) :
    dfiniteOrder k f ≤ d + 1 := by
  obtain ⟨m, p, hm, hp_last, _, hp_sum⟩ := exists_ode_bounds_of_pRecursive hq_last hq_deg hq_rec
  exact (dfiniteOrder_le hp_last hp_sum).trans hm

end RecToODE

end PowerSeries

/-! ### Part 2: Formal integration and eventual stability of D-finite series -/

namespace PowerSeries

open scoped PowerSeries

section FormalIntegral

variable (k : Type*) [Field k] [CharZero k]

/-- Formal power series integration sending `∑ aₙ Xⁿ` to `∑_{n ≥ 1} (a_{n - 1} / n) Xⁿ`. -/
noncomputable def formalIntegral : k⟦X⟧ →ₗ[k] k⟦X⟧ where
  toFun f := mk fun n ↦ if n = 0 then 0 else coeff (n - 1) f / (n : k)
  map_add' f g := by
    ext n
    simp only [coeff_mk, map_add]
    split_ifs <;> simp [add_div]
  map_smul' c f := by
    ext n
    simp only [coeff_mk, coeff_smul, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp [mul_div_assoc]

omit [CharZero k] in
/-- Definitional unfolding lemma for `PowerSeries.formalIntegral`. -/
theorem formalIntegral_def :
    formalIntegral k =
      { toFun := fun f ↦ mk fun n ↦ if n = 0 then 0 else coeff (n - 1) f / (n : k)
        map_add' := fun f g ↦ by
          ext n; simp only [coeff_mk, map_add]; split_ifs <;> simp [add_div]
        map_smul' := fun c f ↦ by
          ext n; simp only [coeff_mk, coeff_smul, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> simp [mul_div_assoc] } := by
  rfl

omit [CharZero k] in
/-- Explicit coefficient formula for `PowerSeries.formalIntegral`. -/
theorem formalIntegral_apply (f : k⟦X⟧) :
    formalIntegral k f = mk fun n ↦ if n = 0 then 0 else coeff (n - 1) f / (n : k) := by
  rfl

omit [CharZero k] in
/-- The constant term of a formal integral is zero. -/
@[simp]
theorem coeff_formalIntegral_zero (f : k⟦X⟧) :
    coeff 0 (formalIntegral k f) = 0 := by
  simp [formalIntegral_apply]

omit [CharZero k] in
/-- The `(n + 1)`-st coefficient of `formalIntegral k f` is `coeff n f / (n + 1)`. -/
@[simp]
theorem coeff_formalIntegral_succ (f : k⟦X⟧) (n : ℕ) :
    coeff (n + 1) (formalIntegral k f) = coeff n f / (n + 1 : k) := by
  simp [formalIntegral_apply]

/-- Formal differentiation is a left inverse to `PowerSeries.formalIntegral`. -/
@[simp]
theorem derivative_formalIntegral (f : k⟦X⟧) :
    d⁄dX (formalIntegral k f) = f := by
  ext n
  rw [coeff_derivative, coeff_formalIntegral_succ]
  exact div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero n)

end FormalIntegral

section Stability

variable {k : Type*} [Field k] [CharZero k]

omit [CharZero k] in
private theorem isDFinite_of_derivative {g : k⟦X⟧} (hd : IsDFinite k (d⁄dX g)) :
    IsDFinite k g := by
  obtain ⟨n, p, hp, hsum⟩ := isDFinite_def.mp hd
  refine isDFinite_def.mpr ⟨n + 1, Fin.cons 0 p, by simpa using hp, ?_⟩
  rw [Fin.sum_univ_succ]
  simpa [Function.iterate_succ_apply] using hsum

/-- The formal integral of a D-finite power series is D-finite. -/
theorem IsDFinite.formalIntegral {f : k⟦X⟧} (hf : IsDFinite k f) :
    IsDFinite k (PowerSeries.formalIntegral k f) :=
  isDFinite_of_derivative (by rw [derivative_formalIntegral]; exact hf)

/-- Formal integration never decreases the minimal differential order of a D-finite series. -/
theorem dfiniteOrder_le_formalIntegral {f : k⟦X⟧} (hf : IsDFinite k f) :
    dfiniteOrder k f ≤ dfiniteOrder k (formalIntegral k f) := by
  set g := formalIntegral k f
  have hdg : d⁄dX g = f := derivative_formalIntegral k f
  have hg : IsDFinite k g := hf.formalIntegral
  set m := dfiniteOrder k g
  obtain ⟨p, hp_last, hp_sum⟩ := hg.exists_minimal_equation
  rcases eq_or_ne m 0 with hm0 | hm_pos
  · have hg0 : g = 0 := hg.dfiniteOrder_eq_zero_iff.mp hm0
    have hf0 : f = 0 := by rw [← hdg, hg0, map_zero]
    rw [hf0, dfiniteOrder_zero]
    exact Nat.zero_le _
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos
    have hlen : n + 2 = dfiniteOrder k g + 1 := by omega
    let p' : Fin (n + 2) → k[X] := fun i ↦ p (Fin.cast hlen i)
    have hp'_last : p' (Fin.last (n + 1)) ≠ 0 := by
      have hlast : Fin.cast hlen (Fin.last (n + 1)) = Fin.last (dfiniteOrder k g) := by
        ext
        simp
      simpa [p', hlast] using hp_last
    have hp'_sum : ∑ i : Fin (n + 2), p' i • (d⁄dX)^[i] g = 0 := by
      rw [← Equiv.sum_comp (finCongr hlen)] at hp_sum
      simpa [p'] using hp_sum
    have hsplit : p' 0 • g + ∑ i : Fin (n + 1), p' i.succ • (d⁄dX)^[i] f = 0 := by
      rw [Fin.sum_univ_succ] at hp'_sum
      convert hp'_sum using 2
      · simp
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.val_succ, Function.iterate_succ_apply, hdg]
    by_cases hp0 : p' 0 = 0
    · rw [hp0, zero_smul, zero_add] at hsplit
      have hlast' : (fun i : Fin (n + 1) ↦ p' i.succ) (Fin.last n) ≠ 0 := by
        simpa using hp'_last
      exact (dfiniteOrder_le (p := fun i : Fin (n + 1) ↦ p' i.succ) hlast' hsplit).trans (by omega)
    · have hderiv_eq : d⁄dX (p' 0 • g + ∑ i : Fin (n + 1), p' i.succ • (d⁄dX)^[i] f) = 0 := by
        rw [hsplit, map_zero]
      rw [map_add, derivative_polynomial_smul, hdg, map_sum] at hderiv_eq
      have hderiv_sum : ∑ i : Fin (n + 1), d⁄dX (p' i.succ • (d⁄dX)^[i] f) =
          ∑ i : Fin (n + 1),
            (Polynomial.derivative (p' i.succ) • (d⁄dX)^[i] f +
              p' i.succ • (d⁄dX)^[(i : ℕ) + 1] f) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [derivative_polynomial_smul, Function.iterate_succ_apply']
      rw [hderiv_sum] at hderiv_eq
      have hcomb : p' 0 • (Polynomial.derivative (p' 0) • g + p' 0 • f +
            ∑ i : Fin (n + 1),
              (Polynomial.derivative (p' i.succ) • (d⁄dX)^[i] f +
                p' i.succ • (d⁄dX)^[(i : ℕ) + 1] f)) -
          Polynomial.derivative (p' 0) •
            (p' 0 • g + ∑ i : Fin (n + 1), p' i.succ • (d⁄dX)^[i] f) = 0 := by
        rw [hderiv_eq, hsplit, smul_zero, smul_zero, sub_self]
      let q : Fin (n + 2) → k[X] := fun j ↦
        (if (j : ℕ) = 0 then p' 0 * p' 0 else 0) +
          (if hj : (j : ℕ) < n + 1 then
            p' 0 * Polynomial.derivative (p' (⟨j, hj⟩ : Fin (n + 1)).succ) -
              Polynomial.derivative (p' 0) * p' (⟨j, hj⟩ : Fin (n + 1)).succ
          else 0) +
          (if hj : 0 < (j : ℕ) then
            p' 0 * p' (⟨(j : ℕ) - 1, by omega⟩ : Fin (n + 1)).succ
          else 0)
      have hq_last : q (Fin.last (n + 1)) ≠ 0 := by
        have hval : q (Fin.last (n + 1)) = p' 0 * p' (Fin.last (n + 1)) := by
          dsimp only [q]
          simp only [Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.lt_irrefl, ↓reduceDIte, Nat.add_pos_right _ Nat.one_pos, Nat.add_sub_cancel,
            zero_add, add_zero]
          rfl
        rw [hval]
        exact mul_ne_zero hp0 hp'_last
      have hq_sum : ∑ j : Fin (n + 2), q j • (d⁄dX)^[j] f = 0 := by
        have hterm1 : ∑ j : Fin (n + 2),
            (if (j : ℕ) = 0 then p' 0 * p' 0 else 0) • (d⁄dX)^[j] f =
            p' 0 • (p' 0 • f) := by
          rw [Fin.sum_univ_succ]
          simp [mul_smul]
        have hterm2 : ∑ j : Fin (n + 2),
            (if hj : (j : ℕ) < n + 1 then
              p' 0 * Polynomial.derivative (p' (⟨j, hj⟩ : Fin (n + 1)).succ) -
                Polynomial.derivative (p' 0) * p' (⟨j, hj⟩ : Fin (n + 1)).succ
            else 0) • (d⁄dX)^[j] f =
            ∑ i : Fin (n + 1),
              (p' 0 • (Polynomial.derivative (p' i.succ) • (d⁄dX)^[i] f) -
                Polynomial.derivative (p' 0) • (p' i.succ • (d⁄dX)^[i] f)) := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, Nat.lt_irrefl, ↓reduceDIte, zero_smul,
            add_zero]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [i.isLt, sub_smul, mul_smul]
        have hterm3 : ∑ j : Fin (n + 2),
            (if hj : 0 < (j : ℕ) then
              p' 0 * p' (⟨(j : ℕ) - 1, by omega⟩ : Fin (n + 1)).succ
            else 0) • (d⁄dX)^[j] f =
            ∑ i : Fin (n + 1), p' 0 • (p' i.succ • (d⁄dX)^[(i : ℕ) + 1] f) := by
          rw [Fin.sum_univ_succ]
          simp [mul_smul]
        have hfull : ∑ j : Fin (n + 2), q j • (d⁄dX)^[j] f =
            p' 0 • (Polynomial.derivative (p' 0) • g + p' 0 • f +
              ∑ i : Fin (n + 1),
                (Polynomial.derivative (p' i.succ) • (d⁄dX)^[i] f +
                  p' i.succ • (d⁄dX)^[(i : ℕ) + 1] f)) -
            Polynomial.derivative (p' 0) •
              (p' 0 • g + ∑ i : Fin (n + 1), p' i.succ • (d⁄dX)^[i] f) := by
          have hq_split : ∑ j : Fin (n + 2), q j • (d⁄dX)^[j] f =
              (∑ j : Fin (n + 2), (if (j : ℕ) = 0 then p' 0 * p' 0 else 0) • (d⁄dX)^[j] f) +
              (∑ j : Fin (n + 2),
                (if hj : (j : ℕ) < n + 1 then
                  p' 0 * Polynomial.derivative (p' (⟨j, hj⟩ : Fin (n + 1)).succ) -
                    Polynomial.derivative (p' 0) * p' (⟨j, hj⟩ : Fin (n + 1)).succ
                else 0) • (d⁄dX)^[j] f) +
              (∑ j : Fin (n + 2),
                (if hj : 0 < (j : ℕ) then
                  p' 0 * p' (⟨(j : ℕ) - 1, by omega⟩ : Fin (n + 1)).succ
                else 0) • (d⁄dX)^[j] f) := by
            simp only [q, add_smul, Finset.sum_add_distrib]
          rw [hq_split, hterm1, hterm2, hterm3]
          simp only [smul_add, Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          have hcancel : p' 0 • (Polynomial.derivative (p' 0) • g) =
              Polynomial.derivative (p' 0) • (p' 0 • g) := by
            rw [smul_smul, smul_smul, mul_comm]
          rw [hcancel]
          abel
        exact hfull.trans hcomb
      exact (dfiniteOrder_le hq_last hq_sum).trans (by omega)

variable (k) in
/-- A D-finite formal power series `f : k⟦X⟧` is *D-finite stable* if it admits an infinite tower
of formal antiderivatives `g₀, g₁, g₂, …` with `g₀ = f` and `d⁄dX g_{i+1} = gᵢ` all having the
exact same minimal differential order as `f`. -/
def IsDFiniteStable (f : k⟦X⟧) : Prop :=
  IsDFinite k f ∧ ∃ g : ℕ → k⟦X⟧,
    g 0 = f ∧ (∀ i : ℕ, d⁄dX (g (i + 1)) = g i) ∧
    ∀ i : ℕ, dfiniteOrder k (g i) = dfiniteOrder k f

omit [CharZero k] in
/-- Definitional unfolding lemma for `PowerSeries.IsDFiniteStable`. -/
theorem isDFiniteStable_def {f : k⟦X⟧} :
    IsDFiniteStable k f ↔ IsDFinite k f ∧ ∃ g : ℕ → k⟦X⟧,
      g 0 = f ∧ (∀ i : ℕ, d⁄dX (g (i + 1)) = g i) ∧
      ∀ i : ℕ, dfiniteOrder k (g i) = dfiniteOrder k f :=
  Iff.rfl

variable (k) in
/-- A formal power series `f : k⟦X⟧` is *eventually D-finite stable* if some iterated formal
integral `(formalIntegral k)^[m] f` is D-finite stable. -/
def IsEventuallyDFiniteStable (f : k⟦X⟧) : Prop :=
  ∃ m : ℕ, IsDFiniteStable k ((formalIntegral k)^[m] f)

omit [CharZero k] in
/-- Definitional unfolding lemma for `PowerSeries.IsEventuallyDFiniteStable`. -/
theorem isEventuallyDFiniteStable_def {f : k⟦X⟧} :
    IsEventuallyDFiniteStable k f ↔ ∃ m : ℕ, IsDFiniteStable k ((formalIntegral k)^[m] f) :=
  Iff.rfl

private theorem coeff_iterate_formalIntegral (f : k⟦X⟧) (i n : ℕ) :
    coeff n ((formalIntegral k)^[i] f) =
      if n < i then 0
      else coeff (n - i) f * (((n - i).factorial : k) / (n.factorial : k)) := by
  induction i generalizing n with
  | zero =>
    simp [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial : k) ≠ 0)]
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_formalIntegral_succ, ih]
      split_ifs with h1 h2 h2
      · simp
      · omega
      · omega
      · have hsub : n + 1 - (i + 1) = n - i := by omega
        rw [hsub, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), Nat.cast_add_one_ne_zero n]

private theorem factorial_ratio_pRecursive (i : ℕ) :
    ∃ q : Fin 2 → k[X], q (Fin.last 1) ≠ 0 ∧ (∀ j, (q j).natDegree ≤ 1) ∧
      ∀ m : ℕ, ∑ j : Fin 2, (q j).eval (m : k) *
        (((m + j).factorial : k) / ((m + j + i).factorial : k)) = 0 := by
  refine ⟨![-(Polynomial.X + 1), Polynomial.X + Polynomial.C ((i + 1 : ℕ) : k)],
    ?_, ?_, ?_⟩
  · intro h0
    have hlast : Polynomial.X + Polynomial.C ((i + 1 : ℕ) : k) = 0 := by simpa using h0
    have hdeg : (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : k)).natDegree = 1 := by
      rw [add_comm, Polynomial.natDegree_C_add, Polynomial.natDegree_X]
    rw [hlast, Polynomial.natDegree_zero] at hdeg
    exact zero_ne_one hdeg
  · intro j
    fin_cases j
    · dsimp
      rw [Polynomial.natDegree_neg]
      exact (Polynomial.natDegree_add_le _ _).trans (by simp)
    · dsimp
      exact (Polynomial.natDegree_add_le _ _).trans (by simp)
  · intro m
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.val_zero, Fin.val_one, add_zero, Polynomial.eval_neg,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
      Nat.cast_add, Nat.cast_one]
    have h1 : ((m + 1).factorial : k) = ((m : k) + 1) * (m.factorial : k) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have h2 : ((m + 1 + i).factorial : k) = ((m : k) + (i : k) + 1) * ((m + i).factorial : k) := by
      have hid : m + 1 + i = (m + i) + 1 := by omega
      rw [hid, Nat.factorial_succ, Nat.cast_mul]
      push_cast
      ring
    have hne1 : ((m + i).factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : ((m : k) + (i : k) + 1) ≠ 0 := by
      simpa [Nat.cast_add] using Nat.cast_add_one_ne_zero (m + i)
    rw [h1, h2]
    field_simp [hne1, hne2]
    ring

private theorem X_pow_mul_iterate_derivative_X_pow_mul (i j : ℕ) (h : k⟦X⟧) :
    X ^ j * (d⁄dX)^[j] (X ^ i * h) =
      ∑ t ∈ Finset.range (j + 1),
        ((j.choose t * i.descFactorial (j - t) : ℕ) : k) • (X ^ (i + t) * (d⁄dX)^[t] h) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : X ^ (j + 1) * (d⁄dX)^[j + 1] (X ^ i * h) =
        X * d⁄dX (X ^ j * (d⁄dX)^[j] (X ^ i * h)) - (j : k) • (X ^ j * (d⁄dX)^[j] (X ^ i * h)) := by
      rw [Function.iterate_succ_apply', Derivation.leibniz, Derivation.leibniz_pow]
      simp only [PowerSeries.derivative_X, smul_eq_mul, nsmul_eq_mul, mul_one]
      rw [mul_add]
      have h1 : X * ((d⁄dX)^[j] (X ^ i * h) * ((j : k⟦X⟧) * X ^ (j - 1))) =
          (j : k) • (X ^ j * (d⁄dX)^[j] (X ^ i * h)) := by
        cases j with
        | zero => simp
        | succ j =>
          simp only [Nat.add_sub_cancel, Algebra.smul_def, Nat.cast_add, Nat.cast_one, map_add,
            map_one, map_natCast]
          rw [pow_succ']
          ring
      rw [h1, ← mul_assoc, ← pow_succ']
      abel
    rw [hstep, ih, map_sum, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ t ∈ Finset.range (j + 1),
        X * d⁄dX (((j.choose t * i.descFactorial (j - t) : ℕ) : k) •
          (X ^ (i + t) * (d⁄dX)^[t] h)) -
        (j : k) • (((j.choose t * i.descFactorial (j - t) : ℕ) : k) •
          (X ^ (i + t) * (d⁄dX)^[t] h)) =
        (((j.choose t * i.descFactorial (j - t) : ℕ) : k) * ((i : k) + (t : k) - (j : k))) •
          (X ^ (i + t) * (d⁄dX)^[t] h) +
        ((j.choose t * i.descFactorial (j - t) : ℕ) : k) •
          (X ^ (i + (t + 1)) * (d⁄dX)^[t + 1] h) := by
      intro t _
      rw [Derivation.map_smul, Derivation.leibniz, Derivation.leibniz_pow]
      simp only [PowerSeries.derivative_X, smul_eq_mul, nsmul_eq_mul, mul_one]
      rw [add_comm (X ^ (i + t) * _), smul_add, mul_add, Function.iterate_succ_apply']
      have hdx : X * (((d⁄dX)^[t] h) * (((i + t : ℕ) : k⟦X⟧) * X ^ (i + t - 1))) =
          ((i : k) + (t : k)) • (X ^ (i + t) * (d⁄dX)^[t] h) := by
        cases h0 : i + t with
        | zero =>
          have hi0 : i = 0 := by omega
          have ht0 : t = 0 := by omega
          subst hi0 ht0
          simp
        | succ m =>
          have hcast : ((m + 1 : ℕ) : k⟦X⟧) = (i : k⟦X⟧) + (t : k⟦X⟧) := by
            rw [← h0, Nat.cast_add]
          simp only [Nat.add_sub_cancel, Algebra.smul_def, map_add, map_natCast, hcast]
          rw [pow_succ']
          ring
      have hdx2 : X * (X ^ (i + t) * d⁄dX ((d⁄dX)^[t] h)) =
          X ^ (i + (t + 1)) * d⁄dX ((d⁄dX)^[t] h) := by
        rw [← add_assoc, pow_succ']
        ring
      simp only [mul_smul_comm _ X]
      rw [hdx, hdx2, smul_smul, smul_smul, add_sub_right_comm, ← sub_smul]
      congr 2
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hshift : ∑ t ∈ Finset.range (j + 1),
        ((j.choose t * i.descFactorial (j - t) : ℕ) : k) •
          (X ^ (i + (t + 1)) * (d⁄dX)^[t + 1] h) =
        ∑ t ∈ Finset.range (j + 2),
          (if t = 0 then (0 : k)
           else ((j.choose (t - 1) * i.descFactorial (j + 1 - t) : ℕ) : k)) •
            (X ^ (i + t) * (d⁄dX)^[t] h) := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_smul, add_zero,
        Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      congr 4
      omega
    have hstay : ∑ t ∈ Finset.range (j + 1),
        (((j.choose t * i.descFactorial (j - t) : ℕ) : k) * ((i : k) + (t : k) - (j : k))) •
          (X ^ (i + t) * (d⁄dX)^[t] h) =
        ∑ t ∈ Finset.range (j + 2),
          (if t < j + 1 then
            ((j.choose t * i.descFactorial (j - t) : ℕ) : k) * ((i : k) + (t : k) - (j : k))
           else 0) • (X ^ (i + t) * (d⁄dX)^[t] h) := by
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [Nat.lt_irrefl, ↓reduceIte, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      simp [Finset.mem_range.mp ht]
    rw [hshift, hstay, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht_lt : t < j + 2 := Finset.mem_range.mp ht
    rw [← add_smul]
    congr 1
    have hdesc : ∀ m : ℕ, (i.descFactorial m : k) * ((i : k) - (m : k)) =
        (i.descFactorial (m + 1) : k) := by
      intro m
      rcases lt_trichotomy m i with hlt | rfl | hgt
      · have h1 : i.descFactorial (m + 1) = i.descFactorial m * (i - m) := by
          rw [Nat.descFactorial_succ, mul_comm]
        rw [h1, Nat.cast_mul, Nat.cast_sub hlt.le]
      · simp [Nat.descFactorial_succ]
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt,
          Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul]
    cases t with
    | zero =>
      simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.choose_zero_right, one_mul, Nat.sub_zero,
        Nat.cast_zero, add_zero]
      simpa [sub_eq_add_neg] using hdesc j
    | succ t =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, show j + 1 - (t + 1) = j - t by omega]
      by_cases hlt' : t + 1 < j + 1
      · simp only [hlt', ↓reduceIte]
        have hsub_eq : (i : k) + ((t : k) + 1) - (j : k) = (i : k) - ((j - (t + 1) : ℕ) : k) := by
          rw [Nat.cast_sub (by omega : t + 1 ≤ j)]
          push_cast
          ring
        rw [hsub_eq, Nat.cast_mul, mul_assoc, hdesc (j - (t + 1)),
          show j - (t + 1) + 1 = j - t by omega, Nat.choose_succ_succ]
        push_cast
        ring
      · have htj : t = j := by omega
        subst htj
        simp

private theorem exists_X_pow_mul_iterate_derivative_comb (i t : ℕ) (h : k⟦X⟧) :
    ∃ c : Fin (t + 1) → k, c (Fin.last t) = 1 ∧
      X ^ (i + t) * (d⁄dX)^[t] h =
        ∑ j : Fin (t + 1), c j • (X ^ (j : ℕ) * (d⁄dX)^[j] (X ^ i * h)) := by
  classical
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have hleib := X_pow_mul_iterate_derivative_X_pow_mul i t h
    rw [Finset.sum_range_succ] at hleib
    simp only [Nat.choose_self, Nat.sub_self, Nat.descFactorial_zero, mul_one, Nat.cast_one,
      one_smul] at hleib
    have hsolve : X ^ (i + t) * (d⁄dX)^[t] h =
        (1 : k) • (X ^ t * (d⁄dX)^[t] (X ^ i * h)) -
          ∑ u ∈ Finset.range t,
            ((t.choose u * i.descFactorial (t - u) : ℕ) : k) • (X ^ (i + u) * (d⁄dX)^[u] h) := by
      rw [one_smul, hleib, add_sub_cancel_left]
    choose cSub hcSub_last hcSub_eq using fun u : Fin t ↦ ih u u.isLt
    let c : Fin (t + 1) → k := fun j ↦
      (if j = Fin.last t then 1 else 0) -
        ∑ u : Fin t, if hj : (j : ℕ) < (u : ℕ) + 1 then
          ((t.choose u * i.descFactorial (t - u) : ℕ) : k) * cSub u ⟨j, hj⟩
        else 0
    refine ⟨c, ?_, ?_⟩
    · simp only [c, ↓reduceIte, Fin.val_last]
      have h0 : ∑ u : Fin t, (if hj : t < (u : ℕ) + 1 then
          ((t.choose u * i.descFactorial (t - u) : ℕ) : k) * cSub u ⟨t, hj⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun u _ ↦ by
          have hnot : ¬ (t < (u : ℕ) + 1) := by have := u.isLt; omega
          simp [hnot]
      rw [h0, sub_zero]
    · rw [hsolve, ← Fin.sum_univ_eq_sum_range]
      simp_rw [hcSub_eq]
      have hswap : ∑ u : Fin t, ((t.choose u * i.descFactorial (t - u) : ℕ) : k) •
          ∑ j : Fin ((u : ℕ) + 1), cSub u j • (X ^ (j : ℕ) * (d⁄dX)^[j] (X ^ i * h)) =
          ∑ j : Fin (t + 1), (∑ u : Fin t,
            if hj : (j : ℕ) < (u : ℕ) + 1 then
              ((t.choose u * i.descFactorial (t - u) : ℕ) : k) * cSub u ⟨j, hj⟩
            else 0) • (X ^ (j : ℕ) * (d⁄dX)^[j] (X ^ i * h)) := by
        have hinner : ∀ u : Fin t, ((t.choose u * i.descFactorial (t - u) : ℕ) : k) •
            ∑ j : Fin ((u : ℕ) + 1), cSub u j • (X ^ (j : ℕ) * (d⁄dX)^[j] (X ^ i * h)) =
            ∑ j : Fin (t + 1),
              (if hj : (j : ℕ) < (u : ℕ) + 1 then
                ((t.choose u * i.descFactorial (t - u) : ℕ) : k) * cSub u ⟨j, hj⟩
              else 0) • (X ^ (j : ℕ) * (d⁄dX)^[j] (X ^ i * h)) := by
          intro u
          rw [Finset.smul_sum]
          have hle : (u : ℕ) + 1 ≤ t + 1 := by have := u.isLt; omega
          rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE hle))
            (Finset.subset_univ _)]
          · rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hle hab)]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [j.isLt, smul_smul]
          · intro j _ hj_not
            have hnot : ¬ ((j : ℕ) < (u : ℕ) + 1) := fun hj_lt ↦
              hj_not (Finset.mem_image.mpr ⟨⟨j, hj_lt⟩, Finset.mem_univ _, rfl⟩)
            simp [hnot]
        simp_rw [hinner]
        rw [Finset.sum_comm]
        simp only [Finset.sum_smul]
      rw [hswap]
      have hfirst : (1 : k) • (X ^ t * (d⁄dX)^[t] (X ^ i * h)) =
          ∑ j : Fin (t + 1),
            (if j = Fin.last t then (1 : k) else 0) • (X ^ (j : ℕ) * (d⁄dX)^[j] (X ^ i * h)) := by
        rw [Finset.sum_eq_single (Fin.last t) (fun j _ hj ↦ by simp [hj]) (by simp)]
        simp
      rw [hfirst, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [c]
      rw [sub_smul]

private theorem dfiniteOrder_X_pow_mul_le (i : ℕ) {h : k⟦X⟧} (hh : IsDFinite k h) :
    dfiniteOrder k (X ^ i * h) ≤ dfiniteOrder k h := by
  classical
  set s := dfiniteOrder k h
  obtain ⟨p, hp_last, hp_sum⟩ := hh.exists_minimal_equation
  choose c hc_last hc_eq using fun t : Fin (s + 1) ↦
    exists_X_pow_mul_iterate_derivative_comb i t h
  let ptilde : Fin (s + 1) → k[X] := fun j ↦
    ∑ t : Fin (s + 1),
      if hj : (j : ℕ) < (t : ℕ) + 1 then
        p t * Polynomial.X ^ (s - (t : ℕ)) * Polynomial.C (c t ⟨j, hj⟩) * Polynomial.X ^ (j : ℕ)
      else 0
  have hptilde_last : ptilde (Fin.last s) ≠ 0 := by
    have hval : ptilde (Fin.last s) = p (Fin.last s) * Polynomial.X ^ s := by
      simp only [ptilde, Fin.val_last]
      have hne : ∀ t : Fin (s + 1), t ≠ Fin.last s → ¬ (s < (t : ℕ) + 1) := by
        intro t ht
        have := t.isLt
        have : (t : ℕ) ≠ s := fun h ↦ ht (Fin.ext h)
        omega
      rw [Finset.sum_eq_single (Fin.last s) (fun t _ ht ↦ by simp [hne t ht]) (by simp)]
      have hlt : s < s + 1 := Nat.lt_succ_self s
      have hlast_c : c (Fin.last s) ⟨s, hlt⟩ = 1 := hc_last (Fin.last s)
      simp [hlt, hlast_c]
    rw [hval]
    exact mul_ne_zero hp_last (pow_ne_zero s Polynomial.X_ne_zero)
  have hptilde_sum : ∑ j : Fin (s + 1), ptilde j • (d⁄dX)^[j] (X ^ i * h) = 0 := by
    have h0 : (Polynomial.X ^ (i + s) : k[X]) • ∑ t : Fin (s + 1), p t • (d⁄dX)^[t] h = 0 := by
      rw [hp_sum, smul_zero]
    rw [Finset.smul_sum] at h0
    have hrewrite : ∑ t : Fin (s + 1), (Polynomial.X ^ (i + s) : k[X]) • (p t • (d⁄dX)^[t] h) =
        ∑ t : Fin (s + 1), ∑ j : Fin (s + 1),
          (if hj : (j : ℕ) < (t : ℕ) + 1 then
            p t * Polynomial.X ^ (s - (t : ℕ)) * Polynomial.C (c t ⟨j, hj⟩) * Polynomial.X ^ (j : ℕ)
          else 0) • (d⁄dX)^[j] (X ^ i * h) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have ht_le : (t : ℕ) ≤ s := Nat.lt_succ_iff.mp t.isLt
      have hpow_eq : (Polynomial.X ^ (i + s) : k[X]) =
          Polynomial.X ^ (s - (t : ℕ)) * Polynomial.X ^ (i + (t : ℕ)) := by
        rw [← pow_add]
        congr 1
        omega
      have hpow : (Polynomial.X ^ (i + s) : k[X]) • (p t • (d⁄dX)^[t] h) =
          (p t * Polynomial.X ^ (s - (t : ℕ))) • (X ^ (i + (t : ℕ)) * (d⁄dX)^[t] h) := by
        rw [hpow_eq, smul_smul, mul_assoc, mul_comm (Polynomial.X ^ (i + (t : ℕ))) (p t),
          ← mul_assoc, mul_comm (Polynomial.X ^ (s - (t : ℕ))) (p t), mul_smul,
          polynomial_X_pow_smul]
      rw [hpow, hc_eq t, Finset.smul_sum]
      have hle : (t : ℕ) + 1 ≤ s + 1 := Nat.add_le_add_right ht_le 1
      rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE hle)) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hle hab)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Fin.val_castLE, j.isLt, ↓reduceDIte, mul_smul, polynomial_X_pow_smul,
          polynomial_C_smul]
      · intro j _ hj_not
        have hnot : ¬ ((j : ℕ) < (t : ℕ) + 1) := fun hj_lt ↦
          hj_not (Finset.mem_image.mpr ⟨⟨j, hj_lt⟩, Finset.mem_univ _, rfl⟩)
        simp [hnot]
    rw [hrewrite, Finset.sum_comm] at h0
    simpa only [ptilde, Finset.sum_smul] using h0
  exact dfiniteOrder_le hptilde_last hptilde_sum

private theorem monotone_nat_bounded_stabilizes {u : ℕ → ℕ} (hmono : Monotone u)
    {B : ℕ} (hbdd : ∀ n, u n ≤ B) :
    ∃ m : ℕ, ∀ n : ℕ, m ≤ n → u n = u m := by
  suffices h : ∀ k : ℕ, ∀ m₀ : ℕ, B - u m₀ ≤ k → ∃ m : ℕ, m₀ ≤ m ∧ ∀ n : ℕ, m ≤ n → u n = u m by
    obtain ⟨m, _, hm⟩ := h B 0 (Nat.sub_le B (u 0))
    exact ⟨m, hm⟩
  intro k
  induction k with
  | zero =>
    intro m₀ hk
    refine ⟨m₀, le_rfl, fun n hn ↦ ?_⟩
    have h1 := hmono hn
    have h2 := hbdd n
    omega
  | succ k ih =>
    intro m₀ hk
    by_cases hconst : ∀ n : ℕ, m₀ ≤ n → u n = u m₀
    · exact ⟨m₀, le_rfl, hconst⟩
    · push Not at hconst
      obtain ⟨n₁, hn₁_ge, hn₁_ne⟩ := hconst
      have hgt : u m₀ < u n₁ := lt_of_le_of_ne (hmono hn₁_ge) hn₁_ne.symm
      have hbdd' := hbdd n₁
      obtain ⟨m, hm_ge, hm⟩ := ih n₁ (by omega)
      exact ⟨m, hn₁_ge.trans hm_ge, hm⟩

/-- **Eventual stability of D-finite series.** For every D-finite formal power series `f : k⟦X⟧`
over a field `k` of characteristic zero, there exists `m : ℕ` such that the minimal differential
order of `(formalIntegral k)^[m + j] f` is constant for all `j : ℕ`, so `(formalIntegral k)^[m] f`
is D-finite stable. -/
theorem IsDFinite.isEventuallyDFiniteStable {f : k⟦X⟧} (hf : IsDFinite k f) :
    IsEventuallyDFiniteStable k f := by
  classical
  obtain ⟨r₀, q₀, hq₀_last, hq₀_rec⟩ := isDFinite_iff_pRecursive.mp hf
  simp only [smul_eq_mul] at hq₀_rec
  let r₁ := r₀ + 1
  let q₁ : Fin (r₁ + 1) → k[X] :=
    Fin.cons 0 fun j ↦ (q₀ j).comp (Polynomial.X + 1)
  have hq₁_last : q₁ (Fin.last r₁) ≠ 0 := by
    intro h0
    have hcomp : (q₀ (Fin.last r₀)).comp (Polynomial.X + 1) = 0 := by
      simpa [q₁, r₁] using h0
    rcases Polynomial.comp_eq_zero_iff.mp hcomp with h | ⟨_, hdeg⟩
    · exact hq₀_last h
    · have h1 : (Polynomial.X + (1 : k[X])).natDegree = 1 := by
        rw [add_comm, Polynomial.natDegree_one_add, Polynomial.natDegree_X]
      rw [hdeg, Polynomial.natDegree_C] at h1
      exact zero_ne_one h1
  have hq₁_rec : ∀ n : ℕ, ∑ j : Fin (r₁ + 1), (q₁ j).eval (n : k) * coeff (n + j) f = 0 := by
    intro n
    rw [Fin.sum_univ_succ]
    simp only [q₁, r₁, Fin.cons_zero, Polynomial.eval_zero, zero_mul, zero_add, Fin.cons_succ,
      Fin.val_succ, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
    have h := hq₀_rec (n + 1)
    convert h using 2 with j
    simp [Nat.cast_add, add_left_comm, add_comm]
  let d₁ := Finset.univ.sup fun j : Fin (r₁ + 1) ↦ (q₁ j).natDegree
  have hq₁_deg : ∀ j : Fin (r₁ + 1), (q₁ j).natDegree ≤ d₁ := fun j ↦
    Finset.le_sup (f := fun j ↦ (q₁ j).natDegree) (Finset.mem_univ j)
  let B : ℕ := 2 * max d₁ 1 * r₁ ^ 2 * 1 ^ 2 + 1
  let g : ℕ → k⟦X⟧ := fun i ↦ (PowerSeries.formalIntegral k)^[i] f
  have hg_dfinite : ∀ i : ℕ, IsDFinite k (g i) := by
    intro i
    induction i with
    | zero => exact hf
    | succ i ih =>
      dsimp only [g]
      rw [Function.iterate_succ_apply']
      exact IsDFinite.formalIntegral ih
  have hg_mono : Monotone (fun i ↦ dfiniteOrder k (g i)) :=
    monotone_nat_of_le_succ fun i ↦ by
      dsimp only [g]
      rw [Function.iterate_succ_apply']
      exact dfiniteOrder_le_formalIntegral (hg_dfinite i)
  have hg_bdd : ∀ i : ℕ, dfiniteOrder k (g i) ≤ B := by
    intro i
    let h : k⟦X⟧ := mk fun m ↦
      coeff m f * ((m.factorial : k) / ((m + i).factorial : k))
    have hgi_eq : g i = X ^ i * h := by
      ext n
      rw [coeff_X_pow_mul']
      dsimp only [g]
      rw [coeff_iterate_formalIntegral]
      split_ifs with h1 h2 h2
      · omega
      · rfl
      · dsimp only [h]
        rw [coeff_mk, show n - i + i = n by omega]
      · omega
    obtain ⟨q₂, hq₂_last, hq₂_deg, hq₂_rec⟩ := factorial_ratio_pRecursive (k := k) i
    obtain ⟨r, q, _, hq_last, hq_deg, hq_rec⟩ := Sequence.IsPRecursive.mul_bounds
      (a := fun m ↦ coeff m f)
      (b := fun m ↦ (m.factorial : k) / ((m + i).factorial : k))
      (Nat.succ_pos r₀) le_rfl hq₁_last hq₁_deg hq₁_rec hq₂_last hq₂_deg hq₂_rec
    have hh_ord : dfiniteOrder k h ≤ B := by
      have hrec' : ∀ n : ℕ, ∑ l, (q l).eval (n : k) * coeff (n + l) h = 0 := by
        simpa [h] using hq_rec
      exact dfiniteOrder_le_of_pRecursive hq_last hq_deg hrec'
    have hh_dfin : IsDFinite k h := isDFinite_iff_pRecursive.mpr ⟨r, q, hq_last, by
      intro n
      simpa [h, smul_eq_mul] using hq_rec n⟩
    rw [hgi_eq]
    exact (dfiniteOrder_X_pow_mul_le i hh_dfin).trans hh_ord
  obtain ⟨m, hm⟩ := monotone_nat_bounded_stabilizes hg_mono hg_bdd
  refine ⟨m, hg_dfinite m, fun j ↦ g (m + j), ?_, ?_, ?_⟩
  · simp [g]
  · intro j
    dsimp only [g]
    rw [show m + (j + 1) = (m + j) + 1 by omega, Function.iterate_succ_apply',
      derivative_formalIntegral]
  · intro j
    exact hm (m + j) (Nat.le_add_right m j)

end Stability

end PowerSeries
