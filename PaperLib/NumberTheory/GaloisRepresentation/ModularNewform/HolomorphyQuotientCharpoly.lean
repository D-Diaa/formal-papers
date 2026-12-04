/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.FieldTheory.FunctionField.Differential.Residue
public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
public import TauCeti.FieldTheory.FunctionField.HolomorphyRing.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Approximation
public import TauCeti.FieldTheory.FunctionField.Place.Degree
public import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
public import TauCeti.RingTheory.LaurentSeries.Derivative

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characteristic Polynomials on Finite-Length Holomorphy Quotients

This module develops evaluation homomorphisms at degree-one places, strong approximation on proper
holomorphy rings with finite-dimensional principal quotients, and the characteristic polynomial of
multiplication on such quotients, under standard Lean axioms:

1. **Degree-one place evaluation and composite valuation rings** (`placeEval`, `placeEval_eq_iff`,
   `placeCompositeValSubring`): constructs the evaluation ring homomorphism `Q.integers →+* K` at
   any degree-one place `Q : Place K E` and the composite valuation subring
   `R_Q = {z ∈ Q.integers | placeEval hQ z ∈ V}` attached to a valuation subring `V ⊆ K`.
2. **Strong approximation and CRT witnesses** (`exists_holomorphyRing_approx`,
   `exists_holomorphyRing_crt`): proves simultaneous approximation modulo `Q.ord a` on the zero
   locus `S_a = {Q ∈ 𝒮 | 0 < Q.ord a}` of a nonzero element `a ∈ holomorphyRing 𝒮` with
   finite-dimensional quotient `holomorphyRing 𝒮 ⧸ (a)`.
3. **Characteristic polynomial formula** (`charpoly_eq_toMatrix_charpoly`,
   `charpoly_of_isLowerTriangular`, `charpoly_mulLeft_holomorphyQuot`): proves that multiplication
   by `r ∈ holomorphyRing 𝒮` on `holomorphyRing 𝒮 ⧸ (a)` has characteristic polynomial
   `∏_{Q ∈ S_a} (X - C (placeEval hQ r)) ^ (Q.ord a).toNat`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM **254**, Springer (2009),
  Chs. 1 and 3.
* M. Deuring, *Reduktion algebraischer Funktionenkörper nach Primdivisoren des Konstantenkörpers*,
  Math. Z. **47** (1942), 643–654.
-/

public section

open Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators IntermediateField LaurentSeries WithZero

namespace PaperLib.GaloisRepresentation.ModularNewform.TateTubeSpecialization

/-! ### 2. Evaluation at Degree-One Places and Characteristic Polynomials of Holomorphy Quotients -/

section HolomorphyCharpoly

private lemma valuation_add_eq_right_of_lt' {R Γ₀ : Type*} [Ring R]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀) {x y : R}
    (h : v x < v y) : v (x + y) = v y := by
  refine le_antisymm ((v.map_add x y).trans (max_le h.le le_rfl)) ?_
  have h1 : v y ≤ max (v (x + y)) (v (-x)) :=
    calc v y = v ((x + y) + (-x)) := by congr 1; abel
      _ ≤ max (v (x + y)) (v (-x)) := v.map_add (x + y) (-x)
  rw [v.map_neg] at h1
  rcases le_max_iff.mp h1 with hle | hle
  · exact hle
  · exact absurd (lt_of_lt_of_le h hle) (lt_irrefl _)

/-- Canonical evaluation homomorphism `Q.integers →+* K` at a degree-one place `Q : Place K E`. -/
noncomputable def placeEval {K E : Type*} [Field K] [Field E] [Algebra K E]
    {Q : Place K E} (hQ : Q.degree = 1) : Q.integers →+* K where
  toFun z := ((Q.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hQ) z.1 z.2).choose
  map_one' := by
    set c1 := ((Q.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hQ) 1
      (one_mem _)).choose
    have h1 := ((Q.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hQ) 1
      (one_mem _)).choose_spec
    by_contra hne
    have hsub : (1 : E) - algebraMap K E c1 = algebraMap K E (1 - c1) := by simp
    rw [hsub, Q.isTrivialOn.eq_one _ (sub_ne_zero.mpr (Ne.symm hne))] at h1
    exact lt_irrefl 1 h1
  map_zero' := by
    set c0 := ((Q.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hQ) 0
      (zero_mem _)).choose
    have h0 := ((Q.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hQ) 0
      (zero_mem _)).choose_spec
    by_contra hne
    have hsub : (0 : E) - algebraMap K E c0 = algebraMap K E (-c0) := by simp
    rw [hsub, Q.isTrivialOn.eq_one _ (neg_ne_zero.mpr hne)] at h0
    exact lt_irrefl 1 h0
  map_add' x y := by
    set cx := ((Q.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hQ) x.1 x.2).choose
    set cy := ((Q.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hQ) y.1 y.2).choose
    set cxy := ((Q.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hQ) (x + y).1
      (x + y).2).choose
    have hx := ((Q.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hQ) x.1 x.2).choose_spec
    have hy := ((Q.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hQ) y.1 y.2).choose_spec
    have hxy := ((Q.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hQ) (x + y).1
      (x + y).2).choose_spec
    by_contra hne
    have heq : algebraMap K E (cxy - (cx + cy)) =
        (x.1 - algebraMap K E cx) + (y.1 - algebraMap K E cy) -
          ((x + y).1 - algebraMap K E cxy) := by
      change algebraMap K E (cxy - (cx + cy)) =
        (x.1 - algebraMap K E cx) + (y.1 - algebraMap K E cy) -
          ((x.1 + y.1) - algebraMap K E cxy)
      simp only [map_sub, map_add]; ring
    have hlt : Q.valuation (algebraMap K E (cxy - (cx + cy))) < 1 := by
      rw [heq]
      exact (Q.valuation.map_sub _ _).trans_lt
        (max_lt ((Q.valuation.map_add _ _).trans_lt (max_lt hx hy)) hxy)
    rw [Q.isTrivialOn.eq_one _ (sub_ne_zero.mpr hne)] at hlt
    exact lt_irrefl 1 hlt
  map_mul' x y := by
    set cx := ((Q.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hQ) x.1 x.2).choose
    set cy := ((Q.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hQ) y.1 y.2).choose
    set cxy := ((Q.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hQ) (x * y).1
      (x * y).2).choose
    have hx := ((Q.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hQ) x.1 x.2).choose_spec
    have hy := ((Q.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hQ) y.1 y.2).choose_spec
    have hxy := ((Q.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hQ) (x * y).1
      (x * y).2).choose_spec
    by_contra hne
    have heq : algebraMap K E (cxy - cx * cy) =
        (x.1 - algebraMap K E cx) * y.1 + algebraMap K E cx * (y.1 - algebraMap K E cy) -
          ((x * y).1 - algebraMap K E cxy) := by
      change algebraMap K E (cxy - cx * cy) =
        (x.1 - algebraMap K E cx) * y.1 + algebraMap K E cx * (y.1 - algebraMap K E cy) -
          ((x.1 * y.1) - algebraMap K E cxy)
      simp only [map_sub, map_mul]; ring
    have hy_le : Q.valuation y.1 ≤ 1 := (Place.mem_integers_iff Q).mp y.2
    have hcx_le : Q.valuation (algebraMap K E cx) ≤ 1 :=
      (Place.mem_integers_iff Q).mp (Q.algebraMap_mem_integers cx)
    have h1 : Q.valuation ((x.1 - algebraMap K E cx) * y.1) < 1 := by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_left hy_le zero_le).trans_lt (by simpa using hx)
    have h2 : Q.valuation (algebraMap K E cx * (y.1 - algebraMap K E cy)) < 1 := by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_right hcx_le zero_le).trans_lt (by simpa using hy)
    have hlt : Q.valuation (algebraMap K E (cxy - cx * cy)) < 1 := by
      rw [heq]
      exact (Q.valuation.map_sub _ _).trans_lt
        (max_lt ((Q.valuation.map_add _ _).trans_lt (max_lt h1 h2)) hxy)
    rw [Q.isTrivialOn.eq_one _ (sub_ne_zero.mpr hne)] at hlt
    exact lt_irrefl 1 hlt

theorem placeEval_sub_valuation_lt_one {K E : Type*} [Field K] [Field E] [Algebra K E]
    {Q : Place K E} (hQ : Q.degree = 1) (z : Q.integers) :
    Q.valuation (z.1 - algebraMap K E (placeEval hQ z)) < 1 :=
  ((Q.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hQ) z.1 z.2).choose_spec

theorem placeEval_eq_iff {K E : Type*} [Field K] [Field E] [Algebra K E]
    {Q : Place K E} (hQ : Q.degree = 1) (z : Q.integers) (c : K) :
    placeEval hQ z = c ↔ Q.valuation (z.1 - algebraMap K E c) < 1 := by
  refine ⟨fun h ↦ h ▸ placeEval_sub_valuation_lt_one hQ z, fun hc ↦ ?_⟩
  by_contra hne
  have heq : algebraMap K E (placeEval hQ z - c) =
      (z.1 - algebraMap K E c) - (z.1 - algebraMap K E (placeEval hQ z)) := by
    rw [map_sub]; ring
  have hlt : Q.valuation (algebraMap K E (placeEval hQ z - c)) < 1 := by
    rw [heq]
    exact (Q.valuation.map_sub _ _).trans_lt (max_lt hc (placeEval_sub_valuation_lt_one hQ z))
  rw [Q.isTrivialOn.eq_one _ (sub_ne_zero.mpr hne)] at hlt
  exact lt_irrefl 1 hlt

@[simp]
theorem placeEval_algebraMap {K E : Type*} [Field K] [Field E] [Algebra K E]
    {Q : Place K E} (hQ : Q.degree = 1) (c : K) :
    placeEval hQ ⟨algebraMap K E c, Q.algebraMap_mem_integers c⟩ = c :=
  (placeEval_eq_iff hQ _ c).mpr (by rw [sub_self, map_zero]; exact zero_lt_one)

theorem placeEval_eq_zero_iff {K E : Type*} [Field K] [Field E] [Algebra K E]
    {Q : Place K E} (hQ : Q.degree = 1) (z : Q.integers) :
    placeEval hQ z = 0 ↔ Q.valuation z.1 < 1 := by
  simpa using placeEval_eq_iff hQ z 0

/-- **Strong Approximation for Proper Holomorphy Rings with Finite-Dimensional Quotient**:
given a proper set of places `𝒮` (`Q₀ ∉ 𝒮`), `D := holomorphyRing 𝒮`, a nonzero `a : D` such that
`D ⧸ (a)` is finite-dimensional over `K`, and `S_a := {Q ∈ 𝒮 | 0 < Q.ord a}`, any targets
`f : Place K E → E` regular on `S_a` are simultaneously approximated modulo `Q.ord a` by a single
element `d : D`. -/
theorem exists_holomorphyRing_approx {K E : Type*} [Field K] [IsAlgClosed K] [Field E]
    [Algebra K E] (hFE : IsFunctionField K E) {𝒮 : Set (Place K E)} {Q₀ : Place K E}
    (hQ₀ : Q₀ ∉ 𝒮) (a : ↥(holomorphyRing 𝒮)) (ha0 : (a : E) ≠ 0)
    [FiniteDimensional K (↥(holomorphyRing 𝒮) ⧸ Ideal.span ({a} : Set ↥(holomorphyRing 𝒮)))]
    (S_a : Finset (Place K E)) (hSa : ∀ Q, Q ∈ S_a ↔ Q ∈ 𝒮 ∧ 0 < Q.ord (a : E))
    (f : Place K E → E) (hf : ∀ Q ∈ S_a, f Q ∈ Q.integers) :
    ∃ d : ↥(holomorphyRing 𝒮),
      ∀ Q ∈ S_a, Q.ord ((d : E) - f Q) ≥ Q.ord (a : E) ∨ (d : E) = f Q := by
  classical
  let D := holomorphyRing 𝒮
  let I : Ideal D := Ideal.span ({a} : Set D)
  obtain ⟨w, hw⟩ := Place.exists_forall_mem_ord_sub_eq S_a f fun Q ↦ Q.ord (a : E)
  let S_poles : Finset (Place K E) :=
    if hw0 : w = 0 then ∅
    else ((Divisor.principal hFE (Units.mk0 w hw0)).support).filter fun Q ↦
      Q ∈ 𝒮 ∧ Q.ord w < 0
  have hS_poles_mem : ∀ Q, Q ∈ S_poles ↔ Q ∈ 𝒮 ∧ Q.ord w < 0 := fun Q ↦ by
    dsimp only [S_poles]
    split_ifs with hw0
    · subst hw0; simp
    · simp only [Finset.mem_filter, Finsupp.mem_support_iff]
      refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, h1, h2⟩⟩
      change (Divisor.principal hFE (Units.mk0 w hw0)).coeff Q ≠ 0
      rw [Divisor.coeff_principal]
      exact h2.ne
  have hS_disj : Disjoint S_poles S_a := by
    rw [Finset.disjoint_left]
    intro Q hQp hQa
    have hneg : Q.ord w < 0 := ((hS_poles_mem Q).mp hQp).2
    have hwa := hw Q hQa
    have ha_pos : 0 < Q.ord (a : E) := ((hSa Q).mp hQa).2
    have hwf : w - f Q ∈ Q.integers := Q.mem_integers_iff_ord_nonneg.mpr (by omega)
    have hw_int : w ∈ Q.integers := by
      have : w = (w - f Q) + f Q := by ring
      rw [this]; exact add_mem hwf (hf Q hQa)
    have := Q.mem_integers_iff_ord_nonneg.mp hw_int
    omega
  -- Construct `u ∈ D` with `Q.ord u = 0` on `S_a` and `Q.ord (u * w) ≥ 0` on `𝒮`.
  obtain ⟨C_rr, hC_rr⟩ := exists_forall_dim_eq_degree_add_one_sub_genus hFE
    isIntegrallyClosedIn_of_isAlgClosed
  let B₀ : Divisor K E := ∑ Q ∈ S_poles, (-Q.ord w) • WeilDivisor.ofPoint Q
  let degB : ℤ := Divisor.degree B₀
  let m : ℤ := max 0 (C_rr + degB + (S_a.card : ℤ) + 2)
  have hQ₀_deg : Q₀.degree = 1 := Q₀.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE
  have hex_hQ : ∀ Q ∈ S_a, ∃ h : E, h ≠ 0 ∧ h ∈ D ∧ Q.ord h = 0 ∧
      (∀ Q' ∈ S_a, Q' ≠ Q → 1 ≤ Q'.ord h) ∧
      (∀ Qp ∈ S_poles, -Qp.ord w ≤ Qp.ord h) := fun Q hQa ↦ by
    let D_Q : Divisor K E :=
      m • WeilDivisor.ofPoint Q₀ - B₀ - ∑ Q' ∈ S_a.erase Q, WeilDivisor.ofPoint Q'
    have hdeg_DQ : Divisor.degree D_Q = m - degB - ((S_a.card : ℤ) - 1) := by
      dsimp only [D_Q, B₀, degB]
      rw [Divisor.degree_sub, Divisor.degree_sub, Divisor.degree_zsmul, Divisor.degree_ofPoint,
        hQ₀_deg, map_sum, map_sum]
      have hsum : (∑ Q' ∈ S_a.erase Q, Divisor.degree (WeilDivisor.ofPoint Q')) =
          ((S_a.card : ℤ) - 1) := by
        have h1 : ∀ Q' ∈ S_a.erase Q, Divisor.degree (WeilDivisor.ofPoint Q') = 1 := fun Q' _ ↦ by
          rw [Divisor.degree_ofPoint, Q'.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE]
          rfl
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_erase_of_mem hQa]
        have hpos : 1 ≤ S_a.card := Finset.card_pos.mpr ⟨Q, hQa⟩
        omega
      rw [hsum]; ring
    have hQ_deg : Q.degree = 1 := Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE
    have hdeg_sub : Divisor.degree (D_Q - WeilDivisor.ofPoint Q) = Divisor.degree D_Q - 1 := by
      rw [Divisor.degree_sub, Divisor.degree_ofPoint, hQ_deg]; rfl
    have hdim1 : (D_Q.dim : ℤ) = Divisor.degree D_Q + 1 - genus K E :=
      hC_rr D_Q (by rw [hdeg_DQ]; omega)
    have hdim2 : ((D_Q - WeilDivisor.ofPoint Q).dim : ℤ) =
        Divisor.degree (D_Q - WeilDivisor.ofPoint Q) + 1 - genus K E :=
      hC_rr (D_Q - WeilDivisor.ofPoint Q) (by rw [hdeg_sub, hdeg_DQ]; omega)
    have hlt_dim : (D_Q - WeilDivisor.ofPoint Q).dim < D_Q.dim := by omega
    have hle_sub : riemannRochSpace (D_Q - WeilDivisor.ofPoint Q) ≤ riemannRochSpace D_Q := by
      intro x hx
      rw [mem_riemannRochSpace_iff] at hx ⊢
      intro P
      refine (hx P).trans ?_
      apply WithZero.exp_le_exp.mpr
      change (D_Q - WeilDivisor.ofPoint Q).coeff P ≤ D_Q.coeff P
      rw [WeilDivisor.coeff_sub]
      have hnn : (0 : ℤ) ≤ (WeilDivisor.ofPoint Q).coeff P := by
        rw [← one_zsmul (WeilDivisor.ofPoint Q), ← WeilDivisor.single_eq_zsmul_ofPoint]
        change 0 ≤ Finsupp.single Q (1 : ℤ) P
        by_cases hPQ : P = Q <;> simp [hPQ]
      omega
    have hne_sub : riemannRochSpace (D_Q - WeilDivisor.ofPoint Q) ≠ riemannRochSpace D_Q := by
      intro heq
      have hfin_eq := congrArg (fun S : Submodule K E ↦ Module.finrank K S) heq
      rw [Divisor.dim_def, Divisor.dim_def] at hlt_dim
      exact hlt_dim.ne hfin_eq
    have hex_mem : ∃ h ∈ riemannRochSpace D_Q,
        h ∉ riemannRochSpace (D_Q - WeilDivisor.ofPoint Q) := by
      by_contra hall; push Not at hall
      exact hne_sub (le_antisymm hle_sub fun h hh ↦ hall h hh)
    obtain ⟨h, hh_in, hh_not⟩ := hex_mem
    have hh0 : h ≠ 0 := fun h0 ↦ hh_not (h0 ▸ zero_mem _)
    have hfinsupp_sum : ∀ (S : Finset (Place K E)) (f : Place K E → Divisor K E) (P : Place K E),
        WeilDivisor.coeff (∑ i ∈ S, f i) P = ∑ i ∈ S, WeilDivisor.coeff (f i) P := fun S f P ↦ by
      induction S using Finset.induction_on with
      | empty => simp [WeilDivisor.coeff]
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, WeilDivisor.coeff_add, ih]
    have hcoeff_B0 : ∀ P, B₀.coeff P = if P ∈ S_poles then -P.ord w else 0 := fun P ↦ by
      refine (hfinsupp_sum S_poles (fun Qp ↦ (-Qp.ord w) • WeilDivisor.ofPoint Qp) P).trans ?_
      have hterm : ∀ Qp ∈ S_poles, ((-Qp.ord w) • WeilDivisor.ofPoint Qp).coeff P =
          if Qp = P then -Qp.ord w else 0 := fun Qp _ ↦ by
        rw [← WeilDivisor.single_eq_zsmul_ofPoint]
        change Finsupp.single Qp (-Qp.ord w) P = _
        rw [Finsupp.single_apply]
      rw [Finset.sum_congr rfl hterm]
      split_ifs with hP
      · rw [Finset.sum_eq_single P (fun Qp _ hne ↦ by simp [hne]) (fun h ↦ absurd hP h)]
        simp
      · exact Finset.sum_eq_zero fun Qp hQp ↦ by simp [show Qp ≠ P from fun h ↦ hP (h ▸ hQp)]
    have hcoeff_er : ∀ P, (∑ Q' ∈ S_a.erase Q, WeilDivisor.ofPoint Q').coeff P =
        if P ∈ S_a.erase Q then 1 else 0 := fun P ↦ by
      refine (hfinsupp_sum (S_a.erase Q) (fun Q' ↦ WeilDivisor.ofPoint Q') P).trans ?_
      have hterm : ∀ Q' ∈ S_a.erase Q, (WeilDivisor.ofPoint Q').coeff P =
          if Q' = P then 1 else 0 := fun Q' _ ↦ by
        rw [← one_zsmul (WeilDivisor.ofPoint Q'), ← WeilDivisor.single_eq_zsmul_ofPoint]
        change Finsupp.single Q' (1 : ℤ) P = _
        rw [Finsupp.single_apply]
      rw [Finset.sum_congr rfl hterm]
      split_ifs with hP
      · rw [Finset.sum_eq_single P (fun Q' _ hne ↦ by simp [hne]) (fun h ↦ absurd hP h)]
        simp
      · exact Finset.sum_eq_zero fun Q' hQ' ↦ by simp [show Q' ≠ P from fun h ↦ hP (h ▸ hQ')]
    have hcoeff_DQ : ∀ P, D_Q.coeff P =
        (if P = Q₀ then m else 0) - (if P ∈ S_poles then -P.ord w else 0) -
          (if P ∈ S_a.erase Q then 1 else 0) := fun P ↦ by
      dsimp only [D_Q]
      rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_sub, hcoeff_B0, hcoeff_er]
      congr 2
      rw [← WeilDivisor.single_eq_zsmul_ofPoint]
      change (Finsupp.single Q₀ m) P = _
      rw [Finsupp.single_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · rfl
    have hh_ord : ∀ P, -D_Q.coeff P ≤ P.ord h := fun P ↦
      (mem_riemannRochSpace_iff_neg_le_ord hh0).mp hh_in P
    have hhD : h ∈ D := by
      rw [mem_holomorphyRing_iff_forall_ord_nonneg]
      intro P hP
      have h1 := hh_ord P
      rw [hcoeff_DQ P] at h1
      have hP0 : P ≠ Q₀ := fun h ↦ hQ₀ (h ▸ hP)
      simp only [hP0, ↓reduceIte, zero_sub] at h1
      split_ifs at h1 with h1p h1e h2e
      · have := ((hS_poles_mem P).mp h1p).2; omega
      · have := ((hS_poles_mem P).mp h1p).2; omega
      · omega
      · omega
    have hhQ : Q.ord h = 0 := by
      have hle0 : Q.ord h ≤ 0 := by
        by_contra hpos; push Not at hpos
        apply hh_not
        rw [mem_riemannRochSpace_iff_neg_le_ord hh0]
        intro P
        rw [WeilDivisor.coeff_sub]
        by_cases hPQ : P = Q
        · subst P
          have hQp : Q ∉ S_poles := Finset.disjoint_right.mp hS_disj hQa
          have hQ0' : Q ≠ Q₀ := fun h ↦ hQ₀ (h ▸ ((hSa Q).mp hQa).1)
          have hQe : Q ∉ S_a.erase Q := Finset.notMem_erase Q S_a
          have hDQ0 : D_Q.coeff Q = 0 := by rw [hcoeff_DQ Q]; simp [hQ0', hQp, hQe]
          have hofP : (WeilDivisor.ofPoint Q).coeff Q = 1 := by
            rw [← one_zsmul (WeilDivisor.ofPoint Q), ← WeilDivisor.single_eq_zsmul_ofPoint]
            change Finsupp.single Q (1 : ℤ) Q = 1; simp
          rw [hDQ0, hofP]; omega
        · have hofP : (WeilDivisor.ofPoint Q).coeff P = 0 := by
            rw [← one_zsmul (WeilDivisor.ofPoint Q), ← WeilDivisor.single_eq_zsmul_ofPoint]
            change Finsupp.single Q (1 : ℤ) P = 0; simp [Ne.symm hPQ]
          rw [hofP, sub_zero]
          have := hh_ord P; omega
      have hge0 : 0 ≤ Q.ord h :=
        mem_holomorphyRing_iff_forall_ord_nonneg.mp hhD Q ((hSa Q).mp hQa).1
      omega
    refine ⟨h, hh0, hhD, hhQ, fun Q' hQ' hne ↦ ?_, fun Qp hQp ↦ ?_⟩
    · have h1 := hh_ord Q'
      rw [hcoeff_DQ Q'] at h1
      have hQ'0 : Q' ≠ Q₀ := fun h ↦ hQ₀ (h ▸ ((hSa Q').mp hQ').1)
      have hQ'p : Q' ∉ S_poles := Finset.disjoint_right.mp hS_disj hQ'
      have hQ'e : Q' ∈ S_a.erase Q := Finset.mem_erase.mpr ⟨hne, hQ'⟩
      simp only [hQ'0, hQ'p, hQ'e, ↓reduceIte] at h1
      omega
    · have h1 := hh_ord Qp
      rw [hcoeff_DQ Qp] at h1
      have hQp0 : Qp ≠ Q₀ := fun h ↦ hQ₀ (h ▸ ((hS_poles_mem Qp).mp hQp).1)
      have hQpe : Qp ∉ S_a.erase Q := fun h ↦
        Finset.disjoint_left.mp hS_disj hQp (Finset.mem_of_mem_erase h)
      simp only [hQp0, hQp, hQpe, ↓reduceIte] at h1
      omega
  choose h hh0 hhD hhQ hhQ' hhQp using hex_hQ
  let uE : E := ∑ Q ∈ S_a, if hQ : Q ∈ S_a then h Q hQ else 0
  have huD : uE ∈ D := D.sum_mem fun Q hQ ↦ by
    simp only [hQ, ↓reduceDIte]; exact hhD Q hQ
  let u : D := ⟨uE, huD⟩
  have hu_ord : ∀ Q ∈ S_a, Q.ord uE = 0 := fun Q hQ ↦ by
    dsimp only [uE]
    have hlt : ∀ Q' ∈ S_a, Q' ≠ Q →
        Q.ord (if hQ : Q ∈ S_a then h Q hQ else 0) <
          Q.ord (if hQ' : Q' ∈ S_a then h Q' hQ' else 0) := fun Q' hQ' hne ↦ by
      simp only [hQ, hQ', ↓reduceDIte, hhQ Q hQ]
      have := hhQ' Q' hQ' Q hQ (Ne.symm hne)
      omega
    rw [Q.ord_sum_eq_of_forall_lt hQ (by simp [hQ, hh0 Q hQ]) hlt]
    simp [hQ, hhQ Q hQ]
  have huwD : uE * w ∈ D := by
    rw [mem_holomorphyRing_iff_forall_ord_nonneg]
    intro P hP
    by_cases hw0 : w = 0
    · rw [hw0, mul_zero, Place.ord_zero]
    by_cases hu0 : uE = 0
    · rw [hu0, zero_mul, Place.ord_zero]
    rw [P.ord_mul hu0 hw0]
    by_cases hneg : P.ord w < 0
    · have hPp : P ∈ S_poles := (hS_poles_mem P).mpr ⟨hP, hneg⟩
      have hval_u : P.valuation uE ≤ WithZero.exp (P.ord w) := by
        dsimp only [uE]
        refine P.valuation.map_sum_le fun Q hQ ↦ ?_
        simp only [hQ, ↓reduceDIte]
        rw [P.valuation_eq_exp_neg_ord (hh0 Q hQ)]
        apply WithZero.exp_le_exp.mpr
        have := hhQp Q hQ P hPp
        omega
      rw [P.valuation_eq_exp_neg_ord hu0] at hval_u
      have := WithZero.exp_le_exp.mp hval_u
      omega
    · have hu_nn : 0 ≤ P.ord uE := mem_holomorphyRing_iff_forall_ord_nonneg.mp huD P hP
      omega
  -- `mulLeft u` on the finite-dimensional `K`-space `D ⧸ I` is injective, hence surjective!
  let T_u : (D ⧸ I) →ₗ[K] (D ⧸ I) :=
    { toFun := fun x ↦ Ideal.Quotient.mk I u * x
      map_add' := fun x y ↦ mul_add _ x y
      map_smul' := fun c x ↦ by rw [mul_smul_comm]; rfl }
  have hTu_inj : Function.Injective T_u := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I (u * r) = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
    obtain ⟨s, hs⟩ := hx
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hr_div : (r : E) / (a : E) ∈ D := by
      rw [mem_holomorphyRing_iff_forall_ord_nonneg]
      intro P hP
      by_cases hr0 : (r : E) = 0
      · rw [hr0, zero_div, Place.ord_zero]
      rw [P.ord_div hr0 ha0]
      by_cases hPa : P ∈ S_a
      · have huP : P.ord uE = 0 := hu_ord P hPa
        have hEq : uE * (r : E) = (a : E) * (s : E) := congrArg Subtype.val hs
        have hu0 : uE ≠ 0 := by
          intro h0; rw [h0] at hEq
          have h1 : (P : Place K E).ord uE = 0 := huP
          rw [h0, Place.ord_zero] at h1
          -- wait: `uE ≠ 0` because `S_a` is nonempty (P ∈ S_a)!
          have hne_s : (uE : E) ≠ 0 := by
            dsimp only [uE]
            refine P.sum_ne_zero_of_forall_ord_lt hPa (by simp [hPa, hh0 P hPa]) fun Q' hQ' hne ↦ ?_
            simp only [hPa, hQ', ↓reduceDIte, hhQ P hPa]
            have := hhQ' Q' hQ' P hPa (Ne.symm hne); omega
          exact hne_s h0
        have hs0 : (s : E) ≠ 0 := fun h0 ↦ by
          rw [h0, mul_zero] at hEq; exact mul_ne_zero hu0 hr0 hEq
        have hord := congrArg P.ord hEq
        rw [P.ord_mul hu0 hr0, P.ord_mul ha0 hs0, huP, zero_add] at hord
        have hs_nn := mem_holomorphyRing_iff_forall_ord_nonneg.mp s.2 P hP
        omega
      · have ha_le : P.ord (a : E) ≤ 0 := by
          by_contra hpos; push Not at hpos
          exact hPa ((hSa P).mpr ⟨hP, hpos⟩)
        have ha_ge := mem_holomorphyRing_iff_forall_ord_nonneg.mp a.2 P hP
        have hr_ge := mem_holomorphyRing_iff_forall_ord_nonneg.mp r.2 P hP
        omega
    exact ⟨⟨_, hr_div⟩, Subtype.ext (by change (r : E) = (a : E) * ((r : E) / (a : E)); field_simp)⟩
  have hTu_surj : Function.Surjective T_u := LinearMap.surjective_of_injective hTu_inj
  obtain ⟨vx, hvx⟩ := hTu_surj 1
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective vx
  have huv : Ideal.Quotient.mk I (u * v - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero]; exact hvx
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at huv
  obtain ⟨q, hq⟩ := huv
  let d : D := v * ⟨uE * w, huwD⟩
  refine ⟨d, fun Q hQ ↦ ?_⟩
  by_cases hdw : (d : E) = f Q
  · exact Or.inr hdw
  left
  have h1 : (d : E) - w = (a : E) * (q : E) * w := by
    have hqE : uE * (v : E) - 1 = (a : E) * (q : E) := congrArg Subtype.val hq
    change (v : E) * (uE * w) - w = (a : E) * (q : E) * w
    linear_combination w * hqE
  have hord_dw : Q.ord ((d : E) - w) ≥ Q.ord (a : E) ∨ (d : E) - w = 0 := by
    by_cases h0 : (d : E) - w = 0
    · exact Or.inr h0
    left
    rw [h1] at h0 ⊢
    have hq0 : (q : E) ≠ 0 := fun h ↦ h0 (by simp [h])
    have hw0 : w ≠ 0 := fun h ↦ h0 (by simp [h])
    rw [Q.ord_mul (mul_ne_zero ha0 hq0) hw0, Q.ord_mul ha0 hq0]
    have hq_nn := mem_holomorphyRing_iff_forall_ord_nonneg.mp q.2 Q ((hSa Q).mp hQ).1
    have hw_nn : 0 ≤ Q.ord w := by
      have hwa := hw Q hQ
      have ha_pos := ((hSa Q).mp hQ).2
      have hwf : w - f Q ∈ Q.integers := Q.mem_integers_iff_ord_nonneg.mpr (by omega)
      have hw_int : w ∈ Q.integers := by
        have : w = (w - f Q) + f Q := by ring
        rw [this]; exact add_mem hwf (hf Q hQ)
      exact Q.mem_integers_iff_ord_nonneg.mp hw_int
    omega
  have hdecomp : (d : E) - f Q = ((d : E) - w) + (w - f Q) := by ring
  rcases hord_dw with hge | h0
  · have hval1 : Q.valuation ((d : E) - w) ≤ WithZero.exp (-Q.ord (a : E)) := by
      by_cases h0' : (d : E) - w = 0
      · simp [h0']
      · rw [Q.valuation_eq_exp_neg_ord h0']; exact WithZero.exp_le_exp.mpr (by omega)
    have hval2 : Q.valuation (w - f Q) ≤ WithZero.exp (-Q.ord (a : E)) := by
      by_cases h0' : w - f Q = 0
      · simp [h0']
      · rw [Q.valuation_eq_exp_neg_ord h0', hw Q hQ]
    have hval := (Q.valuation.map_add _ _).trans (max_le hval1 hval2)
    rw [← hdecomp, Q.valuation_eq_exp_neg_ord (sub_ne_zero.mpr hdw)] at hval
    have := WithZero.exp_le_exp.mp hval
    omega
  · rw [hdecomp, h0, zero_add, hw Q hQ]

/-- For any finite basis `b` of `M` over `R`, `f.charpoly = (LinearMap.toMatrix b b f).charpoly`. -/
theorem charpoly_eq_toMatrix_charpoly {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) (f : M →ₗ[R] M) :
    f.charpoly = (LinearMap.toMatrix b b f).charpoly :=
  (LinearMap.charpoly_toMatrix f b).symm

/-- Lower-triangular `charpoly` formula over any commutative ring `R` and linear order `ι`. -/
theorem charpoly_of_isLowerTriangular {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] (M : Matrix ι ι R) (hM : ∀ i j : ι, i < j → M i j = 0) :
    M.charpoly = ∏ i : ι, (Polynomial.X - Polynomial.C (M i i)) := by
  change M.charmatrix.det = _
  have htri : M.charmatrix.IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := hij
    rw [Matrix.charmatrix_apply_ne M i j hij'.ne, hM i j hij', map_zero, neg_zero]
  rw [Matrix.det_of_isLowerTriangular M.charmatrix htri]
  exact Finset.prod_congr rfl fun i _ ↦ Matrix.charmatrix_apply_eq M i

/-- Local truncated ideal `I_Q(a) = {d ∈ holomorphyRing 𝒮 | d = 0 ∨ Q.ord a ≤ Q.ord d}`. -/
@[expose]
def holomorphyLocalIdeal {K E : Type*} [Field K] [Field E] [Algebra K E]
    {𝒮 : Set (Place K E)} (a : ↥(holomorphyRing 𝒮)) {Q : Place K E} (hQ𝒮 : Q ∈ 𝒮) :
    Ideal ↥(holomorphyRing 𝒮) where
  carrier := {d | (d : E) = 0 ∨ Q.ord (a : E) ≤ Q.ord (d : E)}
  add_mem' {x y} hx hy := by
    by_cases hxy : (x : E) + (y : E) = 0
    · exact Or.inl hxy
    right
    change Q.ord (a : E) ≤ Q.ord ((x : E) + (y : E))
    have hvx : Q.valuation (x : E) ≤ WithZero.exp (-Q.ord (a : E)) := by
      rcases hx with hx0 | hxo
      · simp [hx0]
      · by_cases h0 : (x : E) = 0
        · simp [h0]
        · rw [Q.valuation_eq_exp_neg_ord h0]; exact WithZero.exp_le_exp.mpr (by omega)
    have hvy : Q.valuation (y : E) ≤ WithZero.exp (-Q.ord (a : E)) := by
      rcases hy with hy0 | hyo
      · simp [hy0]
      · by_cases h0 : (y : E) = 0
        · simp [h0]
        · rw [Q.valuation_eq_exp_neg_ord h0]; exact WithZero.exp_le_exp.mpr (by omega)
    have hv := (Q.valuation.map_add (x : E) (y : E)).trans (max_le hvx hvy)
    rw [Q.valuation_eq_exp_neg_ord hxy] at hv
    have := WithZero.exp_le_exp.mp hv; omega
  zero_mem' := Or.inl rfl
  smul_mem' c {x} hx := by
    by_cases hcx : (c : E) * (x : E) = 0
    · exact Or.inl hcx
    right
    change Q.ord (a : E) ≤ Q.ord ((c : E) * (x : E))
    have hc0 : (c : E) ≠ 0 := left_ne_zero_of_mul hcx
    have hx0 : (x : E) ≠ 0 := right_ne_zero_of_mul hcx
    rcases hx with hx0' | hxo
    · exact absurd hx0' hx0
    · rw [Q.ord_mul hc0 hx0]
      have := mem_holomorphyRing_iff_forall_ord_nonneg.mp c.2 Q hQ𝒮
      omega

/-- **CRT Separation Witness on a Proper Holomorphy Ring**: for a distinguished place `P ∈ S_a`,
there exists `r ∈ holomorphyRing 𝒮` with `placeEval hP r = 1` and `placeEval hQ r = 0` at every
other place `Q ∈ S_a \ {P}`. -/
theorem exists_holomorphyRing_crt {K E : Type*} [Field K] [IsAlgClosed K] [Field E]
    [Algebra K E] (hFE : IsFunctionField K E) {𝒮 : Set (Place K E)} {Q₀ : Place K E}
    (hQ₀ : Q₀ ∉ 𝒮) (a : ↥(holomorphyRing 𝒮)) (ha0 : (a : E) ≠ 0)
    [FiniteDimensional K (↥(holomorphyRing 𝒮) ⧸ Ideal.span ({a} : Set ↥(holomorphyRing 𝒮)))]
    (S_a : Finset (Place K E)) (hSa : ∀ Q, Q ∈ S_a ↔ Q ∈ 𝒮 ∧ 0 < Q.ord (a : E))
    (P : Place K E) (hP : P ∈ S_a) :
    ∃ r : ↥(holomorphyRing 𝒮),
      placeEval (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE)
        ⟨r.1, (mem_holomorphyRing_iff.mp r.2) P ((hSa P).mp hP).1⟩ = 1 ∧
      ∀ Q (hQ : Q ∈ S_a), Q ≠ P →
        placeEval (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE)
          ⟨r.1, (mem_holomorphyRing_iff.mp r.2) Q ((hSa Q).mp hQ).1⟩ = 0 := by
  classical
  obtain ⟨r, hr⟩ := exists_holomorphyRing_approx hFE hQ₀ a ha0 S_a hSa
    (fun Q ↦ if Q = P then (1 : E) else 0)
    (fun Q _ ↦ by
      split_ifs
      · exact one_mem _
      · exact zero_mem _)
  refine ⟨r, ?_, fun Q hQ hQP ↦ ?_⟩
  · rw [placeEval_eq_iff, map_one]
    have h1 := hr P hP
    simp only [↓reduceIte] at h1
    rcases h1 with hge | heq
    · by_cases h0 : (r : E) - 1 = 0
      · rw [h0, map_zero]; exact zero_lt_one
      · exact (P.valuation_lt_one_iff_ord_pos h0).mpr (lt_of_lt_of_le ((hSa P).mp hP).2 hge)
    · rw [heq, sub_self, map_zero]; exact zero_lt_one
  · rw [placeEval_eq_zero_iff]
    have h1 := hr Q hQ
    simp only [hQP, ↓reduceIte, sub_zero] at h1
    rcases h1 with hge | heq
    · by_cases h0 : (r : E) = 0
      · rw [h0, map_zero]; exact zero_lt_one
      · exact (Q.valuation_lt_one_iff_ord_pos h0).mpr (lt_of_lt_of_le ((hSa Q).mp hQ).2 hge)
    · rw [heq, map_zero]; exact zero_lt_one

private lemma exists_triangular_basis_holomorphyLocalQuot_one {K E : Type*} [Field K]
    [IsAlgClosed K] [Field E] [Algebra K E] (hFE : IsFunctionField K E) {𝒮 : Set (Place K E)}
    (a : ↥(holomorphyRing 𝒮)) (S_a : Finset (Place K E))
    (hSa : ∀ Q, Q ∈ S_a ↔ Q ∈ 𝒮 ∧ 0 < Q.ord (a : E)) (r : ↥(holomorphyRing 𝒮)) (Q : S_a)
    (he1 : (Q.1.ord (a : E)).toNat = 1) :
    let D := holomorphyRing 𝒮
    let IQ : Ideal D := holomorphyLocalIdeal a ((hSa Q.1).mp Q.2).1
    let eQ : ℕ := (Q.1.ord (a : E)).toNat
    let mulQ : (D ⧸ IQ) →ₗ[K] (D ⧸ IQ) :=
      { toFun := fun x ↦ Ideal.Quotient.mk IQ r * x
        map_add' := fun x y ↦ mul_add _ x y
        map_smul' := fun c x ↦ by rw [mul_smul_comm]; rfl }
    ∃ bQ : Module.Basis (Fin eQ) K (D ⧸ IQ),
      (∀ i j : Fin eQ, i < j → LinearMap.toMatrix bQ bQ mulQ i j = 0) ∧
      (∀ i : Fin eQ, LinearMap.toMatrix bQ bQ mulQ i i =
        placeEval (Q.1.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE)
          ⟨r.1, (mem_holomorphyRing_iff.mp r.2) Q.1 ((hSa Q.1).mp Q.2).1⟩) := by
  classical
  intro D IQ eQ mulQ
  have heQ_cast : (eQ : ℤ) = Q.1.ord (a : E) := Int.toNat_of_nonneg ((hSa Q.1).mp Q.2).2.le
  have hQdeg : Q.1.degree = 1 := Q.1.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE
  have _hord1 : Q.1.ord (a : E) = 1 := by omega
  let evQRing : (D ⧸ IQ) →+* K :=
    Ideal.Quotient.lift IQ
      ((placeEval hQdeg).comp
        { toFun := fun d : D ↦ ⟨d.1, (mem_holomorphyRing_iff.mp d.2) Q.1 ((hSa Q.1).mp Q.2).1⟩
          map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
          map_zero' := rfl, map_add' := fun _ _ ↦ rfl }) fun d hd ↦ by
        change placeEval hQdeg ⟨d.1, _⟩ = 0
        rw [placeEval_eq_zero_iff]
        rcases hd with h0 | hle
        · rw [h0, map_zero]; exact zero_lt_one
        · by_cases hd0 : (d : E) = 0
          · rw [hd0, map_zero]; exact zero_lt_one
          · exact (Q.1.valuation_lt_one_iff_ord_pos hd0).mpr (by omega)
  let evQ : (D ⧸ IQ) →ₗ[K] K :=
    { toFun := evQRing
      map_add' := evQRing.map_add
      map_smul' := fun c x ↦ by
        obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hsm : c • Ideal.Quotient.mk IQ d = Ideal.Quotient.mk IQ (algebraMap K D c * d) := by
          rw [← Algebra.smul_def]
          exact (_root_.map_smul (Ideal.Quotient.mkₐ K IQ) c d).symm
        rw [hsm]
        have hdQ : d.1 ∈ Q.1.integers := (mem_holomorphyRing_iff.mp d.2) Q.1 ((hSa Q.1).mp Q.2).1
        change placeEval hQdeg
            ⟨algebraMap K E c * d.1, mul_mem (Q.1.algebraMap_mem_integers c) hdQ⟩ =
          c * placeEval hQdeg ⟨d.1, hdQ⟩
        have hmul : (⟨algebraMap K E c * d.1, mul_mem (Q.1.algebraMap_mem_integers c) hdQ⟩ :
            Q.1.integers) = ⟨algebraMap K E c, Q.1.algebraMap_mem_integers c⟩ * ⟨d.1, hdQ⟩ :=
          Subtype.ext rfl
        rw [hmul, map_mul, placeEval_algebraMap] }
  have hevQ_bij : Function.Bijective evQ := by
    refine ⟨(injective_iff_map_eq_zero evQ).mpr fun x hx ↦ ?_, fun c ↦
      ⟨Ideal.Quotient.mk IQ (algebraMap K D c), placeEval_algebraMap hQdeg c⟩⟩
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change placeEval hQdeg ⟨d.1, _⟩ = 0 at hx
    rw [placeEval_eq_zero_iff] at hx
    by_cases hd0 : (d : E) = 0
    · exact Or.inl hd0
    · right
      have := (Q.1.valuation_lt_one_iff_ord_pos hd0).mp hx
      omega
  let _ : Unique (Fin eQ) := ⟨⟨⟨0, by omega⟩⟩, fun i ↦ Fin.ext (by omega)⟩
  let eK : (D ⧸ IQ) ≃ₗ[K] (Fin eQ → K) :=
    (LinearEquiv.ofBijective evQ hevQ_bij).trans (LinearEquiv.funUnique (Fin eQ) K K).symm
  let bQ : Module.Basis (Fin eQ) K (D ⧸ IQ) := Module.Basis.ofEquivFun eK
  refine ⟨bQ, fun i j hij ↦ by omega, fun i ↦ ?_⟩
  rw [LinearMap.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply]
  change evQ (Ideal.Quotient.mk IQ r * bQ i) = _
  have hbi : bQ i = 1 := by
    apply eK.injective
    funext j
    have hji : j = i := Fin.ext (by omega)
    subst hji
    have hL : eK (bQ j) j = 1 := by
      rw [← Module.Basis.ofEquivFun_repr_apply eK (bQ j) j]
      change (bQ.repr (bQ j)) j = 1
      rw [Module.Basis.repr_self, Finsupp.single_eq_same]
    have hR : eK 1 j = 1 := map_one (placeEval hQdeg)
    exact hL.trans hR.symm
  rw [hbi, mul_one]
  rfl

private lemma exists_triangular_basis_holomorphyLocalQuot {K E : Type*} [Field K] [IsAlgClosed K]
    [Field E] [Algebra K E] (hFE : IsFunctionField K E) {𝒮 : Set (Place K E)} {Q₀ : Place K E}
    (hQ₀ : Q₀ ∉ 𝒮) (a : ↥(holomorphyRing 𝒮)) (ha0 : (a : E) ≠ 0)
    [FiniteDimensional K (↥(holomorphyRing 𝒮) ⧸ Ideal.span ({a} : Set ↥(holomorphyRing 𝒮)))]
    (S_a : Finset (Place K E)) (hSa : ∀ Q, Q ∈ S_a ↔ Q ∈ 𝒮 ∧ 0 < Q.ord (a : E))
    (r : ↥(holomorphyRing 𝒮)) (Q : S_a) :
    let D := holomorphyRing 𝒮
    let IQ : Ideal D := holomorphyLocalIdeal a ((hSa Q.1).mp Q.2).1
    let eQ : ℕ := (Q.1.ord (a : E)).toNat
    let mulQ : (D ⧸ IQ) →ₗ[K] (D ⧸ IQ) :=
      { toFun := fun x ↦ Ideal.Quotient.mk IQ r * x
        map_add' := fun x y ↦ mul_add _ x y
        map_smul' := fun c x ↦ by rw [mul_smul_comm]; rfl }
    ∃ bQ : Module.Basis (Fin eQ) K (D ⧸ IQ),
      (∀ i j : Fin eQ, i < j → LinearMap.toMatrix bQ bQ mulQ i j = 0) ∧
      (∀ i : Fin eQ, LinearMap.toMatrix bQ bQ mulQ i i =
        placeEval (Q.1.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE)
          ⟨r.1, (mem_holomorphyRing_iff.mp r.2) Q.1 ((hSa Q.1).mp Q.2).1⟩) := by
  classical
  intro D IQ eQ mulQ
  have heQ_pos : 0 < eQ := Int.lt_toNat.mpr ((hSa Q.1).mp Q.2).2
  have heQ_cast : (eQ : ℤ) = Q.1.ord (a : E) := Int.toNat_of_nonneg ((hSa Q.1).mp Q.2).2.le
  have hQdeg : Q.1.degree = 1 := Q.1.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE
  by_cases he1 : eQ = 1
  · exact exists_triangular_basis_holomorphyLocalQuot_one hFE a S_a hSa r Q he1
  · have hord_ge2 : 2 ≤ Q.1.ord (a : E) := by omega
    obtain ⟨t₀, ht₀⟩ := Q.1.ord_surjective 1
    have ht₀0 : t₀ ≠ 0 := fun h ↦ by rw [h, Place.ord_zero] at ht₀; exact zero_ne_one ht₀
    have ht₀_int : t₀ ∈ Q.1.integers := Q.1.mem_integers_iff_ord_nonneg.mpr (by omega)
    obtain ⟨t, ht⟩ := exists_holomorphyRing_approx hFE hQ₀ a ha0 S_a hSa
      (fun P ↦ if P = Q.1 then t₀ else 0)
      (fun P _ ↦ by
        split_ifs with hPQ
        · subst hPQ; exact ht₀_int
        · exact zero_mem _)
    have htQ : Q.1.ord (t : E) = 1 := by
      have h1 := ht Q.1 Q.2
      simp only [↓reduceIte] at h1
      rcases h1 with hge | heq
      · have hval : Q.1.valuation ((t : E) - t₀) < Q.1.valuation t₀ := by
          by_cases h0 : (t : E) - t₀ = 0
          · rw [h0, map_zero, Q.1.valuation_eq_exp_neg_ord ht₀0]; exact WithZero.zero_lt_coe _
          · rw [Q.1.valuation_eq_exp_neg_ord h0, Q.1.valuation_eq_exp_neg_ord ht₀0, ht₀]
            exact WithZero.exp_lt_exp.mpr (by omega)
        have ht_eq : (t : E) = ((t : E) - t₀) + t₀ := by ring
        have hvt : Q.1.valuation (t : E) = Q.1.valuation t₀ := by
          rw [ht_eq, valuation_add_eq_right_of_lt' Q.1.valuation hval]
        have ht0 : (t : E) ≠ 0 := Q.1.valuation.ne_zero_iff.mp (by
          rw [hvt]; exact Q.1.valuation.ne_zero_iff.mpr ht₀0)
        rw [Q.1.valuation_eq_exp_neg_ord ht0, Q.1.valuation_eq_exp_neg_ord ht₀0] at hvt
        have := WithZero.exp_injective hvt; omega
      · rw [heq, ht₀]
    let expQ := Q.1.laurentSeriesExpansion hQdeg htQ
    let v : Fin eQ → (D ⧸ IQ) := fun k ↦ Ideal.Quotient.mk IQ (t ^ k.1)
    have hcoord_zero : ∀ d : D, d ∈ IQ ↔ ∀ k : Fin eQ, (expQ (d : E)).coeff k.1 = 0 := by
      intro d
      refine ⟨fun hd k ↦ ?_, fun hall ↦ ?_⟩
      · rcases hd with h0 | hle
        · rw [h0, map_zero, HahnSeries.coeff_zero]
        · rw [← Q.1.laurentCoeff_apply hQdeg htQ (k.1 : ℤ)]
          exact Q.1.laurentCoeff_eq_zero_of_lt_ord hQdeg htQ (by have := k.2; omega)
      · by_cases hd0 : (d : E) = 0
        · exact Or.inl hd0
        · right
          by_contra hlt; push Not at hlt
          have hnn : 0 ≤ Q.1.ord (d : E) :=
            mem_holomorphyRing_iff_forall_ord_nonneg.mp d.2 Q.1 ((hSa Q.1).mp Q.2).1
          have hk_lt : (Q.1.ord (d : E)).toNat < eQ := by omega
          have h0 := hall ⟨(Q.1.ord (d : E)).toNat, hk_lt⟩
          have hcast : (((Q.1.ord (d : E)).toNat : ℕ) : ℤ) = Q.1.ord (d : E) :=
            Int.toNat_of_nonneg hnn
          rw [hcast, ← Q.1.laurentCoeff_apply hQdeg htQ] at h0
          exact Q.1.laurentCoeff_ord_ne_zero hQdeg htQ hd0 h0
    have hexp_tpow : ∀ k : ℕ,
        expQ ((t ^ k : D) : E) = HahnSeries.single (k : ℤ) (1 : K) := fun k ↦ by
      rw [Subalgebra.coe_pow, map_pow, Q.1.laurentSeriesExpansion_uniformizer hQdeg htQ]
      induction k with
      | zero => simp [HahnSeries.single_zero_one]
      | succ k ih => rw [pow_succ, ih, HahnSeries.single_mul_single, mul_one]; congr 1
    have hmk_smul : ∀ (c : K) (k : Fin eQ),
        Ideal.Quotient.mk IQ (algebraMap K D c * t ^ k.1) = c • v k := fun c k ↦ by
      rw [← Algebra.smul_def]
      exact _root_.map_smul (Ideal.Quotient.mkₐ K IQ) c (t ^ k.1)
    have hspan_v : ∀ d : D, Ideal.Quotient.mk IQ d =
        ∑ k : Fin eQ, ((expQ (d : E)).coeff (k.1 : ℤ)) • v k := fun d ↦ by
      have hsub : d - ∑ k : Fin eQ,
          algebraMap K D ((expQ (d : E)).coeff (k.1 : ℤ)) * t ^ k.1 ∈ IQ := by
        rw [hcoord_zero]
        intro j
        rw [Subalgebra.coe_sub, show ((∑ k : Fin eQ,
            algebraMap K D ((expQ (d : E)).coeff (k.1 : ℤ)) * t ^ k.1 : D) : E) =
          ∑ k : Fin eQ, ((algebraMap K D ((expQ (d : E)).coeff (k.1 : ℤ)) * t ^ k.1 : D) : E) from
            map_sum D.val _ _, map_sub, map_sum, HahnSeries.coeff_sub, HahnSeries.coeff_sum]
        have hterm : ∀ k : Fin eQ,
            (expQ ((algebraMap K D ((expQ (d : E)).coeff (k.1 : ℤ)) * t ^ k.1 : D) : E)).coeff
              (j.1 : ℤ) =
              if j = k then (expQ (d : E)).coeff (j.1 : ℤ) else 0 := fun k ↦ by
          rw [Subalgebra.coe_mul, map_mul,
            show ((algebraMap K D ((expQ (d : E)).coeff (k.1 : ℤ)) : D) : E) =
              algebraMap K E ((expQ (d : E)).coeff (k.1 : ℤ)) from rfl,
            AlgHom.commutes, hexp_tpow k.1, TauCeti.LaurentSeries.coeff_algebraMap_mul,
            HahnSeries.coeff_single]
          by_cases hjk : j = k
          · subst hjk; simp
          · have hne : (j.1 : ℤ) ≠ (k.1 : ℤ) := fun h ↦ hjk (Fin.ext (by omega))
            simp [hne, hjk]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq Finset.univ j]
        simp
      have h0 : Ideal.Quotient.mk IQ
          (d - ∑ k : Fin eQ, algebraMap K D ((expQ (d : E)).coeff (k.1 : ℤ)) * t ^ k.1) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr hsub
      rw [map_sub, map_sum, sub_eq_zero] at h0
      rw [h0]
      exact Finset.sum_congr rfl fun k _ ↦ hmk_smul _ k
    have hlindep : LinearIndependent K v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hmem : ∑ k : Fin eQ, algebraMap K D (c k) * t ^ k.1 ∈ IQ := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
        convert hc using 2 with k
        exact hmk_smul (c k) k
      have h0 := (hcoord_zero _).mp hmem j
      rw [show ((∑ k : Fin eQ, algebraMap K D (c k) * t ^ k.1 : D) : E) =
          ∑ k : Fin eQ, ((algebraMap K D (c k) * t ^ k.1 : D) : E) from map_sum D.val _ _,
        map_sum, HahnSeries.coeff_sum] at h0
      have hterm : ∀ k : Fin eQ,
          (expQ ((algebraMap K D (c k) * t ^ k.1 : D) : E)).coeff (j.1 : ℤ) =
            if j = k then c j else 0 := fun k ↦ by
        rw [Subalgebra.coe_mul, map_mul,
          show ((algebraMap K D (c k) : D) : E) = algebraMap K E (c k) from rfl,
          AlgHom.commutes, hexp_tpow k.1, TauCeti.LaurentSeries.coeff_algebraMap_mul,
          HahnSeries.coeff_single]
        by_cases hjk : j = k
        · subst hjk; simp
        · have hne : (j.1 : ℤ) ≠ (k.1 : ℤ) := fun h ↦ hjk (Fin.ext (by omega))
          simp [hne, hjk]
      simp_rw [hterm] at h0
      rw [Finset.sum_ite_eq Finset.univ j] at h0
      simpa using h0
    have hspan : Submodule.span K (Set.range v) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [hspan_v d]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    let bQ : Module.Basis (Fin eQ) K (D ⧸ IQ) := Module.Basis.mk hlindep hspan.ge
    have hrepr_mk : ∀ (d : D) (i : Fin eQ),
        bQ.repr (Ideal.Quotient.mk IQ d) i = (expQ (d : E)).coeff (i.1 : ℤ) := fun d i ↦ by
      have h2 : bQ.repr (Ideal.Quotient.mk IQ d) =
          Finsupp.equivFunOnFinite.symm (fun k : Fin eQ ↦ (expQ (d : E)).coeff (k.1 : ℤ)) := by
        apply bQ.repr.symm.injective
        rw [LinearEquiv.symm_apply_apply, Module.Basis.repr_symm_apply,
          Finsupp.linearCombination_apply,
          Finsupp.sum_fintype _ (fun k a ↦ a • bQ k) (fun _ ↦ zero_smul _ _)]
        simp only [bQ, Module.Basis.coe_mk]
        exact hspan_v d
      rw [h2]; rfl
    refine ⟨bQ, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · rw [LinearMap.toMatrix_apply]
      change bQ.repr (Ideal.Quotient.mk IQ r * bQ j) i = 0
      have hbj : bQ j = Ideal.Quotient.mk IQ (t ^ j.1) := by simp [bQ, v]
      rw [hbj, ← map_mul, hrepr_mk, Subalgebra.coe_mul, map_mul, hexp_tpow j.1, mul_comm,
        HahnSeries.coeff_single_mul, one_mul]
      rw [← Q.1.laurentCoeff_apply hQdeg htQ]
      have hr_nn := mem_holomorphyRing_iff_forall_ord_nonneg.mp r.2 Q.1 ((hSa Q.1).mp Q.2).1
      exact Q.1.laurentCoeff_eq_zero_of_lt_ord hQdeg htQ (by have : i.1 < j.1 := hij; omega)
    · rw [LinearMap.toMatrix_apply]
      change bQ.repr (Ideal.Quotient.mk IQ r * bQ i) i = _
      have hbi : bQ i = Ideal.Quotient.mk IQ (t ^ i.1) := by simp [bQ, v]
      rw [hbi, ← map_mul, hrepr_mk, Subalgebra.coe_mul, map_mul, hexp_tpow i.1, mul_comm,
        HahnSeries.coeff_single_mul, one_mul, sub_self]
      have hrQ : r.1 ∈ Q.1.integers := (mem_holomorphyRing_iff.mp r.2) Q.1 ((hSa Q.1).mp Q.2).1
      have hsub0 : (expQ ((r : E) - algebraMap K E (placeEval hQdeg ⟨r.1, hrQ⟩))).coeff 0 = 0 := by
        by_cases h0 : (r : E) - algebraMap K E (placeEval hQdeg ⟨r.1, hrQ⟩) = 0
        · rw [h0, map_zero, HahnSeries.coeff_zero]
        · have hlt := placeEval_sub_valuation_lt_one hQdeg ⟨r.1, hrQ⟩
          have hpos := (Q.1.valuation_lt_one_iff_ord_pos h0).mp hlt
          rw [← Q.1.laurentCoeff_apply hQdeg htQ 0]
          exact Q.1.laurentCoeff_eq_zero_of_lt_ord hQdeg htQ hpos
      rw [map_sub, AlgHom.commutes, HahnSeries.coeff_sub, sub_eq_zero] at hsub0
      have hc0 : (algebraMap K (LaurentSeries K) (placeEval hQdeg ⟨r.1, hrQ⟩)).coeff 0 =
          placeEval hQdeg ⟨r.1, hrQ⟩ := by
        rw [← mul_one (algebraMap K (LaurentSeries K) _),
          TauCeti.LaurentSeries.coeff_algebraMap_mul, HahnSeries.coeff_one]
        simp only [↓reduceIte, mul_one]
      rwa [hc0] at hsub0

private lemma charpoly_of_pi_triangular {K M : Type*} {ι : Type*} [Field K] [AddCommGroup M]
    [Module K M] [FiniteDimensional K M] [Fintype ι]
    {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module K (N i)]
    (eLin : M ≃ₗ[K] (∀ i, N i)) (f : M →ₗ[K] M) (g : ∀ i, N i →ₗ[K] N i)
    (hfg : ∀ (x : ∀ i, N i) (i : ι), eLin.conj f x i = g i (x i))
    (eQ : ι → ℕ) (bQ : ∀ i, Module.Basis (Fin (eQ i)) K (N i))
    (cQ : ι → K)
    (htri : ∀ i (a b : Fin (eQ i)), a < b → LinearMap.toMatrix (bQ i) (bQ i) (g i) a b = 0)
    (hdiag : ∀ i (a : Fin (eQ i)), LinearMap.toMatrix (bQ i) (bQ i) (g i) a a = cQ i) :
    let _ : Module.Free K M := Module.Free.of_divisionRing K M
    f.charpoly = ∏ i : ι, (Polynomial.X - Polynomial.C (cQ i)) ^ eQ i := by
  classical
  intro _
  let eIdx : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let _ : LinearOrder ι := LinearOrder.lift' eIdx.symm eIdx.symm.injective
  let bPi : Module.Basis (Σ i : ι, Fin (eQ i)) K (∀ i, N i) := Pi.basis bQ
  let fPi : (∀ i, N i) →ₗ[K] (∀ i, N i) := eLin.conj f
  have hM : ∀ p q : Σ i : ι, Fin (eQ i),
      LinearMap.toMatrix bPi bPi fPi p q =
        if h : p.1 = q.1 then LinearMap.toMatrix (bQ q.1) (bQ q.1) (g q.1) (h ▸ p.2) q.2
        else 0 := fun p q ↦ by
    rw [LinearMap.toMatrix_apply, Pi.basis_repr, Pi.basis_apply, hfg]
    by_cases h : p.1 = q.1
    · rcases p with ⟨i₁, a₁⟩; rcases q with ⟨i₂, a₂⟩
      dsimp only at h ⊢; subst h
      simp only [↓reduceDIte, Pi.single_eq_same, LinearMap.toMatrix_apply]
    · simp only [h, ↓reduceDIte, Pi.single_eq_of_ne h, map_zero, Finsupp.zero_apply]
  let toLexFn : (Σ i : ι, Fin (eQ i)) → ι ×ₗ ℕ := fun p ↦ toLex (p.1, p.2.1)
  have htoLex_inj : Function.Injective toLexFn := fun p q h ↦ by
    have h1 : p.1 = q.1 := congrArg Prod.fst (ofLex.injective.eq_iff.mpr (congrArg ofLex h))
    rcases p with ⟨i₁, a₁⟩; rcases q with ⟨i₂, a₂⟩
    dsimp only at h1; subst h1
    have h2 : a₁.1 = a₂.1 := congrArg Prod.snd (ofLex.injective.eq_iff.mpr (congrArg ofLex h))
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h2))
  let _ : LinearOrder (Σ i : ι, Fin (eQ i)) := LinearOrder.lift' toLexFn htoLex_inj
  have _ : FiniteDimensional K (∀ i, N i) := Module.Finite.equiv eLin
  let _ : Module.Free K (∀ i, N i) := Module.Free.of_divisionRing K _
  have hchar : f.charpoly =
      ∏ p : (Σ i : ι, Fin (eQ i)),
        (Polynomial.X - Polynomial.C (LinearMap.toMatrix bPi bPi fPi p p)) := by
    rw [← LinearEquiv.charpoly_conj eLin f, charpoly_eq_toMatrix_charpoly bPi fPi]
    refine charpoly_of_isLowerTriangular _ fun p q hpq ↦ ?_
    rw [hM p q]
    split_ifs with h
    · rcases p with ⟨i₁, a₁⟩; rcases q with ⟨i₂, a₂⟩
      dsimp only at h; subst h
      have hij : a₁ < a₂ := by
        change toLex (i₁, a₁.1) < toLex (i₁, a₂.1) at hpq
        rw [Prod.Lex.lt_iff] at hpq
        rcases hpq with hlt | ⟨_, hlt⟩
        · exact absurd hlt (lt_irrefl _)
        · exact hlt
      exact htri i₁ a₁ a₂ hij
    · rfl
  rw [hchar, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hd : ∀ a : Fin (eQ i), LinearMap.toMatrix bPi bPi fPi ⟨i, a⟩ ⟨i, a⟩ = cQ i := fun a ↦ by
    rw [hM ⟨i, a⟩ ⟨i, a⟩]; simp only [↓reduceDIte]; exact hdiag i a
  simp_rw [hd, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Unified Characteristic Polynomial Formula on Finite-Length Holomorphy Quotients**:
for any proper holomorphy ring `D := holomorphyRing 𝒮` (`Q₀ ∉ 𝒮`) over an algebraically closed
field `K`, any nonzero `a : D` with finite-dimensional `D ⧸ (a)`, and any `r : D`, the
characteristic polynomial of multiplication by `r` on `D ⧸ (a)` is
`∏ Q ∈ S_a.attach, (X - C (placeEval hQ r)) ^ (Q.1.ord a).toNat`. -/
theorem charpoly_mulLeft_holomorphyQuot {K E : Type*} [Field K] [IsAlgClosed K] [Field E]
    [Algebra K E] (hFE : IsFunctionField K E) {𝒮 : Set (Place K E)} {Q₀ : Place K E}
    (hQ₀ : Q₀ ∉ 𝒮) (a : ↥(holomorphyRing 𝒮)) (ha0 : (a : E) ≠ 0)
    [FiniteDimensional K (↥(holomorphyRing 𝒮) ⧸ Ideal.span ({a} : Set ↥(holomorphyRing 𝒮)))]
    (S_a : Finset (Place K E)) (hSa : ∀ Q, Q ∈ S_a ↔ Q ∈ 𝒮 ∧ 0 < Q.ord (a : E))
    (r : ↥(holomorphyRing 𝒮)) :
    let D := holomorphyRing 𝒮
    let I : Ideal D := Ideal.span ({a} : Set D)
    let _ : Module.Free K (D ⧸ I) := Module.Free.of_divisionRing K (D ⧸ I)
    let mulR : (D ⧸ I) →ₗ[K] (D ⧸ I) :=
      { toFun := fun x ↦ Ideal.Quotient.mk I r * x
        map_add' := fun x y ↦ mul_add _ x y
        map_smul' := fun c x ↦ by rw [mul_smul_comm]; rfl }
    mulR.charpoly =
      ∏ Q ∈ S_a.attach,
        (Polynomial.X - Polynomial.C (placeEval
          (Q.1.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE)
          ⟨r.1, (mem_holomorphyRing_iff.mp r.2) Q.1 ((hSa Q.1).mp Q.2).1⟩)) ^
            (Q.1.ord (a : E)).toNat := by
  classical
  intro D I _ mulR
  let I_fam : S_a → Ideal D := fun Q ↦ holomorphyLocalIdeal a ((hSa Q.1).mp Q.2).1
  have hI_eq : I = ⨅ Q : S_a, I_fam Q := by
    refine le_antisymm ?_ ?_
    · rw [le_iInf_iff]
      intro Q
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Or.inr le_rfl
    · intro d hd
      rw [Ideal.mem_iInf] at hd
      rw [Ideal.mem_span_singleton]
      have hdiv : (d : E) / (a : E) ∈ D := by
        rw [mem_holomorphyRing_iff_forall_ord_nonneg]
        intro P hP
        by_cases hd0 : (d : E) = 0
        · rw [hd0, zero_div, Place.ord_zero]
        rw [P.ord_div hd0 ha0]
        by_cases hPa : P ∈ S_a
        · have hmem := hd ⟨P, hPa⟩
          rcases hmem with h0 | hle
          · exact absurd h0 hd0
          · dsimp only at hle; omega
        · have ha_le : P.ord (a : E) ≤ 0 := by
            by_contra hpos; push Not at hpos
            exact hPa ((hSa P).mpr ⟨hP, hpos⟩)
          have ha_ge := mem_holomorphyRing_iff_forall_ord_nonneg.mp a.2 P hP
          have hd_ge := mem_holomorphyRing_iff_forall_ord_nonneg.mp d.2 P hP
          omega
      exact ⟨⟨_, hdiv⟩, Subtype.ext (by change (d : E) = (a : E) * ((d : E) / (a : E)); field_simp)⟩
  have hcop : Pairwise (Function.onFun IsCoprime I_fam) := by
    intro Q₁ Q₂ hne
    have hQne : Q₁.1 ≠ Q₂.1 := fun h ↦ hne (Subtype.ext h)
    obtain ⟨u, hu⟩ := exists_holomorphyRing_approx hFE hQ₀ a ha0 S_a hSa
      (fun P ↦ if P = Q₁.1 then 0 else (1 : E))
      (fun P _ ↦ by
        split_ifs
        · exact zero_mem _
        · exact one_mem _)
    have hu1 : u ∈ I_fam Q₁ := by
      have h := hu Q₁.1 Q₁.2
      simp only [↓reduceIte, sub_zero] at h
      exact h.symm
    have hu2 : (1 - u) ∈ I_fam Q₂ := by
      have h := hu Q₂.1 Q₂.2
      simp only [hQne.symm, ↓reduceIte] at h
      rcases h with hge | heq
      · right
        have hneg : ((1 - u : D) : E) = -((u : E) - 1) := by simp
        rw [hneg, Q₂.1.ord_neg]; exact hge
      · left; simp [heq]
    change IsCoprime (I_fam Q₁) (I_fam Q₂)
    rw [Ideal.isCoprime_iff_exists]
    exact ⟨u, hu1, 1 - u, hu2, add_sub_cancel _ _⟩
  let eRing : (D ⧸ I) ≃+* (∀ Q : S_a, D ⧸ I_fam Q) :=
    (Ideal.quotEquivOfEq hI_eq).trans (Ideal.quotientInfRingEquivPiQuotient I_fam hcop)
  let eLin : (D ⧸ I) ≃ₗ[K] (∀ Q : S_a, D ⧸ I_fam Q) :=
    { eRing with
      map_smul' := fun c x ↦ by
        obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective x
        ext Q
        exact _root_.map_smul (Ideal.Quotient.mkₐ K (I_fam Q)) c d }
  let g_fam : ∀ Q : S_a, (D ⧸ I_fam Q) →ₗ[K] (D ⧸ I_fam Q) := fun Q ↦
    { toFun := fun x ↦ Ideal.Quotient.mk (I_fam Q) r * x
      map_add' := fun x y ↦ mul_add _ x y
      map_smul' := fun c x ↦ by rw [mul_smul_comm]; rfl }
  have hfg : ∀ (x : ∀ Q : S_a, D ⧸ I_fam Q) (Q : S_a), eLin.conj mulR x Q = g_fam Q (x Q) := by
    intro x Q
    obtain ⟨y, rfl⟩ := eLin.surjective x
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    change eLin (mulR (eLin.symm (eLin (Ideal.Quotient.mk I d)))) Q = _
    rw [eLin.symm_apply_apply]
    change Ideal.Quotient.mk (I_fam Q) (r * d) = _
    rw [map_mul]; rfl
  choose bQ hbQ_tri hbQ_diag using fun Q : S_a ↦
    exists_triangular_basis_holomorphyLocalQuot hFE hQ₀ a ha0 S_a hSa r Q
  have hres := charpoly_of_pi_triangular eLin mulR g_fam hfg
    (fun Q ↦ (Q.1.ord (a : E)).toNat) bQ
    (fun Q ↦ placeEval (Q.1.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE)
      ⟨r.1, (mem_holomorphyRing_iff.mp r.2) Q.1 ((hSa Q.1).mp Q.2).1⟩)
    hbQ_tri hbQ_diag
  rw [← Finset.univ_eq_attach]
  exact hres

end HolomorphyCharpoly


section CompositePlaceValuation

/-- Composite valuation subring `R_Q = {z ∈ Q.integers | placeEval hQ z ∈ V}` of `E` attached to
a degree-one place `Q : Place K E` and a valuation subring `V : ValuationSubring K`. -/
@[expose]
noncomputable def placeCompositeValSubring {K E : Type*} [Field K] [Field E] [Algebra K E]
    (V : ValuationSubring K) {Q : Place K E} (hQ : Q.degree = 1) : ValuationSubring E where
  carrier := {z : E | ∃ hz : z ∈ Q.integers, placeEval hQ ⟨z, hz⟩ ∈ V}
  mul_mem' {a b} ha hb := by
    obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb
    refine ⟨mul_mem ha1 hb1, ?_⟩
    have : (⟨a * b, mul_mem ha1 hb1⟩ : Q.integers) = ⟨a, ha1⟩ * ⟨b, hb1⟩ := rfl
    rw [this, map_mul]; exact mul_mem ha2 hb2
  one_mem' := ⟨one_mem _, by
    rw [show (⟨1, one_mem _⟩ : Q.integers) = 1 from rfl, map_one]; exact one_mem _⟩
  add_mem' {a b} ha hb := by
    obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb
    refine ⟨add_mem ha1 hb1, ?_⟩
    have : (⟨a + b, add_mem ha1 hb1⟩ : Q.integers) = ⟨a, ha1⟩ + ⟨b, hb1⟩ := rfl
    rw [this, map_add]; exact add_mem ha2 hb2
  zero_mem' := ⟨zero_mem _, by
    rw [show (⟨0, zero_mem _⟩ : Q.integers) = 0 from rfl, map_zero]; exact zero_mem _⟩
  neg_mem' {a} ha := by
    obtain ⟨ha1, ha2⟩ := ha
    refine ⟨neg_mem ha1, ?_⟩
    have : (⟨-a, neg_mem ha1⟩ : Q.integers) = -⟨a, ha1⟩ := rfl
    rw [this, map_neg]; exact neg_mem ha2
  mem_or_inv_mem' z := by
    by_cases hz : z ∈ Q.integers
    · by_cases hv : placeEval hQ ⟨z, hz⟩ ∈ V
      · exact Or.inl ⟨hz, hv⟩
      · have hne : placeEval hQ ⟨z, hz⟩ ≠ 0 := fun h0 ↦ hv (h0.symm ▸ V.zero_mem)
        have hval1 : Q.valuation z = 1 :=
          le_antisymm ((Place.mem_integers_iff Q).mp hz)
            (le_of_not_gt fun hlt ↦ hne ((placeEval_eq_zero_iff hQ ⟨z, hz⟩).mpr hlt))
        have hz0 : z ≠ 0 := Q.valuation.ne_zero_iff.mp (by rw [hval1]; exact one_ne_zero)
        have hinv : z⁻¹ ∈ Q.integers := by rw [Place.mem_integers_iff, map_inv₀, hval1, inv_one]
        have hev_inv : placeEval hQ ⟨z⁻¹, hinv⟩ = (placeEval hQ ⟨z, hz⟩)⁻¹ := by
          apply mul_left_cancel₀ hne
          rw [mul_inv_cancel₀ hne, ← map_mul]
          have : (⟨z, hz⟩ : Q.integers) * ⟨z⁻¹, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hz0)
          rw [this, map_one]
        right
        exact ⟨hinv, hev_inv ▸ (V.mem_or_inv_mem (placeEval hQ ⟨z, hz⟩)).resolve_left hv⟩
    · have hinv : z⁻¹ ∈ Q.integers := (Q.integers.mem_or_inv_mem z).resolve_left hz
      have hval_lt : Q.valuation z⁻¹ < 1 := by
        refine lt_of_le_of_ne ((Place.mem_integers_iff Q).mp hinv) fun h1 ↦ hz ?_
        rw [Place.mem_integers_iff]
        have h2 := congrArg Inv.inv h1
        rw [← map_inv₀, inv_inv, inv_one] at h2
        exact h2.le
      right
      exact ⟨hinv, ((placeEval_eq_zero_iff hQ ⟨z⁻¹, hinv⟩).mpr hval_lt).symm ▸ V.zero_mem⟩

end CompositePlaceValuation

end PaperLib.GaloisRepresentation.ModularNewform.TateTubeSpecialization
