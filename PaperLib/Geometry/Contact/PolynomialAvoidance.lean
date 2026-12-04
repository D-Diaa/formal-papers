/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.Basic
import PaperLib.Analysis.Polynomial.Markov
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Quantitative Multivariate Polynomial Avoidance

This module establishes dimension-counting polynomial annihilators and quantitative
$\ell^\infty$-avoidance bounds for polynomial maps $\mathbb{R}^m \to \mathbb{R}^n$ ($m < n$)
and maps uniformly approximated by them, using linear-algebraic dimension counting on
`MvPolynomial.restrictTotalDegree`, the affine A. A. Markov derivative inequality
(`Polynomial.abs_eval_derivative_le_two_mul_sq_div_sub_mul`), and the one-variable mean value
theorem:

1. **Dimension-counting annihilator (`PaperLib.Contact.exists_nonzero_mvPolynomial_annihilator`)**:
   over any field $K$, for any polynomial map $p \colon K^m \to K^n$ ($m < n$) whose coordinate
   polynomials have total degree at most $d$, there exists a nonzero polynomial
   $Q \in K[Y_0, \dots, Y_{n-1}]$ of total degree at most $(m + 2) \max(d, 1)^m$ satisfying
   $Q \circ p = 0$.
2. **Quantitative avoidance from an annihilator
   (`PaperLib.Contact.exists_avoidance_point_of_annihilator`,
   `PaperLib.Contact.exists_avoidance_point_of_annihilator_approx`)**: given any nonzero annihilator
   $Q \in \mathbb{R}[Y_0, \dots, Y_{n-1}]$ of total degree at most $D$ with $Q \circ p = 0$ and any
   $\delta > 0$, there exists $v \in [-\delta/2, \delta/2]^n$ whose $\ell^\infty$-distance from
   $p(\mathbb{R}^m)$ is at least $\delta / (2 n (D + 2 n)^2)$, with a stability corollary for maps
   $G \colon S \to \mathbb{R}^n$ ($S \subseteq \mathbb{R}^m$) approximated by $p$ within
   $\varepsilon$ in each coordinate.
3. **Combined polynomial avoidance (`PaperLib.Contact.exists_avoidance_point_of_mvPolynomial`,
   `PaperLib.Contact.exists_avoidance_point_of_poly_approx`)**: combining the annihilator degree
   bound $D = (m + 2) \max(d, 1)^m$ with the quantitative avoidance estimate.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.Contact.exists_nonzero_mvPolynomial_annihilator`
- `PaperLib.Contact.exists_avoidance_point_of_annihilator`
- `PaperLib.Contact.exists_avoidance_point_of_mvPolynomial`
- `PaperLib.Contact.exists_avoidance_point_of_annihilator_approx`
- `PaperLib.Contact.exists_avoidance_point_of_poly_approx`

## References

* S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*, Journal of Differential
  Geometry **44** (1996), no. 4, 666–705, Section 3. DOI: `10.4310/jdg/1214459407`.
* S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*, Journal of Differential Geometry
  **53** (1999), no. 2, 205–236. DOI: `10.4310/jdg/1214425535`.
* P. Borwein and T. Erdélyi, *Polynomials and Polynomial Inequalities*, Springer, New York, 1995,
  Chapter 5 (A. A. Markov's inequality). DOI: `10.1007/978-1-4612-0793-1`.
-/

public section

noncomputable section

open Finset Function Module MvPolynomial Polynomial Real Set

namespace PaperLib.Contact

/-! ### 1. Binomial Dimension Inequality and Polynomial Annihilator -/

private lemma descFactorial_add_self (A m : ℕ) :
    (A + m).descFactorial m = ∏ j ∈ Finset.range m, (A + j + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_eq_prod_range, Finset.prod_range_succ']
    have hsub : ∏ i ∈ Finset.range k, (A + (k + 1) - (i + 1)) = (A + k).descFactorial k := by
      rw [Nat.descFactorial_eq_prod_range]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      omega
    rw [hsub, ih, Finset.prod_range_succ, Nat.sub_zero,
      show A + (k + 1) = A + k + 1 by omega]

private lemma choose_add_mono_right (D : ℕ) {a b : ℕ} (hab : a ≤ b) :
    (D + a).choose a ≤ (D + b).choose b := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction r with
  | zero => simp
  | succ k ih =>
    refine ih.trans ?_
    have hstep : (D + (a + (k + 1))).choose (a + (k + 1)) =
        (D + (a + k)).choose (a + k) + (D + (a + k)).choose (a + k + 1) := by
      rw [show D + (a + (k + 1)) = (D + (a + k)) + 1 by omega,
        show a + (k + 1) = (a + k) + 1 by omega, Nat.choose_succ_succ]
    omega

private lemma choose_mul_add_lt_choose_add {m n d : ℕ} (hmn : m < n) :
    (d * ((m + 2) * (max d 1) ^ m) + m).choose m <
      ((m + 2) * (max d 1) ^ m + n).choose n := by
  let d' : ℕ := max d 1
  let D : ℕ := (m + 2) * d' ^ m
  have hd1 : 1 ≤ d' := le_max_right d 1
  have hdd' : d ≤ d' := le_max_left d 1
  have hle_left : (d * D + m).choose m ≤ (d' * D + m).choose m :=
    Nat.choose_le_choose m (by gcongr)
  have hlt_mid : (d' * D + m).choose m < (D + (m + 1)).choose (m + 1) := by
    have hfac_pos : 0 < (m + 1).factorial := Nat.factorial_pos (m + 1)
    suffices hmul :
        (m + 1).factorial * (d' * D + m).choose m <
          (m + 1).factorial * (D + (m + 1)).choose (m + 1) from
      Nat.lt_of_mul_lt_mul_left hmul
    have hLHS :
        (m + 1).factorial * (d' * D + m).choose m =
          (m + 1) * ∏ j ∈ Finset.range m, (d' * D + j + 1) := by
      rw [Nat.factorial_succ, mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose,
        descFactorial_add_self]
    have hRHS :
        (m + 1).factorial * (D + (m + 1)).choose (m + 1) =
          (D + m + 1) * ∏ j ∈ Finset.range m, (D + j + 1) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose, descFactorial_add_self,
        Finset.prod_range_succ, mul_comm]
    have hprod_le :
        ∏ j ∈ Finset.range m, (d' * D + j + 1) ≤
          d' ^ m * ∏ j ∈ Finset.range m, (D + j + 1) := by
      calc
        ∏ j ∈ Finset.range m, (d' * D + j + 1)
            ≤ ∏ j ∈ Finset.range m, (d' * (D + j + 1)) := by
          refine Finset.prod_le_prod fun j _ ↦ ?_
          have hj : j + 1 ≤ d' * (j + 1) := Nat.le_mul_of_pos_left (j + 1) hd1
          nlinarith
        _ = d' ^ m * ∏ j ∈ Finset.range m, (D + j + 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hprod_pos : 0 < ∏ j ∈ Finset.range m, (D + j + 1) :=
      Finset.prod_pos fun _ _ ↦ Nat.succ_pos _
    have hpow_pos : 0 < d' ^ m := Nat.pow_pos hd1
    have hcoeff_lt : (m + 1) * d' ^ m < D + m + 1 := by
      dsimp only [D]
      nlinarith
    rw [hLHS, hRHS]
    calc
      (m + 1) * ∏ j ∈ Finset.range m, (d' * D + j + 1)
          ≤ (m + 1) * (d' ^ m * ∏ j ∈ Finset.range m, (D + j + 1)) :=
        Nat.mul_le_mul_left (m + 1) hprod_le
      _ = ((m + 1) * d' ^ m) * ∏ j ∈ Finset.range m, (D + j + 1) := by ring
      _ < (D + m + 1) * ∏ j ∈ Finset.range m, (D + j + 1) :=
        Nat.mul_lt_mul_of_pos_right hcoeff_lt hprod_pos
  exact (hle_left.trans_lt hlt_mid).trans_le (choose_add_mono_right D hmn)

private lemma totalDegree_finset_sum_le {σ ι K : Type*} [CommSemiring K] (s : Finset ι)
    (f : ι → MvPolynomial σ K) {B : ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ B) :
    (∑ i ∈ s, f i).totalDegree ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (hf i (Finset.mem_insert_self i t))
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

private lemma totalDegree_finset_prod_le {σ ι K : Type*} [CommSemiring K] (s : Finset ι)
    (f : ι → MvPolynomial σ K) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private lemma totalDegree_pow_le {σ K : Type*} [CommSemiring K]
    (f : MvPolynomial σ K) (k : ℕ) :
    (f ^ k).totalDegree ≤ k * f.totalDegree := by
  induction k with
  | zero => simp
  | succ r ih =>
    rw [pow_succ]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    nlinarith

private lemma totalDegree_aeval_le {K : Type*} [CommSemiring K] {m n d D : ℕ}
    (p : Fin n → MvPolynomial (Fin m) K) (hp : ∀ i : Fin n, (p i).totalDegree ≤ d)
    {Q : MvPolynomial (Fin n) K} (hQ : Q.totalDegree ≤ D) :
    (MvPolynomial.aeval p Q).totalDegree ≤ d * D := by
  conv_lhs => rw [MvPolynomial.as_sum Q, map_sum]
  refine totalDegree_finset_sum_le Q.support _ fun e he ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
  simp only [MvPolynomial.aeval_C, map_pow, MvPolynomial.aeval_X]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hC : ((algebraMap K (MvPolynomial (Fin m) K)) (Q.coeff e)).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  rw [hC, zero_add]
  refine (totalDegree_finset_prod_le e.support _).trans ?_
  calc
    ∑ i ∈ e.support, (p i ^ e i).totalDegree
        ≤ ∑ i ∈ e.support, e i * d := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact (totalDegree_pow_le (p i) (e i)).trans (Nat.mul_le_mul_left (e i) (hp i))
    _ = (∑ i ∈ e.support, e i) * d := by rw [Finset.sum_mul]
    _ = e.sum (fun _ n ↦ n) * d := by rfl
    _ ≤ D * d := Nat.mul_le_mul_right d ((MvPolynomial.le_totalDegree he).trans hQ)
    _ = d * D := mul_comm D d

/-- **Dimension-counting polynomial annihilator**: over any field `K`, for any polynomial map
`p : Fin n → MvPolynomial (Fin m) K` with `m < n` and each coordinate of total degree at most `d`,
there exists a nonzero polynomial `Q : MvPolynomial (Fin n) K` of total degree at most
`(m + 2) * (max d 1) ^ m` such that `MvPolynomial.aeval p Q = 0`. -/
theorem exists_nonzero_mvPolynomial_annihilator
    {K : Type*} [Field K] {m n d : ℕ} (hmn : m < n)
    (p : Fin n → MvPolynomial (Fin m) K)
    (hp : ∀ i : Fin n, (p i).totalDegree ≤ d) :
    ∃ Q : MvPolynomial (Fin n) K,
      Q ≠ 0 ∧ Q.totalDegree ≤ (m + 2) * (max d 1) ^ m ∧ MvPolynomial.aeval p Q = 0 := by
  let D : ℕ := (m + 2) * (max d 1) ^ m
  let M : ℕ := d * D
  let V := MvPolynomial.restrictTotalDegree (Fin n) K D
  let W := MvPolynomial.restrictTotalDegree (Fin m) K M
  have hFinV : Module.Finite K V :=
    Module.Finite.of_basis (MvPolynomial.basisRestrictTotalDegree (Fin n) K D)
  have hFinW : Module.Finite K W :=
    Module.Finite.of_basis (MvPolynomial.basisRestrictTotalDegree (Fin m) K M)
  let L : V →ₗ[K] W :=
    ((MvPolynomial.aeval p).toLinearMap.comp V.subtype).codRestrict W fun Q ↦ by
      rw [MvPolynomial.mem_restrictTotalDegree]
      exact totalDegree_aeval_le p hp ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp Q.property)
  have hfin : Module.finrank K W < Module.finrank K V := by
    rw [TauCeti.finrank_restrictTotalDegree, TauCeti.finrank_restrictTotalDegree,
      Fintype.card_fin, Fintype.card_fin]
    exact choose_mul_add_lt_choose_add hmn
  have hker_ne_bot : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hle : Module.finrank K V ≤ Module.finrank K W := by
      have h1 := LinearMap.finrank_range_add_finrank_ker L
      rw [hbot, finrank_bot, add_zero] at h1
      rw [← h1]
      exact Submodule.finrank_le (LinearMap.range L)
    omega
  obtain ⟨Q, hQ_mem, hQ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  refine ⟨Q.val, fun h0 ↦ hQ_ne (Subtype.ext h0),
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mp Q.property, ?_⟩
  have hL0 : L Q = 0 := LinearMap.mem_ker.mp hQ_mem
  exact congrArg Subtype.val hL0

/-! ### 2. Quantitative Avoidance from Polynomial Annihilators -/

private lemma eval_finSuccEquiv (m : ℕ) (t : ℝ) (y' : Fin m → ℝ)
    (Q : MvPolynomial (Fin (m + 1)) ℝ) :
    MvPolynomial.eval (Fin.cons t y') Q =
      ((MvPolynomial.finSuccEquiv ℝ m Q).map (MvPolynomial.eval y')).eval t := by
  induction Q using MvPolynomial.induction_on with
  | C r =>
    have hcomm : MvPolynomial.finSuccEquiv ℝ m (MvPolynomial.C r) =
        Polynomial.C (MvPolynomial.C r) :=
      (MvPolynomial.finSuccEquiv ℝ m).commutes r
    rw [hcomm]
    simp
  | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X p i ih =>
    refine Fin.cases ?_ ?_ i
    · simp [ih, MvPolynomial.finSuccEquiv_X_zero]
    · intro j; simp [ih, MvPolynomial.finSuccEquiv_X_succ]

private lemma exists_eval_ne_zero_on_box {n : ℕ} {Q : MvPolynomial (Fin n) ℝ} (hQ : Q ≠ 0)
    {a : ℝ} (ha : 0 < a) :
    ∃ y : Fin n → ℝ, (∀ i, y i ∈ Set.Icc (-a) a) ∧ MvPolynomial.eval y Q ≠ 0 := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, fun i ↦ i.elim0, ?_⟩
    intro h0
    apply hQ
    ext e
    have he : e = 0 := by ext i; exact i.elim0
    subst he
    have heval : MvPolynomial.eval Fin.elim0 Q = Q.coeff 0 := by
      rw [MvPolynomial.eval_eq']
      by_cases hmem : (0 : Fin 0 →₀ ℕ) ∈ Q.support
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro b _ hb; exact (hb (by ext i; exact i.elim0)).elim
        · intro h; exact (h hmem).elim
      · rw [Finset.sum_eq_zero]
        · exact (MvPolynomial.notMem_support_iff.mp hmem).symm
        · intro b hb; exact (hmem (by convert hb; ext i; exact i.elim0)).elim
    rw [← heval, h0]
    simp
  | succ m ih =>
    let e := MvPolynomial.finSuccEquiv ℝ m
    let P : Polynomial (MvPolynomial (Fin m) ℝ) := e Q
    have hP_ne : P ≠ 0 := by
      intro h0
      exact hQ (e.injective (by simp [P, h0]))
    let k := P.natDegree
    have hcoeff_ne : P.coeff k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    obtain ⟨y', hy', hval⟩ := ih hcoeff_ne
    let q : ℝ[X] := P.map (MvPolynomial.eval y')
    have hq_ne : q ≠ 0 := by
      intro hq0
      have hc := congrArg (fun f : ℝ[X] ↦ f.coeff k) hq0
      simp only [q, Polynomial.coeff_map, Polynomial.coeff_zero] at hc
      exact hval hc
    have hinf : (Set.Icc (-a) a).Infinite := Set.Icc_infinite (by linarith)
    have hfin : (q.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
    obtain ⟨t, ht_mem, ht_not_root⟩ := (hinf.sdiff hfin).nonempty
    have hqt_ne : q.eval t ≠ 0 := by
      intro h0
      apply ht_not_root
      simp [Polynomial.mem_roots hq_ne, h0]
    refine ⟨Fin.cons t y', ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact ht_mem
      · intro j; exact hy' j
    · rw [eval_finSuccEquiv]
      exact hqt_ne

private def mvPolySlice {n : ℕ} (R : MvPolynomial (Fin n) ℝ) (y : Fin n → ℝ) (j : Fin n) : ℝ[X] :=
  MvPolynomial.aeval (fun i : Fin n ↦ if i = j then Polynomial.X else Polynomial.C (y i)) R

private lemma eval_mvPolySlice {n : ℕ} (R : MvPolynomial (Fin n) ℝ) (y : Fin n → ℝ)
    (j : Fin n) (t : ℝ) :
    (mvPolySlice R y j).eval t = MvPolynomial.eval (Function.update y j t) R := by
  induction R using MvPolynomial.induction_on with
  | C r => simp [mvPolySlice]
  | add p₁ p₂ h₁ h₂ =>
    simp only [mvPolySlice, map_add, Polynomial.eval_add] at h₁ h₂ ⊢
    rw [h₁, h₂]
  | mul_X p i ih =>
    simp only [mvPolySlice, map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul,
      MvPolynomial.eval_X] at ih ⊢
    rw [ih]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]

private lemma natDegree_mvPolySlice_le {n : ℕ} (R : MvPolynomial (Fin n) ℝ)
    (y : Fin n → ℝ) (j : Fin n) :
    (mvPolySlice R y j).natDegree ≤ R.totalDegree := by
  have hterm : ∀ d ∈ R.support,
      (MvPolynomial.aeval
        (fun i : Fin n ↦ if i = j then Polynomial.X else Polynomial.C (y i))
        (MvPolynomial.monomial d (R.coeff d))).natDegree ≤ R.totalDegree := by
    intro d hd
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
    simp only [MvPolynomial.aeval_C, Polynomial.algebraMap_eq, map_pow, MvPolynomial.aeval_X]
    have hprod_deg :
        (∏ i ∈ d.support,
          (if i = j then (Polynomial.X : ℝ[X]) else Polynomial.C (y i)) ^ d i).natDegree ≤
        d.sum (fun _ k ↦ k) := by
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      rw [Finsupp.sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hij : i = j
      · simp [hij]
      · simp [hij]
    calc
      (Polynomial.C (R.coeff d) *
          ∏ i ∈ d.support,
            (if i = j then (Polynomial.X : ℝ[X]) else Polynomial.C (y i)) ^ d i).natDegree
          ≤ (Polynomial.C (R.coeff d)).natDegree +
            (∏ i ∈ d.support,
              (if i = j then (Polynomial.X : ℝ[X]) else Polynomial.C (y i)) ^ d i).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ 0 + d.sum (fun _ k ↦ k) := by
        simp only [Polynomial.natDegree_C, zero_add]
        exact hprod_deg
      _ = d.sum (fun _ k ↦ k) := zero_add _
      _ ≤ R.totalDegree := MvPolynomial.le_totalDegree hd
  conv_lhs => rw [mvPolySlice, MvPolynomial.as_sum R, map_sum]
  suffices h : ∀ s : Finset (Fin n →₀ ℕ),
      (∀ d ∈ s,
        (MvPolynomial.aeval
          (fun i : Fin n ↦ if i = j then Polynomial.X else Polynomial.C (y i))
          (MvPolynomial.monomial d (R.coeff d))).natDegree ≤ R.totalDegree) →
      (∑ d ∈ s, MvPolynomial.aeval
        (fun i : Fin n ↦ if i = j then Polynomial.X else Polynomial.C (y i))
        (MvPolynomial.monomial d (R.coeff d))).natDegree ≤ R.totalDegree from
    h R.support hterm
  intro s hs
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert d t hd ih =>
    rw [Finset.sum_insert hd]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (hs d (Finset.mem_insert_self d t))
        (ih fun e he ↦ hs e (Finset.mem_insert_of_mem he)))

private lemma hasDerivAt_poly_eval (q : ℝ[X]) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ q.eval x) (q.derivative.eval u) u := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    have heq : (fun x : ℝ ↦ (p₁ + p₂).eval x) = fun x ↦ p₁.eval x + p₂.eval x :=
      funext fun x ↦ Polynomial.eval_add
    rw [heq, Polynomial.derivative_add, Polynomial.eval_add]
    exact h₁.add h₂
  | monomial n c =>
    have h1 : HasDerivAt (fun x : ℝ ↦ c * x ^ n) (c * ((n : ℝ) * u ^ (n - 1))) u :=
      (hasDerivAt_pow n u).const_mul c
    have h2 : (fun x : ℝ ↦ (Polynomial.monomial n c).eval x) = fun x : ℝ ↦ c * x ^ n :=
      funext fun x ↦ Polynomial.eval_monomial
    rw [h2, Polynomial.derivative_monomial, Polynomial.eval_monomial]
    convert h1 using 1
    ring

private lemma continuous_mvPolynomial_eval {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    Continuous fun y : Fin n → ℝ ↦ MvPolynomial.eval y P := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using continuous_const
  | add P₁ P₂ h₁ h₂ =>
    have heq : (fun y : Fin n → ℝ ↦ MvPolynomial.eval y (P₁ + P₂)) =
        fun y ↦ MvPolynomial.eval y P₁ + MvPolynomial.eval y P₂ :=
      funext fun y ↦ map_add _ _ _
    rw [heq]
    exact h₁.add h₂
  | mul_X P₁ j h₁ =>
    have heq : (fun y : Fin n → ℝ ↦ MvPolynomial.eval y (P₁ * MvPolynomial.X j)) =
        fun y ↦ MvPolynomial.eval y P₁ * y j :=
      funext fun y ↦ by simp
    rw [heq]
    exact h₁.mul (continuous_apply j)

private lemma abs_sub_le_mul_linf_of_update_bound {n : ℕ} [Nonempty (Fin n)] {a L : ℝ}
    (hL : 0 ≤ L) (f : (Fin n → ℝ) → ℝ)
    (hstep : ∀ (z : Fin n → ℝ) (j : Fin n) (s t : ℝ),
      (∀ i, z i ∈ Set.Icc (-a) a) → s ∈ Set.Icc (-a) a → t ∈ Set.Icc (-a) a →
      |f (Function.update z j s) - f (Function.update z j t)| ≤ L * |s - t|)
    {y w : Fin n → ℝ} (hy : ∀ i, y i ∈ Set.Icc (-a) a) (hw : ∀ i, w i ∈ Set.Icc (-a) a) :
    |f y - f w| ≤
      (n : ℝ) * L * (Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦ |y j - w j|) := by
  classical
  let Dsup : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦ |y j - w j|
  let upd : ℕ → Fin n → ℝ := fun k i ↦ if i.val < k then w i else y i
  have hupd_mem : ∀ k i, upd k i ∈ Set.Icc (-a) a := fun k i ↦ by
    dsimp only [upd]
    split_ifs
    · exact hw i
    · exact hy i
  have hupd0 : upd 0 = y := by
    ext i
    simp [upd]
  have hupdn : upd n = w := by
    ext i
    simp [upd, i.isLt]
  have hprefix : ∀ k ≤ n, |f (upd 0) - f (upd k)| ≤ (k : ℝ) * (L * Dsup) := by
    intro k hk
    induction k with
    | zero => simp
    | succ r ih =>
      have hr : r < n := Nat.lt_of_succ_le hk
      let j : Fin n := ⟨r, hr⟩
      have hj0 : upd r = Function.update (upd r) j (y j) := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [upd, j]
        · simp [Function.update_of_ne hij]
      have hj1 : upd (r + 1) = Function.update (upd r) j (w j) := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [upd, j]
        · have hne : i.val ≠ r := fun h ↦ hij (Fin.ext h)
          have hiff : i.val < r + 1 ↔ i.val < r := by omega
          simp [Function.update_of_ne hij, upd, hiff]
      have hsingle : |f (upd r) - f (upd (r + 1))| ≤ L * Dsup := by
        calc
          |f (upd r) - f (upd (r + 1))|
              = |f (Function.update (upd r) j (y j)) - f (Function.update (upd r) j (w j))| := by
            rw [← hj0, ← hj1]
          _ ≤ L * |y j - w j| := hstep (upd r) j (y j) (w j) (hupd_mem r) (hy j) (hw j)
          _ ≤ L * Dsup := mul_le_mul_of_nonneg_left
            (Finset.le_sup' (f := fun i : Fin n ↦ |y i - w i|) (Finset.mem_univ j)) hL
      calc
        |f (upd 0) - f (upd (r + 1))|
            ≤ |f (upd 0) - f (upd r)| + |f (upd r) - f (upd (r + 1))| :=
          abs_sub_le (f (upd 0)) (f (upd r)) (f (upd (r + 1)))
        _ ≤ (r : ℝ) * (L * Dsup) + L * Dsup := add_le_add (ih hr.le) hsingle
        _ = ((r + 1 : ℕ) : ℝ) * (L * Dsup) := by push_cast; ring
  simpa [hupd0, hupdn, mul_assoc] using hprefix n le_rfl

/-- **Quantitative avoidance from a polynomial annihilator**: given a polynomial map
`p : Fin n → MvPolynomial (Fin m) ℝ` (`1 ≤ n`), a nonzero annihilator
`Q : MvPolynomial (Fin n) ℝ` of total degree at most `D` satisfying `MvPolynomial.aeval p Q = 0`,
and any `δ > 0`, there exists a point `v ∈ [-δ/2, δ/2]ⁿ` whose `ℓ^∞`-distance from the image
`p(ℝᵐ)` is at least `δ / (2 * n * (D + 2 * n)^2)`. -/
theorem exists_avoidance_point_of_annihilator
    {m n D : ℕ} (hn : 1 ≤ n) (p : Fin n → MvPolynomial (Fin m) ℝ)
    {Q : MvPolynomial (Fin n) ℝ} (hQ_ne : Q ≠ 0) (hQ_deg : Q.totalDegree ≤ D)
    (hQ_ann : MvPolynomial.aeval p Q = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : Fin n → ℝ,
      (∀ j : Fin n, |v j| ≤ δ / 2) ∧
      ∀ x : Fin m → ℝ,
        ∃ j : Fin n, δ / (2 * (n : ℝ) * ((D + 2 * n : ℕ) : ℝ) ^ 2) ≤
          |v j - MvPolynomial.eval x (p j)| := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let a : ℝ := δ / 2
  have ha : 0 < a := half_pos hδ
  let B : MvPolynomial (Fin n) ℝ :=
    ∏ j : Fin n, (MvPolynomial.C (a ^ 2) - MvPolynomial.X j ^ 2)
  have hB_ne : B ≠ 0 := by
    intro h0
    have hval := congrArg (MvPolynomial.eval (0 : Fin n → ℝ)) h0
    simp only [B, map_prod, map_sub, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X,
      Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_zero] at hval
    exact (pow_ne_zero n (pow_ne_zero 2 ha.ne')) hval
  let R : MvPolynomial (Fin n) ℝ := B * Q
  have hR_ne : R ≠ 0 := mul_ne_zero hB_ne hQ_ne
  have hB_deg : B.totalDegree ≤ 2 * n := by
    have hfac : ∀ j : Fin n,
        (MvPolynomial.C (a ^ 2) - MvPolynomial.X j ^ 2).totalDegree ≤ 2 := fun j ↦ by
      refine le_trans (MvPolynomial.totalDegree_sub _ _) ?_
      have hC : (MvPolynomial.C (a ^ 2) : MvPolynomial (Fin n) ℝ).totalDegree = 0 :=
        MvPolynomial.totalDegree_C _
      have hX : (MvPolynomial.X j ^ 2 : MvPolynomial (Fin n) ℝ).totalDegree ≤ 2 := by
        simp [MvPolynomial.totalDegree_X_pow]
      exact max_le (by omega) hX
    refine (totalDegree_finset_prod_le Finset.univ
      (fun j : Fin n ↦ MvPolynomial.C (a ^ 2) - MvPolynomial.X j ^ 2)).trans ?_
    exact (Finset.sum_le_sum fun j _ ↦ hfac j).trans_eq (by simp [mul_comm])
  have hR_deg : R.totalDegree ≤ D + 2 * n := by
    calc
      R.totalDegree ≤ B.totalDegree + Q.totalDegree := MvPolynomial.totalDegree_mul B Q
      _ ≤ 2 * n + D := Nat.add_le_add hB_deg hQ_deg
      _ = D + 2 * n := by omega
  let box : Set (Fin n → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-a) a
  have hbox_comp : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hbox_ne : box.Nonempty := ⟨0, fun _ _ ↦ ⟨by simp; linarith, by simp; linarith⟩⟩
  have hR_cont : Continuous fun y : Fin n → ℝ ↦ |MvPolynomial.eval y R| :=
    (continuous_mvPolynomial_eval R).abs
  obtain ⟨v, hv_box, hv_max⟩ := hbox_comp.exists_isMaxOn hbox_ne hR_cont.continuousOn
  let M : ℝ := |MvPolynomial.eval v R|
  have hM_pos : 0 < M := by
    obtain ⟨y₀, hy₀_box, hy₀_ne⟩ := exists_eval_ne_zero_on_box hR_ne ha
    have hmem : y₀ ∈ box := fun i _ ↦ hy₀_box i
    exact lt_of_lt_of_le (abs_pos.mpr hy₀_ne) (hv_max hmem)
  have hR_bdd : ∀ y ∈ box, |MvPolynomial.eval y R| ≤ M := fun y hy ↦ hv_max hy
  let L : ℝ := 2 * ((D + 2 * n : ℕ) : ℝ) ^ 2 / δ * M
  have hL_nonneg : 0 ≤ L := by positivity
  have hL_step : ∀ (y : Fin n → ℝ) (j : Fin n) (s t : ℝ),
      (∀ i, y i ∈ Set.Icc (-a) a) → s ∈ Set.Icc (-a) a → t ∈ Set.Icc (-a) a →
      |MvPolynomial.eval (Function.update y j s) R -
        MvPolynomial.eval (Function.update y j t) R| ≤ L * |s - t| := by
    intro y j s t hy hs ht
    let q : ℝ[X] := mvPolySlice R y j
    have hq_deg : q.natDegree ≤ D + 2 * n :=
      (natDegree_mvPolySlice_le R y j).trans hR_deg
    have hq_coeff : ∀ k > D + 2 * n, q.coeff k = 0 := fun k hk ↦
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq_deg hk)
    have hq_bdd : ∀ u ∈ Set.Icc (-a) a, |q.eval u| ≤ M := by
      intro u hu
      rw [eval_mvPolySlice]
      refine hR_bdd _ fun i _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simpa using hu
      · simpa [hij] using hy i
    have hq_der : ∀ u ∈ Set.Icc (-a) a, |q.derivative.eval u| ≤ L := by
      intro u hu
      have hmk := Polynomial.abs_eval_derivative_le_two_mul_sq_div_sub_mul hq_coeff
        (by linarith : -a < a) hq_bdd hu
      have ha_sub : a - (-a) = δ := by simp only [a]; ring
      rwa [ha_sub] at hmk
    rw [← eval_mvPolySlice, ← eval_mvPolySlice]
    change |q.eval s - q.eval t| ≤ L * |s - t|
    let Lnn : NNReal := ⟨L, hL_nonneg⟩
    have hlip : LipschitzOnWith Lnn (fun u : ℝ ↦ q.eval u) (Set.Icc (-a) a) :=
      Convex.lipschitzOnWith_of_nnNorm_deriv_le
        (fun u _ ↦ (hasDerivAt_poly_eval q u).differentiableAt)
        (fun u hu ↦ by
          rw [(hasDerivAt_poly_eval q u).deriv]
          exact_mod_cast hq_der u hu)
        (convex_Icc (-a) a)
    have hdist := hlip.dist_le_mul s hs t ht
    rw [Real.dist_eq, Real.dist_eq] at hdist
    exact hdist
  have hR_lip : ∀ y w : Fin n → ℝ, y ∈ box → w ∈ box →
      |MvPolynomial.eval y R - MvPolynomial.eval w R| ≤
        (n : ℝ) * L *
          (Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦ |y j - w j|) := by
    intro y w hy hw
    exact abs_sub_le_mul_linf_of_update_bound hL_nonneg (fun z ↦ MvPolynomial.eval z R)
      hL_step (fun i ↦ hy i (Set.mem_univ i)) (fun i ↦ hw i (Set.mem_univ i))
  have hR_bdry : ∀ y : Fin n → ℝ, (∃ j : Fin n, |y j| = a) → MvPolynomial.eval y R = 0 := by
    rintro y ⟨j, hj⟩
    have hBj : MvPolynomial.eval y (MvPolynomial.C (a ^ 2) - MvPolynomial.X j ^ 2) = 0 := by
      simp only [map_sub, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X]
      rw [← sq_abs (y j), hj, sub_self]
    have hB0 : MvPolynomial.eval y B = 0 := by
      simp only [B, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) hBj
    simp [R, hB0]
  have hdist_box : ∀ w ∈ box, MvPolynomial.eval w R = 0 →
      δ / (2 * (n : ℝ) * ((D + 2 * n : ℕ) : ℝ) ^ 2) ≤
        Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦ |v j - w j| := by
    intro w hw hRw
    have h1 := hR_lip v w hv_box hw
    rw [hRw, sub_zero] at h1
    change M ≤ (n : ℝ) * L *
      (Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦ |v j - w j|) at h1
    have hnL : (n : ℝ) * L = 2 * (n : ℝ) * ((D + 2 * n : ℕ) : ℝ) ^ 2 / δ * M := by
      simp only [L]
      ring
    rw [hnL] at h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hdeg_pos : (0 : ℝ) < ((D + 2 * n : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < D + 2 * n by omega)
    have hpos_den : 0 < 2 * (n : ℝ) * ((D + 2 * n : ℕ) : ℝ) ^ 2 := by positivity
    rw [div_le_iff₀ hpos_den]
    have h2 : M * δ ≤ 2 * (n : ℝ) * ((D + 2 * n : ℕ) : ℝ) ^ 2 * M *
        (Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦ |v j - w j|) := by
      have hmul := mul_le_mul_of_nonneg_right h1 hδ.le
      have heq : 2 * (n : ℝ) * ((D + 2 * n : ℕ) : ℝ) ^ 2 / δ * M *
          (Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦ |v j - w j|) * δ =
          2 * (n : ℝ) * ((D + 2 * n : ℕ) : ℝ) ^ 2 * M *
          (Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦ |v j - w j|) := by
        field_simp [hδ.ne']
      linarith
    have h3 : M * δ ≤ M * ((Finset.univ.sup' Finset.univ_nonempty
        fun j : Fin n ↦ |v j - w j|) * (2 * (n : ℝ) * ((D + 2 * n : ℕ) : ℝ) ^ 2)) := by
      linarith
    exact le_of_mul_le_mul_left h3 hM_pos
  refine ⟨v, fun j ↦ abs_le.mpr (hv_box j (Set.mem_univ j)), fun x ↦ ?_⟩
  let w : Fin n → ℝ := fun j ↦ MvPolynomial.eval x (p j)
  have hRw : MvPolynomial.eval w R = 0 := by
    have hQw : MvPolynomial.eval w Q = 0 := by
      have h1 : ∀ P : MvPolynomial (Fin n) ℝ,
          MvPolynomial.eval x (MvPolynomial.aeval p P) = MvPolynomial.eval w P := by
        intro P
        induction P using MvPolynomial.induction_on with
        | C c => simp
        | add P₁ P₂ h₁ h₂ => simp [h₁, h₂]
        | mul_X P₁ j h₁ => simp [w, h₁]
      rw [← h1 Q, hQ_ann, map_zero]
    simp [R, hQw]
  have hsup : δ / (2 * (n : ℝ) * ((D + 2 * n : ℕ) : ℝ) ^ 2) ≤
      Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦ |v j - w j| := by
    by_cases hw_box : w ∈ box
    · exact hdist_box w hw_box hRw
    · let f_seg : ℝ → Fin n → ℝ := fun t j ↦ (1 - t) * v j + t * w j
      let S_t : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ f_seg ⁻¹' box
      have hS_closed : IsClosed S_t := by
        refine isClosed_Icc.inter ?_
        have hcont : Continuous f_seg := continuous_pi fun j ↦
          ((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const)
        exact hbox_comp.isClosed.preimage hcont
      have hS_comp : IsCompact S_t :=
        isCompact_Icc.of_isClosed_subset hS_closed fun _ ht ↦ ht.left
      have hS_ne : S_t.Nonempty := ⟨0, ⟨⟨le_refl 0, zero_le_one⟩, by simpa [f_seg] using hv_box⟩⟩
      obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := hS_comp.exists_isMaxOn hS_ne continuous_id.continuousOn
      have ht₀_lt1 : t₀ < 1 := by
        refine lt_of_le_of_ne ht₀_mem.left.right fun h1 ↦ ?_
        have : f_seg 1 ∈ box := h1 ▸ ht₀_mem.right
        apply hw_box
        simpa [f_seg] using this
      have hbdry : ∃ j : Fin n, |f_seg t₀ j| = a := by
        by_contra hno
        push Not at hno
        have hall : ∀ j : Fin n, |f_seg t₀ j| < a := fun j ↦
          lt_of_le_of_ne (abs_le.mpr (ht₀_mem.right j (Set.mem_univ j))) (hno j)
        have hcont_j : ∀ j : Fin n, Continuous fun t : ℝ ↦ |f_seg t j| := fun j ↦
          (((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const)).abs
        have hopen : IsOpen {t : ℝ | ∀ j : Fin n, |f_seg t j| < a} := by
          rw [show {t : ℝ | ∀ j : Fin n, |f_seg t j| < a} =
              ⋂ j : Fin n, {t : ℝ | |f_seg t j| < a} by ext t; simp]
          exact isOpen_iInter_of_finite fun j ↦ isOpen_lt (hcont_j j) continuous_const
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen t₀ hall
        let t₁ : ℝ := min 1 (t₀ + ε / 2)
        have ht₁_gt : t₀ < t₁ := lt_min ht₀_lt1 (by linarith)
        have ht₁_in : t₁ ∈ Metric.ball t₀ ε := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
          have : t₁ ≤ t₀ + ε / 2 := min_le_right _ _
          linarith
        have ht₁_S : t₁ ∈ S_t :=
          ⟨⟨le_trans ht₀_mem.left.left ht₁_gt.le, min_le_left _ _⟩,
            fun j _ ↦ abs_le.mp (le_of_lt (hball ht₁_in j))⟩
        exact not_lt_of_ge (ht₀_max ht₁_S) ht₁_gt
      let w' : Fin n → ℝ := f_seg t₀
      have hw'_box : w' ∈ box := ht₀_mem.right
      have hRw' : MvPolynomial.eval w' R = 0 := hR_bdry w' hbdry
      have h1 := hdist_box w' hw'_box hRw'
      refine h1.trans ?_
      rw [Finset.sup'_le_iff]
      intro j _
      have hsub : |v j - w' j| = t₀ * |v j - w j| := by
        have h : v j - w' j = t₀ * (v j - w j) := by simp [w', f_seg]; ring
        rw [h, abs_mul, abs_of_nonneg ht₀_mem.left.left]
      rw [hsub]
      calc
        t₀ * |v j - w j| ≤ 1 * |v j - w j| :=
          mul_le_mul_of_nonneg_right ht₀_mem.left.right (abs_nonneg _)
        _ = |v j - w j| := one_mul _
        _ ≤ Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ |v i - w i| :=
          Finset.le_sup' (f := fun i : Fin n ↦ |v i - w i|) (Finset.mem_univ j)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : Fin n ↦ |v j - w j|)
  exact ⟨j, by rwa [← hj]⟩

/-- **Quantitative polynomial avoidance**: for any polynomial map
`p : Fin n → MvPolynomial (Fin m) ℝ` (`m < n`) of coordinate total degree at most `d` and any
`δ > 0`, there exists a point `v ∈ [-δ/2, δ/2]ⁿ` whose `ℓ^∞`-distance from the entire image
`p(ℝᵐ)` is at least `δ / (2 * n * ((m + 2) * (max d 1)^m + 2 * n)^2)`. -/
theorem exists_avoidance_point_of_mvPolynomial
    {m n d : ℕ} (hmn : m < n) (p : Fin n → MvPolynomial (Fin m) ℝ)
    (hp : ∀ i : Fin n, (p i).totalDegree ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : Fin n → ℝ,
      (∀ j : Fin n, |v j| ≤ δ / 2) ∧
      ∀ x : Fin m → ℝ,
        ∃ j : Fin n,
          δ / (2 * (n : ℝ) * (((m + 2) * (max d 1) ^ m + 2 * n : ℕ) : ℝ) ^ 2) ≤
            |v j - MvPolynomial.eval x (p j)| := by
  obtain ⟨Q, hQ_ne, hQ_deg, hQ_ann⟩ := exists_nonzero_mvPolynomial_annihilator hmn p hp
  exact exists_avoidance_point_of_annihilator (by omega) p hQ_ne hQ_deg hQ_ann hδ

/-- **Stability under uniform approximation (annihilator form)**: if `G : (Fin m → ℝ) → (Fin n → ℝ)`
is approximated on `S : Set (Fin m → ℝ)` within `ε` in each coordinate by a polynomial map `p`
admitting a nonzero annihilator `Q` of total degree at most `D`, and
`2 * ε ≤ δ / (2 * n * (D + 2 * n)^2)`, then there exists `v ∈ [-δ/2, δ/2]ⁿ` such that every
`x ∈ S` satisfies `δ / (4 * n * (D + 2 * n)^2) ≤ |v j - G x j|` for some coordinate `j`. -/
theorem exists_avoidance_point_of_annihilator_approx
    {m n D : ℕ} (hn : 1 ≤ n) {G : (Fin m → ℝ) → (Fin n → ℝ)} {S : Set (Fin m → ℝ)}
    (p : Fin n → MvPolynomial (Fin m) ℝ)
    {Q : MvPolynomial (Fin n) ℝ} (hQ_ne : Q ≠ 0) (hQ_deg : Q.totalDegree ≤ D)
    (hQ_ann : MvPolynomial.aeval p Q = 0) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 2 * ε ≤ δ / (2 * (n : ℝ) * ((D + 2 * n : ℕ) : ℝ) ^ 2))
    (happrox : ∀ x ∈ S, ∀ j : Fin n, |G x j - MvPolynomial.eval x (p j)| ≤ ε) :
    ∃ v : Fin n → ℝ,
      (∀ j : Fin n, |v j| ≤ δ / 2) ∧
      ∀ x ∈ S,
        ∃ j : Fin n, δ / (4 * (n : ℝ) * ((D + 2 * n : ℕ) : ℝ) ^ 2) ≤ |v j - G x j| := by
  obtain ⟨v, hv_le, hv_avoid⟩ :=
    exists_avoidance_point_of_annihilator hn p hQ_ne hQ_deg hQ_ann hδ
  refine ⟨v, hv_le, fun x hx ↦ ?_⟩
  obtain ⟨j, hj⟩ := hv_avoid x
  have hax := happrox x hx j
  have hhalf :
      δ / (4 * (n : ℝ) * ((D + 2 * n : ℕ) : ℝ) ^ 2) ≤
        δ / (2 * (n : ℝ) * ((D + 2 * n : ℕ) : ℝ) ^ 2) - ε := by
    have heq :
        δ / (2 * (n : ℝ) * ((D + 2 * n : ℕ) : ℝ) ^ 2) =
          2 * (δ / (4 * (n : ℝ) * ((D + 2 * n : ℕ) : ℝ) ^ 2)) := by
      ring
    linarith
  have htri : |v j - MvPolynomial.eval x (p j)| - ε ≤ |v j - G x j| := by
    have hsub := abs_sub_le (v j) (G x j) (MvPolynomial.eval x (p j))
    linarith
  exact ⟨j, le_trans hhalf (le_trans (by linarith) htri)⟩

/-- **Quantitative avoidance for polynomial-approximated maps**: if
`G : (Fin m → ℝ) → (Fin n → ℝ)` (`m < n`) is approximated on `S : Set (Fin m → ℝ)` within `ε`
in each coordinate by a degree-`d` polynomial map `p` with
`2 * ε ≤ δ / (2 * n * ((m + 2) * (max d 1)^m + 2 * n)^2)`, then there exists
`v ∈ [-δ/2, δ/2]ⁿ` such that every `x ∈ S` satisfies
`δ / (4 * n * ((m + 2) * (max d 1)^m + 2 * n)^2) ≤ |v j - G x j|` for some `j`. -/
theorem exists_avoidance_point_of_poly_approx
    {m n : ℕ} (hmn : m < n) {G : (Fin m → ℝ) → (Fin n → ℝ)} {S : Set (Fin m → ℝ)}
    {d : ℕ} (p : Fin n → MvPolynomial (Fin m) ℝ)
    (hp : ∀ i : Fin n, (p i).totalDegree ≤ d) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 2 * ε ≤ δ / (2 * (n : ℝ) * (((m + 2) * (max d 1) ^ m + 2 * n : ℕ) : ℝ) ^ 2))
    (happrox : ∀ x ∈ S, ∀ j : Fin n, |G x j - MvPolynomial.eval x (p j)| ≤ ε) :
    ∃ v : Fin n → ℝ,
      (∀ j : Fin n, |v j| ≤ δ / 2) ∧
      ∀ x ∈ S,
        ∃ j : Fin n,
          δ / (4 * (n : ℝ) * (((m + 2) * (max d 1) ^ m + 2 * n : ℕ) : ℝ) ^ 2) ≤
            |v j - G x j| := by
  obtain ⟨Q, hQ_ne, hQ_deg, hQ_ann⟩ := exists_nonzero_mvPolynomial_annihilator hmn p hp
  exact exists_avoidance_point_of_annihilator_approx (by omega) p hQ_ne hQ_deg hQ_ann hδ hε happrox

/-! ### 3. Non-Vacuity Witness -/

example :
    ∃ v : Fin 2 → ℝ,
      (∀ j : Fin 2, |v j| ≤ (1 : ℝ) / 2) ∧
      ∀ x : Fin 1 → ℝ,
        ∃ j : Fin 2, (1 : ℝ) / (2 * (2 : ℝ) * (((1 + 2) * (max 1 1) ^ 1 + 2 * 2 : ℕ) : ℝ) ^ 2) ≤
          |v j - MvPolynomial.eval x (![MvPolynomial.X 0, MvPolynomial.X 0] j)| := by
  refine exists_avoidance_point_of_mvPolynomial (m := 1) (n := 2) (d := 1) (by decide)
    ![MvPolynomial.X 0, MvPolynomial.X 0] (fun i ↦ ?_) one_pos
  fin_cases i <;> simp [MvPolynomial.totalDegree_X]

end PaperLib.Contact
