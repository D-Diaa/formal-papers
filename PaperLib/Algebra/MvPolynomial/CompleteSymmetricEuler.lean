module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete

/-!
# Complete Homogeneous Symmetric Evaluations, Wronski--Newton Identities, and Euler Expansions

This module develops elementary, complete homogeneous, and power-sum symmetric evaluations on
arbitrary rank-$n$ tuples $\alpha : \mathrm{Fin}\,n \to R$, establishes the Wronski--Euler formal
power-series inversion, Toeplitz determinantal recovery formulas, and Newton power-sum recurrences,
and identifies prime-power Dirichlet coefficients of unramified $\mathrm{GL}_n$ local Euler factors
with complete homogeneous and single-row Schur evaluations.

## Main definitions

- `PaperLib.Algebra.SymmetricFunctions.elemSymmEval`,
  `PaperLib.Algebra.SymmetricFunctions.completeHomogEval`,
  `PaperLib.Algebra.SymmetricFunctions.completeHomogRec`,
  `PaperLib.Algebra.SymmetricFunctions.powerSumEval`,
  `PaperLib.Algebra.SymmetricFunctions.eulerReciprocalSeries`,
  `PaperLib.Algebra.SymmetricFunctions.completeHomogSeries`:
  tuple symmetric evaluations, variable-peeling recurrences, and formal generating series.
- `PaperLib.Algebra.SymmetricFunctions.UnramifiedSatakeParameter`,
  `PaperLib.Algebra.SymmetricFunctions.UnramifiedSatakeParameter.localEulerSeries`,
  `PaperLib.Algebra.SymmetricFunctions.UnramifiedSatakeParameter.primePowerCoeff`,
  `PaperLib.Algebra.SymmetricFunctions.UnramifiedSatakeParameter.contragredient`,
  `PaperLib.Algebra.SymmetricFunctions.UnramifiedSatakeParameter.rankinSelbergTensor`:
  unramified $\mathrm{GL}_n$ Satake parameters, local Euler series, and tensor products.

## Main results

- `PaperLib.Algebra.SymmetricFunctions.eulerReciprocalSeries_mul_completeHomogSeries`,
  `PaperLib.Algebra.SymmetricFunctions.det_elemToCompleteToeplitz`,
  `PaperLib.Algebra.SymmetricFunctions.det_completeToElemToeplitz`,
  `PaperLib.Algebra.SymmetricFunctions.newton_mul_elemSymmEval`,
  `PaperLib.Algebra.SymmetricFunctions.newton_mul_completeHomogEval`,
  `PaperLib.Algebra.SymmetricFunctions.eulerReciprocalSeries_eq_iff_forall_completeHomogEval_le`:
  Euler inversion, Toeplitz recovery, Newton recurrences, and bounded-degree determination.
- `PaperLib.Algebra.SymmetricFunctions.UnramifiedSatakeParameter.shimura_rankinSelberg_fin_two`:
  single-row Schur identification, Cauchy--Shimura series, and degree-truncation sharpness.

## References

- Ian G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, DOI `10.1093/oso/9780198534891.001.0001`.
- Richard P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  DOI `10.1017/cbo9780511609589`.
- Daniel Bump, *Automorphic Forms and Representations*, Cambridge University Press, 1997,
  DOI `10.1017/cbo9780511609572`.
-/

public section

namespace PaperLib.Algebra.SymmetricFunctions

universe u v

/-! ### 1. Elementary, Complete Homogeneous, and Power-Sum Tuple Evaluations -/

section SemiringEvaluations

variable {R : Type u} [CommSemiring R] {S : Type v} [CommSemiring S]

/-- Degree-`r` elementary symmetric evaluation $e_r(\alpha_0, \dots, \alpha_{n-1})$ of $\alpha$. -/
def elemSymmEval {n : ℕ} (r : ℕ) (α : Fin n → R) : R :=
  ∑ s ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)), ∏ i ∈ s, α i

/-- Definitional unfolding of `elemSymmEval`. -/
theorem elemSymmEval_def {n : ℕ} (r : ℕ) (α : Fin n → R) :
    elemSymmEval r α =
      ∑ s ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)), ∏ i ∈ s, α i := by
  unfold elemSymmEval; rfl

/-- Degree-`k` complete homogeneous symmetric evaluation $h_k(\alpha)$ over weak compositions. -/
def completeHomogEval {n : ℕ} (k : ℕ) (α : Fin n → R) : R :=
  ∑ m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k, ∏ i : Fin n, α i ^ m i

/-- Definitional unfolding of `completeHomogEval`. -/
theorem completeHomogEval_def {n : ℕ} (k : ℕ) (α : Fin n → R) :
    completeHomogEval k α =
      ∑ m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k, ∏ i : Fin n, α i ^ m i := by
  unfold completeHomogEval; rfl

/-- Inductive variable-peeling definition of the complete homogeneous symmetric evaluation. -/
def completeHomogRec : {n : ℕ} → ℕ → (Fin n → R) → R
  | _, 0, _ => 1
  | 0, _ + 1, _ => 0
  | _ + 1, k + 1, α => completeHomogRec (k + 1) (Fin.tail α) + α 0 * completeHomogRec k α

/-- Degree-`r` Newton power-sum evaluation $p_r(\alpha) = \sum_i \alpha_i^r$. -/
def powerSumEval {n : ℕ} (r : ℕ) (α : Fin n → R) : R := ∑ i : Fin n, α i ^ r

/-- Definitional unfolding of `powerSumEval`. -/
theorem powerSumEval_def {n : ℕ} (r : ℕ) (α : Fin n → R) :
    powerSumEval r α = ∑ i : Fin n, α i ^ r := by
  unfold powerSumEval; rfl

/-- Integer-indexed elementary symmetric evaluation $e_m(\alpha)$, vanishing for $m < 0$. -/
@[expose] def elemSymmEvalInt {n : ℕ} (m : ℤ) (α : Fin n → R) : R :=
  match m with | Int.ofNat k => elemSymmEval k α | Int.negSucc _ => 0

/-- Integer-indexed complete homogeneous evaluation $h_m(\alpha)$, vanishing for $m < 0$. -/
@[expose] def completeHomogEvalInt {n : ℕ} (m : ℤ) (α : Fin n → R) : R :=
  match m with | Int.ofNat k => completeHomogEval k α | Int.negSucc _ => 0

/-- `elemSymmEval` agrees with evaluating `MvPolynomial.esymm` at `α`. -/
theorem elemSymmEval_eq_eval_esymm {n : ℕ} (r : ℕ) (α : Fin n → R) :
    elemSymmEval r α = MvPolynomial.eval α (MvPolynomial.esymm (Fin n) R r) := by
  rw [elemSymmEval, MvPolynomial.esymm, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ (MvPolynomial.eval_X i).symm

/-- `elemSymmEval` agrees with `Multiset.esymm` on the multiset of tuple entries. -/
theorem elemSymmEval_eq_multiset_esymm {n : ℕ} (r : ℕ) (α : Fin n → R) :
    elemSymmEval r α = ((Finset.univ : Finset (Fin n)).val.map α).esymm r := by
  rw [elemSymmEval_eq_eval_esymm, ← MvPolynomial.aeval_eq_eval]
  simp [MvPolynomial.aeval_esymm_eq_multiset_esymm]

/-- `completeHomogEval` agrees with evaluating `MvPolynomial.hsymm` at `α`. -/
theorem completeHomogEval_eq_eval_hsymm {n : ℕ} (k : ℕ) (α : Fin n → R) :
    completeHomogEval k α = MvPolynomial.eval α (MvPolynomial.hsymm (Fin n) R k) := by
  rw [completeHomogEval, TauCeti.hsymm_eq_sum_piAntidiag (σ := Fin n) R k, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, MvPolynomial.eval_X]

/-- `completeHomogEval` equals the sum over unordered `k`-multisets `Sym (Fin n) k`. -/
theorem completeHomogEval_eq_sum_sym {n : ℕ} (k : ℕ) (α : Fin n → R) :
    completeHomogEval k α = ∑ s : Sym (Fin n) k, ((s : Multiset (Fin n)).map α).prod :=
  (completeHomogEval_eq_eval_hsymm k α).trans (TauCeti.eval_hsymm α k)

/-- `powerSumEval` agrees with evaluating `MvPolynomial.psum` at `α`. -/
theorem powerSumEval_eq_eval_psum {n : ℕ} (r : ℕ) (α : Fin n → R) :
    powerSumEval r α = MvPolynomial.eval α (MvPolynomial.psum (Fin n) R r) := by
  rw [powerSumEval, MvPolynomial.psum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_pow, MvPolynomial.eval_X]

/-- On natural numbers `(k : ℤ)`, `elemSymmEvalInt` reduces to `elemSymmEval k`. -/
@[scoped simp]
theorem elemSymmEvalInt_natCast {n : ℕ} (k : ℕ) (α : Fin n → R) :
    elemSymmEvalInt (k : ℤ) α = elemSymmEval k α := rfl

/-- On negative integers `m < 0`, `elemSymmEvalInt m α` vanishes. -/
theorem elemSymmEvalInt_of_neg {n : ℕ} {m : ℤ} (hm : m < 0) (α : Fin n → R) :
    elemSymmEvalInt m α = 0 := by
  cases m with
  | ofNat k => exact absurd hm (Int.not_lt.mpr (Int.natCast_nonneg k))
  | negSucc _ => rfl

/-- On natural numbers `(k : ℤ)`, `completeHomogEvalInt` reduces to `completeHomogEval k`. -/
@[scoped simp]
theorem completeHomogEvalInt_natCast {n : ℕ} (k : ℕ) (α : Fin n → R) :
    completeHomogEvalInt (k : ℤ) α = completeHomogEval k α := rfl

/-- On negative integers `m < 0`, `completeHomogEvalInt m α` vanishes. -/
theorem completeHomogEvalInt_of_neg {n : ℕ} {m : ℤ} (hm : m < 0) (α : Fin n → R) :
    completeHomogEvalInt m α = 0 := by
  cases m with
  | ofNat k => exact absurd hm (Int.not_lt.mpr (Int.natCast_nonneg k))
  | negSucc _ => rfl

private lemma completeHomogEvalInt_eq_eval_hsymmInt {n : ℕ} (m : ℤ) (α : Fin n → R) :
    completeHomogEvalInt m α = MvPolynomial.eval α (TauCeti.hsymmInt (Fin n) R m) := by
  cases m with
  | ofNat k =>
    change completeHomogEval k α = MvPolynomial.eval α (TauCeti.hsymmInt (Fin n) R (k : ℤ))
    rw [TauCeti.hsymmInt_natCast, completeHomogEval_eq_eval_hsymm]
  | negSucc d =>
    have hneg : Int.negSucc d < 0 := Int.negSucc_lt_zero d
    rw [completeHomogEvalInt_of_neg hneg, TauCeti.hsymmInt_of_neg hneg, map_zero]

/-- Base value $e_0(\alpha) = 1$. -/
@[scoped simp]
theorem elemSymmEval_zero {n : ℕ} (α : Fin n → R) : elemSymmEval 0 α = 1 := by
  rw [elemSymmEval_eq_eval_esymm, MvPolynomial.esymm_zero, map_one]

/-- Degree-one elementary symmetric evaluation $e_1(\alpha) = \sum_i \alpha_i$. -/
theorem elemSymmEval_one {n : ℕ} (α : Fin n → R) : elemSymmEval 1 α = ∑ i : Fin n, α i := by
  rw [elemSymmEval_eq_eval_esymm, MvPolynomial.esymm_one, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ MvPolynomial.eval_X i

/-- Top-degree elementary symmetric evaluation $e_n(\alpha) = \prod_i \alpha_i$. -/
theorem elemSymmEval_top {n : ℕ} (α : Fin n → R) : elemSymmEval n α = ∏ i : Fin n, α i := by
  have hp : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
    simpa [Finset.card_fin] using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [elemSymmEval, hp, Finset.sum_singleton]

/-- Vanishing of elementary symmetric evaluations above rank: $e_r(\alpha) = 0$ when $n < r$. -/
theorem elemSymmEval_eq_zero_of_lt {n r : ℕ} (hr : n < r) (α : Fin n → R) :
    elemSymmEval r α = 0 := by
  have hlt : (Finset.univ : Finset (Fin n)).card < r := by simpa [Finset.card_fin] using hr
  rw [elemSymmEval, Finset.powersetCard_eq_empty.mpr hlt, Finset.sum_empty]

/-- Base value $h_0(\alpha) = 1$. -/
@[scoped simp]
theorem completeHomogEval_zero {n : ℕ} (α : Fin n → R) : completeHomogEval 0 α = 1 := by
  rw [completeHomogEval_eq_eval_hsymm, MvPolynomial.hsymm_zero, map_one]

/-- Degree-one complete homogeneous evaluation $h_1(\alpha) = \sum_i \alpha_i$. -/
theorem completeHomogEval_one {n : ℕ} (α : Fin n → R) :
    completeHomogEval 1 α = ∑ i : Fin n, α i := by
  rw [completeHomogEval_eq_eval_hsymm, MvPolynomial.hsymm_one, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ MvPolynomial.eval_X i

/-- On the empty rank-$0$ tuple, $h_k(\emptyset) = \delta_{k, 0}$. -/
theorem completeHomogEval_fin_zero (k : ℕ) (α : Fin 0 → R) :
    completeHomogEval k α = if k = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [completeHomogEval_zero]
  · rw [ite_eq_right hk.ne', completeHomogEval]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hsum : ∑ i : Fin 0, m i = k := (Finset.mem_piAntidiag.mp hm).1
    rw [Fin.sum_univ_zero] at hsum
    exact False.elim (hk.ne' hsum.symm)

/-- In rank $1$, $h_k(\alpha_0) = \alpha_0^k$. -/
theorem completeHomogEval_fin_one (k : ℕ) (α : Fin 1 → R) : completeHomogEval k α = α 0 ^ k := by
  rw [completeHomogEval]
  have hmem : (fun _ : Fin 1 ↦ k) ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 1)) k :=
    Finset.mem_piAntidiag.mpr ⟨by simp, fun _ _ ↦ Finset.mem_univ _⟩
  rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ k)]
  · simp
  · intro m hm hne
    refine False.elim (hne (funext fun i ↦ ?_))
    fin_cases i
    simpa using (Finset.mem_piAntidiag.mp hm).1
  · exact fun hnot ↦ False.elim (hnot hmem)

/-- In rank $2$, $h_k(\alpha_0, \alpha_1) = \sum_{j=0}^k \alpha_0^j \alpha_1^{k-j}$. -/
theorem completeHomogEval_fin_two (k : ℕ) (α : Fin 2 → R) :
    completeHomogEval k α = ∑ j ∈ Finset.range (k + 1), α 0 ^ j * α 1 ^ (k - j) :=
  (completeHomogEval_eq_eval_hsymm k α).trans (TauCeti.eval_hsymm_fin_two α k)

/-- Degree-zero power sum $p_0(\alpha) = n$. -/
theorem powerSumEval_zero {n : ℕ} (α : Fin n → R) : powerSumEval 0 α = (n : R) := by
  simp [powerSumEval]

/-- Degree-one power sum $p_1(\alpha) = \sum_i \alpha_i$. -/
theorem powerSumEval_one {n : ℕ} (α : Fin n → R) : powerSumEval 1 α = ∑ i : Fin n, α i := by
  simp [powerSumEval]

omit [CommSemiring R] in
private lemma map_univ_fin_cons {n : ℕ} (a : R) (α : Fin n → R) :
    (Finset.univ : Finset (Fin (n + 1))).val.map (Fin.cons a α) =
      a ::ₘ (Finset.univ : Finset (Fin n)).val.map α := by
  rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, Fin.cons_zero]
  congr 1
  rw [Finset.map_val, Multiset.map_map]
  rfl

omit [CommSemiring R] in
private lemma map_univ_fin_snoc {n : ℕ} (α : Fin n → R) (a : R) :
    (Finset.univ : Finset (Fin (n + 1))).val.map (Fin.snoc α a) =
      a ::ₘ (Finset.univ : Finset (Fin n)).val.map α := by
  rw [Fin.univ_castSuccEmb, Finset.cons_val, Multiset.map_cons, Fin.snoc_last]
  congr 1
  rw [Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ ↦ by simp

/-- Pascal recurrence $e_{r+1}(a, \alpha) = e_{r+1}(\alpha) + a e_r(\alpha)$. -/
theorem elemSymmEval_cons_succ {n : ℕ} (r : ℕ) (a : R) (α : Fin n → R) :
    elemSymmEval (r + 1) (Fin.cons a α) = elemSymmEval (r + 1) α + a * elemSymmEval r α := by
  rw [elemSymmEval_eq_multiset_esymm, map_univ_fin_cons, Multiset.esymm_cons,
    ← elemSymmEval_eq_multiset_esymm, ← elemSymmEval_eq_multiset_esymm]

/-- Pascal recurrence $e_{r+1}(\alpha, a) = e_{r+1}(\alpha) + a e_r(\alpha)$. -/
theorem elemSymmEval_snoc_succ {n : ℕ} (r : ℕ) (α : Fin n → R) (a : R) :
    elemSymmEval (r + 1) (Fin.snoc α a) = elemSymmEval (r + 1) α + a * elemSymmEval r α := by
  rw [elemSymmEval_eq_multiset_esymm, map_univ_fin_snoc, Multiset.esymm_cons,
    ← elemSymmEval_eq_multiset_esymm, ← elemSymmEval_eq_multiset_esymm]

private lemma mk_completeHomogEval_eq_prod {n : ℕ} (α : Fin n → R) :
    PowerSeries.mk (fun k ↦ completeHomogEval k α) =
      ∏ i : Fin n, PowerSeries.mk (fun k ↦ α i ^ k) := by
  refine (PowerSeries.ext fun k ↦ ?_).trans
    (TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (σ := Fin n) (R := R) (S := R) α)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, completeHomogEval_eq_eval_hsymm,
    MvPolynomial.aeval_eq_eval]

private lemma geom_powerSeries_unfold (a : R) :
    PowerSeries.mk (fun k ↦ a ^ k) =
      1 + PowerSeries.C a * PowerSeries.X * PowerSeries.mk (fun k ↦ a ^ k) := by
  ext (_ | k)
  · simp
  · simp [PowerSeries.coeff_one, mul_assoc, PowerSeries.coeff_succ_X_mul, pow_succ']

/-- Variable-peeling recurrence $h_{k+1}(a, \alpha) = h_{k+1}(\alpha) + a h_k(a, \alpha)$. -/
theorem completeHomogEval_cons_succ {n : ℕ} (k : ℕ) (a : R) (α : Fin n → R) :
    completeHomogEval (k + 1) (Fin.cons a α) =
      completeHomogEval (k + 1) α + a * completeHomogEval k (Fin.cons a α) := by
  have hprod : PowerSeries.mk (fun m ↦ completeHomogEval m (Fin.cons a α)) =
      PowerSeries.mk (fun m ↦ a ^ m) * PowerSeries.mk (fun m ↦ completeHomogEval m α) := by
    rw [mk_completeHomogEval_eq_prod, mk_completeHomogEval_eq_prod, Fin.prod_univ_succ,
      Fin.cons_zero]
    simp [Fin.cons_succ]
  have hser : PowerSeries.mk (fun m ↦ completeHomogEval m (Fin.cons a α)) =
      PowerSeries.mk (fun m ↦ completeHomogEval m α) +
        PowerSeries.C a * PowerSeries.X *
          PowerSeries.mk (fun m ↦ completeHomogEval m (Fin.cons a α)) := by
    conv_lhs => rw [hprod, geom_powerSeries_unfold a, add_mul, one_mul, mul_assoc, ← hprod]
  simpa [PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul] using congrArg (PowerSeries.coeff (k + 1)) hser

/-- Variable-peeling recurrence $h_{k+1}(\alpha, a) = h_{k+1}(\alpha) + a h_k(\alpha, a)$. -/
theorem completeHomogEval_snoc_succ {n : ℕ} (k : ℕ) (α : Fin n → R) (a : R) :
    completeHomogEval (k + 1) (Fin.snoc α a) =
      completeHomogEval (k + 1) α + a * completeHomogEval k (Fin.snoc α a) := by
  have hsnoc : ∀ m : ℕ, completeHomogEval m (Fin.snoc α a) = completeHomogEval m (Fin.cons a α) :=
    fun m ↦ by
      have hser : PowerSeries.mk (fun r ↦ completeHomogEval r (Fin.snoc α a)) =
          PowerSeries.mk (fun r ↦ completeHomogEval r (Fin.cons a α)) := by
        rw [mk_completeHomogEval_eq_prod, mk_completeHomogEval_eq_prod, Fin.prod_univ_castSucc,
          Fin.prod_univ_succ, Fin.snoc_last, Fin.cons_zero, mul_comm]
        simp [Fin.snoc_castSucc, Fin.cons_succ]
      simpa using congrArg (PowerSeries.coeff m) hser
  rw [hsnoc (k + 1), hsnoc k, completeHomogEval_cons_succ]

/-- Equivalence of `completeHomogRec` and `completeHomogEval` across all ranks and degrees. -/
theorem completeHomogRec_eq_completeHomogEval {n : ℕ} (k : ℕ) (α : Fin n → R) :
    completeHomogRec k α = completeHomogEval k α := by
  induction n generalizing k with
  | zero => rcases k with _ | k
            · simp [completeHomogRec, completeHomogEval_fin_zero]
            · simp [completeHomogRec, completeHomogEval_fin_zero]
  | succ n ih =>
    induction k with
    | zero => rw [completeHomogRec, completeHomogEval_zero]
    | succ k ihk =>
      rw [completeHomogRec, ih (k + 1) (Fin.tail α), ihk]
      conv_rhs => rw [← Fin.cons_self_tail α]
      rw [completeHomogEval_cons_succ, Fin.cons_self_tail]

/-- Symmetry of `elemSymmEval` under `Equiv.Perm (Fin n)`. -/
theorem elemSymmEval_comp_perm {n : ℕ} (r : ℕ) (α : Fin n → R) (σ : Equiv.Perm (Fin n)) :
    elemSymmEval r (α ∘ ⇑σ) = elemSymmEval r α := by
  rw [elemSymmEval_eq_eval_esymm, elemSymmEval_eq_eval_esymm]
  have heval := congrArg (MvPolynomial.eval α) (MvPolynomial.esymm_isSymmetric (Fin n) R r σ)
  rwa [MvPolynomial.eval_rename] at heval

/-- Symmetry of `completeHomogEval` under `Equiv.Perm (Fin n)`. -/
theorem completeHomogEval_comp_perm {n : ℕ} (k : ℕ) (α : Fin n → R) (σ : Equiv.Perm (Fin n)) :
    completeHomogEval k (α ∘ ⇑σ) = completeHomogEval k α := by
  rw [completeHomogEval_eq_eval_hsymm, completeHomogEval_eq_eval_hsymm]
  have heval := congrArg (MvPolynomial.eval α) (MvPolynomial.hsymm_isSymmetric (Fin n) R k σ)
  rwa [MvPolynomial.eval_rename] at heval

/-- Symmetry of `powerSumEval` under `Equiv.Perm (Fin n)`. -/
theorem powerSumEval_comp_perm {n : ℕ} (r : ℕ) (α : Fin n → R) (σ : Equiv.Perm (Fin n)) :
    powerSumEval r (α ∘ ⇑σ) = powerSumEval r α :=
  Equiv.sum_comp σ fun i ↦ α i ^ r

/-- Degree-`r` homogeneity of `elemSymmEval`: $e_r(c \cdot \alpha) = c^r e_r(\alpha)$. -/
theorem elemSymmEval_smul {n : ℕ} (r : ℕ) (c : R) (α : Fin n → R) :
    elemSymmEval r (fun i ↦ c * α i) = c ^ r * elemSymmEval r α := by
  rw [elemSymmEval, elemSymmEval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hs).2]

/-- Degree-`k` homogeneity of `completeHomogEval`: $h_k(c \cdot \alpha) = c^k h_k(\alpha)$. -/
theorem completeHomogEval_smul {n : ℕ} (k : ℕ) (c : R) (α : Fin n → R) :
    completeHomogEval k (fun i ↦ c * α i) = c ^ k * completeHomogEval k α := by
  rw [completeHomogEval, completeHomogEval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, (Finset.mem_piAntidiag.mp hm).1]

/-- Degree-`r` homogeneity of `powerSumEval`: $p_r(c \cdot \alpha) = c^r p_r(\alpha)$. -/
theorem powerSumEval_smul {n : ℕ} (r : ℕ) (c : R) (α : Fin n → R) :
    powerSumEval r (fun i ↦ c * α i) = c ^ r * powerSumEval r α := by
  rw [powerSumEval, powerSumEval, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_pow c (α i) r

/-- Ring-homomorphism functoriality for `elemSymmEval`. -/
theorem map_elemSymmEval {n : ℕ} (f : R →+* S) (r : ℕ) (α : Fin n → R) :
    f (elemSymmEval r α) = elemSymmEval r (f ∘ α) := by simp [elemSymmEval, map_sum, map_prod]

/-- Ring-homomorphism functoriality for `completeHomogEval`. -/
theorem map_completeHomogEval {n : ℕ} (f : R →+* S) (k : ℕ) (α : Fin n → R) :
    f (completeHomogEval k α) = completeHomogEval k (f ∘ α) := by
  simp [completeHomogEval, map_sum, map_prod, map_pow]

/-- Ring-homomorphism functoriality for `powerSumEval`. -/
theorem map_powerSumEval {n : ℕ} (f : R →+* S) (r : ℕ) (α : Fin n → R) :
    f (powerSumEval r α) = powerSumEval r (f ∘ α) := by simp [powerSumEval, map_sum, map_pow]

/-- Zero-prepending stability $e_r(0, \alpha) = e_r(\alpha)$. -/
theorem elemSymmEval_cons_zero {n : ℕ} (r : ℕ) (α : Fin n → R) :
    elemSymmEval r (Fin.cons 0 α) = elemSymmEval r α := by
  rcases r with _ | r
  · simp
  · simp [elemSymmEval_cons_succ]

/-- Zero-appending stability $e_r(\alpha, 0) = e_r(\alpha)$. -/
theorem elemSymmEval_snoc_zero {n : ℕ} (r : ℕ) (α : Fin n → R) :
    elemSymmEval r (Fin.snoc α 0) = elemSymmEval r α := by
  rcases r with _ | r
  · simp
  · simp [elemSymmEval_snoc_succ]

/-- Zero-prepending stability $h_k(0, \alpha) = h_k(\alpha)$. -/
theorem completeHomogEval_cons_zero {n : ℕ} (k : ℕ) (α : Fin n → R) :
    completeHomogEval k (Fin.cons 0 α) = completeHomogEval k α := by
  rcases k with _ | k
  · simp
  · simp [completeHomogEval_cons_succ]

/-- Zero-appending stability $h_k(\alpha, 0) = h_k(\alpha)$. -/
theorem completeHomogEval_snoc_zero {n : ℕ} (k : ℕ) (α : Fin n → R) :
    completeHomogEval k (Fin.snoc α 0) = completeHomogEval k α := by
  rcases k with _ | k
  · simp
  · simp [completeHomogEval_snoc_succ]

end SemiringEvaluations

/-! ### 2. Wronski--Euler Power-Series Inversion, Toeplitz Recovery, and Newton Identities -/

section CommRingEulerAndToeplitz

variable {R : Type u} [CommRing R]

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∑ r ∈ Finset.Icc 1 m, f r = ∑ k ∈ Finset.range m, f (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]
      omega
    rw [hins, Finset.sum_insert hnot, Finset.sum_range_succ, ih, add_comm]

/-- Subtracting $a \cdot h_k(\alpha, a)$ from $h_{k+1}(\alpha, a)$ peels the last variable $a$. -/
theorem completeHomogEval_snoc_sub_mul {n : ℕ} (k : ℕ) (α : Fin n → R) (a : R) :
    completeHomogEval (k + 1) (Fin.snoc α a) - a * completeHomogEval k (Fin.snoc α a) =
      completeHomogEval (k + 1) α := by
  rw [completeHomogEval_snoc_succ]
  ring

/-- Uniform integer-indexed variable-peeling difference:
$h_m(\alpha, a) - a \cdot h_{m-1}(\alpha, a) = h_m(\alpha)$ for all $m \in \mathbb{Z}$. -/
theorem completeHomogEvalInt_snoc_sub_mul {n : ℕ} (m : ℤ) (α : Fin n → R) (a : R) :
    completeHomogEvalInt m (Fin.snoc α a) - a * completeHomogEvalInt (m - 1) (Fin.snoc α a) =
      completeHomogEvalInt m α := by
  cases m with
  | ofNat k =>
    cases k with
    | zero =>
      change completeHomogEval 0 (Fin.snoc α a) -
          a * completeHomogEvalInt (((0 : ℕ) : ℤ) - 1) (Fin.snoc α a) = completeHomogEval 0 α
      rw [completeHomogEvalInt_of_neg (by omega), mul_zero, sub_zero, completeHomogEval_zero,
        completeHomogEval_zero]
    | succ k =>
      change completeHomogEval (k + 1) (Fin.snoc α a) -
          a * completeHomogEvalInt (((k + 1 : ℕ) : ℤ) - 1) (Fin.snoc α a) =
        completeHomogEval (k + 1) α
      rw [show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by omega, completeHomogEvalInt_natCast]
      exact completeHomogEval_snoc_sub_mul k α a
  | negSucc d =>
    rw [completeHomogEvalInt_of_neg (Int.negSucc_lt_zero d),
      completeHomogEvalInt_of_neg (by omega : Int.negSucc d - 1 < 0),
      completeHomogEvalInt_of_neg (Int.negSucc_lt_zero d), mul_zero, sub_zero]

/-- Local Euler reciprocal series $E_\alpha(X) = \prod_{i=0}^{n-1} (1 - \alpha_i X)$. -/
noncomputable def eulerReciprocalSeries {n : ℕ} (α : Fin n → R) : PowerSeries R :=
  ∏ i : Fin n, (1 - PowerSeries.C (α i) * PowerSeries.X)

/-- Definitional unfolding of `eulerReciprocalSeries`. -/
theorem eulerReciprocalSeries_def {n : ℕ} (α : Fin n → R) :
    eulerReciprocalSeries α = ∏ i : Fin n, (1 - PowerSeries.C (α i) * PowerSeries.X) := by
  unfold eulerReciprocalSeries; rfl

/-- Complete homogeneous generating series $H_\alpha(X) = \sum_{k \ge 0} h_k(\alpha) X^k$. -/
def completeHomogSeries {n : ℕ} (α : Fin n → R) : PowerSeries R :=
  PowerSeries.mk fun k ↦ completeHomogEval k α

/-- Definitional unfolding of `completeHomogSeries`. -/
theorem completeHomogSeries_def {n : ℕ} (α : Fin n → R) :
    completeHomogSeries α = PowerSeries.mk fun k ↦ completeHomogEval k α := by
  unfold completeHomogSeries; rfl

/-- Coefficient formula $[X^r] E_\alpha(X) = (-1)^r e_r(\alpha)$. -/
theorem coeff_eulerReciprocalSeries {n : ℕ} (r : ℕ) (α : Fin n → R) :
    PowerSeries.coeff r (eulerReciprocalSeries α) = (-1 : R) ^ r * elemSymmEval r α := by
  have hmap : PowerSeries.map (MvPolynomial.eval α)
      (∏ i : Fin n,
        (1 - PowerSeries.C (MvPolynomial.X i : MvPolynomial (Fin n) R) * PowerSeries.X)) =
      eulerReciprocalSeries α := by
    rw [map_prod, eulerReciprocalSeries]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [PowerSeries.map_C, MvPolynomial.eval_X]
  rw [← hmap, PowerSeries.coeff_map, ← TauCeti.mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X,
    PowerSeries.coeff_mk, map_mul, map_pow, map_neg, map_one, ← elemSymmEval_eq_eval_esymm]

/-- Constant coefficient $[X^0] E_\alpha(X) = 1$. -/
theorem constantCoeff_eulerReciprocalSeries {n : ℕ} (α : Fin n → R) :
    PowerSeries.constantCoeff (eulerReciprocalSeries α) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_eulerReciprocalSeries, pow_zero,
    elemSymmEval_zero, one_mul]

/-- Finite polynomial expansion $E_\alpha(X) = \sum_{r=0}^n (-1)^r e_r(\alpha) X^r$. -/
theorem eulerReciprocalSeries_eq_sum_range {n : ℕ} (α : Fin n → R) :
    eulerReciprocalSeries α =
      ∑ r ∈ Finset.range (n + 1),
        PowerSeries.C ((-1 : R) ^ r * elemSymmEval r α) * PowerSeries.X ^ r := by
  ext m
  rw [coeff_eulerReciprocalSeries, map_sum]
  simp_rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  by_cases hm : m ≤ n
  · rw [Finset.sum_eq_single m]
    · simp
    · exact fun r _ hne ↦ by simp [hne.symm]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (by omega)))
  · rw [elemSymmEval_eq_zero_of_lt (Nat.lt_of_not_le hm), mul_zero]
    refine (Finset.sum_eq_zero fun r hr ↦ ?_).symm
    have hrlt := Finset.mem_range.mp hr
    simp [show m ≠ r by omega]

/-- Coefficient formula $[X^k] H_\alpha(X) = h_k(\alpha)$. -/
theorem coeff_completeHomogSeries {n : ℕ} (k : ℕ) (α : Fin n → R) :
    PowerSeries.coeff k (completeHomogSeries α) = completeHomogEval k α := PowerSeries.coeff_mk k _

/-- Constant coefficient $[X^0] H_\alpha(X) = 1$. -/
theorem constantCoeff_completeHomogSeries {n : ℕ} (α : Fin n → R) :
    PowerSeries.constantCoeff (completeHomogSeries α) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_completeHomogSeries, completeHomogEval_zero]

/-- Product-of-geometric-series expansion $H_\alpha(X) = \prod_i \sum_{k \ge 0} \alpha_i^k X^k$. -/
theorem completeHomogSeries_eq_prod_geom {n : ℕ} (α : Fin n → R) :
    completeHomogSeries α = ∏ i : Fin n, PowerSeries.mk (fun k ↦ α i ^ k) :=
  mk_completeHomogEval_eq_prod α

/-- Exact formal power-series Euler inversion $E_\alpha(X) \cdot H_\alpha(X) = 1$. -/
theorem eulerReciprocalSeries_mul_completeHomogSeries {n : ℕ} (α : Fin n → R) :
    eulerReciprocalSeries α * completeHomogSeries α = 1 := by
  rw [eulerReciprocalSeries, completeHomogSeries_eq_prod_geom, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ (mul_comm _ _).trans
    (TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (α i))

/-- Commuted formal power-series Euler inversion $H_\alpha(X) \cdot E_\alpha(X) = 1$. -/
theorem completeHomogSeries_mul_eulerReciprocalSeries {n : ℕ} (α : Fin n → R) :
    completeHomogSeries α * eulerReciprocalSeries α = 1 :=
  (mul_comm _ _).trans (eulerReciprocalSeries_mul_completeHomogSeries α)

/-- Canonical unit-inverse identification `invOfUnit (eulerReciprocalSeries α) 1 = H_α(X)`. -/
theorem invOfUnit_eulerReciprocalSeries {n : ℕ} (α : Fin n → R) :
    PowerSeries.invOfUnit (eulerReciprocalSeries α) 1 = completeHomogSeries α := by
  have h1 := PowerSeries.mul_invOfUnit (eulerReciprocalSeries α) 1
    (constantCoeff_eulerReciprocalSeries α)
  calc
    PowerSeries.invOfUnit (eulerReciprocalSeries α) 1
        = (completeHomogSeries α * eulerReciprocalSeries α) *
            PowerSeries.invOfUnit (eulerReciprocalSeries α) 1 := by
          rw [completeHomogSeries_mul_eulerReciprocalSeries, one_mul]
    _ = completeHomogSeries α := by rw [mul_assoc, h1, mul_one]

/-- Over a field `K`, $(E_\alpha(X))^{-1} = H_\alpha(X)$ in `PowerSeries K`. -/
theorem inv_eulerReciprocalSeries {K : Type u} [Field K] {n : ℕ} (α : Fin n → K) :
    (eulerReciprocalSeries α)⁻¹ = completeHomogSeries α :=
  (PowerSeries.invOfUnit_eq' (eulerReciprocalSeries α) 1
    (constantCoeff_eulerReciprocalSeries α)).symm.trans (invOfUnit_eulerReciprocalSeries α)

/-- Wronski antidiagonal convolution $\sum_{r + s = m} (-1)^r e_r(\alpha) h_s(\alpha) =
\delta_{m, 0}$. -/
theorem wronski_sum_antidiagonal {n : ℕ} (m : ℕ) (α : Fin n → R) :
    ∑ p ∈ Finset.antidiagonal m, (-1 : R) ^ p.1 * elemSymmEval p.1 α * completeHomogEval p.2 α =
      if m = 0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff m) (eulerReciprocalSeries_mul_completeHomogSeries α)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at h
  refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans h
  rw [coeff_eulerReciprocalSeries, coeff_completeHomogSeries]

/-- Wronski range convolution $\sum_{r=0}^m (-1)^r e_r(\alpha) h_{m-r}(\alpha) = \delta_{m, 0}$. -/
theorem wronski_sum_range_elem_mul_complete {n : ℕ} (m : ℕ) (α : Fin n → R) :
    ∑ r ∈ Finset.range (m + 1), (-1 : R) ^ r * elemSymmEval r α * completeHomogEval (m - r) α =
      if m = 0 then 1 else 0 := by
  rw [← wronski_sum_antidiagonal m α, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- Bounded rank-$n$ recurrence recovering $h_m(\alpha)$ ($m \ge 1$) from
$e_1(\alpha), \dots, e_{\min(m, n)}(\alpha)$. -/
theorem completeHomogEval_rec_from_elemSymmEval {n m : ℕ} (hm : 1 ≤ m) (α : Fin n → R) :
    completeHomogEval m α =
      ∑ r ∈ Finset.Icc 1 (min m n),
        (-1 : R) ^ (r - 1) * elemSymmEval r α * completeHomogEval (m - r) α := by
  have hw := wronski_sum_range_elem_mul_complete m α
  rw [ite_eq_right (by omega : m ≠ 0), Finset.sum_range_succ'] at hw
  simp only [pow_zero, elemSymmEval_zero, one_mul, Nat.sub_zero] at hw
  have hneg : ∑ k ∈ Finset.range m,
        (-1 : R) ^ (k + 1) * elemSymmEval (k + 1) α * completeHomogEval (m - (k + 1)) α =
      -(∑ r ∈ Finset.Icc 1 m,
        (-1 : R) ^ (r - 1) * elemSymmEval r α * completeHomogEval (m - r) α) := by
    rw [sum_Icc_one_eq_sum_range, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_sub_cancel, pow_succ']
    ring
  rw [hneg] at hw
  rw [show completeHomogEval m α =
      ∑ r ∈ Finset.Icc 1 m, (-1 : R) ^ (r - 1) * elemSymmEval r α * completeHomogEval (m - r) α from
    eq_of_sub_eq_zero (by linear_combination hw)]
  symm
  refine Finset.sum_subset (fun r hr ↦ Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2.trans (Nat.min_le_left m n)⟩)
    fun r hr hnot ↦ ?_
  rw [Finset.mem_Icc] at hr hnot
  rw [elemSymmEval_eq_zero_of_lt (by omega : n < r), mul_zero, zero_mul]

/-- Dual Wronski recurrence recovering $e_m(\alpha)$ ($m \ge 1$) from
$h_1(\alpha), \dots, h_m(\alpha)$. -/
theorem elemSymmEval_rec_from_completeHomogEval {n m : ℕ} (hm : 1 ≤ m) (α : Fin n → R) :
    elemSymmEval m α =
      ∑ r ∈ Finset.Icc 1 m,
        (-1 : R) ^ (r - 1) * completeHomogEval r α * elemSymmEval (m - r) α := by
  have hmv := congrArg (fun p ↦ (-1 : R) ^ m * MvPolynomial.eval α p)
    (TauCeti.sum_range_hsymm_mul_neg_one_pow_mul_esymm (σ := Fin n) R m)
  rw [ite_eq_right (by omega : m ≠ 0), map_zero, mul_zero, map_sum, Finset.sum_range_succ',
    mul_add, Finset.mul_sum] at hmv
  simp only [map_mul, map_pow, map_neg, map_one, ← completeHomogEval_eq_eval_hsymm,
    ← elemSymmEval_eq_eval_esymm, Nat.sub_zero, completeHomogEval_zero, one_mul] at hmv
  have hlast : (-1 : R) ^ m * ((-1 : R) ^ m * elemSymmEval m α) = elemSymmEval m α := by
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  have hrest : ∑ k ∈ Finset.range m,
        (-1 : R) ^ m * (completeHomogEval (k + 1) α *
          ((-1 : R) ^ (m - (k + 1)) * elemSymmEval (m - (k + 1)) α)) =
      -(∑ r ∈ Finset.Icc 1 m,
        (-1 : R) ^ (r - 1) * completeHomogEval r α * elemSymmEval (m - r) α) := by
    rw [sum_Icc_one_eq_sum_range, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt := Finset.mem_range.mp hk
    have hsign : (-1 : R) ^ m * (-1 : R) ^ (m - (k + 1)) = -((-1 : R) ^ k) := by
      rw [← pow_add, show m + (m - (k + 1)) = k + 1 + 2 * (m - (k + 1)) by omega,
        pow_add, pow_mul, pow_succ]
      simp
    rw [Nat.add_sub_cancel, show (-1 : R) ^ m * (completeHomogEval (k + 1) α *
        ((-1 : R) ^ (m - (k + 1)) * elemSymmEval (m - (k + 1)) α)) =
      ((-1 : R) ^ m * (-1 : R) ^ (m - (k + 1))) * completeHomogEval (k + 1) α *
        elemSymmEval (m - (k + 1)) α by ring, hsign]
    ring
  rw [hlast, hrest] at hmv
  exact eq_of_sub_eq_zero (by linear_combination hmv)

/-- Upper-unitriangular Toeplitz matrix $T_m^{(h)}(\alpha)_{i, j} = h_{j - i}(\alpha)$. -/
@[expose] def completeToeplitzMatrix {n : ℕ} (m : ℕ) (α : Fin n → R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j : Fin m ↦ completeHomogEvalInt ((j : ℤ) - (i : ℕ)) α

/-- Signed upper-unitriangular Toeplitz matrix
$T_m^{(e)}(\alpha)_{i, j} = (-1)^{j - i} e_{j - i}(\alpha)$ for $i \le j$. -/
@[expose] def signedElemToeplitzMatrix {n : ℕ} (m : ℕ) (α : Fin n → R) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j : Fin m ↦
    if (i : ℕ) ≤ (j : ℕ) then
      (-1 : R) ^ ((j : ℕ) - (i : ℕ)) * elemSymmEval ((j : ℕ) - (i : ℕ)) α
    else 0

/-- Hessenberg--Toeplitz matrix $M_k^{(e \to h)}(\alpha)_{i, j} = e_{1 + j - i}(\alpha)$. -/
@[expose] def elemToCompleteToeplitz {n : ℕ} (k : ℕ) (α : Fin n → R) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j : Fin k ↦ elemSymmEvalInt (1 + (j : ℤ) - (i : ℕ)) α

/-- Hessenberg--Toeplitz matrix $M_k^{(h \to e)}(\alpha)_{i, j} = h_{1 + j - i}(\alpha)$. -/
@[expose] def completeToElemToeplitz {n : ℕ} (k : ℕ) (α : Fin n → R) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j : Fin k ↦ completeHomogEvalInt (1 + (j : ℤ) - (i : ℕ)) α

private lemma mapMatrix_hsymmToeplitz {n : ℕ} (m : ℕ) (α : Fin n → R) :
    (MvPolynomial.eval α).mapMatrix (TauCeti.hsymmToeplitz (Fin n) R m) =
      completeToeplitzMatrix m α := by
  ext i j
  simp [completeToeplitzMatrix, completeHomogEvalInt_eq_eval_hsymmInt]

private lemma mapMatrix_esymmToeplitz {n : ℕ} (m : ℕ) (α : Fin n → R) :
    (MvPolynomial.eval α).mapMatrix (TauCeti.esymmToeplitz (Fin n) R m) =
      signedElemToeplitzMatrix m α := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, TauCeti.esymmToeplitz_apply,
    signedElemToeplitzMatrix, Matrix.of_apply]
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · have hcast : ((j : ℤ) - (i : ℕ)) = (((j : ℕ) - (i : ℕ) : ℕ) : ℤ) := by omega
    rw [ite_eq_left hij, hcast, Int.toNat_natCast, TauCeti.esymmInt_natCast, map_mul, map_pow,
      map_neg, map_one, ← elemSymmEval_eq_eval_esymm]
  · rw [ite_eq_right hij, TauCeti.esymmInt_of_neg (by omega : ((j : ℤ) - (i : ℕ)) < 0),
      mul_zero, map_zero]

/-- Right Toeplitz matrix inversion $T_m^{(h)}(\alpha) \cdot T_m^{(e)}(\alpha) = I_m$. -/
theorem completeToeplitzMatrix_mul_signedElemToeplitzMatrix {n : ℕ} (m : ℕ) (α : Fin n → R) :
    completeToeplitzMatrix m α * signedElemToeplitzMatrix m α = 1 := by
  rw [← mapMatrix_hsymmToeplitz, ← mapMatrix_esymmToeplitz, ← map_mul,
    TauCeti.hsymmToeplitz_mul_esymmToeplitz, map_one]

/-- Left Toeplitz matrix inversion $T_m^{(e)}(\alpha) \cdot T_m^{(h)}(\alpha) = I_m$. -/
theorem signedElemToeplitzMatrix_mul_completeToeplitzMatrix {n : ℕ} (m : ℕ) (α : Fin n → R) :
    signedElemToeplitzMatrix m α * completeToeplitzMatrix m α = 1 :=
  mul_eq_one_comm.mp (completeToeplitzMatrix_mul_signedElemToeplitzMatrix m α)

private def hessenbergSeqMatrix (u : ℤ → R) (k : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j : Fin k ↦ u (1 + (j : ℤ) - (i : ℕ))

private lemma det_submatrix_hessenbergSeqMatrix (u : ℤ → R) (hu0 : u 0 = 1)
    (huneg : ∀ d : ℤ, d < 0 → u d = 0) :
    ∀ (k : ℕ) (j : Fin (k + 1)),
      ((hessenbergSeqMatrix u (k + 1)).submatrix Fin.succ j.succAbove).det =
        (hessenbergSeqMatrix u (k - (j : ℕ))).det := by
  intro k j
  induction k with
  | zero =>
    have hj0 : j = 0 := Fin.eq_zero j
    subst hj0
    simp [hessenbergSeqMatrix]
  | succ k ih =>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · refine congrArg Matrix.det (Matrix.ext fun a b ↦ ?_)
      simp only [Matrix.submatrix_apply, Fin.zero_succAbove, hessenbergSeqMatrix, Matrix.of_apply,
        Fin.val_succ, Fin.val_zero, Nat.sub_zero]
      exact congrArg u (by omega)
    · let M := (hessenbergSeqMatrix u (k + 2)).submatrix Fin.succ j'.succ.succAbove
      change M.det = (hessenbergSeqMatrix u (k + 1 - (j'.succ : ℕ))).det
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul,
        Fin.succAbove_zero]
      have h00 : M 0 0 = 1 := by simp [M, hessenbergSeqMatrix, hu0]
      have hsub : M.submatrix Fin.succ Fin.succ =
          (hessenbergSeqMatrix u (k + 1)).submatrix Fin.succ j'.succAbove := by
        ext a b
        simp only [M, Matrix.submatrix_apply, hessenbergSeqMatrix, Matrix.of_apply,
          Fin.succ_succAbove_succ, Fin.val_succ]
        exact congrArg u (by omega)
      have htail : ∑ i : Fin k,
          (-1 : R) ^ (i.succ : ℕ) * M i.succ 0 * (M.submatrix i.succ.succAbove Fin.succ).det =
            0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hz : M i.succ 0 = 0 := by
          simp only [M, Matrix.submatrix_apply, Fin.succ_succAbove_zero, hessenbergSeqMatrix,
            Matrix.of_apply, Fin.val_succ, Fin.val_zero]
          exact huneg _ (by omega)
        rw [hz, mul_zero, zero_mul]
      rw [h00, one_mul, hsub, htail, add_zero, ih j', Fin.val_succ, Nat.add_sub_add_right]

private lemma det_hessenbergSeqMatrix_eq (u : ℤ → R) (v : ℕ → R) (hu0 : u 0 = 1)
    (huneg : ∀ d : ℤ, d < 0 → u d = 0) (hv0 : v 0 = 1)
    (hrec : ∀ m : ℕ, 1 ≤ m →
      v m = ∑ r ∈ Finset.Icc 1 m, (-1 : R) ^ (r - 1) * u (r : ℤ) * v (m - r)) (k : ℕ) :
    (hessenbergSeqMatrix u k).det = v k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hessenbergSeqMatrix, hv0]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [Matrix.det_succ_row_zero, hrec (m + 1) (Nat.succ_pos m), sum_Icc_one_eq_sum_range,
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [det_submatrix_hessenbergSeqMatrix u hu0 huneg m j, ih (m - (j : ℕ)) (by omega)]
      simp only [hessenbergSeqMatrix, Matrix.of_apply, Fin.val_zero, Nat.add_sub_cancel,
        Nat.add_sub_add_right]
      rw [show (1 : ℤ) + (j : ℤ) - (0 : ℕ) = (((j : ℕ) + 1 : ℕ) : ℤ) by omega]

/-- Determinantal Toeplitz recovery $\det M_k^{(e \to h)}(\alpha) = h_k(\alpha)$. -/
theorem det_elemToCompleteToeplitz {n : ℕ} (k : ℕ) (α : Fin n → R) :
    (elemToCompleteToeplitz k α).det = completeHomogEval k α := by
  refine det_hessenbergSeqMatrix_eq (fun d ↦ elemSymmEvalInt d α) (fun m ↦ completeHomogEval m α)
    (elemSymmEval_zero α) (fun d hd ↦ elemSymmEvalInt_of_neg hd α) (completeHomogEval_zero α)
    (fun m hm ↦ ?_) k
  rw [completeHomogEval_rec_from_elemSymmEval hm α]
  refine Finset.sum_subset (fun r hr ↦ ?_) (fun r hr hnot ↦ ?_)
  · rw [Finset.mem_Icc] at hr ⊢
    exact ⟨hr.1, hr.2.trans (Nat.min_le_left _ _)⟩
  · rw [Finset.mem_Icc] at hr hnot
    rw [elemSymmEval_eq_zero_of_lt (by omega : n < r), mul_zero, zero_mul]

/-- Dual determinantal Toeplitz recovery $\det M_k^{(h \to e)}(\alpha) = e_k(\alpha)$. -/
theorem det_completeToElemToeplitz {n : ℕ} (k : ℕ) (α : Fin n → R) :
    (completeToElemToeplitz k α).det = elemSymmEval k α :=
  det_hessenbergSeqMatrix_eq (fun d ↦ completeHomogEvalInt d α) (fun m ↦ elemSymmEval m α)
    (completeHomogEval_zero α) (fun _ hd ↦ completeHomogEvalInt_of_neg hd α) (elemSymmEval_zero α)
    (fun _ hm ↦ elemSymmEval_rec_from_completeHomogEval hm α) k

/-- Newton's power-sum identity $k \cdot e_k(\alpha) = \sum_{r=1}^k (-1)^{r-1} p_r(\alpha)
e_{k-r}(\alpha)$. -/
theorem newton_mul_elemSymmEval {n : ℕ} (k : ℕ) (α : Fin n → R) :
    (k : R) * elemSymmEval k α =
      ∑ r ∈ Finset.Icc 1 k, (-1 : R) ^ (r - 1) * powerSumEval r α * elemSymmEval (k - r) α := by
  rcases Nat.eq_zero_or_pos k with rfl | _
  · simp
  · have hmv := congrArg (MvPolynomial.eval α) (MvPolynomial.mul_esymm_eq_sum (Fin n) R k)
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
      ← elemSymmEval_eq_eval_esymm, ← powerSumEval_eq_eval_psum] at hmv
    rw [hmv, Finset.mul_sum]
    refine Finset.sum_bij (fun a _ ↦ a.2) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha₁ ha₂
      exact Prod.ext (by omega) heq
    · intro r hr
      rw [Finset.mem_Icc] at hr
      refine ⟨(k - r, r), Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega), ?_⟩, rfl⟩
      omega
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
      have hsign : (-1 : R) ^ (k + 1) * (-1 : R) ^ a.1 = (-1 : R) ^ (a.2 - 1) := by
        rw [← pow_add, show k + 1 + a.1 = (a.2 - 1) + 2 * (a.1 + 1) by omega, pow_add, pow_mul]
        simp
      calc
        (-1 : R) ^ (k + 1) * ((-1 : R) ^ a.1 * elemSymmEval a.1 α * powerSumEval a.2 α)
            = ((-1 : R) ^ (k + 1) * (-1 : R) ^ a.1) *
                powerSumEval a.2 α * elemSymmEval a.1 α := by ring
        _ = (-1 : R) ^ (a.2 - 1) * powerSumEval a.2 α * elemSymmEval (k - a.2) α := by
              rw [hsign, show a.1 = k - a.2 by omega]

/-- Newton's power-sum identity $k \cdot h_k(\alpha) = \sum_{r=1}^k p_r(\alpha) h_{k-r}(\alpha)$. -/
theorem newton_mul_completeHomogEval {n : ℕ} (k : ℕ) (α : Fin n → R) :
    (k : R) * completeHomogEval k α =
      ∑ r ∈ Finset.Icc 1 k, powerSumEval r α * completeHomogEval (k - r) α := by
  induction n generalizing k with
  | zero =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [completeHomogEval_fin_zero, ite_eq_right hk.ne', mul_zero]
      exact (Finset.sum_eq_zero fun r _ ↦ by simp [powerSumEval]).symm
  | succ n ih =>
    let a := α 0
    let β := Fin.tail α
    have hα : Fin.cons a β = α := Fin.cons_self_tail α
    rw [← hα]
    have hp : ∀ r : ℕ, powerSumEval r (Fin.cons a β) = a ^ r + powerSumEval r β := fun r ↦ by
      rw [powerSumEval, Fin.sum_univ_succ, Fin.cons_zero]
      simp [powerSumEval]
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [sum_Icc_one_eq_sum_range]
      simp_rw [Nat.add_sub_add_right, hp, add_mul]
      rw [Finset.sum_add_distrib, Finset.sum_range_succ' (fun j ↦
        a ^ (j + 1) * completeHomogEval (k - j) (Fin.cons a β)), Finset.sum_range_succ (fun j ↦
        powerSumEval (j + 1) β * completeHomogEval (k - j) (Fin.cons a β))]
      have hpeel : ∑ j ∈ Finset.range k,
            powerSumEval (j + 1) β * completeHomogEval (k - j) (Fin.cons a β) =
          ∑ j ∈ Finset.range k, powerSumEval (j + 1) β * completeHomogEval (k - j) β +
            ∑ j ∈ Finset.range k,
              powerSumEval (j + 1) β * (a * completeHomogEval (k - (j + 1)) (Fin.cons a β)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjlt := Finset.mem_range.mp hj
        rw [show k - j = (k - (j + 1)) + 1 by omega, completeHomogEval_cons_succ, mul_add]
      have hih_β : (∑ j ∈ Finset.range k, powerSumEval (j + 1) β * completeHomogEval (k - j) β) +
          powerSumEval (k + 1) β * completeHomogEval 0 (Fin.cons a β) =
          ((k + 1 : ℕ) : R) * completeHomogEval (k + 1) β := by
        rw [completeHomogEval_zero, ← completeHomogEval_zero β,
          show (0 : ℕ) = k - k by omega, ← Finset.sum_range_succ (fun j ↦
            powerSumEval (j + 1) β * completeHomogEval (k - j) β), ih (k + 1) β,
          sum_Icc_one_eq_sum_range]
        simp_rw [Nat.add_sub_add_right]
      have hih_k : (∑ j ∈ Finset.range k,
            a ^ (j + 1 + 1) * completeHomogEval (k - (j + 1)) (Fin.cons a β)) +
          ∑ j ∈ Finset.range k,
            powerSumEval (j + 1) β * (a * completeHomogEval (k - (j + 1)) (Fin.cons a β)) =
          a * ((k : R) * completeHomogEval k (Fin.cons a β)) := by
        rw [ihk, sum_Icc_one_eq_sum_range, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hp (j + 1), pow_succ']
        ring
      rw [hpeel, pow_one, Nat.sub_zero, Nat.sub_self]
      push_cast at hih_β ⊢
      rw [completeHomogEval_cons_succ]
      linear_combination -(hih_β + hih_k)

/-- Equality of local Euler reciprocal series iff $e_r(\alpha) = e_r(\beta)$ for $1 \le r \le n$. -/
theorem eulerReciprocalSeries_eq_iff_forall_elemSymmEval_le {n : ℕ} (α β : Fin n → R) :
    eulerReciprocalSeries α = eulerReciprocalSeries β ↔
      ∀ r : ℕ, 1 ≤ r → r ≤ n → elemSymmEval r α = elemSymmEval r β := by
  refine ⟨fun h r _ _ ↦ ?_, fun h ↦ PowerSeries.ext fun r ↦ ?_⟩
  · have hc := congrArg (fun x ↦ (-1 : R) ^ r * PowerSeries.coeff r x) h
    simp only [coeff_eulerReciprocalSeries, ← mul_assoc, ← pow_add, ← two_mul, pow_mul] at hc
    simpa using hc
  · rw [coeff_eulerReciprocalSeries, coeff_eulerReciprocalSeries]
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp
    · rcases le_or_gt r n with hrle | hrgt
      · rw [h r hrpos hrle]
      · rw [elemSymmEval_eq_zero_of_lt hrgt, elemSymmEval_eq_zero_of_lt hrgt]

/-- Equality of local Euler reciprocal series iff equality of complete homogeneous series. -/
theorem eulerReciprocalSeries_eq_iff_completeHomogSeries_eq {n : ℕ} (α β : Fin n → R) :
    eulerReciprocalSeries α = eulerReciprocalSeries β ↔
      completeHomogSeries α = completeHomogSeries β := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← invOfUnit_eulerReciprocalSeries α, ← invOfUnit_eulerReciprocalSeries β, h]
  · calc
      eulerReciprocalSeries α
          = eulerReciprocalSeries α * (completeHomogSeries β * eulerReciprocalSeries β) := by
            rw [completeHomogSeries_mul_eulerReciprocalSeries, mul_one]
      _ = eulerReciprocalSeries β := by
            rw [← h, ← mul_assoc, eulerReciprocalSeries_mul_completeHomogSeries, one_mul]

/-- Equality of $H_\alpha(X) = H_\beta(X)$ iff $h_k(\alpha) = h_k(\beta)$ for all $k \ge 0$. -/
theorem completeHomogSeries_eq_iff_forall_completeHomogEval {n : ℕ} (α β : Fin n → R) :
    completeHomogSeries α = completeHomogSeries β ↔
      ∀ k : ℕ, completeHomogEval k α = completeHomogEval k β := by
  rw [PowerSeries.ext_iff]
  simp [coeff_completeHomogSeries]

omit [CommRing R] in
private lemma hessenbergSeqMatrix_congr_le {k : ℕ} {u₁ u₂ : ℤ → R} (hu0 : u₁ 0 = u₂ 0)
    (huneg : ∀ d : ℤ, d < 0 → u₁ d = u₂ d)
    (hpos : ∀ r : ℕ, 1 ≤ r → r ≤ k → u₁ (r : ℤ) = u₂ (r : ℤ)) :
    hessenbergSeqMatrix u₁ k = hessenbergSeqMatrix u₂ k := by
  ext i j
  simp only [hessenbergSeqMatrix, Matrix.of_apply]
  rcases lt_or_ge (1 + (j : ℤ) - (i : ℕ)) 0 with hneg | hnonneg
  · exact huneg _ hneg
  · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le hnonneg
    rw [hr]
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · exact hu0
    · have := j.isLt
      exact hpos r hrpos (by omega)

/-- Agreement of $e_r$ for $1 \le r \le n$ iff agreement of $h_k$ for $1 \le k \le n$. -/
theorem forall_elemSymmEval_le_iff_forall_completeHomogEval_le {n : ℕ} (α β : Fin n → R) :
    (∀ r : ℕ, 1 ≤ r → r ≤ n → elemSymmEval r α = elemSymmEval r β) ↔
      (∀ k : ℕ, 1 ≤ k → k ≤ n → completeHomogEval k α = completeHomogEval k β) := by
  refine ⟨fun he k _ hkn ↦ ?_, fun hh r _ hrn ↦ ?_⟩
  · rw [← det_elemToCompleteToeplitz k α, ← det_elemToCompleteToeplitz k β]
    refine congrArg Matrix.det (hessenbergSeqMatrix_congr_le
      (u₁ := fun d ↦ elemSymmEvalInt d α) (u₂ := fun d ↦ elemSymmEvalInt d β)
      ((elemSymmEval_zero α).trans (elemSymmEval_zero β).symm)
      (fun _ hd ↦ (elemSymmEvalInt_of_neg hd α).trans (elemSymmEvalInt_of_neg hd β).symm)
      fun r hr1 hrk ↦ he r hr1 (hrk.trans hkn))
  · rw [← det_completeToElemToeplitz r α, ← det_completeToElemToeplitz r β]
    refine congrArg Matrix.det (hessenbergSeqMatrix_congr_le
      (u₁ := fun d ↦ completeHomogEvalInt d α) (u₂ := fun d ↦ completeHomogEvalInt d β)
      ((completeHomogEval_zero α).trans (completeHomogEval_zero β).symm)
      (fun _ hd ↦ (completeHomogEvalInt_of_neg hd α).trans (completeHomogEvalInt_of_neg hd β).symm)
      fun k hk1 hkr ↦ hh k hk1 (hkr.trans hrn))

/-- Agreement of $h_k(\alpha) = h_k(\beta)$ for all $k \ge 0$ iff agreement for $1 \le k \le n$. -/
theorem forall_completeHomogEval_iff_forall_completeHomogEval_le {n : ℕ} (α β : Fin n → R) :
    (∀ k : ℕ, completeHomogEval k α = completeHomogEval k β) ↔
      (∀ k : ℕ, 1 ≤ k → k ≤ n → completeHomogEval k α = completeHomogEval k β) := by
  rw [← completeHomogSeries_eq_iff_forall_completeHomogEval,
    ← eulerReciprocalSeries_eq_iff_completeHomogSeries_eq,
    eulerReciprocalSeries_eq_iff_forall_elemSymmEval_le,
    forall_elemSymmEval_le_iff_forall_completeHomogEval_le]

/-- Bounded-degree Euler-factor determination: $E_\alpha(X) = E_\beta(X)$ iff
$h_k(\alpha) = h_k(\beta)$ for every $1 \le k \le n$. -/
theorem eulerReciprocalSeries_eq_iff_forall_completeHomogEval_le {n : ℕ} (α β : Fin n → R) :
    eulerReciprocalSeries α = eulerReciprocalSeries β ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ n → completeHomogEval k α = completeHomogEval k β := by
  rw [eulerReciprocalSeries_eq_iff_forall_elemSymmEval_le,
    forall_elemSymmEval_le_iff_forall_completeHomogEval_le]

end CommRingEulerAndToeplitz

/-! ### 3. Unramified $\mathrm{GL}_n$ Satake Parameters, Prime-Power Coefficients, and Sharpness -/

section UnramifiedSatake

/-- An unramified $\mathrm{GL}_n$ Satake parameter over `R`: an eigenvalue tuple
`eigenval : Fin n → R` with an invertible determinant `detUnit : Rˣ` equal to $\prod_i \alpha_i$. -/
structure UnramifiedSatakeParameter (R : Type u) [CommRing R] (n : ℕ) where
  /-- The $n$ Satake eigenvalues $(\alpha_0, \dots, \alpha_{n-1})$ in $R$. -/
  eigenval : Fin n → R
  /-- Invertible Satake determinant $\det(A) \in R^\times$. -/
  detUnit : Rˣ
  /-- Identification of `detUnit` with the product of Satake eigenvalues. -/
  val_detUnit : (detUnit : R) = ∏ i : Fin n, eigenval i

/-- Single-row Schur evaluation $s_{(k)}(\alpha)$ attached to `Nat.Partition.indiscrete k`. -/
noncomputable def singleRowSchurEval {R : Type u} [CommSemiring R] {n : ℕ} (k : ℕ)
    (α : Fin n → R) : R :=
  MvPolynomial.eval α (TauCeti.schurPoly (Fin n) R (Nat.Partition.indiscrete k))

/-- Single-row Schur evaluation equals the complete homogeneous evaluation $h_k(\alpha)$. -/
theorem singleRowSchurEval_eq_completeHomogEval {R : Type u} [CommSemiring R] {n : ℕ} (k : ℕ)
    (α : Fin n → R) : singleRowSchurEval k α = completeHomogEval k α := by
  rw [singleRowSchurEval, TauCeti.schurPoly_indiscrete, completeHomogEval_eq_eval_hsymm]

section SatakeRing

variable {R : Type u} [CommRing R]

/-- Extensionality of `UnramifiedSatakeParameter` via its eigenvalue tuple. -/
@[ext]
theorem UnramifiedSatakeParameter.ext {n : ℕ} {A B : UnramifiedSatakeParameter R n}
    (h : A.eigenval = B.eigenval) : A = B := by
  cases A with | mk eA dA hdA =>
  cases B with | mk eB dB hdB =>
  subst h
  have hd : dA = dB := Units.ext (hdA.trans hdB.symm)
  subst hd
  rfl

/-- Unit structure on the $i$-th Satake eigenvalue $\alpha_i \in R^\times$. -/
def UnramifiedSatakeParameter.eigenvalUnit {n : ℕ} (A : UnramifiedSatakeParameter R n)
    (i : Fin n) : Rˣ :=
  have hmul : A.eigenval i * (↑A.detUnit⁻¹ * ∏ j ∈ Finset.univ.erase i, A.eigenval j) = 1 := by
    calc
      A.eigenval i * (↑A.detUnit⁻¹ * ∏ j ∈ Finset.univ.erase i, A.eigenval j)
          = ↑A.detUnit⁻¹ * (A.eigenval i * ∏ j ∈ Finset.univ.erase i, A.eigenval j) := by ring
      _ = ↑A.detUnit⁻¹ * (A.detUnit : R) := by
            rw [Finset.mul_prod_erase Finset.univ A.eigenval (Finset.mem_univ i), ← A.val_detUnit]
      _ = 1 := A.detUnit.inv_mul
  ⟨A.eigenval i, ↑A.detUnit⁻¹ * ∏ j ∈ Finset.univ.erase i, A.eigenval j, hmul,
    (mul_comm _ _).trans hmul⟩

/-- Contragredient unramified $\mathrm{GL}_n$ Satake parameter $A^\vee$. -/
def UnramifiedSatakeParameter.contragredient {n : ℕ}
    (A : UnramifiedSatakeParameter R n) : UnramifiedSatakeParameter R n where
  eigenval i := ↑(A.eigenvalUnit i)⁻¹
  detUnit := A.detUnit⁻¹
  val_detUnit := by
    refine Units.mul_right_inj A.detUnit |>.mp ?_
    change (A.detUnit : R) * ↑A.detUnit⁻¹ =
      (A.detUnit : R) * ∏ i : Fin n, ↑(A.eigenvalUnit i)⁻¹
    rw [A.detUnit.mul_inv, A.val_detUnit, ← Finset.prod_mul_distrib]
    exact (Finset.prod_eq_one fun i _ ↦ (A.eigenvalUnit i).mul_inv).symm

/-- Unramified local Euler series $L_{\mathrm{loc}}(X, A) = E_\alpha(X)^{-1}$ in `PowerSeries R`. -/
noncomputable def UnramifiedSatakeParameter.localEulerSeries {n : ℕ}
    (A : UnramifiedSatakeParameter R n) : PowerSeries R :=
  PowerSeries.invOfUnit (eulerReciprocalSeries A.eigenval) 1

/-- Prime-power Dirichlet coefficient $a(p^k, A) := [X^k] L_{\mathrm{loc}}(X, A)$. -/
noncomputable def UnramifiedSatakeParameter.primePowerCoeff {n : ℕ}
    (A : UnramifiedSatakeParameter R n) (k : ℕ) : R :=
  PowerSeries.coeff k A.localEulerSeries

/-- Rankin--Selberg tensor-product Satake parameter $A \otimes B$ of rank $m n$. -/
def UnramifiedSatakeParameter.rankinSelbergTensor {m n : ℕ}
    (A : UnramifiedSatakeParameter R m) (B : UnramifiedSatakeParameter R n) :
    UnramifiedSatakeParameter R (m * n) where
  eigenval r := A.eigenval (finProdFinEquiv.symm r).1 * B.eigenval (finProdFinEquiv.symm r).2
  detUnit := A.detUnit ^ n * B.detUnit ^ m
  val_detUnit := by
    let f : Fin m × Fin n → R := fun p ↦ A.eigenval p.1 * B.eigenval p.2
    change (↑(A.detUnit ^ n * B.detUnit ^ m) : R) = ∏ r : Fin (m * n), f (finProdFinEquiv.symm r)
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, A.val_detUnit,
      B.val_detUnit, Equiv.prod_comp finProdFinEquiv.symm f, Fintype.prod_prod_type]
    simp_rw [f, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    rw [Finset.prod_pow]

/-- Identification $L_{\mathrm{loc}}(X, A) = H_\alpha(X)$. -/
theorem UnramifiedSatakeParameter.localEulerSeries_eq_completeHomogSeries {n : ℕ}
    (A : UnramifiedSatakeParameter R n) : A.localEulerSeries = completeHomogSeries A.eigenval :=
  invOfUnit_eulerReciprocalSeries A.eigenval

/-- Exact formal power-series relation $E_\alpha(X) \cdot L_{\mathrm{loc}}(X, A) = 1$. -/
theorem UnramifiedSatakeParameter.eulerReciprocalSeries_mul_localEulerSeries {n : ℕ}
    (A : UnramifiedSatakeParameter R n) :
    eulerReciprocalSeries A.eigenval * A.localEulerSeries = 1 :=
  A.localEulerSeries_eq_completeHomogSeries ▸ eulerReciprocalSeries_mul_completeHomogSeries _

/-- Prime-power Dirichlet coefficients equal complete homogeneous symmetric evaluations. -/
theorem UnramifiedSatakeParameter.primePowerCoeff_eq_completeHomogEval {n : ℕ}
    (A : UnramifiedSatakeParameter R n) (k : ℕ) :
    A.primePowerCoeff k = completeHomogEval k A.eigenval := by
  rw [UnramifiedSatakeParameter.primePowerCoeff, A.localEulerSeries_eq_completeHomogSeries,
    coeff_completeHomogSeries]

/-- Prime-power Dirichlet coefficients equal single-row Schur evaluations $s_{(k)}(A)$. -/
theorem UnramifiedSatakeParameter.primePowerCoeff_eq_singleRowSchurEval {n : ℕ}
    (A : UnramifiedSatakeParameter R n) (k : ℕ) :
    A.primePowerCoeff k = singleRowSchurEval k A.eigenval := by
  rw [A.primePowerCoeff_eq_completeHomogEval, singleRowSchurEval_eq_completeHomogEval]

/-- Two rank-$n$ Satake parameters have equal local Euler series iff their prime-power Dirichlet
coefficients agree for $1 \le k \le n$. -/
theorem UnramifiedSatakeParameter.localEulerSeries_eq_iff_forall_primePowerCoeff_le {n : ℕ}
    (A B : UnramifiedSatakeParameter R n) :
    A.localEulerSeries = B.localEulerSeries ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ n → A.primePowerCoeff k = B.primePowerCoeff k := by
  rw [A.localEulerSeries_eq_completeHomogSeries, B.localEulerSeries_eq_completeHomogSeries,
    ← eulerReciprocalSeries_eq_iff_completeHomogSeries_eq,
    eulerReciprocalSeries_eq_iff_forall_completeHomogEval_le]
  simp_rw [UnramifiedSatakeParameter.primePowerCoeff_eq_completeHomogEval]

/-- Involutivity of contragredient duality $(A^\vee)^\vee = A$. -/
theorem UnramifiedSatakeParameter.contragredient_contragredient {n : ℕ}
    (A : UnramifiedSatakeParameter R n) : A.contragredient.contragredient = A := by
  ext i
  change ↑(A.contragredient.eigenvalUnit i)⁻¹ = A.eigenval i
  have hmul : (A.contragredient.eigenvalUnit i : R) * A.eigenval i = 1 :=
    (A.eigenvalUnit i).inv_mul
  calc
    ↑(A.contragredient.eigenvalUnit i)⁻¹
        = ↑(A.contragredient.eigenvalUnit i)⁻¹ *
            ((A.contragredient.eigenvalUnit i : R) * A.eigenval i) := by rw [hmul, mul_one]
    _ = A.eigenval i := by rw [← mul_assoc, (A.contragredient.eigenvalUnit i).inv_mul, one_mul]

/-- Contragredient duality $e_r(A^\vee) = \det(A)^{-1} e_{n - r}(A)$ for $r \le n$. -/
theorem UnramifiedSatakeParameter.elemSymmEval_contragredient {n r : ℕ} (hr : r ≤ n)
    (A : UnramifiedSatakeParameter R n) :
    elemSymmEval r A.contragredient.eigenval =
      ↑A.detUnit⁻¹ * elemSymmEval (n - r) A.eigenval := by
  rw [elemSymmEval, elemSymmEval, Finset.mul_sum]
  refine Finset.sum_bij (fun s _ ↦ sᶜ) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_powersetCard] at hs ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, Fintype.card_fin, hs.2]⟩
  · exact fun _ _ _ _ heq ↦ by simpa using congrArg Compl.compl heq
  · intro t ht
    rw [Finset.mem_powersetCard] at ht
    refine ⟨tᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, compl_compl t⟩
    rw [Finset.card_compl, Fintype.card_fin, ht.2]
    omega
  · intro s _
    have hprod_compl : (∏ i ∈ s, A.eigenval i) * (∏ j ∈ sᶜ, A.eigenval j) = (A.detUnit : R) := by
      rw [Finset.prod_mul_prod_compl, ← A.val_detUnit]
    have hinv_prod : (∏ i ∈ s, (A.eigenval i : R)) * (∏ i ∈ s, ↑(A.eigenvalUnit i)⁻¹) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ ↦ (A.eigenvalUnit i).mul_inv
    calc
      ∏ i ∈ s, A.contragredient.eigenval i
          = (∏ i ∈ s, ↑(A.eigenvalUnit i)⁻¹) *
              (↑A.detUnit⁻¹ * ((∏ i ∈ s, A.eigenval i) * (∏ j ∈ sᶜ, A.eigenval j))) := by
            rw [hprod_compl, A.detUnit.inv_mul, mul_one]
            rfl
      _ = ↑A.detUnit⁻¹ * (((∏ i ∈ s, A.eigenval i) * (∏ i ∈ s, ↑(A.eigenvalUnit i)⁻¹)) *
            (∏ j ∈ sᶜ, A.eigenval j)) := by ring
      _ = ↑A.detUnit⁻¹ * ∏ j ∈ sᶜ, A.eigenval j := by rw [hinv_prod, one_mul]

/-- All-rank Cauchy expansion $a(p^k, A \otimes B) = \sum_{\mu \vdash k} s_\mu(A) s_\mu(B)$. -/
theorem UnramifiedSatakeParameter.primePowerCoeff_rankinSelbergTensor_eq_sum_schur {m n : ℕ}
    (A : UnramifiedSatakeParameter R m) (B : UnramifiedSatakeParameter R n) (k : ℕ) :
    (A.rankinSelbergTensor B).primePowerCoeff k =
      ∑ μ : k.Partition,
        MvPolynomial.eval A.eigenval (TauCeti.schurPoly (Fin m) R μ) *
          MvPolynomial.eval B.eigenval (TauCeti.schurPoly (Fin n) R μ) := by
  rw [(A.rankinSelbergTensor B).primePowerCoeff_eq_completeHomogEval,
    completeHomogEval_eq_eval_hsymm]
  have hren := TauCeti.rename_hsymmInt (σ := Fin m × Fin n) (R := R) (k : ℤ) finProdFinEquiv
  simp only [TauCeti.hsymmInt_natCast] at hren
  rw [← hren, MvPolynomial.eval_rename]
  have hf : (A.rankinSelbergTensor B).eigenval ∘ ⇑finProdFinEquiv =
      fun p : Fin m × Fin n ↦ A.eigenval p.1 * B.eigenval p.2 :=
    funext fun p ↦ by
      simp only [Function.comp_apply, UnramifiedSatakeParameter.rankinSelbergTensor,
        Equiv.symm_apply_apply]
  rw [hf]
  simpa [MvPolynomial.aeval_eq_eval] using
    (TauCeti.sum_aeval_schurPoly_mul_aeval_schurPoly (R := R) (S := R) A.eigenval B.eigenval k).symm

/-- Formal power-series Cauchy expansion of $L_{\mathrm{loc}}(X, A \otimes B)$. -/
theorem UnramifiedSatakeParameter.localEulerSeries_rankinSelbergTensor_eq_sum_schur {m n : ℕ}
    (A : UnramifiedSatakeParameter R m) (B : UnramifiedSatakeParameter R n) :
    (A.rankinSelbergTensor B).localEulerSeries =
      PowerSeries.mk fun k ↦
        ∑ μ : k.Partition,
          MvPolynomial.eval A.eigenval (TauCeti.schurPoly (Fin m) R μ) *
            MvPolynomial.eval B.eigenval (TauCeti.schurPoly (Fin n) R μ) := by
  ext k
  rw [PowerSeries.coeff_mk, ← A.primePowerCoeff_rankinSelbergTensor_eq_sum_schur B k]
  rfl

/-- Rank-$1$ multiplicativity $a(p^k, A \otimes B) = a(p^k, A) \cdot a(p^k, B)$. -/
theorem UnramifiedSatakeParameter.primePowerCoeff_rankinSelbergTensor_fin_one
    (A B : UnramifiedSatakeParameter R 1) (k : ℕ) :
    (A.rankinSelbergTensor B).primePowerCoeff k =
      A.primePowerCoeff k * B.primePowerCoeff k := by
  rw [(A.rankinSelbergTensor B).primePowerCoeff_eq_completeHomogEval,
    A.primePowerCoeff_eq_completeHomogEval, B.primePowerCoeff_eq_completeHomogEval,
    completeHomogEval_fin_one, completeHomogEval_fin_one, completeHomogEval_fin_one]
  rw [show (A.rankinSelbergTensor B).eigenval 0 = A.eigenval 0 * B.eigenval 0 by
    simp only [UnramifiedSatakeParameter.rankinSelbergTensor]
    rw [Subsingleton.elim (finProdFinEquiv.symm 0).1 0,
      Subsingleton.elim (finProdFinEquiv.symm 0).2 0], mul_pow]

private lemma completeHomogEval_fin_two_rec (α : Fin 2 → R) (m : ℕ) :
    completeHomogEval (m + 2) α =
      (α 0 + α 1) * completeHomogEval (m + 1) α - (α 0 * α 1) * completeHomogEval m α := by
  have hw := wronski_sum_range_elem_mul_complete (m + 2) α
  rw [ite_eq_right (by omega : m + 2 ≠ 0), Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_range_succ'] at hw
  have hrest : ∑ r ∈ Finset.range m,
      (-1 : R) ^ (r + 3) * elemSymmEval (r + 3) α * completeHomogEval (m + 2 - (r + 3)) α = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      rw [elemSymmEval_eq_zero_of_lt (by omega : 2 < r + 3), mul_zero, zero_mul]
  rw [hrest, zero_add] at hw
  have he1 : elemSymmEval 1 α = α 0 + α 1 := by rw [elemSymmEval_one, Fin.sum_univ_two]
  have he2 : elemSymmEval 2 α = α 0 * α 1 := by rw [elemSymmEval_top, Fin.prod_univ_two]
  simp only [pow_zero, elemSymmEval_zero, one_mul, Nat.sub_zero] at hw
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, he1, he2] at hw
  linear_combination hw

private lemma elemSymm_tensor_fin_two (A B : UnramifiedSatakeParameter R 2) :
    elemSymmEval 1 (A.rankinSelbergTensor B).eigenval =
      (A.eigenval 0 + A.eigenval 1) * (B.eigenval 0 + B.eigenval 1) ∧
    elemSymmEval 2 (A.rankinSelbergTensor B).eigenval =
      (A.eigenval 0 + A.eigenval 1) ^ 2 * (B.eigenval 0 * B.eigenval 1) +
        (A.eigenval 0 * A.eigenval 1) * (B.eigenval 0 + B.eigenval 1) ^ 2 -
        2 * (A.eigenval 0 * A.eigenval 1) * (B.eigenval 0 * B.eigenval 1) ∧
    elemSymmEval 3 (A.rankinSelbergTensor B).eigenval =
      (A.eigenval 0 * A.eigenval 1) * (B.eigenval 0 * B.eigenval 1) *
        (A.eigenval 0 + A.eigenval 1) * (B.eigenval 0 + B.eigenval 1) ∧
    elemSymmEval 4 (A.rankinSelbergTensor B).eigenval =
      (A.eigenval 0 * A.eigenval 1) ^ 2 * (B.eigenval 0 * B.eigenval 1) ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := TauCeti.esymm_fin_four (R := R)
  have hv0 : (A.rankinSelbergTensor B).eigenval 0 = A.eigenval 0 * B.eigenval 0 := rfl
  have hv1 : (A.rankinSelbergTensor B).eigenval 1 = A.eigenval 0 * B.eigenval 1 := rfl
  have hv2 : (A.rankinSelbergTensor B).eigenval 2 = A.eigenval 1 * B.eigenval 0 := rfl
  have hv3 : (A.rankinSelbergTensor B).eigenval 3 = A.eigenval 1 * B.eigenval 1 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [elemSymmEval_eq_eval_esymm, h1]
    simp only [map_add, MvPolynomial.eval_X, hv0, hv1, hv2, hv3]
    ring
  · rw [elemSymmEval_eq_eval_esymm, h2]
    simp only [map_add, map_mul, MvPolynomial.eval_X, hv0, hv1, hv2, hv3]
    ring
  · rw [elemSymmEval_eq_eval_esymm, h3]
    simp only [map_add, map_mul, MvPolynomial.eval_X, hv0, hv1, hv2, hv3]
    ring
  · rw [elemSymmEval_eq_eval_esymm, h4]
    simp only [map_mul, MvPolynomial.eval_X, hv0, hv1, hv2, hv3]
    ring

/-- Rank-$2$ Shimura--Rankin--Selberg formal power-series identity for $A, B$ of rank $2$. -/
theorem UnramifiedSatakeParameter.shimura_rankinSelberg_fin_two
    (A B : UnramifiedSatakeParameter R 2) :
    eulerReciprocalSeries (A.rankinSelbergTensor B).eigenval *
        PowerSeries.mk (fun k ↦ A.primePowerCoeff k * B.primePowerCoeff k) =
      1 - PowerSeries.C ((A.detUnit : R) * (B.detUnit : R)) * PowerSeries.X ^ 2 ∧
    PowerSeries.mk (fun k ↦ A.primePowerCoeff k * B.primePowerCoeff k) =
      (1 - PowerSeries.C ((A.detUnit : R) * (B.detUnit : R)) * PowerSeries.X ^ 2) *
        (A.rankinSelbergTensor B).localEulerSeries := by
  have hlhs : eulerReciprocalSeries (A.rankinSelbergTensor B).eigenval *
      PowerSeries.mk (fun k ↦ A.primePowerCoeff k * B.primePowerCoeff k) =
      1 - PowerSeries.C ((A.detUnit : R) * (B.detUnit : R)) * PowerSeries.X ^ 2 := by
    obtain ⟨he1, he2, he3, he4⟩ := elemSymm_tensor_fin_two A B
    have hdetA : (A.detUnit : R) = A.eigenval 0 * A.eigenval 1 :=
      A.val_detUnit.trans (Fin.prod_univ_two _)
    have hdetB : (B.detUnit : R) = B.eigenval 0 * B.eigenval 1 :=
      B.val_detUnit.trans (Fin.prod_univ_two _)
    have hA0 := completeHomogEval_zero A.eigenval
    have hB0 := completeHomogEval_zero B.eigenval
    have hA1 := (completeHomogEval_one A.eigenval).trans (Fin.sum_univ_two _)
    have hB1 := (completeHomogEval_one B.eigenval).trans (Fin.sum_univ_two _)
    ext m
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp_rw [coeff_eulerReciprocalSeries, PowerSeries.coeff_mk,
      UnramifiedSatakeParameter.primePowerCoeff_eq_completeHomogEval]
    rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      hdetA, hdetB]
    rcases m with _ | _ | _ | _ | k
    · simp [hA0, hB0]
    · simp [Finset.sum_range_succ, hA0, hB0, hA1, hB1, he1]
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, elemSymmEval_zero, one_mul, ↓reduceIte, show ¬(2 : ℕ) = 0 by omega, zero_sub]
      rw [completeHomogEval_fin_two_rec A.eigenval 0, completeHomogEval_fin_two_rec B.eigenval 0,
        hA0, hB0, hA1, hB1, he1, he2]
      ring
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, elemSymmEval_zero, one_mul, show ¬(3 : ℕ) = 0 by omega,
        show ¬(3 : ℕ) = 2 by omega, ↓reduceIte, mul_zero, sub_zero]
      rw [completeHomogEval_fin_two_rec A.eigenval 1, completeHomogEval_fin_two_rec B.eigenval 1,
        completeHomogEval_fin_two_rec A.eigenval 0, completeHomogEval_fin_two_rec B.eigenval 0,
        hA0, hB0, hA1, hB1, he1, he2, he3]
      ring
    · rw [← Finset.sum_subset (s₁ := Finset.range 5) (Finset.range_subset_range.mpr (by omega))
        fun r _ hr5 ↦ by
          rw [Finset.mem_range] at hr5
          rw [elemSymmEval_eq_zero_of_lt (by omega : 2 * 2 < r), mul_zero, zero_mul]]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, elemSymmEval_zero, one_mul, show ¬(k + 4 = 0) by omega,
        show ¬(k + 4 = 2) by omega, ↓reduceIte, mul_zero, sub_zero, Nat.sub_zero]
      rw [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
        show k + 4 - 3 = k + 1 by omega, show k + 4 - 4 = k by omega,
        completeHomogEval_fin_two_rec A.eigenval (k + 2),
        completeHomogEval_fin_two_rec B.eigenval (k + 2),
        completeHomogEval_fin_two_rec A.eigenval (k + 1),
        completeHomogEval_fin_two_rec B.eigenval (k + 1),
        completeHomogEval_fin_two_rec A.eigenval k,
        completeHomogEval_fin_two_rec B.eigenval k, he1, he2, he3, he4]
      ring
  refine ⟨hlhs, ?_⟩
  calc
    PowerSeries.mk (fun k ↦ A.primePowerCoeff k * B.primePowerCoeff k)
        = PowerSeries.mk (fun k ↦ A.primePowerCoeff k * B.primePowerCoeff k) *
            (eulerReciprocalSeries (A.rankinSelbergTensor B).eigenval *
              (A.rankinSelbergTensor B).localEulerSeries) := by
          rw [(A.rankinSelbergTensor B).eulerReciprocalSeries_mul_localEulerSeries, mul_one]
    _ = (eulerReciprocalSeries (A.rankinSelbergTensor B).eigenval *
          PowerSeries.mk (fun k ↦ A.primePowerCoeff k * B.primePowerCoeff k)) *
          (A.rankinSelbergTensor B).localEulerSeries := by ring
    _ = (1 - PowerSeries.C ((A.detUnit : R) * (B.detUnit : R)) * PowerSeries.X ^ 2) *
          (A.rankinSelbergTensor B).localEulerSeries := by rw [hlhs]

/-- Second-degree non-multiplicativity identity $h_1(\alpha)^2 - h_2(\alpha) = e_2(\alpha)$. -/
theorem completeHomogEval_one_sq_sub_two {n : ℕ} (α : Fin n → R) :
    completeHomogEval 1 α ^ 2 - completeHomogEval 2 α = elemSymmEval 2 α := by
  have hw := wronski_sum_range_elem_mul_complete 2 α
  rw [ite_eq_right (by omega : (2 : ℕ) ≠ 0), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hw
  simp only [pow_zero, elemSymmEval_zero, one_mul, Nat.sub_zero, Nat.sub_self,
    completeHomogEval_zero, mul_one, show 2 - 1 = 1 by omega] at hw
  rw [show elemSymmEval 1 α = completeHomogEval 1 α by rw [elemSymmEval_one, completeHomogEval_one]]
    at hw
  linear_combination -hw

/-- Sharpness of multiplicativity: $h_2(\alpha) \ne h_1(\alpha)^2$ when $e_2(\alpha) \ne 0$. -/
theorem completeHomogEval_two_ne_sq_of_elemSymmEval_two_ne_zero {n : ℕ} {α : Fin n → R}
    (h2 : elemSymmEval 2 α ≠ 0) :
    completeHomogEval 2 α ≠ completeHomogEval 1 α ^ 2 := fun heq ↦
  h2 (by rw [← completeHomogEval_one_sq_sub_two α, heq, sub_self])

end SatakeRing

private lemma completeHomogEval_eq_rec {R : Type u} [CommSemiring R] {n : ℕ} (k : ℕ)
    (α : Fin n → R) : completeHomogEval k α = completeHomogRec k α :=
  (completeHomogRec_eq_completeHomogEval k α).symm

/-- Concrete rank-$2$ unimodular Satake parameter $(1, -1)$ over $\mathbb{Z}$. -/
@[expose] def unimodularRankTwoZ : UnramifiedSatakeParameter ℤ 2 :=
  ⟨![1, -1], -1, (by norm_num : (-1 : ℤ) = 1 * (-1)).trans (Fin.prod_univ_two ![1, -1]).symm⟩

/-- Concrete rank-$2$ Satake parameter $(2, 3)$ over $\mathbb{Q}$ ($\det = 6$). -/
@[expose] def diagonalRankTwoQ : UnramifiedSatakeParameter ℚ 2 :=
  ⟨![2, 3], Units.mk0 6 (by norm_num),
    (by norm_num : (6 : ℚ) = 2 * 3).trans (Fin.prod_univ_two ![2, 3]).symm⟩

/-- Concrete rank-$3$ unimodular Satake parameter $(1, -1, 1)$ over $\mathbb{Z}$. -/
@[expose] def unimodularRankThreeZ : UnramifiedSatakeParameter ℤ 3 :=
  ⟨![1, -1, 1], -1,
    (by norm_num : (-1 : ℤ) = 1 * (-1) * 1).trans (Fin.prod_univ_three ![1, -1, 1]).symm⟩

/-- Concrete rank-$3$ Satake parameter $(1, 2, 3)$ over $\mathbb{Q}$ ($\det = 6$). -/
@[expose] def diagonalRankThreeQ : UnramifiedSatakeParameter ℚ 3 :=
  ⟨![1, 2, 3], Units.mk0 6 (by norm_num),
    (by norm_num : (6 : ℚ) = 1 * 2 * 3).trans (Fin.prod_univ_three ![1, 2, 3]).symm⟩

/-- Evaluation $a(p^2, (1, -1)) = 1$ on `unimodularRankTwoZ`. -/
theorem primePowerCoeff_unimodularRankTwoZ_two : unimodularRankTwoZ.primePowerCoeff 2 = 1 := by
  rw [unimodularRankTwoZ.primePowerCoeff_eq_completeHomogEval, completeHomogEval_eq_rec]
  simp [completeHomogRec, unimodularRankTwoZ]

/-- Evaluation $a(p^2, (2, 3)) = 19$ on `diagonalRankTwoQ`. -/
theorem primePowerCoeff_diagonalRankTwoQ_two : diagonalRankTwoQ.primePowerCoeff 2 = 19 := by
  rw [diagonalRankTwoQ.primePowerCoeff_eq_completeHomogEval, completeHomogEval_eq_rec]
  simp [completeHomogRec, diagonalRankTwoQ]
  norm_num

/-- Evaluation $a(p^2, (1, 2, 3)) = 25$ on `diagonalRankThreeQ`. -/
theorem primePowerCoeff_diagonalRankThreeQ_two : diagonalRankThreeQ.primePowerCoeff 2 = 25 := by
  rw [diagonalRankThreeQ.primePowerCoeff_eq_completeHomogEval, completeHomogEval_eq_rec]
  simp [completeHomogRec, diagonalRankThreeQ]
  norm_num

/-- Concrete failure of strict multiplicativity $a(p^2, (2, 3)) \ne a(p, (2, 3))^2$. -/
theorem primePowerCoeff_two_ne_sq_diagonalRankTwoQ :
    diagonalRankTwoQ.primePowerCoeff 2 ≠ diagonalRankTwoQ.primePowerCoeff 1 ^ 2 := by
  rw [primePowerCoeff_diagonalRankTwoQ_two,
    diagonalRankTwoQ.primePowerCoeff_eq_completeHomogEval, completeHomogEval_eq_rec]
  simp [completeHomogRec, diagonalRankTwoQ]
  norm_num

/-- Companion rank-$2$ Satake parameter $(1, 4)$ over $\mathbb{Q}$ ($\det = 4$). -/
@[expose] def satakeRankTwoAltQ : UnramifiedSatakeParameter ℚ 2 :=
  ⟨![1, 4], Units.mk0 4 (by norm_num), (by norm_num : (4 : ℚ) = 1 * 4).trans
    (Fin.prod_univ_two ![1, 4]).symm⟩

/-- Rank-$2$ degree-truncation sharpness: $(2, 3)$ and $(1, 4)$ agree on $a(p^1, \cdot)$, yet
differ at $p^2$ and have distinct local Euler series. -/
theorem rank_two_satake_eq_h1_ne_localEulerSeries :
    (∀ k : ℕ, 1 ≤ k → k ≤ 1 →
      diagonalRankTwoQ.primePowerCoeff k = satakeRankTwoAltQ.primePowerCoeff k) ∧
    diagonalRankTwoQ.primePowerCoeff 2 ≠ satakeRankTwoAltQ.primePowerCoeff 2 ∧
    diagonalRankTwoQ.localEulerSeries ≠ satakeRankTwoAltQ.localEulerSeries := by
  have hne2 : diagonalRankTwoQ.primePowerCoeff 2 ≠ satakeRankTwoAltQ.primePowerCoeff 2 := by
    rw [primePowerCoeff_diagonalRankTwoQ_two,
      satakeRankTwoAltQ.primePowerCoeff_eq_completeHomogEval, completeHomogEval_eq_rec]
    simp [completeHomogRec, satakeRankTwoAltQ]
    norm_num
  refine ⟨fun k hk1 hkle ↦ ?_, hne2, fun hser ↦ hne2 (congrArg (PowerSeries.coeff 2) hser)⟩
  obtain rfl : k = 1 := by omega
  rw [diagonalRankTwoQ.primePowerCoeff_eq_completeHomogEval,
    satakeRankTwoAltQ.primePowerCoeff_eq_completeHomogEval,
    completeHomogEval_eq_rec, completeHomogEval_eq_rec]
  simp [completeHomogRec, diagonalRankTwoQ, satakeRankTwoAltQ]
  norm_num

/-- First regular rank-$3$ Satake parameter $(1, 16, 25)$ over $\mathbb{Q}$ ($\det = 400$). -/
@[expose] def satakeRankThreePairOneQ : UnramifiedSatakeParameter ℚ 3 :=
  ⟨![1, 16, 25], Units.mk0 400 (by norm_num), (by norm_num : (400 : ℚ) = 1 * 16 * 25).trans
    (Fin.prod_univ_three ![1, 16, 25]).symm⟩

/-- Second regular rank-$3$ Satake parameter $(3, 12, 27)$ over $\mathbb{Q}$ ($\det = 972$). -/
@[expose] def satakeRankThreePairTwoQ : UnramifiedSatakeParameter ℚ 3 :=
  ⟨![3, 12, 27], Units.mk0 972 (by norm_num), (by norm_num : (972 : ℚ) = 3 * 12 * 27).trans
    (Fin.prod_univ_three ![3, 12, 27]).symm⟩

/-- Rank-$3$ degree-truncation sharpness: $(1, 16, 25)$ and $(3, 12, 27)$ agree on $a(p^k, \cdot)$
for $1 \le k \le 2$, yet differ at $p^3$ and have distinct local Euler series. -/
theorem rank_three_satake_eq_h1_h2_ne_localEulerSeries :
    (∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      satakeRankThreePairOneQ.primePowerCoeff k = satakeRankThreePairTwoQ.primePowerCoeff k) ∧
    satakeRankThreePairOneQ.primePowerCoeff 3 ≠ satakeRankThreePairTwoQ.primePowerCoeff 3 ∧
    satakeRankThreePairOneQ.localEulerSeries ≠ satakeRankThreePairTwoQ.localEulerSeries := by
  have hne3 : satakeRankThreePairOneQ.primePowerCoeff 3 ≠
      satakeRankThreePairTwoQ.primePowerCoeff 3 := by
    rw [satakeRankThreePairOneQ.primePowerCoeff_eq_completeHomogEval,
      satakeRankThreePairTwoQ.primePowerCoeff_eq_completeHomogEval,
      completeHomogEval_eq_rec, completeHomogEval_eq_rec]
    simp [completeHomogRec, satakeRankThreePairOneQ, satakeRankThreePairTwoQ]
    norm_num
  refine ⟨fun k hk1 hk2 ↦ ?_, hne3, fun hser ↦ hne3 (congrArg (PowerSeries.coeff 3) hser)⟩
  rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
  · rw [satakeRankThreePairOneQ.primePowerCoeff_eq_completeHomogEval,
      satakeRankThreePairTwoQ.primePowerCoeff_eq_completeHomogEval,
      completeHomogEval_eq_rec, completeHomogEval_eq_rec]
    simp [completeHomogRec, satakeRankThreePairOneQ, satakeRankThreePairTwoQ]
    norm_num
  · rw [satakeRankThreePairOneQ.primePowerCoeff_eq_completeHomogEval,
      satakeRankThreePairTwoQ.primePowerCoeff_eq_completeHomogEval,
      completeHomogEval_eq_rec, completeHomogEval_eq_rec]
    simp [completeHomogRec, satakeRankThreePairOneQ, satakeRankThreePairTwoQ]
    norm_num

end UnramifiedSatake

end PaperLib.Algebra.SymmetricFunctions
