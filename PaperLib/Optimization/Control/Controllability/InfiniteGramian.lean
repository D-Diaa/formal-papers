/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.Controllability.Gramian
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Infinite-Horizon Discrete-Time Controllability Gramian

This module defines the infinite-horizon discrete-time controllability Gramian
`Matrix.steinControllabilityGramian A B := Matrix.steinSeries Aᵀ (B * Bᵀ)` for a state-input
matrix pair `(A, B)` over `ℝ`, establishes convergence of the finite-horizon Gramians
`Matrix.controllabilityGramian A B N` as `N → ∞` under Schur stability (`A.IsSchurStable`),
proves that `steinControllabilityGramian A B` solves the discrete-time controllability Lyapunov
equation `W - A * W * Aᵀ = B * Bᵀ`, establishes symmetry, positive semidefiniteness, positive
definiteness under controllability, and proves congruence covariance under invertible state-space
coordinate transformations `(A, B) ↦ (P⁻¹ * A * P, P⁻¹ * B)`. All results in this module are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Matrix.steinControllabilityGramian`, `Matrix.steinControllabilityGramian_def`,
  `Matrix.steinControllabilityGramian_eq_tsum`: the infinite-horizon controllability Gramian
  defined via `Matrix.steinSeries` and its series expansion.

## Main results

* `Matrix.IsSchurStable.summable_steinControllabilityGramian`,
  `Matrix.IsSchurStable.hasSum_steinControllabilityGramian`,
  `Matrix.IsSchurStable.tendsto_controllabilityGramian_atTop`: unconditional summability and
  finite-horizon convergence of `Matrix.controllabilityGramian` under Schur stability.
* `Matrix.IsSchurStable.steinControllabilityGramian_lyapunov`,
  `Matrix.IsSchurStable.isSymm_steinControllabilityGramian`,
  `Matrix.IsSchurStable.posSemidef_steinControllabilityGramian`,
  `Matrix.IsSchurStable.posDef_steinControllabilityGramian_of_isControllable`: discrete-time
  Lyapunov identity, symmetry, positive semidefiniteness, and positive definiteness under
  controllability.
* `Matrix.IsSchurStable.steinControllabilityGramian_conj`: congruence covariance under similarity
  transformations.
* `Matrix.exists_steinControllabilityGramian_witness_finTwo`: concrete `1 × 1` realization witness.

## References

* P. Stein, *Some general theorems on iterants*, J. Res. Nat. Bur. Standards **48** (1952),
  82–83, `doi:10.6028/jres.048.010`.
* T. Kailath, *Linear Systems*, Prentice-Hall, Englewood Cliffs, NJ, 1980, ISBN 0-13-536961-4.
* J. Zabczyk, *Mathematical Control Theory*, 2nd ed., Birkhäuser Boston, 2020,
  `doi:10.1007/978-0-8176-4733-9`.
* D. A. Bini, B. Iannazzo, and B. Meini, *Numerical Solution of Algebraic Riccati Equations*,
  SIAM, Philadelphia, PA, 2011, `doi:10.1137/1.9781611972092`.

## Tags

control theory, controllability Gramian, Stein series, discrete Lyapunov equation, Schur stability
-/

public section

namespace Matrix

section InfiniteGramian

open Filter Topology

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

private lemma steinSeries_transpose_term_eq (A : Matrix n n ℝ) (B : Matrix n m ℝ) (k : ℕ) :
    (Aᵀᵀ ^ k) * (B * Bᵀ) * (Aᵀ ^ k) = (A ^ k * B) * (A ^ k * B)ᵀ := by
  rw [transpose_transpose, Matrix.transpose_mul, Matrix.transpose_pow, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]

private lemma conj_pow_eq {P Q : Matrix n n ℝ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (A : Matrix n n ℝ) (k : ℕ) :
    (Q * A * P) ^ k = Q * A ^ k * P := by
  induction k with
  | zero => simp [hQP]
  | succ k ih =>
    calc (Q * A * P) ^ (k + 1)
        = (Q * A * P) ^ k * (Q * A * P) := pow_succ _ k
      _ = (Q * A ^ k * P) * (Q * A * P) := by rw [ih]
      _ = Q * A ^ k * (P * Q) * A * P := by simp only [Matrix.mul_assoc]
      _ = Q * A ^ (k + 1) * P := by
        rw [hPQ]
        simp only [Matrix.mul_one, pow_succ, Matrix.mul_assoc]

private lemma isSchurStable_conj {A P Q : Matrix n n ℝ} (hA : A.IsSchurStable)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    (Q * A * P).IsSchurStable := by
  rw [isSchurStable_iff] at hA ⊢
  have hcont : Continuous (fun M : Matrix n n ℝ ↦ Q * M * P) := by fun_prop
  have hlim : Tendsto (fun k : ℕ ↦ Q * A ^ k * P) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hcont.tendsto 0).comp hA
  exact hlim.congr fun k ↦ (conj_pow_eq hPQ hQP A k).symm

/-- The infinite-horizon discrete-time controllability Gramian
$W_\infty(A, B) = \sum_{k=0}^\infty (A^k B)(A^k B)^\top$, realized via `Matrix.steinSeries`. -/
@[expose] noncomputable def steinControllabilityGramian (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    Matrix n n ℝ :=
  steinSeries Aᵀ (B * Bᵀ)

/-- Definitional equation for `Matrix.steinControllabilityGramian`. -/
theorem steinControllabilityGramian_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    steinControllabilityGramian A B = steinSeries Aᵀ (B * Bᵀ) :=
  rfl

/-- Series expansion $W_\infty(A, B) = \sum_{k=0}^\infty (A^k B)(A^k B)^\top$. -/
theorem steinControllabilityGramian_eq_tsum (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    steinControllabilityGramian A B = ∑' k : ℕ, (A ^ k * B) * (A ^ k * B)ᵀ := by
  rw [steinControllabilityGramian_def, steinSeries_def]
  congr 1
  funext k
  exact steinSeries_transpose_term_eq A B k

/-- Summability of the controllability Gramian terms $(A^k B)(A^k B)^\top$ when `A` is Schur
stable. -/
theorem IsSchurStable.summable_steinControllabilityGramian {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) (B : Matrix n m ℝ) :
    Summable (fun k : ℕ ↦ (A ^ k * B) * (A ^ k * B)ᵀ) :=
  (hA.transpose.summable_steinSeries (B * Bᵀ)).congr (steinSeries_transpose_term_eq A B)

/-- `HasSum` convergence of `(A^k B)(A^k B)ᵀ` to `steinControllabilityGramian A B` under
Schur stability. -/
theorem IsSchurStable.hasSum_steinControllabilityGramian {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) (B : Matrix n m ℝ) :
    HasSum (fun k : ℕ ↦ (A ^ k * B) * (A ^ k * B)ᵀ) (steinControllabilityGramian A B) := by
  rw [steinControllabilityGramian_eq_tsum]
  exact (hA.summable_steinControllabilityGramian B).hasSum

/-- Convergence of the finite-horizon controllability Gramians `controllabilityGramian A B N` to
`steinControllabilityGramian A B` as `N → ∞` when `A` is Schur stable. -/
theorem IsSchurStable.tendsto_controllabilityGramian_atTop {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) (B : Matrix n m ℝ) :
    Tendsto (fun N : ℕ ↦ controllabilityGramian A B N) atTop
      (𝓝 (steinControllabilityGramian A B)) := by
  simpa [controllabilityGramian_def] using
    (hA.hasSum_steinControllabilityGramian B).tendsto_sum_nat

/-- Discrete-time controllability Lyapunov equation
$W_\infty(A, B) - A W_\infty(A, B) A^\top = B B^\top$ under Schur stability. -/
theorem IsSchurStable.steinControllabilityGramian_lyapunov {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) (B : Matrix n m ℝ) :
    steinControllabilityGramian A B - A * steinControllabilityGramian A B * Aᵀ = B * Bᵀ := by
  have hstein := hA.transpose.steinLinearMap_steinSeries (B * Bᵀ)
  simpa [steinControllabilityGramian_def, steinLinearMap_apply, transpose_transpose] using hstein

/-- Symmetry of `steinControllabilityGramian A B` under Schur stability. -/
theorem IsSchurStable.isSymm_steinControllabilityGramian {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) (B : Matrix n m ℝ) :
    (steinControllabilityGramian A B).IsSymm :=
  hA.transpose.isSymm_steinSeries (by simp [Matrix.IsSymm, Matrix.transpose_mul])

/-- Positive semidefiniteness of `steinControllabilityGramian A B` under Schur stability. -/
theorem IsSchurStable.posSemidef_steinControllabilityGramian {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) (B : Matrix n m ℝ) :
    (steinControllabilityGramian A B).PosSemidef := by
  have hBB : (B * Bᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose B
  exact hA.transpose.posSemidef_steinSeries hBB

/-- Positive definiteness of `steinControllabilityGramian A B` for any Schur-stable
controllable pair `(A, B)`. -/
theorem IsSchurStable.posDef_steinControllabilityGramian_of_isControllable {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) {B : Matrix n m ℝ} (hctrl : IsControllable A B) :
    (steinControllabilityGramian A B).PosDef := by
  -- Step 1: The `|n|`-step finite-horizon Gramian is positive definite by controllability.
  have hN : (controllabilityGramian A B (Fintype.card n)).PosDef :=
    isControllable_iff_posDef_controllabilityGramian_card.mp hctrl
  -- Step 2: Telescoping the Stein Lyapunov identity identifies the tail remainder as
  -- `A ^ |n| * W_∞(A, B) * (A ^ |n|)ᵀ`, which is positive semidefinite.
  have htele := sum_conj_steinLinearMap Aᵀ (steinControllabilityGramian A B) (Fintype.card n)
  have hlyap : Aᵀ.steinLinearMap (steinControllabilityGramian A B) = B * Bᵀ := by
    simpa [steinLinearMap_apply, transpose_transpose] using
      hA.steinControllabilityGramian_lyapunov B
  have hsum_eq :
      controllabilityGramian A B (Fintype.card n) =
        steinControllabilityGramian A B -
          A ^ Fintype.card n * steinControllabilityGramian A B * (A ^ Fintype.card n)ᵀ := by
    rw [controllabilityGramian_def]
    calc ∑ k ∈ Finset.range (Fintype.card n), (A ^ k * B) * (A ^ k * B)ᵀ
        = ∑ k ∈ Finset.range (Fintype.card n),
            (Aᵀᵀ ^ k) * Aᵀ.steinLinearMap (steinControllabilityGramian A B) * (Aᵀ ^ k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hlyap, steinSeries_transpose_term_eq]
      _ = steinControllabilityGramian A B -
            (Aᵀᵀ ^ Fintype.card n) * steinControllabilityGramian A B * (Aᵀ ^ Fintype.card n) :=
          htele
      _ = steinControllabilityGramian A B -
            A ^ Fintype.card n * steinControllabilityGramian A B * (A ^ Fintype.card n)ᵀ := by
          rw [transpose_transpose, Matrix.transpose_pow]
  have hsub :
      (steinControllabilityGramian A B -
        controllabilityGramian A B (Fintype.card n)).PosSemidef := by
    have hrem :
        steinControllabilityGramian A B - controllabilityGramian A B (Fintype.card n) =
          A ^ Fintype.card n * steinControllabilityGramian A B *
            (A ^ Fintype.card n).conjTranspose := by
      rw [hsum_eq, sub_sub_cancel, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hrem]
    exact (hA.posSemidef_steinControllabilityGramian B).mul_mul_conjTranspose_same
      (A ^ Fintype.card n)
  exact posDef_of_posDef_of_posSemidef_sub hN hsub

/-- State-space similarity congruence for the infinite-horizon controllability Gramian: for any
mutually inverse matrices `P, Q : Matrix n n ℝ` (`P * Q = 1` and `Q * P = 1`),
`W_∞(Q * A * P, Q * B) = Q * W_∞(A, B) * Qᵀ`. -/
theorem IsSchurStable.steinControllabilityGramian_conj {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) (B : Matrix n m ℝ) {P Q : Matrix n n ℝ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    steinControllabilityGramian (Q * A * P) (Q * B) =
      Q * steinControllabilityGramian A B * Qᵀ := by
  -- Step 1: Similarity preserves Schur stability and conjugates matrix powers.
  have hA_conj : (Q * A * P).IsSchurStable := isSchurStable_conj hA hPQ hQP
  -- Step 2: Map the convergent series for `(A, B)` under `M ↦ Q * M * Qᵀ`.
  have hmul_left : Continuous (fun M : Matrix n n ℝ ↦ Q * M) := by fun_prop
  have hmul_right : Continuous (fun M : Matrix n n ℝ ↦ M * Qᵀ) := by fun_prop
  have hcont : Continuous (fun M : Matrix n n ℝ ↦ Q * M * Qᵀ) := hmul_right.comp hmul_left
  have hmap :=
    (hA.hasSum_steinControllabilityGramian B).map
      (LinearMap.mulRight ℝ Qᵀ ∘ₗ LinearMap.mulLeft ℝ Q) hcont
  -- Step 3: Match each mapped summand with the `(Q * A * P, Q * B)` Gramian term.
  have hterm : ∀ k : ℕ,
      (LinearMap.mulRight ℝ Qᵀ ∘ₗ LinearMap.mulLeft ℝ Q) ((A ^ k * B) * (A ^ k * B)ᵀ) =
        (((Q * A * P) ^ k * (Q * B)) * ((Q * A * P) ^ k * (Q * B))ᵀ) := by
    intro k
    have hPB : P * (Q * B) = B := by rw [← Matrix.mul_assoc, hPQ, Matrix.one_mul]
    have hL : (Q * A * P) ^ k * (Q * B) = Q * (A ^ k * B) := by
      rw [conj_pow_eq hPQ hQP A k, Matrix.mul_assoc, Matrix.mul_assoc, hPB]
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply, hL, Matrix.transpose_mul]
    rw [Matrix.mul_assoc Q, Matrix.mul_assoc (A ^ k * B), ← Matrix.mul_assoc Q]
  exact (hA_conj.hasSum_steinControllabilityGramian (Q * B)).unique
    (hmap.congr_fun fun k ↦ (hterm k).symm)

end InfiniteGramian

/-! ### Concrete scalar witness -/

section Witnesses

/-- Concrete `1 × 1` witness for `Matrix.steinControllabilityGramian`: for `A = diag(1 / 2)`
and `B = 1`, `W_∞(A, B) = diag(4 / 3)` solves `W - A W Aᵀ = B Bᵀ`. -/
theorem exists_steinControllabilityGramian_witness_finTwo :
    let A : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    A.IsSchurStable ∧
      steinControllabilityGramian A B = (4 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro A B
  have hA : A.IsSchurStable := isSchurStable_smul_one (by norm_num)
  refine ⟨hA, ?_⟩
  have hlyap := hA.steinControllabilityGramian_lyapunov B
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim i 0
  obtain rfl : j = 0 := Subsingleton.elim j 0
  have h00 := congr_fun (congr_fun hlyap 0) 0
  simp only [A, B, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.transpose_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    ↓reduceIte, smul_eq_mul, mul_one] at h00 ⊢
  linarith

end Witnesses

end Matrix
