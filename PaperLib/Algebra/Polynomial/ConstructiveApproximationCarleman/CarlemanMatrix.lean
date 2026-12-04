/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.RingTheory.PowerSeries.Substitution

import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Carleman Matrices and Algebraic Linearization of Formal Power Series Composition

This module develops Carleman coefficients and order-$N$ truncated Carleman matrices for univariate
formal power series `f : R⟦X⟧`:

- Carleman coefficients (`PaperLib.PowerSeries.carlemanCoeff`) and order-$N$ truncated Carleman
  matrices (`PaperLib.PowerSeries.carlemanMatrix`) over any commutative semiring `R`, together with
  elementary row and identity-series evaluations (`PaperLib.PowerSeries.carlemanCoeff_zero_left`,
  `PaperLib.PowerSeries.carlemanCoeff_one_left`, `PaperLib.PowerSeries.carlemanCoeff_X`,
  `PaperLib.PowerSeries.carlemanMatrix_X`).
- Truncation invariance below degree `N` (`PaperLib.PowerSeries.carlemanCoeff_congr_of_lt`,
  `PaperLib.PowerSeries.carlemanMatrix_congr`, `PaperLib.PowerSeries.carlemanMatrix_eq_of_trunc_eq`,
  `PaperLib.PowerSeries.carlemanMatrix_coe_trunc`) and row-vector polynomial evaluation and formal
  substitution (`PaperLib.PowerSeries.vecMul_carlemanMatrix_apply`,
  `PaperLib.PowerSeries.subst_coe_eq_sum_fin_of_degree_lt`,
  `PaperLib.PowerSeries.vecMul_carlemanMatrix_eq_coeff_subst`).
- Upper triangularity, geometric-progression diagonal entries, determinants, and matrix-unit
  characterizations when `constantCoeff f = 0` (`PaperLib.PowerSeries.carlemanCoeff_eq_zero_of_lt`,
  `PaperLib.PowerSeries.carlemanCoeff_diag`,
  `PaperLib.PowerSeries.isUpperTriangular_carlemanMatrix`,
  `PaperLib.PowerSeries.det_carlemanMatrix_eq_prod`, `PaperLib.PowerSeries.det_carlemanMatrix`,
  `PaperLib.PowerSeries.isUnit_carlemanMatrix_iff`).
- Carleman's covariant composition law translating formal substitution into Cauchy convolution and
  `N × N` matrix multiplication (`PaperLib.PowerSeries.carlemanCoeff_subst`,
  `PaperLib.PowerSeries.carlemanMatrix_subst`), formal compositional iterates
  (`PaperLib.PowerSeries.substIter`, `PaperLib.PowerSeries.constantCoeff_substIter_eq_zero`,
  `PaperLib.PowerSeries.carlemanMatrix_substIter`), and two-sided compositional inverses
  (`PaperLib.PowerSeries.carlemanMatrix_mul_eq_one_of_subst_eq_X`).
- Integral separation witnesses over `ℤ⟦X⟧` at order `N = 3`
  (`PaperLib.PowerSeries.carlemanMatrix_three_X_add_X_sq`,
  `PaperLib.PowerSeries.carlemanMatrix_three_two_mul_X_add_X_sq`,
  `PaperLib.PowerSeries.not_isUpperTriangular_carlemanMatrix_three_one_add_X`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.PowerSeries.carlemanCoeff`: the `(j, k)`-Carleman coefficient `[X^k](f^j)` of
  `f : R⟦X⟧`.
- `PaperLib.PowerSeries.carlemanMatrix`: the `N × N` truncated Carleman matrix `C_{f, N}` in
  `Matrix (Fin N) (Fin N) R`.
- `PaperLib.PowerSeries.substIter`: the `n`-th formal compositional iterate of `f : R⟦X⟧`.

## Main results

- `PaperLib.PowerSeries.carlemanMatrix_coe_trunc`: truncation invariance
  `carlemanMatrix N (trunc N f) = carlemanMatrix N f`.
- `PaperLib.PowerSeries.vecMul_carlemanMatrix_eq_coeff_subst`: row-vector action computing
  `coeff k (subst f p)` for polynomials `p : R[X]` of degree `< N`.
- `PaperLib.PowerSeries.isUpperTriangular_carlemanMatrix`,
  `PaperLib.PowerSeries.det_carlemanMatrix`, `PaperLib.PowerSeries.isUnit_carlemanMatrix_iff`:
  upper triangularity, determinant formula `(coeff 1 f) ^ (N * (N - 1) / 2)`, and invertibility
  criterion when `constantCoeff f = 0`.
- `PaperLib.PowerSeries.carlemanCoeff_subst`, `PaperLib.PowerSeries.carlemanMatrix_subst`:
  covariant composition law
  `carlemanMatrix N (subst g f) = carlemanMatrix N f * carlemanMatrix N g`.
- `PaperLib.PowerSeries.carlemanMatrix_substIter`,
  `PaperLib.PowerSeries.carlemanMatrix_mul_eq_one_of_subst_eq_X`: matrix powers for formal
  compositional iterates and two-sided inverses for compositional inverses.

## References

* [P. Doubilet, G.-C. Rota, and R. Stanley, *On the foundations of combinatorial theory. VI. The
  idea of generating function*][doubilet_rota_stanley_vi] (1972), Proceedings of the Sixth Berkeley
  Symposium on Mathematical Statistics and Probability, Vol. II: Probability theory, 267--318,
  Sections 2--4, MR403987.
* [N. Bourbaki, *Algebra. II. Chapters 4--7*][bourbaki1981] (1990), Elements of Mathematics, Ch. IV,
  Section 4, ISBN 3-540-19375-8, MR1080964.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. IV, Section 9; Ch.
  XIII, Sections 1--4, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

Carleman matrix, formal power series, composition, iteration, upper triangular matrix
-/

public section

open scoped Polynomial PowerSeries Matrix
open PowerSeries

namespace PaperLib.PowerSeries

section Semiring

variable {R : Type*} [CommSemiring R]

/-- For a formal power series $f \in R\llbracket X \rrbracket$ over a commutative semiring $R$ and
indices $j, k \in \mathbb{N}$, the $(j, k)$-Carleman coefficient $C_f(j, k)$ is the degree-$k$
coefficient $[X^k](f^j)$ of the $j$-th formal power of $f$. -/
noncomputable def carlemanCoeff (f : R⟦X⟧) (j k : ℕ) : R :=
  coeff k (f ^ j)

/-- Definitional unfolding of `PaperLib.PowerSeries.carlemanCoeff` as $[X^k](f^j)$. -/
lemma carlemanCoeff_def (f : R⟦X⟧) (j k : ℕ) :
    carlemanCoeff f j k = coeff k (f ^ j) := by
  rfl

/-- The zeroth row of the Carleman array is the Kronecker delta $C_f(0, k) = \delta_{0, k}$. -/
@[simp, grind =]
lemma carlemanCoeff_zero_left (f : R⟦X⟧) (k : ℕ) :
    carlemanCoeff f 0 k = if k = 0 then 1 else 0 := by
  rw [carlemanCoeff_def, pow_zero, coeff_one]

/-- The $(0, 0)$-Carleman coefficient of any formal power series is $1$. -/
lemma carlemanCoeff_zero_zero (f : R⟦X⟧) :
    carlemanCoeff f 0 0 = 1 := by
  simp only [carlemanCoeff_zero_left, ↓reduceIte]

/-- For every $k \in \mathbb{N}$, the $(0, k + 1)$-Carleman coefficient vanishes. -/
lemma carlemanCoeff_zero_succ (f : R⟦X⟧) (k : ℕ) :
    carlemanCoeff f 0 (k + 1) = 0 := by
  simp only [carlemanCoeff_zero_left, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]

/-- The first row of the Carleman array recovers the coefficients $C_f(1, k) = [X^k] f$. -/
@[simp, grind =]
lemma carlemanCoeff_one_left (f : R⟦X⟧) (k : ℕ) :
    carlemanCoeff f 1 k = coeff k f := by
  rw [carlemanCoeff_def, pow_one]

/-- The zeroth column of the Carleman array consists of powers of the constant coefficient:
$C_f(j, 0) = ([X^0] f)^j$. -/
lemma carlemanCoeff_zero_right (f : R⟦X⟧) (j : ℕ) :
    carlemanCoeff f j 0 = (constantCoeff f) ^ j := by
  rw [carlemanCoeff_def, coeff_zero_eq_constantCoeff, map_pow]

/-- The Carleman coefficients of the identity series $X \in R\llbracket X \rrbracket$ form the
Kronecker delta $C_X(j, k) = \delta_{j, k}$. -/
@[simp, grind =]
lemma carlemanCoeff_X (j k : ℕ) :
    carlemanCoeff (X : R⟦X⟧) j k = if j = k then 1 else 0 := by
  rw [carlemanCoeff_def, coeff_X_pow]
  by_cases h : j = k
  · simp only [h, ↓reduceIte]
  · simp only [h, Ne.symm h, ↓reduceIte]

/-- Diagonal Carleman coefficients of $X \in R\llbracket X \rrbracket$ equal $1$. -/
lemma carlemanCoeff_X_self (j : ℕ) :
    carlemanCoeff (X : R⟦X⟧) j j = 1 := by
  simp only [carlemanCoeff_X, ↓reduceIte]

/-- Off-diagonal Carleman coefficients of $X \in R\llbracket X \rrbracket$ vanish. -/
lemma carlemanCoeff_X_of_ne {j k : ℕ} (h : j ≠ k) :
    carlemanCoeff (X : R⟦X⟧) j k = 0 := by
  simp only [carlemanCoeff_X, h, ↓reduceIte]

/-- For $N \in \mathbb{N}$ and $f \in R\llbracket X \rrbracket$ over a commutative semiring $R$,
the order-$N$ truncated Carleman matrix $C_{f, N} \in M_N(R)$ has $(j, k)$-entry
$C_f(j, k) = [X^k](f^j)$ for $j, k \in \mathrm{Fin}\, N$. -/
noncomputable def carlemanMatrix (N : ℕ) (f : R⟦X⟧) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun j k ↦ carlemanCoeff f j.val k.val

/-- Definitional unfolding of `PaperLib.PowerSeries.carlemanMatrix` via `Matrix.of`. -/
lemma carlemanMatrix_def (N : ℕ) (f : R⟦X⟧) :
    carlemanMatrix N f = Matrix.of fun j k ↦ carlemanCoeff f j.val k.val := by
  rfl

/-- The $(j, k)$-entry of the order-$N$ truncated Carleman matrix $C_{f, N}$ is the Carleman
coefficient $C_f(j, k)$. -/
lemma carlemanMatrix_apply (N : ℕ) (f : R⟦X⟧) (j k : Fin N) :
    carlemanMatrix N f j k = carlemanCoeff f j.val k.val := by
  rfl

/-- The order-$N$ truncated Carleman matrix of the identity series $X \in R\llbracket X \rrbracket$
is the $N \times N$ identity matrix $I_N$ for every $N \in \mathbb{N}$ (including $N = 0$). -/
@[simp, grind =]
theorem carlemanMatrix_X (N : ℕ) :
    carlemanMatrix N (X : R⟦X⟧) = 1 := by
  ext j k
  simp only [carlemanMatrix_apply, carlemanCoeff_X, Fin.val_inj, Matrix.one_apply]

/-- If two formal power series $f, g \in R\llbracket X \rrbracket$ over a commutative semiring $R$
agree in all degrees below $N$, then their Carleman coefficients $C_f(j, k)$ and $C_g(j, k)$ agree
for every power $j \in \mathbb{N}$ and every degree $k < N$. -/
theorem carlemanCoeff_congr_of_lt {N : ℕ} {f g : R⟦X⟧}
    (hfg : ∀ m < N, coeff m f = coeff m g) (j : ℕ) {k : ℕ} (hk : k < N) :
    carlemanCoeff f j k = carlemanCoeff g j k :=
  coeff_eq_of_trunc_eq (trunc_pow_eq_of_trunc_eq (trunc_eq_trunc_iff.mpr hfg) j) hk

/-- Truncation invariance: if $f, g \in R\llbracket X \rrbracket$ over a commutative semiring $R$
have equal coefficients below degree $N$, then $C_{f, N} = C_{g, N}$ in $M_N(R)$. -/
theorem carlemanMatrix_congr {N : ℕ} {f g : R⟦X⟧}
    (hfg : ∀ m < N, coeff m f = coeff m g) :
    carlemanMatrix N f = carlemanMatrix N g := by
  ext j k
  exact carlemanCoeff_congr_of_lt hfg j.val k.isLt

/-- If two formal power series $f, g \in R\llbracket X \rrbracket$ over a commutative semiring $R$
have the same order-$N$ polynomial truncation $T_N(f) = T_N(g)$ in $R[X]$, then
$C_{f, N} = C_{g, N}$. -/
theorem carlemanMatrix_eq_of_trunc_eq {N : ℕ} {f g : R⟦X⟧}
    (h : trunc N f = trunc N g) :
    carlemanMatrix N f = carlemanMatrix N g :=
  carlemanMatrix_congr (trunc_eq_trunc_iff.mp h)

/-- Viewing the order-$N$ polynomial truncation $T_N(f) \in R[X]$ inside $R\llbracket X \rrbracket$
preserves the order-$N$ Carleman matrix: $C_{T_N(f), N} = C_{f, N}$. -/
@[simp, grind =]
theorem carlemanMatrix_coe_trunc (N : ℕ) (f : R⟦X⟧) :
    carlemanMatrix N (↑(trunc N f) : R⟦X⟧) = carlemanMatrix N f := by
  refine carlemanMatrix_congr fun m hm ↦ ?_
  rw [Polynomial.coeff_coe, coeff_trunc, ite_eq_left hm]

/-- For every row vector $c : \mathrm{Fin}\, N \to R$ and column index $k \in \mathrm{Fin}\, N$
over a commutative semiring $R$, the row-vector product $(c \cdot C_{f, N})_k$ equals the degree-$k$
coefficient $[X^k]\bigl(\sum_{j \in \mathrm{Fin}\, N} c_j f^j\bigr)$. -/
theorem vecMul_carlemanMatrix_apply (N : ℕ) (f : R⟦X⟧) (c : Fin N → R) (k : Fin N) :
    (c ᵥ* carlemanMatrix N f) k = coeff k.val (∑ j : Fin N, c j • f ^ j.val) := by
  simp only [Matrix.vecMul, dotProduct, carlemanMatrix_apply, carlemanCoeff_def, map_sum,
    map_smul, smul_eq_mul]

/-- If $f \in R\llbracket X \rrbracket$ over a commutative semiring $R$ has zero constant
coefficient $[X^0] f = 0$, then $C_f(j, k) = 0$ whenever $k < j$. -/
theorem carlemanCoeff_eq_zero_of_lt {f : R⟦X⟧} (hf : constantCoeff f = 0)
    {j k : ℕ} (hkj : k < j) :
    carlemanCoeff f j k = 0 := by
  obtain ⟨h, rfl⟩ := X_dvd_iff.mpr hf
  rw [carlemanCoeff_def, mul_pow, coeff_X_pow_mul', ite_eq_right hkj.not_ge]

/-- If $f \in R\llbracket X \rrbracket$ over a commutative semiring $R$ has zero constant
coefficient $[X^0] f = 0$, then its diagonal Carleman coefficients satisfy
$C_f(j, j) = ([X^1] f)^j$ for all $j \in \mathbb{N}$. -/
theorem carlemanCoeff_diag {f : R⟦X⟧} (hf : constantCoeff f = 0) (j : ℕ) :
    carlemanCoeff f j j = (coeff 1 f) ^ j := by
  obtain ⟨h, rfl⟩ := X_dvd_iff.mpr hf
  have h1 : coeff 1 (X * h) = constantCoeff h := by
    simp only [coeff_succ_X_mul, coeff_zero_eq_constantCoeff]
  rw [carlemanCoeff_def, mul_pow, h1]
  simpa only [zero_add, coeff_zero_eq_constantCoeff, map_pow] using coeff_X_pow_mul (h ^ j) j 0

/-- If $f \in R\llbracket X \rrbracket$ over a commutative semiring $R$ has zero constant
coefficient $[X^0] f = 0$, then $C_{f, N}$ is upper triangular for every $N \in \mathbb{N}$. -/
theorem isUpperTriangular_carlemanMatrix {N : ℕ} {f : R⟦X⟧} (hf : constantCoeff f = 0) :
    (carlemanMatrix N f).IsUpperTriangular := by
  intro j k hkj
  exact carlemanCoeff_eq_zero_of_lt hf hkj

end Semiring

section CommRing

variable {R : Type*} [CommRing R]

/-- When $R$ is a commutative ring, $[X^0] f = 0$, and $p \in R[X]$ has $\mathrm{deg}(p) < N$,
formal substitution $p \circ f \in R\llbracket X \rrbracket$ equals the finite polynomial sum
$\sum_{j \in \mathrm{Fin}\, N} ([X^j] p)\, f^j$. -/
theorem subst_coe_eq_sum_fin_of_degree_lt {N : ℕ} {f : R⟦X⟧} (hf : constantCoeff f = 0)
    {p : R[X]} (hp : p.degree < N) :
    subst f (↑p : R⟦X⟧) = ∑ j : Fin N, p.coeff j.val • f ^ j.val := by
  rw [subst_coe (.of_constantCoeff_zero' hf), Polynomial.aeval_def, Polynomial.eval₂_eq_sum,
    Polynomial.sum_def, Fin.sum_univ_eq_sum_range (fun j ↦ p.coeff j • f ^ j) N]
  simp_rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Finset.sum_subset (fun m hm ↦ ?_) (fun m _ hm ↦ ?_)
  · rw [Polynomial.mem_support_iff] at hm
    rw [Finset.mem_range]
    by_contra hge
    exact hm (Polynomial.coeff_eq_zero_of_degree_lt
      (hp.trans_le (Nat.cast_le.mpr (Nat.le_of_not_lt hge))))
  · rw [Polynomial.mem_support_iff, not_not] at hm
    rw [hm, zero_smul]

/-- When $R$ is a commutative ring, $[X^0] f = 0$, and $p \in R[X]$ satisfies $\mathrm{deg}(p) < N$,
multiplying the coefficient row vector $j \mapsto [X^j] p$ by $C_{f, N}$ computes the degree-$k$
coefficient $[X^k](p \circ f)$ for every $k \in \mathrm{Fin}\, N$. -/
theorem vecMul_carlemanMatrix_eq_coeff_subst {N : ℕ} {f : R⟦X⟧} (hf : constantCoeff f = 0)
    {p : R[X]} (hp : p.degree < N) (k : Fin N) :
    ((fun j : Fin N ↦ p.coeff j.val) ᵥ* carlemanMatrix N f) k =
      coeff k.val (subst f (↑p : R⟦X⟧)) := by
  rw [vecMul_carlemanMatrix_apply, subst_coe_eq_sum_fin_of_degree_lt hf hp]

/-- Over a commutative ring $R$, if $[X^0] f = 0$, then the determinant of $C_{f, N}$ equals the
product $\prod_{j \in \mathrm{Fin}\, N} ([X^1] f)^j$ of its diagonal entries. -/
theorem det_carlemanMatrix_eq_prod {N : ℕ} {f : R⟦X⟧} (hf : constantCoeff f = 0) :
    (carlemanMatrix N f).det = ∏ j : Fin N, (coeff 1 f) ^ j.val := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_carlemanMatrix hf)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [carlemanMatrix_apply, carlemanCoeff_diag hf]

/-- Over a commutative ring $R$, if $[X^0] f = 0$, then
$\mathrm{det}(C_{f, N}) = ([X^1] f)^{N(N - 1)/2}$ for every $N \in \mathbb{N}$. -/
theorem det_carlemanMatrix {N : ℕ} {f : R⟦X⟧} (hf : constantCoeff f = 0) :
    (carlemanMatrix N f).det = (coeff 1 f) ^ (N * (N - 1) / 2) := by
  have hsum : (∑ j : Fin N, j.val) = N * (N - 1) / 2 :=
    (Fin.sum_univ_eq_sum_range (fun m ↦ m) N).trans (Finset.sum_range_id N)
  rw [det_carlemanMatrix_eq_prod hf, Finset.prod_pow_eq_pow_sum, hsum]

/-- Over a commutative ring $R$, when $[X^0] f = 0$, the truncated Carleman matrix $C_{f, N}$ is a
unit in $M_N(R)$ if and only if $N \le 1$ or $[X^1] f \in R^\times$. -/
theorem isUnit_carlemanMatrix_iff {N : ℕ} {f : R⟦X⟧} (hf : constantCoeff f = 0) :
    IsUnit (carlemanMatrix N f) ↔ N ≤ 1 ∨ IsUnit (coeff 1 f) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_carlemanMatrix hf]
  by_cases hN : N ≤ 1
  · interval_cases N <;> simp [hN]
  · have hpos : N * (N - 1) / 2 ≠ 0 := by
      have hmul : 2 ≤ N * (N - 1) := by
        calc
          2 = 2 * 1 := rfl
          _ ≤ N * (N - 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    simp only [hN, false_or, isUnit_pow_iff hpos]

/-- Covariant composition law for Carleman coefficients: over a commutative ring $R$, if
$f, g \in R\llbracket X \rrbracket$ satisfy $[X^0] g = 0$, then
$C_{f \circ g}(j, k) = \sum_{m=0}^{k} C_f(j, m)\, C_g(m, k)$ for all $j, k \in \mathbb{N}$. -/
theorem carlemanCoeff_subst (f : R⟦X⟧) {g : R⟦X⟧} (hg : constantCoeff g = 0) (j k : ℕ) :
    carlemanCoeff (subst g f) j k =
      ∑ m ∈ Finset.range (k + 1), carlemanCoeff f j m * carlemanCoeff g m k := by
  rw [carlemanCoeff_def, ← subst_pow (.of_constantCoeff_zero' hg),
    coeff_subst_eq_sum_range (f ^ j) hg k]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_eq_mul, carlemanCoeff_def, carlemanCoeff_def]

/-- Covariant composition law for truncated Carleman matrices: over a commutative ring $R$, if
$f, g \in R\llbracket X \rrbracket$ satisfy $[X^0] g = 0$, then
$C_{f \circ g, N} = C_{f, N} \cdot C_{g, N}$ in $M_N(R)$ for every $N \in \mathbb{N}$. -/
theorem carlemanMatrix_subst {N : ℕ} (f : R⟦X⟧) {g : R⟦X⟧} (hg : constantCoeff g = 0) :
    carlemanMatrix N (subst g f) = carlemanMatrix N f * carlemanMatrix N g := by
  ext j k
  rw [carlemanMatrix_apply, carlemanCoeff_subst f hg, Matrix.mul_apply]
  simp_rw [carlemanMatrix_apply]
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ carlemanCoeff f j.val m * carlemanCoeff g m k.val) N]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun m hm hnot ↦ ?_
  rw [Finset.mem_range] at hm hnot
  rw [carlemanCoeff_eq_zero_of_lt hg (by omega), mul_zero]

/-- The $n$-th formal compositional iterate $f^{[n]} \in R\llbracket X \rrbracket$ of a formal power
series $f$ over a commutative ring $R$, defined recursively by $f^{[0]} = X$ and
$f^{[n+1]} = f \circ f^{[n]}$. -/
noncomputable def substIter (f : R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => X
  | n + 1 => subst (substIter f n) f

/-- Definitional recursion formula for `PaperLib.PowerSeries.substIter`. -/
lemma substIter_def (f : R⟦X⟧) :
    ∀ n, substIter f n = match n with
      | 0 => X
      | m + 1 => subst (substIter f m) f
  | 0 => rfl
  | _ + 1 => rfl

/-- The zeroth formal compositional iterate of $f$ is the identity series $X$. -/
@[simp, grind =]
lemma substIter_zero (f : R⟦X⟧) :
    substIter f 0 = X := by
  rfl

/-- The $(n + 1)$-st formal compositional iterate of $f$ is $f \circ f^{[n]}$. -/
@[simp, grind =]
lemma substIter_succ (f : R⟦X⟧) (n : ℕ) :
    substIter f (n + 1) = subst (substIter f n) f := by
  rfl

/-- `PaperLib.PowerSeries.substIter f n` coincides with $n$-fold iteration of `g ↦ subst g f`
starting at $X \in R\llbracket X \rrbracket$. -/
theorem substIter_eq_iterate (f : R⟦X⟧) (n : ℕ) :
    substIter f n = (fun g ↦ subst g f)^[n] X := by
  induction n with
  | zero => rfl
  | succ n ih => rw [substIter_succ, Function.iterate_succ_apply', ih]

/-- If $[X^0] f = 0$ over a commutative ring $R$, then every formal compositional iterate $f^{[n]}$
has zero constant coefficient $[X^0](f^{[n]}) = 0$. -/
theorem constantCoeff_substIter_eq_zero {f : R⟦X⟧} (hf : constantCoeff f = 0) (n : ℕ) :
    constantCoeff (substIter f n) = 0 := by
  induction n with
  | zero => simp only [substIter_zero, constantCoeff_X]
  | succ n ih =>
    rw [substIter_succ, ← coeff_zero_eq_constantCoeff, coeff_subst_eq_sum_range f ih 0,
      zero_add, Finset.range_one, Finset.sum_singleton, coeff_zero_eq_constantCoeff_apply, hf,
      zero_smul]

/-- If $[X^0] f = 0$ over a commutative ring $R$, then the truncated Carleman matrix of the $n$-th
compositional iterate satisfies $C_{f^{[n]}, N} = (C_{f, N})^n$ for all $n, N \in \mathbb{N}$. -/
theorem carlemanMatrix_substIter {f : R⟦X⟧} (hf : constantCoeff f = 0) (n N : ℕ) :
    carlemanMatrix N (substIter f n) = (carlemanMatrix N f) ^ n := by
  induction n with
  | zero => simp only [substIter_zero, carlemanMatrix_X, pow_zero]
  | succ n ih =>
    rw [substIter_succ, carlemanMatrix_subst f (constantCoeff_substIter_eq_zero hf n), ih,
      ← pow_succ']

/-- If $g \in R\llbracket X \rrbracket$ has zero constant coefficient and is a right compositional
inverse of $f$ ($f \circ g = X$), then $C_{f, N} \cdot C_{g, N} = I_N$. -/
theorem carlemanMatrix_mul_eq_one_of_right_inv {f g : R⟦X⟧}
    (hg : constantCoeff g = 0) (hfg : subst g f = X) (N : ℕ) :
    carlemanMatrix N f * carlemanMatrix N g = 1 := by
  rw [← carlemanMatrix_subst f hg, hfg, carlemanMatrix_X]

/-- If $f, g \in R\llbracket X \rrbracket$ over a commutative ring $R$ have $[X^0] f = [X^0] g = 0$
and $f \circ g = X = g \circ f$, then $C_{f, N}$ and $C_{g, N}$ are two-sided matrix inverses in
$M_N(R)$ for every $N \in \mathbb{N}$. -/
theorem carlemanMatrix_mul_eq_one_of_subst_eq_X {f g : R⟦X⟧}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (hfg : subst g f = X) (hgf : subst f g = X) (N : ℕ) :
    carlemanMatrix N f * carlemanMatrix N g = 1 ∧
      carlemanMatrix N g * carlemanMatrix N f = 1 :=
  ⟨carlemanMatrix_mul_eq_one_of_right_inv hg hfg N,
    carlemanMatrix_mul_eq_one_of_right_inv hf hgf N⟩

end CommRing

section SeparationWitnesses

/-- Over $\mathbb{Z}$ at order $N = 3$, $f(X) = X + X^2 \in \mathbb{Z}\llbracket X \rrbracket$
has $[X^0] f = 0$, invertible Carleman matrix $C_{f, 3} \in M_3(\mathbb{Z})^\times$ with
$\mathrm{det}(C_{f, 3}) = 1$, and $C_{f, 3} \ne I_3$. -/
theorem carlemanMatrix_three_X_add_X_sq :
    constantCoeff (X + X ^ 2 : ℤ⟦X⟧) = 0 ∧
      IsUnit (carlemanMatrix 3 (X + X ^ 2 : ℤ⟦X⟧)) ∧
      (carlemanMatrix 3 (X + X ^ 2 : ℤ⟦X⟧)).det = 1 ∧
      carlemanMatrix 3 (X + X ^ 2 : ℤ⟦X⟧) ≠ 1 := by
  have hf0 : constantCoeff (X + X ^ 2 : ℤ⟦X⟧) = 0 := by
    simp only [map_add, constantCoeff_X, map_pow, zero_pow (by decide : 2 ≠ 0), add_zero]
  have hf1 : coeff 1 (X + X ^ 2 : ℤ⟦X⟧) = 1 := by
    simp only [map_add, coeff_one_X, coeff_X_pow, OfNat.one_ne_ofNat, ↓reduceIte, add_zero]
  refine ⟨hf0, ?_, ?_, ?_⟩
  · rw [isUnit_carlemanMatrix_iff hf0]
    exact Or.inr (by rw [hf1]; exact isUnit_one)
  · rw [det_carlemanMatrix hf0, hf1, one_pow]
  · intro h
    have h12 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ ↦ M 1 2) h
    have hlhs : carlemanMatrix 3 (X + X ^ 2 : ℤ⟦X⟧) 1 2 = 1 := by
      simp [carlemanMatrix_apply, coeff_X, coeff_X_pow]
    have hrhs : (1 : Matrix (Fin 3) (Fin 3) ℤ) 1 2 = 0 := by decide
    omega

/-- Over $\mathbb{Z}$ at order $N = 3$, $g(X) = 2X + X^2 \in \mathbb{Z}\llbracket X \rrbracket$
has $[X^0] g = 0$ and upper-triangular Carleman matrix $C_{g, 3}$ with $\mathrm{det}(C_{g, 3}) = 8$,
yet $C_{g, 3}$ is not invertible in $M_3(\mathbb{Z})$. -/
theorem carlemanMatrix_three_two_mul_X_add_X_sq :
    constantCoeff (2 * X + X ^ 2 : ℤ⟦X⟧) = 0 ∧
      (carlemanMatrix 3 (2 * X + X ^ 2 : ℤ⟦X⟧)).IsUpperTriangular ∧
      (carlemanMatrix 3 (2 * X + X ^ 2 : ℤ⟦X⟧)).det = 8 ∧
      ¬ IsUnit (carlemanMatrix 3 (2 * X + X ^ 2 : ℤ⟦X⟧)) := by
  have hg0 : constantCoeff (2 * X + X ^ 2 : ℤ⟦X⟧) = 0 := by
    simp only [map_add, map_mul, constantCoeff_X, mul_zero, map_pow,
      zero_pow (by decide : 2 ≠ 0), add_zero]
  have hg1 : coeff 1 (2 * X + X ^ 2 : ℤ⟦X⟧) = 2 := by simp [coeff_X_pow]
  have hdet : (carlemanMatrix 3 (2 * X + X ^ 2 : ℤ⟦X⟧)).det = 8 := by
    rw [det_carlemanMatrix hg0, hg1]
    norm_num
  refine ⟨hg0, isUpperTriangular_carlemanMatrix hg0, hdet, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, hdet, Int.isUnit_iff]
  omega

/-- Over $\mathbb{Z}$ at order $N = 3$, $h(X) = 1 + X \in \mathbb{Z}\llbracket X \rrbracket$
has $[X^0] h \ne 0$ and non-upper-triangular Carleman matrix $C_{h, 3}$. -/
theorem not_isUpperTriangular_carlemanMatrix_three_one_add_X :
    constantCoeff (1 + X : ℤ⟦X⟧) ≠ 0 ∧
      ¬ (carlemanMatrix 3 (1 + X : ℤ⟦X⟧)).IsUpperTriangular := by
  refine ⟨by simp, fun htri ↦ ?_⟩
  have hzero : carlemanMatrix 3 (1 + X : ℤ⟦X⟧) 1 0 = 0 :=
    htri (show (0 : Fin 3) < 1 by decide)
  have hone : carlemanMatrix 3 (1 + X : ℤ⟦X⟧) 1 0 = 1 := by
    simp [carlemanMatrix_apply]
  omega

/-- Nontrivial witness of a formal power series over $\mathbb{Z}$ with zero constant term whose
truncated Carleman matrix is invertible with determinant $1$ and distinct from the identity. -/
theorem exists_nontrivial_isUnit_carlemanMatrix_ne_one :
    ∃ (N : ℕ) (f : ℤ⟦X⟧), Nontrivial (Fin N) ∧ constantCoeff f = 0 ∧
      IsUnit (carlemanMatrix N f) ∧ (carlemanMatrix N f).det = 1 ∧ carlemanMatrix N f ≠ 1 :=
  ⟨3, X + X ^ 2, inferInstance, carlemanMatrix_three_X_add_X_sq⟩

/-- Nontrivial witness of a formal power series over $\mathbb{Z}$ with zero constant term whose
truncated Carleman matrix is upper triangular with positive determinant $8$ yet non-invertible. -/
theorem exists_nontrivial_isUpperTriangular_carlemanMatrix_not_isUnit :
    ∃ (N : ℕ) (g : ℤ⟦X⟧), Nontrivial (Fin N) ∧ constantCoeff g = 0 ∧
      (carlemanMatrix N g).IsUpperTriangular ∧ (carlemanMatrix N g).det = 8 ∧
      ¬ IsUnit (carlemanMatrix N g) :=
  ⟨3, 2 * X + X ^ 2, inferInstance, carlemanMatrix_three_two_mul_X_add_X_sq⟩

/-- Nontrivial witness of a formal power series over $\mathbb{Z}$ with nonzero constant term whose
truncated Carleman matrix fails to be upper triangular. -/
theorem exists_nontrivial_not_isUpperTriangular_carlemanMatrix :
    ∃ (N : ℕ) (h : ℤ⟦X⟧), Nontrivial (Fin N) ∧ constantCoeff h ≠ 0 ∧
      ¬ (carlemanMatrix N h).IsUpperTriangular :=
  ⟨3, 1 + X, inferInstance, not_isUpperTriangular_carlemanMatrix_three_one_add_X⟩

end SeparationWitnesses

-- Sanity check verifying covariant matrix powering for compositional iteration on `X + X ^ 2`.
example :
    carlemanMatrix 3 (substIter (X + X ^ 2 : ℤ⟦X⟧) 2) =
      (carlemanMatrix 3 (X + X ^ 2 : ℤ⟦X⟧)) ^ 2 :=
  carlemanMatrix_substIter carlemanMatrix_three_X_add_X_sq.1 2 3

end PaperLib.PowerSeries
