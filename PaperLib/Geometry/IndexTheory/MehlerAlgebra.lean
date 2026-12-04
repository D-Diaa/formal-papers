/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.CliffordTraceEval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Nilpotent.Exp

/-!
# Algebraic Derivations, Getzler Oscillator, and Mehler Polynomial Building Blocks

Provides the algebraic derivation infrastructure (`polyDeriv`, `liftPolyDeriv`, `mvPderiv`,
`mvEulerOp`), the algebraic Getzler harmonic oscillator `oscOp` and model operator
`getzlerModelOp`, the Mehler polynomial building blocks (`mehlerA`, `mehlerARed`, `mehlerLogJ`,
`mehlerPhi`, `mehlerLogU`, `mehlerQ`, `mehlerE`, `mehlerM`, `mehlerCoeff`) over arbitrary
dimension `n` and commutative `ℝ`-algebra `R` with truncation order `k`, and their Riccati /
exterior-degree identities, all proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.polyDeriv`, `PaperLib.liftPolyDeriv`, `PaperLib.mvPderiv`, `PaperLib.mvEulerOp`.
- `PaperLib.covDerivOp`, `PaperLib.oscOp`, `PaperLib.getzlerModelOp`.
- `PaperLib.polyCovDeriv`, `PaperLib.polyOscOp`, `PaperLib.polyGetzlerModelOp`.
- `PaperLib.mehlerA`, `PaperLib.mehlerARed`, `PaperLib.mehlerLogJ`, `PaperLib.mehlerPhi`,
  `PaperLib.mehlerLogU`, `PaperLib.mehlerQ`, `PaperLib.mehlerE`, `PaperLib.mehlerM`,
  `PaperLib.mehlerCoeff`.
- `PaperLib.PolyMvMemGe`.

## Main results

- `PaperLib.derivation_exp_of_pow_zero`: chain rule `D (exp u) = D u * exp u` for nilpotent `u`.
- `PaperLib.mehlerA_riccati`, `PaperLib.X_mul_deriv_mehlerLogJ`, `PaperLib.deriv_mehlerE`.
- `PaperLib.mehlerLogU_mem_ge_four`, `PaperLib.mehlerLogU_pow_eq_zero_of_gt`.

## References

* N. Berline, E. Getzler, and M. Vergne, *Heat Kernels and Dirac Operators*, Grundlehren der
  mathematischen Wissenschaften, vol. 298, Springer, 1992, `doi:10.1007/978-3-642-58088-8`.
* E. Getzler, *A short proof of the local Atiyah–Singer index theorem*, Topology 25 (1986),
  111–117, `doi:10.1016/0040-9383(86)90008-x`.
* M. Atiyah, R. Bott, and V. K. Patodi, *On the heat equation and the index theorem*,
  Inventiones Mathematicae 19 (1973), 279–330, `doi:10.1007/bf01425417`.
* H. P. McKean, Jr. and I. M. Singer, *Curvature and the eigenvalues of the Laplacian*,
  Journal of Differential Geometry 1 (1967), 43–69, `doi:10.4310/jdg/1214427880`.
-/

noncomputable section

open Finset Module Polynomial
open scoped Matrix

namespace PaperLib

open TauCeti

/-! ### 1. Polynomial derivations, nilpotent exponentials, and the Getzler model operator -/

section AlgebraicDerivations

/-- Chain rule for the nilpotent exponential: if `u ^ (N + 1) = 0` and `u ^ N * D u = 0` for a
`ℚ`-derivation `D` on a commutative `ℚ`-algebra `A`, then `D (exp u) = D u * exp u`. -/
public theorem derivation_exp_of_pow_zero {A : Type*} [CommRing A] [Algebra ℚ A]
    (D : Derivation ℚ A A) {u : A} {N : ℕ} (hu : u ^ (N + 1) = 0) (hdu : u ^ N * D u = 0) :
    D (IsNilpotent.exp u) = D u * IsNilpotent.exp u := by
  rw [IsNilpotent.exp_eq_sum hu, map_sum, Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    Derivation.map_one_eq_zero, add_zero]
  rw [Finset.mul_sum, Finset.sum_range_succ]
  have hlast : D u * (((N.factorial : ℚ)⁻¹) • u ^ N) = 0 := by
    rw [mul_smul_comm, mul_comm, hdu, smul_zero]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [D.map_smul, Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul,
    ← mul_assoc, ← smul_mul_assoc, ← mul_smul_comm, mul_comm (D u)]
  congr 1
  have hcast : ((m + 1 : ℕ) : A) = algebraMap ℚ A (m + 1 : ℚ) := by
    rw [map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]
  rw [hcast, ← Algebra.smul_def, smul_smul, Nat.factorial_succ]
  congr 1
  push_cast
  field_simp

/-- The univariate polynomial derivative `∂_t` viewed as a `ℚ`-derivation on `Polynomial S`. -/
@[expose] public def polyDeriv (S : Type*) [CommRing S] [Algebra ℚ S] :
    Derivation ℚ (Polynomial S) (Polynomial S) where
  toFun := Polynomial.derivative
  map_add' _ _ := Polynomial.derivative_add
  map_smul' q p := by
    change Polynomial.derivative (q • p) = q • Polynomial.derivative p
    exact Polynomial.derivative_smul q p
  map_one_eq_zero' := Polynomial.derivative_one
  leibniz' p q := by
    change Polynomial.derivative (p * q) =
      p • Polynomial.derivative q + q • Polynomial.derivative p
    simp only [smul_eq_mul, Polynomial.derivative_mul]
    ring

/-- Evaluation of `polyDeriv S` agrees with `Polynomial.derivative`. -/
public theorem polyDeriv_apply {S : Type*} [CommRing S] [Algebra ℚ S] (p : Polynomial S) :
    polyDeriv S p = Polynomial.derivative p := rfl

private lemma coeff_polySum_deriv {S : Type*} [CommRing S] [Algebra ℚ S]
    (d : Derivation ℚ S S) (f : Polynomial S) (m : ℕ) :
    (f.sum fun k c ↦ Polynomial.monomial k (d c)).coeff m = d (f.coeff m) := by
  simp only [Polynomial.sum_def, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finsupp.single_apply, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  by_cases hf : f.coeff m = 0 <;> simp [hf]

/-- Coefficientwise lift of a `ℚ`-derivation `d : Derivation ℚ S S` to `Polynomial S`. -/
@[expose] public def liftPolyDeriv {S : Type*} [CommRing S] [Algebra ℚ S]
    (d : Derivation ℚ S S) : Derivation ℚ (Polynomial S) (Polynomial S) where
  toFun p := p.sum fun m c ↦ Polynomial.monomial m (d c)
  map_add' p q := by
    ext m
    rw [Polynomial.coeff_add, coeff_polySum_deriv, coeff_polySum_deriv, coeff_polySum_deriv,
      Polynomial.coeff_add, map_add]
  map_smul' r p := by
    ext m
    rw [RingHom.id_apply, AddMonoidAlgebra.coeff_smul_apply, coeff_polySum_deriv,
      coeff_polySum_deriv, AddMonoidAlgebra.coeff_smul_apply, d.map_smul]
  map_one_eq_zero' := by
    ext m
    change ((1 : Polynomial S).sum fun k c ↦ Polynomial.monomial k (d c)).coeff m = 0
    rw [coeff_polySum_deriv, Polynomial.coeff_one]
    split_ifs <;> simp
  leibniz' p q := by
    ext m
    change ((p * q).sum fun k c ↦ Polynomial.monomial k (d c)).coeff m =
      (p * (q.sum fun k c ↦ Polynomial.monomial k (d c)) +
        q * (p.sum fun k c ↦ Polynomial.monomial k (d c))).coeff m
    rw [mul_comm q, coeff_polySum_deriv d (p * q) m, Polynomial.coeff_mul, map_sum,
      Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [coeff_polySum_deriv d q x.2, coeff_polySum_deriv d p x.1, d.leibniz,
      smul_eq_mul, smul_eq_mul, mul_comm (q.coeff x.2)]

/-- The `m`-th coefficient of `liftPolyDeriv d p` is `d (p.coeff m)`. -/
@[simp] public theorem coeff_liftPolyDeriv {S : Type*} [CommRing S] [Algebra ℚ S]
    (d : Derivation ℚ S S) (p : Polynomial S) (m : ℕ) :
    (liftPolyDeriv d p).coeff m = d (p.coeff m) :=
  coeff_polySum_deriv d p m

/-- `liftPolyDeriv d` acts on constant polynomials `C s` via `C (d s)`. -/
@[simp] public theorem liftPolyDeriv_C {S : Type*} [CommRing S] [Algebra ℚ S]
    (d : Derivation ℚ S S) (s : S) :
    liftPolyDeriv d (Polynomial.C s) = Polynomial.C (d s) := by
  ext m
  rw [coeff_liftPolyDeriv, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

/-- `liftPolyDeriv d` annihilates the polynomial indeterminate `X`. -/
@[simp] public theorem liftPolyDeriv_X {S : Type*} [CommRing S] [Algebra ℚ S]
    (d : Derivation ℚ S S) :
    liftPolyDeriv d Polynomial.X = 0 := by
  ext m
  rw [coeff_liftPolyDeriv, Polynomial.coeff_X, Polynomial.coeff_zero]
  split_ifs <;> simp

/-- Partial derivative `∂_a` on `MvPolynomial (Fin n) R` viewed as a `ℚ`-derivation. -/
@[expose] public def mvPderiv (n : ℕ) (R : Type*) [CommRing R] [Algebra ℚ R] (a : Fin n) :
    Derivation ℚ (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R) where
  toFun := MvPolynomial.pderiv a
  map_add' := map_add (MvPolynomial.pderiv a)
  map_smul' q f := by
    change MvPolynomial.pderiv a (q • f) = q • MvPolynomial.pderiv a f
    rw [Algebra.smul_def, Algebra.smul_def,
      show algebraMap ℚ (MvPolynomial (Fin n) R) q = MvPolynomial.C (algebraMap ℚ R q) by rfl,
      MvPolynomial.pderiv_C_mul]
  map_one_eq_zero' := MvPolynomial.pderiv_one
  leibniz' f g := by
    change MvPolynomial.pderiv a (f * g) =
      f • MvPolynomial.pderiv a g + g • MvPolynomial.pderiv a f
    simp only [smul_eq_mul, MvPolynomial.pderiv_mul]
    ring

/-- Evaluation of `mvPderiv n R a` agrees with `MvPolynomial.pderiv a`. -/
public theorem mvPderiv_apply (n : ℕ) (R : Type*) [CommRing R] [Algebra ℚ R] (a : Fin n)
    (f : MvPolynomial (Fin n) R) :
    mvPderiv n R a f = MvPolynomial.pderiv a f := rfl

/-- The Euler homogeneity derivation `E = ∑ a, X_a ∂_a` on `MvPolynomial (Fin n) R`. -/
@[expose] public def mvEulerOp (n : ℕ) (R : Type*) [CommRing R] [Algebra ℚ R] :
    Derivation ℚ (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R) :=
  ∑ a : Fin n, (MvPolynomial.X a : MvPolynomial (Fin n) R) • mvPderiv n R a

private lemma derivation_sum_apply {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    {ι : Type*} (s : Finset ι) (D : ι → Derivation R A A) (f : A) :
    (∑ i ∈ s, D i) f = ∑ i ∈ s, D i f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Explicit expansion of the Euler operator `mvEulerOp n R f = ∑ a, X_a * ∂_a f`. -/
public theorem mvEulerOp_apply (n : ℕ) (R : Type*) [CommRing R] [Algebra ℚ R]
    (f : MvPolynomial (Fin n) R) :
    mvEulerOp n R f = ∑ a : Fin n, MvPolynomial.X a * MvPolynomial.pderiv a f := by
  change (∑ a : Fin n, (MvPolynomial.X a : MvPolynomial (Fin n) R) • mvPderiv n R a) f = _
  rw [derivation_sum_apply]
  simp [mvPderiv_apply, smul_eq_mul]

/-- The Euler operator annihilates constants `C r`. -/
@[simp] public theorem mvEulerOp_C (n : ℕ) (R : Type*) [CommRing R] [Algebra ℚ R] (r : R) :
    mvEulerOp n R (MvPolynomial.C r) = 0 := by
  rw [mvEulerOp_apply]; simp

/-- The Euler operator fixes linear indeterminates `X i`. -/
@[simp] public theorem mvEulerOp_X (n : ℕ) (R : Type*) [CommRing R] [Algebra ℚ R] (i : Fin n) :
    mvEulerOp n R (MvPolynomial.X i) = MvPolynomial.X i := by
  rw [mvEulerOp_apply]; simp [MvPolynomial.pderiv_X, Pi.single_apply]

/-- Quadratic monomials `X i * X j` are homogeneous of Euler degree `2`. -/
public theorem mvEulerOp_X_mul_X (n : ℕ) (R : Type*) [CommRing R] [Algebra ℚ R] (i j : Fin n) :
    mvEulerOp n R (MvPolynomial.X i * MvPolynomial.X j) =
      (2 : MvPolynomial (Fin n) R) * (MvPolynomial.X i * MvPolynomial.X j) := by
  rw [(mvEulerOp n R).leibniz, mvEulerOp_X, mvEulerOp_X, smul_eq_mul, smul_eq_mul]
  ring

/-- Algebraic covariant derivative `D_a = ∂_a + (1/4) (Ω x)_a` on `MvPolynomial (Fin n) R`. -/
@[expose] public def covDerivOp {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (Ω : Matrix (Fin n) (Fin n) R) (a : Fin n) (f : MvPolynomial (Fin n) R) :
    MvPolynomial (Fin n) R :=
  MvPolynomial.pderiv a f +
    ((1 / 4 : ℝ) • ∑ b : Fin n, MvPolynomial.C (Ω a b) * MvPolynomial.X b) * f

/-- Algebraic Getzler harmonic oscillator `H_osc = -∑_a D_a^2` on `MvPolynomial (Fin n) R`. -/
@[expose] public def oscOp {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (Ω : Matrix (Fin n) (Fin n) R) (f : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  -∑ a : Fin n, covDerivOp Ω a (covDerivOp Ω a f)

/-- Full algebraic Getzler model operator `H_0 M = H_osc M + F(Ω) * M` acting on `2^n × 2^n`
matrices of polynomials. -/
@[expose] public def getzlerModelOp {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (Ω : Matrix (Fin n) (Fin n) R)
    (M : Matrix (Finset (Fin n)) (Finset (Fin n)) (MvPolynomial (Fin n) R)) :
    Matrix (Finset (Fin n)) (Finset (Fin n)) (MvPolynomial (Fin n) R) :=
  M.map (oscOp Ω) + (cliffQuadMat Ω).map MvPolynomial.C * M

/-- Polynomial-in-`t` covariant derivative `D_a` on `Polynomial (MvPolynomial (Fin n) R)`. -/
@[expose] public def polyCovDeriv {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R] [Algebra ℚ R]
    (Ω : Matrix (Fin n) (Fin n) R) (a : Fin n) (f : Polynomial (MvPolynomial (Fin n) R)) :
    Polynomial (MvPolynomial (Fin n) R) :=
  liftPolyDeriv (mvPderiv n R a) f +
    Polynomial.C ((1 / 4 : ℝ) • ∑ b : Fin n, MvPolynomial.C (Ω a b) * MvPolynomial.X b) * f

/-- Polynomial-in-`t` Getzler harmonic oscillator `H_osc`. -/
@[expose] public def polyOscOp {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R] [Algebra ℚ R]
    (Ω : Matrix (Fin n) (Fin n) R) (f : Polynomial (MvPolynomial (Fin n) R)) :
    Polynomial (MvPolynomial (Fin n) R) :=
  -∑ a : Fin n, polyCovDeriv Ω a (polyCovDeriv Ω a f)

/-- Polynomial-in-`t` full Getzler model operator `H_0`. -/
@[expose] public def polyGetzlerModelOp {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    [Algebra ℚ R] (Ω : Matrix (Fin n) (Fin n) R)
    (M : Matrix (Finset (Fin n)) (Finset (Fin n)) (Polynomial (MvPolynomial (Fin n) R))) :
    Matrix (Finset (Fin n)) (Finset (Fin n)) (Polynomial (MvPolynomial (Fin n) R)) :=
  M.map (polyOscOp Ω) +
    ((cliffQuadMat Ω).map (Polynomial.C.comp MvPolynomial.C)) * M

private lemma coeff_polyCovDeriv {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R] [Algebra ℚ R]
    (Ω : Matrix (Fin n) (Fin n) R) (a : Fin n) (f : Polynomial (MvPolynomial (Fin n) R)) (m : ℕ) :
    (polyCovDeriv Ω a f).coeff m = covDerivOp Ω a (f.coeff m) := by
  simp [polyCovDeriv, covDerivOp, mvPderiv_apply]

/-- The `m`-th `t`-coefficient of `polyOscOp Ω f` equals `oscOp Ω (f.coeff m)`. -/
public theorem coeff_polyOscOp {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R] [Algebra ℚ R]
    (Ω : Matrix (Fin n) (Fin n) R) (f : Polynomial (MvPolynomial (Fin n) R)) (m : ℕ) :
    (polyOscOp Ω f).coeff m = oscOp Ω (f.coeff m) := by
  simp [polyOscOp, oscOp, coeff_polyCovDeriv]

/-- The `m`-th `t`-coefficient of `polyGetzlerModelOp Ω M` entrywise equals
`getzlerModelOp Ω (M.map fun p ↦ p.coeff m)`. -/
public theorem coeff_polyGetzlerModelOp {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    [Algebra ℚ R] (Ω : Matrix (Fin n) (Fin n) R)
    (M : Matrix (Finset (Fin n)) (Finset (Fin n)) (Polynomial (MvPolynomial (Fin n) R)))
    (m : ℕ) (I J : Finset (Fin n)) :
    (polyGetzlerModelOp Ω M I J).coeff m =
      getzlerModelOp Ω (M.map fun p ↦ p.coeff m) I J := by
  simp only [polyGetzlerModelOp, getzlerModelOp, Matrix.add_apply, Matrix.map_apply,
    Matrix.mul_apply, Polynomial.coeff_add, coeff_polyOscOp, Polynomial.finsetSum_coeff,
    RingHom.coe_comp, Function.comp_apply, Polynomial.coeff_C_mul]

end AlgebraicDerivations

/-! ### 2. Mehler polynomial building blocks, Riccati identity, and exterior grading -/

section MehlerBuildingBlocks

/-- Truncated Mehler Riccati matrix `A(t) = ∑_{j=0}^k L_{2j} t^{2j} ((1/2) Ω)^{2j}` of
truncation order `k` over an arbitrary `n × n` matrix `Ω` with entries in `R`. -/
@[expose] public def mehlerA {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (k : ℕ) (Ω : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) (Polynomial R) :=
  ∑ j ∈ Finset.range (k + 1),
    ((PowerSeries.coeff (2 * j) (hirzebruchLSeries ℚ) : ℚ) : ℝ) •
      ((Polynomial.X : Polynomial R) ^ (2 * j) •
        (((1 / 2 : ℝ) • Ω) ^ (2 * j)).map Polynomial.C)

/-- Reduced Mehler quadratic matrix `A_red(t) = ∑_{j=1}^k L_{2j} t^{2j - 1} ((1/2) Ω)^{2j}`
satisfying `t · A_red(t) = A(t) - 1`. -/
@[expose] public def mehlerARed {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (k : ℕ) (Ω : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) (Polynomial R) :=
  ∑ j ∈ Finset.Icc 1 k,
    ((PowerSeries.coeff (2 * j) (hirzebruchLSeries ℚ) : ℚ) : ℝ) •
      ((Polynomial.X : Polynomial R) ^ (2 * j - 1) •
        (((1 / 2 : ℝ) • Ω) ^ (2 * j)).map Polynomial.C)

/-- Logarithm of the Mehler Jacobian determinant
`log J(t) = ∑_{j=1}^k [X^{2j}] log Â(2X) · t^{2j} · (1/2) tr(((1/2) Ω)^{2j})`. -/
@[expose] public def mehlerLogJ {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (k : ℕ) (Ω : Matrix (Fin n) (Fin n) R) : Polynomial R :=
  ∑ j ∈ Finset.Icc 1 k,
    ((PowerSeries.coeff (2 * j) (PowerSeries.logOf (PowerSeries.rescale 2 (aHatSeries ℚ))) :
      ℚ) : ℝ) • (Polynomial.X ^ (2 * j) *
        Polynomial.C ((1 / 2 : ℝ) • Matrix.trace (((1 / 2 : ℝ) • Ω) ^ (2 * j))))

/-- Quadratic Mehler phase `Φ(t, x) = (1/4) ∑_{a,b} A_red(t)_{ab} x_a x_b`. -/
@[expose] public def mehlerPhi {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (k : ℕ) (Ω : Matrix (Fin n) (Fin n) R) : Polynomial (MvPolynomial (Fin n) R) :=
  (1 / 4 : ℝ) • ∑ a : Fin n, ∑ b : Fin n,
    (mehlerARed k Ω a b).map MvPolynomial.C *
      Polynomial.C (MvPolynomial.X a * MvPolynomial.X b)

/-- Combined scalar Mehler exponent `u(t, x) = log J(t) - Φ(t, x)`. -/
@[expose] public def mehlerLogU {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (k : ℕ) (Ω : Matrix (Fin n) (Fin n) R) : Polynomial (MvPolynomial (Fin n) R) :=
  (mehlerLogJ k Ω).map MvPolynomial.C - mehlerPhi k Ω

/-- Scalar Mehler generating polynomial `Q(t, x) = exp(log J(t) - Φ(t, x))`. -/
@[expose] public def mehlerQ {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R] [Algebra ℚ R]
    (k : ℕ) (Ω : Matrix (Fin n) (Fin n) R) : Polynomial (MvPolynomial (Fin n) R) :=
  IsNilpotent.exp (mehlerLogU k Ω)

/-- Right-Clifford exponential polynomial `E(t) = ∑_{d=0}^{2k} (d!)⁻¹ t^d (-F(Ω))^d`. -/
@[expose] public def mehlerE {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (k : ℕ) (Ω : Matrix (Fin n) (Fin n) R) :
    Matrix (Finset (Fin n)) (Finset (Fin n)) (Polynomial R) :=
  ∑ d ∈ Finset.range (2 * k + 1),
    ((d.factorial : ℝ)⁻¹) • ((Polynomial.X : Polynomial R) ^ d •
      ((-cliffQuadMat Ω) ^ d).map Polynomial.C)

/-- Full matrix Mehler generating polynomial `M(t, x) = Q(t, x) • E(t)`. -/
@[expose] public def mehlerM {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R] [Algebra ℚ R]
    (k : ℕ) (Ω : Matrix (Fin n) (Fin n) R) :
    Matrix (Finset (Fin n)) (Finset (Fin n)) (Polynomial (MvPolynomial (Fin n) R)) :=
  mehlerQ k Ω • (mehlerE k Ω).map (Polynomial.map MvPolynomial.C)

/-- The `t^j`-coefficient `M_j(x)` of the Mehler generating polynomial `mehlerM k Ω`. -/
@[expose] public def mehlerCoeff {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R] [Algebra ℚ R]
    (k : ℕ) (Ω : Matrix (Fin n) (Fin n) R) (j : ℕ) :
    Matrix (Finset (Fin n)) (Finset (Fin n)) (MvPolynomial (Fin n) R) :=
  (mehlerM k Ω).map fun p ↦ p.coeff j

/-- Entries of `((1/2) Ω)^m` lie in `⋀[ℝ]^(2 * m)`. -/
public theorem halfCurvature_pow_mem_exteriorPower {n : ℕ}
    (Ω : Matrix (Fin n) (Fin n) (EvenExterior n))
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin n → ℝ)) ∈ ⋀[ℝ]^2 (Fin n → ℝ))
    (m : ℕ) (p q : Fin n) :
    ((((1 / 2 : ℝ) • Ω) ^ m) p q : ExteriorAlgebra ℝ (Fin n → ℝ)) ∈
      ⋀[ℝ]^(2 * m) (Fin n → ℝ) := by
  let f := (EvenExterior n).val
  have hpow : (((1 / 2 : ℝ) • Ω) ^ m).map f = (((1 / 2 : ℝ) • Ω).map f) ^ m := by
    induction m with
    | zero => simp [Matrix.map_one]
    | succ r ih =>
      rw [pow_succ, pow_succ, ← ih]
      exact Matrix.map_mul (f := f.toRingHom)
  have hmem := matrix_pow_mem_exteriorPower (((1 / 2 : ℝ) • Ω).map f)
    (fun a b ↦ Submodule.smul_mem _ _ (hdeg a b)) m p q
  rw [← hpow, Matrix.map_apply] at hmem
  exact hmem

/-- Above exterior degree `n`, powers `((1/2) Ω)^m` vanish whenever `n < 2 * m`. -/
public theorem halfCurvature_pow_eq_zero_of_gt {n : ℕ}
    (Ω : Matrix (Fin n) (Fin n) (EvenExterior n))
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin n → ℝ)) ∈ ⋀[ℝ]^2 (Fin n → ℝ))
    {m : ℕ} (hm : n < 2 * m) :
    ((1 / 2 : ℝ) • Ω) ^ m = 0 := by
  apply Matrix.ext; intro p q; apply Subtype.ext
  exact eq_zero_of_mem_exteriorPower_gt hm (halfCurvature_pow_mem_exteriorPower Ω hdeg m p q)

private lemma matrix_map_sum {m n α β ι : Type*} [AddCommMonoid α] [AddCommMonoid β]
    (s : Finset ι) (f : ι → Matrix m n α) (g : α → β) (hg0 : g 0 = 0)
    (hgadd : ∀ x y, g (x + y) = g x + g y) :
    (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g := by
  classical
  induction s using Finset.induction with
  | empty =>
    ext i j; simp [hg0]
  | insert a s ha ih =>
    ext i j
    simp only [Finset.sum_insert ha, Matrix.map_apply, Matrix.add_apply, hgadd]
    exact congrArg (g (f a i j) + ·) (congrFun (congrFun ih i) j)

private lemma evenExterior_coe_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EvenExterior n) :
    ((∑ i ∈ s, f i : EvenExterior n) : ExteriorAlgebra ℝ (Fin n → ℝ)) =
      ∑ i ∈ s, (f i : ExteriorAlgebra ℝ (Fin n → ℝ)) :=
  map_sum (EvenExterior n).val f s

private lemma mvCoeff_sub {n : ℕ} {R : Type*} [CommRing R] (f g : MvPolynomial (Fin n) R)
    (d : Fin n →₀ ℕ) : (f - g).coeff d = f.coeff d - g.coeff d :=
  map_sub (MvPolynomial.lcoeff R d) f g

private lemma pow_transpose_of_skew {n : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin n) (Fin n) R) (hskew : Bᵀ = -B) (m : ℕ) :
    (B ^ m)ᵀ = ((-1 : R) ^ m) • B ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc (B ^ (m + 1))ᵀ = (B ^ m * B)ᵀ := by rw [pow_succ]
      _ = Bᵀ * (B ^ m)ᵀ := Matrix.transpose_mul _ _
      _ = (-B) * ((-1 : R) ^ m • B ^ m) := by rw [hskew, ih]
      _ = -((-1 : R) ^ m • (B * B ^ m)) := by rw [Matrix.neg_mul, Matrix.mul_smul]
      _ = ((-1 : R) ^ (m + 1)) • B ^ (m + 1) := by
          rw [← neg_smul, pow_succ', neg_one_mul, ← pow_succ']

/-- Identity `t • mehlerARed k Ω = mehlerA k Ω - 1`. -/
public theorem X_smul_mehlerARed {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (k : ℕ) (Ω : Matrix (Fin n) (Fin n) R) :
    (Polynomial.X : Polynomial R) • mehlerARed k Ω = mehlerA k Ω - 1 := by
  change _ = (∑ j ∈ Finset.range (k + 1), _) - 1
  rw [Finset.sum_range_succ']
  have h0 : ((PowerSeries.coeff 0 (hirzebruchLSeries ℚ) : ℚ) : ℝ) •
      ((Polynomial.X : Polynomial R) ^ 0 • (((1 / 2 : ℝ) • Ω) ^ 0).map Polynomial.C) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_hirzebruchLSeries,
      Rat.cast_one, one_smul, pow_zero, one_smul, pow_zero,
      Matrix.map_one Polynomial.C (map_zero _) (map_one _)]
  rw [h0, add_sub_cancel_right]
  change (Polynomial.X : Polynomial R) • (∑ j ∈ Finset.Icc 1 k, _) = _
  rw [Finset.smul_sum]
  refine Finset.sum_bij (fun j _ ↦ j - 1)
    (fun j hj ↦ by
      have ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_range.mpr (by omega))
    (fun j₁ hj₁ j₂ hj₂ h ↦ by
      have ⟨h1, _⟩ := Finset.mem_Icc.mp hj₁
      have ⟨h2, _⟩ := Finset.mem_Icc.mp hj₂
      omega)
    (fun j hj ↦ by
      have hlt := Finset.mem_range.mp hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun j hj ↦ ?_)
  have ⟨h1, _⟩ := Finset.mem_Icc.mp hj
  have heq : 2 * (j - 1 + 1) = 2 * j := by omega
  have hX : (Polynomial.X : Polynomial R) * Polynomial.X ^ (2 * j - 1) =
      Polynomial.X ^ (2 * j) := by
    rw [← pow_succ', show 2 * j - 1 + 1 = 2 * j by omega]
  rw [heq, smul_comm, ← mul_smul, hX]

/-- For skew-symmetric `Ω`, the reduced Mehler matrix `mehlerARed k Ω` is symmetric. -/
public theorem mehlerARed_transpose {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (k : ℕ) (Ω : Matrix (Fin n) (Fin n) R) (hskew : Ωᵀ = -Ω) :
    (mehlerARed k Ω)ᵀ = mehlerARed k Ω := by
  have hB : ((1 / 2 : ℝ) • Ω)ᵀ = -((1 / 2 : ℝ) • Ω) := by
    rw [Matrix.transpose_smul, hskew, smul_neg]
  change (∑ j ∈ Finset.Icc 1 k, _)ᵀ = ∑ j ∈ Finset.Icc 1 k, _
  rw [Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.transpose_smul, Matrix.transpose_smul, ← Matrix.transpose_map,
    pow_transpose_of_skew _ hB (2 * j), Even.neg_one_pow ⟨j, by omega⟩, one_smul]

private lemma poly_C_smul {R : Type*} [CommRing R] [Algebra ℝ R] (r : ℝ) (a : R) :
    Polynomial.C (r • a) = r • Polynomial.C a := by
  ext m
  simp only [Polynomial.coeff_C, AddMonoidAlgebra.coeff_smul_apply]
  split_ifs <;> simp

private lemma X_mul_deriv_smul_X_pow_mul_C {R : Type*} [CommRing R] [Algebra ℝ R]
    (a : ℝ) (n : ℕ) (r : R) :
    Polynomial.X * Polynomial.derivative (a • (Polynomial.X ^ n * Polynomial.C r)) =
      ((n : ℝ) * a) • (Polynomial.X ^ n * Polynomial.C r) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Polynomial.derivative_smul, Polynomial.derivative_mul, Polynomial.derivative_X_pow,
      Polynomial.derivative_C, mul_zero, add_zero, Nat.add_sub_cancel, map_natCast, mul_smul_comm,
      ← mul_assoc, mul_left_comm Polynomial.X, ← pow_succ', mul_assoc,
      ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_comm a]

private lemma deriv_inv_factorial_smul_X_pow_mul_C {R : Type*} [CommRing R] [Algebra ℝ R]
    (d : ℕ) (r : R) :
    Polynomial.derivative ((((d + 1).factorial : ℝ)⁻¹) •
      (Polynomial.X ^ (d + 1) * Polynomial.C r)) =
      ((d.factorial : ℝ)⁻¹) • (Polynomial.X ^ d * Polynomial.C r) := by
  rw [Polynomial.derivative_smul, Polynomial.derivative_mul, Polynomial.derivative_X_pow,
    Polynomial.derivative_C, mul_zero, add_zero, Nat.add_sub_cancel, map_natCast, mul_assoc,
    ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  field_simp

private lemma matrix_trace_map_C {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    Matrix.trace (A.map Polynomial.C) = Polynomial.C (Matrix.trace A) := by
  simp [Matrix.trace, map_sum]

private lemma mehlerA_riccati_aux {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (k : ℕ) (B : Matrix (Fin n) (Fin n) R) (hB : ∀ m, 2 * k < m → B ^ m = 0) :
    let tX : Polynomial R := Polynomial.X
    let A : Matrix (Fin n) (Fin n) (Polynomial R) :=
      ∑ j ∈ Finset.range (k + 1),
        ((PowerSeries.coeff (2 * j) (hirzebruchLSeries ℚ) : ℚ) : ℝ) •
          (tX ^ (2 * j) • (B ^ (2 * j)).map Polynomial.C)
    tX • A.map Polynomial.derivative = A - A ^ 2 + (tX ^ 2) • (B ^ 2).map Polynomial.C := by
  intro tX A
  let c : ℕ → ℝ := fun m ↦ ((PowerSeries.coeff m (hirzebruchLSeries ℚ) : ℚ) : ℝ)
  have hmap_pow : ∀ m : ℕ, (B ^ m).map Polynomial.C = (B.map Polynomial.C) ^ m := by
    intro m
    induction m with
    | zero => exact Matrix.map_one Polynomial.C (map_zero _) (map_one _)
    | succ m ih => rw [pow_succ, pow_succ, ← ih]; exact Matrix.map_mul (f := Polynomial.C)
  have hA_full : A = ∑ m ∈ Finset.range (2 * k + 1),
      c m • (tX ^ m • (B ^ m).map Polynomial.C) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * k + 1)) Even]
    have hodd : ∑ m ∈ (Finset.range (2 * k + 1)).filter (fun m ↦ ¬Even m),
        c m • (tX ^ m • (B ^ m).map Polynomial.C) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have ho : Odd m := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hm).2
      simp [c, coeff_hirzebruchLSeries_of_odd ℚ ho]
    rw [hodd, add_zero]
    refine Finset.sum_bij (fun j _ ↦ 2 * j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
        have := Finset.mem_range.mp hj; omega), ⟨j, by omega⟩⟩)
      (fun j₁ _ j₂ _ h ↦ by omega)
      (fun m hm ↦ by
        obtain ⟨h1, ⟨j, rfl⟩⟩ := Finset.mem_filter.mp hm
        have := Finset.mem_range.mp h1
        exact ⟨j, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun _ _ ↦ rfl)
  have hderiv : tX • A.map Polynomial.derivative =
      ∑ m ∈ Finset.range (2 * k + 1),
        ((m : ℝ) * c m) • (tX ^ m • (B ^ m).map Polynomial.C) := by
    rw [hA_full, matrix_map_sum _ _ Polynomial.derivative Polynomial.derivative_zero
      (fun _ _ ↦ Polynomial.derivative_add), Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    apply Matrix.ext; intro p q
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    exact X_mul_deriv_smul_X_pow_mul_C (c m) m ((B ^ m) p q)
  have hsq : A ^ 2 = ∑ m ∈ Finset.range (2 * k + 1),
      ((PowerSeries.coeff m ((hirzebruchLSeries ℚ) ^ 2) : ℚ) : ℝ) •
        (tX ^ m • (B ^ m).map Polynomial.C) := by
    rw [sq, hA_full, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hterm : ∀ i j : ℕ,
        (c i • (tX ^ i • (B ^ i).map Polynomial.C)) *
          (c j • (tX ^ j • (B ^ j).map Polynomial.C)) =
        (c i * c j) • (tX ^ (i + j) • (B ^ (i + j)).map Polynomial.C) := fun i j ↦ by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        smul_smul, ← pow_add, hmap_pow i, hmap_pow j, hmap_pow (i + j), ← pow_add]
    simp_rw [hterm]
    rw [← Finset.sum_product']
    have hsplit : ∑ x ∈ Finset.range (2 * k + 1) ×ˢ Finset.range (2 * k + 1),
        (c x.1 * c x.2) • (tX ^ (x.1 + x.2) • (B ^ (x.1 + x.2)).map Polynomial.C) =
        ∑ m ∈ Finset.range (2 * k + 1),
          (∑ x ∈ Finset.antidiagonal m, c x.1 * c x.2) •
            (tX ^ m • (B ^ m).map Polynomial.C) := by
      have hbi : ∑ m ∈ Finset.range (2 * k + 1),
          (∑ x ∈ Finset.antidiagonal m, c x.1 * c x.2) •
            (tX ^ m • (B ^ m).map Polynomial.C) =
          ∑ x ∈ (Finset.range (2 * k + 1)).biUnion Finset.antidiagonal,
            (c x.1 * c x.2) • (tX ^ (x.1 + x.2) • (B ^ (x.1 + x.2)).map Polynomial.C) := by
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun x hx ↦ by rw [Finset.mem_antidiagonal.mp hx]
        · intro a _ b _ hab
          change Disjoint (Finset.antidiagonal a) (Finset.antidiagonal b)
          rw [Finset.disjoint_left]
          intro p ha hb
          exact hab ((Finset.mem_antidiagonal.mp ha).symm.trans (Finset.mem_antidiagonal.mp hb))
      rw [hbi]
      symm
      refine Finset.sum_subset ?_ ?_
      · intro x hx
        obtain ⟨m, hm, hmem⟩ := Finset.mem_biUnion.mp hx
        have hlt := Finset.mem_range.mp hm
        have hsum := Finset.mem_antidiagonal.mp hmem
        exact Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      · intro x _ hnot
        have hgt : 2 * k < x.1 + x.2 := by
          by_contra hle
          exact hnot (Finset.mem_biUnion.mpr ⟨x.1 + x.2, Finset.mem_range.mpr (by omega),
            Finset.mem_antidiagonal.mpr rfl⟩)
        rw [hB _ hgt, Matrix.map_zero Polynomial.C (map_zero _), smul_zero, smul_zero]
    rw [hsplit]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    rw [sq, PowerSeries.coeff_mul, Rat.cast_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [c]
  have hX2 : (tX ^ 2) • (B ^ 2).map Polynomial.C =
      ∑ m ∈ Finset.range (2 * k + 1),
        (if m = 2 then (1 : ℝ) else 0) • (tX ^ m • (B ^ m).map Polynomial.C) := by
    by_cases hk : k = 0
    · subst hk
      simp [hB 2 (by omega), Matrix.map_zero Polynomial.C (map_zero _)]
    · rw [Finset.sum_eq_single 2]
      · simp
      · intro m _ hne; simp [hne]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  rw [hderiv, hsq, hA_full, hX2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← sub_smul, ← add_smul]
  congr 1
  have hric := congrArg ((↑) : ℚ → ℝ) (coeff_hirzebruchLSeries_riccati ℚ m)
  by_cases hm : m = 2 <;> simpa [c, hm] using hric

/-- Matrix Riccati identity `t A'(t) = A(t) - A(t)^2 + t^2 ((1/2) Ω)^2` whenever
`((1/2) Ω)^m = 0` for all `m > 2 * k`. -/
public theorem mehlerA_riccati {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (k : ℕ) (Ω : Matrix (Fin n) (Fin n) R)
    (hΩ : ∀ m, 2 * k < m → ((1 / 2 : ℝ) • Ω) ^ m = 0) :
    (Polynomial.X : Polynomial R) • (mehlerA k Ω).map Polynomial.derivative =
      mehlerA k Ω - (mehlerA k Ω) ^ 2 +
        ((Polynomial.X : Polynomial R) ^ 2) • (((1 / 2 : ℝ) • Ω) ^ 2).map Polynomial.C :=
  mehlerA_riccati_aux k ((1 / 2 : ℝ) • Ω) hΩ

/-- Determinant ODE `t ∂_t (log J(t)) = -(1/2) t tr(A_red(t))`. -/
public theorem X_mul_deriv_mehlerLogJ {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (k : ℕ) (Ω : Matrix (Fin n) (Fin n) R) :
    Polynomial.X * Polynomial.derivative (mehlerLogJ k Ω) =
      -((1 / 2 : ℝ) • (Polynomial.X * Matrix.trace (mehlerARed k Ω))) := by
  let tX : Polynomial R := Polynomial.X
  change tX * Polynomial.derivative (∑ j ∈ Finset.Icc 1 k, _) =
    -((1 / 2 : ℝ) • (tX * Matrix.trace (∑ j ∈ Finset.Icc 1 k, _)))
  rw [map_sum, Finset.mul_sum, Matrix.trace_sum, Finset.mul_sum, Finset.smul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have ⟨h1, _⟩ := Finset.mem_Icc.mp hj
  have hode := congrArg ((↑) : ℚ → ℝ)
    (coeff_logOf_rescale_two_aHatSeries_eq ℚ (n := 2 * j) (by omega))
  simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_neg] at hode
  rw [X_mul_deriv_smul_X_pow_mul_C, poly_C_smul, mul_smul_comm, smul_smul,
    Matrix.trace_smul, Matrix.trace_smul, matrix_trace_map_C,
    mul_smul_comm, smul_eq_mul, ← mul_assoc tX, ← pow_succ',
    show 2 * j - 1 + 1 = 2 * j by omega, smul_smul, ← neg_smul]
  congr 1
  have hode' : ((2 * j : ℕ) : ℝ) *
      ((PowerSeries.coeff (2 * j) (PowerSeries.logOf (PowerSeries.rescale 2 (aHatSeries ℚ))) :
        ℚ) : ℝ) = -((PowerSeries.coeff (2 * j) (hirzebruchLSeries ℚ) : ℚ) : ℝ) := by
    simpa [Nat.cast_mul] using hode
  rw [hode']
  ring

/-- Entries of `(-cliffQuadMat Ω)^m` lie in `⋀[ℝ]^(2 * m)`. -/
public theorem neg_cliffQuadMat_pow_mem_exteriorPower {n : ℕ}
    (Ω : Matrix (Fin n) (Fin n) (EvenExterior n))
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin n → ℝ)) ∈ ⋀[ℝ]^2 (Fin n → ℝ)) :
    ∀ (m : ℕ) (S₁ S₂ : Finset (Fin n)),
      ((((-cliffQuadMat Ω) ^ m) S₁ S₂ : EvenExterior n) :
        ExteriorAlgebra ℝ (Fin n → ℝ)) ∈ ⋀[ℝ]^(2 * m) (Fin n → ℝ)
  | 0, S₁, S₂ => by
    rw [pow_zero, Matrix.one_apply, mul_zero]
    split_ifs
    · exact SetLike.GradedOne.one_mem
    · exact Submodule.zero_mem _
  | m + 1, S₁, S₂ => by
    rw [pow_succ, Matrix.mul_apply, mul_add, mul_one, evenExterior_coe_sum]
    refine Submodule.sum_mem _ fun S₃ _ ↦ ?_
    have hc : (((-cliffQuadMat Ω) S₃ S₂ : EvenExterior n) :
        ExteriorAlgebra ℝ (Fin n → ℝ)) ∈ ⋀[ℝ]^2 (Fin n → ℝ) := by
      rw [Matrix.neg_apply, Subalgebra.coe_neg]
      refine Submodule.neg_mem _ ?_
      rw [cliffQuadMat_def, Matrix.smul_apply, Matrix.sum_apply, SetLike.val_smul]
      refine Submodule.smul_mem _ _ ?_
      rw [evenExterior_coe_sum]
      refine Submodule.sum_mem _ fun p _ ↦ ?_
      rw [Matrix.sum_apply, evenExterior_coe_sum]
      refine Submodule.sum_mem _ fun q _ ↦ ?_
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Subalgebra.coe_mul,
        Algebra.algebraMap_eq_smul_one, SetLike.val_smul, OneMemClass.coe_one, mul_smul_comm,
        mul_one]
      exact Submodule.smul_mem _ _ (hdeg p q)
    exact SetLike.GradedMul.mul_mem
      (neg_cliffQuadMat_pow_mem_exteriorPower Ω hdeg m S₁ S₃) hc

/-- Above exterior degree `n`, powers `(-cliffQuadMat Ω)^m` vanish whenever `n < 2 * m`. -/
public theorem cliffQuadMat_pow_eq_zero_of_gt {n m : ℕ}
    (Ω : Matrix (Fin n) (Fin n) (EvenExterior n))
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin n → ℝ)) ∈ ⋀[ℝ]^2 (Fin n → ℝ))
    (hm : n < 2 * m) :
    (-cliffQuadMat Ω) ^ m = 0 := by
  apply Matrix.ext; intro S₁ S₂; apply Subtype.ext
  exact eq_zero_of_mem_exteriorPower_gt hm
    (neg_cliffQuadMat_pow_mem_exteriorPower Ω hdeg m S₁ S₂)

/-- Derivative ODE `∂_t E(t) = -F(Ω) E(t)` for the truncated right-Clifford exponential
`mehlerE k Ω` whenever `(-cliffQuadMat Ω) ^ (2 * k + 1) = 0`. -/
public theorem deriv_mehlerE {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (k : ℕ) (Ω : Matrix (Fin n) (Fin n) R)
    (hΩ : (-cliffQuadMat Ω) ^ (2 * k + 1) = 0) :
    (mehlerE k Ω).map Polynomial.derivative =
      (-cliffQuadMat Ω).map Polynomial.C * mehlerE k Ω := by
  let tX : Polynomial R := Polynomial.X
  let M := -cliffQuadMat Ω
  change (∑ d ∈ Finset.range (2 * k + 1),
      ((d.factorial : ℝ)⁻¹) • (tX ^ d • (M ^ d).map Polynomial.C)).map Polynomial.derivative =
    M.map Polynomial.C * (∑ d ∈ Finset.range (2 * k + 1),
      ((d.factorial : ℝ)⁻¹) • (tX ^ d • (M ^ d).map Polynomial.C))
  rw [matrix_map_sum _ _ Polynomial.derivative Polynomial.derivative_zero
    (fun _ _ ↦ Polynomial.derivative_add), Finset.sum_range_succ', Matrix.mul_sum,
    Finset.sum_range_succ]
  have hzero : (((0 : ℕ).factorial : ℝ)⁻¹ •
      (tX ^ 0 • (M ^ 0).map Polynomial.C)).map Polynomial.derivative = 0 := by
    apply Matrix.ext; intro I J
    simp only [Matrix.map_apply, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
      one_smul, Polynomial.derivative_C, Matrix.zero_apply]
  have hlast : M.map Polynomial.C *
      (((2 * k).factorial : ℝ)⁻¹ •
        (tX ^ (2 * k) • (M ^ (2 * k)).map Polynomial.C)) = 0 := by
    rw [Matrix.mul_smul, Matrix.mul_smul, ← Matrix.map_mul (f := Polynomial.C), ← pow_succ',
      hΩ, Matrix.map_zero Polynomial.C (map_zero _), smul_zero, smul_zero]
  rw [hzero, add_zero, hlast, add_zero]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.mul_smul, ← Matrix.map_mul (f := Polynomial.C), ← pow_succ']
  apply Matrix.ext; intro I J
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  exact deriv_inv_factorial_smul_X_pow_mul_C d ((M ^ (d + 1)) I J)

/-- Predicate that every `(t, x)`-coefficient of `p` lies in `⨆ r ≥ s, ⋀[ℝ]^r`. -/
@[expose] public def PolyMvMemGe {n : ℕ} (s : ℕ)
    (p : Polynomial (MvPolynomial (Fin n) (EvenExterior n))) : Prop :=
  ∀ m d, (((p.coeff m).coeff d : EvenExterior n) : ExteriorAlgebra ℝ (Fin n → ℝ)) ∈
    ⨆ r ≥ s, ⋀[ℝ]^r (Fin n → ℝ)

private lemma exterior_ge_mul {n s₁ s₂ : ℕ} {x y : ExteriorAlgebra ℝ (Fin n → ℝ)}
    (hx : x ∈ ⨆ r ≥ s₁, ⋀[ℝ]^r (Fin n → ℝ))
    (hy : y ∈ ⨆ r ≥ s₂, ⋀[ℝ]^r (Fin n → ℝ)) :
    x * y ∈ ⨆ r ≥ s₁ + s₂, ⋀[ℝ]^r (Fin n → ℝ) := by
  let S := ⨆ r ≥ s₁ + s₂, ⋀[ℝ]^r (Fin n → ℝ)
  have hx_mul : ∀ r₁ ≥ s₁, ∀ a ∈ ⋀[ℝ]^r₁ (Fin n → ℝ), a * y ∈ S := by
    intro r₁ hr₁ a ha
    have hle : (⨆ r₂ ≥ s₂, ⋀[ℝ]^r₂ (Fin n → ℝ)) ≤ S.comap (LinearMap.mulLeft ℝ a) :=
      iSup_le fun r₂ ↦ iSup_le fun hr₂ b hb ↦
        Submodule.mem_iSup_of_mem (r₁ + r₂)
          (Submodule.mem_iSup_of_mem (by omega) (SetLike.GradedMul.mul_mem ha hb))
    exact hle hy
  exact (iSup_le fun r₁ ↦ iSup_le fun hr₁ a ha ↦ hx_mul r₁ hr₁ a ha :
    (⨆ r₁ ≥ s₁, ⋀[ℝ]^r₁ (Fin n → ℝ)) ≤ S.comap (LinearMap.mulRight ℝ y)) hx

private lemma polyMvMemGe_sum {n s : ℕ} {ι : Type*} (t : Finset ι)
    (f : ι → Polynomial (MvPolynomial (Fin n) (EvenExterior n)))
    (hf : ∀ i ∈ t, PolyMvMemGe s (f i)) :
    PolyMvMemGe s (∑ i ∈ t, f i) := fun m d ↦ by
  rw [Polynomial.finsetSum_coeff,
    show (∑ i ∈ t, (f i).coeff m).coeff d = ∑ i ∈ t, ((f i).coeff m).coeff d from
      map_sum (MvPolynomial.lcoeff _ d) _ _,
    evenExterior_coe_sum]
  exact Submodule.sum_mem _ fun i hi ↦ hf i hi m d

/-- Multiplicativity of exterior-degree lower bounds: if `p` has degree `≥ s₁` and `q` has
degree `≥ s₂`, then `p * q` has degree `≥ s₁ + s₂`. -/
public theorem polyMvMemGe_mul {n s₁ s₂ : ℕ}
    {p q : Polynomial (MvPolynomial (Fin n) (EvenExterior n))}
    (hp : PolyMvMemGe s₁ p) (hq : PolyMvMemGe s₂ q) :
    PolyMvMemGe (s₁ + s₂) (p * q) := fun m d ↦ by
  rw [Polynomial.coeff_mul,
    show (∑ x ∈ Finset.antidiagonal m, p.coeff x.1 * q.coeff x.2).coeff d =
      ∑ x ∈ Finset.antidiagonal m, (p.coeff x.1 * q.coeff x.2).coeff d from
      map_sum (MvPolynomial.lcoeff _ d) _ _,
    evenExterior_coe_sum]
  refine Submodule.sum_mem _ fun x _ ↦ ?_
  rw [MvPolynomial.coeff_mul, evenExterior_coe_sum]
  exact Submodule.sum_mem _ fun y _ ↦ exterior_ge_mul (hp x.1 y.1) (hq x.2 y.2)

/-- Powers `p ^ m` of a polynomial in degree `≥ s` lie in degree `≥ m * s`. -/
public theorem polyMvMemGe_pow {n s : ℕ} {p : Polynomial (MvPolynomial (Fin n) (EvenExterior n))}
    (hp : PolyMvMemGe s p) :
    ∀ m : ℕ, PolyMvMemGe (m * s) (p ^ m)
  | 0 => fun m d ↦ by
    rw [pow_zero, zero_mul]
    by_cases hm : m = 0 <;> by_cases hd : 0 = d
    · subst hm hd
      simp only [AddMonoidAlgebra.coeff_one_zero, OneMemClass.coe_one]
      exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (Nat.zero_le 0)
        SetLike.GradedOne.one_mem)
    · subst hm; simp [MvPolynomial.coeff_one, hd]
    · simp [Polynomial.coeff_one, hm]
    · simp [Polynomial.coeff_one, hm]
  | m + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact polyMvMemGe_mul (polyMvMemGe_pow hp m) hp

/-- Any polynomial over `EvenExterior n` supported strictly above exterior degree `n` is `0`. -/
public theorem polyMvMemGe_eq_zero {n s : ℕ}
    {p : Polynomial (MvPolynomial (Fin n) (EvenExterior n))} (hs : n < s)
    (hp : PolyMvMemGe s p) : p = 0 := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
  apply MvPolynomial.ext; intro d
  rw [Polynomial.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  apply Subtype.ext
  have hbot : (⨆ r ≥ s, ⋀[ℝ]^r (Fin n → ℝ)) ≤ ⊥ :=
    iSup_le fun r ↦ iSup_le fun hr x hx ↦
      (Submodule.mem_bot ℝ).mpr (eq_zero_of_mem_exteriorPower_gt (by omega) hx)
  exact (Submodule.mem_bot ℝ).mp (hbot (hp m d))

/-- The `t`-derivative preserves `PolyMvMemGe s`. -/
public theorem polyMvMemGe_polyDeriv {n s : ℕ}
    {p : Polynomial (MvPolynomial (Fin n) (EvenExterior n))} (hp : PolyMvMemGe s p) :
    PolyMvMemGe s (polyDeriv _ p) := fun m d ↦ by
  rw [polyDeriv_apply, Polynomial.coeff_derivative]
  have hmul : p.coeff (m + 1) * ((m : MvPolynomial (Fin n) (EvenExterior n)) + 1) =
      ((m + 1 : ℕ) : ℝ) • p.coeff (m + 1) := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      mul_comm (p.coeff (m + 1))]
  rw [hmul, MvPolynomial.coeff_smul, SetLike.val_smul]
  exact Submodule.smul_mem _ _ (hp (m + 1) d)

/-- Partial derivatives `liftPolyDeriv (mvPderiv n (EvenExterior n) a)` preserve `PolyMvMemGe s`.
-/
public theorem polyMvMemGe_polyPderiv {n s : ℕ} (a : Fin n)
    {p : Polynomial (MvPolynomial (Fin n) (EvenExterior n))} (hp : PolyMvMemGe s p) :
    PolyMvMemGe s (liftPolyDeriv (mvPderiv n (EvenExterior n) a) p) := fun m d ↦ by
  rw [coeff_liftPolyDeriv, mvPderiv_apply, MvPolynomial.coeff_pderiv]
  have hcast : (p.coeff m).coeff (d + Finsupp.single a 1) * ((d a : EvenExterior n) + 1) =
      ((d a + 1 : ℕ) : ℝ) • (p.coeff m).coeff (d + Finsupp.single a 1) := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      mul_comm ((p.coeff m).coeff _)]
  rw [hcast, SetLike.val_smul]
  exact Submodule.smul_mem _ _ (hp m (d + Finsupp.single a 1))

/-- The Euler operator `liftPolyDeriv (mvEulerOp n (EvenExterior n))` preserves `PolyMvMemGe s`. -/
public theorem polyMvMemGe_polyEuler {n s : ℕ}
    {p : Polynomial (MvPolynomial (Fin n) (EvenExterior n))} (hp : PolyMvMemGe s p) :
    PolyMvMemGe s (liftPolyDeriv (mvEulerOp n (EvenExterior n)) p) := fun m d ↦ by
  rw [coeff_liftPolyDeriv, mvEulerOp_apply]
  have hsum_coeff :
      (∑ a : Fin n, MvPolynomial.X a * MvPolynomial.pderiv a (p.coeff m)).coeff d =
      ∑ a : Fin n, (MvPolynomial.X a * MvPolynomial.pderiv a (p.coeff m)).coeff d :=
    map_sum (MvPolynomial.lcoeff (EvenExterior n) d) _ _
  rw [hsum_coeff, evenExterior_coe_sum]
  refine Submodule.sum_mem _ fun a _ ↦ ?_
  rw [MvPolynomial.coeff_X_mul']
  split_ifs with h
  · rw [MvPolynomial.coeff_pderiv]
    let d' : Fin n →₀ ℕ := d - Finsupp.single a 1
    have hcast : (p.coeff m).coeff (d' + Finsupp.single a 1) * ((d' a : EvenExterior n) + 1) =
        ((d' a + 1 : ℕ) : ℝ) • (p.coeff m).coeff (d' + Finsupp.single a 1) := by
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        mul_comm ((p.coeff m).coeff _)]
    change ((p.coeff m).coeff (d' + Finsupp.single a 1) *
        ((d' a : EvenExterior n) + 1) : EvenExterior n).val ∈ _
    rw [hcast, SetLike.val_smul]
    exact Submodule.smul_mem _ _ (hp m _)
  · exact Submodule.zero_mem _

private lemma coeff_X_mul_X_eq_ite {n : ℕ} {R : Type*} [CommSemiring R] (a b : Fin n)
    (d : Fin n →₀ ℕ) :
    (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin n) R).coeff d =
      if Finsupp.single a 1 + Finsupp.single b 1 = d then 1 else 0 := by
  change (MvPolynomial.monomial (Finsupp.single a 1) (1 : R) *
    MvPolynomial.monomial (Finsupp.single b 1) 1).coeff d = _
  rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]

/-- All coefficients of `mehlerLogU k Ω` lie in exterior degree `≥ 4`. -/
public theorem mehlerLogU_mem_ge_four {n : ℕ} (k : ℕ)
    (Ω : Matrix (Fin n) (Fin n) (EvenExterior n))
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin n → ℝ)) ∈ ⋀[ℝ]^2 (Fin n → ℝ)) :
    PolyMvMemGe 4 (mehlerLogU k Ω) := by
  have hlogJ : PolyMvMemGe 4 ((mehlerLogJ k Ω).map MvPolynomial.C) := by
    dsimp only [mehlerLogJ]
    rw [Polynomial.map_sum]
    refine polyMvMemGe_sum _ _ fun j hj ↦ ?_
    have ⟨h1, _⟩ := Finset.mem_Icc.mp hj
    intro m d
    simp only [Polynomial.coeff_map, AddMonoidAlgebra.coeff_smul_apply,
      Polynomial.coeff_X_pow_mul', Polynomial.coeff_C, MvPolynomial.coeff_C]
    split_ifs with h1' h2' hd
    · simp only [SetLike.val_smul]
      refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
      have htr := trace_matrix_pow_mem_exteriorPower ((1 / 2 : ℝ) • Ω)
        (fun p q ↦ Submodule.smul_mem _ _ (hdeg p q)) (2 * j)
      exact Submodule.mem_iSup_of_mem (2 * (2 * j)) (Submodule.mem_iSup_of_mem (by omega) htr)
    · simp
    · simp
    · simp
  have hphi : PolyMvMemGe 4 (mehlerPhi k Ω) := by
    change PolyMvMemGe 4 ((1 / 4 : ℝ) • ∑ a : Fin n, ∑ b : Fin n, _)
    intro m d
    rw [AddMonoidAlgebra.coeff_smul_apply, MvPolynomial.coeff_smul, SetLike.val_smul]
    refine Submodule.smul_mem _ _ ?_
    have hsum : PolyMvMemGe 4 (∑ a : Fin n, ∑ b : Fin n,
        (mehlerARed k Ω a b).map MvPolynomial.C *
          Polynomial.C (MvPolynomial.X a * MvPolynomial.X b)) := by
      refine polyMvMemGe_sum _ _ fun a _ ↦ polyMvMemGe_sum _ _ fun b _ ↦ ?_
      dsimp only [mehlerARed]
      rw [Matrix.sum_apply, Polynomial.map_sum, Finset.sum_mul]
      refine polyMvMemGe_sum _ _ fun j hj ↦ ?_
      have ⟨h1, _⟩ := Finset.mem_Icc.mp hj
      intro m' d'
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Polynomial.coeff_mul_C,
        Polynomial.coeff_map, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow]
      split_ifs with hm'
      · rw [one_mul, MvPolynomial.coeff_C_mul, coeff_X_mul_X_eq_ite]
        split_ifs with heq
        · rw [mul_one, SetLike.val_smul]
          refine Submodule.smul_mem _ _ ?_
          exact Submodule.mem_iSup_of_mem (2 * (2 * j))
            (Submodule.mem_iSup_of_mem (by omega)
              (halfCurvature_pow_mem_exteriorPower Ω hdeg (2 * j) a b))
        · simp
      · simp
    exact hsum m d
  intro m d
  change (((((mehlerLogJ k Ω).map MvPolynomial.C - mehlerPhi k Ω).coeff m).coeff d :
      EvenExterior n) : ExteriorAlgebra ℝ (Fin n → ℝ)) ∈ _
  rw [Polynomial.coeff_sub, mvCoeff_sub, Subalgebra.coe_sub]
  exact Submodule.sub_mem _ (hlogJ m d) (hphi m d)

/-- Nilpotency of `mehlerLogU k Ω`: `(mehlerLogU k Ω) ^ m = 0` whenever `n < 4 * m`. -/
public theorem mehlerLogU_pow_eq_zero_of_gt {n : ℕ} (k m : ℕ)
    (Ω : Matrix (Fin n) (Fin n) (EvenExterior n))
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin n → ℝ)) ∈ ⋀[ℝ]^2 (Fin n → ℝ))
    (hm : n < 4 * m) :
    (mehlerLogU k Ω) ^ m = 0 :=
  polyMvMemGe_eq_zero (by omega) (polyMvMemGe_pow (mehlerLogU_mem_ge_four k Ω hdeg) m)

end MehlerBuildingBlocks

end PaperLib
