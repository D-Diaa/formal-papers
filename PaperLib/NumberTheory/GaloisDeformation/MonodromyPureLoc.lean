/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local Monodromy Nilpotency and Weight-Purity Vanishing Along Unitary Families

This module develops the algebraic theory of local Weil-Deligne monodromy operators at finite
places away from the residual characteristic and establishes off-diagonal and global monodromy
vanishing criteria for generalized matrix algebra (GMA) families and weight-pure specializations,
following Joel Bellaiche and Gaetan Chenevier (2009), *Families of Galois representations and
Selmer groups*, Asterisque 324, Soc. Math. France, Section 6.8 (Lemma 6.8.3) and Section 8.2.3,
together with Spencer Bloch and Kazuya Kato (1990), *L-functions and Tamagawa numbers of motives*,
in *The Grothendieck Festschrift*, Vol. I, Progr. Math. 86, Birkhauser, Section 3.

1. **Grothendieck monodromy intertwining algebra**:
   for Weil-Deligne operator pairs $(\Phi, N)$ with local norm scalar $q_v$ satisfying
   $\Phi N = q_v N \Phi$, we prove iterated power intertwining $\Phi^j N^k = q_v^{jk} N^k \Phi^j$,
   polynomial shift intertwining $P(\Phi) N = N P(q_v \Phi)$ via `weilDelignePolyScale`, module
   endomorphism compatibility via `weilDeligneFrobEndo` and `weilDeligneMonodromyEndo`, shifted
   characteristic-polynomial nilpotency bounds, and Grothendieck's universal algebraic nilpotency
   theorem `W.monodromyMat ^ n = 0` when $\det(\Phi)$ and $q_v^m - 1$ ($1 \le m \le n$) are units.
2. **Off-diagonal GMA block intertwining and Sylvester-Cayley-Hamilton vanishing**:
   for $(d_1, d_2)$-block and $r$-block GMA decompositions, we extract the rectangular block
   relation $\Phi_1 N_{12} = q_v N_{12} \Phi_2$, prove polynomial shift intertwining for arbitrary
   rectangular blocks, establish vanishing $N_{12} = 0$ from invertible shifted annihilators,
   coprime annihilating polynomials, scalar blocks, conjugate-diagonal blocks, and $2 \times 2$
   trace-determinant evaluations.
3. **Weil-Deligne weight purity and reduction modulo ideals along families**:
   we analyze pure integer weight norm-squared gaps $q_v^{w_2 + 2} - q_v^{w_1}$, prove eigenvalue
   ratio separation and monodromy vanishing in equal pure weight $w_1 = w_2 = w$ for $q_v \ge 2$,
   establish functoriality modulo ideals $\mathfrak{m}_x \subset A$, lift residual unit shifted
   determinants over local rings, and deduce global vanishing over reduced families with
   $\bigcap_x \mathfrak{m}_x = (0)$.
4. **Ground realizations and hypothesis-sharpness counterexamples**:
   we construct non-scalar ground realizations over $\mathbb{Z}$, $\mathbb{Q}$, and
   $\mathbb{Z}/7\mathbb{Z}$ and prove five sharpness counterexamples demonstrating necessity of
   Frobenius ratio non-collision, residue norm non-congruence, norm invertibility, equal weight
   purity, and residual shifted-determinant invertibility.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.MonodromyPureLoc

open Matrix Polynomial

universe u v

/-! ### 1. Grothendieck Monodromy Intertwining Algebra -/

section GrothendieckIntertwining

/-- Concrete $n \times n$ matrix Weil-Deligne operator pair $(\Phi, N)$ over a ring $R$ equipped
with a local Frobenius norm scalar $q_v \in R$. -/
structure WeilDeligneOperatorPair (n : ℕ) (R : Type u) where
  /-- The local Frobenius norm scalar $q_v \in R$. -/
  normScalar : R
  /-- The $n \times n$ Frobenius matrix $\Phi \in M_n(R)$. -/
  frobMat : Matrix (Fin n) (Fin n) R
  /-- The $n \times n$ monodromy matrix $N \in M_n(R)$. -/
  monodromyMat : Matrix (Fin n) (Fin n) R

/-- Grothendieck's local monodromy relation $\Phi N = q_v N \Phi$ for a
`WeilDeligneOperatorPair`. -/
def weilDeligneIntertwines {n : ℕ} {R : Type u} [CommSemiring R]
    (W : WeilDeligneOperatorPair n R) : Prop :=
  W.frobMat * W.monodromyMat = W.normScalar • (W.monodromyMat * W.frobMat)

/-- Linear endomorphism on $R^n$ induced by the Frobenius matrix of `W`. -/
def weilDeligneFrobEndo {n : ℕ} {R : Type u} [CommSemiring R]
    (W : WeilDeligneOperatorPair n R) : Module.End R (Fin n → R) :=
  Matrix.toLin' W.frobMat

/-- Linear endomorphism on $R^n$ induced by the monodromy matrix of `W`. -/
def weilDeligneMonodromyEndo {n : ℕ} {R : Type u} [CommSemiring R]
    (W : WeilDeligneOperatorPair n R) : Module.End R (Fin n → R) :=
  Matrix.toLin' W.monodromyMat

/-- Base change of a `WeilDeligneOperatorPair` along a ring homomorphism $\varphi : R \to+* S$. -/
def weilDeligneMapRing {n : ℕ} {R : Type u} {S : Type v} [Semiring R] [Semiring S]
    (φ : R →+* S) (W : WeilDeligneOperatorPair n R) : WeilDeligneOperatorPair n S where
  normScalar := φ W.normScalar
  frobMat := W.frobMat.map φ
  monodromyMat := W.monodromyMat.map φ

/-- Norm-scalar projection of `weilDeligneMapRing`. -/
@[scoped simp]
theorem weilDeligneMapRing_normScalar {n : ℕ} {R : Type u} {S : Type v} [Semiring R] [Semiring S]
    (φ : R →+* S) (W : WeilDeligneOperatorPair n R) :
    (weilDeligneMapRing φ W).normScalar = φ W.normScalar := rfl

/-- Frobenius-matrix projection of `weilDeligneMapRing`. -/
@[scoped simp]
theorem weilDeligneMapRing_frobMat {n : ℕ} {R : Type u} {S : Type v} [Semiring R] [Semiring S]
    (φ : R →+* S) (W : WeilDeligneOperatorPair n R) :
    (weilDeligneMapRing φ W).frobMat = W.frobMat.map φ := rfl

/-- Monodromy-matrix projection of `weilDeligneMapRing`. -/
@[scoped simp]
theorem weilDeligneMapRing_monodromyMat {n : ℕ} {R : Type u} {S : Type v} [Semiring R] [Semiring S]
    (φ : R →+* S) (W : WeilDeligneOperatorPair n R) :
    (weilDeligneMapRing φ W).monodromyMat = W.monodromyMat.map φ := rfl

/-- The $q_v$-scaled polynomial shift $P(q_v X) \in R[X]$ governing Frobenius-monodromy
commutation. -/
noncomputable def weilDelignePolyScale {R : Type u} [CommSemiring R]
    (qv : R) (P : Polynomial R) : Polynomial R :=
  P.comp (Polynomial.C qv * Polynomial.X)

/-- Evaluating `weilDelignePolyScale` on the zero polynomial gives zero. -/
@[scoped simp]
theorem weilDelignePolyScale_zero {R : Type u} [CommSemiring R] (qv : R) :
    weilDelignePolyScale qv (0 : Polynomial R) = 0 := by simp [weilDelignePolyScale]

/-- Scaling a constant polynomial `C r` leaves `C r` fixed. -/
@[scoped simp]
theorem weilDelignePolyScale_C {R : Type u} [CommSemiring R] (qv r : R) :
    weilDelignePolyScale qv (Polynomial.C r) = Polynomial.C r := by simp [weilDelignePolyScale]

/-- Scaling the indeterminate `X` multiplies it by `C qv`. -/
@[scoped simp]
theorem weilDelignePolyScale_X {R : Type u} [CommSemiring R] (qv : R) :
    weilDelignePolyScale qv Polynomial.X = Polynomial.C qv * Polynomial.X := by
  simp [weilDelignePolyScale]

/-- `weilDelignePolyScale` is additive in the polynomial argument. -/
theorem weilDelignePolyScale_add {R : Type u} [CommSemiring R] (qv : R) (P Q : Polynomial R) :
    weilDelignePolyScale qv (P + Q) = weilDelignePolyScale qv P + weilDelignePolyScale qv Q := by
  simp [weilDelignePolyScale, Polynomial.add_comp]

/-- `weilDelignePolyScale` is multiplicative in the polynomial argument. -/
theorem weilDelignePolyScale_mul {R : Type u} [CommSemiring R] (qv : R) (P Q : Polynomial R) :
    weilDelignePolyScale qv (P * Q) = weilDelignePolyScale qv P * weilDelignePolyScale qv Q := by
  simp [weilDelignePolyScale, Polynomial.mul_comp]

/-- Scalar evaluation of `weilDelignePolyScale qv P` at $x \in R$ equals $P(q_v x)$. -/
theorem weilDelignePolyScale_eval {R : Type u} [CommSemiring R] (qv x : R) (P : Polynomial R) :
    (weilDelignePolyScale qv P).eval x = P.eval (qv * x) := by
  simp [weilDelignePolyScale, Polynomial.eval_comp]

/-- Algebra evaluation of `weilDelignePolyScale qv P` at $A \in E$ equals `aeval (qv • A) P`. -/
theorem weilDelignePolyScale_aeval {R : Type u} {E : Type v} [CommSemiring R] [Semiring E]
    [Algebra R E] (qv : R) (A : E) (P : Polynomial R) :
    Polynomial.aeval A (weilDelignePolyScale qv P) = Polynomial.aeval (qv • A) P := by
  rw [weilDelignePolyScale, Polynomial.aeval_comp]
  congr 1
  rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.smul_def]

/-- The $k$-th coefficient of $P(q_v X)$ equals $q_v^k$ times the $k$-th coefficient of $P$. -/
theorem weilDelignePolyScale_coeff {R : Type u} [CommSemiring R] (qv : R)
    (P : Polynomial R) (k : ℕ) :
    (weilDelignePolyScale qv P).coeff k = qv ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [weilDelignePolyScale_add, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial m a =>
    have hcomp : weilDelignePolyScale qv (Polynomial.monomial m a) =
        Polynomial.monomial m (a * qv ^ m) := by
      rw [weilDelignePolyScale, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow,
        ← mul_assoc, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hcomp, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases hmk : m = k
    · subst hmk
      simp [mul_comm]
    · simp [hmk]

/-- In any $R$-algebra $E$, Grothendieck's relation $\Phi N = q_v N \Phi$ implies
$\Phi^k N = q_v^k N \Phi^k$ for all $k \in \mathbb{N}$. -/
theorem monodromy_frob_pow_intertwine {R : Type u} {E : Type v} [CommSemiring R]
    [Semiring E] [Algebra R E] {qv : R} {Φ N : E} (h : Φ * N = qv • (N * Φ)) (k : ℕ) :
    Φ ^ k * N = (qv ^ k) • (N * Φ ^ k) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    calc
      Φ ^ (k + 1) * N = Φ ^ k * (Φ * N) := by rw [pow_succ, mul_assoc]
      _ = Φ ^ k * (qv • (N * Φ)) := by rw [h]
      _ = qv • ((Φ ^ k * N) * Φ) := by rw [mul_smul_comm, mul_assoc]
      _ = qv • (((qv ^ k) • (N * Φ ^ k)) * Φ) := by rw [ih]
      _ = (qv ^ (k + 1)) • (N * Φ ^ (k + 1)) := by
        rw [smul_mul_assoc, smul_smul, pow_succ', mul_assoc, ← pow_succ]

/-- In any $R$-algebra $E$, Grothendieck's relation $\Phi N = q_v N \Phi$ implies
$\Phi N^k = q_v^k N^k \Phi$ for all $k \in \mathbb{N}$. -/
theorem monodromy_pow_intertwine {R : Type u} {E : Type v} [CommSemiring R]
    [Semiring E] [Algebra R E] {qv : R} {Φ N : E} (h : Φ * N = qv • (N * Φ)) (k : ℕ) :
    Φ * N ^ k = (qv ^ k) • (N ^ k * Φ) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    calc
      Φ * N ^ (k + 1) = (Φ * N ^ k) * N := by rw [pow_succ, ← mul_assoc]
      _ = ((qv ^ k) • (N ^ k * Φ)) * N := by rw [ih]
      _ = (qv ^ k) • (N ^ k * (Φ * N)) := by rw [smul_mul_assoc, mul_assoc]
      _ = (qv ^ k) • (N ^ k * (qv • (N * Φ))) := by rw [h]
      _ = (qv ^ (k + 1)) • (N ^ (k + 1) * Φ) := by
        rw [mul_smul_comm, smul_smul, ← pow_succ, ← mul_assoc, ← pow_succ]

/-- Double power intertwining $\Phi^j N^k = q_v^{jk} N^k \Phi^j$ in any $R$-algebra $E$. -/
theorem monodromy_double_pow_intertwine {R : Type u} {E : Type v} [CommSemiring R]
    [Semiring E] [Algebra R E] {qv : R} {Φ N : E} (h : Φ * N = qv • (N * Φ)) (j k : ℕ) :
    Φ ^ j * N ^ k = (qv ^ (j * k)) • (N ^ k * Φ ^ j) := by
  have hk : Φ * N ^ k = (qv ^ k) • (N ^ k * Φ) := monodromy_pow_intertwine h k
  have hjk := monodromy_frob_pow_intertwine hk j
  rwa [← pow_mul, mul_comm k j] at hjk

/-- Polynomial shift intertwining $P(\Phi) N = N P(q_v X)(\Phi)$ in any $R$-algebra $E$. -/
theorem monodromy_aeval_intertwine {R : Type u} {E : Type v} [CommSemiring R]
    [Semiring E] [Algebra R E] {qv : R} {Φ N : E} (h : Φ * N = qv • (N * Φ))
    (P : Polynomial R) :
    Polynomial.aeval Φ P * N = N * Polynomial.aeval Φ (weilDelignePolyScale qv P) := by
  rw [weilDelignePolyScale_aeval]
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, add_mul, mul_add, hp, hq]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, mul_assoc,
      monodromy_frob_pow_intertwine h k, smul_pow, Algebra.smul_def, Algebra.smul_def]
    calc
      algebraMap R E a * (algebraMap R E (qv ^ k) * (N * Φ ^ k)) =
          algebraMap R E a * (N * (algebraMap R E (qv ^ k) * Φ ^ k)) := by
        rw [Algebra.left_comm N (qv ^ k) (Φ ^ k)]
      _ = N * (algebraMap R E a * (algebraMap R E (qv ^ k) * Φ ^ k)) := by
        rw [Algebra.left_comm N a (algebraMap R E (qv ^ k) * Φ ^ k)]

/-- Higher-power polynomial shift intertwining $P(\Phi) N^k = N^k P(q_v^k \Phi)$ in any
$R$-algebra $E$. -/
theorem monodromy_aeval_pow_intertwine {R : Type u} {E : Type v} [CommSemiring R]
    [Semiring E] [Algebra R E] {qv : R} {Φ N : E} (h : Φ * N = qv • (N * Φ))
    (k : ℕ) (P : Polynomial R) :
    Polynomial.aeval Φ P * N ^ k = N ^ k * Polynomial.aeval ((qv ^ k) • Φ) P := by
  have hk : Φ * N ^ k = (qv ^ k) • (N ^ k * Φ) := monodromy_pow_intertwine h k
  rw [← weilDelignePolyScale_aeval]
  exact monodromy_aeval_intertwine hk P

/-- Equivalence between matrix Grothendieck intertwining `weilDeligneIntertwines W` and linear
endomorphism intertwining on `Module.End R (Fin n → R)`. -/
theorem weilDeligneEndo_intertwines_iff {n : ℕ} {R : Type u} [CommRing R]
    (W : WeilDeligneOperatorPair n R) :
    weilDeligneFrobEndo W * weilDeligneMonodromyEndo W =
        W.normScalar • (weilDeligneMonodromyEndo W * weilDeligneFrobEndo W) ↔
      weilDeligneIntertwines W := by
  have hmul : ∀ A B : Matrix (Fin n) (Fin n) R,
      Matrix.toLin' A * Matrix.toLin' B = Matrix.toLin' (A * B) :=
    fun A B ↦ LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec]
  have hsmul : ∀ (c : R) (A : Matrix (Fin n) (Fin n) R),
      c • Matrix.toLin' A = Matrix.toLin' (c • A) :=
    fun c A ↦ (map_smul Matrix.toLin' c A).symm
  rw [weilDeligneFrobEndo, weilDeligneMonodromyEndo, weilDeligneIntertwines, hmul, hmul, hsmul]
  exact Matrix.toLin'.injective.eq_iff

/-- Rectangular matrix product functoriality under a ring homomorphism. -/
private theorem map_matrix_mul {d₁ d₂ d₃ : ℕ} {R : Type u} {S : Type v} [Semiring R] [Semiring S]
    (φ : R →+* S) (A : Matrix (Fin d₁) (Fin d₂) R) (B : Matrix (Fin d₂) (Fin d₃) R) :
    (A * B).map φ = A.map φ * B.map φ := by
  ext i j
  simp [Matrix.mul_apply]

/-- Rectangular matrix scalar-multiplication functoriality under a ring homomorphism. -/
private theorem map_matrix_smul {d₁ d₂ : ℕ} {R : Type u} {S : Type v} [Semiring R] [Semiring S]
    (φ : R →+* S) (c : R) (A : Matrix (Fin d₁) (Fin d₂) R) :
    (c • A).map φ = φ c • A.map φ := by
  ext i j
  simp

/-- Base change along any ring homomorphism preserves `weilDeligneIntertwines`. -/
theorem weilDeligneIntertwines_mapRing {n : ℕ} {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] (φ : R →+* S) {W : WeilDeligneOperatorPair n R}
    (hW : weilDeligneIntertwines W) :
    weilDeligneIntertwines (weilDeligneMapRing φ W) := by
  rw [weilDeligneIntertwines] at hW ⊢
  rw [weilDeligneMapRing_frobMat, weilDeligneMapRing_monodromyMat,
    weilDeligneMapRing_normScalar, ← map_matrix_mul, hW, map_matrix_smul, map_matrix_mul]

/-- Zero monodromy always satisfies Grothendieck's intertwining relation for any Frobenius matrix
and norm scalar. -/
theorem weilDeligneIntertwines_zero_monodromy {n : ℕ} {R : Type u} [CommSemiring R]
    (qv : R) (Φ : Matrix (Fin n) (Fin n) R) :
    weilDeligneIntertwines ⟨qv, Φ, 0⟩ := by
  simp [weilDeligneIntertwines]

/-- Evaluating the linear endomorphism `weilDeligneFrobEndo W` on a vector multiplies by
`W.frobMat`. -/
theorem weilDeligneFrobEndo_apply {n : ℕ} {R : Type u} [CommSemiring R]
    (W : WeilDeligneOperatorPair n R) (v : Fin n → R) :
    weilDeligneFrobEndo W v = W.frobMat.mulVec v :=
  rfl

/-- Evaluating the linear endomorphism `weilDeligneMonodromyEndo W` on a vector multiplies by
`W.monodromyMat`. -/
theorem weilDeligneMonodromyEndo_apply {n : ℕ} {R : Type u} [CommSemiring R]
    (W : WeilDeligneOperatorPair n R) (v : Fin n → R) :
    weilDeligneMonodromyEndo W v = W.monodromyMat.mulVec v :=
  rfl

/-- Shifted-annihilator nilpotency bound: if $P(\Phi) = 0$ and $\det P(q_v^k \Phi)$ is a unit in
$R$, then $N^k = 0$. -/
theorem weilDeligne_pow_eq_zero_of_aeval_unit {n : ℕ} {R : Type u} [CommRing R]
    {W : WeilDeligneOperatorPair n R} (hW : weilDeligneIntertwines W) {P : Polynomial R}
    (hP : Polynomial.aeval W.frobMat P = 0) {k : ℕ}
    (hdet : IsUnit (Polynomial.aeval ((W.normScalar ^ k) • W.frobMat) P).det) :
    W.monodromyMat ^ k = 0 := by
  let S := Polynomial.aeval ((W.normScalar ^ k) • W.frobMat) P
  have hmul : W.monodromyMat ^ k * S = 0 := by
    have hint := monodromy_aeval_pow_intertwine hW k P
    rw [hP, zero_mul] at hint
    exact hint.symm
  calc
    W.monodromyMat ^ k = W.monodromyMat ^ k * (S * S⁻¹) := by
      rw [Matrix.mul_nonsing_inv S hdet, Matrix.mul_one]
    _ = (W.monodromyMat ^ k * S) * S⁻¹ := by rw [Matrix.mul_assoc]
    _ = 0 := by rw [hmul, Matrix.zero_mul]

/-- Shifted Cayley-Hamilton nilpotency criterion: if $\det \chi_\Phi(q_v^k \Phi)$ is a unit in $R$,
then $N^k = 0$. -/
theorem weilDeligne_pow_eq_zero_of_charpoly_unit {n : ℕ} {R : Type u} [CommRing R]
    {W : WeilDeligneOperatorPair n R} (hW : weilDeligneIntertwines W) {k : ℕ}
    (hdet : IsUnit (Polynomial.aeval ((W.normScalar ^ k) • W.frobMat) W.frobMat.charpoly).det) :
    W.monodromyMat ^ k = 0 :=
  weilDeligne_pow_eq_zero_of_aeval_unit hW (Matrix.aeval_self_charpoly W.frobMat) hdet

/-- Scaling the characteristic polynomial of $q_v N$ by $X \mapsto q_v X$ multiplies $\chi_N(X)$ by
$q_v^n$. -/
private theorem weilDelignePolyScale_charpoly_smul {n : ℕ} {R : Type u} [CommRing R]
    (qv : R) (N : Matrix (Fin n) (Fin n) R) :
    weilDelignePolyScale qv (qv • N).charpoly = Polynomial.C (qv ^ n) * N.charpoly := by
  let ev : Polynomial R →+* Polynomial R :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C qv * Polynomial.X)
  have hev : ∀ P : Polynomial R, ev P = weilDelignePolyScale qv P := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, weilDelignePolyScale_add, hp, hq]
    | monomial k a =>
      rw [weilDelignePolyScale, ← Polynomial.C_mul_X_pow_eq_monomial]
      simp [ev, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
  rw [← hev, Matrix.charpoly, RingHom.map_det]
  have hmat : ev.mapMatrix (Matrix.charmatrix (qv • N)) =
      Polynomial.C qv • Matrix.charmatrix N := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [ev, Matrix.charmatrix_apply_eq, mul_sub, Polynomial.C_mul]
    · simp [ev, Matrix.charmatrix_apply_ne _ _ _ hij, Polynomial.C_mul]
  rw [hmat, Matrix.det_smul, Fintype.card_fin, ← map_pow, Matrix.charpoly]

/-- Grothendieck characteristic-polynomial purity: when $\det(\Phi)$ and $q_v$ are units and
$q_v^m - 1$ is a unit for all $1 \le m \le n$, the characteristic polynomial of $N$ is $X^n$. -/
theorem weilDeligne_charpoly_eq_X_pow {n : ℕ} {R : Type u} [CommRing R]
    {W : WeilDeligneOperatorPair n R} (hW : weilDeligneIntertwines W)
    (hΦ : IsUnit W.frobMat.det) (hqv : IsUnit W.normScalar)
    (hroot : ∀ m : ℕ, 1 ≤ m → m ≤ n → IsUnit (W.normScalar ^ m - 1)) :
    W.monodromyMat.charpoly = Polynomial.X ^ n := by
  by_cases hR : Nontrivial R
  · have : Nontrivial R := hR
    have hconj : W.frobMat * W.monodromyMat * W.frobMat⁻¹ = W.normScalar • W.monodromyMat := by
      rw [hW, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv W.frobMat hΦ,
        Matrix.mul_one]
    have hchar_eq : (W.normScalar • W.monodromyMat).charpoly = W.monodromyMat.charpoly := by
      rw [← hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul W.frobMat hΦ, Matrix.one_mul]
    have hscale : weilDelignePolyScale W.normScalar W.monodromyMat.charpoly =
        Polynomial.C (W.normScalar ^ n) * W.monodromyMat.charpoly := by
      calc
        weilDelignePolyScale W.normScalar W.monodromyMat.charpoly =
            weilDelignePolyScale W.normScalar (W.normScalar • W.monodromyMat).charpoly := by
          rw [hchar_eq]
        _ = Polynomial.C (W.normScalar ^ n) * W.monodromyMat.charpoly :=
          weilDelignePolyScale_charpoly_smul W.normScalar W.monodromyMat
    have hcoeff_lt : ∀ k : ℕ, k < n → W.monodromyMat.charpoly.coeff k = 0 := by
      intro k hk
      have hc := congrArg (fun P : Polynomial R ↦ P.coeff k) hscale
      rw [weilDelignePolyScale_coeff, Polynomial.coeff_C_mul] at hc
      have hnk : k + (n - k) = n := Nat.add_sub_of_le (Nat.le_of_lt hk)
      have hm1 : 1 ≤ n - k := Nat.le_sub_of_add_le' hk
      have hmn : n - k ≤ n := Nat.sub_le n k
      have hzero : (W.normScalar ^ k * (W.normScalar ^ (n - k) - 1)) *
          W.monodromyMat.charpoly.coeff k = 0 := by
        calc
          (W.normScalar ^ k * (W.normScalar ^ (n - k) - 1)) * W.monodromyMat.charpoly.coeff k =
              W.normScalar ^ (k + (n - k)) * W.monodromyMat.charpoly.coeff k -
                W.normScalar ^ k * W.monodromyMat.charpoly.coeff k := by ring
          _ = W.normScalar ^ n * W.monodromyMat.charpoly.coeff k -
                W.normScalar ^ k * W.monodromyMat.charpoly.coeff k := by rw [hnk]
          _ = 0 := sub_eq_zero.mpr hc.symm
      have hunit : IsUnit (W.normScalar ^ k * (W.normScalar ^ (n - k) - 1)) :=
        (hqv.pow k).mul (hroot (n - k) hm1 hmn)
      exact hunit.mul_right_eq_zero.mp hzero
    have hdeg : W.monodromyMat.charpoly.natDegree = n :=
      (Matrix.charpoly_natDegree_eq_dim W.monodromyMat).trans (Fintype.card_fin n)
    ext k
    rw [Polynomial.coeff_X_pow]
    by_cases hkn : k = n
    · subst hkn
      have hlead : W.monodromyMat.charpoly.coeff k = W.monodromyMat.charpoly.leadingCoeff := by
        rw [Polynomial.leadingCoeff, hdeg]
      simp only [↓reduceIte, hlead, (Matrix.charpoly_monic W.monodromyMat).leadingCoeff]
    · simp only [hkn, ↓reduceIte]
      rcases lt_or_gt_of_ne hkn with hlt | hgt
      · exact hcoeff_lt k hlt
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hgt)
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    ext k
    exact Subsingleton.elim _ _

/-- Grothendieck universal nilpotency theorem: when $\det(\Phi)$ and $q_v$ are units and
$q_v^m - 1$ is a unit for all $1 \le m \le n$, the monodromy matrix satisfies $N^n = 0$. -/
theorem weilDeligne_monodromy_pow_dim_eq_zero {n : ℕ} {R : Type u} [CommRing R]
    {W : WeilDeligneOperatorPair n R} (hW : weilDeligneIntertwines W)
    (hΦ : IsUnit W.frobMat.det) (hqv : IsUnit W.normScalar)
    (hroot : ∀ m : ℕ, 1 ≤ m → m ≤ n → IsUnit (W.normScalar ^ m - 1)) :
    W.monodromyMat ^ n = 0 := by
  have hch := Matrix.aeval_self_charpoly W.monodromyMat
  rw [weilDeligne_charpoly_eq_X_pow hW hΦ hqv hroot, map_pow, Polynomial.aeval_X] at hch
  exact hch

end GrothendieckIntertwining

/-! ### 2. Off-Diagonal GMA Block Intertwining and Sylvester Vanishing -/

section GmaBlockVanishing

/-- Concrete $(d_1, d_2)$-block generalized matrix algebra Weil-Deligne splitting over $R$,
packaging diagonal Frobenius blocks $(\Phi_1, \Phi_2)$ and the four monodromy blocks
$(N_{11}, N_{12}, N_{21}, N_{22})$ with local norm scalar $q_v \in R$. -/
structure GmaBlockMonodromySplit (d₁ d₂ : ℕ) (R : Type u) where
  /-- The local Frobenius norm scalar $q_v \in R$. -/
  normScalar : R
  /-- Upper-left $d_1 \times d_1$ Frobenius block $\Phi_1$. -/
  frobLeft : Matrix (Fin d₁) (Fin d₁) R
  /-- Lower-right $d_2 \times d_2$ Frobenius block $\Phi_2$. -/
  frobRight : Matrix (Fin d₂) (Fin d₂) R
  /-- Upper-left $d_1 \times d_1$ monodromy block $N_{11}$. -/
  monodromyUL : Matrix (Fin d₁) (Fin d₁) R
  /-- Upper-right $d_1 \times d_2$ extension monodromy block $N_{12}$. -/
  monodromyUR : Matrix (Fin d₁) (Fin d₂) R
  /-- Lower-left $d_2 \times d_1$ extension monodromy block $N_{21}$. -/
  monodromyLL : Matrix (Fin d₂) (Fin d₁) R
  /-- Lower-right $d_2 \times d_2$ monodromy block $N_{22}$. -/
  monodromyLR : Matrix (Fin d₂) (Fin d₂) R

/-- Block-diagonal Frobenius matrix $\mathrm{diag}(\Phi_1, \Phi_2)$ assembled via
`Matrix.fromBlocks`. -/
def gmaBlockFrobFromBlocks {d₁ d₂ : ℕ} {R : Type u} [Zero R]
    (B : GmaBlockMonodromySplit d₁ d₂ R) :
    Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) R :=
  Matrix.fromBlocks B.frobLeft 0 0 B.frobRight

/-- Block upper-triangular Frobenius matrix $\begin{pmatrix} \Phi_1 & U \\ 0 & \Phi_2 \end{pmatrix}$
assembled via `Matrix.fromBlocks`. -/
def gmaTriangFrobFromBlocks {d₁ d₂ : ℕ} {R : Type u} [Zero R]
    (B : GmaBlockMonodromySplit d₁ d₂ R) (U : Matrix (Fin d₁) (Fin d₂) R) :
    Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) R :=
  Matrix.fromBlocks B.frobLeft U 0 B.frobRight

/-- Full $(d_1 + d_2) \times (d_1 + d_2)$ block monodromy matrix assembled via
`Matrix.fromBlocks`. -/
def gmaBlockMonodromyFromBlocks {d₁ d₂ : ℕ} {R : Type u}
    (B : GmaBlockMonodromySplit d₁ d₂ R) :
    Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) R :=
  Matrix.fromBlocks B.monodromyUL B.monodromyUR B.monodromyLL B.monodromyLR

/-- Block Grothendieck relation $\Phi N = q_v N \Phi$ for a `GmaBlockMonodromySplit`. -/
def gmaBlockIntertwines {d₁ d₂ : ℕ} {R : Type u} [CommSemiring R]
    (B : GmaBlockMonodromySplit d₁ d₂ R) : Prop :=
  gmaBlockFrobFromBlocks B * gmaBlockMonodromyFromBlocks B =
    B.normScalar • (gmaBlockMonodromyFromBlocks B * gmaBlockFrobFromBlocks B)

/-- Upper-left entry evaluation of `gmaBlockFrobFromBlocks`. -/
@[scoped simp]
theorem gmaBlockFrobFromBlocks_inl_inl {d₁ d₂ : ℕ} {R : Type u} [Zero R]
    (B : GmaBlockMonodromySplit d₁ d₂ R) (i j : Fin d₁) :
    gmaBlockFrobFromBlocks B (Sum.inl i) (Sum.inl j) = B.frobLeft i j := rfl

/-- Lower-right entry evaluation of `gmaBlockFrobFromBlocks`. -/
@[scoped simp]
theorem gmaBlockFrobFromBlocks_inr_inr {d₁ d₂ : ℕ} {R : Type u} [Zero R]
    (B : GmaBlockMonodromySplit d₁ d₂ R) (i j : Fin d₂) :
    gmaBlockFrobFromBlocks B (Sum.inr i) (Sum.inr j) = B.frobRight i j := rfl

/-- Upper-right entry evaluation of `gmaBlockMonodromyFromBlocks`. -/
@[scoped simp]
theorem gmaBlockMonodromyFromBlocks_inl_inr {d₁ d₂ : ℕ} {R : Type u}
    (B : GmaBlockMonodromySplit d₁ d₂ R) (i : Fin d₁) (j : Fin d₂) :
    gmaBlockMonodromyFromBlocks B (Sum.inl i) (Sum.inr j) = B.monodromyUR i j := rfl

/-- Upper-right entry evaluation of `gmaTriangFrobFromBlocks`. -/
@[scoped simp]
theorem gmaTriangFrobFromBlocks_inl_inr {d₁ d₂ : ℕ} {R : Type u} [Zero R]
    (B : GmaBlockMonodromySplit d₁ d₂ R) (U : Matrix (Fin d₁) (Fin d₂) R)
    (i : Fin d₁) (j : Fin d₂) :
    gmaTriangFrobFromBlocks B U (Sum.inl i) (Sum.inr j) = U i j := rfl

/-- Equivalence between `gmaBlockIntertwines B` and the four componentwise Grothendieck block
equations. -/
theorem gmaBlockIntertwines_iff {d₁ d₂ : ℕ} {R : Type u} [CommSemiring R]
    (B : GmaBlockMonodromySplit d₁ d₂ R) :
    gmaBlockIntertwines B ↔
      B.frobLeft * B.monodromyUL = B.normScalar • (B.monodromyUL * B.frobLeft) ∧
      B.frobLeft * B.monodromyUR = B.normScalar • (B.monodromyUR * B.frobRight) ∧
      B.frobRight * B.monodromyLL = B.normScalar • (B.monodromyLL * B.frobLeft) ∧
      B.frobRight * B.monodromyLR = B.normScalar • (B.monodromyLR * B.frobRight) := by
  rw [gmaBlockIntertwines, gmaBlockFrobFromBlocks, gmaBlockMonodromyFromBlocks,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul,
    Matrix.fromBlocks_inj]
  simp

/-- Extracting the upper-right off-diagonal Grothendieck intertwining equation
$\Phi_1 N_{12} = q_v N_{12} \Phi_2$. -/
theorem gmaBlock_upperRight_intertwine {d₁ d₂ : ℕ} {R : Type u} [CommSemiring R]
    {B : GmaBlockMonodromySplit d₁ d₂ R} (hB : gmaBlockIntertwines B) :
    B.frobLeft * B.monodromyUR = B.normScalar • (B.monodromyUR * B.frobRight) :=
  ((gmaBlockIntertwines_iff B).mp hB).2.1

/-- Extracting the lower-left off-diagonal Grothendieck intertwining equation
$\Phi_2 N_{21} = q_v N_{21} \Phi_1$. -/
theorem gmaBlock_lowerLeft_intertwine {d₁ d₂ : ℕ} {R : Type u} [CommSemiring R]
    {B : GmaBlockMonodromySplit d₁ d₂ R} (hB : gmaBlockIntertwines B) :
    B.frobRight * B.monodromyLL = B.normScalar • (B.monodromyLL * B.frobLeft) :=
  ((gmaBlockIntertwines_iff B).mp hB).2.2.1

/-- Zero monodromy blocks always satisfy `gmaBlockIntertwines`. -/
theorem gmaBlockIntertwines_zero {d₁ d₂ : ℕ} {R : Type u} [CommSemiring R]
    (qv : R) (Φ₁ : Matrix (Fin d₁) (Fin d₁) R) (Φ₂ : Matrix (Fin d₂) (Fin d₂) R) :
    gmaBlockIntertwines ⟨qv, Φ₁, Φ₂, 0, 0, 0, 0⟩ := by
  rw [gmaBlockIntertwines_iff]
  simp

/-- For an upper-triangular extension Frobenius $\begin{pmatrix} \Phi_1 & U \\ 0 & \Phi_2
\end{pmatrix}$ and upper-right monodromy $\begin{pmatrix} 0 & N_{12} \\ 0 & 0 \end{pmatrix}$,
Grothendieck intertwining holds if and only if $\Phi_1 N_{12} = q_v N_{12} \Phi_2$, independent of
$U$. -/
theorem gmaTriang_upperRight_intertwine_iff {d₁ d₂ : ℕ} {R : Type u} [CommSemiring R]
    (B : GmaBlockMonodromySplit d₁ d₂ R) (U : Matrix (Fin d₁) (Fin d₂) R)
    (hUL : B.monodromyUL = 0) (hLL : B.monodromyLL = 0) (hLR : B.monodromyLR = 0) :
    gmaTriangFrobFromBlocks B U * gmaBlockMonodromyFromBlocks B =
        B.normScalar • (gmaBlockMonodromyFromBlocks B * gmaTriangFrobFromBlocks B U) ↔
      B.frobLeft * B.monodromyUR = B.normScalar • (B.monodromyUR * B.frobRight) := by
  rw [gmaTriangFrobFromBlocks, gmaBlockMonodromyFromBlocks, hUL, hLL, hLR,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul,
    Matrix.fromBlocks_inj]
  simp

/-- Iterated rectangular Frobenius power intertwining $\Phi_1^k M = q_v^k M \Phi_2^k$. -/
theorem monodromy_rect_pow_intertwine {d₁ d₂ : ℕ} {R : Type u} [CommSemiring R]
    {qv : R} {Φ₁ : Matrix (Fin d₁) (Fin d₁) R} {Φ₂ : Matrix (Fin d₂) (Fin d₂) R}
    {M : Matrix (Fin d₁) (Fin d₂) R} (h : Φ₁ * M = qv • (M * Φ₂)) (k : ℕ) :
    Φ₁ ^ k * M = (qv ^ k) • (M * Φ₂ ^ k) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    calc
      Φ₁ ^ (k + 1) * M = Φ₁ ^ k * (Φ₁ * M) := by rw [pow_succ, Matrix.mul_assoc]
      _ = Φ₁ ^ k * (qv • (M * Φ₂)) := by rw [h]
      _ = qv • ((Φ₁ ^ k * M) * Φ₂) := by rw [Matrix.mul_smul, Matrix.mul_assoc]
      _ = qv • (((qv ^ k) • (M * Φ₂ ^ k)) * Φ₂) := by rw [ih]
      _ = (qv ^ (k + 1)) • (M * Φ₂ ^ (k + 1)) := by
        rw [Matrix.smul_mul, smul_smul, pow_succ', Matrix.mul_assoc, ← pow_succ]

/-- Rectangular polynomial shift intertwining $P(\Phi_1) M = M P(q_v \Phi_2)$ for arbitrary
block sizes $(d_1, d_2)$. -/
theorem monodromy_rect_aeval_intertwine {d₁ d₂ : ℕ} {R : Type u} [CommSemiring R]
    {qv : R} {Φ₁ : Matrix (Fin d₁) (Fin d₁) R} {Φ₂ : Matrix (Fin d₂) (Fin d₂) R}
    {M : Matrix (Fin d₁) (Fin d₂) R} (h : Φ₁ * M = qv • (M * Φ₂)) (P : Polynomial R) :
    Polynomial.aeval Φ₁ P * M = M * Polynomial.aeval (qv • Φ₂) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one]
    calc
      (a • (1 : Matrix (Fin d₁) (Fin d₁) R) * Φ₁ ^ k) * M = a • (Φ₁ ^ k * M) := by
        rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
      _ = a • ((qv ^ k) • (M * Φ₂ ^ k)) := by rw [monodromy_rect_pow_intertwine h k]
      _ = (qv ^ k) • (a • (M * Φ₂ ^ k)) := smul_comm a (qv ^ k) _
      _ = M * (a • (1 : Matrix (Fin d₂) (Fin d₂) R) * (qv • Φ₂) ^ k) := by
        rw [Matrix.smul_mul, Matrix.one_mul, smul_pow, Matrix.mul_smul, Matrix.mul_smul,
          smul_comm a (qv ^ k)]

/-- Bellaiche-Chenevier Lemma 6.8.3 (annihilator-unit form): if $\Phi_1 M = q_v M \Phi_2$,
$P(\Phi_1) = 0$, and $\det P(q_v \Phi_2)$ is a unit in $R$, then $M = 0$. -/
theorem monodromy_rect_eq_zero_of_aeval_unit {d₁ d₂ : ℕ} {R : Type u} [CommRing R]
    {qv : R} {Φ₁ : Matrix (Fin d₁) (Fin d₁) R} {Φ₂ : Matrix (Fin d₂) (Fin d₂) R}
    {M : Matrix (Fin d₁) (Fin d₂) R} (h : Φ₁ * M = qv • (M * Φ₂)) {P : Polynomial R}
    (hP : Polynomial.aeval Φ₁ P = 0)
    (hdet : IsUnit (Polynomial.aeval (qv • Φ₂) P).det) :
    M = 0 := by
  let S := Polynomial.aeval (qv • Φ₂) P
  have hMS : M * S = 0 := by
    have hint := monodromy_rect_aeval_intertwine h P
    rw [hP, Matrix.zero_mul] at hint
    exact hint.symm
  calc
    M = M * (S * S⁻¹) := by rw [Matrix.mul_nonsing_inv S hdet, Matrix.mul_one]
    _ = (M * S) * S⁻¹ := by rw [Matrix.mul_assoc]
    _ = 0 := by rw [hMS, Matrix.zero_mul]

/-- Bellaiche-Chenevier Lemma 6.8.3 (Cayley-Hamilton form): if $\Phi_1 M = q_v M \Phi_2$ and
$\det \chi_{\Phi_1}(q_v \Phi_2)$ is a unit in $R$, then $M = 0$. -/
theorem monodromy_rect_eq_zero_of_charpoly_unit {d₁ d₂ : ℕ} {R : Type u} [CommRing R]
    {qv : R} {Φ₁ : Matrix (Fin d₁) (Fin d₁) R} {Φ₂ : Matrix (Fin d₂) (Fin d₂) R}
    {M : Matrix (Fin d₁) (Fin d₂) R} (h : Φ₁ * M = qv • (M * Φ₂))
    (hdet : IsUnit (Polynomial.aeval (qv • Φ₂) Φ₁.charpoly).det) :
    M = 0 :=
  monodromy_rect_eq_zero_of_aeval_unit h (Matrix.aeval_self_charpoly Φ₁) hdet

/-- Bellaiche-Chenevier Lemma 6.8.3 (Bezout coprime-annihilator form): if $P_1(\Phi_1) = 0$,
$Q_2(q_v \Phi_2) = 0$, and `IsCoprime P₁ Q₂` in $R[X]$, then $M = 0$. -/
theorem monodromy_rect_eq_zero_of_isCoprime {d₁ d₂ : ℕ} {R : Type u} [CommRing R]
    {qv : R} {Φ₁ : Matrix (Fin d₁) (Fin d₁) R} {Φ₂ : Matrix (Fin d₂) (Fin d₂) R}
    {M : Matrix (Fin d₁) (Fin d₂) R} (h : Φ₁ * M = qv • (M * Φ₂))
    {P₁ Q₂ : Polynomial R} (hcop : IsCoprime P₁ Q₂)
    (hP₁ : Polynomial.aeval Φ₁ P₁ = 0) (hQ₂ : Polynomial.aeval (qv • Φ₂) Q₂ = 0) :
    M = 0 := by
  obtain ⟨U, V, hUV⟩ := hcop
  have heval := congrArg (Polynomial.aeval (qv • Φ₂)) hUV
  rw [map_add, map_mul, map_mul, map_one, hQ₂, mul_zero, add_zero] at heval
  have hMP : M * Polynomial.aeval (qv • Φ₂) P₁ = 0 := by
    have hint := monodromy_rect_aeval_intertwine h P₁
    rw [hP₁, Matrix.zero_mul] at hint
    exact hint.symm
  calc
    M = M * (1 : Matrix (Fin d₂) (Fin d₂) R) := by rw [Matrix.mul_one]
    _ = M * (Polynomial.aeval (qv • Φ₂) U * Polynomial.aeval (qv • Φ₂) P₁) := by rw [← heval]
    _ = M * (Polynomial.aeval (qv • Φ₂) P₁ * Polynomial.aeval (qv • Φ₂) U) := by
      rw [← map_mul, mul_comm U P₁, map_mul]
    _ = (M * Polynomial.aeval (qv • Φ₂) P₁) * Polynomial.aeval (qv • Φ₂) U := by
      rw [← Matrix.mul_assoc]
    _ = 0 := by rw [hMP, Matrix.zero_mul]

/-- Scalar-block specialization: if $\Phi_1 = \alpha_1 I_{d_1}$ and $\Phi_2 = \alpha_2 I_{d_2}$
satisfy $\Phi_1 M = q_v M \Phi_2$ with $\alpha_1 - q_v \alpha_2 \in R^\times$, then $M = 0$. -/
theorem monodromy_scalar_block_eq_zero {d₁ d₂ : ℕ} {R : Type u} [CommRing R]
    {qv α₁ α₂ : R} {M : Matrix (Fin d₁) (Fin d₂) R}
    (h : (α₁ • (1 : Matrix (Fin d₁) (Fin d₁) R)) * M =
      qv • (M * (α₂ • (1 : Matrix (Fin d₂) (Fin d₂) R))))
    (hunit : IsUnit (α₁ - qv * α₂)) :
    M = 0 := by
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_apply, smul_eq_mul] at hij
  have hzero : (α₁ - qv * α₂) * M i j = 0 := by
    calc
      (α₁ - qv * α₂) * M i j = α₁ * M i j - qv * (α₂ * M i j) := by ring
      _ = 0 := sub_eq_zero.mpr hij
  exact hunit.mul_right_eq_zero.mp hzero

/-- Diagonal $(d_1, d_2)$-block specialization: if $\mathrm{diag}(\alpha) M = q_v M
\mathrm{diag}(\beta)$ and $\alpha_i - q_v \beta_j \in R^\times$ for all $i, j$, then $M = 0$. -/
theorem monodromy_diag_block_eq_zero {d₁ d₂ : ℕ} {R : Type u} [CommRing R]
    {qv : R} {α : Fin d₁ → R} {β : Fin d₂ → R} {M : Matrix (Fin d₁) (Fin d₂) R}
    (h : Matrix.diagonal α * M = qv • (M * Matrix.diagonal β))
    (hsep : ∀ (i : Fin d₁) (j : Fin d₂), IsUnit (α i - qv * β j)) :
    M = 0 := by
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul] at hij
  have hzero : (α i - qv * β j) * M i j = 0 := by
    calc
      (α i - qv * β j) * M i j = α i * M i j - qv * (M i j * β j) := by ring
      _ = 0 := sub_eq_zero.mpr hij
  exact (hsep i j).mul_right_eq_zero.mp hzero

/-- Conjugate-diagonalizable $(d_1, d_2)$-block specialization: if
$\Phi_1 = P_1 \mathrm{diag}(\alpha) P_1^{-1}$ and $\Phi_2 = P_2 \mathrm{diag}(\beta) P_2^{-1}$
for invertible matrices $P_1, P_2$ and $\alpha_i - q_v \beta_j \in R^\times$ for all $i, j$,
then $\Phi_1 M = q_v M \Phi_2$ forces $M = 0$. -/
theorem monodromy_conj_diag_block_eq_zero {d₁ d₂ : ℕ} {R : Type u} [CommRing R]
    {qv : R} {α : Fin d₁ → R} {β : Fin d₂ → R}
    {P₁ : Matrix (Fin d₁) (Fin d₁) R} {P₂ : Matrix (Fin d₂) (Fin d₂) R}
    (hP₁ : IsUnit P₁) (hP₂ : IsUnit P₂) {M : Matrix (Fin d₁) (Fin d₂) R}
    (h : (P₁ * Matrix.diagonal α * P₁⁻¹) * M = qv • (M * (P₂ * Matrix.diagonal β * P₂⁻¹)))
    (hsep : ∀ (i : Fin d₁) (j : Fin d₂), IsUnit (α i - qv * β j)) :
    M = 0 := by
  have hd₁ : IsUnit P₁.det := by rwa [← Matrix.isUnit_iff_isUnit_det]
  have hd₂ : IsUnit P₂.det := by rwa [← Matrix.isUnit_iff_isUnit_det]
  let M' : Matrix (Fin d₁) (Fin d₂) R := P₁⁻¹ * M * P₂
  have h1 : P₁⁻¹ * ((P₁ * Matrix.diagonal α * P₁⁻¹) * M) * P₂ = Matrix.diagonal α * M' := by
    dsimp only [M']
    calc
      P₁⁻¹ * ((P₁ * Matrix.diagonal α * P₁⁻¹) * M) * P₂ =
          ((P₁⁻¹ * P₁) * Matrix.diagonal α * (P₁⁻¹ * M)) * P₂ := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal α * (P₁⁻¹ * M * P₂) := by
        rw [Matrix.nonsing_inv_mul P₁ hd₁, Matrix.one_mul, Matrix.mul_assoc]
  have h2 : P₁⁻¹ * (qv • (M * (P₂ * Matrix.diagonal β * P₂⁻¹))) * P₂ =
      qv • (M' * Matrix.diagonal β) := by
    dsimp only [M']
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc
      P₁⁻¹ * (M * (P₂ * Matrix.diagonal β * P₂⁻¹)) * P₂ =
          (P₁⁻¹ * M * P₂) * Matrix.diagonal β * (P₂⁻¹ * P₂) := by simp only [Matrix.mul_assoc]
      _ = (P₁⁻¹ * M * P₂) * Matrix.diagonal β := by
        rw [Matrix.nonsing_inv_mul P₂ hd₂, Matrix.mul_one]
  have hM' : Matrix.diagonal α * M' = qv • (M' * Matrix.diagonal β) := by rw [← h1, h, h2]
  have hzero : M' = 0 := monodromy_diag_block_eq_zero hM' hsep
  calc
    M = (P₁ * P₁⁻¹) * M * (P₂ * P₂⁻¹) := by
      rw [Matrix.mul_nonsing_inv P₁ hd₁, Matrix.mul_nonsing_inv P₂ hd₂,
        Matrix.one_mul, Matrix.mul_one]
    _ = P₁ * M' * P₂⁻¹ := by simp only [M', Matrix.mul_assoc]
    _ = 0 := by rw [hzero, Matrix.mul_zero, Matrix.zero_mul]

/-- Explicit $2 \times 2$ Sylvester-Cayley-Hamilton vanishing: for $\Phi_1, \Phi_2 \in M_2(R)$,
if $\Phi_1 M = q_v M \Phi_2$ and $\det(q_v^2 \Phi_2^2 - q_v \mathrm{tr}(\Phi_1) \Phi_2 +
\det(\Phi_1) I_2) \in R^\times$, then $M = 0$. -/
theorem monodromy_two_by_two_block_eq_zero {d₂ : ℕ} {R : Type u} [CommRing R]
    {qv : R} {Φ₁ : Matrix (Fin 2) (Fin 2) R} {Φ₂ : Matrix (Fin d₂) (Fin d₂) R}
    {M : Matrix (Fin 2) (Fin d₂) R} (h : Φ₁ * M = qv • (M * Φ₂))
    (hdet : IsUnit ((qv ^ 2) • (Φ₂ ^ 2) - (qv * Matrix.trace Φ₁) • Φ₂ +
      Φ₁.det • (1 : Matrix (Fin d₂) (Fin d₂) R)).det) :
    M = 0 := by
  let P : Polynomial R :=
    Polynomial.X ^ 2 - Polynomial.C (Matrix.trace Φ₁) * Polynomial.X + Polynomial.C Φ₁.det
  have hP₁ : Polynomial.aeval Φ₁ P = 0 := by
    have hch : Φ₁ ^ 2 - Matrix.trace Φ₁ • Φ₁ + Φ₁.det • (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
      ext i j
      fin_cases i
      · fin_cases j
        · simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two]
          ring
        · simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two]
          ring
      · fin_cases j
        · simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two]
          ring
        · simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two]
          ring
    simpa [P, Algebra.algebraMap_eq_smul_one] using hch
  have haeval : Polynomial.aeval (qv • Φ₂) P =
      (qv ^ 2) • (Φ₂ ^ 2) - (qv * Matrix.trace Φ₁) • Φ₂ +
        Φ₁.det • (1 : Matrix (Fin d₂) (Fin d₂) R) := by
    simp only [P, map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_pow]
    congr 2
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_comm (Matrix.trace Φ₁) qv]
  rw [← haeval] at hdet
  exact monodromy_rect_eq_zero_of_aeval_unit h hP₁ hdet

/-- Block-diagonal Frobenius matrix for an $r$-block generalized matrix algebra family indexed by
dimension profile $d : \mathrm{Fin}\, r \to \mathbb{N}$. -/
def gmaNilpotentMultiFrob {r : ℕ} {R : Type u} [Zero R] (d : Fin r → ℕ)
    (Φ : ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) R) :
    Matrix (Σ i : Fin r, Fin (d i)) (Σ i : Fin r, Fin (d i)) R :=
  Matrix.of fun x y ↦
    if h : x.1 = y.1 then Φ x.1 x.2 (Fin.cast (congrArg d h.symm) y.2) else 0

/-- Extraction of the $(i, j)$-th rectangular block $N_{i,j} \in M_{d_i \times d_j}(R)$ from an
$r$-block GMA matrix. -/
def gmaNilpotentMultiSlice {r : ℕ} {R : Type u} {d : Fin r → ℕ}
    (N : Matrix (Σ i : Fin r, Fin (d i)) (Σ i : Fin r, Fin (d i)) R) (i j : Fin r) :
    Matrix (Fin (d i)) (Fin (d j)) R :=
  Matrix.of fun u v ↦ N ⟨i, u⟩ ⟨j, v⟩

/-- Diagonal entry evaluation of `gmaNilpotentMultiFrob` on the $i$-th block. -/
@[scoped simp]
theorem gmaNilpotentMultiFrob_same {r : ℕ} {R : Type u} [Zero R] (d : Fin r → ℕ)
    (Φ : ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) R) (i : Fin r) (u v : Fin (d i)) :
    gmaNilpotentMultiFrob d Φ ⟨i, u⟩ ⟨i, v⟩ = Φ i u v := by
  simp [gmaNilpotentMultiFrob]

/-- Entrywise evaluation of `gmaNilpotentMultiSlice`. -/
@[scoped simp]
theorem gmaNilpotentMultiSlice_apply {r : ℕ} {R : Type u} {d : Fin r → ℕ}
    (N : Matrix (Σ i : Fin r, Fin (d i)) (Σ i : Fin r, Fin (d i)) R)
    (i j : Fin r) (u : Fin (d i)) (v : Fin (d j)) :
    gmaNilpotentMultiSlice N i j u v = N ⟨i, u⟩ ⟨j, v⟩ :=
  rfl

/-- For an $r$-block GMA diagonal Frobenius, Grothendieck's relation $\Phi N = q_v N \Phi$ restricts
to $\Phi_i N_{i,j} = q_v N_{i,j} \Phi_j$ on every pair of block indices $(i, j)$. -/
theorem gmaNilpotentMulti_slice_intertwine {r : ℕ} {R : Type u} [CommSemiring R]
    {d : Fin r → ℕ} {qv : R} {Φ : ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) R}
    {N : Matrix (Σ i : Fin r, Fin (d i)) (Σ i : Fin r, Fin (d i)) R}
    (h : gmaNilpotentMultiFrob d Φ * N = qv • (N * gmaNilpotentMultiFrob d Φ))
    (i j : Fin r) :
    Φ i * gmaNilpotentMultiSlice N i j = qv • (gmaNilpotentMultiSlice N i j * Φ j) := by
  ext u v
  have huv := congrFun (congrFun h ⟨i, u⟩) ⟨j, v⟩
  have hlhs : (gmaNilpotentMultiFrob d Φ * N) ⟨i, u⟩ ⟨j, v⟩ =
      (Φ i * gmaNilpotentMultiSlice N i j) u v := by
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp [Matrix.mul_apply, gmaNilpotentMultiFrob]
    · intro k _ hki
      apply Finset.sum_eq_zero
      intro w _
      have hik : i ≠ k := hki.symm
      simp [gmaNilpotentMultiFrob, hik]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  have hrhs : (N * gmaNilpotentMultiFrob d Φ) ⟨i, u⟩ ⟨j, v⟩ =
      (gmaNilpotentMultiSlice N i j * Φ j) u v := by
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single j]
    · simp [Matrix.mul_apply, gmaNilpotentMultiFrob]
    · intro k _ hkj
      apply Finset.sum_eq_zero
      intro w _
      simp [gmaNilpotentMultiFrob, hkj]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  rw [Matrix.smul_apply, smul_eq_mul, hlhs, hrhs] at huv
  simpa [Matrix.smul_apply, smul_eq_mul] using huv

/-- Total $r$-block GMA monodromy vanishing when every pair $(\Phi_i, q_v \Phi_j)$ satisfies the
shifted Cayley-Hamilton unit condition. -/
theorem gmaNilpotentMulti_eq_zero_charpoly {r : ℕ} {R : Type u} [CommRing R]
    {d : Fin r → ℕ} {qv : R} {Φ : ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) R}
    {N : Matrix (Σ i : Fin r, Fin (d i)) (Σ i : Fin r, Fin (d i)) R}
    (h : gmaNilpotentMultiFrob d Φ * N = qv • (N * gmaNilpotentMultiFrob d Φ))
    (hunits : ∀ i j : Fin r, IsUnit (Polynomial.aeval (qv • Φ j) (Φ i).charpoly).det) :
    N = 0 := by
  ext ⟨i, u⟩ ⟨j, v⟩
  have hslice : gmaNilpotentMultiSlice N i j = 0 :=
    monodromy_rect_eq_zero_of_charpoly_unit
      (gmaNilpotentMulti_slice_intertwine h i j) (hunits i j)
  simpa using congrFun (congrFun hslice u) v

end GmaBlockVanishing

/-! ### 3. Weil-Deligne Weight Purity and Reduction Modulo Ideals Along Families -/

section WeightPurityAndReduction

/-- Local pure-weight Frobenius-monodromy datum over a commutative ring $A$ at a finite place of
norm cardinality $q_v \in \mathbb{N}$ with integer Weil weights $(w_1, w_2) \in \mathbb{Z}^2$. -/
structure PureWeightFrobLocus (d₁ d₂ : ℕ) (A : Type u) where
  /-- Residue norm cardinality $q_v \in \mathbb{N}$ of the finite place $v \nmid p$. -/
  placeNorm : ℕ
  /-- Integer Weil weight $w_1 \in \mathbb{Z}$ of the left Frobenius block. -/
  leftWeight : ℤ
  /-- Integer Weil weight $w_2 \in \mathbb{Z}$ of the right Frobenius block. -/
  rightWeight : ℤ
  /-- Deformed upper-left Frobenius block $\Phi_1 \in M_{d_1}(A)$. -/
  frobLeft : Matrix (Fin d₁) (Fin d₁) A
  /-- Deformed lower-right Frobenius block $\Phi_2 \in M_{d_2}(A)$. -/
  frobRight : Matrix (Fin d₂) (Fin d₂) A
  /-- Off-diagonal extension monodromy block $N_{12} \in M_{d_1 \times d_2}(A)$. -/
  monodromyUR : Matrix (Fin d₁) (Fin d₂) A

/-- Off-diagonal Grothendieck intertwining $\Phi_1 N_{12} = q_v N_{12} \Phi_2$ for a
`PureWeightFrobLocus`. -/
def pureWeightIntertwines {d₁ d₂ : ℕ} {A : Type u} [CommSemiring A]
    (L : PureWeightFrobLocus d₁ d₂ A) : Prop :=
  L.frobLeft * L.monodromyUR = (L.placeNorm : A) • (L.monodromyUR * L.frobRight)

/-- Reduction of a `PureWeightFrobLocus` modulo an ideal $I \subseteq A$ via
`Ideal.Quotient.mk I`. -/
def pureWeightQuotient {d₁ d₂ : ℕ} {A : Type u} [CommRing A] (I : Ideal A)
    (L : PureWeightFrobLocus d₁ d₂ A) : PureWeightFrobLocus d₁ d₂ (A ⧸ I) where
  placeNorm := L.placeNorm
  leftWeight := L.leftWeight
  rightWeight := L.rightWeight
  frobLeft := L.frobLeft.map (Ideal.Quotient.mk I)
  frobRight := L.frobRight.map (Ideal.Quotient.mk I)
  monodromyUR := L.monodromyUR.map (Ideal.Quotient.mk I)

/-- Left Frobenius projection of `pureWeightQuotient`. -/
@[scoped simp]
theorem pureWeightQuotient_frobLeft {d₁ d₂ : ℕ} {A : Type u} [CommRing A]
    (I : Ideal A) (L : PureWeightFrobLocus d₁ d₂ A) :
    (pureWeightQuotient I L).frobLeft = L.frobLeft.map (Ideal.Quotient.mk I) := rfl

/-- Right Frobenius projection of `pureWeightQuotient`. -/
@[scoped simp]
theorem pureWeightQuotient_frobRight {d₁ d₂ : ℕ} {A : Type u} [CommRing A]
    (I : Ideal A) (L : PureWeightFrobLocus d₁ d₂ A) :
    (pureWeightQuotient I L).frobRight = L.frobRight.map (Ideal.Quotient.mk I) := rfl

/-- Off-diagonal monodromy projection of `pureWeightQuotient`. -/
@[scoped simp]
theorem pureWeightQuotient_monodromyUR {d₁ d₂ : ℕ} {A : Type u} [CommRing A]
    (I : Ideal A) (L : PureWeightFrobLocus d₁ d₂ A) :
    (pureWeightQuotient I L).monodromyUR = L.monodromyUR.map (Ideal.Quotient.mk I) := rfl

/-- Zero off-diagonal monodromy always satisfies `pureWeightIntertwines`. -/
theorem pureWeightIntertwines_zero {d₁ d₂ : ℕ} {A : Type u} [CommSemiring A]
    (qv : ℕ) (w₁ w₂ : ℤ) (Φ₁ : Matrix (Fin d₁) (Fin d₁) A)
    (Φ₂ : Matrix (Fin d₂) (Fin d₂) A) :
    pureWeightIntertwines ⟨qv, w₁, w₂, Φ₁, Φ₂, 0⟩ := by
  simp [pureWeightIntertwines]

/-- Rational norm-squared discrepancy $q_v^{w_2 + 2} - q_v^{w_1}$ between a $q_v$-rescaled
weight-$w_2$ Frobenius eigenvalue and a weight-$w_1$ Frobenius eigenvalue. -/
def frobRatioNormSqGap (qv : ℚ) (w₁ w₂ : ℤ) : ℚ :=
  qv ^ (w₂ + 2) - qv ^ w₁

/-- In equal pure weight $w_1 = w_2 = w$ for $q_v \ne 0$, the norm-squared gap factors as
$q_v^w (q_v^2 - 1)$. -/
theorem frobRatioNormSqGap_same_weight {qv : ℚ} (hqv : qv ≠ 0) (w : ℤ) :
    frobRatioNormSqGap qv w w = qv ^ w * (qv ^ 2 - 1) := by
  rw [frobRatioNormSqGap, zpow_add₀ hqv, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
  ring

/-- For $q_v \ge 2$ and equal pure weight $w \in \mathbb{Z}$, the norm-squared gap
$q_v^{w + 2} - q_v^w$ is strictly positive. -/
theorem frobRatioNormSqGap_pos_of_equal_weight {qv : ℚ} (hqv : (2 : ℚ) ≤ qv) (w : ℤ) :
    0 < frobRatioNormSqGap qv w w := by
  have hqv0 : qv ≠ 0 := by linarith
  have hqv_pos : (0 : ℚ) < qv := by linarith
  have hw_pos : (0 : ℚ) < qv ^ w := zpow_pos hqv_pos w
  have h4 : (2 : ℚ) * 2 ≤ qv * qv := mul_self_le_mul_self (by norm_num) hqv
  have hsq_pos : (0 : ℚ) < qv ^ 2 - 1 := by
    rw [sq]
    linarith
  rw [frobRatioNormSqGap_same_weight hqv0 w]
  exact mul_pos hw_pos hsq_pos

/-- Helper strict inequality $q_v^a < q_v^b$ for $q_v > 1$ and integer exponents $a < b$. -/
private theorem rat_zpow_lt_of_lt {qv : ℚ} (hqv1 : (1 : ℚ) < qv) {a b : ℤ} (hab : a < b) :
    qv ^ a < qv ^ b := by
  have hqv_pos : (0 : ℚ) < qv := by linarith
  have hsub_nonneg : 0 ≤ b - a := by omega
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hsub_nonneg
  have hk_ne : k ≠ 0 := by omega
  have hb_eq : b = a + (k : ℤ) := by omega
  have hpow1 : (1 : ℚ) < qv ^ k := one_lt_pow₀ hqv1 hk_ne
  have hza_pos : (0 : ℚ) < qv ^ a := zpow_pos hqv_pos a
  rw [hb_eq, zpow_add₀ hqv_pos.ne', zpow_natCast]
  calc
    qv ^ a = qv ^ a * 1 := (mul_one _).symm
    _ < qv ^ a * qv ^ k := mul_lt_mul_of_pos_left hpow1 hza_pos

/-- For $q_v \ge 2$, `frobRatioNormSqGap qv w₁ w₂ ≠ 0` whenever $w_1 \ne w_2 + 2$. -/
theorem frobRatioNormSqGap_ne_zero_of_weight_ne {qv : ℚ} (hqv : (2 : ℚ) ≤ qv)
    {w₁ w₂ : ℤ} (hw : w₁ ≠ w₂ + 2) :
    frobRatioNormSqGap qv w₁ w₂ ≠ 0 := by
  have hqv1 : (1 : ℚ) < qv := by linarith
  rw [frobRatioNormSqGap, sub_ne_zero]
  rcases lt_or_gt_of_ne hw with hlt | hgt
  · exact (rat_zpow_lt_of_lt hqv1 hlt).ne'
  · exact (rat_zpow_lt_of_lt hqv1 hgt).ne

/-- Pure-weight Frobenius ratio separation: over any characteristic-zero field $K$ with ring
endomorphism `conj : K →+* K` (modeling complex conjugation), if $\alpha_1 \overline{\alpha}_1 =
q_v^{w_1}$ and $\alpha_2 \overline{\alpha}_2 = q_v^{w_2}$ with $q_v \ge 2$ and $w_1 \ne w_2 + 2$,
then $\alpha_1 - q_v \alpha_2$ is a unit in $K$. -/
theorem pureWeight_eigenvalue_diff_isUnit {K : Type u} [Field K] [CharZero K]
    (conj : K →+* K) {qv : ℕ} (hqv : 2 ≤ qv) {w₁ w₂ : ℤ} (hw : w₁ ≠ w₂ + 2)
    {α₁ α₂ : K} (hα₁ : α₁ * conj α₁ = (((qv : ℚ) ^ w₁ : ℚ) : K))
    (hα₂ : α₂ * conj α₂ = (((qv : ℚ) ^ w₂ : ℚ) : K)) :
    IsUnit (α₁ - (qv : K) * α₂) := by
  refine IsUnit.mk0 _ (sub_ne_zero.mpr fun hcol ↦ ?_)
  have hqv_rat : (2 : ℚ) ≤ (qv : ℚ) := by exact_mod_cast hqv
  have hqv_ne : (qv : ℚ) ≠ 0 := by linarith
  have hnorm : α₁ * conj α₁ = (qv : K) * (qv : K) * (α₂ * conj α₂) := by
    rw [hcol, map_mul, map_natCast]
    ring
  rw [hα₁, hα₂] at hnorm
  have hq_eq : ((qv : ℚ) * (qv : ℚ) * (qv : ℚ) ^ w₂ : ℚ) = (qv : ℚ) ^ (w₂ + 2) := by
    rw [zpow_add₀ hqv_ne, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
    ring
  have hcast : (((qv : ℚ) ^ w₁ : ℚ) : K) = (((qv : ℚ) ^ (w₂ + 2) : ℚ) : K) := by
    rw [hnorm, ← hq_eq, Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast]
  exact frobRatioNormSqGap_ne_zero_of_weight_ne hqv_rat hw
    (sub_eq_zero.mpr (Rat.cast_injective hcast).symm)

/-- Equal-weight semisimple monodromy vanishing (Bellaiche-Chenevier Section 8.2.3): if
$\Phi_1 = P_1 \mathrm{diag}(\alpha) P_1^{-1}$ and $\Phi_2 = P_2 \mathrm{diag}(\beta) P_2^{-1}$ over
a characteristic-zero field $K$ with conjugation `conj` have eigenvalues pure of the same integer
weight $w$ at $q_v \ge 2$, then $\Phi_1 N_{12} = q_v N_{12} \Phi_2$ forces $N_{12} = 0$. -/
theorem pureWeight_conj_diag_eq_zero_same_wt {d₁ d₂ : ℕ} {K : Type u}
    [Field K] [CharZero K] (conj : K →+* K) {qv : ℕ} (hqv : 2 ≤ qv) (w : ℤ)
    {α : Fin d₁ → K} {β : Fin d₂ → K}
    {P₁ : Matrix (Fin d₁) (Fin d₁) K} {P₂ : Matrix (Fin d₂) (Fin d₂) K}
    (hP₁ : IsUnit P₁) (hP₂ : IsUnit P₂)
    (hα : ∀ i : Fin d₁, α i * conj (α i) = (((qv : ℚ) ^ w : ℚ) : K))
    (hβ : ∀ j : Fin d₂, β j * conj (β j) = (((qv : ℚ) ^ w : ℚ) : K))
    {M : Matrix (Fin d₁) (Fin d₂) K}
    (hM : (P₁ * Matrix.diagonal α * P₁⁻¹) * M =
      (qv : K) • (M * (P₂ * Matrix.diagonal β * P₂⁻¹))) :
    M = 0 := by
  have hw : w ≠ w + 2 := by omega
  exact monodromy_conj_diag_block_eq_zero hP₁ hP₂ hM fun i j ↦
    pureWeight_eigenvalue_diff_isUnit conj hqv hw (hα i) (hβ j)

/-- Ring-homomorphism functoriality of `Polynomial.aeval` on square matrices. -/
private theorem map_aeval_matrix {d : ℕ} {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    (φ : A →+* B) (M : Matrix (Fin d) (Fin d) A) (P : Polynomial A) :
    (Polynomial.aeval M P).map φ = Polynomial.aeval (M.map φ) (P.map φ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.map_add, map_add, ← hp, ← hq]
    ext i j
    simp
  | monomial k a =>
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul]
    have hpow : (M ^ k).map φ = (M.map φ) ^ k := by
      simpa only [RingHom.mapMatrix_apply] using map_pow φ.mapMatrix M k
    ext i j
    simp [← hpow]

/-- Shifted characteristic-polynomial determinant commutes with any ring homomorphism
$\varphi : A \to+* B$. -/
theorem monodromy_map_shifted_charpoly_det {d₁ d₂ : ℕ} {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] (φ : A →+* B) (qv : A)
    (Φ₁ : Matrix (Fin d₁) (Fin d₁) A) (Φ₂ : Matrix (Fin d₂) (Fin d₂) A) :
    φ (Polynomial.aeval (qv • Φ₂) Φ₁.charpoly).det =
      (Polynomial.aeval (φ qv • Φ₂.map φ) (Φ₁.map φ).charpoly).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_aeval_matrix, ← Matrix.charpoly_map,
    map_matrix_smul]

/-- Reduction modulo any ideal $I \subseteq A$ preserves `pureWeightIntertwines`. -/
theorem pureWeightIntertwines_quotient {d₁ d₂ : ℕ} {A : Type u} [CommRing A]
    (I : Ideal A) {L : PureWeightFrobLocus d₁ d₂ A} (hL : pureWeightIntertwines L) :
    pureWeightIntertwines (pureWeightQuotient I L) := by
  rw [pureWeightIntertwines] at hL ⊢
  rw [pureWeightQuotient_frobLeft, pureWeightQuotient_frobRight,
    pureWeightQuotient_monodromyUR, ← map_matrix_mul, hL, map_matrix_smul]
  simp [pureWeightQuotient]

/-- Residual monodromy vanishing modulo an ideal $I \subseteq A$: if `pureWeightIntertwines L` and
the reduced shifted characteristic determinant is a unit in $A / I$, then $N_{12} \equiv 0 \pmod I$
entrywise. -/
theorem pureWeight_monodromyUR_quotient_eq_zero {d₁ d₂ : ℕ} {A : Type u} [CommRing A]
    (I : Ideal A) {L : PureWeightFrobLocus d₁ d₂ A} (hL : pureWeightIntertwines L)
    (hunit : IsUnit (Polynomial.aeval
      (((L.placeNorm : A ⧸ I)) • (pureWeightQuotient I L).frobRight)
      (pureWeightQuotient I L).frobLeft.charpoly).det) :
    (pureWeightQuotient I L).monodromyUR = 0 ∧
      ∀ (i : Fin d₁) (j : Fin d₂), L.monodromyUR i j ∈ I := by
  have hbar : (pureWeightQuotient I L).monodromyUR = 0 :=
    monodromy_rect_eq_zero_of_charpoly_unit (pureWeightIntertwines_quotient I hL) hunit
  refine ⟨hbar, fun i j ↦ ?_⟩
  have hij := congrFun (congrFun hbar i) j
  rw [pureWeightQuotient_monodromyUR, Matrix.map_apply, Matrix.zero_apply,
    Ideal.Quotient.eq_zero_iff_mem] at hij
  exact hij

/-- Specialization at a maximal ideal $\mathfrak{m}_x \subset A$: nonvanishing of the residual
shifted characteristic determinant in the residue field $A / \mathfrak{m}_x$ forces every entry of
$N_{12}$ into $\mathfrak{m}_x$. -/
theorem pureWeight_monodromyUR_mem_maximal {d₁ d₂ : ℕ} {A : Type u} [CommRing A]
    (mx : Ideal A) [mx.IsMaximal] {L : PureWeightFrobLocus d₁ d₂ A}
    (hL : pureWeightIntertwines L)
    (hne : (Polynomial.aeval (((L.placeNorm : A ⧸ mx)) • (pureWeightQuotient mx L).frobRight)
      (pureWeightQuotient mx L).frobLeft.charpoly).det ≠ 0) :
    ∀ (i : Fin d₁) (j : Fin d₂), L.monodromyUR i j ∈ mx := by
  let _ : Field (A ⧸ mx) := Ideal.Quotient.field mx
  exact (pureWeight_monodromyUR_quotient_eq_zero mx hL (IsUnit.mk0 _ hne)).2

/-- Local deformation-ring lifting: over a local ring $A$ with maximal ideal $\mathfrak{m}_A$, if
`pureWeightIntertwines L` and the residual shifted characteristic determinant at $\mathfrak{m}_A$ is
a unit in $A / \mathfrak{m}_A$, then $N_{12} = 0$ identically over $A$. -/
theorem pureWeight_monodromyUR_eq_zero_local {d₁ d₂ : ℕ} {A : Type u}
    [CommRing A] [IsLocalRing A] {L : PureWeightFrobLocus d₁ d₂ A}
    (hL : pureWeightIntertwines L)
    (hres : IsUnit (Polynomial.aeval
      (((L.placeNorm : A ⧸ IsLocalRing.maximalIdeal A)) •
        (pureWeightQuotient (IsLocalRing.maximalIdeal A) L).frobRight)
      (pureWeightQuotient (IsLocalRing.maximalIdeal A) L).frobLeft.charpoly).det) :
    L.monodromyUR = 0 := by
  let mA := IsLocalRing.maximalIdeal A
  let D : A := (Polynomial.aeval ((L.placeNorm : A) • L.frobRight) L.frobLeft.charpoly).det
  have hmap : Ideal.Quotient.mk mA D =
      (Polynomial.aeval (((L.placeNorm : A ⧸ mA)) • (pureWeightQuotient mA L).frobRight)
        (pureWeightQuotient mA L).frobLeft.charpoly).det := by
    simpa [D, mA] using monodromy_map_shifted_charpoly_det (Ideal.Quotient.mk mA)
      (L.placeNorm : A) L.frobLeft L.frobRight
  have hnot_mem : D ∉ mA := by
    intro hmem
    have hzero : Ideal.Quotient.mk mA D = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [hmap] at hzero
    have : Nontrivial (A ⧸ mA) :=
      Ideal.Quotient.nontrivial_iff.mpr (IsLocalRing.maximalIdeal.isMaximal A).ne_top
    exact hres.ne_zero hzero
  have hD_unit : IsUnit D := IsLocalRing.notMem_maximalIdeal.mp hnot_mem
  exact monodromy_rect_eq_zero_of_charpoly_unit hL hD_unit

/-- Global vanishing along a reduced family (Bellaiche-Chenevier Section 8.2.3): if a family of
specialization ideals $(m_x)_{x \in \iota}$ has trivial common intersection and at every
$x \in \iota$ the residual shifted characteristic determinant is a unit in $A / m_x$, then
$N_{12} = 0$ identically over $A$. -/
theorem pureWeight_monodromyUR_eq_zero_dense {d₁ d₂ : ℕ} {A : Type u}
    {ι : Type v} [CommRing A] (m : ι → Ideal A)
    (hdense : ∀ a : A, (∀ x : ι, a ∈ m x) → a = 0)
    {L : PureWeightFrobLocus d₁ d₂ A} (hL : pureWeightIntertwines L)
    (hpts : ∀ x : ι, IsUnit (Polynomial.aeval
      (((L.placeNorm : A ⧸ m x)) • (pureWeightQuotient (m x) L).frobRight)
      (pureWeightQuotient (m x) L).frobLeft.charpoly).det) :
    L.monodromyUR = 0 := by
  ext i j
  exact hdense (L.monodromyUR i j) fun x ↦
    (pureWeight_monodromyUR_quotient_eq_zero (m x) hL (hpts x)).2 i j

end WeightPurityAndReduction

/-! ### 4. Ground Realizations and Hypothesis-Sharpness Counterexamples -/

section GroundRealizationsAndSharpness

/-- Closed $2 \times 2$ Steinberg Weil-Deligne operator pair over $\mathbb{Z}$ at $q_v = 2$, with
non-scalar Frobenius $\mathrm{diag}(2, 1)$ and non-scalar nilpotent monodromy $E_{01}$. -/
def weilDeligneSteinbergInt : WeilDeligneOperatorPair 2 ℤ where
  normScalar := 2
  frobMat := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 2 else 0) else (if j = 0 then 0 else 1)
  monodromyMat := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 0 else 1) else 0

/-- Closed $3 \times 3$ upper-triangular Weil-Deligne operator pair over $\mathbb{Q}$ at $q_v = 3$,
with non-scalar Frobenius matrix and zero monodromy. -/
def weilDelignePureThreeRat : WeilDeligneOperatorPair 3 ℚ where
  normScalar := 3
  frobMat := Matrix.of fun i j : Fin 3 ↦
    if i = 0 then (if j = 0 then 1 else if j = 1 then 1 else 0)
    else if i = 1 then (if j = 1 then -1 else if j = 2 then 1 else 0)
    else (if j = 2 then 2 else 0)
  monodromyMat := 0

/-- Closed $2 \times 2$ Weil-Deligne operator pair over $\mathbb{Z}/7\mathbb{Z}$ at $q_v = 8 \equiv
1 \pmod 7$, with non-scalar unipotent Frobenius and nonzero nilpotent monodromy. -/
def weilDeligneCongruentModSeven : WeilDeligneOperatorPair 2 (ZMod 7) where
  normScalar := 8
  frobMat := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else 1) else (if j = 0 then 0 else 1)
  monodromyMat := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 0 else 3) else 0

/-- Closed $2 \times 2$ degenerate Weil-Deligne pair over $\mathbb{Z}/7\mathbb{Z}$ at wild place
norm $q_v = 7 \equiv 0 \pmod 7$, with $\Phi = 0$ and non-scalar invertible $N$. -/
def weilDeligneWildModSeven : WeilDeligneOperatorPair 2 (ZMod 7) where
  normScalar := 7
  frobMat := 0
  monodromyMat := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then 0 else 1)

/-- Closed $(2, 2)$-block GMA splitting over $\mathbb{Q}$ at $q_v = 2$ with non-scalar Frobenius
blocks of coprime characteristic polynomials. -/
def gmaBlockPureRat : GmaBlockMonodromySplit 2 2 ℚ where
  normScalar := 2
  frobLeft := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then 0 else -1)
  frobRight := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 0)
  monodromyUL := 0
  monodromyUR := 0
  monodromyLL := 0
  monodromyLR := 0

/-- Closed $(2, 2)$-block Steinberg GMA splitting over $\mathbb{Z}$ at $q_v = 3$ with non-scalar
Frobenius blocks and nonzero intertwining blocks $N_{11}, N_{12}$. -/
def gmaBlockSteinbergInt : GmaBlockMonodromySplit 2 2 ℤ where
  normScalar := 3
  frobLeft := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 9 else 0) else (if j = 0 then 0 else 3)
  frobRight := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 2 else 2)
  monodromyUL := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 0 else 1) else 0
  monodromyUR := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then 0 else (if j = 0 then 1 else 0)
  monodromyLL := 0
  monodromyLR := 0

/-- Closed equal-weight pure locus datum over $\mathbb{Z}$ at $q_v = 3$ and $w_1 = w_2 = 0$ with
non-scalar Frobenius blocks. -/
def pureWeightUnitaryInt : PureWeightFrobLocus 2 2 ℤ where
  placeNorm := 3
  leftWeight := 0
  rightWeight := 0
  frobLeft := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else 1) else (if j = 0 then 0 else -1)
  frobRight := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 0)
  monodromyUR := 0

/-- Closed weight-shifted locus datum over $\mathbb{Q}$ at $q_v = 2$ with $w_1 = 2, w_2 = 0$,
non-scalar Frobenius blocks, and nonzero intertwining off-diagonal monodromy $N_{12}$. -/
def pureWeightShiftedRat : PureWeightFrobLocus 2 2 ℚ where
  placeNorm := 2
  leftWeight := 2
  rightWeight := 0
  frobLeft := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 0 else -2)
  frobRight := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 0 else -1)
  monodromyUR := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else 0) else 0

/-- Closed locus datum over $\mathbb{Z}$ at $q_v = 2$ whose integral Frobenius blocks satisfy
$5 - 2 \cdot 1 = 3 \equiv 0 \pmod 3$, permitting nonzero residual monodromy modulo $(3)$. -/
def pureWeightCongruentThreeInt : PureWeightFrobLocus 2 2 ℤ where
  placeNorm := 2
  leftWeight := 0
  rightWeight := 0
  frobLeft := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 5 else 0) else (if j = 0 then 0 else 1)
  frobRight := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 0 else 4)
  monodromyUR := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else 0) else 0

/-- Four-entry extensionality helper for $2 \times 2$ matrices. -/
private theorem matrix_fin2_ext {R : Type u} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

/-- Ground verification of all fields and linear endomorphisms of `weilDeligneSteinbergInt`. -/
theorem weilDeligneSteinbergInt_fields :
    weilDeligneSteinbergInt.normScalar = 2 ∧
      weilDeligneSteinbergInt.frobMat 0 0 ≠ weilDeligneSteinbergInt.frobMat 1 1 ∧
      weilDeligneFrobEndo weilDeligneSteinbergInt (fun i ↦ if i = 0 then 1 else 0) 0 = 2 ∧
      weilDeligneMonodromyEndo weilDeligneSteinbergInt (fun i ↦ if i = 0 then 0 else 1) 0 = 1 := by
  refine ⟨rfl, by decide, ?_, ?_⟩
  · simp [weilDeligneFrobEndo, weilDeligneSteinbergInt, Matrix.mulVec, dotProduct]
  · simp [weilDeligneMonodromyEndo, weilDeligneSteinbergInt, Matrix.mulVec, dotProduct]

/-- Ground verification of all fields and Grothendieck intertwining of `weilDelignePureThreeRat`. -/
theorem weilDelignePureThreeRat_fields :
    weilDelignePureThreeRat.normScalar = 3 ∧ weilDelignePureThreeRat.frobMat 0 1 = 1 ∧
      weilDelignePureThreeRat.monodromyMat = 0 ∧ weilDeligneIntertwines weilDelignePureThreeRat :=
  ⟨rfl, by simp [weilDelignePureThreeRat], rfl,
    by simp [weilDeligneIntertwines, weilDelignePureThreeRat]⟩

/-- Ground verification of Frobenius fields and block monodromy of `gmaBlockPureRat`. -/
theorem gmaBlockPureRat_fields :
    gmaBlockPureRat.normScalar = 2 ∧ gmaBlockPureRat.frobLeft 0 1 = 2 ∧
      gmaBlockPureRat.frobRight 0 1 = 1 ∧ gmaBlockMonodromyFromBlocks gmaBlockPureRat = 0 := by
  refine ⟨rfl, by simp [gmaBlockPureRat], by simp [gmaBlockPureRat], ?_⟩
  ext (i | i) (j | j)
  · simp [gmaBlockMonodromyFromBlocks, gmaBlockPureRat]
  · simp [gmaBlockMonodromyFromBlocks, gmaBlockPureRat]
  · simp [gmaBlockMonodromyFromBlocks, gmaBlockPureRat]
  · simp [gmaBlockMonodromyFromBlocks, gmaBlockPureRat]

/-- Ground verification of lower and upper-right monodromy block fields of `gmaBlockPureRat`. -/
theorem gmaBlockPureRat_lower_fields :
    gmaBlockPureRat.monodromyLL = 0 ∧ gmaBlockPureRat.monodromyLR = 0 ∧
      gmaBlockPureRat.monodromyUR = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- Ground verification of upper monodromy fields and Grothendieck intertwining of
`gmaBlockSteinbergInt`. -/
theorem gmaBlockSteinbergInt_fields :
    gmaBlockSteinbergInt.normScalar = 3 ∧ gmaBlockSteinbergInt.monodromyUL 0 1 = 1 ∧
      gmaBlockSteinbergInt.monodromyUR 1 0 = 1 ∧ gmaBlockIntertwines gmaBlockSteinbergInt := by
  refine ⟨rfl, by decide, by decide, (gmaBlockIntertwines_iff _).mpr ?_⟩
  exact ⟨matrix_fin2_ext (by decide) (by decide) (by decide) (by decide),
    matrix_fin2_ext (by decide) (by decide) (by decide) (by decide),
    by simp [gmaBlockSteinbergInt], by simp [gmaBlockSteinbergInt]⟩

/-- Ground verification of scalar, weight, and intertwining fields of `pureWeightUnitaryInt`. -/
theorem pureWeightUnitaryInt_fields :
    pureWeightUnitaryInt.placeNorm = 3 ∧ pureWeightUnitaryInt.leftWeight = 0 ∧
      pureWeightUnitaryInt.rightWeight = 0 ∧ pureWeightIntertwines pureWeightUnitaryInt :=
  ⟨rfl, rfl, rfl, by simp [pureWeightIntertwines, pureWeightUnitaryInt]⟩

/-- Ground verification of Frobenius and monodromy matrix fields of `pureWeightUnitaryInt`. -/
theorem pureWeightUnitaryInt_frob_fields :
    pureWeightUnitaryInt.frobLeft 0 1 = 1 ∧ pureWeightUnitaryInt.frobRight 0 1 = 1 ∧
      pureWeightUnitaryInt.monodromyUR = 0 :=
  ⟨by decide, by decide, rfl⟩

/-- Sharpness counterexample (a): when $\alpha_1 = q_v \alpha_2$ ($\Phi = \mathrm{diag}(2, 1)$ at
$q_v = 2$), the Steinberg nilpotent matrix $N = E_{01}$ satisfies $\Phi N = 2 N \Phi$ and
$N^2 = 0$, yet $N_{0,1} = 1 \ne 0$. -/
theorem sharpness_monodromy_steinberg_ratio_nonzero :
    weilDeligneIntertwines weilDeligneSteinbergInt ∧
      weilDeligneSteinbergInt.monodromyMat ^ 2 = 0 ∧
      weilDeligneSteinbergInt.monodromyMat 0 1 = 1 ∧
      weilDeligneSteinbergInt.monodromyMat ≠ 0 := by
  refine ⟨matrix_fin2_ext (by decide) (by decide) (by decide) (by decide),
    matrix_fin2_ext (by decide) (by decide) (by decide) (by decide), by decide, fun hzero ↦ ?_⟩
  have h01 : weilDeligneSteinbergInt.monodromyMat 0 1 = 0 := by rw [hzero, Matrix.zero_apply]
  exact absurd h01 (by decide)

/-- Sharpness counterexample (b): when $q_v \equiv 1 \pmod \ell$ ($q_v = 8, \ell = 7$),
$q_v - 1 = 0$ in $\mathbb{Z}/7\mathbb{Z}$ and the non-scalar unipotent Frobenius pair
`weilDeligneCongruentModSeven` satisfies $\Phi N = 8 N \Phi$ with nonzero nilpotent $N \ne 0$. -/
theorem sharpness_monodromy_congruent_norm_mod_ell :
    weilDeligneCongruentModSeven.normScalar - 1 = 0 ∧
      weilDeligneIntertwines weilDeligneCongruentModSeven ∧
      weilDeligneCongruentModSeven.monodromyMat ^ 2 = 0 ∧
      weilDeligneCongruentModSeven.monodromyMat ≠ 0 := by
  refine ⟨by decide, matrix_fin2_ext (by decide) (by decide) (by decide) (by decide),
    matrix_fin2_ext (by decide) (by decide) (by decide) (by decide), fun hzero ↦ ?_⟩
  have h01 : weilDeligneCongruentModSeven.monodromyMat 0 1 = 0 := by rw [hzero, Matrix.zero_apply]
  exact absurd h01 (by decide)

/-- Sharpness counterexample (c): at a wild place where $\ell \mid q_v$ ($q_v = 7 \equiv 0 \pmod
7$), `weilDeligneWildModSeven` has non-unit norm scalar $0$ and satisfies $\Phi N = q_v N \Phi$ with
$\Phi = 0$, yet $\det(N) = 1$ so $N$ is invertible and $N^2 \ne 0$. -/
theorem sharpness_monodromy_wild_place_nonunit_norm :
    weilDeligneIntertwines weilDeligneWildModSeven ∧
      (∀ u : (ZMod 7)ˣ, (u : ZMod 7) ≠ weilDeligneWildModSeven.normScalar) ∧
      weilDeligneWildModSeven.monodromyMat.det = 1 ∧
      weilDeligneWildModSeven.monodromyMat ^ 2 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [weilDeligneIntertwines, weilDeligneWildModSeven]
  · intro u hu
    have hval : weilDeligneWildModSeven.normScalar = 0 := by decide
    have hmul : (u : ZMod 7) * ↑u⁻¹ = 1 := Units.mul_inv u
    rw [hu, hval, zero_mul] at hmul
    exact absurd hmul (by decide)
  · rw [Matrix.det_fin_two]
    decide
  · intro hsq
    have h00 : (weilDeligneWildModSeven.monodromyMat ^ 2) 0 0 = 0 := by
      rw [hsq, Matrix.zero_apply]
    exact absurd h00 (by decide)

/-- Sharpness counterexample (d): when the integer Weil weights differ by $2$ ($w_1 = 2, w_2 = 0$
at $q_v = 2$), the norm-squared gap `frobRatioNormSqGap 2 2 0` vanishes and
`pureWeightShiftedRat` satisfies $\Phi_1 N_{12} = 2 N_{12} \Phi_2$ with $N_{12} \ne 0$. -/
theorem sharpness_monodromy_shifted_weight_two :
    pureWeightShiftedRat.leftWeight = pureWeightShiftedRat.rightWeight + 2 ∧
      frobRatioNormSqGap (pureWeightShiftedRat.placeNorm : ℚ)
        pureWeightShiftedRat.leftWeight pureWeightShiftedRat.rightWeight = 0 ∧
      pureWeightIntertwines pureWeightShiftedRat ∧
      pureWeightShiftedRat.monodromyUR ≠ 0 := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · norm_num [frobRatioNormSqGap, pureWeightShiftedRat]
  · rw [pureWeightIntertwines]
    refine matrix_fin2_ext ?_ ?_ ?_ ?_
    · simp [pureWeightShiftedRat, Matrix.mul_apply]
    · simp [pureWeightShiftedRat, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [pureWeightShiftedRat, Matrix.mul_apply]
    · simp [pureWeightShiftedRat, Matrix.mul_apply]
  · intro hzero
    have h00 : pureWeightShiftedRat.monodromyUR 0 0 = 0 := by rw [hzero, Matrix.zero_apply]
    have h1 : pureWeightShiftedRat.monodromyUR 0 0 = 1 := by simp [pureWeightShiftedRat]
    linarith

/-- Sharpness counterexample (e): when the shifted eigenvalue difference $5 - 2 \cdot 1 = 3$ fails
to be a unit modulo $\mathfrak{m}_x = (3) \subset \mathbb{Z}$, the mod-$3$ reduction of
`pureWeightCongruentThreeInt` satisfies $\bar{\Phi}_1 \bar{N}_{12} = 2 \bar{N}_{12} \bar{\Phi}_2$
with $\bar{N}_{12} \ne 0$. -/
theorem sharpness_monodromy_lift_mod_ell_nonzero :
    pureWeightIntertwines
        (pureWeightQuotient (Ideal.span {(3 : ℤ)}) pureWeightCongruentThreeInt) ∧
      (pureWeightQuotient (Ideal.span {(3 : ℤ)}) pureWeightCongruentThreeInt).monodromyUR ≠ 0 := by
  let I3 : Ideal ℤ := Ideal.span {(3 : ℤ)}
  change pureWeightIntertwines (pureWeightQuotient I3 pureWeightCongruentThreeInt) ∧
    (pureWeightQuotient I3 pureWeightCongruentThreeInt).monodromyUR ≠ 0
  refine ⟨?_, ?_⟩
  · rw [pureWeightIntertwines]
    refine matrix_fin2_ext ?_ ?_ ?_ ?_
    · simp only [pureWeightQuotient, pureWeightCongruentThreeInt, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      rw [← map_mul, ← map_mul, ← map_add, ← map_mul, ← map_mul, ← map_add,
        show ((2 : ℕ) : ℤ ⧸ I3) = Ideal.Quotient.mk I3 2 from rfl, ← map_mul]
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨1, by norm_num⟩)
    · simp [pureWeightQuotient, pureWeightCongruentThreeInt, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [pureWeightQuotient, pureWeightCongruentThreeInt, Matrix.mul_apply]
    · simp [pureWeightQuotient, pureWeightCongruentThreeInt, Matrix.mul_apply]
  · intro hzero
    have h00 := congrFun (congrFun hzero 0) 0
    rw [pureWeightQuotient_monodromyUR, Matrix.map_apply, Matrix.zero_apply,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h00
    have h1 : pureWeightCongruentThreeInt.monodromyUR 0 0 = 1 := rfl
    rw [h1] at h00
    rcases h00 with ⟨k, hk⟩
    omega

end GroundRealizationsAndSharpness

end NumberTheory.GaloisDeformation.MonodromyPureLoc
end
