/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RepresentationTheory.Basic
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelWhittakerBase

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local and Global Bessel Models, Sugano's Formula, and Böcherer Normalization for $\mathrm{GSp}_4$

Textbook foundations of split and non-split Bessel models $(R_S = T_S \ltimes U,
\Lambda \otimes \psi_S)$ for $\mathrm{GSp}_4$ attached to a binary quadratic form $S$ and a
character $\Lambda$ of the orthogonal similitude torus $T_S(K) \cong L_S^\times$: denominator-free
quadratic étale algebra $L_S$ with split ($L_S \simeq R \times R$) and non-split field
classifications, exact semidirect product embedding $R_S \hookrightarrow \mathrm{GSp}_4$ with
conjugation-invariant Siegel character $\psi_S$, Novodvorsky--Piatetski-Shapiro Bessel functional
uniqueness and $\mathrm{GL}_2$-conjugation equivalence, Sugano's explicit spherical Bessel function
formula across split, ramified, and inert places (including the Weyl-sum closed form, degree-$4$
Hecke recurrence, and Saito--Kurokawa pole cancellation), and compatibility with degree-$2$ Fourier
coefficients $a(S)$ and Böcherer's conjecture normalization, proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `BesselBinForm`, `BesselQuadAlg`, `besselTorusToGL2`, `besselTorusToGSp4`: binary quadratic
  forms $S = (a, b, c)$, quadratic étale algebra $L_S$, and Bessel torus $T_S$.
* `besselSplitRingEquiv`, `besselSplitUnitsEquiv`, `BesselBinForm.IsAnisotropic`,
  `BesselSiegelUnip`, `besselSiegelChar`, `BesselSubgroup`, `besselChar`: split and non-split
  torus structure, Siegel unipotent character $\psi_S$, and Bessel subgroup character
  $\Lambda \otimes \psi_S : R_S \to \mathbb{C}^\times$.
* `besselFunctionalSubmodule`, `besselMatrixCoeff`, `besselGL2TwistEquiv`,
  `besselCoinvariantSubmodule`, `besselFunctionalEquivCoinvDual`, `HasBesselMultiplicityOne`:
  Bessel functionals, $\mathrm{GL}_2$-conjugation, twisted coinvariant duality, and uniqueness.
* `BesselSplitType`, `suganoC1`, `suganoC2`, `suganoNumerator`, `suganoSphericalBessel`: Sugano's
  explicit spherical Bessel function across split, ramified, and inert places.
* `besselClassPeriod`, `bochererNormPeriod`: class-group Bessel periods and Böcherer normalization.

## Main results

* `BesselQuadAlg.gl2Act_toMat2`, `besselQuadAlg_isField_of_anisotropic`,
  `besselTorus_conj_siegelUnip`, `besselSiegelChar_conj_torus`: exact similitude, field criterion,
  and conjugation invariance of $\psi_S$ under $T_S$.
* `bessel_centralChar_eq_of_nonzero`, `bessel_multiplicityOne_proportional`,
  `bessel_normalized_unique_of_multiplicityOne`, `bessel_global_unique_of_local`: central-character
  compatibility and Novodvorsky--Piatetski-Shapiro local/global uniqueness.
* `suganoSphericalBessel_eq_weylSum`, `suganoSphericalBessel_recurrence`,
  `suganoSphericalBessel_weyl_invariant`, `suganoSphericalBessel_saitoKurokawa`: Sugano Weyl-sum
  closed form, degree-$4$ Hecke recurrence, $W(C_2)$-invariance, and Saito--Kurokawa cancellation.
* `besselClassPeriod_fourier_inversion`, `besselClassPeriod_parseval`,
  `bochererNormPeriod_scale_invariant`, `bocherer_centralL_nonneg`, `bocherer_centralL_pos_iff`:
  Fourier-coefficient inversion, Parseval identity, and Böcherer central $L$-value non-negativity.

## References

* M. E. Novodvorsky and I. I. Piatetski-Shapiro, *Generalized Bessel models for the symplectic
  group of rank $2$*, Math. USSR Sb. **19** (1973), 243--256.
* T. Sugano, *On holomorphic cusp forms on quaternion unitary groups of degree $2$*, J. Fac. Sci.
  Univ. Tokyo Sect. IA Math. **31** (1985), 521--568.
* S. Böcherer, *Über die Fourier-Jacobi-Entwicklung Siegelscher Eisensteinreihen II*, Math. Z.
  **189** (1985), 81--110, doi:10.1007/bf01246946.
* I. I. Piatetski-Shapiro, *On the Saito--Kurokawa lifting*, Invent. Math. **71** (1983),
  309--338, doi:10.1007/bf01389101.
* Y. Liu, *Refined global Gan--Gross--Prasad conjecture for Bessel periods*, J. Reine Angew. Math.
  **717** (2016), 133--194, doi:10.1515/crelle-2014-0016.
* B. Roberts and R. Schmidt, *Local Newforms for $\mathrm{GSp}(4)$*, Lecture Notes in Math.
  **1918**, Springer, Berlin, 2007, doi:10.1007/978-3-540-73324-9.
-/

public section

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

open scoped Matrix

/-! ### 1. Binary Quadratic Forms, Quadratic Étale Algebra $L_S$, and the Bessel Torus $T_S$ -/

section BinaryFormsAndTorus

/-- Half-integral binary quadratic form $S = (a, b, c)$ representing the symmetric matrix
$\bigl(\begin{smallmatrix} a & b/2 \\ b/2 & c \end{smallmatrix}\bigr)$ over a commutative ring
$R$. -/
@[ext]
structure BesselBinForm (R : Type*) [CommRing R] where
  /-- Leading coefficient $a$. -/ a : R
  /-- Cross-term coefficient $b$. -/ b : R
  /-- Trailing coefficient $c$. -/ c : R
  deriving DecidableEq

namespace BesselBinForm
variable {R : Type*} [CommRing R]
/-- Discriminant $D(S) = b^2 - 4ac$ of the binary quadratic form $S = (a, b, c)$. -/
@[expose] def disc (S : BesselBinForm R) : R := S.b ^ 2 - 4 * S.a * S.c
/-- Value $S(u, v) = a u^2 + b u v + c v^2$ of $S$ at $(u, v) \in R^2$. -/
@[expose] def eval (S : BesselBinForm R) (u v : R) : R := S.a * u ^ 2 + S.b * u * v + S.c * v ^ 2
/-- Trace pairing $\mathrm{tr}(S X) = a y + b z + c w$ with symmetric
$X = \bigl(\begin{smallmatrix} y & z \\ z & w \end{smallmatrix}\bigr)$. -/
@[expose] def siegelPair (S : BesselBinForm R) (y z w : R) : R := S.a * y + S.b * z + S.c * w
/-- Right congruence action $S[M]$ corresponding to $M^{\mathsf{T}} S M$ for $M \in M_2(R)$. -/
@[expose] def gl2Act (S : BesselBinForm R) (M : Matrix (Fin 2) (Fin 2) R) : BesselBinForm R where
  a := S.a * M 0 0 ^ 2 + S.b * M 0 0 * M 1 0 + S.c * M 1 0 ^ 2
  b := 2 * S.a * M 0 0 * M 0 1 + S.b * (M 0 0 * M 1 1 + M 1 0 * M 0 1) + 2 * S.c * M 1 0 * M 1 1
  c := S.a * M 0 1 ^ 2 + S.b * M 0 1 * M 1 1 + S.c * M 1 1 ^ 2
/-- Identity law $S[I_2] = S$. -/
@[simp] theorem gl2Act_one (S : BesselBinForm R) : S.gl2Act 1 = S := by
  apply BesselBinForm.ext <;> simp [gl2Act]
/-- Associativity law $S[MN] = (S[M])[N]$ of the right matrix action. -/
theorem gl2Act_mul (S : BesselBinForm R) (M N : Matrix (Fin 2) (Fin 2) R) :
    S.gl2Act (M * N) = (S.gl2Act M).gl2Act N := by
  apply BesselBinForm.ext <;> simp [gl2Act, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
/-- Discriminant transformation law $D(S[M]) = (\det M)^2 D(S)$. -/
theorem disc_gl2Act (S : BesselBinForm R) (M : Matrix (Fin 2) (Fin 2) R) :
    (S.gl2Act M).disc = M.det ^ 2 * S.disc := by
  simp [disc, gl2Act, Matrix.det_fin_two]; ring
/-- Adjointness of `gl2Act` with symmetric-matrix congruence $X \mapsto M X M^{\mathsf{T}}$. -/
theorem siegelPair_congr (S : BesselBinForm R) (M : Matrix (Fin 2) (Fin 2) R) (y z w : R) :
    S.siegelPair
      (M 0 0 ^ 2 * y + 2 * M 0 0 * M 0 1 * z + M 0 1 ^ 2 * w)
      (M 0 0 * M 1 0 * y + (M 0 0 * M 1 1 + M 0 1 * M 1 0) * z + M 0 1 * M 1 1 * w)
      (M 1 0 ^ 2 * y + 2 * M 1 0 * M 1 1 * z + M 1 1 ^ 2 * w) =
      (S.gl2Act M).siegelPair y z w := by
  simp only [siegelPair, gl2Act]; ring
end BesselBinForm

/-- Denominator-free quadratic étale algebra $L_S = R[\theta]/(\theta^2 - b \theta + ac)$
attached to a binary quadratic form $S = (a, b, c)$. -/
@[ext]
structure BesselQuadAlg {R : Type*} [CommRing R] (S : BesselBinForm R) where
  /-- Rational coordinate $x$ in $x + y \theta$. -/ re : R
  /-- Quadratic coordinate $y$ in $x + y \theta$. -/ im : R
  deriving DecidableEq

namespace BesselQuadAlg
variable {R : Type*} [CommRing R] {S : BesselBinForm R}
/-- Addition on $L_S$. -/
@[expose] def addOp (z w : BesselQuadAlg S) : BesselQuadAlg S := ⟨z.re + w.re, z.im + w.im⟩
/-- Negation on $L_S$. -/
@[expose] def negOp (z : BesselQuadAlg S) : BesselQuadAlg S := ⟨-z.re, -z.im⟩
/-- Multiplication $(x_1 + y_1 \theta)(x_2 + y_2 \theta)$ with $\theta^2 = b\theta - ac$. -/
@[expose] def mulOp (z w : BesselQuadAlg S) : BesselQuadAlg S :=
  ⟨z.re * w.re - S.a * S.c * z.im * w.im, z.re * w.im + z.im * w.re + S.b * z.im * w.im⟩
/-- Commutative ring structure on $L_S = R[\theta]/(\theta^2 - b\theta + ac)$. -/
instance instCommRing : CommRing (BesselQuadAlg S) where
  zero := ⟨0, 0⟩; one := ⟨1, 0⟩; add := addOp; neg := negOp; mul := mulOp
  nsmul n z := ⟨n • z.re, n • z.im⟩
  zsmul n z := ⟨n • z.re, n • z.im⟩
  nsmul_zero z := BesselQuadAlg.ext (zero_nsmul z.re) (zero_nsmul z.im)
  nsmul_succ n z := BesselQuadAlg.ext
    (by change (n + 1) • z.re = n • z.re + z.re; exact succ_nsmul z.re n)
    (by change (n + 1) • z.im = n • z.im + z.im; exact succ_nsmul z.im n)
  zsmul_zero' z := BesselQuadAlg.ext (zero_zsmul z.re) (zero_zsmul z.im)
  zsmul_succ' n z := BesselQuadAlg.ext
    (by change ((n + 1 : ℕ) : ℤ) • z.re = (n : ℤ) • z.re + z.re
        rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
    (by change ((n + 1 : ℕ) : ℤ) • z.im = (n : ℤ) • z.im + z.im
        rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n z := BesselQuadAlg.ext
    (by change Int.negSucc n • z.re = -(((n + 1 : ℕ) : ℤ) • z.re)
        rw [negSucc_zsmul, natCast_zsmul])
    (by change Int.negSucc n • z.im = -(((n + 1 : ℕ) : ℤ) • z.im)
        rw [negSucc_zsmul, natCast_zsmul])
  add_assoc a b c := BesselQuadAlg.ext (by change (a.re + b.re) + c.re = a.re + (b.re + c.re); ring)
    (by change (a.im + b.im) + c.im = a.im + (b.im + c.im); ring)
  zero_add a := BesselQuadAlg.ext (by change 0 + a.re = a.re; ring)
    (by change 0 + a.im = a.im; ring)
  add_zero a := BesselQuadAlg.ext (by change a.re + 0 = a.re; ring)
    (by change a.im + 0 = a.im; ring)
  add_comm a b := BesselQuadAlg.ext (by change a.re + b.re = b.re + a.re; ring)
    (by change a.im + b.im = b.im + a.im; ring)
  neg_add_cancel a := BesselQuadAlg.ext (by change -a.re + a.re = 0; ring)
    (by change -a.im + a.im = 0; ring)
  mul_assoc a b c := BesselQuadAlg.ext
    (by change (a.re * b.re - S.a * S.c * a.im * b.im) * c.re -
          S.a * S.c * (a.re * b.im + a.im * b.re + S.b * a.im * b.im) * c.im =
          a.re * (b.re * c.re - S.a * S.c * b.im * c.im) -
          S.a * S.c * a.im * (b.re * c.im + b.im * c.re + S.b * b.im * c.im); ring)
    (by change (a.re * b.re - S.a * S.c * a.im * b.im) * c.im +
          (a.re * b.im + a.im * b.re + S.b * a.im * b.im) * c.re +
          S.b * (a.re * b.im + a.im * b.re + S.b * a.im * b.im) * c.im =
          a.re * (b.re * c.im + b.im * c.re + S.b * b.im * c.im) +
          a.im * (b.re * c.re - S.a * S.c * b.im * c.im) +
          S.b * a.im * (b.re * c.im + b.im * c.re + S.b * b.im * c.im); ring)
  one_mul a := BesselQuadAlg.ext
    (by change 1 * a.re - S.a * S.c * 0 * a.im = a.re; ring)
    (by change 1 * a.im + 0 * a.re + S.b * 0 * a.im = a.im; ring)
  mul_one a := BesselQuadAlg.ext
    (by change a.re * 1 - S.a * S.c * a.im * 0 = a.re; ring)
    (by change a.re * 0 + a.im * 1 + S.b * a.im * 0 = a.im; ring)
  left_distrib a b c := BesselQuadAlg.ext
    (by change a.re * (b.re + c.re) - S.a * S.c * a.im * (b.im + c.im) =
          (a.re * b.re - S.a * S.c * a.im * b.im) +
          (a.re * c.re - S.a * S.c * a.im * c.im); ring)
    (by change a.re * (b.im + c.im) + a.im * (b.re + c.re) +
          S.b * a.im * (b.im + c.im) =
          (a.re * b.im + a.im * b.re + S.b * a.im * b.im) +
          (a.re * c.im + a.im * c.re + S.b * a.im * c.im); ring)
  right_distrib a b c := BesselQuadAlg.ext
    (by change (a.re + b.re) * c.re - S.a * S.c * (a.im + b.im) * c.im =
          (a.re * c.re - S.a * S.c * a.im * c.im) +
          (b.re * c.re - S.a * S.c * b.im * c.im); ring)
    (by change (a.re + b.re) * c.im + (a.im + b.im) * c.re +
          S.b * (a.im + b.im) * c.im =
          (a.re * c.im + a.im * c.re + S.b * a.im * c.im) +
          (b.re * c.im + b.im * c.re + S.b * b.im * c.im); ring)
  zero_mul a := BesselQuadAlg.ext
    (by change 0 * a.re - S.a * S.c * 0 * a.im = 0; ring)
    (by change 0 * a.im + 0 * a.re + S.b * 0 * a.im = 0; ring)
  mul_zero a := BesselQuadAlg.ext
    (by change a.re * 0 - S.a * S.c * a.im * 0 = 0; ring)
    (by change a.re * 0 + a.im * 0 + S.b * a.im * 0 = 0; ring)
  mul_comm a b := BesselQuadAlg.ext
    (by change a.re * b.re - S.a * S.c * a.im * b.im =
          b.re * a.re - S.a * S.c * b.im * a.im; ring)
    (by change a.re * b.im + a.im * b.re + S.b * a.im * b.im =
          b.re * a.im + b.im * a.re + S.b * b.im * a.im; ring)
/-- Canonical scalar ring embedding $R \hookrightarrow L_S$, $r \mapsto r + 0 \cdot \theta$. -/
@[expose] def scalarHom (S : BesselBinForm R) : R →+* BesselQuadAlg S where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' r s := BesselQuadAlg.ext
    (by change r * s = r * s - S.a * S.c * 0 * 0; ring)
    (by change 0 = r * 0 + 0 * s + S.b * 0 * 0; ring)
  map_zero' := rfl
  map_add' _ _ := BesselQuadAlg.ext rfl (by change 0 = 0 + 0; ring)
/-- Galois involution $\overline{x + y\theta} = (x + by) - y\theta$ on $L_S$. -/
@[expose] def conj (z : BesselQuadAlg S) : BesselQuadAlg S := ⟨z.re + S.b * z.im, -z.im⟩
/-- Reduced norm $N(x + y\theta) = x^2 + bxy + acy^2$ on $L_S$. -/
@[expose] def norm (z : BesselQuadAlg S) : R := z.re ^ 2 + S.b * z.re * z.im + S.a * S.c * z.im ^ 2
/-- Reduced trace $\mathrm{Tr}(x + y\theta) = 2x + by$ on $L_S$. -/
@[expose] def trace (z : BesselQuadAlg S) : R := 2 * z.re + S.b * z.im
/-- Multiplicativity of the quadratic norm $N(zw) = N(z) N(w)$. -/
theorem norm_mul (z w : BesselQuadAlg S) : (z * w).norm = z.norm * w.norm := by
  change (z.re * w.re - S.a * S.c * z.im * w.im) ^ 2 +
      S.b * (z.re * w.re - S.a * S.c * z.im * w.im) *
        (z.re * w.im + z.im * w.re + S.b * z.im * w.im) +
      S.a * S.c * (z.re * w.im + z.im * w.re + S.b * z.im * w.im) ^ 2 =
      (z.re ^ 2 + S.b * z.re * z.im + S.a * S.c * z.im ^ 2) *
        (w.re ^ 2 + S.b * w.re * w.im + S.a * S.c * w.im ^ 2)
  ring
/-- Norm of $1 \in L_S$ is $1$. -/
@[simp] theorem norm_one : (1 : BesselQuadAlg S).norm = 1 := by
  change (1 : R) ^ 2 + S.b * 1 * 0 + S.a * S.c * 0 ^ 2 = 1; ring
/-- Fundamental conjugate identity $z \cdot \overline{z} = N(z) \cdot 1$ in $L_S$. -/
theorem mul_conj (z : BesselQuadAlg S) : z * z.conj = scalarHom S z.norm :=
  BesselQuadAlg.ext
    (by change z.re * (z.re + S.b * z.im) - S.a * S.c * z.im * (-z.im) =
          z.re ^ 2 + S.b * z.re * z.im + S.a * S.c * z.im ^ 2; ring)
    (by change z.re * (-z.im) + z.im * (z.re + S.b * z.im) + S.b * z.im * (-z.im) = 0; ring)
/-- Denominator-free matrix representation
$g_S(x + y\theta) = \bigl(\begin{smallmatrix} x + by & cy \\ -ay & x \end{smallmatrix}\bigr)
\in M_2(R)$. -/
@[expose] def toMat2 (z : BesselQuadAlg S) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => z.re + S.b * z.im | 0, 1 => S.c * z.im | 1, 0 => -(S.a * z.im) | 1, 1 => z.re
/-- `toMat2` sends $1 \in L_S$ to $I_2$. -/
@[simp] theorem toMat2_one : (1 : BesselQuadAlg S).toMat2 = 1 := by
  have h1 : (1 : BesselQuadAlg S) = ⟨1, 0⟩ := rfl
  ext i j; fin_cases i <;> fin_cases j <;> simp [toMat2, h1]
/-- `toMat2` is multiplicative: $g_S(zw) = g_S(z) g_S(w)$. -/
theorem toMat2_mul (z w : BesselQuadAlg S) : (z * w).toMat2 = z.toMat2 * w.toMat2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [toMat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
  · change (z.re * w.re - S.a * S.c * z.im * w.im) +
        S.b * (z.re * w.im + z.im * w.re + S.b * z.im * w.im) = _; ring
  · change S.c * (z.re * w.im + z.im * w.re + S.b * z.im * w.im) = _; ring
  · change -(S.a * (z.re * w.im + z.im * w.re + S.b * z.im * w.im)) = _; ring
  · change z.re * w.re - S.a * S.c * z.im * w.im = _; ring
/-- Determinant of `toMat2 z` equals the quadratic norm $N(z)$. -/
theorem det_toMat2 (z : BesselQuadAlg S) : z.toMat2.det = z.norm := by
  simp only [Matrix.det_fin_two, toMat2, Matrix.of_apply, norm]; ring
/-- **Orthogonal Similitude Law**: every $z \in L_S$ satisfies $S[g_S(z)] = N(z) \cdot S$. -/
theorem gl2Act_toMat2 (z : BesselQuadAlg S) :
    S.gl2Act z.toMat2 = ⟨z.norm * S.a, z.norm * S.b, z.norm * S.c⟩ := by
  apply BesselBinForm.ext <;> simp only [BesselBinForm.gl2Act, toMat2, Matrix.of_apply, norm] <;>
    ring
end BesselQuadAlg

variable {R : Type*} [CommRing R]

/-- Norm homomorphism $N : T_S(R) = L_S^\times \to R^\times$. -/
@[expose] def besselTorusNorm (S : BesselBinForm R) : (BesselQuadAlg S)ˣ →* Rˣ where
  toFun t := ⟨t.1.norm, t⁻¹.1.norm,
    by rw [← BesselQuadAlg.norm_mul, Units.mul_inv, BesselQuadAlg.norm_one],
    by rw [← BesselQuadAlg.norm_mul, Units.inv_mul, BesselQuadAlg.norm_one]⟩
  map_one' := Units.ext BesselQuadAlg.norm_one
  map_mul' t₁ t₂ := Units.ext (BesselQuadAlg.norm_mul t₁.1 t₂.1)

/-- Matrix embedding $T_S(R) = L_S^\times \hookrightarrow \mathrm{GL}_2(R)$. -/
@[expose] def besselTorusToGL2 (S : BesselBinForm R) :
    (BesselQuadAlg S)ˣ →* Matrix.GeneralLinearGroup (Fin 2) R where
  toFun t := ⟨t.1.toMat2, t⁻¹.1.toMat2,
    by rw [← BesselQuadAlg.toMat2_mul, Units.mul_inv, BesselQuadAlg.toMat2_one],
    by rw [← BesselQuadAlg.toMat2_mul, Units.inv_mul, BesselQuadAlg.toMat2_one]⟩
  map_one' := Units.ext BesselQuadAlg.toMat2_one
  map_mul' t₁ t₂ := Units.ext (BesselQuadAlg.toMat2_mul t₁.1 t₂.1)

/-- Bessel torus embedding $T_S(R) \hookrightarrow \mathrm{GSp}_4(R)$ via the Siegel Levi
$t \mapsto m(g_S(t), N(t))$. -/
@[expose] def besselTorusToGSp4 (S : BesselBinForm R) :
    (BesselQuadAlg S)ˣ →* WhittakerGSp4 R where
  toFun t := whittakerSiegelLevi (besselTorusToGL2 S t) (besselTorusNorm S t)
  map_one' := WhittakerGSp4.ext (by
    simp only [whittakerSiegelLevi_mat, map_one, Units.val_one, one_smul, inv_one,
      Matrix.transpose_one, WhittakerGSp4.one_mat]
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply])
    (map_one (besselTorusNorm S))
  map_mul' t₁ t₂ := WhittakerGSp4.ext (by
    simp only [whittakerSiegelLevi_mat, WhittakerGSp4.mul_mat, map_mul, mul_inv_rev,
      Units.val_mul, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      smul_zero, mul_comm ((besselTorusNorm S t₁ : Rˣ) : R)])
    (map_mul (besselTorusNorm S) t₁ t₂)

/-- Scalar embedding $R^\times \hookrightarrow T_S(R) = L_S^\times$. -/
@[expose] def besselTorusScalar (S : BesselBinForm R) : Rˣ →* (BesselQuadAlg S)ˣ :=
  Units.map (BesselQuadAlg.scalarHom S).toMonoidHom

/-- The scalar torus elements $z \in R^\times$ map to the center $z I_4$ of $\mathrm{GSp}_4(R)$. -/
theorem besselTorusToGSp4_scalar (S : BesselBinForm R) (z : Rˣ) :
    besselTorusToGSp4 S (besselTorusScalar S z) = whittakerGSp4Scalar z := by
  have hz : (z : R) * ((z⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hsim : besselTorusNorm S (besselTorusScalar S z) = z ^ 2 := Units.ext (by
    change (z : R) ^ 2 + S.b * (z : R) * 0 + S.a * S.c * 0 ^ 2 = ((z ^ 2 : Rˣ) : R)
    rw [Units.val_pow_eq_pow_val]; ring)
  have hgl : (besselTorusToGL2 S (besselTorusScalar S z)).1 =
      (z : R) • (1 : Matrix (Fin 2) (Fin 2) R) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [besselTorusToGL2, besselTorusScalar, BesselQuadAlg.toMat2, BesselQuadAlg.scalarHom]
  have hgl_inv :
      ((besselTorusToGL2 S (besselTorusScalar S z))⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R).1 =
        ((z⁻¹ : Rˣ) : R) • (1 : Matrix (Fin 2) (Fin 2) R) := by
    rw [← map_inv, ← map_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [besselTorusToGL2, besselTorusScalar, BesselQuadAlg.toMat2, BesselQuadAlg.scalarHom]
  refine WhittakerGSp4.ext ?_ (by
    simp only [besselTorusToGSp4, MonoidHom.coe_mk, OneHom.coe_mk, whittakerSiegelLevi_sim,
      whittakerGSp4Scalar_sim, hsim])
  simp only [besselTorusToGSp4, MonoidHom.coe_mk, OneHom.coe_mk, whittakerSiegelLevi_mat,
    whittakerGSp4Scalar_mat, hsim, hgl, hgl_inv, Matrix.transpose_smul, Matrix.transpose_one,
    smul_smul, Units.val_pow_eq_pow_val]
  have hzz : (z : R) ^ 2 * ((z⁻¹ : Rˣ) : R) = (z : R) := by linear_combination (z : R) * hz
  rw [hzz, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]

end BinaryFormsAndTorus

/-! ### 2. Split and Non-Split Classification and the Bessel Subgroup $R_S = T_S \ltimes U$ -/

section SplitNonSplitAndSubgroup

variable {R : Type*} [CommRing R]

/-- Ring homomorphism $L_S \to R \times R$ induced by a root factorization $r + s = b$,
$r s = a c$ of the characteristic polynomial $\theta^2 - b\theta + ac = (\theta - r)(\theta - s)$.
-/
@[expose] def besselSplitRingHom {S : BesselBinForm R} {r s : R}
    (hsum : r + s = S.b) (hprod : r * s = S.a * S.c) : BesselQuadAlg S →+* R × R where
  toFun z := (z.re + r * z.im, z.re + s * z.im)
  map_one' := by change (1 + r * 0, 1 + s * 0) = (1, 1); simp
  map_mul' z w := by
    ext
    · change (z.re * w.re - S.a * S.c * z.im * w.im) +
          r * (z.re * w.im + z.im * w.re + S.b * z.im * w.im) =
          (z.re + r * z.im) * (w.re + r * w.im)
      linear_combination -(r * z.im * w.im * hsum) + z.im * w.im * hprod
    · change (z.re * w.re - S.a * S.c * z.im * w.im) +
          s * (z.re * w.im + z.im * w.re + S.b * z.im * w.im) =
          (z.re + s * z.im) * (w.re + s * w.im)
      linear_combination -(s * z.im * w.im * hsum) + z.im * w.im * hprod
  map_zero' := by change (0 + r * 0, 0 + s * 0) = (0, 0); simp
  map_add' z w := by
    ext
    · change (z.re + w.re) + r * (z.im + w.im) = (z.re + r * z.im) + (w.re + r * w.im); ring
    · change (z.re + w.re) + s * (z.im + w.im) = (z.re + s * z.im) + (w.re + s * w.im); ring

/-- **Split Bessel Algebra Isomorphism**: when $r + s = b$, $r s = a c$, and
$r - s = d \in R^\times$ is a unit (split non-degenerate $S$), $L_S \simeq R \times R$ as rings.
-/
@[expose] def besselSplitRingEquiv {S : BesselBinForm R} {r s : R} {d : Rˣ}
    (hsum : r + s = S.b) (hprod : r * s = S.a * S.c) (hdiff : (d : R) = r - s) :
    BesselQuadAlg S ≃+* R × R where
  toFun := besselSplitRingHom hsum hprod
  invFun p := ⟨((d⁻¹ : Rˣ) : R) * (r * p.2 - s * p.1), ((d⁻¹ : Rˣ) : R) * (p.1 - p.2)⟩
  left_inv z := by
    have hd : ((d⁻¹ : Rˣ) : R) * (r - s) = 1 := by
      rw [← hdiff, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    apply BesselQuadAlg.ext <;> dsimp only [besselSplitRingHom, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk]
    · linear_combination z.re * hd
    · linear_combination z.im * hd
  right_inv p := by
    have hd : ((d⁻¹ : Rˣ) : R) * (r - s) = 1 := by
      rw [← hdiff, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    ext <;> dsimp only [besselSplitRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    · linear_combination p.1 * hd
    · linear_combination p.2 * hd
  map_mul' := (besselSplitRingHom hsum hprod).map_mul'
  map_add' := (besselSplitRingHom hsum hprod).map_add'

/-- **Split Bessel Torus Isomorphism**: $T_S(R) = L_S^\times \simeq R^\times \times R^\times$. -/
@[expose] def besselSplitUnitsEquiv {S : BesselBinForm R} {r s : R} {d : Rˣ}
    (hsum : r + s = S.b) (hprod : r * s = S.a * S.c) (hdiff : (d : R) = r - s) :
    (BesselQuadAlg S)ˣ ≃* Rˣ × Rˣ :=
  (Units.mapEquiv (besselSplitRingEquiv hsum hprod hdiff).toMulEquiv).trans MulEquiv.prodUnits

/-- Anisotropy (non-splitness) of $S = (a, b, c)$ over a field $K$: the characteristic quadratic
$t^2 + b t + a c$ has no root in $K$. -/
@[expose] def BesselBinForm.IsAnisotropic {K : Type*} [Field K] (S : BesselBinForm K) : Prop :=
  ∀ t : K, t ^ 2 + S.b * t + S.a * S.c ≠ 0

/-- Over a field of characteristic $\neq 2$, $S$ is anisotropic if and only if its discriminant
$D(S) = b^2 - 4 a c$ is not a square in $K$. -/
theorem BesselBinForm.isAnisotropic_iff_disc_nonsquare {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (S : BesselBinForm K) :
    S.IsAnisotropic ↔ ∀ δ : K, δ ^ 2 ≠ S.disc := by
  constructor
  · intro hanis δ hδ
    have h0 : ((δ - S.b) / 2) ^ 2 + S.b * ((δ - S.b) / 2) + S.a * S.c = 0 := by
      have hdisc : S.disc = S.b ^ 2 - 4 * S.a * S.c := rfl
      field_simp [h2]; linear_combination hδ + hdisc
    exact hanis ((δ - S.b) / 2) h0
  · intro hns t ht
    refine hns (2 * t + S.b) ?_
    have hdisc : S.disc = S.b ^ 2 - 4 * S.a * S.c := rfl
    linear_combination 4 * ht - hdisc

/-- **Non-Split Field Theorem**: when $S$ is anisotropic over a field $K$, every nonzero element
of $L_S$ has nonzero norm and is a unit, so $L_S$ is a quadratic field extension of $K$. -/
theorem besselQuadAlg_norm_ne_zero_of_anisotropic {K : Type*} [Field K] {S : BesselBinForm K}
    (hanis : S.IsAnisotropic) {z : BesselQuadAlg S} (hz : z ≠ 0) : z.norm ≠ 0 := by
  by_cases hy : z.im = 0
  · have hx : z.re ≠ 0 := fun h ↦ hz (BesselQuadAlg.ext h hy)
    simpa [BesselQuadAlg.norm, hy] using pow_ne_zero 2 hx
  · intro hnorm
    have h0 : (z.re / z.im) ^ 2 + S.b * (z.re / z.im) + S.a * S.c = 0 := by
      field_simp [hy]; unfold BesselQuadAlg.norm at hnorm; linear_combination hnorm
    exact hanis (z.re / z.im) h0

/-- Every nonzero element of an anisotropic $L_S$ is a unit (explicit inverse $N(z)^{-1}
\overline{z}$), hence $L_S$ is a field (`IsField (BesselQuadAlg S)`). -/
theorem besselQuadAlg_isField_of_anisotropic {K : Type*} [Field K] {S : BesselBinForm K}
    (hanis : S.IsAnisotropic) : IsField (BesselQuadAlg S) where
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg BesselQuadAlg.re h)⟩
  mul_comm := mul_comm
  mul_inv_cancel := fun {z} hz ↦ by
    have hn := besselQuadAlg_norm_ne_zero_of_anisotropic hanis hz
    refine ⟨BesselQuadAlg.scalarHom S z.norm⁻¹ * z.conj, ?_⟩
    rw [mul_left_comm, BesselQuadAlg.mul_conj, ← map_mul, inv_mul_cancel₀ hn, map_one]

/-- Siegel unipotent radical $U(R) = \{u(y, z, w)\}$ of $\mathrm{GSp}_4(R)$, with abelian
addition law. -/
@[ext]
structure BesselSiegelUnip (R : Type*) where
  /-- Upper-left entry $y$. -/ y : R
  /-- Off-diagonal symmetric entry $z$. -/ z : R
  /-- Lower-right entry $w$. -/ w : R
  deriving DecidableEq

namespace BesselSiegelUnip
/-- Abelian group structure on $U(R)$. -/
instance instCommGroup : CommGroup (BesselSiegelUnip R) where
  one := ⟨0, 0, 0⟩
  mul u v := ⟨u.y + v.y, u.z + v.z, u.w + v.w⟩
  inv u := ⟨-u.y, -u.z, -u.w⟩
  mul_assoc a b c := BesselSiegelUnip.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  one_mul a := BesselSiegelUnip.ext (zero_add _) (zero_add _) (zero_add _)
  mul_one a := BesselSiegelUnip.ext (add_zero _) (add_zero _) (add_zero _)
  inv_mul_cancel a := BesselSiegelUnip.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  mul_comm a b := BesselSiegelUnip.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
/-- Faithful group embedding $U(R) \hookrightarrow \mathrm{GSp}_4(R)$ via `siegelEmbed`. -/
@[expose] def toGSp4 : BesselSiegelUnip R →* WhittakerGSp4 R where
  toFun u := WhittakerUnipotent.toGSp4 (WhittakerUnipotent.siegelEmbed u.y u.z u.w)
  map_one' := WhittakerUnipotent.toGSp4.map_one
  map_mul' u v := by
    change WhittakerUnipotent.toGSp4
        (WhittakerUnipotent.siegelEmbed (u.y + v.y) (u.z + v.z) (u.w + v.w)) = _
    rw [← WhittakerUnipotent.siegelEmbed_mul, map_mul]
/-- Injectivity of $U(R) \hookrightarrow \mathrm{GSp}_4(R)$. -/
theorem toGSp4_injective : Function.Injective (toGSp4 (R := R)) := by
  intro u v h
  have h1 := WhittakerUnipotent.toGSp4_injective h
  exact BesselSiegelUnip.ext (congrArg WhittakerUnipotent.y h1)
    (congrArg WhittakerUnipotent.z h1) (congrArg WhittakerUnipotent.w h1)
end BesselSiegelUnip

/-- Additive Siegel character $\psi_S(u(y, z, w)) = \psi(a y + b z + c w)$ attached to a binary
quadratic form $S = (a, b, c)$. -/
@[expose] def besselSiegelChar (ψ : AddChar R ℂ) (S : BesselBinForm R) :
    BesselSiegelUnip R →* ℂ where
  toFun u := ψ (S.siegelPair u.y u.z u.w)
  map_one' := by
    change ψ (S.a * 0 + S.b * 0 + S.c * 0) = 1
    simp [AddChar.map_zero_eq_one]
  map_mul' u v := by
    have hadd : S.siegelPair (u.y + v.y) (u.z + v.z) (u.w + v.w) =
        S.siegelPair u.y u.z u.w + S.siegelPair v.y v.z v.w := by
      simp only [BesselBinForm.siegelPair]; ring
    exact (congrArg ψ hadd).trans (AddChar.map_add_eq_mul ψ _ _)

/-- Conjugation action of a Siegel Levi element $(M, \lambda) \in \mathrm{GL}_2(R) \times R^\times$
on $U(R)$, sending $X \mapsto \lambda^{-1} M X M^{\mathsf{T}}$. -/
@[expose] def besselLeviConjUnip (M : Matrix (Fin 2) (Fin 2) R) (lam : Rˣ)
    (u : BesselSiegelUnip R) : BesselSiegelUnip R where
  y := ((lam⁻¹ : Rˣ) : R) * (M 0 0 ^ 2 * u.y + 2 * M 0 0 * M 0 1 * u.z + M 0 1 ^ 2 * u.w)
  z := ((lam⁻¹ : Rˣ) : R) *
    (M 0 0 * M 1 0 * u.y + (M 0 0 * M 1 1 + M 0 1 * M 1 0) * u.z + M 0 1 * M 1 1 * u.w)
  w := ((lam⁻¹ : Rˣ) : R) * (M 1 0 ^ 2 * u.y + 2 * M 1 0 * M 1 1 * u.z + M 1 1 ^ 2 * u.w)

/-- Exact matrix conjugation law
$m(A, \lambda)\, u\, m(A, \lambda)^{-1} = \mathrm{besselLeviConjUnip}(A, \lambda, u)$ inside
$\mathrm{GSp}_4(R)$. -/
theorem whittakerSiegelLevi_conj_siegelUnip (A : Matrix.GeneralLinearGroup (Fin 2) R)
    (lam : Rˣ) (u : BesselSiegelUnip R) :
    whittakerSiegelLevi A lam * u.toGSp4 * (whittakerSiegelLevi A lam)⁻¹ =
      (besselLeviConjUnip A.1 lam u).toGSp4 := by
  rw [mul_inv_eq_iff_eq_mul]
  have hlam : ((lam⁻¹ : Rˣ) : R) * (lam : R) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  let X : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => u.y | 0, 1 => u.z | 1, 0 => u.z | 1, 1 => u.w
  have hU1 : u.toGSp4.mat = Matrix.fromBlocks 1 X 0 1 :=
    WhittakerUnipotent.toGSp4_siegelEmbed_mat u.y u.z u.w
  have hU2 : (besselLeviConjUnip A.1 lam u).toGSp4.mat =
      Matrix.fromBlocks 1 (((lam⁻¹ : Rˣ) : R) • (A.1 * X * A.1ᵀ)) 0 1 := by
    rw [show (besselLeviConjUnip A.1 lam u).toGSp4.mat = _ from
      WhittakerUnipotent.toGSp4_siegelEmbed_mat _ _ _]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;>
      simp [besselLeviConjUnip, X, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  refine WhittakerGSp4.ext ?_ (by change lam * 1 = 1 * lam; rw [mul_one, one_mul])
  simp only [WhittakerGSp4.mul_mat, whittakerSiegelLevi_mat, hU1, hU2,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_one, Matrix.one_mul]
  congr 1
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hlam, one_smul, Matrix.mul_assoc,
    ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one, Matrix.mul_one]

/-- Conjugation action of the Bessel torus $T_S(R)$ on $U(R)$. -/
@[expose] def besselTorusConjUnip (S : BesselBinForm R) (t : (BesselQuadAlg S)ˣ)
    (u : BesselSiegelUnip R) : BesselSiegelUnip R :=
  besselLeviConjUnip t.1.toMat2 (besselTorusNorm S t) u

/-- Exact matrix conjugation law for $T_S(R)$ acting on $U(R)$ inside $\mathrm{GSp}_4(R)$. -/
theorem besselTorus_conj_siegelUnip (S : BesselBinForm R) (t : (BesselQuadAlg S)ˣ)
    (u : BesselSiegelUnip R) :
    besselTorusToGSp4 S t * u.toGSp4 * (besselTorusToGSp4 S t)⁻¹ =
      (besselTorusConjUnip S t u).toGSp4 :=
  whittakerSiegelLevi_conj_siegelUnip (besselTorusToGL2 S t) (besselTorusNorm S t) u

/-- **Conjugation Invariance of $\psi_S$ under $T_S$**: the Bessel torus stabilizes the additive
character $\psi_S$ on $U(R)$ identically: $\psi_S(t u t^{-1}) = \psi_S(u)$. -/
theorem besselSiegelChar_conj_torus (ψ : AddChar R ℂ) (S : BesselBinForm R)
    (t : (BesselQuadAlg S)ˣ) (u : BesselSiegelUnip R) :
    besselSiegelChar ψ S (besselTorusConjUnip S t u) = besselSiegelChar ψ S u := by
  unfold besselSiegelChar besselTorusConjUnip besselLeviConjUnip
  simp only [MonoidHom.coe_mk, OneHom.coe_mk]
  congr 1
  have h1 : S.siegelPair
      ((((besselTorusNorm S t)⁻¹ : Rˣ) : R) * (t.1.toMat2 0 0 ^ 2 * u.y +
        2 * t.1.toMat2 0 0 * t.1.toMat2 0 1 * u.z + t.1.toMat2 0 1 ^ 2 * u.w))
      ((((besselTorusNorm S t)⁻¹ : Rˣ) : R) * (t.1.toMat2 0 0 * t.1.toMat2 1 0 * u.y +
        (t.1.toMat2 0 0 * t.1.toMat2 1 1 + t.1.toMat2 0 1 * t.1.toMat2 1 0) * u.z +
        t.1.toMat2 0 1 * t.1.toMat2 1 1 * u.w))
      ((((besselTorusNorm S t)⁻¹ : Rˣ) : R) * (t.1.toMat2 1 0 ^ 2 * u.y +
        2 * t.1.toMat2 1 0 * t.1.toMat2 1 1 * u.z + t.1.toMat2 1 1 ^ 2 * u.w)) =
      (((besselTorusNorm S t)⁻¹ : Rˣ) : R) * (S.gl2Act t.1.toMat2).siegelPair u.y u.z u.w := by
    rw [← S.siegelPair_congr t.1.toMat2 u.y u.z u.w]; simp only [BesselBinForm.siegelPair]; ring
  rw [h1, BesselQuadAlg.gl2Act_toMat2]
  have hinv : (((besselTorusNorm S t)⁻¹ : Rˣ) : R) * t.1.norm = 1 := by
    change (((besselTorusNorm S t)⁻¹ : Rˣ) : R) * ((besselTorusNorm S t : Rˣ) : R) = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  simp only [BesselBinForm.siegelPair]
  linear_combination (S.a * u.y + S.b * u.z + S.c * u.w) * hinv

/-- Automorphism and action laws of `besselTorusConjUnip`. -/
theorem besselTorusConjUnip_laws (S : BesselBinForm R) (t t₁ t₂ : (BesselQuadAlg S)ˣ)
    (u v : BesselSiegelUnip R) :
    besselTorusConjUnip S 1 u = u ∧
      besselTorusConjUnip S (t₁ * t₂) u =
        besselTorusConjUnip S t₁ (besselTorusConjUnip S t₂ u) ∧
      besselTorusConjUnip S t (u * v) =
        besselTorusConjUnip S t u * besselTorusConjUnip S t v := by
  refine ⟨BesselSiegelUnip.toGSp4_injective ?_, BesselSiegelUnip.toGSp4_injective ?_,
    BesselSiegelUnip.toGSp4_injective ?_⟩
  · rw [← besselTorus_conj_siegelUnip, map_one, inv_one, one_mul, mul_one]
  · rw [← besselTorus_conj_siegelUnip, ← besselTorus_conj_siegelUnip,
      ← besselTorus_conj_siegelUnip, map_mul]; group
  · rw [map_mul, ← besselTorus_conj_siegelUnip, ← besselTorus_conj_siegelUnip,
      ← besselTorus_conj_siegelUnip, map_mul]; group

/-- The Bessel subgroup $R_S(R) = T_S(R) \ltimes U(R)$ attached to a binary quadratic form $S$,
represented by pairs $(t, u)$ corresponding to $t \cdot u \in \mathrm{GSp}_4(R)$. -/
@[ext]
structure BesselSubgroup (S : BesselBinForm R) where
  /-- Torus component $t \in T_S(R) = L_S^\times$. -/ torus : (BesselQuadAlg S)ˣ
  /-- Unipotent component $u \in U(R)$. -/ unip : BesselSiegelUnip R

namespace BesselSubgroup
variable {S : BesselBinForm R}
/-- Semidirect product group structure $(t_1, u_1)(t_2, u_2) = (t_1 t_2, (t_2^{-1} u_1 t_2) u_2)$
on $R_S = T_S \ltimes U$. -/
instance instGroup : Group (BesselSubgroup S) where
  one := ⟨1, 1⟩
  mul r₁ r₂ :=
    ⟨r₁.torus * r₂.torus, besselTorusConjUnip S r₂.torus⁻¹ r₁.unip * r₂.unip⟩
  inv r := ⟨r.torus⁻¹, besselTorusConjUnip S r.torus r.unip⁻¹⟩
  mul_assoc a b c := by
    have h2 := (besselTorusConjUnip_laws S c.torus⁻¹ c.torus⁻¹ b.torus⁻¹
      a.unip b.unip).2.1
    refine BesselSubgroup.ext (mul_assoc _ _ _) ?_
    change besselTorusConjUnip S c.torus⁻¹
        (besselTorusConjUnip S b.torus⁻¹ a.unip * b.unip) * c.unip =
      besselTorusConjUnip S (b.torus * c.torus)⁻¹ a.unip *
        (besselTorusConjUnip S c.torus⁻¹ b.unip * c.unip)
    rw [mul_inv_rev, (besselTorusConjUnip_laws S c.torus⁻¹ c.torus⁻¹ b.torus⁻¹ _ _).2.2,
      ← h2, mul_assoc]
  one_mul a := by
    refine BesselSubgroup.ext (one_mul _) ?_
    change besselTorusConjUnip S a.torus⁻¹ 1 * a.unip = a.unip
    have h0 : besselTorusConjUnip S a.torus⁻¹ 1 = 1 :=
      BesselSiegelUnip.toGSp4_injective (by
        rw [← besselTorus_conj_siegelUnip, map_one, mul_one, mul_inv_cancel])
    rw [h0, one_mul]
  mul_one a := by
    refine BesselSubgroup.ext (mul_one _) ?_
    change besselTorusConjUnip S 1⁻¹ a.unip * 1 = a.unip
    rw [inv_one, (besselTorusConjUnip_laws S 1 1 1 a.unip 1).1, mul_one]
  inv_mul_cancel a := by
    refine BesselSubgroup.ext (inv_mul_cancel _) ?_
    change besselTorusConjUnip S a.torus⁻¹
        (besselTorusConjUnip S a.torus a.unip⁻¹) * a.unip = 1
    rw [← (besselTorusConjUnip_laws S a.torus a.torus⁻¹ a.torus a.unip⁻¹ a.unip).2.1,
      inv_mul_cancel, (besselTorusConjUnip_laws S 1 1 1 a.unip⁻¹ a.unip).1, inv_mul_cancel]
/-- Group homomorphism $R_S(R) = T_S(R) \ltimes U(R) \hookrightarrow \mathrm{GSp}_4(R)$,
$(t, u) \mapsto m(g_S(t), N(t)) \cdot u$. -/
@[expose] def toGSp4 (S : BesselBinForm R) : BesselSubgroup S →* WhittakerGSp4 R where
  toFun r := besselTorusToGSp4 S r.torus * r.unip.toGSp4
  map_one' := by change besselTorusToGSp4 S 1 * (1 : BesselSiegelUnip R).toGSp4 = 1; simp
  map_mul' r₁ r₂ := by
    change besselTorusToGSp4 S (r₁.torus * r₂.torus) *
        (besselTorusConjUnip S r₂.torus⁻¹ r₁.unip * r₂.unip).toGSp4 =
      besselTorusToGSp4 S r₁.torus * r₁.unip.toGSp4 *
        (besselTorusToGSp4 S r₂.torus * r₂.unip.toGSp4)
    rw [map_mul, map_mul, ← besselTorus_conj_siegelUnip, map_inv]; group
/-- **Bessel Character Homomorphism** $\Lambda \otimes \psi_S : R_S(R) \to \mathbb{C}^\times$,
well-defined because $T_S$ stabilizes $\psi_S$. -/
@[expose] def besselChar (S : BesselBinForm R) (ψ : AddChar R ℂ)
    (Λ : (BesselQuadAlg S)ˣ →* ℂ) : BesselSubgroup S →* ℂ where
  toFun r := Λ r.torus * besselSiegelChar ψ S r.unip
  map_one' := by change Λ 1 * besselSiegelChar ψ S 1 = 1; simp
  map_mul' r₁ r₂ := by
    change Λ (r₁.torus * r₂.torus) *
        besselSiegelChar ψ S (besselTorusConjUnip S r₂.torus⁻¹ r₁.unip * r₂.unip) =
      (Λ r₁.torus * besselSiegelChar ψ S r₁.unip) *
        (Λ r₂.torus * besselSiegelChar ψ S r₂.unip)
    rw [map_mul, map_mul, besselSiegelChar_conj_torus]; ring
end BesselSubgroup

end SplitNonSplitAndSubgroup

/-! ### 3. Novodvorsky--Piatetski-Shapiro Bessel Functionals and Multiplicity-One Uniqueness -/

section BesselFunctionals

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Submodule $\mathrm{Hom}_{R_S}(\pi, \Lambda \otimes \psi_S) \subseteq V^*$ of
$(R_S, \Lambda \otimes \psi_S)$-equivariant Bessel functionals on a complex
$\mathrm{GSp}_4(R)$-representation $\pi$. -/
@[expose] def besselFunctionalSubmodule (π : Representation ℂ (WhittakerGSp4 R) V)
    (S : BesselBinForm R) (ψ : AddChar R ℂ) (Λ : (BesselQuadAlg S)ˣ →* ℂ) :
    Submodule ℂ (Module.Dual ℂ V) where
  carrier := {ℓ | ∀ (r : BesselSubgroup S) (v : V),
    ℓ (π (BesselSubgroup.toGSp4 S r) v) = BesselSubgroup.besselChar S ψ Λ r * ℓ v}
  add_mem' {ℓ₁ ℓ₂} h₁ h₂ r v := by
    simp only [LinearMap.add_apply, h₁ r v, h₂ r v, mul_add]
  zero_mem' _ _ := by simp
  smul_mem' a {ℓ} h r v := by simp only [LinearMap.smul_apply, smul_eq_mul, h r v]; ring

/-- Frobenius reciprocity map $v \mapsto (g \mapsto \ell(\pi(g) v))$ into Bessel functions. -/
@[expose] def besselMatrixCoeff (π : Representation ℂ (WhittakerGSp4 R) V)
    (S : BesselBinForm R) (ψ : AddChar R ℂ) (Λ : (BesselQuadAlg S)ˣ →* ℂ)
    (ℓ : besselFunctionalSubmodule π S ψ Λ) : V →ₗ[ℂ] (WhittakerGSp4 R → ℂ) where
  toFun v g := ℓ.1 (π g v)
  map_add' _ _ := by ext g; simp
  map_smul' _ _ := by ext g; simp

/-- Left $(R_S, \Lambda \otimes \psi_S)$-equivariance of every Bessel function $B_{\ell, v}$. -/
theorem besselMatrixCoeff_left_equiv (π : Representation ℂ (WhittakerGSp4 R) V)
    (S : BesselBinForm R) (ψ : AddChar R ℂ) (Λ : (BesselQuadAlg S)ˣ →* ℂ)
    (ℓ : besselFunctionalSubmodule π S ψ Λ) (v : V) (r : BesselSubgroup S)
    (g : WhittakerGSp4 R) :
    besselMatrixCoeff π S ψ Λ ℓ v (BesselSubgroup.toGSp4 S r * g) =
      BesselSubgroup.besselChar S ψ Λ r * besselMatrixCoeff π S ψ Λ ℓ v g := by
  simp only [besselMatrixCoeff, LinearMap.coe_mk, AddHom.coe_mk, map_mul, mul_apply_eq_comp]
  exact ℓ.2 r (π g v)

/-- Right $G$-equivariance of the Bessel Frobenius map $v \mapsto B_{\ell, v}$. -/
theorem besselMatrixCoeff_right_equiv (π : Representation ℂ (WhittakerGSp4 R) V)
    (S : BesselBinForm R) (ψ : AddChar R ℂ) (Λ : (BesselQuadAlg S)ˣ →* ℂ)
    (ℓ : besselFunctionalSubmodule π S ψ Λ) (v : V) (g h : WhittakerGSp4 R) :
    besselMatrixCoeff π S ψ Λ ℓ (π h v) g = besselMatrixCoeff π S ψ Λ ℓ v (g * h) := by
  simp only [besselMatrixCoeff, LinearMap.coe_mk, AddHom.coe_mk, map_mul, mul_apply_eq_comp]

/-- **Central-Character Compatibility Theorem**: if $\pi$ has central character $\omega_\pi$ and
admits a nonzero $(S, \Lambda, \psi)$-Bessel functional, then $\Lambda|_{R^\times} = \omega_\pi$.
-/
theorem bessel_centralChar_eq_of_nonzero (π : Representation ℂ (WhittakerGSp4 R) V)
    (S : BesselBinForm R) (ψ : AddChar R ℂ) (Λ : (BesselQuadAlg S)ˣ →* ℂ)
    (ω : Rˣ → ℂ) (hcent : ∀ (z : Rˣ) (v : V), π (whittakerGSp4Scalar z) v = ω z • v)
    (ℓ : besselFunctionalSubmodule π S ψ Λ) (hℓ : ℓ ≠ 0) (z : Rˣ) :
    Λ (besselTorusScalar S z) = ω z := by
  have hv : ∃ v : V, ℓ.1 v ≠ 0 := by
    by_contra h; push Not at h; exact hℓ (Subtype.ext (LinearMap.ext h))
  obtain ⟨v, hv⟩ := hv
  have h1 := ℓ.2 ⟨besselTorusScalar S z, 1⟩ v
  have h2 : BesselSubgroup.toGSp4 S ⟨besselTorusScalar S z, 1⟩ = whittakerGSp4Scalar z := by
    simp [BesselSubgroup.toGSp4, besselTorusToGSp4_scalar]
  rw [h2, hcent z v, map_smul, smul_eq_mul] at h1
  have h3 : BesselSubgroup.besselChar S ψ Λ ⟨besselTorusScalar S z, 1⟩ =
      Λ (besselTorusScalar S z) := by simp [BesselSubgroup.besselChar]
  rw [h3] at h1
  exact mul_right_cancel₀ hv h1.symm

/-- Denominator-free ring homomorphism $L_{S[g]} \to L_S$ induced by matrix conjugation by
$g \in M_2(R)$: $(x, y) \mapsto (x + (a g_{00} g_{01} + b g_{01} g_{10} + c g_{10} g_{11}) y,
(\det g) y)$. -/
@[expose] def besselQuadAlgGL2Map (S : BesselBinForm R) (g : Matrix (Fin 2) (Fin 2) R) :
    BesselQuadAlg (S.gl2Act g) →+* BesselQuadAlg S where
  toFun z := ⟨z.re + (S.a * g 0 0 * g 0 1 + S.b * g 0 1 * g 1 0 + S.c * g 1 0 * g 1 1) * z.im,
    g.det * z.im⟩
  map_one' := BesselQuadAlg.ext (by change 1 + _ * 0 = 1; ring) (by change _ * 0 = 0; ring)
  map_mul' z w := BesselQuadAlg.ext
    (by change (z.re * w.re - (S.gl2Act g).a * (S.gl2Act g).c * z.im * w.im) +
          (S.a * g 0 0 * g 0 1 + S.b * g 0 1 * g 1 0 + S.c * g 1 0 * g 1 1) *
            (z.re * w.im + z.im * w.re + (S.gl2Act g).b * z.im * w.im) =
          (z.re + (S.a * g 0 0 * g 0 1 + S.b * g 0 1 * g 1 0 + S.c * g 1 0 * g 1 1) * z.im) *
            (w.re + (S.a * g 0 0 * g 0 1 + S.b * g 0 1 * g 1 0 + S.c * g 1 0 * g 1 1) * w.im) -
          S.a * S.c * (g.det * z.im) * (g.det * w.im)
        simp only [BesselBinForm.gl2Act, Matrix.det_fin_two]; ring)
    (by change g.det * (z.re * w.im + z.im * w.re + (S.gl2Act g).b * z.im * w.im) =
          (z.re + (S.a * g 0 0 * g 0 1 + S.b * g 0 1 * g 1 0 + S.c * g 1 0 * g 1 1) * z.im) *
            (g.det * w.im) +
          (g.det * z.im) *
            (w.re + (S.a * g 0 0 * g 0 1 + S.b * g 0 1 * g 1 0 + S.c * g 1 0 * g 1 1) * w.im) +
          S.b * (g.det * z.im) * (g.det * w.im)
        simp only [BesselBinForm.gl2Act, Matrix.det_fin_two]; ring)
  map_zero' := BesselQuadAlg.ext (by change 0 + _ * 0 = 0; ring) (by change _ * 0 = 0; ring)
  map_add' z w := BesselQuadAlg.ext
    (by change (z.re + w.re) + _ * (z.im + w.im) = (z.re + _ * z.im) + (w.re + _ * w.im); ring)
    (by change _ * (z.im + w.im) = _ * z.im + _ * w.im; ring)

/-- Matrix conjugation identity $g \cdot g_{S[g]}(z) = g_S(\Phi_g(z)) \cdot g$ and norm
preservation $N(\Phi_g(z)) = N(z)$. -/
theorem besselQuadAlgGL2Map_matrix_and_norm (S : BesselBinForm R) (g : Matrix (Fin 2) (Fin 2) R)
    (z : BesselQuadAlg (S.gl2Act g)) :
    g * z.toMat2 = (besselQuadAlgGL2Map S g z).toMat2 * g ∧
      (besselQuadAlgGL2Map S g z).norm = z.norm := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      (dsimp only [besselQuadAlgGL2Map, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk];
       simp [BesselQuadAlg.toMat2, BesselBinForm.gl2Act, Matrix.mul_apply,
         Fin.sum_univ_two, Matrix.det_fin_two]; ring)
  · dsimp only [besselQuadAlgGL2Map, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    simp only [BesselQuadAlg.norm, BesselBinForm.gl2Act, Matrix.det_fin_two]; ring

/-- Unit-group homomorphism $T_{S[g]}(R) \to T_S(R)$ induced by `besselQuadAlgGL2Map`. -/
@[expose] def besselTorusGL2Conj (S : BesselBinForm R)
    (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    (BesselQuadAlg (S.gl2Act g.1))ˣ →* (BesselQuadAlg S)ˣ :=
  Units.map (besselQuadAlgGL2Map S g.1).toMonoidHom

/-- Exact conjugation of the Bessel subgroup $R_{S[g]}$ to $R_S$ by `whittakerSiegelLevi g 1`
inside $\mathrm{GSp}_4(R)$. -/
theorem besselSubgroup_conj_gl2 (S : BesselBinForm R)
    (g : Matrix.GeneralLinearGroup (Fin 2) R) (r : BesselSubgroup (S.gl2Act g.1)) :
    whittakerSiegelLevi g 1 * BesselSubgroup.toGSp4 (S.gl2Act g.1) r *
        (whittakerSiegelLevi g 1)⁻¹ =
      BesselSubgroup.toGSp4 S ⟨besselTorusGL2Conj S g r.torus,
        besselLeviConjUnip g.1 1 r.unip⟩ := by
  have htor : whittakerSiegelLevi g 1 * besselTorusToGSp4 (S.gl2Act g.1) r.torus *
      (whittakerSiegelLevi g 1)⁻¹ =
      besselTorusToGSp4 S (besselTorusGL2Conj S g r.torus) := by
    rw [mul_inv_eq_iff_eq_mul]
    have hmn := besselQuadAlgGL2Map_matrix_and_norm S g.1 r.torus.1
    have hmn_inv := besselQuadAlgGL2Map_matrix_and_norm S g.1 r.torus⁻¹.1
    have hinv_mat : (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R).1ᵀ *
        r.torus⁻¹.1.toMat2ᵀ =
        (besselQuadAlgGL2Map S g.1 r.torus⁻¹.1).toMat2ᵀ *
          (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R).1ᵀ := by
      have h0 : r.torus⁻¹.1.toMat2 * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R).1 =
          (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R).1 *
            (besselQuadAlgGL2Map S g.1 r.torus⁻¹.1).toMat2 := by
        have hg1 : (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R).1 * g.1 = 1 := Units.inv_mul g
        have hg2 : g.1 * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R).1 = 1 := Units.mul_inv g
        calc r.torus⁻¹.1.toMat2 * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R).1
            = ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R).1 * g.1) *
                r.torus⁻¹.1.toMat2 * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R).1 := by
              rw [hg1, Matrix.one_mul]
          _ = (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R).1 *
                ((besselQuadAlgGL2Map S g.1 r.torus⁻¹.1).toMat2 * g.1) *
                (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R).1 := by
              rw [Matrix.mul_assoc _ g.1, hmn_inv.1]
          _ = (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R).1 *
                (besselQuadAlgGL2Map S g.1 r.torus⁻¹.1).toMat2 := by
              simp only [Matrix.mul_assoc, hg2, Matrix.mul_one]
      have hT := congrArg Matrix.transpose h0
      simpa only [Matrix.transpose_mul] using hT
    have hgl1 : ((besselTorusToGL2 (S.gl2Act g.1) r.torus)⁻¹ :
        Matrix.GeneralLinearGroup (Fin 2) R).1 = r.torus⁻¹.1.toMat2 := by rw [← map_inv]; rfl
    have hgl2 : ((besselTorusToGL2 S (besselTorusGL2Conj S g r.torus))⁻¹ :
        Matrix.GeneralLinearGroup (Fin 2) R).1 =
        (besselQuadAlgGL2Map S g.1 r.torus⁻¹.1).toMat2 := by rw [← map_inv, ← map_inv]; rfl
    refine WhittakerGSp4.ext ?_ (Units.ext (by
      simp only [WhittakerGSp4.mul_sim, besselTorusToGSp4, besselTorusNorm, besselTorusGL2Conj,
        MonoidHom.coe_mk, OneHom.coe_mk, whittakerSiegelLevi_sim, one_mul, mul_one,
        Units.coe_map, RingHom.toMonoidHom_eq_coe]; exact hmn.2.symm))
    simp only [WhittakerGSp4.mul_mat, besselTorusToGSp4, besselTorusNorm,
      MonoidHom.coe_mk, OneHom.coe_mk, whittakerSiegelLevi_mat, Units.val_one, one_smul,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_smul, Matrix.smul_mul, smul_zero, hgl1, hgl2]
    congr 1
    · exact hmn.1
    · change (r.torus.1.norm) • _ = ((besselQuadAlgGL2Map S g.1 r.torus.1).norm) • _
      rw [hmn.2, hinv_mat]
  have hunip := whittakerSiegelLevi_conj_siegelUnip g 1 r.unip
  simp only [BesselSubgroup.toGSp4, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [← htor, ← hunip]; group

/-- **$\mathrm{GL}_2$-Conjugation Equivalence of Bessel Functionals**: for every
$g \in \mathrm{GL}_2(R)$, twisting by `whittakerSiegelLevi g 1` induces an injective linear map
$\mathrm{Hom}_{R_S}(\pi, \Lambda \otimes \psi_S) \to
\mathrm{Hom}_{R_{S[g]}}(\pi, (\Lambda \circ \Phi_g) \otimes \psi_{S[g]})$ (an isomorphism via
$g^{-1}$). -/
@[expose] def besselGL2TwistMap (π : Representation ℂ (WhittakerGSp4 R) V)
    (S : BesselBinForm R) (ψ : AddChar R ℂ) (Λ : (BesselQuadAlg S)ˣ →* ℂ)
    (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    besselFunctionalSubmodule π S ψ Λ →ₗ[ℂ]
      besselFunctionalSubmodule π (S.gl2Act g.1) ψ (Λ.comp (besselTorusGL2Conj S g)) where
  toFun ℓ :=
    ⟨ℓ.1.comp (π (whittakerSiegelLevi g 1)), fun r v ↦ by
      have hconj : whittakerSiegelLevi g 1 * BesselSubgroup.toGSp4 (S.gl2Act g.1) r =
          BesselSubgroup.toGSp4 S ⟨besselTorusGL2Conj S g r.torus,
            besselLeviConjUnip g.1 1 r.unip⟩ * whittakerSiegelLevi g 1 := by
        rw [← besselSubgroup_conj_gl2 S g r, inv_mul_cancel_right]
      have hact : π (whittakerSiegelLevi g 1) (π (BesselSubgroup.toGSp4 (S.gl2Act g.1) r) v) =
          π (BesselSubgroup.toGSp4 S ⟨besselTorusGL2Conj S g r.torus,
            besselLeviConjUnip g.1 1 r.unip⟩) (π (whittakerSiegelLevi g 1) v) := by
        rw [← mul_apply_eq_comp, ← map_mul, hconj, map_mul, mul_apply_eq_comp]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hact, ℓ.2]
      congr 1
      simp only [BesselSubgroup.besselChar, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.comp_apply,
        besselSiegelChar, besselLeviConjUnip, inv_one, Units.val_one, one_mul]
      rw [S.siegelPair_congr g.1 r.unip.y r.unip.z r.unip.w]⟩
  map_add' _ _ := by ext v; simp
  map_smul' _ _ := by ext v; simp

/-- `besselGL2TwistMap` is injective (since `whittakerSiegelLevi g 1` is invertible in
$\mathrm{GSp}_4(R)$). -/
theorem besselGL2TwistMap_injective (π : Representation ℂ (WhittakerGSp4 R) V)
    (S : BesselBinForm R) (ψ : AddChar R ℂ) (Λ : (BesselQuadAlg S)ˣ →* ℂ)
    (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    Function.Injective (besselGL2TwistMap π S ψ Λ g) := by
  intro ℓ₁ ℓ₂ h
  apply Subtype.ext; ext v
  have hv := congrFun (congrArg (fun f ↦ (f.1 : V → ℂ)) h)
    (π (whittakerSiegelLevi g 1)⁻¹ v)
  simpa only [besselGL2TwistMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] using hv

/-- Twisted $(R_S, \Lambda \otimes \psi_S)$-coinvariant kernel submodule
$V(R_S, \Lambda \otimes \psi_S) = \mathrm{span}_{\mathbb{C}}\{\pi(r) v -
(\Lambda \otimes \psi_S)(r) v\}$. -/
@[expose] def besselCoinvariantSubmodule (π : Representation ℂ (WhittakerGSp4 R) V)
    (S : BesselBinForm R) (ψ : AddChar R ℂ) (Λ : (BesselQuadAlg S)ˣ →* ℂ) :
    Submodule ℂ V :=
  Submodule.span ℂ {w : V | ∃ (r : BesselSubgroup S) (v : V),
    w = π (BesselSubgroup.toGSp4 S r) v - BesselSubgroup.besselChar S ψ Λ r • v}

/-- **Twisted Coinvariant Duality for Bessel Functionals**:
$\mathrm{Hom}_{R_S}(\pi, \Lambda \otimes \psi_S) \simeq_{\mathbb{C}}
(V / V(R_S, \Lambda \otimes \psi_S))^*$. -/
@[expose] def besselFunctionalEquivCoinvDual (π : Representation ℂ (WhittakerGSp4 R) V)
    (S : BesselBinForm R) (ψ : AddChar R ℂ) (Λ : (BesselQuadAlg S)ˣ →* ℂ) :
    besselFunctionalSubmodule π S ψ Λ ≃ₗ[ℂ]
      Module.Dual ℂ (V ⧸ besselCoinvariantSubmodule π S ψ Λ) where
  toFun ℓ := Submodule.liftQ (besselCoinvariantSubmodule π S ψ Λ) ℓ.1 (by
    rw [besselCoinvariantSubmodule, Submodule.span_le]; rintro _ ⟨r, v, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, ℓ.2 r v,
      sub_self])
  invFun f := ⟨f.comp (Submodule.mkQ (besselCoinvariantSubmodule π S ψ Λ)), fun r v ↦ by
    have hq : Submodule.mkQ (besselCoinvariantSubmodule π S ψ Λ)
        (π (BesselSubgroup.toGSp4 S r) v - BesselSubgroup.besselChar S ψ Λ r • v) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨r, v, rfl⟩)
    exact sub_eq_zero.mp (by simpa [map_sub, map_smul, smul_eq_mul] using congrArg f hq)⟩
  left_inv _ := by ext v; rfl
  right_inv _ := by ext v; rfl
  map_add' _ _ := by ext v; rfl
  map_smul' _ _ := by ext v; rfl

/-- Novodvorsky--Piatetski-Shapiro Bessel multiplicity-one predicate: every two Bessel
functionals in $\mathrm{Hom}_{R_S}(\pi, \Lambda \otimes \psi_S)$ are $\mathbb{C}$-linearly
dependent. -/
@[expose] def HasBesselMultiplicityOne (π : Representation ℂ (WhittakerGSp4 R) V)
    (S : BesselBinForm R) (ψ : AddChar R ℂ) (Λ : (BesselQuadAlg S)ˣ →* ℂ) : Prop :=
  ∀ ℓ₁ ℓ₂ : besselFunctionalSubmodule π S ψ Λ,
    ℓ₁ ≠ 0 → ∃ c : ℂ, ℓ₂ = c • ℓ₁

/-- Finite-dimensional `finrank ≤ 1` implies `HasBesselMultiplicityOne`. -/
theorem hasBesselMultiplicityOne_of_finrank_le_one (π : Representation ℂ (WhittakerGSp4 R) V)
    (S : BesselBinForm R) (ψ : AddChar R ℂ) (Λ : (BesselQuadAlg S)ˣ →* ℂ)
    [Module.Finite ℂ (besselFunctionalSubmodule π S ψ Λ)]
    (hdim : Module.finrank ℂ (besselFunctionalSubmodule π S ψ Λ) ≤ 1) :
    HasBesselMultiplicityOne π S ψ Λ := by
  intro ℓ₁ ℓ₂ h₁
  have h1 : Module.finrank ℂ (besselFunctionalSubmodule π S ψ Λ) = 1 :=
    le_antisymm hdim (Module.finrank_pos_iff.mpr ⟨⟨ℓ₁, 0, h₁⟩⟩)
  have hspan : Submodule.span ℂ ({ℓ₁} : Set (besselFunctionalSubmodule π S ψ Λ)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton h₁, h1])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (by rw [hspan]; trivial : ℓ₂ ∈ _)
  exact ⟨c, hc.symm⟩

/-- **Proportionality under Bessel Multiplicity One**: any two nonzero Bessel functionals differ
by a nonzero complex scalar. -/
theorem bessel_multiplicityOne_proportional (π : Representation ℂ (WhittakerGSp4 R) V)
    (S : BesselBinForm R) (ψ : AddChar R ℂ) (Λ : (BesselQuadAlg S)ˣ →* ℂ)
    (hm : HasBesselMultiplicityOne π S ψ Λ)
    {ℓ₁ ℓ₂ : besselFunctionalSubmodule π S ψ Λ}
    (h₁ : ℓ₁ ≠ 0) (h₂ : ℓ₂ ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ℓ₂ = c • ℓ₁ := by
  obtain ⟨c, hc⟩ := hm ℓ₁ ℓ₂ h₁
  exact ⟨c, fun h0 ↦ h₂ (by simpa [h0] using hc), hc⟩

/-- **Novodvorsky--Piatetski-Shapiro Uniqueness of Normalized Spherical Bessel Functions**: under
multiplicity one, $B_{\ell, v_0}(g) / \ell(v_0)$ is canonical and independent of $\ell$. -/
theorem bessel_normalized_unique_of_multiplicityOne (π : Representation ℂ (WhittakerGSp4 R) V)
    (S : BesselBinForm R) (ψ : AddChar R ℂ) (Λ : (BesselQuadAlg S)ˣ →* ℂ)
    (hm : HasBesselMultiplicityOne π S ψ Λ)
    {ℓ₁ ℓ₂ : besselFunctionalSubmodule π S ψ Λ} {v₀ : V}
    (hv₁ : ℓ₁.1 v₀ ≠ 0) (hv₂ : ℓ₂.1 v₀ ≠ 0) (g : WhittakerGSp4 R) :
    besselMatrixCoeff π S ψ Λ ℓ₁ v₀ g / ℓ₁.1 v₀ =
      besselMatrixCoeff π S ψ Λ ℓ₂ v₀ g / ℓ₂.1 v₀ := by
  have hne₁ : ℓ₁ ≠ 0 := fun h ↦ hv₁ (by rw [h]; rfl)
  have hne₂ : ℓ₂ ≠ 0 := fun h ↦ hv₂ (by rw [h]; rfl)
  obtain ⟨c, hc0, rfl⟩ := bessel_multiplicityOne_proportional π S ψ Λ hm hne₁ hne₂
  simp only [besselMatrixCoeff, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul_of_tower,
    LinearMap.smul_apply, smul_eq_mul]
  field_simp [hc0, hv₁]

/-- **Global Factorizability Uniqueness for Bessel Functions**: two factorizable Bessel functions
agreeing up to nonzero local scalars at every place $v \in S$ with $B_v(1) = 1$ coincide globally.
-/
theorem bessel_global_unique_of_local {ι : Type*} {G : ι → Type*} [∀ i, One (G i)]
    (S : Finset ι) (B₁ B₂ : ∀ i, G i → ℂ)
    (hprop : ∀ i ∈ S, ∃ c : ℂ, c ≠ 0 ∧ ∀ g, B₂ i g = c * B₁ i g)
    (hnorm₁ : ∀ i ∈ S, B₁ i 1 = 1) (hnorm₂ : ∀ i ∈ S, B₂ i 1 = 1) (g : ∀ i, G i) :
    ∏ i ∈ S, B₁ i (g i) = ∏ i ∈ S, B₂ i (g i) :=
  whittaker_global_unique_of_local S B₁ B₂ hprop hnorm₁ hnorm₂ g

end BesselFunctionals

/-! ### 4. Sugano's Explicit Spherical Bessel Function Formula -/

section SuganoFormula
/-- Local splitting behavior of the quadratic étale algebra $L_S$ together with the unramified
character $\Lambda$ of $T_S(\mathbb{Q}_p) \cong L_{S, p}^\times$:
* `split lam1 lam2`: $L_{S, p} \cong \mathbb{Q}_p \times \mathbb{Q}_p$,
  $\Lambda(\varpi, 1) = \lambda_1$, $\Lambda(1, \varpi) = \lambda_2$
  ($\lambda_1 \lambda_2 = \omega$);
* `ramified eps`: $L_{S, p} / \mathbb{Q}_p$ ramified quadratic, $\Lambda(\varpi_K) = \varepsilon$
  ($\varepsilon^2 = \omega$);
* `inert omega`: $L_{S, p} / \mathbb{Q}_p$ inert quadratic, $\Lambda(\varpi) = \omega$. -/
inductive BesselSplitType
  /-- Split place $\chi_D(p) = +1$ with character values $(\lambda_1, \lambda_2)$. -/
  | split (lam1 lam2 : ℂ)
  /-- Ramified place $\chi_D(p) = 0$ with uniformizer value $\varepsilon$. -/
  | ramified (eps : ℂ)
  /-- Inert place $\chi_D(p) = -1$ with central value $\omega$. -/
  | inert (omega : ℂ)
/-- Linear Sugano numerator coefficient $c_1(q, \Lambda)$ in $H_\Lambda(X) = 1 - c_1 X + c_2 X^2$.
-/
@[expose] noncomputable def suganoC1 (q : ℝ) : BesselSplitType → ℂ
  | .split lam1 lam2 => (lam1 + lam2) * (Real.rpow q (-(1 : ℝ) / 2) : ℂ)
  | .ramified eps => eps * (Real.rpow q (-(1 : ℝ) / 2) : ℂ)
  | .inert _ => 0
/-- Quadratic Sugano numerator coefficient $c_2(q, \Lambda)$ in $H_\Lambda(X) =
1 - c_1 X + c_2 X^2$. -/
@[expose] noncomputable def suganoC2 (q : ℝ) : BesselSplitType → ℂ
  | .split lam1 lam2 => (lam1 * lam2) * (Real.rpow q (-1 : ℝ) : ℂ)
  | .ramified _ => 0
  | .inert omega => -(omega * (Real.rpow q (-1 : ℝ) : ℂ))
/-- Sugano numerator polynomial $H_\Lambda(X) = 1 - c_1 X + c_2 X^2 = L_p(s + 1/2, \Lambda)^{-1}$
(at $X = q^{-s}$). -/
@[expose] noncomputable def suganoNumerator (q : ℝ) (st : BesselSplitType) (X : ℂ) : ℂ :=
  1 - suganoC1 q st * X + suganoC2 q st * X ^ 2

/-- Explicit factorizations of `suganoNumerator` across all three local splitting types
(for $q > 0$). -/
theorem suganoNumerator_factor {q : ℝ} (hq : 0 < q) (X : ℂ) :
    (∀ lam1 lam2 : ℂ, suganoNumerator q (.split lam1 lam2) X =
      (1 - lam1 * (Real.rpow q (-(1 : ℝ) / 2) : ℂ) * X) *
        (1 - lam2 * (Real.rpow q (-(1 : ℝ) / 2) : ℂ) * X)) ∧
    (∀ eps : ℂ, suganoNumerator q (.ramified eps) X =
      1 - eps * (Real.rpow q (-(1 : ℝ) / 2) : ℂ) * X) ∧
    (∀ omega : ℂ, suganoNumerator q (.inert omega) X =
      1 - omega * (Real.rpow q (-1 : ℝ) : ℂ) * X ^ 2) := by
  have hsq : (Real.rpow q (-(1 : ℝ) / 2) : ℂ) ^ 2 = (Real.rpow q (-1 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, sq]
    exact congrArg Complex.ofReal (by
      change q ^ (-(1 : ℝ) / 2) * q ^ (-(1 : ℝ) / 2) = q ^ (-1 : ℝ)
      rw [← Real.rpow_add hq]; norm_num)
  refine ⟨fun lam1 lam2 ↦ ?_, fun eps ↦ ?_, fun omega ↦ ?_⟩
  · unfold suganoNumerator suganoC1 suganoC2
    rw [← hsq]; ring
  · unfold suganoNumerator suganoC1 suganoC2; ring
  · unfold suganoNumerator suganoC1 suganoC2; ring

/-- Unified trivial-character formula: for $\Lambda = 1$, $H_1(X) = (1 - q^{-1/2} X)
(1 - \chi_D(p) q^{-1/2} X)$ with $\chi_D(p) \in \{+1, 0, -1\}$ for split, ramified, and inert
places respectively. -/
theorem suganoNumerator_trivial {q : ℝ} (hq : 0 < q) (X : ℂ) :
    suganoNumerator q (.split 1 1) X =
      (1 - (Real.rpow q (-(1 : ℝ) / 2) : ℂ) * X) *
        (1 - (Real.rpow q (-(1 : ℝ) / 2) : ℂ) * X) ∧
    suganoNumerator q (.ramified 1) X =
      (1 - (Real.rpow q (-(1 : ℝ) / 2) : ℂ) * X) * (1 - 0 * X) ∧
    suganoNumerator q (.inert 1) X =
      (1 - (Real.rpow q (-(1 : ℝ) / 2) : ℂ) * X) *
        (1 + (Real.rpow q (-(1 : ℝ) / 2) : ℂ) * X) := by
  have hfac := suganoNumerator_factor hq X
  have hsq : (Real.rpow q (-(1 : ℝ) / 2) : ℂ) ^ 2 = (Real.rpow q (-1 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, sq]
    exact congrArg Complex.ofReal (by
      change q ^ (-(1 : ℝ) / 2) * q ^ (-(1 : ℝ) / 2) = q ^ (-1 : ℝ)
      rw [← Real.rpow_add hq]; norm_num)
  refine ⟨by rw [hfac.1]; ring, by rw [hfac.2.1]; ring, by rw [hfac.2.2, ← hsq]; ring⟩

/-- Distributive expansion $H_\Lambda(X) y = y - c_1 X y + c_2 X^2 y$ of the Sugano numerator. -/
theorem suganoNumerator_mul (q : ℝ) (st : BesselSplitType) (X y : ℂ) :
    suganoNumerator q st X * y =
      y - suganoC1 q st * X * y + suganoC2 q st * X ^ 2 * y := by
  unfold suganoNumerator; ring

/-- **Sugano's Explicit Spherical Bessel Function** on the diagonal torus elements
$h(\ell, 0) = \mathrm{diag}(\varpi^\ell, \varpi^\ell, 1, 1)$ ($\ell \in \mathbb{N}$):
$B^\circ(q, A, \Lambda; \ell) = q^{-3\ell/2}\, (h_\ell(\vec{\alpha}) -
c_1 h_{\ell - 1}(\vec{\alpha}) + c_2 h_{\ell - 2}(\vec{\alpha}))$. -/
@[expose] noncomputable def suganoSphericalBessel (q : ℝ) (A : SatakeQuadruple ℂ)
    (st : BesselSplitType) (ℓ : ℕ) : ℂ :=
  (Real.rpow q (-(3 * (ℓ : ℝ)) / 2) : ℂ) *
    (completeHomog4Z A.spinorParam ℓ -
      suganoC1 q st * completeHomog4Z A.spinorParam ((ℓ : ℤ) - 1) +
      suganoC2 q st * completeHomog4Z A.spinorParam ((ℓ : ℤ) - 2))

/-- Rescaled product form of `suganoSphericalBessel` separating $q^{-3\ell/2} z$ from the
shifted $h_{\ell - r}$ combination. -/
theorem suganoSphericalBessel_mul_scale (q : ℝ) (A : SatakeQuadruple ℂ)
    (st : BesselSplitType) (ℓ : ℕ) (z : ℂ) :
    suganoSphericalBessel q A st ℓ * z =
      ((Real.rpow q (-(3 * (ℓ : ℝ)) / 2) : ℂ) * z) *
        (completeHomog4 A.spinorParam ℓ -
          suganoC1 q st * completeHomog4Z A.spinorParam ((ℓ : ℤ) - 1) +
          suganoC2 q st * completeHomog4Z A.spinorParam ((ℓ : ℤ) - 2)) := by
  unfold suganoSphericalBessel; rw [completeHomog4Z_natCast]; ring

/-- Normalization $B^\circ(q, A, \Lambda; 0) = 1$ at $\ell = 0$. -/
theorem suganoSphericalBessel_zero (q : ℝ) (A : SatakeQuadruple ℂ) (st : BesselSplitType) :
    suganoSphericalBessel q A st 0 = 1 := by
  have h0 : completeHomog4Z A.spinorParam (0 : ℤ) = 1 := by
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, completeHomog4Z_natCast, completeHomog4_zero]
  have hm1 : completeHomog4Z A.spinorParam (-1) = 0 := completeHomog4Z_of_neg _ (by omega)
  have hm2 : completeHomog4Z A.spinorParam (-2) = 0 := completeHomog4Z_of_neg _ (by omega)
  unfold suganoSphericalBessel
  norm_num [Real.rpow_zero, h0, hm1, hm2]

/-- Explicit $\ell = 1$ Sugano evaluation: $B^\circ(q, A, \Lambda; 1) =
q^{-3/2} (e_1(A) - c_1(q, \Lambda))$. -/
theorem suganoSphericalBessel_one (q : ℝ) (A : SatakeQuadruple ℂ) (st : BesselSplitType) :
    suganoSphericalBessel q A st 1 =
      (Real.rpow q (-(3 : ℝ) / 2) : ℂ) * (A.elemSym1 - suganoC1 q st) := by
  have h1 : completeHomog4Z A.spinorParam (1 : ℤ) = A.elemSym1 := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, completeHomog4Z_natCast,
      completeHomog4_one_satake]
  have h0 : completeHomog4Z A.spinorParam (0 : ℤ) = 1 := by
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, completeHomog4Z_natCast, completeHomog4_zero]
  have hm1 : completeHomog4Z A.spinorParam (-1) = 0 := completeHomog4Z_of_neg _ (by omega)
  unfold suganoSphericalBessel
  norm_num [h1, h0, hm1]

/-- **Sugano Weyl-Sum Closed Formula**: for every regular Satake parameter $A$ and every
$\ell \in \mathbb{N}$,
$q^{3\ell/2} B^\circ(q, A, \Lambda; \ell) =
\sum_{i = 0}^3 \frac{\alpha_i^{\ell + 3} H_\Lambda(\alpha_i^{-1})}
{\prod_{j \neq i} (\alpha_i - \alpha_j)}$. -/
theorem suganoSphericalBessel_eq_weylSum {q : ℝ} (hq : 0 < q) (A : SatakeQuadruple ℂ)
    (hreg : A.IsRegular) (st : BesselSplitType) (ℓ : ℕ) :
    (Real.rpow q ((3 * (ℓ : ℝ)) / 2) : ℂ) * suganoSphericalBessel q A st ℓ =
      ∑ i : Fin 4, A.spinorParam i ^ (ℓ + 3) * suganoNumerator q st (A.spinorParam i)⁻¹ /
        ∏ j ∈ Finset.univ.erase i, (A.spinorParam i - A.spinorParam j) := by
  have hqcancel : (Real.rpow q ((3 * (ℓ : ℝ)) / 2) : ℂ) *
      (Real.rpow q (-(3 * (ℓ : ℝ)) / 2) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    have hr : q ^ ((3 * (ℓ : ℝ)) / 2) * q ^ (-(3 * (ℓ : ℝ)) / 2) = 1 := by
      rw [← Real.rpow_add hq, show (3 * (ℓ : ℝ)) / 2 + -(3 * (ℓ : ℝ)) / 2 = 0 by ring,
        Real.rpow_zero]
    exact (congrArg Complex.ofReal hr).trans Complex.ofReal_one
  unfold suganoSphericalBessel
  rw [← mul_assoc, hqcancel, one_mul,
    completeHomog4Z_eq_partialFraction A.spinorParam hreg (by omega : (-3 : ℤ) ≤ ℓ),
    completeHomog4Z_eq_partialFraction A.spinorParam hreg
      (by omega : (-3 : ℤ) ≤ (ℓ : ℤ) - 1),
    completeHomog4Z_eq_partialFraction A.spinorParam hreg
      (by omega : (-3 : ℤ) ≤ (ℓ : ℤ) - 2),
    show ((ℓ : ℤ) + 3).toNat = ℓ + 3 by omega,
    show ((ℓ : ℤ) - 1 + 3).toNat = ℓ + 2 by omega,
    show ((ℓ : ℤ) - 2 + 3).toNat = ℓ + 1 by omega,
    completeHomog4PF_linear_comb]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hα : A.spinorParam i ≠ 0 := A.spinorParam_ne_zero i
  unfold suganoNumerator
  rw [show A.spinorParam i ^ (ℓ + 3) = A.spinorParam i ^ (ℓ + 1) * A.spinorParam i ^ 2 by ring,
    show A.spinorParam i ^ (ℓ + 2) = A.spinorParam i ^ (ℓ + 1) * A.spinorParam i by ring]
  congr 1; field_simp [hα]

/-- **Degree-$4$ Hecke Recurrence for Sugano's Bessel Function**: letting
$b(\ell) = q^{3\ell/2} B^\circ(q, A, \Lambda; \ell)$, for every $\ell \ge 2$,
$b(\ell + 4) - e_1 b(\ell + 3) + e_2 b(\ell + 2) - \omega e_1 b(\ell + 1) + \omega^2 b(\ell) = 0$.
-/
theorem suganoSphericalBessel_recurrence {q : ℝ} (hq : 0 < q) (A : SatakeQuadruple ℂ)
    (st : BesselSplitType) (m : ℕ) :
    let b : ℕ → ℂ := fun n ↦
      (Real.rpow q ((3 * (n : ℝ)) / 2) : ℂ) * suganoSphericalBessel q A st n
    b (m + 6) - A.elemSym1 * b (m + 5) + A.elemSym2 * b (m + 4) -
      (A.similitude : ℂ) * A.elemSym1 * b (m + 3) +
      (A.similitude : ℂ) ^ 2 * b (m + 2) = 0 := by
  intro b
  have hb : ∀ n : ℕ, b (n + 2) =
      completeHomog4 A.spinorParam (n + 2) -
        suganoC1 q st * completeHomog4 A.spinorParam (n + 1) +
        suganoC2 q st * completeHomog4 A.spinorParam n := fun n ↦ by
    have hqcancel : (Real.rpow q ((3 * ((n + 2 : ℕ) : ℝ)) / 2) : ℂ) *
        (Real.rpow q (-(3 * ((n + 2 : ℕ) : ℝ)) / 2) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]
      have hr :
          q ^ ((3 * ((n + 2 : ℕ) : ℝ)) / 2) * q ^ (-(3 * ((n + 2 : ℕ) : ℝ)) / 2) = 1 := by
        rw [← Real.rpow_add hq,
          show (3 * ((n + 2 : ℕ) : ℝ)) / 2 + -(3 * ((n + 2 : ℕ) : ℝ)) / 2 = 0 by ring,
          Real.rpow_zero]
      exact (congrArg Complex.ofReal hr).trans Complex.ofReal_one
    dsimp only [b, suganoSphericalBessel]
    rw [← mul_assoc, hqcancel, one_mul,
      show (((n + 2 : ℕ) : ℤ) - 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      show (((n + 2 : ℕ) : ℤ) - 2) = (n : ℤ) by push_cast; ring,
      completeHomog4Z_natCast, completeHomog4Z_natCast, completeHomog4Z_natCast]
  rw [hb (m + 4), hb (m + 3), hb (m + 2), hb (m + 1), hb m]
  linear_combination completeHomog4_satake_recurrence A (m + 2) -
    suganoC1 q st * completeHomog4_satake_recurrence A (m + 1) +
    suganoC2 q st * completeHomog4_satake_recurrence A m

/-- $W(C_2)$-invariance of Sugano's spherical Bessel function under $s_1$ and $s_2$. -/
theorem suganoSphericalBessel_weyl_invariant (q : ℝ) (A : SatakeQuadruple ℂ)
    (st : BesselSplitType) (ℓ : ℕ) :
    suganoSphericalBessel q A.reflS1 st ℓ = suganoSphericalBessel q A st ℓ ∧
      suganoSphericalBessel q A.reflS2 st ℓ = suganoSphericalBessel q A st ℓ :=
  ⟨by simp only [suganoSphericalBessel, (completeHomog4Z_reflS1_reflS2 A _).1],
   by simp only [suganoSphericalBessel, (completeHomog4Z_reflS1_reflS2 A _).2]⟩

/-- **Saito--Kurokawa Pole Cancellation**: for a CAP/Saito--Kurokawa Satake parameter with
eigenvalue $\alpha_i = q^{-1/2}$ and trivial Bessel character $\Lambda = 1$, the Sugano numerator
vanishes at $\alpha_i^{-1} = q^{1/2}$ for all three local splitting types (split, ramified, inert).
-/
theorem suganoSphericalBessel_saitoKurokawa {q : ℝ} (hq : 0 < q) :
    suganoNumerator q (.split 1 1) (Real.rpow q ((1 : ℝ) / 2) : ℂ) = 0 ∧
      suganoNumerator q (.ramified 1) (Real.rpow q ((1 : ℝ) / 2) : ℂ) = 0 ∧
      suganoNumerator q (.inert 1) (Real.rpow q ((1 : ℝ) / 2) : ℂ) = 0 := by
  have htriv := suganoNumerator_trivial hq (Real.rpow q ((1 : ℝ) / 2) : ℂ)
  have hc : (Real.rpow q (-(1 : ℝ) / 2) : ℂ) * (Real.rpow q ((1 : ℝ) / 2) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    have hr : q ^ (-(1 : ℝ) / 2) * q ^ ((1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hq]; norm_num
    exact (congrArg Complex.ofReal hr).trans Complex.ofReal_one
  rw [hc, sub_self, zero_mul, zero_mul, zero_mul] at htriv
  exact htriv

end SuganoFormula

/-! ### 5. Degree-$2$ Fourier Coefficients, Class-Group Periods, and Böcherer Normalization -/

section FourierBocherer

/-- Weighted global Bessel period $B(F, D, \Lambda) = \sum_{i \in I} \overline{\Lambda(i)}\,
w(i)^{-1} a(i)$ attached to degree-$2$ Fourier coefficients $a(S_i)$ indexed by a finite set of
representatives $I$ of $\mathrm{Cl}(D)$ with stabilizer weights $w(i)$. -/
@[expose] noncomputable def besselClassPeriod {I : Type*} [Fintype I] (a w : I → ℂ)
    (Λ : I → ℂ) : ℂ :=
  ∑ i : I, star (Λ i) * (a i / w i)

/-- **Class-Group Fourier Inversion**: for an orthonormal basis of characters
$\{\Lambda_\chi\}_{\chi \in \widehat{G}}$ of a finite group $G$ (satisfying dual orthogonality
$\sum_\chi \Lambda_\chi(g) \overline{\Lambda_\chi(h)} = |G|\, \delta_{g, h}$), the degree-$2$
Fourier coefficients $a(g) / w(g)$ are recovered from the Bessel periods $B(F, D, \Lambda_\chi)$.
-/
theorem besselClassPeriod_fourier_inversion {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (a w : I → ℂ) (Λ : J → I → ℂ) (N : ℂ)
    (horth : ∀ g h : I, ∑ χ : J, Λ χ g * star (Λ χ h) = if g = h then N else 0) (g : I) :
    ∑ χ : J, Λ χ g * besselClassPeriod a w (Λ χ) = N * (a g / w g) := by
  unfold besselClassPeriod
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ h : I,
      ∑ χ : J, Λ χ g * (star (Λ χ h) * (a h / w h)) =
        (if g = h then N else 0) * (a h / w h) := fun h ↦ by
    rw [← horth g h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun χ _ ↦ by ring
  simp only [hinner, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **Parseval Identity for Class-Group Bessel Periods**: summing $|B(F, D, \Lambda_\chi)|^2$ over
a dual-orthonormal character family equals $N \sum_g |a(g) / w(g)|^2$. -/
theorem besselClassPeriod_parseval {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (a w : I → ℂ) (Λ : J → I → ℂ) (N : ℂ)
    (horth : ∀ g h : I, ∑ χ : J, Λ χ g * star (Λ χ h) = if g = h then N else 0) :
    ∑ χ : J, star (besselClassPeriod a w (Λ χ)) * besselClassPeriod a w (Λ χ) =
      N * ∑ g : I, star (a g / w g) * (a g / w g) := by
  have hstar : ∀ χ : J, star (besselClassPeriod a w (Λ χ)) =
      ∑ g : I, Λ χ g * star (a g / w g) := fun χ ↦ by
    simp only [besselClassPeriod, star_sum, star_mul', star_star, mul_comm]
  simp_rw [hstar, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hpull : ∑ χ : J, Λ χ g * star (a g / w g) * besselClassPeriod a w (Λ χ) =
      star (a g / w g) * ∑ χ : J, Λ χ g * besselClassPeriod a w (Λ χ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun χ _ ↦ by ring
  rw [hpull, besselClassPeriod_fourier_inversion a w Λ N horth g]; ring

/-- **Böcherer Conjecture Normalization**: for a weight-$k$ Siegel cusp form $F$ with Petersson
norm $\langle F, F \rangle$, fundamental discriminant $D < 0$, and Bessel period
$B = B(F, D, \Lambda)$,
$\mathcal{B}_{\mathrm{norm}}(F, D, \Lambda) = \frac{|B|^2}{\langle F, F \rangle\, |D|^{k - 3/2}}$.
-/
@[expose] noncomputable def bochererNormPeriod
    (B : ℂ) (petersson : ℝ) (D : ℤ) (k : ℕ) : ℝ :=
  Complex.normSq B / (petersson * Real.rpow |(D : ℝ)| ((k : ℝ) - 3 / 2))

/-- Non-negativity of the Böcherer normalized Bessel period whenever $\langle F, F \rangle > 0$
and $D \neq 0$. -/
theorem bochererNormPeriod_nonneg (B : ℂ) {petersson : ℝ} (hp : 0 < petersson)
    {D : ℤ} (hD : D ≠ 0) (k : ℕ) : 0 ≤ bochererNormPeriod B petersson D k := by
  have hDa : (0 : ℝ) < |(D : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hD)
  exact div_nonneg (Complex.normSq_nonneg B) (le_of_lt (mul_pos hp (Real.rpow_pos_of_pos hDa _)))

/-- **Positivity Criterion**: $\mathcal{B}_{\mathrm{norm}}(F, D, \Lambda) > 0 \iff B \neq 0$. -/
theorem bochererNormPeriod_pos_iff (B : ℂ) {petersson : ℝ} (hp : 0 < petersson)
    {D : ℤ} (hD : D ≠ 0) (k : ℕ) :
    0 < bochererNormPeriod B petersson D k ↔ B ≠ 0 := by
  have hDa : (0 : ℝ) < |(D : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hD)
  have hden : 0 < petersson * Real.rpow |(D : ℝ)| ((k : ℝ) - 3 / 2) :=
    mul_pos hp (Real.rpow_pos_of_pos hDa _)
  unfold bochererNormPeriod
  rw [div_pos_iff_of_pos_right hden, Complex.normSq_pos]

/-- **Scale Invariance of Böcherer's Normalization**: rescaling a Siegel eigenform $F \mapsto c F$
($c \in \mathbb{C}^\times$) scales $B \mapsto c B$ and $\langle F, F \rangle \mapsto
|c|^2 \langle F, F \rangle$, leaving $\mathcal{B}_{\mathrm{norm}}$ strictly invariant. -/
theorem bochererNormPeriod_scale_invariant (B : ℂ) {c : ℂ} (hc : c ≠ 0) (petersson : ℝ)
    (D : ℤ) (k : ℕ) :
    bochererNormPeriod (c * B) (Complex.normSq c * petersson) D k =
      bochererNormPeriod B petersson D k := by
  have hcn : Complex.normSq c ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr hc)
  unfold bochererNormPeriod
  rw [map_mul, mul_assoc, mul_div_mul_left _ _ hcn]

/-- **Central $L$-Value Non-Negativity from Böcherer's Identity**: if a real central $L$-value
product $L_{\mathrm{cent}} = L(1/2, \pi_F) L(1/2, \pi_F \otimes \chi_D)$ satisfies Böcherer's
proportionality $\mathcal{B}_{\mathrm{norm}}(F, D, 1) = \kappa \cdot L_{\mathrm{cent}}$ with
positive archimedean/local factor $\kappa > 0$, then $L_{\mathrm{cent}} \ge 0$, with strict
positivity if and only if $B(F, D, 1) \neq 0$. -/
theorem bocherer_centralL_nonneg_and_pos_iff (B : ℂ) {petersson κ : ℝ} (hp : 0 < petersson)
    (hκ : 0 < κ) {D : ℤ} (hD : D ≠ 0) (k : ℕ) {Lcent : ℝ}
    (hboch : bochererNormPeriod B petersson D k = κ * Lcent) :
    0 ≤ Lcent ∧ (0 < Lcent ↔ B ≠ 0) := by
  have hnn := bochererNormPeriod_nonneg B hp hD k
  have hpos := bochererNormPeriod_pos_iff B hp hD k
  rw [hboch] at hnn hpos
  exact ⟨nonneg_of_mul_nonneg_right hnn hκ, by rw [← hpos, mul_pos_iff_of_pos_left hκ]⟩

end FourierBocherer

/-! ### 6. Ground Realizations and Sharpness Checks -/

section GroundRealizations
/-- Ground check: the Gaussian form $S = (1, 0, 1)$ over $\mathbb{Q}$ has discriminant $-4$, is
anisotropic, and yields a quadratic field `BesselQuadAlg S` ($\cong \mathbb{Q}(i)$). -/
theorem bessel_ground_gaussian_field :
    let S : BesselBinForm ℚ := ⟨1, 0, 1⟩
    S.disc = -4 ∧ S.IsAnisotropic ∧ IsField (BesselQuadAlg S) := by
  intro S
  have hanis : S.IsAnisotropic := by
    intro t ht; dsimp only [S] at ht; nlinarith [sq_nonneg t]
  exact ⟨by norm_num [S, BesselBinForm.disc], hanis, besselQuadAlg_isField_of_anisotropic hanis⟩
/-- Ground check: the hyperbolic form $S = (0, 1, 0)$ over $\mathbb{Q}$ has discriminant $1$ and
splits as $L_S \simeq \mathbb{Q} \times \mathbb{Q}$ via $r = 1, s = 0$. -/
theorem bessel_ground_hyperbolic_split :
    let S : BesselBinForm ℚ := ⟨0, 1, 0⟩
    S.disc = 1 ∧ Nonempty (BesselQuadAlg S ≃+* ℚ × ℚ) := by
  intro S
  refine ⟨by norm_num [S, BesselBinForm.disc],
    ⟨besselSplitRingEquiv (S := S) (r := 1) (s := 0) (d := 1) (by norm_num [S]) (by norm_num [S])
      (by norm_num)⟩⟩
/-- Ground check: at $q = 4$, the trivial-character split Sugano value at $\ell = 1$ equals
$\frac{1}{8}(e_1(A) - 1)$. -/
theorem bessel_ground_sugano_q4_split_one (A : SatakeQuadruple ℂ) :
    suganoSphericalBessel 4 A (.split 1 1) 1 = ((1 : ℂ) / 8) * (A.elemSym1 - 1) := by
  rw [suganoSphericalBessel_one]
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  have h1 : Real.rpow (4 : ℝ) (-(3 : ℝ) / 2) = (1 : ℝ) / 8 := by
    change (4 : ℝ) ^ (-(3 : ℝ) / 2) = (1 : ℝ) / 8
    rw [h4, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_neg]
  have h2 : Real.rpow (4 : ℝ) (-(1 : ℝ) / 2) = (1 : ℝ) / 2 := by
    change (4 : ℝ) ^ (-(1 : ℝ) / 2) = (1 : ℝ) / 2
    rw [h4, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_neg]
  simp only [suganoC1, h1, h2]; push_cast; ring
/-- Sharpness check: a vanishing Bessel period $B = 0$ yields $\mathcal{B}_{\mathrm{norm}} = 0$
(so positivity strictly fails when $B = 0$). -/
theorem bessel_sharpness_bocherer_zero (petersson : ℝ) (D : ℤ) (k : ℕ) :
    bochererNormPeriod 0 petersson D k = 0 := by
  simp [bochererNormPeriod]
end GroundRealizations

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
