/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Minuscule Unitary Rapoport–Zink Special Cycles and Bruhat–Tits Multiplicities

Over an unramified quadratic extension $E / F$ of nonarchimedean local fields with odd residue
characteristic $p \ge 3$, the formal Rapoport–Zink moduli space $\mathcal{N}_n$ classifying
unitary $p$-divisible groups of signature $(1, n - 1)$ has formal relative dimension $n - 1$ over
the ring of integers of the completion of the maximal unramified extension. Its reduced locus is
stratified by projective Deligne–Lusztig varieties $\mathcal{V}(\Lambda)$ indexed by vertex
lattices $\Lambda$ inside the nonsplit $n$-dimensional $E / F$-Hermitian space of special
homomorphisms. Because the ambient space is nonsplit while self-dual Hermitian lattices exist only
in the split parity, every vertex lattice has odd type $t(k) = 2 k + 1 \le n$ and defines a smooth
projective Deligne–Lusztig stratum of dimension $k = (t(k) - 1) / 2$; in rank $3$ at $t = 3$, this
stratum is the projective Fermat Hermitian curve over $\mathbb{F}_{p^2}$ with $p^3 + 1$ points.

For a nonzero special homomorphism $x$ of Hermitian valuation $\mathrm{val}(x) \ge 0$, the
Kudla–Rapoport special divisor $\mathcal{Z}(x)$ decomposes in the Rapoport–Terstiege–Zhang
framework into balloon and ground strata, and its multiplicity along each vertex stratum at
Bruhat–Tits distance $d(\Lambda)$ from the central locus equals
$\lfloor (\mathrm{val}(x) - d(\Lambda)) / 2 \rfloor + 1$ on $d(\Lambda) \le \mathrm{val}(x)$ and
$0$ outside. Shifting $\mathrm{val}(x)$ by $2$ increments every supported multiplicity by $1$ and
isolates the reduced fundamental cycle. In rank $2$, summing over spheres of the $(p + 1)$-regular
Bruhat–Tits tree yields closed rational degree formulas, while the Kudla–Rapoport intersection
multiplicity of an orthogonal nonsplit pair $(x_1, x_2)$ matches the negative derivative at $X = 1$
of the vanishing local Siegel representation polynomial.

## Main declarations

* `AlgebraicGeometry.ArakelovGeometry.MinusculeRzCycle.MrzUnitaryPlace`,
  `AlgebraicGeometry.ArakelovGeometry.MinusculeRzCycle.mrzResiduePrime`,
  `AlgebraicGeometry.ArakelovGeometry.MinusculeRzCycle.mrzVertexType`,
  `AlgebraicGeometry.ArakelovGeometry.MinusculeRzCycle.mrzDlStratumDim`,
  `AlgebraicGeometry.ArakelovGeometry.MinusculeRzCycle.mrzHermCurvePts`:
  unramified unitary local place invariants, odd vertex lattice types, Deligne–Lusztig dimensions,
  and Fermat Hermitian curve point counts and Hasse–Weil maximal genus identity.
* `AlgebraicGeometry.ArakelovGeometry.MinusculeRzCycle.mrzSplitHermJ3`,
  `AlgebraicGeometry.ArakelovGeometry.MinusculeRzCycle.mrzMinusculeKerEquiv`,
  `AlgebraicGeometry.ArakelovGeometry.MinusculeRzCycle.mrzMinusculeHyperplane_finrank`:
  concrete split and diagonal rank-$3$ Hermitian matrices, minuscule vs non-minuscule coweight
  norms, and linear equivalence and dimension $n - 1$ for minuscule tangent hyperplanes.
* `AlgebraicGeometry.ArakelovGeometry.MinusculeRzCycle.MrzBalloonVector`,
  `AlgebraicGeometry.ArakelovGeometry.MinusculeRzCycle.mrzDivisorMult`,
  `AlgebraicGeometry.ArakelovGeometry.MinusculeRzCycle.mrzBalloonMult`,
  `AlgebraicGeometry.ArakelovGeometry.MinusculeRzCycle.mrzGroundMult`:
  balloon–ground stratification, support characterization, boundary simplicity, and step-$2$
  valuation difference isolating the reduced fundamental cycle.
* `AlgebraicGeometry.ArakelovGeometry.MinusculeRzCycle.mrzBtSphereCard`,
  `AlgebraicGeometry.ArakelovGeometry.MinusculeRzCycle.mrzBtBallCard`,
  `AlgebraicGeometry.ArakelovGeometry.MinusculeRzCycle.mrzTreeDivisorDeg`,
  `AlgebraicGeometry.ArakelovGeometry.MinusculeRzCycle.mrzKrRankTwoInt`,
  `AlgebraicGeometry.ArakelovGeometry.MinusculeRzCycle.mrzSiegelNegDerivAtOne`,
  `AlgebraicGeometry.ArakelovGeometry.MinusculeRzCycle.mrzCycleLinearEval`:
  Bruhat–Tits $(p + 1)$-regular tree sphere and ball counts, closed weighted divisor degrees,
  rank-$2$ Kudla–Rapoport intersection numbers matching the negative Siegel derivative at $X = 1$,
  and finite vertex-stratum linear-form cycle evaluations.
* Closed multi-prime ground producers at $p = 3, 5, 7$ and sharpness counterexamples
  `AlgebraicGeometry.ArakelovGeometry.MinusculeRzCycle.sharpness_mrz_outside_ball_vanishes`,
  `AlgebraicGeometry.ArakelovGeometry.MinusculeRzCycle.sharpness_mrz_unshifted_floor_bdry`,
  `AlgebraicGeometry.ArakelovGeometry.MinusculeRzCycle.sharpness_mrz_odd_step_no_increment`,
  `AlgebraicGeometry.ArakelovGeometry.MinusculeRzCycle.sharpness_mrz_nonminuscule_rank_jump`,
  and `AlgebraicGeometry.ArakelovGeometry.MinusculeRzCycle.sharpness_mrz_even_siegel_nonvanish`.

## References

* M. Rapoport, U. Terstiege, and W. Zhang (2013), *On the Arithmetic Fundamental Lemma in the
  minuscule case*, Compos. Math. **149**, 1631–1666, Theorem 1.2 and Sections 4–5.
* S. S. Kudla and M. Rapoport (2011), *Special cycles on unitary Shimura varieties I: unramified
  local theory*, Invent. Math. **184**, 629–682, Proposition 3.3 and Theorem 4.5.
-/

@[expose] public section

open scoped BigOperators

namespace AlgebraicGeometry.ArakelovGeometry.MinusculeRzCycle

/-! ### 1. Unramified Hermitian places, odd vertex types, and Deligne–Lusztig strata -/

/-- Parameterization of an unramified quadratic unitary local place with odd residue prime
$p = 2 s_p + 3 \ge 3$ and Hermitian dimension $n = s_n + 2 \ge 2$. -/
structure MrzUnitaryPlace where
  /-- Nonnegative shift $s_p$ determining the odd residue characteristic parameter $2 s_p + 3$. -/
  primeShift : ℕ
  /-- Nonnegative shift $s_n$ determining the Hermitian space dimension $s_n + 2 \ge 2$. -/
  rankShift : ℕ

/-- Odd residue characteristic parameter $p = 2 s_p + 3 \ge 3$ of an unramified unitary place. -/
def mrzResiduePrime (P : MrzUnitaryPlace) : ℕ :=
  2 * P.primeShift + 3

/-- Inert quadratic residue field cardinality $q^2 = p^2 \ge 9$. -/
def mrzQuadCard (P : MrzUnitaryPlace) : ℕ :=
  (mrzResiduePrime P) ^ 2

/-- Ambient local Hermitian space dimension $n = s_n + 2 \ge 2$ of signature $(1, n - 1)$. -/
def mrzHermDim (P : MrzUnitaryPlace) : ℕ :=
  P.rankShift + 2

/-- Relative formal dimension $n - 1 = s_n + 1 \ge 1$ of the minuscule Rapoport–Zink space. -/
def mrzMinusculeDim (P : MrzUnitaryPlace) : ℕ :=
  P.rankShift + 1

/-- Odd vertex lattice type index $t(k) = 2 k + 1$ in the nonsplit Hermitian space. -/
def mrzVertexType (k : ℕ) : ℕ :=
  2 * k + 1

/-- Projective Deligne–Lusztig stratum dimension $\dim \mathcal{V}(\Lambda) = k$ at type $2k+1$. -/
def mrzDlStratumDim (k : ℕ) : ℕ :=
  k

/-- Guarded exact parity division $(t - 1) / 2$ recovering Deligne–Lusztig dimension from $t$. -/
def mrzDlParityDiv (t : ℕ) : ℕ :=
  if 1 ≤ t then (t - 1) / 2 else 0

/-- Rational point and dual line count $p^3 + 1$ of the rank-$3$ Fermat Hermitian curve
$x_0^{p+1} + x_1^{p+1} + x_2^{p+1} = 0$ over $\mathbb{F}_{p^2}$ at vertex type $t = 3$. -/
def mrzHermCurvePts (P : MrzUnitaryPlace) : ℕ :=
  (mrzResiduePrime P) ^ 3 + 1

/-- Genus $g = p(p - 1)/2 = (s_p + 1)(2 s_p + 3)$ of the degree-$(p + 1)$ Fermat curve. -/
def mrzHermCurveGenus (P : MrzUnitaryPlace) : ℕ :=
  (P.primeShift + 1) * (2 * P.primeShift + 3)

/-- Valence $p + 1$ of the homogeneous Bruhat–Tits tree associated with rank-$2$ unitary strata. -/
def mrzBtTreeValence (P : MrzUnitaryPlace) : ℕ :=
  mrzResiduePrime P + 1

/-- Unfolding simp rule for `mrzResiduePrime`. -/
@[scoped simp]
theorem mrzResiduePrime_apply (P : MrzUnitaryPlace) :
    mrzResiduePrime P = 2 * P.primeShift + 3 := rfl

/-- Unfolding simp rule for `mrzHermDim`. -/
@[scoped simp]
theorem mrzHermDim_apply (P : MrzUnitaryPlace) : mrzHermDim P = P.rankShift + 2 := rfl

/-- Unfolding simp rule for `mrzMinusculeDim`. -/
@[scoped simp]
theorem mrzMinusculeDim_apply (P : MrzUnitaryPlace) : mrzMinusculeDim P = P.rankShift + 1 := rfl

/-- Unfolding simp rule for `mrzVertexType`. -/
@[scoped simp]
theorem mrzVertexType_apply (k : ℕ) : mrzVertexType k = 2 * k + 1 := rfl

/-- Unfolding simp rule for `mrzDlStratumDim`. -/
@[scoped simp]
theorem mrzDlStratumDim_apply (k : ℕ) : mrzDlStratumDim k = k := rfl

/-- Residue prime lower bound, odd parity, and quadratic residue cardinality bound $q^2 \ge 9$. -/
theorem mrzResiduePrime_odd_and_bounds (P : MrzUnitaryPlace) :
    3 ≤ mrzResiduePrime P ∧ mrzResiduePrime P % 2 = 1 ∧ 9 ≤ mrzQuadCard P := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [mrzResiduePrime]
    omega
  · dsimp only [mrzResiduePrime]
    omega
  · dsimp only [mrzQuadCard, mrzResiduePrime]
    have hsq : (2 * P.primeShift + 3) ^ 2 =
        4 * P.primeShift ^ 2 + 12 * P.primeShift + 9 := by
      ring
    rw [hsq]
    omega

/-- Minuscule formal dimension satisfies $n = (n - 1) + 1$ with $n \ge 2$ and $n - 1 \ge 1$. -/
theorem mrzHermDim_eq_minuscule_succ (P : MrzUnitaryPlace) :
    mrzHermDim P = mrzMinusculeDim P + 1 ∧ 2 ≤ mrzHermDim P ∧ 1 ≤ mrzMinusculeDim P := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [mrzHermDim, mrzMinusculeDim]
  · dsimp only [mrzHermDim]
    omega
  · dsimp only [mrzMinusculeDim]
    omega

/-- Guarded parity division recovers `mrzDlStratumDim k` and satisfies $2 k + 1 = t(k)$. -/
theorem mrzDlParityDiv_vertexType (k : ℕ) :
    mrzDlParityDiv (mrzVertexType k) = mrzDlStratumDim k ∧
      2 * mrzDlStratumDim k + 1 = mrzVertexType k ∧
      mrzVertexType k % 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [mrzDlParityDiv, mrzVertexType, mrzDlStratumDim]
    have hk : 1 ≤ 2 * k + 1 := by omega
    simp only [hk, ↓reduceIte]
    omega
  · dsimp only [mrzDlStratumDim, mrzVertexType]
  · dsimp only [mrzVertexType]
    omega

/-- For any odd positive integer $t$, twice `mrzDlParityDiv t` plus $1$ reconstructs $t$. -/
theorem mrzDlParityDiv_reconstruct_odd {t : ℕ} (ht : t % 2 = 1) :
    2 * mrzDlParityDiv t + 1 = t := by
  dsimp only [mrzDlParityDiv]
  have hpos : 1 ≤ t := by omega
  simp only [hpos, ↓reduceIte]
  omega

/-- Admissibility criterion $2 k + 1 \le n$ for an odd vertex lattice type in $\mathcal{N}_n$. -/
theorem mrzVertexType_admissible_iff (P : MrzUnitaryPlace) (k : ℕ) :
    mrzVertexType k ≤ mrzHermDim P ↔ 2 * k ≤ P.rankShift + 1 := by
  dsimp only [mrzVertexType, mrzHermDim]
  omega

/-- At $t(1) = 3$, the Deligne–Lusztig curve has dimension $1$, while $t(0) = 1$ gives points. -/
theorem mrzVertexType_zero_and_one :
    mrzVertexType 0 = 1 ∧ mrzDlStratumDim 0 = 0 ∧
      mrzVertexType 1 = 3 ∧ mrzDlStratumDim 1 = 1 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- The Fermat Hermitian curve over $\mathbb{F}_{p^2}$ attains the Hasse–Weil upper bound
$p^3 + 1 = (p^2 + 1) + 2 g p$ with genus $g = p(p - 1)/2$. -/
theorem mrzHermCurve_hasseWeil_maximal (P : MrzUnitaryPlace) :
    mrzHermCurvePts P =
      (mrzQuadCard P + 1) + 2 * mrzHermCurveGenus P * mrzResiduePrime P := by
  dsimp only [mrzHermCurvePts, mrzQuadCard, mrzHermCurveGenus, mrzResiduePrime]
  ring

/-- Factorization $p^3 + 1 = (p + 1)(p^2 - p + 1)$ relating the Fermat Hermitian curve point count
to the Bruhat–Tits tree valence $p + 1$. -/
theorem mrzHermCurvePts_valence_factor_int (P : MrzUnitaryPlace) :
    (mrzHermCurvePts P : ℤ) =
      (mrzBtTreeValence P : ℤ) * ((mrzQuadCard P : ℤ) - (mrzResiduePrime P : ℤ) + 1) := by
  dsimp only [mrzHermCurvePts, mrzBtTreeValence, mrzQuadCard, mrzResiduePrime]
  push_cast
  ring

/-! ### 2. Concrete Hermitian lattice matrices and minuscule tangent hyperplanes -/

private theorem mrz_fin3_cases (P : Fin 3 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  match i with
  | ⟨0, hi⟩ =>
    have h_eq : (⟨0, hi⟩ : Fin 3) = 0 := rfl
    rw [h_eq]
    exact h0
  | ⟨1, hi⟩ =>
    have h_eq : (⟨1, hi⟩ : Fin 3) = 1 := rfl
    rw [h_eq]
    exact h1
  | ⟨2, hi⟩ =>
    have h_eq : (⟨2, hi⟩ : Fin 3) = 2 := rfl
    rw [h_eq]
    exact h2
  | ⟨n + 3, hi⟩ =>
    omega

/-- Standard split anti-diagonal $3 \times 3$ Hermitian Gram matrix $J_3$ over `R`. -/
def mrzSplitHermJ3 (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R
  | ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩ => 1
  | _, _ => 0

/-- Concrete diagonal $3 \times 3$ Hermitian Gram matrix $\mathrm{diag}(a, b, c)$ over `R`. -/
def mrzDiagHerm3 {R : Type*} [CommRing R] (a b c : R) : Matrix (Fin 3) (Fin 3) R
  | ⟨0, _⟩, ⟨0, _⟩ => a
  | ⟨1, _⟩, ⟨1, _⟩ => b
  | ⟨2, _⟩, ⟨2, _⟩ => c
  | _, _ => 0

/-- Self-dual involutive symmetry predicate $G^{\mathsf{T}} = G$ and $G^2 = I_3$ in $M_3(R)$. -/
def MrzIsSelfDualHermMat {R : Type*} [CommRing R] (G : Matrix (Fin 3) (Fin 3) R) : Prop :=
  G.transpose = G ∧ G * G = 1

/-- Split rank-$3$ bilinear pairing $x_0 y_2 + x_1 y_1 + x_2 y_0$ associated with $J_3$. -/
def mrzSplitPairing3 {R : Type*} [CommRing R] (x y : Fin 3 → R) : R :=
  x 0 * y 2 + x 1 * y 1 + x 2 * y 0

/-- Minuscule coweight $(1, 0, 0) \in \mathbb{Z}^3$ governing signature $(1, 2)$ deformations. -/
def mrzMinusculeCoweight3 : Fin 3 → ℤ
  | ⟨0, _⟩ => 1
  | _ => 0

/-- Dual minuscule coweight $(-1, 0, 0) \in \mathbb{Z}^3$. -/
def mrzDualMinusculeCoweight3 : Fin 3 → ℤ
  | ⟨0, _⟩ => -1
  | _ => 0

/-- Non-minuscule coweight $(2, 0, 0) \in \mathbb{Z}^3$ of quadratic norm $4$. -/
def mrzNonminusculeCoweight3 : Fin 3 → ℤ
  | ⟨0, _⟩ => 2
  | _ => 0

/-- Quadratic norm $\mu_0^2 + \mu_1^2 + \mu_2^2$ measuring coweight filtration amplitude. -/
def mrzCoweightNormSq3 (μ : Fin 3 → ℤ) : ℤ :=
  μ 0 ^ 2 + μ 1 ^ 2 + μ 2 ^ 2

/-- Minuscule elementary-divisor operator $\mathrm{diag}(\varpi, 1, 1) \in M_3(R)$ of type $1$. -/
def mrzMinusculeLatOp3 {R : Type*} [CommRing R] (π : R) : Matrix (Fin 3) (Fin 3) R :=
  mrzDiagHerm3 π 1 1

/-- Non-minuscule operator $\mathrm{diag}(\varpi^2, 1, 1) \in M_3(R)$ of determinant $\varpi^2$. -/
def mrzNonminusculeLatOp3 {R : Type*} [CommRing R] (π : R) : Matrix (Fin 3) (Fin 3) R :=
  mrzDiagHerm3 (π ^ 2) 1 1

private theorem mrz_j3_r0 (R : Type*) [CommRing R] :
    mrzSplitHermJ3 R 0 0 = 0 ∧ mrzSplitHermJ3 R 0 1 = 0 ∧ mrzSplitHermJ3 R 0 2 = 1 :=
  ⟨rfl, rfl, rfl⟩

private theorem mrz_j3_r1 (R : Type*) [CommRing R] :
    mrzSplitHermJ3 R 1 0 = 0 ∧ mrzSplitHermJ3 R 1 1 = 1 ∧ mrzSplitHermJ3 R 1 2 = 0 :=
  ⟨rfl, rfl, rfl⟩

private theorem mrz_j3_r2 (R : Type*) [CommRing R] :
    mrzSplitHermJ3 R 2 0 = 1 ∧ mrzSplitHermJ3 R 2 1 = 0 ∧ mrzSplitHermJ3 R 2 2 = 0 :=
  ⟨rfl, rfl, rfl⟩

private theorem mrz_d3_r0 {R : Type*} [CommRing R] (a b c : R) :
    mrzDiagHerm3 a b c 0 0 = a ∧ mrzDiagHerm3 a b c 0 1 = 0 ∧ mrzDiagHerm3 a b c 0 2 = 0 :=
  ⟨rfl, rfl, rfl⟩

private theorem mrz_d3_r1 {R : Type*} [CommRing R] (a b c : R) :
    mrzDiagHerm3 a b c 1 0 = 0 ∧ mrzDiagHerm3 a b c 1 1 = b ∧ mrzDiagHerm3 a b c 1 2 = 0 :=
  ⟨rfl, rfl, rfl⟩

private theorem mrz_d3_r2 {R : Type*} [CommRing R] (a b c : R) :
    mrzDiagHerm3 a b c 2 0 = 0 ∧ mrzDiagHerm3 a b c 2 1 = 0 ∧ mrzDiagHerm3 a b c 2 2 = c :=
  ⟨rfl, rfl, rfl⟩

/-- The anti-diagonal Hermitian matrix $J_3$ is symmetric. -/
theorem mrzSplitHermJ3_transpose (R : Type*) [CommRing R] :
    (mrzSplitHermJ3 R).transpose = mrzSplitHermJ3 R := by
  ext i j
  refine mrz_fin3_cases (fun k ↦ (mrzSplitHermJ3 R).transpose k j = mrzSplitHermJ3 R k j)
    ?_ ?_ ?_ i
  · exact mrz_fin3_cases (fun l ↦ (mrzSplitHermJ3 R).transpose 0 l = mrzSplitHermJ3 R 0 l)
      rfl rfl rfl j
  · exact mrz_fin3_cases (fun l ↦ (mrzSplitHermJ3 R).transpose 1 l = mrzSplitHermJ3 R 1 l)
      rfl rfl rfl j
  · exact mrz_fin3_cases (fun l ↦ (mrzSplitHermJ3 R).transpose 2 l = mrzSplitHermJ3 R 2 l)
      rfl rfl rfl j

/-- The anti-diagonal Hermitian matrix $J_3$ satisfies $J_3^2 = I_3$. -/
theorem mrzSplitHermJ3_sq_eq_one (R : Type*) [CommRing R] :
    mrzSplitHermJ3 R * mrzSplitHermJ3 R = (1 : Matrix (Fin 3) (Fin 3) R) := by
  have r0 := mrz_j3_r0 R
  have r1 := mrz_j3_r1 R
  have r2 := mrz_j3_r2 R
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  refine mrz_fin3_cases (fun k ↦
      mrzSplitHermJ3 R k 0 * mrzSplitHermJ3 R 0 j +
        mrzSplitHermJ3 R k 1 * mrzSplitHermJ3 R 1 j +
        mrzSplitHermJ3 R k 2 * mrzSplitHermJ3 R 2 j =
        (1 : Matrix (Fin 3) (Fin 3) R) k j) ?_ ?_ ?_ i
  · rw [r0.1, r0.2.1, r0.2.2, zero_mul, zero_mul, one_mul, zero_add, zero_add]
    exact mrz_fin3_cases (fun l ↦ mrzSplitHermJ3 R 2 l = (1 : Matrix (Fin 3) (Fin 3) R) 0 l)
      rfl rfl rfl j
  · rw [r1.1, r1.2.1, r1.2.2, zero_mul, one_mul, zero_mul, zero_add, add_zero]
    exact mrz_fin3_cases (fun l ↦ mrzSplitHermJ3 R 1 l = (1 : Matrix (Fin 3) (Fin 3) R) 1 l)
      rfl rfl rfl j
  · rw [r2.1, r2.2.1, r2.2.2, one_mul, zero_mul, zero_mul, add_zero, add_zero]
    exact mrz_fin3_cases (fun l ↦ mrzSplitHermJ3 R 0 l = (1 : Matrix (Fin 3) (Fin 3) R) 2 l)
      rfl rfl rfl j

/-- $J_3$ is a self-dual involutive Hermitian Gram matrix over every commutative ring `R`. -/
theorem mrzSplitHermJ3_isSelfDual (R : Type*) [CommRing R] :
    MrzIsSelfDualHermMat (mrzSplitHermJ3 R) :=
  ⟨mrzSplitHermJ3_transpose R, mrzSplitHermJ3_sq_eq_one R⟩

/-- Determinant $\det(J_3) = -1$ and trace $\mathrm{tr}(J_3) = 1$ of the split Hermitian matrix. -/
theorem mrzSplitHermJ3_det_and_trace (R : Type*) [CommRing R] :
    (mrzSplitHermJ3 R).det = -1 ∧ (mrzSplitHermJ3 R).trace = 1 := by
  have r0 := mrz_j3_r0 R
  have r1 := mrz_j3_r1 R
  have r2 := mrz_j3_r2 R
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_fin_three, r0.1, r0.2.1, r0.2.2, r1.1, r1.2.1, r1.2.2, r2.1, r2.2.1, r2.2.2]
    ring
  · rw [Matrix.trace, Fin.sum_univ_three]
    dsimp only [Matrix.diag]
    rw [r0.1, r1.2.1, r2.2.2]
    ring

/-- Determinant $a b c$ and trace $a + b + c$ of the diagonal Hermitian matrix `mrzDiagHerm3`. -/
theorem mrzDiagHerm3_det_and_trace {R : Type*} [CommRing R] (a b c : R) :
    (mrzDiagHerm3 a b c).det = a * b * c ∧ (mrzDiagHerm3 a b c).trace = a + b + c ∧
      (mrzDiagHerm3 a b c).transpose = mrzDiagHerm3 a b c := by
  have r0 := mrz_d3_r0 a b c
  have r1 := mrz_d3_r1 a b c
  have r2 := mrz_d3_r2 a b c
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_fin_three, r0.1, r0.2.1, r0.2.2, r1.1, r1.2.1, r1.2.2, r2.1, r2.2.1, r2.2.2]
    ring
  · rw [Matrix.trace, Fin.sum_univ_three]
    dsimp only [Matrix.diag]
    rw [r0.1, r1.2.1, r2.2.2]
  · ext i j
    refine mrz_fin3_cases (fun k ↦ (mrzDiagHerm3 a b c).transpose k j = mrzDiagHerm3 a b c k j)
      ?_ ?_ ?_ i
    · exact mrz_fin3_cases (fun l ↦ (mrzDiagHerm3 a b c).transpose 0 l = mrzDiagHerm3 a b c 0 l)
        rfl rfl rfl j
    · exact mrz_fin3_cases (fun l ↦ (mrzDiagHerm3 a b c).transpose 1 l = mrzDiagHerm3 a b c 1 l)
        rfl rfl rfl j
    · exact mrz_fin3_cases (fun l ↦ (mrzDiagHerm3 a b c).transpose 2 l = mrzDiagHerm3 a b c 2 l)
        rfl rfl rfl j

/-- Product rule for diagonal $3 \times 3$ Hermitian Gram matrices, modeling lattice scaling. -/
theorem mrzDiagHerm3_mul {R : Type*} [CommRing R] (a₁ b₁ c₁ a₂ b₂ c₂ : R) :
    mrzDiagHerm3 a₁ b₁ c₁ * mrzDiagHerm3 a₂ b₂ c₂ =
      mrzDiagHerm3 (a₁ * a₂) (b₁ * b₂) (c₁ * c₂) := by
  have r0 := mrz_d3_r0 a₁ b₁ c₁
  have r1 := mrz_d3_r1 a₁ b₁ c₁
  have r2 := mrz_d3_r2 a₁ b₁ c₁
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  refine mrz_fin3_cases (fun k ↦
      mrzDiagHerm3 a₁ b₁ c₁ k 0 * mrzDiagHerm3 a₂ b₂ c₂ 0 j +
        mrzDiagHerm3 a₁ b₁ c₁ k 1 * mrzDiagHerm3 a₂ b₂ c₂ 1 j +
        mrzDiagHerm3 a₁ b₁ c₁ k 2 * mrzDiagHerm3 a₂ b₂ c₂ 2 j =
        mrzDiagHerm3 (a₁ * a₂) (b₁ * b₂) (c₁ * c₂) k j) ?_ ?_ ?_ i
  · rw [r0.1, r0.2.1, r0.2.2, zero_mul, zero_mul, add_zero, add_zero]
    exact mrz_fin3_cases (fun l ↦
        a₁ * mrzDiagHerm3 a₂ b₂ c₂ 0 l = mrzDiagHerm3 (a₁ * a₂) (b₁ * b₂) (c₁ * c₂) 0 l)
      rfl (mul_zero a₁) (mul_zero a₁) j
  · rw [r1.1, r1.2.1, r1.2.2, zero_mul, zero_mul, zero_add, add_zero]
    exact mrz_fin3_cases (fun l ↦
        b₁ * mrzDiagHerm3 a₂ b₂ c₂ 1 l = mrzDiagHerm3 (a₁ * a₂) (b₁ * b₂) (c₁ * c₂) 1 l)
      (mul_zero b₁) rfl (mul_zero b₁) j
  · rw [r2.1, r2.2.1, r2.2.2, zero_mul, zero_mul, zero_add, zero_add]
    exact mrz_fin3_cases (fun l ↦
        c₁ * mrzDiagHerm3 a₂ b₂ c₂ 2 l = mrzDiagHerm3 (a₁ * a₂) (b₁ * b₂) (c₁ * c₂) 2 l)
      (mul_zero c₁) (mul_zero c₁) rfl j

/-- Determinant $\varpi$ and trace $\varpi + 2$ of the minuscule type-$1$ lattice operator,
contrasted with determinant $\varpi^3$ at type $3$. -/
theorem mrzMinusculeLatOp3_det_and_type3 {R : Type*} [CommRing R] (π : R) :
    (mrzMinusculeLatOp3 π).det = π ∧ (mrzMinusculeLatOp3 π).trace = π + 2 ∧
      (mrzDiagHerm3 π π π).det = π ^ 3 := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [mrzMinusculeLatOp3]
    rw [(mrzDiagHerm3_det_and_trace π 1 1).1]
    ring
  · dsimp only [mrzMinusculeLatOp3]
    rw [(mrzDiagHerm3_det_and_trace π 1 1).2.1]
    ring
  · rw [(mrzDiagHerm3_det_and_trace π π π).1]
    ring

/-- The split rank-$3$ pairing agrees with `dotProduct x (mulVec J_3 y)` and is symmetric. -/
theorem mrzSplitPairing3_eq_dot_and_symm {R : Type*} [CommRing R] (x y : Fin 3 → R) :
    mrzSplitPairing3 x y = dotProduct x (Matrix.mulVec (mrzSplitHermJ3 R) y) ∧
      mrzSplitPairing3 x y = mrzSplitPairing3 y x := by
  have r0 := mrz_j3_r0 R
  have r1 := mrz_j3_r1 R
  have r2 := mrz_j3_r2 R
  refine ⟨?_, ?_⟩
  · dsimp only [mrzSplitPairing3, dotProduct, Matrix.mulVec]
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
      r0.1, r0.2.1, r0.2.2, r1.1, r1.2.1, r1.2.2, r2.1, r2.2.1, r2.2.2]
    ring
  · dsimp only [mrzSplitPairing3]
    ring

/-- Head coordinate linear functional $(v_0, \dots, v_d) \mapsto v_0$ cutting out the orthogonal
minuscule tangent hyperplane inside $R^{d + 1}$. -/
def mrzSpecialHeadForm (R : Type*) [CommRing R] (d : ℕ) : (Fin (d + 1) → R) →ₗ[R] R where
  toFun v := v 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Tail coordinate projection $(v_0, v_1, \dots, v_d) \mapsto (v_1, \dots, v_d)$ onto the
$d$-dimensional minuscule deformation space. -/
def mrzMinusculeTailProj (R : Type*) [CommRing R] (d : ℕ) :
    (Fin (d + 1) → R) →ₗ[R] (Fin d → R) where
  toFun v i := v i.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `R`-linear inclusion $w \mapsto (0, w_0, \dots, w_{d-1})$ of the minuscule coordinate module
into the ambient $(d + 1)$-dimensional Hermitian coordinate module. -/
def mrzMinusculeTailIncl (R : Type*) [CommRing R] (d : ℕ) :
    (Fin d → R) →ₗ[R] (Fin (d + 1) → R) where
  toFun w j :=
    match j with
    | ⟨0, _⟩ => 0
    | ⟨k + 1, hk⟩ => w ⟨k, Nat.lt_of_succ_lt_succ hk⟩
  map_add' u v := by
    funext j
    match j with
    | ⟨0, _⟩ =>
      dsimp only [Pi.add_apply]
      rw [add_zero]
    | ⟨k + 1, _⟩ =>
      rfl
  map_smul' c u := by
    funext j
    match j with
    | ⟨0, _⟩ =>
      dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_zero]
    | ⟨k + 1, _⟩ =>
      rfl

/-- Explicit `R`-linear equivalence identifying the kernel of `mrzSpecialHeadForm R d` with the
minuscule tangent coordinate module `Fin d → R`. -/
def mrzMinusculeKerEquiv (R : Type*) [CommRing R] (d : ℕ) :
    LinearMap.ker (mrzSpecialHeadForm R d) ≃ₗ[R] (Fin d → R) where
  toFun x := mrzMinusculeTailProj R d x.1
  map_add' x y := (mrzMinusculeTailProj R d).map_add x.1 y.1
  map_smul' c x := (mrzMinusculeTailProj R d).map_smul c x.1
  invFun w := ⟨mrzMinusculeTailIncl R d w, rfl⟩
  left_inv x := by
    ext j
    match j with
    | ⟨0, hj⟩ =>
      have hx0 : x.1 0 = 0 := x.2
      have hj0 : (⟨0, hj⟩ : Fin (d + 1)) = 0 := rfl
      rw [hj0, hx0]
      rfl
    | ⟨k + 1, _⟩ =>
      rfl
  right_inv _ := rfl

/-- Forward evaluation of `mrzMinusculeKerEquiv` agrees with `mrzMinusculeTailProj`. -/
@[scoped simp]
theorem mrzMinusculeKerEquiv_apply (R : Type*) [CommRing R] (d : ℕ)
    (x : LinearMap.ker (mrzSpecialHeadForm R d)) :
    mrzMinusculeKerEquiv R d x = mrzMinusculeTailProj R d x.1 := rfl

/-- Inverse evaluation of `mrzMinusculeKerEquiv` embeds via `mrzMinusculeTailIncl`. -/
@[scoped simp]
theorem mrzMinusculeKerEquiv_symm (R : Type*) [CommRing R] (d : ℕ) (w : Fin d → R) :
    ((mrzMinusculeKerEquiv R d).symm w : Fin (d + 1) → R) = mrzMinusculeTailIncl R d w := rfl

/-- The special-head functional `mrzSpecialHeadForm R d` is surjective over every commutative ring,
with right inverse sending $r \in R$ to $(r, 0, \dots, 0)$. -/
theorem mrzSpecialHeadForm_surjective (R : Type*) [CommRing R] (d : ℕ) :
    Function.Surjective (mrzSpecialHeadForm R d) := by
  intro r
  refine ⟨fun j ↦ match j with | ⟨0, _⟩ => r | ⟨_ + 1, _⟩ => 0, rfl⟩

/-- Any surjective linear functional cutting out the minuscule Hodge hyperplane inside an
$n$-dimensional $K$-vector space has kernel of dimension $n - 1 = \mathrm{mrzMinusculeDim}$. -/
theorem mrzMinusculeHyperplane_finrank
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    (P : MrzUnitaryPlace) (hV : Module.finrank K V = mrzHermDim P)
    (φ : V →ₗ[K] K) (hφ : Function.Surjective φ) :
    Module.finrank K (LinearMap.ker φ) = mrzMinusculeDim P := by
  have hsum : Module.finrank K (LinearMap.range φ) + Module.finrank K (LinearMap.ker φ) =
      Module.finrank K V :=
    LinearMap.finrank_range_add_finrank_ker φ
  have htop : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hφ
  have hrng : Module.finrank K (LinearMap.range φ) = 1 := by
    rw [htop, finrank_top, Module.finrank_self]
  rw [hrng, hV, mrzHermDim_apply] at hsum
  rw [mrzMinusculeDim_apply]
  omega

/-- Coordinate specialization: the minuscule hyperplane `LinearMap.ker (mrzSpecialHeadForm K _)`
inside `Fin (mrzHermDim P) → K` has `K`-dimension `mrzMinusculeDim P`. -/
theorem mrzSpecialHeadKer_finrank (K : Type*) [Field K] (P : MrzUnitaryPlace)
    [Module.Finite K (Fin (mrzMinusculeDim P + 1) → K)] :
    Module.finrank K (LinearMap.ker (mrzSpecialHeadForm K (mrzMinusculeDim P))) =
      mrzMinusculeDim P := by
  apply mrzMinusculeHyperplane_finrank P
  · rw [Module.finrank_fin_fun, mrzHermDim_apply, mrzMinusculeDim_apply]
  · exact mrzSpecialHeadForm_surjective K (mrzMinusculeDim P)

/-! ### 3. Bruhat–Tits balloon–ground stratification and RTZ divisor multiplicity -/

/-- Configuration pairing the Hermitian valuation `valX` of an integral special homomorphism with
the Bruhat–Tits distance `btDist` from a vertex stratum to the central ground locus. -/
structure MrzBalloonVector where
  /-- Nonnegative Hermitian valuation $\mathrm{val}(x)$ of the special homomorphism $x$. -/
  valX : ℕ
  /-- Bruhat–Tits distance $d(\Lambda)$ from the vertex stratum $\mathcal{V}(\Lambda)$ to $x$. -/
  btDist : ℕ

/-- Kudla–Rapoport and Rapoport–Terstiege–Zhang special divisor multiplicity
$\lfloor (\mathrm{val}(x) - d(\Lambda)) / 2 \rfloor + 1$ for $d(\Lambda) \le \mathrm{val}(x)$,
and $0$ outside the Bruhat–Tits ball. -/
def mrzDivisorMult (valX btDist : ℕ) : ℕ :=
  if btDist ≤ valX then (valX - btDist) / 2 + 1 else 0

/-- Divisor multiplicity attached to a `MrzBalloonVector` configuration. -/
def mrzVectorMult (cfg : MrzBalloonVector) : ℕ :=
  mrzDivisorMult cfg.valX cfg.btDist

/-- Reduced balloon component multiplicity (`1` on the ball `btDist ≤ valX`, `0` outside). -/
def mrzBalloonMult (valX btDist : ℕ) : ℕ :=
  if btDist ≤ valX then 1 else 0

/-- Ground component multiplicity `mrzDivisorMult valX (btDist + 2)` from $\varpi^{-1} x$. -/
def mrzGroundMult (valX btDist : ℕ) : ℕ :=
  mrzDivisorMult valX (btDist + 2)

/-- Unshifted floor `(valX - btDist) / 2` (guarded by `btDist ≤ valX`), used to isolate the $+1$
boundary contribution and show sharpness at `valX = btDist`. -/
def mrzUnshiftedFloor (valX btDist : ℕ) : ℕ :=
  if btDist ≤ valX then (valX - btDist) / 2 else 0

/-- Support characterization: `1 ≤ mrzDivisorMult valX btDist` holds iff `btDist ≤ valX`. -/
theorem mrzDivisorMult_pos_iff (valX btDist : ℕ) :
    1 ≤ mrzDivisorMult valX btDist ↔ btDist ≤ valX := by
  dsimp only [mrzDivisorMult]
  by_cases h : btDist ≤ valX
  · refine ⟨fun _ ↦ h, fun _ ↦ ?_⟩
    simp only [h, ↓reduceIte]
    omega
  · refine ⟨fun hpos ↦ ?_, fun hle ↦ False.elim (h hle)⟩
    simp only [h, ↓reduceIte] at hpos
    omega

/-- Complementary vanishing characterization: multiplicity vanishes iff `valX < btDist`. -/
theorem mrzDivisorMult_eq_zero_iff (valX btDist : ℕ) :
    mrzDivisorMult valX btDist = 0 ↔ valX < btDist := by
  dsimp only [mrzDivisorMult]
  by_cases h : btDist ≤ valX
  · refine ⟨fun hz ↦ ?_, fun hlt ↦ by omega⟩
    simp only [h, ↓reduceIte] at hz
    omega
  · refine ⟨fun _ ↦ by omega, fun _ ↦ ?_⟩
    simp only [h, ↓reduceIte]

/-- Outermost boundary simplicity at `valX = d`: the divisor has multiplicity $1$. -/
@[scoped simp]
theorem mrzDivisorMult_diag (d : ℕ) :
    mrzDivisorMult d d = 1 := by
  dsimp only [mrzDivisorMult]
  simp only [le_refl, ↓reduceIte]
  omega

/-- Odd-excess boundary simplicity at `valX = d + 1`: multiplicity remains $1$. -/
@[scoped simp]
theorem mrzDivisorMult_succ_diag (d : ℕ) :
    mrzDivisorMult (d + 1) d = 1 := by
  dsimp only [mrzDivisorMult]
  have hd : d ≤ d + 1 := by omega
  simp only [hd, ↓reduceIte]
  omega

/-- Along the outermost two boundary shells `valX = d` and `valX = d + 1`, the ground component
vanishes and the balloon stratum accounts for the entire multiplicity. -/
theorem mrzGroundMult_boundary_zero (d : ℕ) :
    mrzGroundMult d d = 0 ∧ mrzGroundMult (d + 1) d = 0 ∧
      mrzBalloonMult d d = 1 ∧ mrzBalloonMult (d + 1) d = 1 := by
  have h1 : ¬ d + 2 ≤ d := by omega
  have h2 : ¬ d + 2 ≤ d + 1 := by omega
  have h4 : d ≤ d + 1 := by omega
  dsimp only [mrzGroundMult, mrzDivisorMult, mrzBalloonMult]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [h1, ↓reduceIte]
  · simp only [h2, ↓reduceIte]
  · simp only [le_refl, ↓reduceIte]
  · simp only [h4, ↓reduceIte]

/-- Unconditional Rapoport–Terstiege–Zhang balloon–ground decomposition
`mrzDivisorMult = mrzBalloonMult + mrzGroundMult` for all `valX, btDist : ℕ`. -/
theorem mrzDivisorMult_eq_balloon_add_ground (valX btDist : ℕ) :
    mrzDivisorMult valX btDist = mrzBalloonMult valX btDist + mrzGroundMult valX btDist := by
  dsimp only [mrzDivisorMult, mrzBalloonMult, mrzGroundMult]
  by_cases h1 : btDist ≤ valX
  · simp only [h1, ↓reduceIte]
    by_cases h2 : btDist + 2 ≤ valX
    · simp only [h2, ↓reduceIte]
      omega
    · simp only [h2, ↓reduceIte]
      omega
  · have h2 : ¬ btDist + 2 ≤ valX := by omega
    simp only [h1, h2, ↓reduceIte]

/-- Splitting of `mrzDivisorMult` into `mrzUnshiftedFloor` plus the reduced balloon indicator. -/
theorem mrzDivisorMult_eq_unshifted_add_balloon (valX btDist : ℕ) :
    mrzDivisorMult valX btDist = mrzUnshiftedFloor valX btDist + mrzBalloonMult valX btDist := by
  dsimp only [mrzDivisorMult, mrzUnshiftedFloor, mrzBalloonMult]
  by_cases h : btDist ≤ valX
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]

/-- Ground invariance under simultaneous $+2$ shift of valuation and Bruhat–Tits distance. -/
@[scoped simp]
theorem mrzGroundMult_add_two (valX btDist : ℕ) :
    mrzGroundMult (valX + 2) btDist = mrzDivisorMult valX btDist := by
  dsimp only [mrzGroundMult, mrzDivisorMult]
  by_cases h : btDist ≤ valX
  · have h2 : btDist + 2 ≤ valX + 2 := by omega
    simp only [h2, h, ↓reduceIte]
    omega
  · have h2 : ¬ btDist + 2 ≤ valX + 2 := by omega
    simp only [h2, h, ↓reduceIte]

/-- Step-$2$ Hecke/Frobenius valuation recursion on the supported ball `btDist ≤ valX`. -/
theorem mrzDivisorMult_add_two {valX btDist : ℕ} (h : btDist ≤ valX) :
    mrzDivisorMult (valX + 2) btDist = mrzDivisorMult valX btDist + 1 := by
  rw [mrzDivisorMult_eq_balloon_add_ground (valX + 2) btDist, mrzGroundMult_add_two]
  dsimp only [mrzBalloonMult]
  have h2 : btDist ≤ valX + 2 := by omega
  simp only [h2, ↓reduceIte]
  omega

/-- Over $\mathbb{Z}$, the step-$2$ difference `mrzDivisorMult (valX + 2) d - mrzDivisorMult valX d`
equals `1` on `d ≤ valX`, and globally equals the reduced fundamental-cycle indicator
`mrzBalloonMult (valX + 2) d` for all `valX, d : ℕ`. -/
theorem mrzDivisorMult_step_two_diff_int (valX btDist : ℕ) :
    (mrzDivisorMult (valX + 2) btDist : ℤ) - (mrzDivisorMult valX btDist : ℤ) =
      (mrzBalloonMult (valX + 2) btDist : ℤ) ∧
      (btDist ≤ valX →
        (mrzDivisorMult (valX + 2) btDist : ℤ) - (mrzDivisorMult valX btDist : ℤ) = 1) := by
  have hbal : mrzDivisorMult (valX + 2) btDist =
      mrzBalloonMult (valX + 2) btDist + mrzDivisorMult valX btDist := by
    rw [mrzDivisorMult_eq_balloon_add_ground (valX + 2) btDist, mrzGroundMult_add_two]
  refine ⟨?_, ?_⟩
  · omega
  · intro hle
    have hpos : mrzBalloonMult (valX + 2) btDist = 1 := by
      dsimp only [mrzBalloonMult]
      have h2 : btDist ≤ valX + 2 := by omega
      simp only [h2, ↓reduceIte]
    omega

/-- Even-excess formula `mrzDivisorMult (d + 2 * m) d = m + 1`. -/
@[scoped simp]
theorem mrzDivisorMult_add_two_mul (btDist m : ℕ) :
    mrzDivisorMult (btDist + 2 * m) btDist = m + 1 := by
  dsimp only [mrzDivisorMult]
  have hle : btDist ≤ btDist + 2 * m := by omega
  simp only [hle, ↓reduceIte]
  omega

/-- Odd-excess formula `mrzDivisorMult (d + 2 * m + 1) d = m + 1`. -/
@[scoped simp]
theorem mrzDivisorMult_add_two_mul_succ (btDist m : ℕ) :
    mrzDivisorMult (btDist + 2 * m + 1) btDist = m + 1 := by
  dsimp only [mrzDivisorMult]
  have hle : btDist ≤ btDist + 2 * m + 1 := by omega
  simp only [hle, ↓reduceIte]
  omega

/-- Parity-exact excess recovery `2 * (mrzDivisorMult (d + 2 * m) d - 1) = (d + 2 * m) - d` in
$\mathbb{Z}$. -/
theorem mrzDivisorMult_even_excess_int (btDist m : ℕ) :
    2 * ((mrzDivisorMult (btDist + 2 * m) btDist : ℤ) - 1) =
      (btDist + 2 * m : ℤ) - (btDist : ℤ) := by
  rw [mrzDivisorMult_add_two_mul]
  push_cast
  ring

/-- Multiplicity is monotone in the valuation and antitone in Bruhat–Tits distance. -/
theorem mrzDivisorMult_mono_and_antitone {v₁ v₂ d₁ d₂ : ℕ} (hv : v₁ ≤ v₂) (hd : d₁ ≤ d₂) :
    mrzDivisorMult v₁ d₂ ≤ mrzDivisorMult v₂ d₂ ∧
      mrzDivisorMult v₁ d₂ ≤ mrzDivisorMult v₁ d₁ := by
  dsimp only [mrzDivisorMult]
  refine ⟨?_, ?_⟩
  · by_cases h2 : d₂ ≤ v₁
    · have h2' : d₂ ≤ v₂ := le_trans h2 hv
      simp only [h2, h2', ↓reduceIte]
      omega
    · simp only [h2, ↓reduceIte]
      exact Nat.zero_le _
  · by_cases h2 : d₂ ≤ v₁
    · have h1 : d₁ ≤ v₁ := le_trans hd h2
      simp only [h2, h1, ↓reduceIte]
      omega
    · simp only [h2, ↓reduceIte]
      exact Nat.zero_le _

/-! ### 4. Bruhat–Tits tree spheres, weighted degrees, rank-2 KR intersection, and cycle forms -/

/-- Sphere cardinality on the $(p + 1)$-regular Bruhat–Tits tree: `1` at radius `0` and
`(p + 1) * p ^ (r - 1)` for `1 ≤ r`. -/
def mrzBtSphereCard (p r : ℕ) : ℕ :=
  if 1 ≤ r then (p + 1) * p ^ (r - 1) else 1

/-- Closed Bruhat–Tits ball cardinality $\sum_{r = 0}^{\mathrm{rad}} S_p(r)$. -/
def mrzBtBallCard (p rad : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (rad + 1), mrzBtSphereCard p r

/-- Total weighted special-divisor degree $\sum_{r = 0}^{\mathrm{valX}} S_p(r)\,m(\mathrm{valX}, r)$
over the Bruhat–Tits ball of radius `valX`. -/
def mrzTreeDivisorDeg (p valX : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (valX + 1), mrzBtSphereCard p r * mrzDivisorMult valX r

/-- Kudla–Rapoport and Gross–Keating rank-$2$ intersection multiplicity
$\sum_{j = 0}^{\min(a, b)} p^j\,m(a + b, 2 j)$ for orthogonal special vectors of valuations
$(a, b)$. -/
def mrzKrRankTwoInt (p a b : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (min a b + 1), p ^ j * mrzDivisorMult (a + b) (2 * j)

/-- Alternating sign sum $\sum_{k = 0}^n (-1)^k$ in the local Siegel polynomial at $X = 1$. -/
def mrzAltPowerSum (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k

/-- Alternating weighted derivative sum $\sum_{k = 0}^n k (-1)^k$ at $X = 1$. -/
def mrzAltDerivSum (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (k : ℤ) * (-1 : ℤ) ^ k

/-- Guarded $j$-th inner Siegel value $S_{s - 2j}(1)$ for $2j \le s$. -/
def mrzSiegelTermVal (s twoJ : ℕ) : ℤ :=
  if twoJ ≤ s then mrzAltPowerSum (s - twoJ) else 0

/-- Guarded $j$-th inner negative Siegel derivative $-S'_{s - 2j}(1)$ for $2j \le s$. -/
def mrzSiegelDerivTerm (s twoJ : ℕ) : ℤ :=
  if twoJ ≤ s then -(mrzAltDerivSum (s - twoJ)) else 0

/-- Central value $\mathcal{A}_p(\mathrm{diag}(\varpi^a, \varpi^b), 1)$ of the normalized rank-$2$
local Siegel representation polynomial. -/
def mrzSiegelPolyAtOne (p a b : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (min a b + 1), (p : ℤ) ^ j * mrzSiegelTermVal (a + b) (2 * j)

/-- Negative formal derivative $-\mathcal{A}'_p(\mathrm{diag}(\varpi^a, \varpi^b), 1)$ of the
normalized rank-$2$ local Siegel polynomial at $X = 1$. -/
def mrzSiegelNegDerivAtOne (p a b : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (min a b + 1),
    (p : ℤ) ^ j * ((j : ℤ) * mrzSiegelTermVal (a + b) (2 * j) + mrzSiegelDerivTerm (a + b) (2 * j))

/-- Radius-$0$ Bruhat–Tits sphere consists of the unique base vertex. -/
@[scoped simp]
theorem mrzBtSphereCard_zero (p : ℕ) :
    mrzBtSphereCard p 0 = 1 :=
  rfl

/-- Positive-radius Bruhat–Tits sphere cardinality `(p + 1) * p ^ k` at radius `k + 1`. -/
@[scoped simp]
theorem mrzBtSphereCard_succ (p k : ℕ) :
    mrzBtSphereCard p (k + 1) = (p + 1) * p ^ k := by
  dsimp only [mrzBtSphereCard]
  have hk : 1 ≤ k + 1 := by omega
  simp only [hk, ↓reduceIte]
  rfl

/-- Guarded positive-radius formula `mrzBtSphereCard p r = (p + 1) * p ^ (r - 1)` for `1 ≤ r`. -/
theorem mrzBtSphereCard_of_one_le (p : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    mrzBtSphereCard p r = (p + 1) * p ^ (r - 1) := by
  dsimp only [mrzBtSphereCard]
  simp only [hr, ↓reduceIte]

/-- Exact closed polynomial identity `(p - 1) * B_p(R) = p^(R + 1) + p^R - 2` for the Bruhat–Tits
ball cardinality of radius `rad`. -/
theorem mrzBtBallCard_closed_int (p rad : ℕ) :
    ((p : ℤ) - 1) * (mrzBtBallCard p rad : ℤ) =
      (p : ℤ) ^ (rad + 1) + (p : ℤ) ^ rad - 2 := by
  induction rad with
  | zero =>
    dsimp only [mrzBtBallCard]
    rw [Finset.sum_range_one, mrzBtSphereCard_zero]
    push_cast
    ring
  | succ k ih =>
    have hstep : mrzBtBallCard p (k + 1) = mrzBtBallCard p k + (p + 1) * p ^ k := by
      dsimp only [mrzBtBallCard]
      rw [Finset.sum_range_succ, mrzBtSphereCard_succ]
    rw [hstep]
    push_cast
    linear_combination ih

/-- Step-$2$ Hecke/Frobenius recursion for the total weighted divisor degree on the Bruhat–Tits
tree: shifting `valX` by `2` adds the entire unweighted ball `mrzBtBallCard p (valX + 2)`. -/
theorem mrzTreeDivisorDeg_add_two (p valX : ℕ) :
    mrzTreeDivisorDeg p (valX + 2) = mrzTreeDivisorDeg p valX + mrzBtBallCard p (valX + 2) := by
  dsimp only [mrzTreeDivisorDeg, mrzBtBallCard]
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  rw [Finset.sum_range_succ (fun r ↦ mrzBtSphereCard p r),
    Finset.sum_range_succ (fun r ↦ mrzBtSphereCard p r)]
  rw [mrzDivisorMult_diag (valX + 2), mrzDivisorMult_succ_diag (valX + 1)]
  have hsum : ∑ r ∈ Finset.range (valX + 1), mrzBtSphereCard p r * mrzDivisorMult (valX + 2) r =
      (∑ r ∈ Finset.range (valX + 1), mrzBtSphereCard p r * mrzDivisorMult valX r) +
        ∑ r ∈ Finset.range (valX + 1), mrzBtSphereCard p r := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro r hr
    have hrle : r ≤ valX := by
      rw [Finset.mem_range] at hr
      omega
    rw [mrzDivisorMult_add_two hrle]
    ring
  rw [hsum]
  ring

/-- Closed rational-generating identity for even-valuation tree divisor degree:
$(p - 1)^2\,\mathrm{Deg}_p(2m) = p^{2m+2} - 1 - 2(m + 1)(p - 1)$. -/
theorem mrzTreeDivisorDeg_even_closed_int (p m : ℕ) :
    ((p : ℤ) - 1) ^ 2 * (mrzTreeDivisorDeg p (2 * m) : ℤ) =
      (p : ℤ) ^ (2 * m + 2) - 1 - 2 * ((m : ℤ) + 1) * ((p : ℤ) - 1) := by
  induction m with
  | zero =>
    have h0 : mrzTreeDivisorDeg p 0 = 1 := by
      dsimp only [mrzTreeDivisorDeg]
      rw [Finset.sum_range_one, mrzBtSphereCard_zero, mrzDivisorMult_diag]
    rw [Nat.mul_zero, h0]
    push_cast
    ring
  | succ k ih =>
    have hstep : mrzTreeDivisorDeg p (2 * (k + 1)) =
        mrzTreeDivisorDeg p (2 * k) + mrzBtBallCard p (2 * k + 2) := by
      have heq : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [heq, mrzTreeDivisorDeg_add_two]
    have hball := mrzBtBallCard_closed_int p (2 * k + 2)
    rw [hstep]
    push_cast
    have hmul : ((p : ℤ) - 1) ^ 2 * (mrzBtBallCard p (2 * k + 2) : ℤ) =
        ((p : ℤ) - 1) * ((p : ℤ) ^ (2 * k + 3) + (p : ℤ) ^ (2 * k + 2) - 2) := by
      linear_combination ((p : ℤ) - 1) * hball
    have hexp : 2 * (k + 1) + 2 = 2 * k + 4 := by omega
    rw [hexp]
    have hpow : ((p : ℤ) - 1) * ((p : ℤ) ^ (2 * k + 3) + (p : ℤ) ^ (2 * k + 2) - 2) =
        (p : ℤ) ^ (2 * k + 4) - (p : ℤ) ^ (2 * k + 2) - 2 * ((p : ℤ) - 1) := by
      ring
    linear_combination ih + hmul + hpow

/-- Closed rational-generating identity for odd-valuation tree divisor degree:
$(p - 1)^2\,\mathrm{Deg}_p(2m + 1) = p(p^{2m+2} - 1) - 2(m + 1)(p - 1)$. -/
theorem mrzTreeDivisorDeg_odd_closed_int (p m : ℕ) :
    ((p : ℤ) - 1) ^ 2 * (mrzTreeDivisorDeg p (2 * m + 1) : ℤ) =
      (p : ℤ) * ((p : ℤ) ^ (2 * m + 2) - 1) - 2 * ((m : ℤ) + 1) * ((p : ℤ) - 1) := by
  induction m with
  | zero =>
    have h1 : mrzTreeDivisorDeg p 1 = p + 2 := by
      dsimp only [mrzTreeDivisorDeg]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      rw [mrzBtSphereCard_zero, mrzBtSphereCard_succ, mrzDivisorMult_diag 1,
        mrzDivisorMult_succ_diag 0]
      ring
    rw [Nat.mul_zero, zero_add, h1]
    push_cast
    ring
  | succ k ih =>
    have hstep : mrzTreeDivisorDeg p (2 * (k + 1) + 1) =
        mrzTreeDivisorDeg p (2 * k + 1) + mrzBtBallCard p (2 * k + 3) := by
      have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [heq, mrzTreeDivisorDeg_add_two]
    have hball := mrzBtBallCard_closed_int p (2 * k + 3)
    rw [hstep]
    push_cast
    have hmul : ((p : ℤ) - 1) ^ 2 * (mrzBtBallCard p (2 * k + 3) : ℤ) =
        ((p : ℤ) - 1) * ((p : ℤ) ^ (2 * k + 4) + (p : ℤ) ^ (2 * k + 3) - 2) := by
      linear_combination ((p : ℤ) - 1) * hball
    have hexp : 2 * (k + 1) + 2 = 2 * k + 4 := by omega
    rw [hexp]
    have hpow : ((p : ℤ) - 1) * ((p : ℤ) ^ (2 * k + 4) + (p : ℤ) ^ (2 * k + 3) - 2) =
        (p : ℤ) * ((p : ℤ) ^ (2 * k + 4) - (p : ℤ) ^ (2 * k + 2)) - 2 * ((p : ℤ) - 1) := by
      ring
    linear_combination ih + hmul + hpow

/-- Symmetry and $a = 0$ quasi-canonical base value of the rank-$2$ Kudla–Rapoport intersection
number `mrzKrRankTwoInt`. -/
theorem mrzKrRankTwoInt_symm_and_zero_left (p a b : ℕ) :
    mrzKrRankTwoInt p a b = mrzKrRankTwoInt p b a ∧
      mrzKrRankTwoInt p 0 b = b / 2 + 1 := by
  refine ⟨?_, ?_⟩
  · dsimp only [mrzKrRankTwoInt]
    rw [Nat.min_comm, Nat.add_comm a b]
  · dsimp only [mrzKrRankTwoInt, mrzDivisorMult]
    simp

private theorem mrz_kr_poly_sum (p M a : ℕ) :
    ((p : ℤ) - 1) ^ 2 * (∑ j ∈ Finset.range (a + 1), (p : ℤ) ^ j * ((M : ℤ) + 1 - (j : ℤ))) =
      (((M : ℤ) + 1 - (a : ℤ)) * ((p : ℤ) - 1) + 1) * (p : ℤ) ^ (a + 1) -
        ((M : ℤ) + 1) * ((p : ℤ) - 1) - (p : ℤ) := by
  induction a with
  | zero =>
    rw [Finset.sum_range_one]
    ring
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- Closed polynomial identity for `mrzKrRankTwoInt p a b` whenever $a \le b$, with
$m = \lfloor (a + b) / 2 \rfloor$. -/
theorem mrzKrRankTwoInt_closed_int {p a b : ℕ} (hab : a ≤ b) :
    let m := (a + b) / 2
    ((p : ℤ) - 1) ^ 2 * (mrzKrRankTwoInt p a b : ℤ) =
      (((m : ℤ) + 1 - (a : ℤ)) * ((p : ℤ) - 1) + 1) * (p : ℤ) ^ (a + 1) -
        ((m : ℤ) + 1) * ((p : ℤ) - 1) - (p : ℤ) := by
  intro m
  have hmin : min a b = a := Nat.min_eq_left hab
  have hrewrite : (mrzKrRankTwoInt p a b : ℤ) =
      ∑ j ∈ Finset.range (a + 1), (p : ℤ) ^ j * ((m : ℤ) + 1 - (j : ℤ)) := by
    dsimp only [mrzKrRankTwoInt]
    rw [hmin, Nat.cast_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [Finset.mem_range] at hj
    have hj2 : 2 * j ≤ a + b := by omega
    have hdiv : mrzDivisorMult (a + b) (2 * j) = m + 1 - j := by
      dsimp only [mrzDivisorMult, m]
      simp only [hj2, ↓reduceIte]
      omega
    rw [Nat.cast_mul, Nat.cast_pow, hdiv]
    have hjm : j ≤ m + 1 := by
      dsimp only [m]
      omega
    rw [Nat.cast_sub hjm]
    push_cast
    ring
  rw [hrewrite]
  exact mrz_kr_poly_sum p m a

/-- Alternating power sum: `1` at even limits `2 * m` and `0` at odd limits `2 * m + 1`. -/
theorem mrzAltPowerSum_even_and_odd (m : ℕ) :
    mrzAltPowerSum (2 * m) = 1 ∧ mrzAltPowerSum (2 * m + 1) = 0 := by
  induction m with
  | zero =>
    dsimp only [mrzAltPowerSum]
    rw [Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  | succ k ih =>
    have heven : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have hpow_even : (-1 : ℤ) ^ (2 * (k + 1)) = 1 := by
      rw [pow_mul]
      norm_num
    have hpow_odd : (-1 : ℤ) ^ (2 * (k + 1) + 1) = -1 := by
      rw [pow_add, pow_one, hpow_even]
      norm_num
    have h1 : mrzAltPowerSum (2 * (k + 1)) = 1 := by
      dsimp only [mrzAltPowerSum]
      rw [heven, Finset.sum_range_succ]
      change mrzAltPowerSum (2 * k + 1) + (-1 : ℤ) ^ ((2 * k + 1) + 1) = 1
      rw [ih.2, ← heven, hpow_even]
      ring
    refine ⟨h1, ?_⟩
    dsimp only [mrzAltPowerSum]
    rw [Finset.sum_range_succ]
    change mrzAltPowerSum (2 * (k + 1)) + (-1 : ℤ) ^ (2 * (k + 1) + 1) = 0
    rw [h1, hpow_odd]
    ring

/-- Alternating derivative sum at odd limit `2 * m + 1` equals `-(m + 1)`. -/
theorem mrzAltDerivSum_odd (m : ℕ) :
    mrzAltDerivSum (2 * m + 1) = -((m : ℤ) + 1) := by
  induction m with
  | zero =>
    dsimp only [mrzAltDerivSum]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  | succ k ih =>
    have hpow_even : (-1 : ℤ) ^ (2 * k + 2) = 1 := by
      have heq : 2 * k + 2 = 2 * (k + 1) := by omega
      rw [heq, pow_mul]
      norm_num
    have hpow_odd : (-1 : ℤ) ^ (2 * k + 3) = -1 := by
      have heq : 2 * k + 3 = (2 * k + 2) + 1 := by omega
      rw [heq, pow_add, pow_one, hpow_even]
      norm_num
    have htop : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
    rw [htop]
    dsimp only [mrzAltDerivSum] at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, hpow_even, hpow_odd]
    push_cast
    ring

/-- Guarded inner Siegel value and derivative evaluation at odd excess $s = 2 m + 1 \ge 2 j$. -/
theorem mrzSiegelInner_odd_eval {m j : ℕ} (hj : j ≤ m) :
    mrzSiegelTermVal (2 * m + 1) (2 * j) = 0 ∧
      mrzSiegelDerivTerm (2 * m + 1) (2 * j) = (m : ℤ) - (j : ℤ) + 1 := by
  have hle : 2 * j ≤ 2 * m + 1 := by omega
  have hsub : 2 * m + 1 - 2 * j = 2 * (m - j) + 1 := by omega
  refine ⟨?_, ?_⟩
  · dsimp only [mrzSiegelTermVal]
    simp only [hle, ↓reduceIte]
    rw [hsub, (mrzAltPowerSum_even_and_odd (m - j)).2]
  · dsimp only [mrzSiegelDerivTerm]
    simp only [hle, ↓reduceIte]
    rw [hsub, mrzAltDerivSum_odd (m - j), Nat.cast_sub hj]
    ring

/-- Kudla–Rapoport Theorem 4.5 / minuscule Arithmetic Fundamental Lemma in rank $2$: when
$a + b = 2 m + 1$ is odd (nonsplit Hermitian parity), the central Siegel value vanishes and its
negative derivative at $X = 1$ equals the arithmetic intersection number `mrzKrRankTwoInt p a b`. -/
theorem mrzKrRankTwo_eq_siegelNegDeriv_of_odd {p a b m : ℕ} (hodd : a + b = 2 * m + 1) :
    mrzSiegelPolyAtOne p a b = 0 ∧
      mrzSiegelNegDerivAtOne p a b = (mrzKrRankTwoInt p a b : ℤ) := by
  refine ⟨?_, ?_⟩
  · dsimp only [mrzSiegelPolyAtOne]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    have ha : j ≤ a := le_trans (by omega) (Nat.min_le_left a b)
    have hb : j ≤ b := le_trans (by omega) (Nat.min_le_right a b)
    have hjm : j ≤ m := by omega
    rw [hodd, (mrzSiegelInner_odd_eval hjm).1, mul_zero]
  · dsimp only [mrzSiegelNegDerivAtOne, mrzKrRankTwoInt]
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [Finset.mem_range] at hj
    have ha : j ≤ a := le_trans (by omega) (Nat.min_le_left a b)
    have hb : j ≤ b := le_trans (by omega) (Nat.min_le_right a b)
    have hjm : j ≤ m := by omega
    rw [hodd, (mrzSiegelInner_odd_eval hjm).1, (mrzSiegelInner_odd_eval hjm).2]
    have hdiv : mrzDivisorMult (2 * m + 1) (2 * j) = m - j + 1 := by
      dsimp only [mrzDivisorMult]
      have hle : 2 * j ≤ 2 * m + 1 := by omega
      simp only [hle, ↓reduceIte]
      omega
    rw [hdiv, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_sub hjm]
    ring

/-- Special divisor cycle vector in the finite vertex-stratum Chow group `ι → ℤ`. -/
def mrzSpecialCycleVec {ι : Type*} (d : ι → ℕ) (valX : ℕ) : ι → ℤ :=
  fun i ↦ (mrzDivisorMult valX (d i) : ℤ)

/-- Balloon component cycle vector in the finite vertex-stratum Chow group `ι → ℤ`. -/
def mrzBalloonCycleVec {ι : Type*} (d : ι → ℕ) (valX : ℕ) : ι → ℤ :=
  fun i ↦ (mrzBalloonMult valX (d i) : ℤ)

/-- Ground component cycle vector in the finite vertex-stratum Chow group `ι → ℤ`. -/
def mrzGroundCycleVec {ι : Type*} (d : ι → ℕ) (valX : ℕ) : ι → ℤ :=
  fun i ↦ (mrzGroundMult valX (d i) : ℤ)

/-- Degree / intersection linear functional `(ι → ℤ) →ₗ[ℤ] ℤ` against stratum weights `w`. -/
def mrzCycleLinearEval {ι : Type*} [Fintype ι] (w : ι → ℤ) : (ι → ℤ) →ₗ[ℤ] ℤ where
  toFun Z := ∑ i : ι, w i * Z i
  map_add' Z₁ Z₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    dsimp only [Pi.add_apply]
    ring
  map_smul' c Z := by
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring

/-- Cycle-level balloon–ground decomposition and step-$2$ isolation of the reduced balloon cycle
in `ι → ℤ`. -/
theorem mrzSpecialCycleVec_decomp_and_step {ι : Type*} (d : ι → ℕ) (valX : ℕ) :
    mrzSpecialCycleVec d valX = mrzBalloonCycleVec d valX + mrzGroundCycleVec d valX ∧
      mrzSpecialCycleVec d (valX + 2) - mrzSpecialCycleVec d valX =
        mrzBalloonCycleVec d (valX + 2) := by
  refine ⟨?_, ?_⟩
  · funext i
    dsimp only [mrzSpecialCycleVec, mrzBalloonCycleVec, mrzGroundCycleVec, Pi.add_apply]
    rw [mrzDivisorMult_eq_balloon_add_ground, Nat.cast_add]
  · funext i
    dsimp only [mrzSpecialCycleVec, mrzBalloonCycleVec, Pi.sub_apply]
    exact (mrzDivisorMult_step_two_diff_int valX (d i)).1

/-- Linear-form degree evaluation commutes with balloon–ground decomposition and isolates the
weighted reduced fundamental cycle under a $+2$ valuation shift. -/
theorem mrzCycleLinearEval_decomp_and_step {ι : Type*} [Fintype ι]
    (w : ι → ℤ) (d : ι → ℕ) (valX : ℕ) :
    mrzCycleLinearEval w (mrzSpecialCycleVec d valX) =
      mrzCycleLinearEval w (mrzBalloonCycleVec d valX) +
        mrzCycleLinearEval w (mrzGroundCycleVec d valX) ∧
      mrzCycleLinearEval w (mrzSpecialCycleVec d (valX + 2)) -
          mrzCycleLinearEval w (mrzSpecialCycleVec d valX) =
        mrzCycleLinearEval w (mrzBalloonCycleVec d (valX + 2)) := by
  have h := mrzSpecialCycleVec_decomp_and_step d valX
  refine ⟨?_, ?_⟩
  · rw [h.1, map_add]
  · rw [← map_sub, h.2]

/-! ### 5. Closed multi-prime ground producers and hypothesis-sharpness counterexamples -/

/-- Ground unramified unitary place at $p = 3$ and Hermitian dimension $n = 3$. -/
def mrzPlaceThree : MrzUnitaryPlace := { primeShift := 0, rankShift := 1 }

/-- Ground unramified unitary place at $p = 5$ and Hermitian dimension $n = 3$. -/
def mrzPlaceFive : MrzUnitaryPlace := { primeShift := 1, rankShift := 1 }

/-- Ground unramified unitary place at $p = 7$ and Hermitian dimension $n = 4$. -/
def mrzPlaceSeven : MrzUnitaryPlace := { primeShift := 2, rankShift := 2 }

/-- Ground special-vector configuration `(valX, btDist) = (6, 2)` of multiplicity `3`. -/
def mrzBalloonSixTwo : MrzBalloonVector := { valX := 6, btDist := 2 }

/-- Ground special-vector configuration `(valX, btDist) = (5, 2)` of multiplicity `2`. -/
def mrzBalloonFiveTwo : MrzBalloonVector := { valX := 5, btDist := 2 }

/-- Ground boundary configuration `(valX, btDist) = (2, 2)` of multiplicity `1`. -/
def mrzBalloonTwoTwo : MrzBalloonVector := { valX := 2, btDist := 2 }

/-- Concrete Bruhat–Tits shell distances `(0, 1, 2)` on `Fin 3`. -/
def mrzSliceDists3 : Fin 3 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | _ => 2

/-- Concrete $p = 3$ Bruhat–Tits sphere weights `(1, 4, 12)` on `Fin 3`. -/
def mrzSliceWeightsP3 : Fin 3 → ℤ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 4
  | _ => 12

/-- Closed verification of residue prime $3$, Fermat Hermitian curve point count $28$, Bruhat–Tits
tree valence $4$, and maximal curve genus $3$ at `mrzPlaceThree`. -/
theorem mrzPlaceThree_invariants :
    mrzResiduePrime mrzPlaceThree = 3 ∧ mrzHermCurvePts mrzPlaceThree = 28 ∧
      mrzBtTreeValence mrzPlaceThree = 4 ∧ mrzHermCurveGenus mrzPlaceThree = 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Closed verification of residue prime $5$, Fermat Hermitian curve point count $126$, Bruhat–Tits
tree valence $6$, and maximal curve genus $10$ at `mrzPlaceFive`. -/
theorem mrzPlaceFive_invariants :
    mrzResiduePrime mrzPlaceFive = 5 ∧ mrzHermCurvePts mrzPlaceFive = 126 ∧
      mrzBtTreeValence mrzPlaceFive = 6 ∧ mrzHermCurveGenus mrzPlaceFive = 10 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Closed verification of residue prime $7$, Fermat Hermitian curve point count $344$, Bruhat–Tits
tree valence $8$, and quadratic residue cardinality $49$ at `mrzPlaceSeven`. -/
theorem mrzPlaceSeven_invariants :
    mrzResiduePrime mrzPlaceSeven = 7 ∧ mrzHermCurvePts mrzPlaceSeven = 344 ∧
      mrzBtTreeValence mrzPlaceSeven = 8 ∧ mrzQuadCard mrzPlaceSeven = 49 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Closed divisor multiplicities at `(6, 2) -> 3`, `(5, 2) -> 2`, and `(2, 2) -> 1`. -/
theorem mrzBalloonVectors_mult_eval :
    mrzVectorMult mrzBalloonSixTwo = 3 ∧ mrzVectorMult mrzBalloonFiveTwo = 2 ∧
      mrzVectorMult mrzBalloonTwoTwo = 1 :=
  ⟨rfl, rfl, rfl⟩

/-- Closed weighted tree degrees and rank-$2$ Kudla–Rapoport intersection numbers at $p = 3, 5, 7$,
and agreement with the `Fin 3 → ℤ` linear-form cycle evaluation at `(p, valX) = (3, 2)`. -/
theorem mrzGroundTreeAndKr_eval :
    mrzTreeDivisorDeg 3 2 = 18 ∧ mrzTreeDivisorDeg 5 2 = 38 ∧
      mrzKrRankTwoInt 7 1 2 = 9 ∧
      mrzCycleLinearEval mrzSliceWeightsP3 (mrzSpecialCycleVec mrzSliceDists3 2) = 18 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [mrzTreeDivisorDeg]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    dsimp only [mrzBtSphereCard, mrzDivisorMult]
    norm_num
  · dsimp only [mrzTreeDivisorDeg]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    dsimp only [mrzBtSphereCard, mrzDivisorMult]
    norm_num
  · dsimp only [mrzKrRankTwoInt]
    rw [show min 1 2 = 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
    dsimp only [mrzDivisorMult]
    norm_num
  · change ∑ i : Fin 3, mrzSliceWeightsP3 i * mrzSpecialCycleVec mrzSliceDists3 2 i = 18
    rw [Fin.sum_univ_three]
    dsimp only [mrzSpecialCycleVec, mrzDivisorMult]
    rw [show mrzSliceWeightsP3 0 = 1 from rfl, show mrzSliceWeightsP3 1 = 4 from rfl,
      show mrzSliceWeightsP3 2 = 12 from rfl, show mrzSliceDists3 0 = 0 from rfl,
      show mrzSliceDists3 1 = 1 from rfl, show mrzSliceDists3 2 = 2 from rfl]
    norm_num

/-- Sharpness 1 (outside-ball vanishing and failure of unguarded $+2$ increment): when
`valX < btDist`, `mrzDivisorMult valX btDist = 0`, and at `(valX, btDist) = (0, 3)` the step-$2$
increment `mrzDivisorMult (valX + 2) btDist = mrzDivisorMult valX btDist + 1` fails. -/
theorem sharpness_mrz_outside_ball_vanishes {valX btDist : ℕ} (h : valX < btDist) :
    mrzDivisorMult valX btDist = 0 ∧ mrzBalloonMult valX btDist = 0 ∧
      mrzGroundMult valX btDist = 0 ∧ mrzDivisorMult 2 3 ≠ mrzDivisorMult 0 3 + 1 := by
  have h1 : ¬ btDist ≤ valX := by omega
  have h2 : ¬ btDist + 2 ≤ valX := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [mrzDivisorMult]
    simp only [h1, ↓reduceIte]
  · dsimp only [mrzBalloonMult]
    simp only [h1, ↓reduceIte]
  · dsimp only [mrzGroundMult, mrzDivisorMult]
    simp only [h2, ↓reduceIte]
  · dsimp only [mrzDivisorMult]
    norm_num

/-- Sharpness 2 (necessity of the $+1$ shift at the balloon boundary): the unshifted floor
`(valX - btDist) / 2` vanishes on both outermost shells `valX = d` and `valX = d + 1`, missing the
nonempty reduced special divisor stratum of multiplicity `1`. -/
theorem sharpness_mrz_unshifted_floor_bdry (d : ℕ) :
    mrzUnshiftedFloor d d = 0 ∧ mrzUnshiftedFloor (d + 1) d = 0 ∧
      mrzUnshiftedFloor d d ≠ mrzDivisorMult d d ∧
      mrzUnshiftedFloor (d + 1) d ≠ mrzDivisorMult (d + 1) d := by
  have hd1 : d ≤ d + 1 := by omega
  have hu0 : mrzUnshiftedFloor d d = 0 := by
    dsimp only [mrzUnshiftedFloor]
    simp only [le_refl, ↓reduceIte]
    omega
  have hu1 : mrzUnshiftedFloor (d + 1) d = 0 := by
    dsimp only [mrzUnshiftedFloor]
    simp only [hd1, ↓reduceIte]
    omega
  refine ⟨hu0, hu1, ?_, ?_⟩
  · rw [hu0, mrzDivisorMult_diag]
    omega
  · rw [hu1, mrzDivisorMult_succ_diag]
    omega

/-- Sharpness 3 (odd valuation step produces zero multiplicity increment): advancing `valX` by `1`
from `d` to `d + 1` leaves `mrzDivisorMult` equal to `1`, whereas advancing by `2` increments it to
`2`, reflecting the index-$2$ norm valuation image of the unramified extension $E / F$. -/
theorem sharpness_mrz_odd_step_no_increment (d : ℕ) :
    mrzDivisorMult (d + 1) d = mrzDivisorMult d d ∧ mrzDivisorMult d d = 1 ∧
      mrzDivisorMult (d + 2) d = 2 ∧ mrzDivisorMult (d + 1) d ≠ mrzDivisorMult (d + 2) d := by
  have hd2 : mrzDivisorMult (d + 2) d = 2 := by
    have hstep := mrzDivisorMult_add_two (le_rfl : d ≤ d)
    rw [mrzDivisorMult_diag] at hstep
    exact hstep
  refine ⟨?_, mrzDivisorMult_diag d, hd2, ?_⟩
  · rw [mrzDivisorMult_succ_diag, mrzDivisorMult_diag]
  · rw [mrzDivisorMult_succ_diag, hd2]
    omega

/-- Sharpness 4 (non-minuscule coweight rank and determinant jump): minuscule coweights $(1, 0, 0)$
and $(-1, 0, 0)$ have quadratic norm $1$, whereas non-minuscule $(2, 0, 0)$ jumps to norm $4$ and
raises the elementary-divisor determinant from $\varpi$ to $\varpi^2$. -/
theorem sharpness_mrz_nonminuscule_rank_jump :
    mrzCoweightNormSq3 mrzMinusculeCoweight3 = 1 ∧
      mrzCoweightNormSq3 mrzDualMinusculeCoweight3 = 1 ∧
      mrzCoweightNormSq3 mrzNonminusculeCoweight3 = 4 ∧
      (mrzNonminusculeLatOp3 (3 : ℤ)).det ≠ (mrzMinusculeLatOp3 (3 : ℤ)).det := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  have hnon := (mrzDiagHerm3_det_and_trace ((3 : ℤ) ^ 2) 1 1).1
  have hmin := (mrzMinusculeLatOp3_det_and_type3 (3 : ℤ)).1
  dsimp only [mrzNonminusculeLatOp3]
  rw [hnon, hmin]
  norm_num

/-- Sharpness 5 (coherent even valuation parity fails central Siegel vanishing): when $a + b$ is
even rather than odd, `mrzSiegelPolyAtOne` is strictly positive ($1$ at $(0, 0)$ and $p + 1$ at
$(1, 1)$), so central vanishing fails outside the nonsplit odd-valuation parity. -/
theorem sharpness_mrz_even_siegel_nonvanish (P : MrzUnitaryPlace) :
    mrzSiegelPolyAtOne (mrzResiduePrime P) 0 0 = 1 ∧
      mrzSiegelPolyAtOne (mrzResiduePrime P) 1 1 = (mrzResiduePrime P : ℤ) + 1 ∧
      mrzSiegelPolyAtOne (mrzResiduePrime P) 1 1 ≠ 0 := by
  have hp := (mrzResiduePrime_odd_and_bounds P).1
  have h00 : mrzSiegelPolyAtOne (mrzResiduePrime P) 0 0 = 1 := by
    dsimp only [mrzSiegelPolyAtOne]
    rw [show min 0 0 = 0 from rfl, Finset.sum_range_one]
    dsimp only [mrzSiegelTermVal, mrzAltPowerSum]
    simp
  have h11 : mrzSiegelPolyAtOne (mrzResiduePrime P) 1 1 = (mrzResiduePrime P : ℤ) + 1 := by
    dsimp only [mrzSiegelPolyAtOne]
    rw [show min 1 1 = 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
    have ht0 : mrzSiegelTermVal 2 0 = 1 := (mrzAltPowerSum_even_and_odd 1).1
    have ht2 : mrzSiegelTermVal 2 2 = 1 := (mrzAltPowerSum_even_and_odd 0).1
    rw [ht0, ht2]
    ring
  refine ⟨h00, h11, ?_⟩
  rw [h11]
  omega

end AlgebraicGeometry.ArakelovGeometry.MinusculeRzCycle
