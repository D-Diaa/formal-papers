module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Tactic.Ring

/-!
# Verschiebung Determinant Hasse Invariants, Ordinary Unit Criteria, and Canonical Power Lifts

This module develops the algebraic theory of the characteristic-$p$ Verschiebung matrix twist, the
weight-$(p - 1)$ Hasse determinant invariant, split unitary PEL bidegree-$(p - 1, p - 1)$ block
factorization, inert-prime two-step $V^2$ block diagonalization of weight $p^2 - 1$, the ordinary
locus unit and linear-bijectivity criteria, Igusa identity fiber normalization, and Katz--Hida
canonical $p^{n - 1}$-power lifting modulo $p^n$ (Katz 1973, Section 2.1, Hida 2004, Sections
6.3.2 and 8.1.4, Lan 2013, Sections 6.3 and 7.3).

## Main declarations

* `HasseLocusUnit.frobMatrix`, `HasseLocusUnit.frobUnit`,
  `HasseLocusUnit.verschiebungBasisChange`, `HasseLocusUnit.hasseDet`,
  `HasseLocusUnit.det_frobMatrix`, `HasseLocusUnit.hasseDet_verschiebungBasisChange`:
  entrywise Frobenius matrix base change, semilinear Verschiebung basis-change conjugation, the
  Hasse determinant, and its exact weight-$(p - 1)$ transformation law.
* `HasseLocusUnit.splitPelMatrix`, `HasseLocusUnit.blockDiagUnit`,
  `HasseLocusUnit.hasseDet_splitPelMatrix`, `HasseLocusUnit.verschiebungTwoStep`,
  `HasseLocusUnit.inertSwitchedMatrix`, `HasseLocusUnit.inertSwitchedUnit`,
  `HasseLocusUnit.inertTwoStepHasseDet`:
  split PEL $(a, b)$ bidegree-$(p - 1, p - 1)$ Hasse factorization and inert-prime switched
  Frobenius two-step $V^2$ block diagonalization of weight $p^2 - 1$.
* `HasseLocusUnit.IsOrdinaryVerschiebung`, `HasseLocusUnit.isUnit_hasseDet_iff_isUnit_matrix`,
  `HasseLocusUnit.isOrdinaryVerschiebung_iff`, `HasseLocusUnit.isOrdinaryVerschiebung_one`:
  ordinary Verschiebung matrix criterion via Hasse determinant invertibility and linear-map
  bijectivity, together with identity trivialization on the Igusa fiber.
* `HasseLocusUnit.canonicalHasseLiftPow`, `HasseLocusUnit.pow_prime_sub_mem_span_pow_succ`,
  `HasseLocusUnit.canonicalHasseLiftPow_sub_mem_span_pow`,
  `HasseLocusUnit.exists_mod_p_lifts_ne_before_power`:
  binomial $p$-adic congruence lifting, Katz--Hida canonical $p^{n - 1}$-power lift uniqueness
  modulo $p^n$, Igusa normalization $\tilde{h}^{p^{n - 1}} = 1$, and concrete mod-$5$ and mod-$25$
  ordinary, supersingular, and lift-sharpness witnesses.
-/

@[expose] public section

namespace UnitaryShimura.OrdinaryIgusaTrivialization.HasseLocusUnit

/-! ### Semilinear Verschiebung Twists and Weight-`(p - 1)` Hasse Transformation -/

section FrobeniusMatrixAndTwist

/-- Entrywise Frobenius base change $M \mapsto M^{(p)}$ of a square matrix over a commutative ring
$R_1$ of prime characteristic $p$, defined by applying the Frobenius ring endomorphism
`frobenius R₁ p` to every entry. -/
def frobMatrix {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p] {ι : Type*}
    (M : Matrix ι ι R₁) : Matrix ι ι R₁ :=
  M.map (frobenius R₁ p)

@[scoped simp]
theorem frobMatrix_apply {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p]
    {ι : Type*} (M : Matrix ι ι R₁) (i j : ι) :
    frobMatrix p M i j = M i j ^ p :=
  rfl

/-- Agreement between `frobMatrix p` and the ring-homomorphism matrix map induced by
`frobenius R₁ p`. -/
theorem frobMatrix_eq_mapMatrix {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R₁) :
    frobMatrix p M = (frobenius R₁ p).mapMatrix M := by
  ext i j
  rfl

@[scoped simp]
theorem frobMatrix_zero {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p]
    {ι : Type*} :
    frobMatrix p (0 : Matrix ι ι R₁) = 0 := by
  ext i j
  exact map_zero (frobenius R₁ p)

@[scoped simp]
theorem frobMatrix_one {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p]
    {ι : Type*} [DecidableEq ι] :
    frobMatrix p (1 : Matrix ι ι R₁) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [frobMatrix_apply, Matrix.one_apply_eq, one_pow]
  · simp only [frobMatrix_apply, Matrix.one_apply_ne hij, zero_pow (Fact.out : p.Prime).ne_zero]

/-- Entrywise Frobenius base change preserves matrix addition. -/
theorem frobMatrix_add {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p]
    {ι : Type*} (M N : Matrix ι ι R₁) :
    frobMatrix p (M + N) = frobMatrix p M + frobMatrix p N := by
  ext i j
  exact map_add (frobenius R₁ p) (M i j) (N i j)

/-- Entrywise Frobenius base change preserves matrix subtraction. -/
theorem frobMatrix_sub {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p]
    {ι : Type*} (M N : Matrix ι ι R₁) :
    frobMatrix p (M - N) = frobMatrix p M - frobMatrix p N := by
  ext i j
  exact map_sub (frobenius R₁ p) (M i j) (N i j)

/-- Entrywise Frobenius base change preserves matrix multiplication. -/
theorem frobMatrix_mul {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p]
    {ι : Type*} [Fintype ι] (M N : Matrix ι ι R₁) :
    frobMatrix p (M * N) = frobMatrix p M * frobMatrix p N := by
  ext i k
  change frobenius R₁ p (∑ j : ι, M i j * N j k) = ∑ j : ι, M i j ^ p * N j k ^ p
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact map_mul (frobenius R₁ p) (M i j) (N j k)

/-- The determinant of the Frobenius-twisted matrix $M^{(p)}$ equals $(\det M)^p$. -/
theorem det_frobMatrix {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R₁) :
    (frobMatrix p M).det = M.det ^ p := by
  rw [frobMatrix_eq_mapMatrix, ← (frobenius R₁ p).map_det M, frobenius_def]

/-- Iterating `frobMatrix p` twice raises the matrix determinant to the $p^2$-th power. -/
theorem det_frobMatrix_frobMatrix {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R₁) :
    (frobMatrix p (frobMatrix p M)).det = M.det ^ (p ^ 2) := by
  rw [det_frobMatrix, det_frobMatrix, ← pow_mul, sq]

/-- Frobenius base change of an invertible matrix unit $g \in \mathrm{GL}_\iota(R_1)$, producing
the invertible matrix unit $g^{(p)} \in \mathrm{GL}_\iota(R_1)$ with inverse $(g^{-1})^{(p)}$. -/
def frobUnit {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι R₁)ˣ) : (Matrix ι ι R₁)ˣ where
  val := frobMatrix p (g : Matrix ι ι R₁)
  inv := frobMatrix p (↑g⁻¹ : Matrix ι ι R₁)
  val_inv := by
    rw [← frobMatrix_mul, Units.mul_inv, frobMatrix_one]
  inv_val := by
    rw [← frobMatrix_mul, Units.inv_mul, frobMatrix_one]

/-- Coercion of `frobUnit p g` to `Matrix ι ι R₁`. -/
theorem val_frobUnit {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι R₁)ˣ) :
    ((frobUnit p g : (Matrix ι ι R₁)ˣ) : Matrix ι ι R₁) = frobMatrix p (g : Matrix ι ι R₁) :=
  rfl

/-- Coercion of `(frobUnit p g)⁻¹` to `Matrix ι ι R₁`. -/
theorem val_inv_frobUnit {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι R₁)ˣ) :
    ((↑(frobUnit p g)⁻¹ : Matrix ι ι R₁)) = frobMatrix p (↑g⁻¹ : Matrix ι ι R₁) :=
  rfl

/-- `frobUnit p` preserves the identity matrix unit. -/
theorem frobUnit_one {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p]
    {ι : Type*} [Fintype ι] [DecidableEq ι] :
    frobUnit p (1 : (Matrix ι ι R₁)ˣ) = 1 :=
  Units.ext (frobMatrix_one p)

/-- `frobUnit p` is multiplicative on $\mathrm{GL}_\iota(R_1)$. -/
theorem frobUnit_mul {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (g₁ g₂ : (Matrix ι ι R₁)ˣ) :
    frobUnit p (g₁ * g₂) = frobUnit p g₁ * frobUnit p g₂ :=
  Units.ext (frobMatrix_mul p (g₁ : Matrix ι ι R₁) (g₂ : Matrix ι ι R₁))

/-- Determinant unit of `frobUnit p g` as the $p$-th power of the determinant unit of $g$. -/
theorem det_frobUnit {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι R₁)ˣ) :
    Units.map Matrix.detMonoidHom (frobUnit p g) =
      (Units.map Matrix.detMonoidHom g) ^ p :=
  Units.ext (det_frobMatrix p (g : Matrix ι ι R₁))

/-- Semilinear Verschiebung basis-change twist $A_V \mapsto g^{-1} A_V g^{(p)}$ on $M_\iota(R_1)$
over a commutative ring $R_1$ of prime characteristic $p$. -/
def verschiebungBasisChange {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι R₁)ˣ) (A_V : Matrix ι ι R₁) :
    Matrix ι ι R₁ :=
  (↑g⁻¹ : Matrix ι ι R₁) * A_V * frobMatrix p (g : Matrix ι ι R₁)

/-- Unfolding equation for `verschiebungBasisChange`. -/
theorem verschiebungBasisChange_def {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι R₁)ˣ) (A_V : Matrix ι ι R₁) :
    verschiebungBasisChange p g A_V =
      (↑g⁻¹ : Matrix ι ι R₁) * A_V * frobMatrix p (g : Matrix ι ι R₁) :=
  rfl

@[scoped simp]
theorem verschiebungBasisChange_one {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A_V : Matrix ι ι R₁) :
    verschiebungBasisChange p 1 A_V = A_V := by
  rw [verschiebungBasisChange_def, inv_one, Units.val_one, frobMatrix_one, one_mul, mul_one]

@[scoped simp]
theorem verschiebungBasisChange_zero {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime]
    [CharP R₁ p] {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι R₁)ˣ) :
    verschiebungBasisChange p g 0 = 0 := by
  rw [verschiebungBasisChange_def, mul_zero, zero_mul]

/-- Additivity of the Verschiebung basis-change twist in the matrix argument $A_V$. -/
theorem verschiebungBasisChange_add {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι R₁)ˣ) (A_V B_V : Matrix ι ι R₁) :
    verschiebungBasisChange p g (A_V + B_V) =
      verschiebungBasisChange p g A_V + verschiebungBasisChange p g B_V := by
  rw [verschiebungBasisChange_def, verschiebungBasisChange_def, verschiebungBasisChange_def]
  rw [mul_add, add_mul]

/-- Compatibility of the Verschiebung basis-change twist with matrix subtraction. -/
theorem verschiebungBasisChange_sub {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι R₁)ˣ) (A_V B_V : Matrix ι ι R₁) :
    verschiebungBasisChange p g (A_V - B_V) =
      verschiebungBasisChange p g A_V - verschiebungBasisChange p g B_V := by
  rw [verschiebungBasisChange_def, verschiebungBasisChange_def, verschiebungBasisChange_def]
  rw [mul_sub, sub_mul]

/-- Contravariant composition law for the Verschiebung basis-change twist: twisting by $g_1 g_2$
equals twisting first by $g_1$ and then by $g_2$. -/
theorem verschiebungBasisChange_mul {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (g₁ g₂ : (Matrix ι ι R₁)ˣ) (A_V : Matrix ι ι R₁) :
    verschiebungBasisChange p (g₁ * g₂) A_V =
      verschiebungBasisChange p g₂ (verschiebungBasisChange p g₁ A_V) := by
  rw [verschiebungBasisChange_def, verschiebungBasisChange_def, verschiebungBasisChange_def]
  rw [mul_inv_rev, Units.val_mul, Units.val_mul, frobMatrix_mul]
  simp only [mul_assoc]

/-- Left inverse cancellation for `verschiebungBasisChange` under $g$ followed by $g^{-1}$. -/
theorem verschiebungBasisChange_inv_cancel_left {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime]
    [CharP R₁ p] {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι R₁)ˣ)
    (A_V : Matrix ι ι R₁) :
    verschiebungBasisChange p g⁻¹ (verschiebungBasisChange p g A_V) = A_V := by
  rw [← verschiebungBasisChange_mul, mul_inv_cancel, verschiebungBasisChange_one]

/-- Right inverse cancellation for `verschiebungBasisChange` under $g^{-1}$ followed by $g$. -/
theorem verschiebungBasisChange_inv_cancel_right {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime]
    [CharP R₁ p] {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι R₁)ˣ)
    (A_V : Matrix ι ι R₁) :
    verschiebungBasisChange p g (verschiebungBasisChange p g⁻¹ A_V) = A_V := by
  rw [← verschiebungBasisChange_mul, inv_mul_cancel, verschiebungBasisChange_one]

/-- Injectivity of `verschiebungBasisChange p g` for every basis-change unit $g$. -/
theorem verschiebungBasisChange_injective {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime]
    [CharP R₁ p] {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι R₁)ˣ) :
    Function.Injective (verschiebungBasisChange p g) := by
  intro A₁ A₂ hEq
  have hInv := congrArg (verschiebungBasisChange p g⁻¹) hEq
  rwa [verschiebungBasisChange_inv_cancel_left, verschiebungBasisChange_inv_cancel_left] at hInv

/-- The Hasse determinant $\det(A_V) \in R$ of a Verschiebung matrix $A_V \in M_\iota(R)$. -/
def hasseDet {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A_V : Matrix ι ι R) : R :=
  A_V.det

@[scoped simp]
theorem hasseDet_def {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A_V : Matrix ι ι R) :
    hasseDet A_V = A_V.det :=
  rfl

/-- On the Igusa fiber where the Verschiebung matrix is trivialized to the identity matrix, the
Hasse determinant equals $1$. -/
theorem hasseDet_one {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] :
    hasseDet (1 : Matrix ι ι R) = 1 :=
  Matrix.det_one

/-- Multiplicativity of `hasseDet` under matrix multiplication. -/
theorem hasseDet_mul {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A_V B_V : Matrix ι ι R) :
    hasseDet (A_V * B_V) = hasseDet A_V * hasseDet B_V :=
  Matrix.det_mul A_V B_V

/-- Hasse determinant of a Frobenius-twisted matrix: $\det(A_V^{(p)}) = \det(A_V)^p$. -/
theorem hasseDet_frobMatrix {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A_V : Matrix ι ι R₁) :
    hasseDet (frobMatrix p A_V) = hasseDet A_V ^ p :=
  det_frobMatrix p A_V

/-- Characteristic-$p$ weight-$(p - 1)$ Hasse transformation law: under a basis change
$g \in \mathrm{GL}_\iota(R_1)$, the Hasse determinant transforms by the $(p - 1)$-st power of the
determinant unit character $\det(g) \in R_1^\times$. -/
theorem hasseDet_verschiebungBasisChange {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime]
    [CharP R₁ p] {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι R₁)ˣ)
    (A_V : Matrix ι ι R₁) :
    hasseDet (verschiebungBasisChange p g A_V) =
      (((Units.map Matrix.detMonoidHom g : R₁ˣ) ^ (p - 1) : R₁ˣ) : R₁) * hasseDet A_V := by
  let u : R₁ˣ := Units.map Matrix.detMonoidHom g
  have hp1 : 1 + (p - 1) = p := Nat.add_sub_of_le (Fact.out : p.Prime).one_lt.le
  have hu_val : (u : R₁) = (g : Matrix ι ι R₁).det := rfl
  have hu_inv : (↑u⁻¹ : R₁) = (↑g⁻¹ : Matrix ι ι R₁).det := rfl
  have hu_pow : (↑u⁻¹ : R₁) * (u : R₁) ^ p = ((u ^ (p - 1) : R₁ˣ) : R₁) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    conv_lhs => rw [← hp1]
    rw [pow_add, pow_one, inv_mul_cancel_left]
  rw [hasseDet_def, hasseDet_def, verschiebungBasisChange_def]
  rw [Matrix.det_mul, Matrix.det_mul, det_frobMatrix, ← hu_val, ← hu_inv]
  calc
    (↑u⁻¹ : R₁) * A_V.det * (u : R₁) ^ p
        = ((↑u⁻¹ : R₁) * (u : R₁) ^ p) * A_V.det := by ring
    _ = ((u ^ (p - 1) : R₁ˣ) : R₁) * A_V.det := by rw [hu_pow]

/-- Polynomial determinant form of the characteristic-$p$ weight-$(p - 1)$ Hasse transformation
law: $\mathrm{hasseDet}(g^{-1} A_V g^{(p)}) = (\det g)^{p - 1} \mathrm{hasseDet}(A_V)$. -/
theorem hasseDet_verschiebungBasisChange_det_pow {R₁ : Type*} [CommRing R₁] (p : ℕ)
    [Fact p.Prime] [CharP R₁ p] {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι R₁)ˣ)
    (A_V : Matrix ι ι R₁) :
    hasseDet (verschiebungBasisChange p g A_V) =
      (g : Matrix ι ι R₁).det ^ (p - 1) * hasseDet A_V := by
  rw [hasseDet_verschiebungBasisChange, Units.val_pow_eq_pow_val]
  rfl

/-- $\mathrm{SL}_\iota(R_1)$-invariance of the Hasse determinant: if $\det(g) = 1$, then
`verschiebungBasisChange p g` leaves `hasseDet A_V` unchanged. -/
theorem hasseDet_verschiebungBasisChange_eq_of_det_eq_one {R₁ : Type*} [CommRing R₁] (p : ℕ)
    [Fact p.Prime] [CharP R₁ p] {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι R₁)ˣ)
    (hg : (g : Matrix ι ι R₁).det = 1) (A_V : Matrix ι ι R₁) :
    hasseDet (verschiebungBasisChange p g A_V) = hasseDet A_V := by
  rw [hasseDet_verschiebungBasisChange_det_pow, hg, one_pow, one_mul]

/-- Parallel scalar weight $d(p - 1)$ under scalar basis homotheties $c \cdot I_d \in
\mathrm{GL}_d(R_1)$ for $c \in R_1^\times$. -/
theorem hasseDet_verschiebungBasisChange_scalar {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime]
    [CharP R₁ p] {d : ℕ} (c : R₁ˣ) (A_V : Matrix (Fin d) (Fin d) R₁) :
    hasseDet (verschiebungBasisChange p (Units.map (Matrix.scalar (Fin d)).toMonoidHom c) A_V) =
      (c : R₁) ^ (d * (p - 1)) * hasseDet A_V := by
  rw [hasseDet_verschiebungBasisChange_det_pow]
  have hscal :
      ((Units.map (Matrix.scalar (Fin d)).toMonoidHom c : (Matrix (Fin d) (Fin d) R₁)ˣ) :
        Matrix (Fin d) (Fin d) R₁) = Matrix.diagonal (fun _ : Fin d ↦ (c : R₁)) := rfl
  rw [hscal, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

end FrobeniusMatrixAndTwist

/-! ### Split Unitary Bidegree Factorization and Inert Two-Step Weight `p ^ 2 - 1` -/

section SplitAndInertPELBlocks

/-- Block-diagonal Verschiebung matrix $\mathrm{diag}(A_V^+, A_V^-)$ on a disjoint-sum Hodge
decomposition $\iota^+ \oplus \iota^-$ (such as $\mathrm{Fin}\,a \oplus \mathrm{Fin}\,b$ at a
split unitary PEL prime of signature $(a, b)$). -/
def splitPelMatrix {R : Type*} [CommRing R] {ι₁ ι₂ : Type*}
    (Apos : Matrix ι₁ ι₁ R) (Aneg : Matrix ι₂ ι₂ R) : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R :=
  Matrix.fromBlocks Apos 0 0 Aneg

/-- Unfolding equation for `splitPelMatrix`. -/
theorem splitPelMatrix_def {R : Type*} [CommRing R] {ι₁ ι₂ : Type*}
    (Apos : Matrix ι₁ ι₁ R) (Aneg : Matrix ι₂ ι₂ R) :
    splitPelMatrix Apos Aneg = Matrix.fromBlocks Apos 0 0 Aneg :=
  rfl

/-- `splitPelMatrix 0 0` is the zero matrix on $\iota_1 \oplus \iota_2$. -/
theorem splitPelMatrix_zero {R : Type*} [CommRing R] {ι₁ ι₂ : Type*} :
    splitPelMatrix (0 : Matrix ι₁ ι₁ R) (0 : Matrix ι₂ ι₂ R) = 0 :=
  Matrix.fromBlocks_zero

/-- `splitPelMatrix 1 1` is the identity matrix on $\iota_1 \oplus \iota_2$. -/
theorem splitPelMatrix_one {R : Type*} [CommRing R] {ι₁ ι₂ : Type*} [DecidableEq ι₁]
    [DecidableEq ι₂] :
    splitPelMatrix (1 : Matrix ι₁ ι₁ R) (1 : Matrix ι₂ ι₂ R) = 1 :=
  Matrix.fromBlocks_one

/-- Componentwise multiplication law for block-diagonal split PEL matrices. -/
theorem splitPelMatrix_mul {R : Type*} [CommRing R] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (Apos Bpos : Matrix ι₁ ι₁ R) (Aneg Bneg : Matrix ι₂ ι₂ R) :
    splitPelMatrix Apos Aneg * splitPelMatrix Bpos Bneg =
      splitPelMatrix (Apos * Bpos) (Aneg * Bneg) := by
  rw [splitPelMatrix_def, splitPelMatrix_def, splitPelMatrix_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

/-- Frobenius base change distributes across `splitPelMatrix`. -/
theorem frobMatrix_splitPelMatrix {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p]
    {ι₁ ι₂ : Type*} (Apos : Matrix ι₁ ι₁ R₁) (Aneg : Matrix ι₂ ι₂ R₁) :
    frobMatrix p (splitPelMatrix Apos Aneg) =
      splitPelMatrix (frobMatrix p Apos) (frobMatrix p Aneg) := by
  ext i j
  rcases i with i | i
  · rcases j with j | j
    · rfl
    · exact zero_pow (Fact.out : p.Prime).ne_zero
  · rcases j with j | j
    · exact zero_pow (Fact.out : p.Prime).ne_zero
    · rfl

/-- Block-diagonal Levi basis-change unit $\mathrm{diag}(g_1, g_2) \in \mathrm{GL}_{\iota_1 \oplus
\iota_2}(R)$ constructed from $(g_1, g_2) \in \mathrm{GL}_{\iota_1}(R) \times
\mathrm{GL}_{\iota_2}(R)$. -/
def blockDiagUnit {R : Type*} [CommRing R] {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (g₁ : (Matrix ι₁ ι₁ R)ˣ) (g₂ : (Matrix ι₂ ι₂ R)ˣ) :
    (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)ˣ where
  val := splitPelMatrix (g₁ : Matrix ι₁ ι₁ R) (g₂ : Matrix ι₂ ι₂ R)
  inv := splitPelMatrix (↑g₁⁻¹ : Matrix ι₁ ι₁ R) (↑g₂⁻¹ : Matrix ι₂ ι₂ R)
  val_inv := by
    rw [splitPelMatrix_mul, Units.mul_inv, Units.mul_inv, splitPelMatrix_one]
  inv_val := by
    rw [splitPelMatrix_mul, Units.inv_mul, Units.inv_mul, splitPelMatrix_one]

/-- Coercion of `blockDiagUnit g₁ g₂` to a block-diagonal matrix. -/
theorem val_blockDiagUnit {R : Type*} [CommRing R] {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (g₁ : (Matrix ι₁ ι₁ R)ˣ) (g₂ : (Matrix ι₂ ι₂ R)ˣ) :
    ((blockDiagUnit g₁ g₂ : (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)ˣ) :
      Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R) =
      splitPelMatrix (g₁ : Matrix ι₁ ι₁ R) (g₂ : Matrix ι₂ ι₂ R) :=
  rfl

/-- Coercion of `(blockDiagUnit g₁ g₂)⁻¹` to a block-diagonal matrix. -/
theorem val_inv_blockDiagUnit {R : Type*} [CommRing R] {ι₁ ι₂ : Type*} [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (g₁ : (Matrix ι₁ ι₁ R)ˣ)
    (g₂ : (Matrix ι₂ ι₂ R)ˣ) :
    ((↑(blockDiagUnit g₁ g₂)⁻¹ : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)) =
      splitPelMatrix (↑g₁⁻¹ : Matrix ι₁ ι₁ R) (↑g₂⁻¹ : Matrix ι₂ ι₂ R) :=
  rfl

/-- `blockDiagUnit 1 1` is the identity unit in $\mathrm{GL}_{\iota_1 \oplus \iota_2}(R)$. -/
theorem blockDiagUnit_one {R : Type*} [CommRing R] {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] :
    blockDiagUnit (1 : (Matrix ι₁ ι₁ R)ˣ) (1 : (Matrix ι₂ ι₂ R)ˣ) = 1 :=
  Units.ext splitPelMatrix_one

/-- Componentwise group multiplication of `blockDiagUnit`. -/
theorem blockDiagUnit_mul {R : Type*} [CommRing R] {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (g₁ h₁ : (Matrix ι₁ ι₁ R)ˣ) (g₂ h₂ : (Matrix ι₂ ι₂ R)ˣ) :
    blockDiagUnit (g₁ * h₁) (g₂ * h₂) = blockDiagUnit g₁ g₂ * blockDiagUnit h₁ h₂ :=
  Units.ext ((splitPelMatrix_mul (g₁ : Matrix ι₁ ι₁ R) (h₁ : Matrix ι₁ ι₁ R)
    (g₂ : Matrix ι₂ ι₂ R) (h₂ : Matrix ι₂ ι₂ R)).symm)

/-- Determinant factorization for `splitPelMatrix`: $\mathrm{hasseDet}(\mathrm{diag}(A_V^+, A_V^-))
= \mathrm{hasseDet}(A_V^+) \cdot \mathrm{hasseDet}(A_V^-)$. -/
theorem hasseDet_splitPelMatrix {R : Type*} [CommRing R] {ι₁ ι₂ : Type*} [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (Apos : Matrix ι₁ ι₁ R)
    (Aneg : Matrix ι₂ ι₂ R) :
    hasseDet (splitPelMatrix Apos Aneg) = hasseDet Apos * hasseDet Aneg := by
  rw [hasseDet_def, hasseDet_def, hasseDet_def, splitPelMatrix_def]
  exact Matrix.det_fromBlocks_zero₂₁ Apos 0 Aneg

/-- Determinant unit of `blockDiagUnit g₁ g₂` factors as the product of the block determinant
units. -/
theorem det_blockDiagUnit {R : Type*} [CommRing R] {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (g₁ : (Matrix ι₁ ι₁ R)ˣ) (g₂ : (Matrix ι₂ ι₂ R)ˣ) :
    Units.map Matrix.detMonoidHom (blockDiagUnit g₁ g₂) =
      Units.map Matrix.detMonoidHom g₁ * Units.map Matrix.detMonoidHom g₂ :=
  Units.ext (hasseDet_splitPelMatrix (g₁ : Matrix ι₁ ι₁ R) (g₂ : Matrix ι₂ ι₂ R))

/-- Componentwise decoupling of the Verschiebung basis-change twist on a block-diagonal split PEL
matrix under a Levi basis change $(g^+, g^-)$. -/
theorem verschiebungBasisChange_splitPelMatrix {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime]
    [CharP R₁ p] {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (gpos : (Matrix ι₁ ι₁ R₁)ˣ) (gneg : (Matrix ι₂ ι₂ R₁)ˣ)
    (Apos : Matrix ι₁ ι₁ R₁) (Aneg : Matrix ι₂ ι₂ R₁) :
    verschiebungBasisChange p (blockDiagUnit gpos gneg) (splitPelMatrix Apos Aneg) =
      splitPelMatrix (verschiebungBasisChange p gpos Apos)
        (verschiebungBasisChange p gneg Aneg) := by
  rw [verschiebungBasisChange_def, val_inv_blockDiagUnit, val_blockDiagUnit]
  rw [frobMatrix_splitPelMatrix, splitPelMatrix_mul, splitPelMatrix_mul]
  rfl

/-- Split PEL bidegree-$(p - 1, p - 1)$ Hasse transformation law: under $(g^+, g^-) \in
\mathrm{GL}_{\iota_1}(R_1) \times \mathrm{GL}_{\iota_2}(R_1)$, the Hasse determinant of
$\mathrm{diag}(A_V^+, A_V^-)$ transforms by $(\det g^+)^{p - 1} (\det g^-)^{p - 1}$. -/
theorem hasseDet_verschiebungBasisChange_splitPelMatrix {R₁ : Type*} [CommRing R₁] (p : ℕ)
    [Fact p.Prime] [CharP R₁ p] {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] (gpos : (Matrix ι₁ ι₁ R₁)ˣ) (gneg : (Matrix ι₂ ι₂ R₁)ˣ)
    (Apos : Matrix ι₁ ι₁ R₁) (Aneg : Matrix ι₂ ι₂ R₁) :
    hasseDet (verschiebungBasisChange p (blockDiagUnit gpos gneg) (splitPelMatrix Apos Aneg)) =
      (gpos : Matrix ι₁ ι₁ R₁).det ^ (p - 1) * (gneg : Matrix ι₂ ι₂ R₁).det ^ (p - 1) *
        (hasseDet Apos * hasseDet Aneg) := by
  rw [verschiebungBasisChange_splitPelMatrix, hasseDet_splitPelMatrix]
  rw [hasseDet_verschiebungBasisChange_det_pow, hasseDet_verschiebungBasisChange_det_pow]
  ring

/-- Unit criterion for a split PEL Hasse determinant: $\mathrm{hasseDet}(\mathrm{diag}(A_V^+,
A_V^-))$ is a unit if and only if both partial Hasse determinants $\mathrm{hasseDet}(A_V^+)$ and
$\mathrm{hasseDet}(A_V^-)$ are units. -/
theorem isUnit_hasseDet_splitPelMatrix_iff {R : Type*} [CommRing R] {ι₁ ι₂ : Type*} [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (Apos : Matrix ι₁ ι₁ R)
    (Aneg : Matrix ι₂ ι₂ R) :
    IsUnit (hasseDet (splitPelMatrix Apos Aneg)) ↔
      IsUnit (hasseDet Apos) ∧ IsUnit (hasseDet Aneg) := by
  rw [hasseDet_splitPelMatrix]
  exact IsUnit.mul_iff

/-- Two-step Verschiebung matrix $V_p^{[2]}(A_V) := A_V \cdot A_V^{(p)}$, representing the
composite pullback $V^* \circ (V^{(p)})^* : \omega_{A/R_1} \to \omega_{A^{(p^2)}/R_1}$. -/
def verschiebungTwoStep {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p]
    {ι : Type*} [Fintype ι] (A_V : Matrix ι ι R₁) : Matrix ι ι R₁ :=
  A_V * frobMatrix p A_V

@[scoped simp]
theorem verschiebungTwoStep_def {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p]
    {ι : Type*} [Fintype ι] (A_V : Matrix ι ι R₁) :
    verschiebungTwoStep p A_V = A_V * frobMatrix p A_V :=
  rfl

/-- Two-step Verschiebung of the identity matrix is the identity matrix. -/
theorem verschiebungTwoStep_one {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p]
    {ι : Type*} [Fintype ι] [DecidableEq ι] :
    verschiebungTwoStep p (1 : Matrix ι ι R₁) = 1 := by
  rw [verschiebungTwoStep_def, frobMatrix_one, mul_one]

/-- Hasse determinant of the two-step Verschiebung matrix equals $(\det A_V)^{p + 1}$. -/
theorem hasseDet_verschiebungTwoStep {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime]
    [CharP R₁ p] {ι : Type*} [Fintype ι] [DecidableEq ι] (A_V : Matrix ι ι R₁) :
    hasseDet (verschiebungTwoStep p A_V) = hasseDet A_V ^ (p + 1) := by
  rw [verschiebungTwoStep_def, hasseDet_mul, hasseDet_frobMatrix, ← pow_succ']

/-- Telescoping conjugation law for `verschiebungTwoStep`: under a basis change $g$, the interior
$g^{(p)} (g^{(p)})^{-1}$ cancels so $V_p^{[2]}(g^{-1} A_V g^{(p)}) = g^{-1} V_p^{[2]}(A_V)
g^{(p^2)}$. -/
theorem verschiebungTwoStep_verschiebungBasisChange {R₁ : Type*} [CommRing R₁] (p : ℕ)
    [Fact p.Prime] [CharP R₁ p] {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι R₁)ˣ)
    (A_V : Matrix ι ι R₁) :
    verschiebungTwoStep p (verschiebungBasisChange p g A_V) =
      (↑g⁻¹ : Matrix ι ι R₁) * verschiebungTwoStep p A_V *
        frobMatrix p (frobMatrix p (g : Matrix ι ι R₁)) := by
  rw [verschiebungTwoStep_def, verschiebungTwoStep_def, verschiebungBasisChange_def]
  rw [frobMatrix_mul, frobMatrix_mul]
  have hcancel :
      frobMatrix p (g : Matrix ι ι R₁) * frobMatrix p (↑g⁻¹ : Matrix ι ι R₁) = 1 := by
    rw [← frobMatrix_mul, Units.mul_inv, frobMatrix_one]
  calc
    (↑g⁻¹ : Matrix ι ι R₁) * A_V * frobMatrix p (g : Matrix ι ι R₁) *
        (frobMatrix p (↑g⁻¹ : Matrix ι ι R₁) * frobMatrix p A_V *
          frobMatrix p (frobMatrix p (g : Matrix ι ι R₁)))
        = (↑g⁻¹ : Matrix ι ι R₁) * A_V *
            (frobMatrix p (g : Matrix ι ι R₁) * frobMatrix p (↑g⁻¹ : Matrix ι ι R₁)) *
            frobMatrix p A_V * frobMatrix p (frobMatrix p (g : Matrix ι ι R₁)) := by
          simp only [mul_assoc]
    _ = (↑g⁻¹ : Matrix ι ι R₁) * (A_V * frobMatrix p A_V) *
          frobMatrix p (frobMatrix p (g : Matrix ι ι R₁)) := by
          rw [hcancel, mul_one]
          simp only [mul_assoc]

/-- Weight-$(p^2 - 1)$ Hasse transformation law for `verschiebungTwoStep` under any basis change
$g \in \mathrm{GL}_\iota(R_1)$. -/
theorem hasseDet_verschiebungTwoStep_verschiebungBasisChange {R₁ : Type*} [CommRing R₁] (p : ℕ)
    [Fact p.Prime] [CharP R₁ p] {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι R₁)ˣ)
    (A_V : Matrix ι ι R₁) :
    hasseDet (verschiebungTwoStep p (verschiebungBasisChange p g A_V)) =
      (((Units.map Matrix.detMonoidHom g : R₁ˣ) ^ (p ^ 2 - 1) : R₁ˣ) : R₁) *
        hasseDet (verschiebungTwoStep p A_V) := by
  let u : R₁ˣ := Units.map Matrix.detMonoidHom g
  have hp2_ge : 1 ≤ p ^ 2 := by
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    exact Nat.one_le_pow 2 p hp1
  have hp2_add : 1 + (p ^ 2 - 1) = p ^ 2 := Nat.add_sub_of_le hp2_ge
  have hu_val : (u : R₁) = (g : Matrix ι ι R₁).det := rfl
  have hu_inv : (↑u⁻¹ : R₁) = (↑g⁻¹ : Matrix ι ι R₁).det := rfl
  have hu_pow : (↑u⁻¹ : R₁) * (u : R₁) ^ (p ^ 2) = ((u ^ (p ^ 2 - 1) : R₁ˣ) : R₁) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    conv_lhs => rw [← hp2_add]
    rw [pow_add, pow_one, inv_mul_cancel_left]
  rw [verschiebungTwoStep_verschiebungBasisChange, hasseDet_def, hasseDet_def]
  rw [Matrix.det_mul, Matrix.det_mul, det_frobMatrix_frobMatrix, ← hu_val, ← hu_inv]
  calc
    (↑u⁻¹ : R₁) * (verschiebungTwoStep p A_V).det * (u : R₁) ^ (p ^ 2)
        = ((↑u⁻¹ : R₁) * (u : R₁) ^ (p ^ 2)) * (verschiebungTwoStep p A_V).det := by ring
    _ = ((u ^ (p ^ 2 - 1) : R₁ˣ) : R₁) * (verschiebungTwoStep p A_V).det := by rw [hu_pow]

/-- Inert-prime switched block Verschiebung matrix $W(A_1, A_2) = \begin{pmatrix} 0 & A_1 \\
A_2 & 0 \end{pmatrix}$ on `Fin d ⊕ Fin d`, modeling a PEL prime inert in the CM field where
Frobenius permutes the two rank-$d$ eigenbundles. -/
def inertSwitchedMatrix {R : Type*} [CommRing R] {d : ℕ}
    (A₁ A₂ : Matrix (Fin d) (Fin d) R) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) R :=
  Matrix.fromBlocks 0 A₁ A₂ 0

/-- Switched Frobenius Levi basis-change unit $D_p(g) = \mathrm{diag}(g, g^{(p)}) \in
\mathrm{GL}_{\mathrm{Fin}\,d \oplus \mathrm{Fin}\,d}(R_1)$ at an inert PEL prime. -/
def inertSwitchedUnit {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p] {d : ℕ}
    (g : (Matrix (Fin d) (Fin d) R₁)ˣ) : (Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) R₁)ˣ :=
  blockDiagUnit g (frobUnit p g)

/-- Inert two-step partial Hasse determinant $h_{\mathrm{inert}, p}(A_1, A_2) :=
\det(A_1 \cdot A_2^{(p)})$ of the upper-left eigenblock of $V_p^{[2]}(W(A_1, A_2))$. -/
def inertTwoStepHasseDet {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p] {d : ℕ}
    (A₁ A₂ : Matrix (Fin d) (Fin d) R₁) : R₁ :=
  hasseDet (A₁ * frobMatrix p A₂)

@[scoped simp]
theorem inertTwoStepHasseDet_def {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p]
    {d : ℕ} (A₁ A₂ : Matrix (Fin d) (Fin d) R₁) :
    inertTwoStepHasseDet p A₁ A₂ = (A₁ * frobMatrix p A₂).det :=
  rfl

/-- Entrywise Frobenius base change of `inertSwitchedMatrix A₁ A₂` acts blockwise on $A_1, A_2$. -/
theorem frobMatrix_inertSwitchedMatrix {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime]
    [CharP R₁ p] {d : ℕ} (A₁ A₂ : Matrix (Fin d) (Fin d) R₁) :
    frobMatrix p (inertSwitchedMatrix A₁ A₂) =
      inertSwitchedMatrix (frobMatrix p A₁) (frobMatrix p A₂) := by
  ext i j
  rcases i with i | i
  · rcases j with j | j
    · exact zero_pow (Fact.out : p.Prime).ne_zero
    · rfl
  · rcases j with j | j
    · rfl
    · exact zero_pow (Fact.out : p.Prime).ne_zero

/-- Block-diagonalization of the two-step Verschiebung on an inert switched block matrix:
$V_p^{[2]}(W(A_1, A_2)) = \mathrm{diag}(A_1 A_2^{(p)}, A_2 A_1^{(p)})$. -/
theorem verschiebungTwoStep_inertSwitchedMatrix {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime]
    [CharP R₁ p] {d : ℕ} (A₁ A₂ : Matrix (Fin d) (Fin d) R₁) :
    verschiebungTwoStep p (inertSwitchedMatrix A₁ A₂) =
      splitPelMatrix (A₁ * frobMatrix p A₂) (A₂ * frobMatrix p A₁) := by
  rw [verschiebungTwoStep_def, frobMatrix_inertSwitchedMatrix]
  rw [inertSwitchedMatrix, inertSwitchedMatrix, splitPelMatrix_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]

/-- Factorization of the inert two-step partial Hasse determinant as
$\mathrm{hasseDet}(A_1) \cdot \mathrm{hasseDet}(A_2)^p$. -/
theorem inertTwoStepHasseDet_eq_mul_pow {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime]
    [CharP R₁ p] {d : ℕ} (A₁ A₂ : Matrix (Fin d) (Fin d) R₁) :
    inertTwoStepHasseDet p A₁ A₂ = hasseDet A₁ * hasseDet A₂ ^ p := by
  rw [inertTwoStepHasseDet_def, hasseDet_def, hasseDet_def, Matrix.det_mul, det_frobMatrix]

/-- Explicit block action of `inertSwitchedUnit p g` on `inertSwitchedMatrix A₁ A₂`. -/
theorem verschiebungBasisChange_inertSwitchedUnit {R₁ : Type*} [CommRing R₁] (p : ℕ)
    [Fact p.Prime] [CharP R₁ p] {d : ℕ} (g : (Matrix (Fin d) (Fin d) R₁)ˣ)
    (A₁ A₂ : Matrix (Fin d) (Fin d) R₁) :
    verschiebungBasisChange p (inertSwitchedUnit p g) (inertSwitchedMatrix A₁ A₂) =
      inertSwitchedMatrix
        ((↑g⁻¹ : Matrix (Fin d) (Fin d) R₁) * A₁ *
          frobMatrix p (frobMatrix p (g : Matrix (Fin d) (Fin d) R₁)))
        (frobMatrix p (↑g⁻¹ : Matrix (Fin d) (Fin d) R₁) * A₂ *
          frobMatrix p (g : Matrix (Fin d) (Fin d) R₁)) := by
  rw [verschiebungBasisChange_def, inertSwitchedUnit, val_inv_blockDiagUnit, val_blockDiagUnit]
  rw [val_frobUnit, val_inv_frobUnit, frobMatrix_splitPelMatrix]
  rw [splitPelMatrix_def, splitPelMatrix_def, inertSwitchedMatrix, inertSwitchedMatrix]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

/-- Weight-$(p^2 - 1)$ transformation law for `inertTwoStepHasseDet` under the switched Frobenius
basis change $(g, g^{(p)})$ (and more generally $(g, h)$ for any $h \in \mathrm{GL}_d(R_1)$). -/
theorem inertTwoStepHasseDet_switchedBasisChange {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime]
    [CharP R₁ p] {d : ℕ} (g : (Matrix (Fin d) (Fin d) R₁)ˣ)
    (A₁ A₂ : Matrix (Fin d) (Fin d) R₁) :
    inertTwoStepHasseDet p
        ((↑g⁻¹ : Matrix (Fin d) (Fin d) R₁) * A₁ *
          frobMatrix p (frobMatrix p (g : Matrix (Fin d) (Fin d) R₁)))
        (frobMatrix p (↑g⁻¹ : Matrix (Fin d) (Fin d) R₁) * A₂ *
          frobMatrix p (g : Matrix (Fin d) (Fin d) R₁)) =
      (((Units.map Matrix.detMonoidHom g : R₁ˣ) ^ (p ^ 2 - 1) : R₁ˣ) : R₁) *
        inertTwoStepHasseDet p A₁ A₂ := by
  let u : R₁ˣ := Units.map Matrix.detMonoidHom g
  have hp2_ge : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p (Fact.out : p.Prime).one_lt.le
  have hp2_add : 1 + (p ^ 2 - 1) = p ^ 2 := Nat.add_sub_of_le hp2_ge
  have hcancel :
      frobMatrix p (frobMatrix p (g : Matrix (Fin d) (Fin d) R₁)) *
        frobMatrix p (frobMatrix p (↑g⁻¹ : Matrix (Fin d) (Fin d) R₁)) = 1 := by
    rw [← frobMatrix_mul, ← frobMatrix_mul, Units.mul_inv, frobMatrix_one, frobMatrix_one]
  have hprod :
      ((↑g⁻¹ : Matrix (Fin d) (Fin d) R₁) * A₁ *
          frobMatrix p (frobMatrix p (g : Matrix (Fin d) (Fin d) R₁))) *
        frobMatrix p
          (frobMatrix p (↑g⁻¹ : Matrix (Fin d) (Fin d) R₁) * A₂ *
            frobMatrix p (g : Matrix (Fin d) (Fin d) R₁)) =
      (↑g⁻¹ : Matrix (Fin d) (Fin d) R₁) * (A₁ * frobMatrix p A₂) *
        frobMatrix p (frobMatrix p (g : Matrix (Fin d) (Fin d) R₁)) := by
    rw [frobMatrix_mul, frobMatrix_mul]
    calc
      (↑g⁻¹ : Matrix (Fin d) (Fin d) R₁) * A₁ *
          frobMatrix p (frobMatrix p (g : Matrix (Fin d) (Fin d) R₁)) *
          (frobMatrix p (frobMatrix p (↑g⁻¹ : Matrix (Fin d) (Fin d) R₁)) * frobMatrix p A₂ *
            frobMatrix p (frobMatrix p (g : Matrix (Fin d) (Fin d) R₁)))
          = (↑g⁻¹ : Matrix (Fin d) (Fin d) R₁) * A₁ *
              (frobMatrix p (frobMatrix p (g : Matrix (Fin d) (Fin d) R₁)) *
                frobMatrix p (frobMatrix p (↑g⁻¹ : Matrix (Fin d) (Fin d) R₁))) *
              frobMatrix p A₂ *
              frobMatrix p (frobMatrix p (g : Matrix (Fin d) (Fin d) R₁)) := by
            simp only [mul_assoc]
      _ = (↑g⁻¹ : Matrix (Fin d) (Fin d) R₁) * (A₁ * frobMatrix p A₂) *
            frobMatrix p (frobMatrix p (g : Matrix (Fin d) (Fin d) R₁)) := by
            rw [hcancel, mul_one]
            simp only [mul_assoc]
  have hu_pow : (↑u⁻¹ : R₁) * (u : R₁) ^ (p ^ 2) = ((u ^ (p ^ 2 - 1) : R₁ˣ) : R₁) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    conv_lhs => rw [← hp2_add]
    rw [pow_add, pow_one, inv_mul_cancel_left]
  rw [inertTwoStepHasseDet_def, inertTwoStepHasseDet_def, hprod]
  rw [Matrix.det_mul, Matrix.det_mul, det_frobMatrix_frobMatrix]
  have hu_val : (u : R₁) = (g : Matrix (Fin d) (Fin d) R₁).det := rfl
  have hu_inv : (↑u⁻¹ : R₁) = (↑g⁻¹ : Matrix (Fin d) (Fin d) R₁).det := rfl
  rw [← hu_val, ← hu_inv]
  calc
    (↑u⁻¹ : R₁) * (A₁ * frobMatrix p A₂).det * (u : R₁) ^ (p ^ 2)
        = ((↑u⁻¹ : R₁) * (u : R₁) ^ (p ^ 2)) * (A₁ * frobMatrix p A₂).det := by ring
    _ = ((u ^ (p ^ 2 - 1) : R₁ˣ) : R₁) * (A₁ * frobMatrix p A₂).det := by rw [hu_pow]

/-- Determinant unit of `inertSwitchedUnit p g` equals $(\det g)^{p + 1}$. -/
theorem det_inertSwitchedUnit {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime] [CharP R₁ p]
    {d : ℕ} (g : (Matrix (Fin d) (Fin d) R₁)ˣ) :
    Units.map Matrix.detMonoidHom (inertSwitchedUnit p g) =
      (Units.map Matrix.detMonoidHom g) ^ (p + 1) := by
  rw [inertSwitchedUnit, det_blockDiagUnit, det_frobUnit, ← pow_succ']

/-- Full switched Hasse determinant weight-$(p^2 - 1)$ law under `inertSwitchedUnit p g`:
because $\det(\mathrm{diag}(g, g^{(p)})) = (\det g)^{p + 1}$ and $(p + 1)(p - 1) = p^2 - 1$,
twisting $W(A_1, A_2)$ by `inertSwitchedUnit p g` scales `hasseDet` by $(\det g)^{p^2 - 1}$. -/
theorem hasseDet_verschiebungBasisChange_inertSwitchedUnit {R₁ : Type*} [CommRing R₁] (p : ℕ)
    [Fact p.Prime] [CharP R₁ p] {d : ℕ} (g : (Matrix (Fin d) (Fin d) R₁)ˣ)
    (A₁ A₂ : Matrix (Fin d) (Fin d) R₁) :
    hasseDet (verschiebungBasisChange p (inertSwitchedUnit p g) (inertSwitchedMatrix A₁ A₂)) =
      (((Units.map Matrix.detMonoidHom g : R₁ˣ) ^ (p ^ 2 - 1) : R₁ˣ) : R₁) *
        hasseDet (inertSwitchedMatrix A₁ A₂) := by
  have hexp : (p + 1) * (p - 1) = p ^ 2 - 1 := by
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    zify [hp1, Nat.one_le_pow 2 p hp1]
    ring
  rw [hasseDet_verschiebungBasisChange, det_inertSwitchedUnit, ← pow_mul, hexp]

end SplitAndInertPELBlocks

/-! ### Ordinary Locus Unit Criterion and Igusa Fiber Normalization -/

section OrdinaryUnitCriterionAndIgusa

/-- A Verschiebung matrix $A_V \in M_\iota(R)$ is ordinary if its Hasse determinant
$\mathrm{hasseDet}(A_V) = \det(A_V)$ is a unit in $R^\times$. -/
def IsOrdinaryVerschiebung {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A_V : Matrix ι ι R) : Prop :=
  IsUnit (hasseDet A_V)

@[scoped simp]
theorem isOrdinaryVerschiebung_def {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A_V : Matrix ι ι R) :
    IsOrdinaryVerschiebung A_V ↔ IsUnit A_V.det :=
  Iff.rfl

/-- Cramer--adjugate unit equivalence: the Hasse determinant $\mathrm{hasseDet}(A_V)$ is a unit in
$R$ if and only if the matrix $A_V$ itself is a unit in $M_\iota(R)$. -/
theorem isUnit_hasseDet_iff_isUnit_matrix {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A_V : Matrix ι ι R) :
    IsUnit (hasseDet A_V) ↔ IsUnit A_V :=
  (Matrix.isUnit_iff_isUnit_det A_V).symm

/-- Matrix invertibility in $M_\iota(R)$ is equivalent to bijectivity of the $R$-linear column
multiplication endomorphism `Matrix.mulVecLin A_V : (ι → R) →ₗ[R] (ι → R)`. -/
theorem isUnit_matrix_iff_bijective_mulVecLin {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A_V : Matrix ι ι R) :
    IsUnit A_V ↔ Function.Bijective (Matrix.mulVecLin A_V) := by
  constructor
  · rintro ⟨u, rfl⟩
    refine Function.bijective_iff_has_inverse.mpr ⟨Matrix.mulVecLin (↑u⁻¹ : Matrix ι ι R), ?_, ?_⟩
    · intro v
      have hcomp := LinearMap.congr_fun (Matrix.mulVecLin_mul (↑u⁻¹ : Matrix ι ι R) u) v
      rw [Units.inv_mul, Matrix.mulVecLin_one] at hcomp
      exact hcomp.symm
    · intro v
      have hcomp := LinearMap.congr_fun (Matrix.mulVecLin_mul (u : Matrix ι ι R) ↑u⁻¹) v
      rw [Units.mul_inv, Matrix.mulVecLin_one] at hcomp
      exact hcomp.symm
  · intro hbij
    let e : (ι → R) ≃ₗ[R] (ι → R) := LinearEquiv.ofBijective (Matrix.mulVecLin A_V) hbij
    let B : Matrix ι ι R := Matrix.of fun i j ↦ e.symm (Pi.single j 1) i
    have hAB : A_V * B = 1 := by
      ext i j
      have happ := congrFun (e.apply_symm_apply (Pi.single j (1 : R))) i
      have hm : (A_V * B) i j = e (e.symm (Pi.single j 1)) i := rfl
      rw [hm, happ, Matrix.one_apply, Pi.single_apply]
    have hdet : A_V.det * B.det = 1 := by
      rw [← Matrix.det_mul, hAB, Matrix.det_one]
    have hdet' : B.det * A_V.det = 1 := by
      rw [mul_comm, hdet]
    exact (Matrix.isUnit_iff_isUnit_det A_V).mpr ⟨⟨A_V.det, B.det, hdet, hdet'⟩, rfl⟩

/-- Ordinary locus matrix unit criterion: `IsOrdinaryVerschiebung A_V` holds if and only if
$A_V$ is an invertible matrix in $M_\iota(R)$. -/
theorem isOrdinaryVerschiebung_iff {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A_V : Matrix ι ι R) :
    IsOrdinaryVerschiebung A_V ↔ IsUnit A_V :=
  isUnit_hasseDet_iff_isUnit_matrix A_V

/-- Linear-endomorphism characterization of ordinariness: `IsOrdinaryVerschiebung A_V` holds if and
only if `Matrix.mulVecLin A_V : (ι → R) →ₗ[R] (ι → R)` is bijective. -/
theorem isOrdinaryVerschiebung_iff_bijective_mulVecLin {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A_V : Matrix ι ι R) :
    IsOrdinaryVerschiebung A_V ↔ Function.Bijective (Matrix.mulVecLin A_V) :=
  (isOrdinaryVerschiebung_iff A_V).trans (isUnit_matrix_iff_bijective_mulVecLin A_V)

/-- Specialization of the ordinary unit criterion to rank-$d$ Hodge matrices on `Fin d`. -/
theorem isOrdinaryVerschiebung_fin_iff {R : Type*} [CommRing R] {d : ℕ}
    (A_V : Matrix (Fin d) (Fin d) R) :
    IsOrdinaryVerschiebung A_V ↔
      IsUnit A_V ∧ Function.Bijective (Matrix.mulVecLin A_V) := by
  rw [isOrdinaryVerschiebung_iff]
  exact ⟨fun h ↦ ⟨h, (isUnit_matrix_iff_bijective_mulVecLin A_V).mp h⟩, fun h ↦ h.1⟩

/-- Frobenius base change preserves ordinariness in both directions. -/
theorem isOrdinaryVerschiebung_frobMatrix_iff {R₁ : Type*} [CommRing R₁] (p : ℕ) [Fact p.Prime]
    [CharP R₁ p] {ι : Type*} [Fintype ι] [DecidableEq ι] (A_V : Matrix ι ι R₁) :
    IsOrdinaryVerschiebung (frobMatrix p A_V) ↔ IsOrdinaryVerschiebung A_V := by
  rw [IsOrdinaryVerschiebung, IsOrdinaryVerschiebung, hasseDet_frobMatrix]
  exact isUnit_pow_iff (Fact.out : p.Prime).ne_zero

/-- Basis-change invariance of the ordinary locus: twisting $A_V$ by any $g \in \mathrm{GL}_\iota
(R_1)$ preserves `IsOrdinaryVerschiebung`. -/
theorem isOrdinaryVerschiebung_verschiebungBasisChange_iff {R₁ : Type*} [CommRing R₁] (p : ℕ)
    [Fact p.Prime] [CharP R₁ p] {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι R₁)ˣ)
    (A_V : Matrix ι ι R₁) :
    IsOrdinaryVerschiebung (verschiebungBasisChange p g A_V) ↔ IsOrdinaryVerschiebung A_V := by
  rw [IsOrdinaryVerschiebung, IsOrdinaryVerschiebung, hasseDet_verschiebungBasisChange]
  exact Units.isUnit_units_mul ((Units.map Matrix.detMonoidHom g : R₁ˣ) ^ (p - 1)) (hasseDet A_V)

/-- Two-step Verschiebung $V_p^{[2]}(A_V)$ is ordinary if and only if $A_V$ is ordinary. -/
theorem isOrdinaryVerschiebung_verschiebungTwoStep_iff {R₁ : Type*} [CommRing R₁] (p : ℕ)
    [Fact p.Prime] [CharP R₁ p] {ι : Type*} [Fintype ι] [DecidableEq ι] (A_V : Matrix ι ι R₁) :
    IsOrdinaryVerschiebung (verschiebungTwoStep p A_V) ↔ IsOrdinaryVerschiebung A_V := by
  rw [IsOrdinaryVerschiebung, IsOrdinaryVerschiebung, hasseDet_verschiebungTwoStep]
  exact isUnit_pow_iff (Nat.succ_ne_zero p)

/-- Split PEL ordinariness factors into ordinariness of the positive and negative Hodge blocks. -/
theorem isOrdinaryVerschiebung_splitPelMatrix_iff {R : Type*} [CommRing R] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (Apos : Matrix ι₁ ι₁ R) (Aneg : Matrix ι₂ ι₂ R) :
    IsOrdinaryVerschiebung (splitPelMatrix Apos Aneg) ↔
      IsOrdinaryVerschiebung Apos ∧ IsOrdinaryVerschiebung Aneg :=
  isUnit_hasseDet_splitPelMatrix_iff Apos Aneg

/-- Inert switched PEL ordinariness holds if and only if both off-diagonal blocks $A_1, A_2$ are
ordinary. -/
theorem isOrdinaryVerschiebung_inertSwitchedMatrix_iff {R₁ : Type*} [CommRing R₁] (p : ℕ)
    [Fact p.Prime] [CharP R₁ p] {d : ℕ} (A₁ A₂ : Matrix (Fin d) (Fin d) R₁) :
    IsOrdinaryVerschiebung (inertSwitchedMatrix A₁ A₂) ↔
      IsOrdinaryVerschiebung A₁ ∧ IsOrdinaryVerschiebung A₂ := by
  rw [ ← isOrdinaryVerschiebung_verschiebungTwoStep_iff p (inertSwitchedMatrix A₁ A₂)]
  rw [verschiebungTwoStep_inertSwitchedMatrix, isOrdinaryVerschiebung_splitPelMatrix_iff]
  have h1 :
      IsOrdinaryVerschiebung (A₁ * frobMatrix p A₂) ↔
        IsOrdinaryVerschiebung A₁ ∧ IsOrdinaryVerschiebung A₂ := by
    rw [IsOrdinaryVerschiebung, IsOrdinaryVerschiebung, IsOrdinaryVerschiebung]
    rw [hasseDet_mul, hasseDet_frobMatrix, IsUnit.mul_iff]
    rw [isUnit_pow_iff (Fact.out : p.Prime).ne_zero]
  have h2 :
      IsOrdinaryVerschiebung (A₂ * frobMatrix p A₁) ↔
        IsOrdinaryVerschiebung A₂ ∧ IsOrdinaryVerschiebung A₁ := by
    rw [IsOrdinaryVerschiebung, IsOrdinaryVerschiebung, IsOrdinaryVerschiebung]
    rw [hasseDet_mul, hasseDet_frobMatrix, IsUnit.mul_iff]
    rw [isUnit_pow_iff (Fact.out : p.Prime).ne_zero]
  rw [h1, h2]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ⟨h.2, h.1⟩⟩⟩

/-- Unconditional Igusa identity fiber producer: the identity matrix $1 \in M_\iota(R)$ is always
ordinary. -/
theorem isOrdinaryVerschiebung_one {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] :
    IsOrdinaryVerschiebung (1 : Matrix ι ι R) := by
  rw [IsOrdinaryVerschiebung, hasseDet_one]
  exact isUnit_one

/-- Any matrix $A_V \in M_\iota(R_1)$ admitting an Igusa trivialization
`verschiebungBasisChange p g A_V = 1` is ordinary and satisfies
$(\det g)^{p - 1} \mathrm{hasseDet}(A_V) = 1$. -/
theorem isOrdinaryVerschiebung_of_verschiebungBasisChange_eq_one {R₁ : Type*} [CommRing R₁]
    (p : ℕ) [Fact p.Prime] [CharP R₁ p] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (Matrix ι ι R₁)ˣ} {A_V : Matrix ι ι R₁}
    (htriv : verschiebungBasisChange p g A_V = 1) :
    IsOrdinaryVerschiebung A_V ∧
      (g : Matrix ι ι R₁).det ^ (p - 1) * hasseDet A_V = 1 := by
  have hord : IsOrdinaryVerschiebung A_V := by
    rw [← isOrdinaryVerschiebung_verschiebungBasisChange_iff p g A_V, htriv]
    exact isOrdinaryVerschiebung_one
  have hdet : (g : Matrix ι ι R₁).det ^ (p - 1) * hasseDet A_V = 1 := by
    rw [← hasseDet_verschiebungBasisChange_det_pow, htriv, hasseDet_one]
  exact ⟨hord, hdet⟩

end OrdinaryUnitCriterionAndIgusa

/-! ### Katz--Hida Canonical `p ^ (n - 1)` Lifting and Lift-Dependence Sharpness -/

section KatzHidaCanonicalLift

/-- Canonical level-$n$ Hasse power lift $\mathcal{L}_{p, n}(h) := h^{p^{n - 1}}$ over an arbitrary
commutative ring $R$. -/
def canonicalHasseLiftPow {R : Type*} [CommRing R] (p n : ℕ) (h : R) : R :=
  h ^ (p ^ (n - 1))

@[scoped simp]
theorem canonicalHasseLiftPow_def {R : Type*} [CommRing R] (p n : ℕ) (h : R) :
    canonicalHasseLiftPow p n h = h ^ (p ^ (n - 1)) :=
  rfl

/-- At level $n = 1$, `canonicalHasseLiftPow p 1 h` equals $h$. -/
theorem canonicalHasseLiftPow_level_one {R : Type*} [CommRing R] (p : ℕ) (h : R) :
    canonicalHasseLiftPow p 1 h = h := by
  rw [canonicalHasseLiftPow_def, Nat.sub_self, pow_zero, pow_one]

/-- Tower transition compatibility: raising the level-$n$ canonical Hasse power lift ($n \ge 1$) to
the $p$-th power yields the level-$(n + 1)$ canonical Hasse power lift. -/
theorem canonicalHasseLiftPow_succ {R : Type*} [CommRing R] (p : ℕ) {n : ℕ} (hn : 1 ≤ n) (h : R) :
    (canonicalHasseLiftPow p n h) ^ p = canonicalHasseLiftPow p (n + 1) h := by
  rw [canonicalHasseLiftPow_def, canonicalHasseLiftPow_def, ← pow_mul, ← pow_succ]
  rw [Nat.add_sub_cancel, Nat.sub_add_cancel hn]

/-- `canonicalHasseLiftPow p n 1` equals $1$ at every level $n$. -/
theorem canonicalHasseLiftPow_one {R : Type*} [CommRing R] (p n : ℕ) :
    canonicalHasseLiftPow p n (1 : R) = 1 := by
  rw [canonicalHasseLiftPow_def, one_pow]

/-- Multiplicativity of `canonicalHasseLiftPow p n` in the lifted element $h \in R$. -/
theorem canonicalHasseLiftPow_mul {R : Type*} [CommRing R] (p n : ℕ) (h₁ h₂ : R) :
    canonicalHasseLiftPow p n (h₁ * h₂) =
      canonicalHasseLiftPow p n h₁ * canonicalHasseLiftPow p n h₂ := by
  rw [canonicalHasseLiftPow_def, canonicalHasseLiftPow_def, canonicalHasseLiftPow_def, mul_pow]

/-- Commutativity of `canonicalHasseLiftPow p n` with arbitrary natural-number powers. -/
theorem canonicalHasseLiftPow_pow {R : Type*} [CommRing R] (p n m : ℕ) (h : R) :
    canonicalHasseLiftPow p n (h ^ m) = (canonicalHasseLiftPow p n h) ^ m := by
  rw [canonicalHasseLiftPow_def, canonicalHasseLiftPow_def, ← pow_mul, ← pow_mul, mul_comm]

private lemma dvd_leading_binomial_term {R : Type*} [CommRing R] {p k : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) (z : R) :
    (p : R) ^ (k + 1) ∣ ((p : R) ^ k * z) ^ p := by
  have hexp : k + 1 ≤ k * p := by
    have h2 : 2 ≤ p := hp.two_le
    have hmul : k * 2 ≤ k * p := Nat.mul_le_mul_left k h2
    omega
  rw [mul_pow, ← pow_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow (p : R) hexp) (z ^ p)

private lemma dvd_middle_binomial_term {R : Type*} [CommRing R] {p k i : ℕ} (hp : p.Prime)
    (hi0 : i ≠ 0) (hip : i < p) (y z : R) :
    (p : R) ^ (k + 1) ∣ y ^ i * ((p : R) ^ k * z) ^ (p - i) * (p.choose i : R) := by
  have hchoose_nat : p ∣ p.choose i := hp.dvd_choose_self hi0 hip
  have hchoose : (p : R) ∣ (p.choose i : R) := by
    rcases hchoose_nat with ⟨c, hc⟩
    exact ⟨(c : R), by rw [hc, Nat.cast_mul]⟩
  have hsub_pos : 1 ≤ p - i := Nat.le_sub_of_add_le (by omega)
  have hpow_dvd : (p : R) ^ k ∣ ((p : R) ^ k * z) ^ (p - i) := by
    have hdecomp : p - i = (p - i - 1) + 1 := by omega
    rw [hdecomp, pow_succ]
    exact dvd_mul_of_dvd_right (dvd_mul_right ((p : R) ^ k) z) _
  have hprod :
      (p : R) ^ k * (p : R) ∣ ((p : R) ^ k * z) ^ (p - i) * (p.choose i : R) :=
    mul_dvd_mul hpow_dvd hchoose
  rw [pow_succ]
  have hassoc :
      y ^ i * ((p : R) ^ k * z) ^ (p - i) * (p.choose i : R) =
        y ^ i * (((p : R) ^ k * z) ^ (p - i) * (p.choose i : R)) := by
    ring
  rw [hassoc]
  exact dvd_mul_of_dvd_right hprod (y ^ i)

/-- Binomial $p$-adic congruence lifting lemma: over any commutative ring $R$, for any prime $p$
and integer $k \ge 1$, if $x - y \in (p^k)R$, then $x^p - y^p \in (p^{k + 1})R$. -/
theorem pow_prime_sub_mem_span_pow_succ {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    {k : ℕ} (hk : 1 ≤ k) {x y : R} (hxy : x - y ∈ Ideal.span {(p : R) ^ k}) :
    x ^ p - y ^ p ∈ Ideal.span {(p : R) ^ (k + 1)} := by
  have hp : p.Prime := Fact.out
  rw [Ideal.mem_span_singleton] at hxy ⊢
  rcases hxy with ⟨z, hz⟩
  have hx : x = y + (p : R) ^ k * z := by
    calc
      x = y + (x - y) := by ring
      _ = y + (p : R) ^ k * z := by rw [hz]
  rw [hx, add_pow, Finset.sum_range_succ]
  rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one, add_sub_cancel_right]
  refine Finset.dvd_sum ?_
  intro i hi
  have hip : i < p := Finset.mem_range.mp hi
  by_cases hi0 : i = 0
  · subst hi0
    rw [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    exact dvd_leading_binomial_term hp hk z
  · exact dvd_middle_binomial_term hp hi0 hip y z

/-- Katz--Hida canonical lift congruence modulo $p^n$: over any commutative ring $R$, for any prime
$p$ and level $n \ge 1$, if $h_1 - h_2 \in (p)R$, then
$h_1^{p^{n - 1}} - h_2^{p^{n - 1}} \in (p^n)R$. -/
theorem canonicalHasseLiftPow_sub_mem_span_pow {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    {n : ℕ} (hn : 1 ≤ n) {h₁ h₂ : R} (hh : h₁ - h₂ ∈ Ideal.span {(p : R)}) :
    canonicalHasseLiftPow p n h₁ - canonicalHasseLiftPow p n h₂ ∈
      Ideal.span {(p : R) ^ n} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
      rw [zero_add, canonicalHasseLiftPow_level_one, canonicalHasseLiftPow_level_one, pow_one]
      exact hh
  | succ m ih =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have hstep := pow_prime_sub_mem_span_pow_succ hm1 (ih hm1)
      rwa [canonicalHasseLiftPow_succ p hm1 h₁, canonicalHasseLiftPow_succ p hm1 h₂] at hstep

/-- Strict lift-independence in $p^n$-torsion rings: if $(p : R_n)^n = 0$ and $n \ge 1$, then any
two elements $h_1, h_2 \in R_n$ agreeing modulo $p$ ($h_1 - h_2 \in (p)R_n$) satisfy
$h_1^{p^{n - 1}} = h_2^{p^{n - 1}}$ identically in $R_n$. -/
theorem canonicalHasseLiftPow_eq_of_sub_mem_span_of_pow_eq_zero {Rₙ : Type*} [CommRing Rₙ]
    {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) (hpn : (p : Rₙ) ^ n = 0) {h₁ h₂ : Rₙ}
    (hh : h₁ - h₂ ∈ Ideal.span {(p : Rₙ)}) :
    canonicalHasseLiftPow p n h₁ = canonicalHasseLiftPow p n h₂ := by
  have hmem := canonicalHasseLiftPow_sub_mem_span_pow hn hh
  rw [hpn, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

/-- In `ZMod (p ^ n)`, the $n$-th power of `(p : ZMod (p ^ n))` vanishes identically. -/
theorem prime_pow_eq_zero_zmod (p n : ℕ) :
    (p : ZMod (p ^ n)) ^ n = 0 := by
  rw [← Nat.cast_pow]
  exact ZMod.natCast_self (p ^ n)

/-- Specialization of Katz--Hida canonical lift uniqueness to `ZMod (p ^ n)` ($n \ge 1$). -/
theorem canonicalHasseLiftPow_eq_zmod_pow {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n)
    {h₁ h₂ : ZMod (p ^ n)} (hh : h₁ - h₂ ∈ Ideal.span {(p : ZMod (p ^ n))}) :
    canonicalHasseLiftPow p n h₁ = canonicalHasseLiftPow p n h₂ :=
  canonicalHasseLiftPow_eq_of_sub_mem_span_of_pow_eq_zero hn (prime_pow_eq_zero_zmod p n) hh

/-- Matrix lift-independence of the canonical Hasse power lift: if $\pi : R_n \to R_1$ is any ring
homomorphism with $\ker(\pi) \subseteq (p)R_n$ and $(p : R_n)^n = 0$ ($n \ge 1$), then any two
matrix lifts $\widetilde{A}_1, \widetilde{A}_2 \in M_\iota(R_n)$ having the same mod-$p$ reduction
$\widetilde{A}_1.\mathrm{map}(\pi) = \widetilde{A}_2.\mathrm{map}(\pi)$ have identical lifted Hasse
powers $(\det \widetilde{A}_1)^{p^{n - 1}} = (\det \widetilde{A}_2)^{p^{n - 1}}$ in $R_n$. -/
theorem canonicalHasseLiftPow_hasseDet_eq_of_map_eq {Rₙ R₁ : Type*} [CommRing Rₙ] [CommRing R₁]
    {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) (hpn : (p : Rₙ) ^ n = 0)
    (π : Rₙ →+* R₁) (hker : RingHom.ker π ≤ Ideal.span {(p : Rₙ)})
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A₁ A₂ : Matrix ι ι Rₙ)
    (hmap : A₁.map π = A₂.map π) :
    canonicalHasseLiftPow p n (hasseDet A₁) = canonicalHasseLiftPow p n (hasseDet A₂) := by
  have hmap' : π.mapMatrix A₁ = π.mapMatrix A₂ := hmap
  have hdet_eq : π (hasseDet A₁) = π (hasseDet A₂) := by
    rw [hasseDet_def, hasseDet_def, π.map_det A₁, π.map_det A₂, hmap']
  have hsub_ker : hasseDet A₁ - hasseDet A₂ ∈ RingHom.ker π := by
    rw [RingHom.mem_ker, map_sub, hdet_eq, sub_self]
  exact canonicalHasseLiftPow_eq_of_sub_mem_span_of_pow_eq_zero hn hpn (hker hsub_ker)

/-- Unit preservation under `canonicalHasseLiftPow`: over any commutative ring $R$ and prime $p$,
an element $h \in R$ is a unit if and only if $h^{p^{n - 1}}$ is a unit. -/
theorem isUnit_iff_isUnit_canonicalHasseLiftPow {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    (n : ℕ) (h : R) :
    IsUnit h ↔ IsUnit (canonicalHasseLiftPow p n h) := by
  rw [canonicalHasseLiftPow_def]
  exact (isUnit_pow_iff (pow_ne_zero (n - 1) (Fact.out : p.Prime).ne_zero)).symm

/-- Unit invariance across lifts modulo $p$ in any $p^n$-torsion ring ($n \ge 1$): if
$h_1 - h_2 \in (p)R_n$ and $(p : R_n)^n = 0$, then `IsUnit h₁ ↔ IsUnit h₂`. -/
theorem isUnit_eq_of_sub_mem_span_of_pow_eq_zero {Rₙ : Type*} [CommRing Rₙ] {p : ℕ} [Fact p.Prime]
    {n : ℕ} (hn : 1 ≤ n) (hpn : (p : Rₙ) ^ n = 0) {h₁ h₂ : Rₙ}
    (hh : h₁ - h₂ ∈ Ideal.span {(p : Rₙ)}) :
    IsUnit h₁ ↔ IsUnit h₂ := by
  rw [isUnit_iff_isUnit_canonicalHasseLiftPow p n h₁]
  rw [isUnit_iff_isUnit_canonicalHasseLiftPow p n h₂]
  rw [canonicalHasseLiftPow_eq_of_sub_mem_span_of_pow_eq_zero hn hpn hh]

/-- Nilpotent unit lifting from characteristic $p$ to $R_n$: for any surjective ring homomorphism
$\pi : R_n \to R_1$ with $\ker(\pi) \subseteq (p)R_n$ and $(p : R_n)^n = 0$, an element $h \in R_n$
is a unit if and only if its mod-$p$ image $\pi(h) \in R_1$ is a unit. -/
theorem isUnit_iff_isUnit_map_of_pow_eq_zero {Rₙ R₁ : Type*} [CommRing Rₙ] [CommRing R₁]
    {p n : ℕ} (hpn : (p : Rₙ) ^ n = 0) (π : Rₙ →+* R₁)
    (hsurj : Function.Surjective π) (hker : RingHom.ker π ≤ Ideal.span {(p : Rₙ)}) (h : Rₙ) :
    IsUnit h ↔ IsUnit (π h) := by
  constructor
  · exact RingHom.isUnit_map π
  · intro hunit
    rcases hunit with ⟨v, hv⟩
    obtain ⟨g, hg⟩ := hsurj (↑v⁻¹ : R₁)
    have h1_ker : 1 - h * g ∈ RingHom.ker π := by
      rw [RingHom.mem_ker, map_sub, map_one, map_mul, ← hv, hg, Units.mul_inv, sub_self]
    have h1_span : 1 - h * g ∈ Ideal.span {(p : Rₙ)} := hker h1_ker
    rw [Ideal.mem_span_singleton] at h1_span
    rcases h1_span with ⟨z, hz⟩
    have hnil : IsNilpotent (1 - h * g) := by
      refine ⟨n, ?_⟩
      rw [hz, mul_pow, hpn, zero_mul]
    have hu_prod : IsUnit (h * g) := by
      have heq : h * g = 1 - (1 - h * g) := by ring
      rw [heq]
      exact hnil.isUnit_one_sub
    exact isUnit_of_mul_isUnit_left hu_prod

/-- Igusa tower congruence modulo $p^n$: over any commutative ring $R$, if $\tilde{h} \equiv 1
\pmod p$ ($\tilde{h} - 1 \in (p)R$) and $n \ge 1$, then $\tilde{h}^{p^{n - 1}} - 1 \in (p^n)R$. -/
theorem canonicalHasseLiftPow_sub_one_mem_span_pow {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    {n : ℕ} (hn : 1 ≤ n) {h : R} (hh : h - 1 ∈ Ideal.span {(p : R)}) :
    canonicalHasseLiftPow p n h - 1 ∈ Ideal.span {(p : R) ^ n} := by
  rw [← canonicalHasseLiftPow_one p n]
  exact canonicalHasseLiftPow_sub_mem_span_pow hn hh

/-- Igusa tower identity normalization in $p^n$-torsion rings: if $(p : R_n)^n = 0$, $n \ge 1$,
and $\tilde{h} - 1 \in (p)R_n$, then $\tilde{h}^{p^{n - 1}} = 1$ identically in $R_n$. -/
theorem canonicalHasseLiftPow_eq_one_of_sub_one_mem_span {Rₙ : Type*} [CommRing Rₙ] {p : ℕ}
    [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) (hpn : (p : Rₙ) ^ n = 0) {h : Rₙ}
    (hh : h - 1 ∈ Ideal.span {(p : Rₙ)}) :
    canonicalHasseLiftPow p n h = 1 := by
  rw [← canonicalHasseLiftPow_one p n]
  exact canonicalHasseLiftPow_eq_of_sub_mem_span_of_pow_eq_zero hn hpn hh

/-- Matrix Igusa trivialization modulo $p^n$: if a lifted matrix $\widetilde{A} \in M_\iota(R_n)$
reduces to the identity matrix $1 \in M_\iota(R_1)$ along $\pi : R_n \to R_1$ with
$\ker(\pi) \subseteq (p)R_n$ and $(p : R_n)^n = 0$ ($n \ge 1$), then
$(\det \widetilde{A})^{p^{n - 1}} = 1$ in $R_n$. -/
theorem canonicalHasseLiftPow_hasseDet_eq_one_of_map_eq_one {Rₙ R₁ : Type*} [CommRing Rₙ]
    [CommRing R₁] {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) (hpn : (p : Rₙ) ^ n = 0)
    (π : Rₙ →+* R₁) (hker : RingHom.ker π ≤ Ideal.span {(p : Rₙ)})
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι Rₙ)
    (hmap : A.map π = 1) :
    canonicalHasseLiftPow p n (hasseDet A) = 1 := by
  have h1 : (1 : Matrix ι ι Rₙ).map π = 1 := by
    exact map_one (π.mapMatrix : Matrix ι ι Rₙ →+* Matrix ι ι R₁)
  have heq := canonicalHasseLiftPow_hasseDet_eq_of_map_eq hn hpn π hker A 1 (hmap.trans h1.symm)
  rwa [hasseDet_one, canonicalHasseLiftPow_one] at heq

/-- Automorphic weight-$p^{n - 1}(p - 1)$ transformation law over $p^n$-torsion rings: if two local
lifts $h, h' \in R_n$ satisfy the mod-$p$ weight-$(p - 1)$ relation
$h' - u^{p - 1} h \in (p)R_n$ with $(p : R_n)^n = 0$ ($n \ge 1$), then
$(h')^{p^{n - 1}} = u^{p^{n - 1}(p - 1)} h^{p^{n - 1}}$ on the nose in $R_n$. -/
theorem canonicalHasseLiftPow_weight_law_of_pow_eq_zero {Rₙ : Type*} [CommRing Rₙ] {p : ℕ}
    [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) (hpn : (p : Rₙ) ^ n = 0) (u h h' : Rₙ)
    (htrans : h' - u ^ (p - 1) * h ∈ Ideal.span {(p : Rₙ)}) :
    canonicalHasseLiftPow p n h' =
      u ^ (p ^ (n - 1) * (p - 1)) * canonicalHasseLiftPow p n h := by
  rw [canonicalHasseLiftPow_eq_of_sub_mem_span_of_pow_eq_zero hn hpn htrans]
  rw [canonicalHasseLiftPow_mul, canonicalHasseLiftPow_def (p := p) (n := n) (u ^ (p - 1))]
  rw [← pow_mul, mul_comm (p - 1) (p ^ (n - 1))]

end KatzHidaCanonicalLift

/-! ### Concrete Unconditional Mod-`5` / Mod-`25` Witnesses and Sharpness -/

section ConcreteWitnessesAndSharpness

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Concrete non-diagonal rank-$2$ ordinary Verschiebung matrix
$\begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ over `ZMod 5`. -/
def ordinaryMatrixZMod5 : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then 2 else 1
    else
      if j = 0 then 1 else 2

/-- Concrete nonzero nilpotent rank-$2$ supersingular Verschiebung matrix
$\begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ over `ZMod 5`. -/
def supersingularMatrixZMod5 : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then 0 else 1
    else
      0

/-- Concrete intermediate $p$-rank-$1$ (non-nilpotent, non-ordinary) Verschiebung matrix
$\begin{pmatrix} 2 & 1 \\ 4 & 2 \end{pmatrix}$ over `ZMod 5`. -/
def rankOneMatrixZMod5 : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then 2 else 1
    else
      if j = 0 then 4 else 2

/-- Exact evaluation `hasseDet ordinaryMatrixZMod5 = 3` in `ZMod 5`. -/
theorem hasseDet_ordinaryMatrixZMod5 :
    hasseDet ordinaryMatrixZMod5 = (3 : ZMod 5) := by
  rw [hasseDet_def, Matrix.det_fin_two]
  decide

/-- Direct unconditional witness that `ordinaryMatrixZMod5` is ordinary over `ZMod 5`. -/
theorem isOrdinaryVerschiebung_ordinaryMatrixZMod5 :
    IsOrdinaryVerschiebung ordinaryMatrixZMod5 := by
  rw [IsOrdinaryVerschiebung, hasseDet_ordinaryMatrixZMod5]
  exact ⟨⟨3, 2, by decide, by decide⟩, rfl⟩

/-- Direct unconditional witness that `Matrix.mulVecLin ordinaryMatrixZMod5` is bijective on
`(Fin 2 → ZMod 5)`. -/
theorem bijective_mulVecLin_ordinaryMatrixZMod5 :
    Function.Bijective (Matrix.mulVecLin ordinaryMatrixZMod5) :=
  (isOrdinaryVerschiebung_iff_bijective_mulVecLin ordinaryMatrixZMod5).mp
    isOrdinaryVerschiebung_ordinaryMatrixZMod5

/-- The supersingular witness `supersingularMatrixZMod5` is nonzero, yet its two-step Verschiebung
vanishes identically over `ZMod 5`. -/
theorem supersingularMatrixZMod5_ne_zero_and_twoStep_eq_zero :
    supersingularMatrixZMod5 ≠ 0 ∧
      verschiebungTwoStep 5 supersingularMatrixZMod5 = 0 := by
  refine ⟨?_, ?_⟩
  · intro h0
    have h01 : supersingularMatrixZMod5 0 1 = 0 := by rw [h0, Matrix.zero_apply]
    exact absurd h01 (by decide)
  · ext i j
    fin_cases i
    · fin_cases j
      · decide
      · decide
    · fin_cases j
      · decide
      · decide

/-- Exact evaluation `hasseDet supersingularMatrixZMod5 = 0` in `ZMod 5`. -/
theorem hasseDet_supersingularMatrixZMod5 :
    hasseDet supersingularMatrixZMod5 = (0 : ZMod 5) := by
  rw [hasseDet_def, Matrix.det_fin_two]
  decide

/-- Direct unconditional witness that `supersingularMatrixZMod5` is not ordinary over `ZMod 5`. -/
theorem not_isOrdinaryVerschiebung_supersingularMatrixZMod5 :
    ¬ IsOrdinaryVerschiebung supersingularMatrixZMod5 := by
  rw [IsOrdinaryVerschiebung, hasseDet_supersingularMatrixZMod5]
  exact not_isUnit_zero

/-- The intermediate $p$-rank-$1$ matrix `rankOneMatrixZMod5` has nonzero two-step Verschiebung yet
is not ordinary over `ZMod 5`. -/
theorem rankOneMatrixZMod5_twoStep_ne_zero_and_not_ordinary :
    verschiebungTwoStep 5 rankOneMatrixZMod5 ≠ 0 ∧
      ¬ IsOrdinaryVerschiebung rankOneMatrixZMod5 := by
  refine ⟨?_, ?_⟩
  · intro h0
    have h00 : verschiebungTwoStep 5 rankOneMatrixZMod5 0 0 = 0 := by
      rw [h0, Matrix.zero_apply]
    exact absurd h00 (by decide)
  · rw [IsOrdinaryVerschiebung, hasseDet_def, Matrix.det_fin_two]
    have hdet :
        rankOneMatrixZMod5 0 0 * rankOneMatrixZMod5 1 1 -
          rankOneMatrixZMod5 0 1 * rankOneMatrixZMod5 1 0 = (0 : ZMod 5) := by
      decide
    rw [hdet]
    exact not_isUnit_zero

/-- First matrix lift $\begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ over `ZMod 25` of
`ordinaryMatrixZMod5`, having determinant $3 \in \mathbb{Z}/25\mathbb{Z}$. -/
def ordinaryLiftOneZMod25 : Matrix (Fin 2) (Fin 2) (ZMod 25) :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then 2 else 1
    else
      if j = 0 then 1 else 2

/-- Second matrix lift $\begin{pmatrix} 7 & 6 \\ 1 & 2 \end{pmatrix}$ over `ZMod 25` of
`ordinaryMatrixZMod5`, having distinct determinant $8 \in \mathbb{Z}/25\mathbb{Z}$. -/
def ordinaryLiftTwoZMod25 : Matrix (Fin 2) (Fin 2) (ZMod 25) :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then 7 else 6
    else
      if j = 0 then 1 else 2

/-- Concrete Igusa fiber matrix lift $\begin{pmatrix} 6 & 5 \\ 10 & 11 \end{pmatrix}$ over
`ZMod 25` reducing modulo $5$ to the identity matrix, with raw determinant $16 \neq 1$ yet
canonical $5$-th power $16^5 = 1$. -/
def igusaLiftMatrixZMod25 : Matrix (Fin 2) (Fin 2) (ZMod 25) :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then 6 else 5
    else
      if j = 0 then 10 else 11

/-- Distinct mod-$25$ matrix lifts of `ordinaryMatrixZMod5` have distinct raw determinants
($3 \neq 8$ in `ZMod 25`) whose canonical $5$-th powers coincide ($3^5 = 8^5 = 18$). -/
theorem matrix_lifts_ne_det_yet_canonicalHasseLiftPow_eq_zmod25 :
    hasseDet ordinaryLiftOneZMod25 ≠ hasseDet ordinaryLiftTwoZMod25 ∧
      canonicalHasseLiftPow 5 2 (hasseDet ordinaryLiftOneZMod25) =
        canonicalHasseLiftPow 5 2 (hasseDet ordinaryLiftTwoZMod25) := by
  rw [hasseDet_def, hasseDet_def, Matrix.det_fin_two, Matrix.det_fin_two]
  rw [canonicalHasseLiftPow_def, canonicalHasseLiftPow_def]
  decide

/-- Concrete Igusa fiber lift witness over `ZMod 25`: `igusaLiftMatrixZMod25` has raw Hasse
determinant $16 \neq 1$ in `ZMod 25`, yet its canonical Hasse power lift equals $1$. -/
theorem igusaLiftMatrixZMod25_det_ne_one_and_canonicalHasseLiftPow_eq_one :
    hasseDet igusaLiftMatrixZMod25 ≠ 1 ∧
      canonicalHasseLiftPow 5 2 (hasseDet igusaLiftMatrixZMod25) = 1 := by
  rw [hasseDet_def, Matrix.det_fin_two, canonicalHasseLiftPow_def]
  decide

/-- Canonical lift equality over `ZMod 25` ($p = 5$, $n = 2$): $2$ and $7$ agree modulo $5$ and
satisfy $(2 : \mathrm{ZMod}\,25)^5 = (7 : \mathrm{ZMod}\,25)^5$ ($= 7$), equivalently
`canonicalHasseLiftPow 5 2 (2 : ZMod 25) = canonicalHasseLiftPow 5 2 (7 : ZMod 25)`. -/
theorem canonicalHasseLiftPow_two_eq_seven_zmod25 :
    (2 : ZMod 25) - 7 ∈ Ideal.span {(5 : ZMod 25)} ∧
      (2 : ZMod 25) ^ 5 = (7 : ZMod 25) ^ 5 ∧
      canonicalHasseLiftPow 5 2 (2 : ZMod 25) = canonicalHasseLiftPow 5 2 (7 : ZMod 25) := by
  refine ⟨?_, by decide, by decide⟩
  rw [Ideal.mem_span_singleton]
  exact ⟨-1, by decide⟩

/-- Sharpness counterexample over `ZMod 25`: $(2 : \mathrm{ZMod}\,25)$ and $(7 : \mathrm{ZMod}\,25)$
agree modulo $5$ and have equal $5$-th powers, yet $(2 : \mathrm{ZMod}\,25) \neq 7$, demonstrating
that raising to the $p^{n - 1}$-st power is strictly necessary for lift independence. -/
theorem exists_mod_p_lifts_ne_before_power :
    (2 : ZMod 25) - 7 ∈ Ideal.span {(5 : ZMod 25)} ∧
      (2 : ZMod 25) ≠ 7 ∧
      ∃ h₁ h₂ : ZMod 25,
        h₁ - h₂ ∈ Ideal.span {(5 : ZMod 25)} ∧
          h₁ ≠ h₂ ∧
          canonicalHasseLiftPow 5 2 h₁ = canonicalHasseLiftPow 5 2 h₂ := by
  have hmem : (2 : ZMod 25) - 7 ∈ Ideal.span {(5 : ZMod 25)} :=
    canonicalHasseLiftPow_two_eq_seven_zmod25.1
  have hne : (2 : ZMod 25) ≠ 7 := by decide
  exact ⟨hmem, hne, 2, 7, hmem, hne, canonicalHasseLiftPow_two_eq_seven_zmod25.2.2⟩

/-- All-prime, all-level ($n \ge 2$) sharpness of $p^{n - 1}$-exponentiation: for every prime $p$
and every integer $n \ge 2$, the elements $1$ and $1 + p$ in `ZMod (p ^ n)` agree modulo $p$ and
have identical canonical $p^{n - 1}$-power lifts equal to $1$, yet $1 \neq 1 + p$ in
`ZMod (p ^ n)`. -/
theorem exists_mod_p_lifts_ne_before_power_zmod_pow {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 2 ≤ n) :
    ∃ h₁ h₂ : ZMod (p ^ n),
      h₁ - h₂ ∈ Ideal.span {(p : ZMod (p ^ n))} ∧
        h₁ ≠ h₂ ∧
        canonicalHasseLiftPow p n h₁ = 1 ∧
        canonicalHasseLiftPow p n h₂ = 1 := by
  have hp : p.Prime := Fact.out
  have hn1 : 1 ≤ n := by omega
  refine ⟨1, 1 + (p : ZMod (p ^ n)), ?_, ?_, canonicalHasseLiftPow_one p n, ?_⟩
  · rw [Ideal.mem_span_singleton]
    refine ⟨-1, ?_⟩
    ring
  · intro heq
    have hp0 : (p : ZMod (p ^ n)) = 0 := by
      have hsub := congrArg (fun x : ZMod (p ^ n) ↦ x - 1) heq
      change (1 : ZMod (p ^ n)) - 1 = 1 + (p : ZMod (p ^ n)) - 1 at hsub
      rw [sub_self, add_sub_cancel_left] at hsub
      exact hsub.symm
    have hdvd : p ^ n ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ n)).mp hp0
    have hlt : p < p ^ n := by
      have h1 : p < p ^ 2 := by
        rw [sq]
        exact (Nat.lt_mul_iff_one_lt_right hp.pos).mpr hp.one_lt
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right hp.pos hn)
    exact Nat.not_dvd_of_pos_of_lt hp.pos hlt hdvd
  · refine canonicalHasseLiftPow_eq_one_of_sub_one_mem_span hn1 (prime_pow_eq_zero_zmod p n) ?_
    rw [add_sub_cancel_left]
    exact Ideal.subset_span rfl

end ConcreteWitnessesAndSharpness

end UnitaryShimura.OrdinaryIgusaTrivialization.HasseLocusUnit
