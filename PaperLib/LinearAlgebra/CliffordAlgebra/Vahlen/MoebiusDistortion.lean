module

public import PaperLib.LinearAlgebra.CliffordAlgebra.Vahlen.PseudoDeterminant
public import Mathlib.Algebra.CharP.Invertible
public import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors

import Mathlib.Algebra.Order.Field.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Basic

/-!
# Fractional Linear Clifford–Möbius Distortion and Poincaré Ball Invariance

This module develops the fractional linear Möbius action of $2 \times 2$ Clifford matrices on a
quadratic module `(M, Q)`, Ahlfors's noncommutative difference distortion formula, four-point
quadratic cross-ratio invariance, and Poincaré hyperbolic ball geometry via ball transvections:

1. **Clifford–Möbius action, Ahlfors bracket, and ball transvections**: over any commutative ring
   `R`, `g : Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)` defines
   `PaperLib.CliffordAlgebra.moebiusDenom` and `PaperLib.CliffordAlgebra.moebiusQuotient`, with
   vector extraction `PaperLib.CliffordAlgebra.moebiusAct` when `2` is invertible. For `a, x : M`,
   `PaperLib.CliffordAlgebra.ahlforsBracket` and `PaperLib.CliffordAlgebra.ballTransvection`
   satisfy two-sided Ahlfors adjugate identities (`PaperLib.Matrix.ahlforsAdjugate`,
   `PaperLib.Matrix.ahlforsPseudoDet`) with `1 - Q a`.
2. **Denominator cocycle, Ahlfors difference identity, quadratic distortion, and cross-ratios**:
   when `2` is invertible in `R`, `moebiusDenom` satisfies `D_{g h}(x) = D_g(h · x) D_h(x)`,
   inducing covariant composition for `moebiusQuotient` and `moebiusAct`. When `g^♯ g = δ • 1`,
   differences satisfy `D_g(y)^* (ι Q (g · x) - ι Q (g · y)) D_g(x) = δ • ι Q (x - y)`, yielding
   `ny * nx * Q (g · x - g · y) = δ ^ 2 * Q (x - y)` and invariance of
   `PaperLib.CliffordAlgebra.quadCrossRatio`.
3. **Lagrange–Ahlfors identity, ball transvections, and Poincaré ball invariance**:
   characteristic-free reverse-norm and numerator identities yield the closed vector formula for
   `moebiusAct Q (ballTransvection Q a) x`, the defect identity
   `ahlforsBracket Q a x * (1 - Q (B_a · x)) = (1 - Q a) * (1 - Q x)`, and inversion by `B_{-a}`.
   Over strictly ordered fields with `Q ≥ 0`, ball transvections preserve
   `PaperLib.CliffordAlgebra.poincareBall Q` and `PaperLib.CliffordAlgebra.poincareChordalSq Q`.
4. **Rational witnesses over `ℚ²`**: explicit calculations for
   `PaperLib.CliffordAlgebra.euclideanQuadForm2` on `Fin 2 → ℚ` verify ball membership,
   non-membership, transvection images, and chordal invariance.

## Main declarations

- `PaperLib.CliffordAlgebra.moebiusDenom`, `PaperLib.CliffordAlgebra.moebiusQuotient`,
  `PaperLib.CliffordAlgebra.moebiusAct`: automorphy denominator, raw Clifford quotient, and vector
  Möbius image.
- `PaperLib.CliffordAlgebra.ahlforsBracket`, `PaperLib.CliffordAlgebra.ballTransvection`: Ahlfors
  bracket and $2 \times 2$ Clifford ball transvection matrix.
- `PaperLib.CliffordAlgebra.moebiusDenom_mul`, `PaperLib.CliffordAlgebra.moebiusQuotient_mul`,
  `PaperLib.CliffordAlgebra.moebiusAct_mul`: denominator cocycle and covariant action laws.
- `PaperLib.CliffordAlgebra.moebiusDenom_reverse_mul_sub_mul_moebiusDenom`,
  `PaperLib.CliffordAlgebra.mul_quadraticForm_moebiusAct_sub`: Ahlfors difference and quadratic
  distortion.
- `PaperLib.CliffordAlgebra.quadCrossRatio`,
  `PaperLib.CliffordAlgebra.quadraticForm_moebiusAct_four_point_mul`,
  `PaperLib.CliffordAlgebra.quadCrossRatio_moebiusAct`: quadratic cross-ratio and four-point
  invariance.
- `PaperLib.CliffordAlgebra.ahlforsBracket_sub_quadraticForm_sub`,
  `PaperLib.CliffordAlgebra.moebiusAct_ballTransvection`,
  `PaperLib.CliffordAlgebra.ahlforsBracket_mul_one_sub_quadraticForm_moebiusAct_ballTransvection`,
  `PaperLib.CliffordAlgebra.moebiusAct_ballTransvection_neg_moebiusAct`: ball transvection
  identities.
- `PaperLib.CliffordAlgebra.poincareBall`, `PaperLib.CliffordAlgebra.poincareChordalSq`,
  `PaperLib.CliffordAlgebra.moebiusAct_ballTransvection_mem_poincareBall`,
  `PaperLib.CliffordAlgebra.poincareChordalSq_moebiusAct_ballTransvection`: Poincaré ball
  invariance.
- `PaperLib.CliffordAlgebra.euclideanQuadForm2`,
  `PaperLib.CliffordAlgebra.moebiusAct_ballTransvection_euclideanQuadForm2_rat`,
  `PaperLib.CliffordAlgebra.poincareChordalSq_moebiusAct_euclideanQuadForm2_rat`: `ℚ²` witnesses.

## References

- L. V. Ahlfors, *Möbius Transformations in Several Dimensions*, Ordway Professorship Lectures in
  Mathematics, University of Minnesota, Minneapolis, MN, 1981.
- L. V. Ahlfors, *Old and new in Möbius groups*, Ann. Acad. Sci. Fenn. Ser. A I Math. 9 (1984),
  93–105, doi:10.5186/aasfm.1984.0901.
- L. V. Ahlfors, *Clifford Numbers and Möbius Transformations in $\mathbb{R}^n$*, in *Clifford
  Algebras and Their Applications in Mathematical Physics*, D. Reidel Publishing Co., Dordrecht,
  1986, 167–175, doi:10.1007/978-94-009-4728-3_15.
- J. Elstrodt, F. Grunewald, and J. Mennicke, *Vahlen's group of Clifford matrices and
  spin-groups*, Math. Z. 196 (1987), 369–390, doi:10.1007/bf01200359.
- J. E. Gilbert and M. A. M. Murray, *Clifford Algebras and Dirac Operators in Harmonic Analysis*,
  Cambridge Studies in Advanced Mathematics 26, Cambridge University Press, Cambridge, 1991,
  doi:10.1017/cbo9780511611582.
- P. L. Waterman, *Möbius Transformations in Several Dimensions*, Adv. Math. 101 (1993), 87–113,
  doi:10.1006/aima.1993.1043.
- P. Lounesto, *Clifford Algebras and Spinors*, 2nd ed., London Mathematical Society Lecture Note
  Series 286, Cambridge University Press, Cambridge, 2001, doi:10.1017/cbo9780511526022.
-/

public section

namespace PaperLib.CliffordAlgebra

open _root_.CliffordAlgebra
open PaperLib.Matrix

/-! ### Clifford–Möbius action, Ahlfors bracket, and ball transvections -/

section Defs

variable {R : Type*} {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The automorphy denominator `g 1 0 * ι Q x + g 1 1` of a $2 \times 2$ Clifford matrix `g` at a
vector `x : M`. -/
def moebiusDenom (Q : QuadraticForm R M) (g : Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)) (x : M) :
    CliffordAlgebra Q :=
  g 1 0 * ι Q x + g 1 1

/-- Explicit formula defining `PaperLib.CliffordAlgebra.moebiusDenom`. -/
theorem moebiusDenom_def (Q : QuadraticForm R M) (g : Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q))
    (x : M) : moebiusDenom Q g x = g 1 0 * ι Q x + g 1 1 := by rfl

/-- The automorphy denominator of the zero $2 \times 2$ matrix is `0` at every vector. -/
@[simp, grind =] theorem moebiusDenom_zero (Q : QuadraticForm R M) (x : M) :
    moebiusDenom Q 0 x = 0 := by simp [moebiusDenom_def]

/-- The automorphy denominator of the $2 \times 2$ identity matrix is `1` at every vector. -/
@[simp, grind =] theorem moebiusDenom_one (Q : QuadraticForm R M) (x : M) :
    moebiusDenom Q 1 x = 1 := by simp [moebiusDenom_def]

/-- The automorphy denominator of a central scalar matrix `algebraMap R _ r` is
`algebraMap R (CliffordAlgebra Q) r` at every vector. -/
@[simp, grind =] theorem moebiusDenom_algebraMap (Q : QuadraticForm R M) (r : R) (x : M) :
    moebiusDenom Q (algebraMap R (Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)) r) x =
      algebraMap R (CliffordAlgebra Q) r := by
  simp [moebiusDenom_def, Matrix.algebraMap_matrix_apply]

/-- `PaperLib.CliffordAlgebra.moebiusDenom` is homogeneous under `R`-scalar multiplication of
matrices. -/
theorem moebiusDenom_smul (Q : QuadraticForm R M) (r : R)
    (g : Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)) (x : M) :
    moebiusDenom Q (r • g) x = r • moebiusDenom Q g x := by
  rw [moebiusDenom_def, moebiusDenom_def, Matrix.smul_apply, Matrix.smul_apply, smul_mul_assoc,
    smul_add]

/-- The raw Clifford quotient `(g 0 0 * ι Q x + g 0 1) * Ring.inverse (moebiusDenom Q g x)` of a
$2 \times 2$ Clifford matrix `g` at `x : M`. -/
noncomputable def moebiusQuotient (Q : QuadraticForm R M)
    (g : Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)) (x : M) : CliffordAlgebra Q :=
  (g 0 0 * ι Q x + g 0 1) * Ring.inverse (moebiusDenom Q g x)

/-- Explicit formula defining `PaperLib.CliffordAlgebra.moebiusQuotient`. -/
theorem moebiusQuotient_def (Q : QuadraticForm R M)
    (g : Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)) (x : M) :
    moebiusQuotient Q g x = (g 0 0 * ι Q x + g 0 1) * Ring.inverse (moebiusDenom Q g x) := by rfl

/-- The raw Clifford quotient of the $2 \times 2$ identity matrix at `x` is `ι Q x`. -/
@[simp, grind =] theorem moebiusQuotient_one (Q : QuadraticForm R M) (x : M) :
    moebiusQuotient Q 1 x = ι Q x := by simp [moebiusQuotient_def]

/-- A central scalar matrix `algebraMap R _ r` with `IsUnit r` has raw Clifford quotient `ι Q x`. -/
theorem moebiusQuotient_algebraMap_isUnit {Q : QuadraticForm R M} {r : R} (hr : IsUnit r) (x : M) :
    moebiusQuotient Q (algebraMap R (Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)) r) x = ι Q x := by
  rcases hr with ⟨u, rfl⟩
  let uA : (CliffordAlgebra Q)ˣ := Units.map (algebraMap R (CliffordAlgebra Q)).toMonoidHom u
  have huA : algebraMap R (CliffordAlgebra Q) (u : R) = (uA : CliffordAlgebra Q) := rfl
  have huA_inv : (↑uA⁻¹ : CliffordAlgebra Q) = algebraMap R (CliffordAlgebra Q) (↑u⁻¹ : R) := rfl
  rw [moebiusQuotient_def, moebiusDenom_algebraMap, huA, Ring.inverse_unit, huA_inv]
  simp only [Fin.isValue, Matrix.algebraMap_matrix_apply, ↓reduceIte, zero_ne_one, add_zero]
  rw [Algebra.commutes (u : R) (ι Q x), mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]

/-- Right-multiplying `moebiusQuotient Q g x` by `moebiusDenom Q g x` recovers the numerator
`g 0 0 * ι Q x + g 0 1` whenever `moebiusDenom Q g x` is a unit in `CliffordAlgebra Q`. -/
theorem moebiusQuotient_mul_moebiusDenom {Q : QuadraticForm R M}
    {g : Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)} {x : M} (hD : IsUnit (moebiusDenom Q g x)) :
    moebiusQuotient Q g x * moebiusDenom Q g x = g 0 0 * ι Q x + g 0 1 := by
  rw [moebiusQuotient_def, mul_assoc, Ring.inverse_mul_cancel _ hD, mul_one]

/-- The vector Möbius image `ιInv Q (moebiusQuotient Q g x) : M` of `x : M` under a $2 \times 2$
Clifford matrix `g`, defined when `2` is invertible in `R`. -/
noncomputable def moebiusAct (Q : QuadraticForm R M) [Invertible (2 : R)]
    (g : Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)) (x : M) : M :=
  ιInv Q (moebiusQuotient Q g x)

/-- Explicit formula defining `PaperLib.CliffordAlgebra.moebiusAct`. -/
theorem moebiusAct_def (Q : QuadraticForm R M) [Invertible (2 : R)]
    (g : Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)) (x : M) :
    moebiusAct Q g x = ιInv Q (moebiusQuotient Q g x) := by rfl

/-- The $2 \times 2$ identity matrix acts as the identity on `M` under `moebiusAct`. -/
@[simp, grind =] theorem moebiusAct_one (Q : QuadraticForm R M) [Invertible (2 : R)] (x : M) :
    moebiusAct Q 1 x = x := by rw [moebiusAct_def, moebiusQuotient_one, ιInv_ι]

/-- Any central scalar unit matrix `algebraMap R _ r` (`IsUnit r`) fixes every vector `x : M`
under `moebiusAct`. -/
theorem moebiusAct_algebraMap_isUnit {Q : QuadraticForm R M} [Invertible (2 : R)] {r : R}
    (hr : IsUnit r) (x : M) :
    moebiusAct Q (algebraMap R (Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)) r) x = x := by
  rw [moebiusAct_def, moebiusQuotient_algebraMap_isUnit hr, ιInv_ι]

/-- Embedding `moebiusAct Q g x` into `CliffordAlgebra Q` via `ι Q` recovers `moebiusQuotient Q g x`
whenever the quotient lies in `LinearMap.range (ι Q)`. -/
theorem ι_moebiusAct {Q : QuadraticForm R M} [Invertible (2 : R)]
    {g : Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)} {x : M}
    (hQ : moebiusQuotient Q g x ∈ LinearMap.range (ι Q)) :
    ι Q (moebiusAct Q g x) = moebiusQuotient Q g x := by
  rw [moebiusAct_def]
  exact ι_ιInv_of_mem Q hQ

/-- Fractional-linear relation `ι Q (moebiusAct Q g x) * moebiusDenom Q g x = g 0 0 * ι Q x + g 0 1`
whenever `moebiusDenom Q g x` is a unit and `moebiusQuotient Q g x ∈ LinearMap.range (ι Q)`. -/
theorem ι_moebiusAct_mul_moebiusDenom {Q : QuadraticForm R M} [Invertible (2 : R)]
    {g : Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)} {x : M}
    (hD : IsUnit (moebiusDenom Q g x)) (hQ : moebiusQuotient Q g x ∈ LinearMap.range (ι Q)) :
    ι Q (moebiusAct Q g x) * moebiusDenom Q g x = g 0 0 * ι Q x + g 0 1 := by
  rw [ι_moebiusAct hQ, moebiusQuotient_mul_moebiusDenom hD]

/-- The Ahlfors bracket `1 - QuadraticMap.polar Q a x + Q a * Q x` on `(M, Q)`. -/
def ahlforsBracket (Q : QuadraticForm R M) (a x : M) : R :=
  1 - QuadraticMap.polar Q a x + Q a * Q x

/-- Explicit formula defining `PaperLib.CliffordAlgebra.ahlforsBracket`. -/
theorem ahlforsBracket_def (Q : QuadraticForm R M) (a x : M) :
    ahlforsBracket Q a x = 1 - QuadraticMap.polar Q a x + Q a * Q x := by rfl

/-- Evaluating `ahlforsBracket Q` with `0` on the left gives `1`. -/
@[simp, grind =] theorem ahlforsBracket_zero_left (Q : QuadraticForm R M) (x : M) :
    ahlforsBracket Q 0 x = 1 := by simp [ahlforsBracket_def]

/-- Evaluating `ahlforsBracket Q` with `0` on the right gives `1`. -/
@[simp, grind =] theorem ahlforsBracket_zero_right (Q : QuadraticForm R M) (a : M) :
    ahlforsBracket Q a 0 = 1 := by simp [ahlforsBracket_def]

/-- The Ahlfors bracket is symmetric in its two vector arguments. -/
theorem ahlforsBracket_comm (Q : QuadraticForm R M) (a x : M) :
    ahlforsBracket Q a x = ahlforsBracket Q x a := by
  rw [ahlforsBracket_def, ahlforsBracket_def, QuadraticMap.polar_comm Q a x, mul_comm (Q a) (Q x)]

/-- Simultaneously negating both arguments preserves `PaperLib.CliffordAlgebra.ahlforsBracket`. -/
@[simp, grind =] theorem ahlforsBracket_neg_neg (Q : QuadraticForm R M) (a x : M) :
    ahlforsBracket Q (-a) (-x) = ahlforsBracket Q a x := by simp [ahlforsBracket_def]

/-- The Ahlfors ball transvection matrix `Matrix.of ![![1, -ι Q a], ![-ι Q a, 1]]` associated to a
vector `a : M`. -/
def ballTransvection (Q : QuadraticForm R M) (a : M) : Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q) :=
  Matrix.of ![![1, -ι Q a], ![-ι Q a, 1]]

/-- Explicit matrix formula defining `PaperLib.CliffordAlgebra.ballTransvection`. -/
theorem ballTransvection_def (Q : QuadraticForm R M) (a : M) :
    ballTransvection Q a = Matrix.of ![![1, -ι Q a], ![-ι Q a, 1]] := by rfl

/-- The `(0, 0)` entry of `ballTransvection Q a` is `1`. -/
@[simp, grind =] theorem ballTransvection_apply_zero_zero (Q : QuadraticForm R M) (a : M) :
    ballTransvection Q a 0 0 = 1 := by rfl

/-- The `(0, 1)` entry of `ballTransvection Q a` is `-ι Q a`. -/
@[simp, grind =] theorem ballTransvection_apply_zero_one (Q : QuadraticForm R M) (a : M) :
    ballTransvection Q a 0 1 = -ι Q a := by rfl

/-- The `(1, 0)` entry of `ballTransvection Q a` is `-ι Q a`. -/
@[simp, grind =] theorem ballTransvection_apply_one_zero (Q : QuadraticForm R M) (a : M) :
    ballTransvection Q a 1 0 = -ι Q a := by rfl

/-- The `(1, 1)` entry of `ballTransvection Q a` is `1`. -/
@[simp, grind =] theorem ballTransvection_apply_one_one (Q : QuadraticForm R M) (a : M) :
    ballTransvection Q a 1 1 = 1 := by rfl

/-- The ball transvection matrix at `0 : M` is the $2 \times 2$ identity matrix. -/
@[simp, grind =] theorem ballTransvection_zero (Q : QuadraticForm R M) :
    ballTransvection Q (0 : M) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The automorphy denominator of `ballTransvection Q a` at `x` is `1 - ι Q a * ι Q x`. -/
@[simp, grind =]
theorem moebiusDenom_ballTransvection (Q : QuadraticForm R M) (a x : M) :
    moebiusDenom Q (ballTransvection Q a) x = 1 - ι Q a * ι Q x := by
  rw [moebiusDenom_def, ballTransvection_apply_one_zero, ballTransvection_apply_one_one, neg_mul,
    sub_eq_neg_add]

/-- Taking the Ahlfors adjugate of `ballTransvection Q a` with respect to Clifford reversal yields
`ballTransvection Q (-a)`. -/
@[grind =]
theorem ahlforsAdjugate_ballTransvection (Q : QuadraticForm R M) (a : M) :
    ahlforsAdjugate (reverseOp (Q := Q)).toRingHom (ballTransvection Q a) =
      ballTransvection Q (-a) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Multiplying `ballTransvection Q (-a)` by `ballTransvection Q a` yields the central scalar
matrix `algebraMap R _ (1 - Q a)`. -/
theorem ballTransvection_neg_mul_ballTransvection (Q : QuadraticForm R M) (a : M) :
    ballTransvection Q (-a) * ballTransvection Q a =
      algebraMap R (Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)) (1 - Q a) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j
  · simp [ι_sq_scalar, Matrix.algebraMap_matrix_apply, sub_eq_add_neg]
  · simp [Matrix.algebraMap_matrix_apply]
  · simp [Matrix.algebraMap_matrix_apply]
  · simp [ι_sq_scalar, Matrix.algebraMap_matrix_apply, sub_eq_neg_add]

/-- Left Ahlfors-adjugate product `B_a^♯ * B_a = (1 - Q a) • 1` for a ball transvection matrix. -/
theorem ahlforsAdjugate_mul_ballTransvection (Q : QuadraticForm R M) (a : M) :
    ahlforsAdjugate (reverseOp (Q := Q)).toRingHom (ballTransvection Q a) *
        ballTransvection Q a =
      algebraMap R (Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)) (1 - Q a) := by
  rw [ahlforsAdjugate_ballTransvection, ballTransvection_neg_mul_ballTransvection]

/-- Right Ahlfors-adjugate product `B_a * B_a^♯ = (1 - Q a) • 1` for a ball transvection matrix. -/
theorem ballTransvection_mul_ahlforsAdjugate (Q : QuadraticForm R M) (a : M) :
    ballTransvection Q a *
        ahlforsAdjugate (reverseOp (Q := Q)).toRingHom (ballTransvection Q a) =
      algebraMap R (Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)) (1 - Q a) := by
  rw [ahlforsAdjugate_ballTransvection]
  simpa only [neg_neg, QuadraticMap.map_neg] using ballTransvection_neg_mul_ballTransvection Q (-a)

/-- The Ahlfors pseudo-determinant of `ballTransvection Q a` equals `algebraMap R _ (1 - Q a)`. -/
@[grind =]
theorem ahlforsPseudoDet_ballTransvection (Q : QuadraticForm R M) (a : M) :
    ahlforsPseudoDet (reverseOp (Q := Q)).toRingHom (ballTransvection Q a) =
      algebraMap R (CliffordAlgebra Q) (1 - Q a) := by
  have h := congr_arg (fun X : Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q) ↦ X 0 0)
    (ballTransvection_mul_ahlforsAdjugate Q a)
  simpa [Matrix.algebraMap_matrix_apply] using h

/-- The quadratic four-point cross-ratio
`Q (x - z) * Q (y - w) * Ring.inverse (Q (x - w)) * Ring.inverse (Q (y - z))` on `(M, Q)`. -/
noncomputable def quadCrossRatio (Q : QuadraticForm R M) (x y z w : M) : R :=
  Q (x - z) * Q (y - w) * Ring.inverse (Q (x - w)) * Ring.inverse (Q (y - z))

/-- Explicit formula defining `PaperLib.CliffordAlgebra.quadCrossRatio`. -/
theorem quadCrossRatio_def (Q : QuadraticForm R M) (x y z w : M) :
    quadCrossRatio Q x y z w =
      Q (x - z) * Q (y - w) * Ring.inverse (Q (x - w)) * Ring.inverse (Q (y - z)) := by rfl

/-- The quadratic four-point cross-ratio vanishes when its first and third points coincide. -/
@[simp, grind =] theorem quadCrossRatio_self_first_third (Q : QuadraticForm R M) (x y w : M) :
    quadCrossRatio Q x y x w = 0 := by simp [quadCrossRatio_def]

/-- The quadratic four-point cross-ratio vanishes when its second and fourth points coincide. -/
@[simp, grind =] theorem quadCrossRatio_self_second_fourth (Q : QuadraticForm R M) (x y z : M) :
    quadCrossRatio Q x y z y = 0 := by simp [quadCrossRatio_def]

end Defs

/-! ### Cocycle law, Ahlfors difference identity, quadratic distortion, and cross-ratios -/

section CocycleAndDistortion

private lemma ringInverse_mul_of_isUnit {A : Type*} [Ring A] {a b : A}
    (ha : IsUnit a) (hb : IsUnit b) :
    Ring.inverse (a * b) = Ring.inverse b * Ring.inverse a := by
  rcases ha with ⟨ua, rfl⟩; rcases hb with ⟨ub, rfl⟩
  change Ring.inverse (↑(ua * ub) : A) = Ring.inverse (ub : A) * Ring.inverse (ua : A)
  rw [Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev, Units.val_mul]

variable {R : Type*} {M : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]

private lemma mul_row_ι_add_eq {Q : QuadraticForm R M}
    (g : Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q))
    {h : Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)} {x : M}
    (hDh : IsUnit (moebiusDenom Q h x)) (hQh : moebiusQuotient Q h x ∈ LinearMap.range (ι Q))
    (i : Fin 2) :
    (g * h) i 0 * ι Q x + (g * h) i 1 =
      (g i 0 * ι Q (moebiusAct Q h x) + g i 1) * moebiusDenom Q h x := by
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  have h0 := (ι_moebiusAct_mul_moebiusDenom hDh hQh).symm
  have h1 : h 1 0 * ι Q x + h 1 1 = moebiusDenom Q h x := rfl
  calc (g i 0 * h 0 0 + g i 1 * h 1 0) * ι Q x + (g i 0 * h 0 1 + g i 1 * h 1 1)
      = g i 0 * (h 0 0 * ι Q x + h 0 1) + g i 1 * (h 1 0 * ι Q x + h 1 1) := by
        simp only [add_mul, mul_add, mul_assoc]; abel
    _ = (g i 0 * ι Q (moebiusAct Q h x) + g i 1) * moebiusDenom Q h x := by
        rw [h0, h1, add_mul, mul_assoc]

/-- Multiplicative cocycle identity `D_{g h}(x) = D_g(h · x) * D_h(x)` whenever `D_h(x)` is a unit
and `moebiusQuotient Q h x` lies in `range (ι Q)`. -/
theorem moebiusDenom_mul {Q : QuadraticForm R M} (g : Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q))
    {h : Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)} {x : M}
    (hDh : IsUnit (moebiusDenom Q h x)) (hQh : moebiusQuotient Q h x ∈ LinearMap.range (ι Q)) :
    moebiusDenom Q (g * h) x = moebiusDenom Q g (moebiusAct Q h x) * moebiusDenom Q h x := by
  rw [moebiusDenom_def, moebiusDenom_def]
  exact mul_row_ι_add_eq g hDh hQh 1

/-- Under the cocycle hypotheses, if `moebiusDenom Q g (moebiusAct Q h x)` is also a unit, then
`moebiusDenom Q (g * h) x` is a unit in `CliffordAlgebra Q`. -/
theorem isUnit_moebiusDenom_mul {Q : QuadraticForm R M}
    {g h : Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)} {x : M}
    (hDh : IsUnit (moebiusDenom Q h x)) (hQh : moebiusQuotient Q h x ∈ LinearMap.range (ι Q))
    (hDg : IsUnit (moebiusDenom Q g (moebiusAct Q h x))) :
    IsUnit (moebiusDenom Q (g * h) x) := by
  rw [moebiusDenom_mul g hDh hQh]; exact hDg.mul hDh

/-- Covariant composition `moebiusQuotient Q (g * h) x = moebiusQuotient Q g (moebiusAct Q h x)`
whenever `D_h(x)` and `D_g(h · x)` are units and `moebiusQuotient Q h x ∈ range (ι Q)`. -/
theorem moebiusQuotient_mul {Q : QuadraticForm R M}
    {g h : Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)} {x : M}
    (hDh : IsUnit (moebiusDenom Q h x)) (hQh : moebiusQuotient Q h x ∈ LinearMap.range (ι Q))
    (hDg : IsUnit (moebiusDenom Q g (moebiusAct Q h x))) :
    moebiusQuotient Q (g * h) x = moebiusQuotient Q g (moebiusAct Q h x) := by
  rw [moebiusQuotient_def, mul_row_ι_add_eq g hDh hQh 0, moebiusDenom_mul g hDh hQh,
    ringInverse_mul_of_isUnit hDg hDh, ← mul_assoc, mul_assoc _ (moebiusDenom Q h x),
    Ring.mul_inverse_cancel _ hDh, mul_one, ← moebiusQuotient_def]

/-- Covariant composition `(g * h) · x = g · (h · x)` whenever `D_h(x)` and `D_g(h · x)` are units
and `moebiusQuotient Q h x ∈ range (ι Q)`. -/
theorem moebiusAct_mul {Q : QuadraticForm R M}
    {g h : Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)} {x : M}
    (hDh : IsUnit (moebiusDenom Q h x)) (hQh : moebiusQuotient Q h x ∈ LinearMap.range (ι Q))
    (hDg : IsUnit (moebiusDenom Q g (moebiusAct Q h x))) :
    moebiusAct Q (g * h) x = moebiusAct Q g (moebiusAct Q h x) := by
  rw [moebiusAct_def, moebiusQuotient_mul hDh hQh hDg, ← moebiusAct_def]

/-- **Ahlfors's noncommutative difference identity**: if `g^♯ * g = algebraMap R _ δ`, then for any
`x, y : M` whose denominators are units and whose quotients lie in `range (ι Q)`,
`reverse (D_g(y)) * (ι Q (g · x) - ι Q (g · y)) * D_g(x) = δ • ι Q (x - y)`. -/
theorem moebiusDenom_reverse_mul_sub_mul_moebiusDenom {Q : QuadraticForm R M}
    {g : Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)} {δ : R} {x y : M}
    (hg : ahlforsAdjugate (reverseOp (Q := Q)).toRingHom g * g =
      algebraMap R (Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)) δ)
    (hDx : IsUnit (moebiusDenom Q g x)) (hDy : IsUnit (moebiusDenom Q g y))
    (hQx : moebiusQuotient Q g x ∈ LinearMap.range (ι Q))
    (hQy : moebiusQuotient Q g y ∈ LinearMap.range (ι Q)) :
    reverse (moebiusDenom Q g y) * (ι Q (moebiusAct Q g x) - ι Q (moebiusAct Q g y)) *
        moebiusDenom Q g x = δ • ι Q (x - y) := by
  have h00 := congr_arg (fun X : Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q) ↦ X 0 0) hg
  have h01 := congr_arg (fun X : Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q) ↦ X 0 1) hg
  have h10 := congr_arg (fun X : Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q) ↦ X 1 0) hg
  have h11 := congr_arg (fun X : Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q) ↦ X 1 1) hg
  simp only [Fin.isValue, ahlforsAdjugate_mul_self_apply_zero_zero,
    ahlforsAdjugate_mul_self_apply_zero_one, ahlforsAdjugate_mul_self_apply_one_zero,
    ahlforsAdjugate_mul_self_apply_one_one, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    unop_reverseOp, Matrix.algebraMap_matrix_apply, ↓reduceIte, zero_ne_one, one_ne_zero]
    at h00 h01 h10 h11
  have h10' : reverse (g 1 0) * g 0 0 - reverse (g 0 0) * g 1 0 = 0 := by
    rw [← neg_sub, h10, neg_zero]
  have h11' : reverse (g 1 0) * g 0 1 - reverse (g 0 0) * g 1 1 =
      -algebraMap R (CliffordAlgebra Q) δ := by rw [← neg_sub, h11]
  have hux := ι_moebiusAct_mul_moebiusDenom hDx hQx
  have hvy : reverse (moebiusDenom Q g y) * ι Q (moebiusAct Q g y) =
      ι Q y * reverse (g 0 0) + reverse (g 0 1) := by
    simpa only [reverse.map_mul, map_add, reverse_ι] using
      congr_arg reverse (ι_moebiusAct_mul_moebiusDenom hDy hQy)
  have hDy_rev : reverse (moebiusDenom Q g y) = ι Q y * reverse (g 1 0) + reverse (g 1 1) := by
    simp [moebiusDenom_def]
  calc reverse (moebiusDenom Q g y) * (ι Q (moebiusAct Q g x) - ι Q (moebiusAct Q g y)) *
          moebiusDenom Q g x
      = (ι Q y * reverse (g 1 0) + reverse (g 1 1)) * (g 0 0 * ι Q x + g 0 1) -
          (ι Q y * reverse (g 0 0) + reverse (g 0 1)) * (g 1 0 * ι Q x + g 1 1) := by
        rw [mul_sub, sub_mul, mul_assoc, hux, hvy, hDy_rev, moebiusDenom_def]
    _ = ι Q y * (reverse (g 1 0) * g 0 0 - reverse (g 0 0) * g 1 0) * ι Q x +
          ι Q y * (reverse (g 1 0) * g 0 1 - reverse (g 0 0) * g 1 1) +
          (reverse (g 1 1) * g 0 0 - reverse (g 0 1) * g 1 0) * ι Q x +
          (reverse (g 1 1) * g 0 1 - reverse (g 0 1) * g 1 1) := by
        simp only [add_mul, mul_add, mul_sub, sub_mul, mul_assoc]; abel
    _ = δ • ι Q (x - y) := by
        rw [h10', h11', h00, h01, mul_zero, zero_mul, zero_add, add_zero, mul_neg,
          ← Algebra.commutes δ (ι Q y), ← Algebra.smul_def, ← Algebra.smul_def, map_sub, smul_sub,
          neg_add_eq_sub]

/-- **Division-free Clifford–Möbius quadratic distortion**: under Ahlfors's difference hypotheses,
if `D_g(x) * reverse (D_g(x)) = algebraMap R _ nx` and
`reverse (D_g(y)) * D_g(y) = algebraMap R _ ny`, then
`ny * nx * Q (g · x - g · y) = δ ^ 2 * Q (x - y)`. -/
theorem mul_quadraticForm_moebiusAct_sub {Q : QuadraticForm R M}
    {g : Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)} {δ nx ny : R} {x y : M}
    (hg : ahlforsAdjugate (reverseOp (Q := Q)).toRingHom g * g =
      algebraMap R (Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)) δ)
    (hDx : IsUnit (moebiusDenom Q g x)) (hDy : IsUnit (moebiusDenom Q g y))
    (hQx : moebiusQuotient Q g x ∈ LinearMap.range (ι Q))
    (hQy : moebiusQuotient Q g y ∈ LinearMap.range (ι Q))
    (hnx : moebiusDenom Q g x * reverse (moebiusDenom Q g x) = algebraMap R _ nx)
    (hny : reverse (moebiusDenom Q g y) * moebiusDenom Q g y = algebraMap R _ ny) :
    ny * nx * Q (moebiusAct Q g x - moebiusAct Q g y) = δ ^ 2 * Q (x - y) := by
  let d : M := moebiusAct Q g x - moebiusAct Q g y
  have hdiff : reverse (moebiusDenom Q g y) * ι Q d * moebiusDenom Q g x = δ • ι Q (x - y) := by
    simpa only [d, map_sub] using
      moebiusDenom_reverse_mul_sub_mul_moebiusDenom hg hDx hDy hQx hQy
  have hL : (reverse (moebiusDenom Q g y) * ι Q d * moebiusDenom Q g x) *
        reverse (reverse (moebiusDenom Q g y) * ι Q d * moebiusDenom Q g x) =
      algebraMap R (CliffordAlgebra Q) (ny * nx * Q d) := by
    calc (reverse (moebiusDenom Q g y) * ι Q d * moebiusDenom Q g x) *
            reverse (reverse (moebiusDenom Q g y) * ι Q d * moebiusDenom Q g x)
        = reverse (moebiusDenom Q g y) * ι Q d *
            (moebiusDenom Q g x * reverse (moebiusDenom Q g x)) *
            ι Q d * moebiusDenom Q g y := by
          simp only [reverse.map_mul, reverse_ι, reverse_reverse, mul_assoc]
      _ = algebraMap R _ nx *
            (algebraMap R _ (Q d) * (reverse (moebiusDenom Q g y) * moebiusDenom Q g y)) := by
          rw [hnx, ← Algebra.commutes nx (reverse (moebiusDenom Q g y) * ι Q d)]
          simp only [mul_assoc]
          rw [← mul_assoc (ι Q d), ι_sq_scalar,
            ← mul_assoc (reverse (moebiusDenom Q g y)),
            ← Algebra.commutes (Q d) (reverse (moebiusDenom Q g y)), mul_assoc]
      _ = algebraMap R (CliffordAlgebra Q) (ny * nx * Q d) := by
          rw [hny, ← map_mul, ← map_mul]; congr 1; ring
  have hR : (δ • ι Q (x - y)) * reverse (δ • ι Q (x - y)) =
      algebraMap R (CliffordAlgebra Q) (δ ^ 2 * Q (x - y)) := by
    rw [map_smul, reverse_ι, smul_mul_smul_comm, ι_sq_scalar, Algebra.smul_def, ← map_mul, sq]
  exact algebraMap_injective Q (by rw [← hL, hdiff, hR])

/-- Four-point polynomial invariance of quadratic distances under Clifford–Möbius transformations
with invertible scalar reverse norms `nx, ny, nz, nw` (without requiring `IsUnit δ`). -/
theorem quadraticForm_moebiusAct_four_point_mul {Q : QuadraticForm R M}
    {g : Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)} {δ nx ny nz nw : R} {x y z w : M}
    (hg : ahlforsAdjugate (reverseOp (Q := Q)).toRingHom g * g =
      algebraMap R (Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)) δ)
    (hDx : IsUnit (moebiusDenom Q g x)) (hDy : IsUnit (moebiusDenom Q g y))
    (hDz : IsUnit (moebiusDenom Q g z)) (hDw : IsUnit (moebiusDenom Q g w))
    (hQx : moebiusQuotient Q g x ∈ LinearMap.range (ι Q))
    (hQy : moebiusQuotient Q g y ∈ LinearMap.range (ι Q))
    (hQz : moebiusQuotient Q g z ∈ LinearMap.range (ι Q))
    (hQw : moebiusQuotient Q g w ∈ LinearMap.range (ι Q))
    (hnx : moebiusDenom Q g x * reverse (moebiusDenom Q g x) = algebraMap R _ nx)
    (hny : moebiusDenom Q g y * reverse (moebiusDenom Q g y) = algebraMap R _ ny)
    (hnz : reverse (moebiusDenom Q g z) * moebiusDenom Q g z = algebraMap R _ nz)
    (hnw : reverse (moebiusDenom Q g w) * moebiusDenom Q g w = algebraMap R _ nw)
    (hunx : IsUnit nx) (huny : IsUnit ny) (hunz : IsUnit nz) (hunw : IsUnit nw) :
    Q (moebiusAct Q g x - moebiusAct Q g z) * Q (moebiusAct Q g y - moebiusAct Q g w) *
        Q (x - w) * Q (y - z) =
      Q (moebiusAct Q g x - moebiusAct Q g w) * Q (moebiusAct Q g y - moebiusAct Q g z) *
        Q (x - z) * Q (y - w) := by
  let x' := moebiusAct Q g x; let y' := moebiusAct Q g y
  let z' := moebiusAct Q g z; let w' := moebiusAct Q g w
  have hxz := mul_quadraticForm_moebiusAct_sub hg hDx hDz hQx hQz hnx hnz
  have hyw := mul_quadraticForm_moebiusAct_sub hg hDy hDw hQy hQw hny hnw
  have hxw := mul_quadraticForm_moebiusAct_sub hg hDx hDw hQx hQw hnx hnw
  have hyz := mul_quadraticForm_moebiusAct_sub hg hDy hDz hQy hQz hny hnz
  apply ((hunx.mul huny).mul (hunz.mul hunw)).mul_right_inj.mp
  calc (nx * ny * (nz * nw)) * (Q (x' - z') * Q (y' - w') * Q (x - w) * Q (y - z))
      = (nz * nx * Q (x' - z')) * (nw * ny * Q (y' - w')) * Q (x - w) * Q (y - z) := by ring
    _ = (δ ^ 2 * Q (x - w)) * (δ ^ 2 * Q (y - z)) * Q (x - z) * Q (y - w) := by
        rw [hxz, hyw]; ring
    _ = (nx * ny * (nz * nw)) * (Q (x' - w') * Q (y' - z') * Q (x - z) * Q (y - w)) := by
        rw [← hxw, ← hyz]; ring

/-- Under Clifford–Möbius quadratic distortion, if `δ` and `Q (x - y)` are units in `R`, then
`Q (moebiusAct Q g x - moebiusAct Q g y)` is a unit in `R`. -/
theorem isUnit_quadraticForm_moebiusAct_sub {Q : QuadraticForm R M}
    {g : Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)} {δ nx ny : R} {x y : M}
    (hg : ahlforsAdjugate (reverseOp (Q := Q)).toRingHom g * g =
      algebraMap R (Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)) δ)
    (hDx : IsUnit (moebiusDenom Q g x)) (hDy : IsUnit (moebiusDenom Q g y))
    (hQx : moebiusQuotient Q g x ∈ LinearMap.range (ι Q))
    (hQy : moebiusQuotient Q g y ∈ LinearMap.range (ι Q))
    (hnx : moebiusDenom Q g x * reverse (moebiusDenom Q g x) = algebraMap R _ nx)
    (hny : reverse (moebiusDenom Q g y) * moebiusDenom Q g y = algebraMap R _ ny)
    (huδ : IsUnit δ) (hxy : IsUnit (Q (x - y))) :
    IsUnit (Q (moebiusAct Q g x - moebiusAct Q g y)) := by
  have hu : IsUnit (ny * nx * Q (moebiusAct Q g x - moebiusAct Q g y)) := by
    rw [mul_quadraticForm_moebiusAct_sub hg hDx hDy hQx hQy hnx hny]; exact (huδ.pow 2).mul hxy
  exact isUnit_of_mul_isUnit_right hu

/-- **Four-point quadratic cross-ratio invariance**: when `δ`, `Q (x - w)`, and `Q (y - z)` are
units in `R`, `quadCrossRatio Q` is invariant under `moebiusAct Q g`. -/
theorem quadCrossRatio_moebiusAct {Q : QuadraticForm R M}
    {g : Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)} {δ nx ny nz nw : R} {x y z w : M}
    (hg : ahlforsAdjugate (reverseOp (Q := Q)).toRingHom g * g =
      algebraMap R (Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)) δ)
    (hDx : IsUnit (moebiusDenom Q g x)) (hDy : IsUnit (moebiusDenom Q g y))
    (hDz : IsUnit (moebiusDenom Q g z)) (hDw : IsUnit (moebiusDenom Q g w))
    (hQx : moebiusQuotient Q g x ∈ LinearMap.range (ι Q))
    (hQy : moebiusQuotient Q g y ∈ LinearMap.range (ι Q))
    (hQz : moebiusQuotient Q g z ∈ LinearMap.range (ι Q))
    (hQw : moebiusQuotient Q g w ∈ LinearMap.range (ι Q))
    (hnx : moebiusDenom Q g x * reverse (moebiusDenom Q g x) = algebraMap R _ nx)
    (hny : moebiusDenom Q g y * reverse (moebiusDenom Q g y) = algebraMap R _ ny)
    (hnz : reverse (moebiusDenom Q g z) * moebiusDenom Q g z = algebraMap R _ nz)
    (hnw : reverse (moebiusDenom Q g w) * moebiusDenom Q g w = algebraMap R _ nw)
    (huδ : IsUnit δ) (hxw : IsUnit (Q (x - w))) (hyz : IsUnit (Q (y - z))) :
    quadCrossRatio Q (moebiusAct Q g x) (moebiusAct Q g y)
        (moebiusAct Q g z) (moebiusAct Q g w) = quadCrossRatio Q x y z w := by
  let x' := moebiusAct Q g x; let y' := moebiusAct Q g y
  let z' := moebiusAct Q g z; let w' := moebiusAct Q g w
  have h_xw : IsUnit (nw * nx * Q (x' - w')) := by
    rw [mul_quadraticForm_moebiusAct_sub hg hDx hDw hQx hQw hnx hnw]; exact (huδ.pow 2).mul hxw
  have h_yz : IsUnit (nz * ny * Q (y' - z')) := by
    rw [mul_quadraticForm_moebiusAct_sub hg hDy hDz hQy hQz hny hnz]; exact (huδ.pow 2).mul hyz
  have hunw : IsUnit nw := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h_xw)
  have hunx : IsUnit nx := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h_xw)
  have hunz : IsUnit nz := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h_yz)
  have huny : IsUnit ny := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h_yz)
  have hgxw : IsUnit (Q (x' - w')) := isUnit_of_mul_isUnit_right h_xw
  have hgyz : IsUnit (Q (y' - z')) := isUnit_of_mul_isUnit_right h_yz
  have hpoly : Q (x' - z') * Q (y' - w') * Q (x - w) * Q (y - z) =
      Q (x' - w') * Q (y' - z') * Q (x - z) * Q (y - w) :=
    quadraticForm_moebiusAct_four_point_mul hg hDx hDy hDz hDw hQx hQy hQz hQw
      hnx hny hnz hnw hunx huny hunz hunw
  apply ((hgxw.mul hgyz).mul (hxw.mul hyz)).mul_left_inj.mp
  rw [quadCrossRatio_def, quadCrossRatio_def]
  calc (Q (x' - z') * Q (y' - w') * Ring.inverse (Q (x' - w')) * Ring.inverse (Q (y' - z'))) *
          (Q (x' - w') * Q (y' - z') * (Q (x - w) * Q (y - z)))
      = (Q (x' - z') * Q (y' - w') * Q (x - w) * Q (y - z)) *
          (Q (x' - w') * Ring.inverse (Q (x' - w'))) *
          (Q (y' - z') * Ring.inverse (Q (y' - z'))) := by ring
    _ = Q (x' - w') * Q (y' - z') * Q (x - z) * Q (y - w) := by
        rw [Ring.mul_inverse_cancel _ hgxw, Ring.mul_inverse_cancel _ hgyz, mul_one, mul_one,
          hpoly]
    _ = (Q (x - z) * Q (y - w) * (Q (x' - w') * Q (y' - z'))) *
          (Q (x - w) * Ring.inverse (Q (x - w))) *
          (Q (y - z) * Ring.inverse (Q (y - z))) := by
        rw [Ring.mul_inverse_cancel _ hxw, Ring.mul_inverse_cancel _ hyz]; ring
    _ = (Q (x - z) * Q (y - w) * Ring.inverse (Q (x - w)) * Ring.inverse (Q (y - z))) *
          (Q (x' - w') * Q (y' - z') * (Q (x - w) * Q (y - z))) := by ring

end CocycleAndDistortion

/-! ### Lagrange–Ahlfors identity and explicit ball transvections -/

section BallTransvection

section CharFree

variable {R : Type*} {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma quadraticForm_sub_eq (Q : QuadraticForm R M) (a x : M) :
    Q (x - a) = Q x + Q a - QuadraticMap.polar Q a x := by
  have h1 : QuadraticMap.polar Q (x - a) a = Q x - Q (x - a) - Q a := by simp [QuadraticMap.polar]
  have h2 : QuadraticMap.polar Q (x - a) a = QuadraticMap.polar Q a x - (Q a + Q a) := by
    rw [QuadraticMap.polar_sub_left, QuadraticMap.polar_comm Q x a, QuadraticMap.polar_self,
      two_nsmul]
  calc Q (x - a) = Q x - Q a - (Q x - Q (x - a) - Q a) := by ring
    _ = Q x - Q a - (QuadraticMap.polar Q a x - (Q a + Q a)) := by rw [← h1, h2]
    _ = Q x + Q a - QuadraticMap.polar Q a x := by ring

/-- **Characteristic-free Lagrange–Ahlfors identity**: for all `a, x : M`,
`ahlforsBracket Q a x - Q (x - a) = (1 - Q a) * (1 - Q x)`. -/
theorem ahlforsBracket_sub_quadraticForm_sub (Q : QuadraticForm R M) (a x : M) :
    ahlforsBracket Q a x - Q (x - a) = (1 - Q a) * (1 - Q x) := by
  rw [ahlforsBracket_def, quadraticForm_sub_eq]; ring

/-- Additive rearrangement `ahlforsBracket Q a x = Q (x - a) + (1 - Q a) * (1 - Q x)`. -/
theorem ahlforsBracket_eq_quadraticForm_sub_add (Q : QuadraticForm R M) (a x : M) :
    ahlforsBracket Q a x = Q (x - a) + (1 - Q a) * (1 - Q x) := by
  rw [← sub_add_cancel (ahlforsBracket Q a x) (Q (x - a)), ahlforsBracket_sub_quadraticForm_sub,
    add_comm]

/-- Clifford reversal sends `moebiusDenom Q (ballTransvection Q a) x = 1 - ι Q a * ι Q x` to
`1 - ι Q x * ι Q a`. -/
@[grind =]
theorem reverse_moebiusDenom_ballTransvection (Q : QuadraticForm R M) (a x : M) :
    reverse (moebiusDenom Q (ballTransvection Q a) x) = 1 - ι Q x * ι Q a := by
  rw [moebiusDenom_ballTransvection, map_sub, reverse.map_one, reverse.map_mul, reverse_ι,
    reverse_ι]

/-- Characteristic-free Clifford reverse-norm identity
`(1 - ι Q a * ι Q x) * (1 - ι Q x * ι Q a) = algebraMap R _ (ahlforsBracket Q a x)`. -/
theorem one_sub_ι_mul_ι_mul_one_sub_ι_mul_ι (Q : QuadraticForm R M) (a x : M) :
    (1 - ι Q a * ι Q x) * (1 - ι Q x * ι Q a) =
      algebraMap R (CliffordAlgebra Q) (ahlforsBracket Q a x) := by
  have hmid : (1 - ι Q a * ι Q x) * (1 - ι Q x * ι Q a) =
      1 - (ι Q a * ι Q x + ι Q x * ι Q a) + ι Q a * (ι Q x * ι Q x) * ι Q a := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, mul_assoc]; abel
  have hsq : ι Q a * (ι Q x * ι Q x) * ι Q a = algebraMap R (CliffordAlgebra Q) (Q a * Q x) := by
    rw [ι_sq_scalar, ← Algebra.commutes (Q x) (ι Q a), mul_assoc, ι_sq_scalar, ← map_mul,
      mul_comm (Q x) (Q a)]
  rw [hmid, ι_mul_ι_add_swap, hsq, ahlforsBracket_def, map_add, map_sub, map_one]

/-- Swapped Clifford reverse-norm identity
`(1 - ι Q x * ι Q a) * (1 - ι Q a * ι Q x) = algebraMap R _ (ahlforsBracket Q a x)`. -/
theorem one_sub_ι_mul_ι_swap_mul_one_sub_ι_mul_ι (Q : QuadraticForm R M) (a x : M) :
    (1 - ι Q x * ι Q a) * (1 - ι Q a * ι Q x) =
      algebraMap R (CliffordAlgebra Q) (ahlforsBracket Q a x) := by
  rw [one_sub_ι_mul_ι_mul_one_sub_ι_mul_ι, ahlforsBracket_comm]

/-- Right reverse-norm identity for the ball transvection denominator `D_{B_a}(x)`. -/
theorem moebiusDenom_ballTransvection_mul_reverse (Q : QuadraticForm R M) (a x : M) :
    moebiusDenom Q (ballTransvection Q a) x * reverse (moebiusDenom Q (ballTransvection Q a) x) =
      algebraMap R (CliffordAlgebra Q) (ahlforsBracket Q a x) := by
  rw [reverse_moebiusDenom_ballTransvection, moebiusDenom_ballTransvection,
    one_sub_ι_mul_ι_mul_one_sub_ι_mul_ι]

/-- Left reverse-norm identity for the ball transvection denominator `D_{B_a}(x)`. -/
theorem reverse_mul_moebiusDenom_ballTransvection (Q : QuadraticForm R M) (a x : M) :
    reverse (moebiusDenom Q (ballTransvection Q a) x) * moebiusDenom Q (ballTransvection Q a) x =
      algebraMap R (CliffordAlgebra Q) (ahlforsBracket Q a x) := by
  rw [reverse_moebiusDenom_ballTransvection, moebiusDenom_ballTransvection,
    one_sub_ι_mul_ι_swap_mul_one_sub_ι_mul_ι]

/-- Characteristic-free vector numerator identity
`(ι Q x - ι Q a) * (1 - ι Q x * ι Q a) = ι Q ((1 - Q a) • x - (1 - polar Q a x + Q x) • a)`. -/
theorem ι_sub_ι_mul_one_sub_ι_mul_ι (Q : QuadraticForm R M) (a x : M) :
    (ι Q x - ι Q a) * (1 - ι Q x * ι Q a) =
      ι Q ((1 - Q a) • x - (1 - QuadraticMap.polar Q a x + Q x) • a) := by
  have hexp : (ι Q x - ι Q a) * (1 - ι Q x * ι Q a) =
      ι Q x - (ι Q x * ι Q x) * ι Q a - ι Q a + ι Q a * ι Q x * ι Q a := by
    simp only [sub_mul, mul_sub, mul_one, mul_assoc]; abel
  rw [hexp, ι_sq_scalar, ← Algebra.smul_def, ι_mul_ι_mul_ι, map_sub, map_smul, map_smul, map_sub,
    map_smul, map_smul]
  module

private noncomputable def ballTransvectionDenomUnit {Q : QuadraticForm R M} {a x : M}
    (hbr : IsUnit (ahlforsBracket Q a x)) : (CliffordAlgebra Q)ˣ where
  val := moebiusDenom Q (ballTransvection Q a) x
  inv := Ring.inverse (ahlforsBracket Q a x) • reverse (moebiusDenom Q (ballTransvection Q a) x)
  val_inv := by
    rw [mul_smul_comm, moebiusDenom_ballTransvection_mul_reverse, Algebra.smul_def, ← map_mul,
      Ring.inverse_mul_cancel _ hbr, map_one]
  inv_val := by
    rw [smul_mul_assoc, reverse_mul_moebiusDenom_ballTransvection, Algebra.smul_def, ← map_mul,
      Ring.inverse_mul_cancel _ hbr, map_one]

/-- Whenever `ahlforsBracket Q a x` is a unit in `R`, `moebiusDenom Q (ballTransvection Q a) x` is
a unit in `CliffordAlgebra Q`. -/
theorem isUnit_moebiusDenom_ballTransvection {Q : QuadraticForm R M} {a x : M}
    (hbr : IsUnit (ahlforsBracket Q a x)) :
    IsUnit (moebiusDenom Q (ballTransvection Q a) x) := by
  exact (ballTransvectionDenomUnit hbr).isUnit

private lemma ringInverse_moebiusDenom_ballTransvection {Q : QuadraticForm R M} {a x : M}
    (hbr : IsUnit (ahlforsBracket Q a x)) :
    Ring.inverse (moebiusDenom Q (ballTransvection Q a) x) =
      Ring.inverse (ahlforsBracket Q a x) • (1 - ι Q x * ι Q a) := by
  rw [← reverse_moebiusDenom_ballTransvection]
  exact Ring.inverse_unit (ballTransvectionDenomUnit hbr)

/-- Explicit Clifford vector formula for `moebiusQuotient Q (ballTransvection Q a) x` when
`ahlforsBracket Q a x` is a unit in `R`. -/
theorem moebiusQuotient_ballTransvection_eq_ι {Q : QuadraticForm R M} {a x : M}
    (hbr : IsUnit (ahlforsBracket Q a x)) :
    moebiusQuotient Q (ballTransvection Q a) x =
      ι Q (Ring.inverse (ahlforsBracket Q a x) •
        ((1 - Q a) • x - (1 - QuadraticMap.polar Q a x + Q x) • a)) := by
  rw [moebiusQuotient_def, ballTransvection_apply_zero_zero, ballTransvection_apply_zero_one,
    one_mul, ← sub_eq_add_neg, ringInverse_moebiusDenom_ballTransvection hbr, mul_smul_comm,
    ι_sub_ι_mul_one_sub_ι_mul_ι, map_smul]

/-- Whenever `ahlforsBracket Q a x` is a unit in `R`, `moebiusQuotient Q (ballTransvection Q a) x`
lies in `LinearMap.range (ι Q)`. -/
theorem moebiusQuotient_ballTransvection_mem_range_ι {Q : QuadraticForm R M} {a x : M}
    (hbr : IsUnit (ahlforsBracket Q a x)) :
    moebiusQuotient Q (ballTransvection Q a) x ∈ LinearMap.range (ι Q) := by
  rw [moebiusQuotient_ballTransvection_eq_ι hbr]; exact LinearMap.mem_range_self _ _

end CharFree

section InvertibleTwo

variable {R : Type*} {M : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]

/-- **Explicit vector formula for Ahlfors ball transvections**: when `2` and
`ahlforsBracket Q a x` are invertible in `R`,
`B_a · x = (ahlforsBracket Q a x)⁻¹ • ((1 - Q a) • x - (1 - polar Q a x + Q x) • a)`. -/
theorem moebiusAct_ballTransvection {Q : QuadraticForm R M} {a x : M}
    (hbr : IsUnit (ahlforsBracket Q a x)) :
    moebiusAct Q (ballTransvection Q a) x =
      Ring.inverse (ahlforsBracket Q a x) •
        ((1 - Q a) • x - (1 - QuadraticMap.polar Q a x + Q x) • a) := by
  rw [moebiusAct_def, moebiusQuotient_ballTransvection_eq_ι hbr, ιInv_ι]

/-- Quadratic norm identity `ahlforsBracket Q a x * Q (B_a · x) = Q (x - a)` when `2` and
`ahlforsBracket Q a x` are units in `R`. -/
theorem ahlforsBracket_mul_quadraticForm_moebiusAct_ballTransvection {Q : QuadraticForm R M}
    {a x : M} (hbr : IsUnit (ahlforsBracket Q a x)) :
    ahlforsBracket Q a x * Q (moebiusAct Q (ballTransvection Q a) x) = Q (x - a) := by
  let N : M := (1 - Q a) • x - (1 - QuadraticMap.polar Q a x + Q x) • a
  have hιN : ι Q N = (ι Q x - ι Q a) * (1 - ι Q x * ι Q a) :=
    (ι_sub_ι_mul_one_sub_ι_mul_ι Q a x).symm
  have hιN_rev : ι Q N = (1 - ι Q a * ι Q x) * (ι Q x - ι Q a) := by
    simpa only [reverse.map_mul, map_sub, reverse.map_one, reverse_ι] using congr_arg reverse hιN
  have hQN : Q N = ahlforsBracket Q a x * Q (x - a) := by
    apply algebraMap_injective Q
    calc algebraMap R (CliffordAlgebra Q) (Q N) = ι Q N * ι Q N := (ι_sq_scalar Q N).symm
      _ = (ι Q x - ι Q a) * ((1 - ι Q x * ι Q a) * (1 - ι Q a * ι Q x)) * (ι Q x - ι Q a) := by
          conv_lhs => rhs; rw [hιN_rev]
          conv_lhs => lhs; rw [hιN]
          simp only [mul_assoc]
      _ = algebraMap R _ (ahlforsBracket Q a x) * (ι Q (x - a) * ι Q (x - a)) := by
          rw [one_sub_ι_mul_ι_mul_one_sub_ι_mul_ι, ahlforsBracket_comm Q x a,
            ← Algebra.commutes (ahlforsBracket Q a x) (ι Q x - ι Q a), map_sub, mul_assoc]
      _ = algebraMap R (CliffordAlgebra Q) (ahlforsBracket Q a x * Q (x - a)) := by
          rw [ι_sq_scalar, map_mul]
  rw [moebiusAct_ballTransvection hbr, QuadraticMap.map_smul, smul_eq_mul, hQN]
  calc ahlforsBracket Q a x * (Ring.inverse (ahlforsBracket Q a x) *
          Ring.inverse (ahlforsBracket Q a x) * (ahlforsBracket Q a x * Q (x - a)))
      = (ahlforsBracket Q a x * Ring.inverse (ahlforsBracket Q a x)) *
          (Ring.inverse (ahlforsBracket Q a x) * ahlforsBracket Q a x) * Q (x - a) := by ring
    _ = Q (x - a) := by
        rw [Ring.mul_inverse_cancel _ hbr, Ring.inverse_mul_cancel _ hbr, one_mul, one_mul]

/-- **Ahlfors ball defect identity**: when `2` and `ahlforsBracket Q a x` are units in `R`,
`ahlforsBracket Q a x * (1 - Q (B_a · x)) = (1 - Q a) * (1 - Q x)`. -/
theorem ahlforsBracket_mul_one_sub_quadraticForm_moebiusAct_ballTransvection
    {Q : QuadraticForm R M} {a x : M} (hbr : IsUnit (ahlforsBracket Q a x)) :
    ahlforsBracket Q a x * (1 - Q (moebiusAct Q (ballTransvection Q a) x)) =
      (1 - Q a) * (1 - Q x) := by
  rw [mul_sub, mul_one, ahlforsBracket_mul_quadraticForm_moebiusAct_ballTransvection hbr,
    ahlforsBracket_sub_quadraticForm_sub]

/-- When `2`, `ahlforsBracket Q a x`, and `1 - Q a` are units in `R`, the denominator
`moebiusDenom Q (ballTransvection Q (-a)) (moebiusAct Q (ballTransvection Q a) x)` is a unit. -/
theorem isUnit_moebiusDenom_ballTransvection_neg_moebiusAct {Q : QuadraticForm R M} {a x : M}
    (hbr : IsUnit (ahlforsBracket Q a x)) (ha : IsUnit (1 - Q a)) :
    IsUnit (moebiusDenom Q (ballTransvection Q (-a)) (moebiusAct Q (ballTransvection Q a) x)) := by
  have hDa := isUnit_moebiusDenom_ballTransvection hbr
  have hprod := moebiusDenom_mul (ballTransvection Q (-a)) hDa
    (moebiusQuotient_ballTransvection_mem_range_ι hbr)
  rw [ballTransvection_neg_mul_ballTransvection, moebiusDenom_algebraMap] at hprod
  let uDa : (CliffordAlgebra Q)ˣ := hDa.unit
  rw [show moebiusDenom Q (ballTransvection Q (-a)) (moebiusAct Q (ballTransvection Q a) x) =
      algebraMap R (CliffordAlgebra Q) (1 - Q a) * (↑uDa⁻¹ : CliffordAlgebra Q) by
    rw [hprod, mul_assoc, ← hDa.unit_spec, Units.mul_inv, mul_one]]
  exact (ha.map (algebraMap R (CliffordAlgebra Q))).mul uDa⁻¹.isUnit

/-- **Involutive inversion of Ahlfors ball transvections**: when `2`, `ahlforsBracket Q a x`, and
`1 - Q a` are units in `R`, `B_{-a} · (B_a · x) = x`. -/
theorem moebiusAct_ballTransvection_neg_moebiusAct {Q : QuadraticForm R M} {a x : M}
    (hbr : IsUnit (ahlforsBracket Q a x)) (ha : IsUnit (1 - Q a)) :
    moebiusAct Q (ballTransvection Q (-a)) (moebiusAct Q (ballTransvection Q a) x) = x := by
  rw [← moebiusAct_mul (isUnit_moebiusDenom_ballTransvection hbr)
    (moebiusQuotient_ballTransvection_mem_range_ι hbr)
    (isUnit_moebiusDenom_ballTransvection_neg_moebiusAct hbr ha),
    ballTransvection_neg_mul_ballTransvection, moebiusAct_algebraMap_isUnit ha]

end InvertibleTwo

end BallTransvection

/-! ### Poincaré hyperbolic ball and chordal metric invariance -/

section PoincareBall

section BallDefs

variable {R : Type*} {M : Type*} [CommRing R] [PartialOrder R] [AddCommGroup M] [Module R M]

/-- The open Poincaré unit ball `{x : M | Q x < 1}` of `(M, Q)` over a partially ordered
commutative ring `R`. -/
def poincareBall (Q : QuadraticForm R M) : Set M := {x : M | Q x < 1}

/-- Explicit set definition of `PaperLib.CliffordAlgebra.poincareBall`. -/
theorem poincareBall_def (Q : QuadraticForm R M) : poincareBall Q = {x : M | Q x < 1} := by rfl

/-- Membership in `poincareBall Q` is equivalent to `Q x < 1`. -/
@[simp, grind =] theorem mem_poincareBall_iff {Q : QuadraticForm R M} {x : M} :
    x ∈ poincareBall Q ↔ Q x < 1 := by rfl

/-- `poincareBall Q` is symmetric under vector negation. -/
@[grind =] theorem neg_mem_poincareBall_iff {Q : QuadraticForm R M} {x : M} :
    -x ∈ poincareBall Q ↔ x ∈ poincareBall Q := by simp

end BallDefs

section ChordalDefs

variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The squared Poincaré hyperbolic chordal invariant `Q (x - y) / ahlforsBracket Q x y`. -/
def poincareChordalSq (Q : QuadraticForm K V) (x y : V) : K :=
  Q (x - y) / ahlforsBracket Q x y

/-- Explicit formula defining `PaperLib.CliffordAlgebra.poincareChordalSq`. -/
theorem poincareChordalSq_def (Q : QuadraticForm K V) (x y : V) :
    poincareChordalSq Q x y = Q (x - y) / ahlforsBracket Q x y := by rfl

/-- The squared Poincaré chordal invariant vanishes on the diagonal `x = y`. -/
@[simp, grind =] theorem poincareChordalSq_self (Q : QuadraticForm K V) (x : V) :
    poincareChordalSq Q x x = 0 := by simp [poincareChordalSq_def]

/-- `PaperLib.CliffordAlgebra.poincareChordalSq` is symmetric in `x` and `y`. -/
theorem poincareChordalSq_comm (Q : QuadraticForm K V) (x y : V) :
    poincareChordalSq Q x y = poincareChordalSq Q y x := by
  rw [poincareChordalSq_def, poincareChordalSq_def, ← neg_sub y x, QuadraticMap.map_neg,
    ahlforsBracket_comm]

end ChordalDefs

section OrderedField

variable {K : Type*} {V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

/-- The origin `0 : V` belongs to `poincareBall Q` over any strictly ordered field `K`. -/
theorem zero_mem_poincareBall (Q : QuadraticForm K V) : (0 : V) ∈ poincareBall Q := by simp

/-- For a nonnegative quadratic form `Q` over a strictly ordered field `K`, `ahlforsBracket Q a x`
is strictly positive for all `a, x ∈ poincareBall Q`. -/
theorem ahlforsBracket_pos_of_mem_poincareBall {Q : QuadraticForm K V} (hQ : ∀ v : V, 0 ≤ Q v)
    {a x : V} (ha : a ∈ poincareBall Q) (hx : x ∈ poincareBall Q) :
    0 < ahlforsBracket Q a x := by
  rw [ahlforsBracket_eq_quadraticForm_sub_add]
  exact add_pos_of_nonneg_of_pos (hQ (x - a)) (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hx))

/-- For a nonnegative quadratic form `Q` over a strictly ordered field `K`, `ahlforsBracket Q a x`
is nonzero for all `a, x ∈ poincareBall Q`. -/
theorem ahlforsBracket_ne_zero_of_mem_poincareBall {Q : QuadraticForm K V} (hQ : ∀ v : V, 0 ≤ Q v)
    {a x : V} (ha : a ∈ poincareBall Q) (hx : x ∈ poincareBall Q) :
    ahlforsBracket Q a x ≠ 0 :=
  (ahlforsBracket_pos_of_mem_poincareBall hQ ha hx).ne'

/-- Ahlfors ball transvections `ballTransvection Q a` (`a ∈ poincareBall Q`) map `poincareBall Q`
into itself whenever `Q` is nonnegative. -/
theorem moebiusAct_ballTransvection_mem_poincareBall {Q : QuadraticForm K V}
    (hQ : ∀ v : V, 0 ≤ Q v) {a x : V} (ha : a ∈ poincareBall Q) (hx : x ∈ poincareBall Q) :
    moebiusAct Q (ballTransvection Q a) x ∈ poincareBall Q := by
  have hpos := ahlforsBracket_pos_of_mem_poincareBall hQ ha hx
  have hprod_pos : 0 < ahlforsBracket Q a x *
      (1 - Q (moebiusAct Q (ballTransvection Q a) x)) := by
    rw [ahlforsBracket_mul_one_sub_quadraticForm_moebiusAct_ballTransvection hpos.ne'.isUnit]
    exact mul_pos (sub_pos.mpr ha) (sub_pos.mpr hx)
  exact sub_pos.mp (pos_of_mul_pos_right hprod_pos hpos.le)

/-- On `poincareBall Q` (with `Q ≥ 0`), `ballTransvection Q (-a)` is the inverse of
`ballTransvection Q a`. -/
theorem moebiusAct_ballTransvection_neg_moebiusAct_of_mem_poincareBall {Q : QuadraticForm K V}
    (hQ : ∀ v : V, 0 ≤ Q v) {a x : V} (ha : a ∈ poincareBall Q) (hx : x ∈ poincareBall Q) :
    moebiusAct Q (ballTransvection Q (-a)) (moebiusAct Q (ballTransvection Q a) x) = x := by
  exact moebiusAct_ballTransvection_neg_moebiusAct
    (ahlforsBracket_ne_zero_of_mem_poincareBall hQ ha hx).isUnit
    (sub_pos.mpr (mem_poincareBall_iff.mp ha)).ne'.isUnit

/-- On `poincareBall Q` (with `Q ≥ 0`), the squared hyperbolic chordal invariant is nonnegative. -/
theorem poincareChordalSq_nonneg {Q : QuadraticForm K V} (hQ : ∀ v : V, 0 ≤ Q v)
    {x y : V} (hx : x ∈ poincareBall Q) (hy : y ∈ poincareBall Q) :
    0 ≤ poincareChordalSq Q x y := by
  rw [poincareChordalSq_def]
  exact div_nonneg (hQ (x - y)) (ahlforsBracket_pos_of_mem_poincareBall hQ hx hy).le

/-- On `poincareBall Q` (with `Q ≥ 0`), the squared hyperbolic chordal invariant is strictly less
than `1`. -/
theorem poincareChordalSq_lt_one {Q : QuadraticForm K V} (hQ : ∀ v : V, 0 ≤ Q v)
    {x y : V} (hx : x ∈ poincareBall Q) (hy : y ∈ poincareBall Q) :
    poincareChordalSq Q x y < 1 := by
  rw [poincareChordalSq_def, div_lt_one (ahlforsBracket_pos_of_mem_poincareBall hQ hx hy)]
  have hsub : ahlforsBracket Q x y - Q (x - y) = (1 - Q x) * (1 - Q y) := by
    rw [← neg_sub y x, QuadraticMap.map_neg]; exact ahlforsBracket_sub_quadraticForm_sub Q x y
  exact sub_pos.mp (hsub.symm ▸ mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy))

/-- **Poincaré chordal metric invariance**: for any nonnegative quadratic form `Q` over a strictly
ordered field `K` and any `a, x, y ∈ poincareBall Q`, `ballTransvection Q a` preserves
`poincareChordalSq Q`. -/
theorem poincareChordalSq_moebiusAct_ballTransvection {Q : QuadraticForm K V}
    (hQ : ∀ v : V, 0 ≤ Q v) {a x y : V}
    (ha : a ∈ poincareBall Q) (hx : x ∈ poincareBall Q) (hy : y ∈ poincareBall Q) :
    poincareChordalSq Q (moebiusAct Q (ballTransvection Q a) x)
        (moebiusAct Q (ballTransvection Q a) y) = poincareChordalSq Q x y := by
  let x' : V := moebiusAct Q (ballTransvection Q a) x
  let y' : V := moebiusAct Q (ballTransvection Q a) y
  have hnx_pos := ahlforsBracket_pos_of_mem_poincareBall hQ ha hx
  have hny_pos := ahlforsBracket_pos_of_mem_poincareBall hQ ha hy
  have hxy_ne := ahlforsBracket_ne_zero_of_mem_poincareBall hQ hx hy
  have hx'y'_ne := ahlforsBracket_ne_zero_of_mem_poincareBall hQ
    (moebiusAct_ballTransvection_mem_poincareBall hQ ha hx)
    (moebiusAct_ballTransvection_mem_poincareBall hQ ha hy)
  have hdist : ahlforsBracket Q a y * ahlforsBracket Q a x * Q (x' - y') =
      (1 - Q a) ^ 2 * Q (x - y) :=
    mul_quadraticForm_moebiusAct_sub (ahlforsAdjugate_mul_ballTransvection Q a)
      (isUnit_moebiusDenom_ballTransvection hnx_pos.ne'.isUnit)
      (isUnit_moebiusDenom_ballTransvection hny_pos.ne'.isUnit)
      (moebiusQuotient_ballTransvection_mem_range_ι hnx_pos.ne'.isUnit)
      (moebiusQuotient_ballTransvection_mem_range_ι hny_pos.ne'.isUnit)
      (moebiusDenom_ballTransvection_mul_reverse Q a x)
      (reverse_mul_moebiusDenom_ballTransvection Q a y)
  have hdef_x :=
    ahlforsBracket_mul_one_sub_quadraticForm_moebiusAct_ballTransvection hnx_pos.ne'.isUnit
  have hdef_y :=
    ahlforsBracket_mul_one_sub_quadraticForm_moebiusAct_ballTransvection hny_pos.ne'.isUnit
  have hbr_eq : ∀ u v : V, ahlforsBracket Q u v = Q (u - v) + (1 - Q u) * (1 - Q v) := fun u v ↦ by
    rw [← neg_sub v u, QuadraticMap.map_neg]; exact ahlforsBracket_eq_quadraticForm_sub_add Q u v
  have hbr_dist : ahlforsBracket Q a y * ahlforsBracket Q a x * ahlforsBracket Q x' y' =
      (1 - Q a) ^ 2 * ahlforsBracket Q x y := by
    calc ahlforsBracket Q a y * ahlforsBracket Q a x * ahlforsBracket Q x' y'
        = ahlforsBracket Q a y * ahlforsBracket Q a x * Q (x' - y') +
            (ahlforsBracket Q a x * (1 - Q x')) * (ahlforsBracket Q a y * (1 - Q y')) := by
          rw [hbr_eq x' y']; ring
      _ = (1 - Q a) ^ 2 * ahlforsBracket Q x y := by rw [hdist, hdef_x, hdef_y, hbr_eq x y]; ring
  have hscale_ne : ahlforsBracket Q a y * ahlforsBracket Q a x * (1 - Q a) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hny_pos.ne' hnx_pos.ne') (pow_ne_zero 2 (sub_pos.mpr ha).ne')
  rw [poincareChordalSq_def, poincareChordalSq_def, div_eq_div_iff hx'y'_ne hxy_ne]
  apply mul_left_cancel₀ hscale_ne
  calc (ahlforsBracket Q a y * ahlforsBracket Q a x * (1 - Q a) ^ 2) *
          (Q (x' - y') * ahlforsBracket Q x y)
      = (ahlforsBracket Q a y * ahlforsBracket Q a x * Q (x' - y')) *
          ((1 - Q a) ^ 2 * ahlforsBracket Q x y) := by ring
    _ = (ahlforsBracket Q a y * ahlforsBracket Q a x * (1 - Q a) ^ 2) *
          (Q (x - y) * ahlforsBracket Q x' y') := by rw [hdist, ← hbr_dist]; ring

end OrderedField

end PoincareBall

/-! ### Rational witnesses over `ℚ²` -/

section RationalWitnesses

/-- The standard rank-two Euclidean (sum-of-squares) quadratic form on `Fin 2 → R` over any
commutative ring `R`. -/
def euclideanQuadForm2 (R : Type*) [CommRing R] : QuadraticForm R (Fin 2 → R) :=
  ∑ i : Fin 2, QuadraticMap.sq.comp (LinearMap.proj i)

/-- Explicit sum-of-projections formula defining `PaperLib.CliffordAlgebra.euclideanQuadForm2`. -/
theorem euclideanQuadForm2_def (R : Type*) [CommRing R] :
    euclideanQuadForm2 R = ∑ i : Fin 2, QuadraticMap.sq.comp (LinearMap.proj i) := by rfl

/-- Evaluating `euclideanQuadForm2 R` on `v : Fin 2 → R` yields `v 0 * v 0 + v 1 * v 1`. -/
@[simp, grind =] theorem euclideanQuadForm2_apply {R : Type*} [CommRing R] (v : Fin 2 → R) :
    euclideanQuadForm2 R v = v 0 * v 0 + v 1 * v 1 := by
  rw [euclideanQuadForm2_def, sum_apply, Fin.sum_univ_two]; rfl

/-- Over any strictly ordered commutative ring `R`, `euclideanQuadForm2 R` is nonnegative. -/
theorem euclideanQuadForm2_nonneg {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (v : Fin 2 → R) : 0 ≤ euclideanQuadForm2 R v := by
  rw [euclideanQuadForm2_apply]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- Non-vacuity witness: `poincareBall (euclideanQuadForm2 ℚ)` contains nonzero rational vectors
such as `![1 / 2, 0]`. -/
theorem exists_mem_poincareBall_euclideanQuadForm2_rat :
    ∃ v : Fin 2 → ℚ, v ≠ 0 ∧ v ∈ poincareBall (euclideanQuadForm2 ℚ) := by
  refine ⟨![(1 / 2 : ℚ), 0], fun h ↦ ?_, ?_⟩
  · have h0 := congr_fun h 0; norm_num at h0
  · rw [mem_poincareBall_iff, euclideanQuadForm2_apply]; norm_num

/-- Non-tautology witness: `poincareBall (euclideanQuadForm2 ℚ)` excludes `![1, 0]`. -/
theorem exists_notMem_poincareBall_euclideanQuadForm2_rat :
    ∃ v : Fin 2 → ℚ, v ∉ poincareBall (euclideanQuadForm2 ℚ) := by
  refine ⟨![(1 : ℚ), 0], ?_⟩
  rw [mem_poincareBall_iff, euclideanQuadForm2_apply]; norm_num

/-- On `(ℚ², Q_2)`, `a = (1/2, 0)` and `x = (0, 1/2)` have Ahlfors bracket `17 / 16`. -/
theorem ahlforsBracket_euclideanQuadForm2_rat :
    ahlforsBracket (euclideanQuadForm2 ℚ) ![(1 / 2 : ℚ), 0] ![(0 : ℚ), 1 / 2] = 17 / 16 := by
  simp only [ahlforsBracket_def, QuadraticMap.polar, euclideanQuadForm2_apply, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- On `(ℚ², Q_2)`, `B_{(1/2, 0)}` sends `(0, 1/2)` to `(-10 / 17, 6 / 17)`. -/
theorem moebiusAct_ballTransvection_euclideanQuadForm2_rat :
    moebiusAct (euclideanQuadForm2 ℚ)
        (ballTransvection (euclideanQuadForm2 ℚ) ![(1 / 2 : ℚ), 0]) ![(0 : ℚ), 1 / 2] =
      ![(-10 / 17 : ℚ), 6 / 17] := by
  have hbr : IsUnit
      (ahlforsBracket (euclideanQuadForm2 ℚ) ![(1 / 2 : ℚ), 0] ![(0 : ℚ), 1 / 2]) := by
    rw [ahlforsBracket_euclideanQuadForm2_rat]; norm_num
  rw [moebiusAct_ballTransvection hbr, ahlforsBracket_euclideanQuadForm2_rat, Ring.inverse_eq_inv']
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
      smul_eq_mul, QuadraticMap.polar, euclideanQuadForm2_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    norm_num

/-- The image `B_{(1/2, 0)} · (0, 1/2) = (-10 / 17, 6 / 17)` has norm squared `8 / 17 < 1`. -/
theorem quadraticForm_moebiusAct_ballTransvection_euclideanQuadForm2_rat :
    euclideanQuadForm2 ℚ
        (moebiusAct (euclideanQuadForm2 ℚ)
          (ballTransvection (euclideanQuadForm2 ℚ) ![(1 / 2 : ℚ), 0]) ![(0 : ℚ), 1 / 2]) =
      8 / 17 := by
  rw [moebiusAct_ballTransvection_euclideanQuadForm2_rat, euclideanQuadForm2_apply]; norm_num

/-- On `(ℚ², Q_2)`, `poincareChordalSq` between `(0, 1/2)` and `(1/3, 1/3)` equals `5 / 26`. -/
theorem poincareChordalSq_euclideanQuadForm2_rat :
    poincareChordalSq (euclideanQuadForm2 ℚ) ![(0 : ℚ), 1 / 2] ![(1 / 3 : ℚ), 1 / 3] = 5 / 26 := by
  simp only [poincareChordalSq_def, ahlforsBracket_def, QuadraticMap.polar,
    euclideanQuadForm2_apply, Pi.sub_apply, Pi.add_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- Applying `B_{(1/2, 0)}` to `(0, 1/2)` and `(1/3, 1/3)` preserves chordal distance `5 / 26`. -/
theorem poincareChordalSq_moebiusAct_euclideanQuadForm2_rat :
    poincareChordalSq (euclideanQuadForm2 ℚ)
        (moebiusAct (euclideanQuadForm2 ℚ)
          (ballTransvection (euclideanQuadForm2 ℚ) ![(1 / 2 : ℚ), 0]) ![(0 : ℚ), 1 / 2])
        (moebiusAct (euclideanQuadForm2 ℚ)
          (ballTransvection (euclideanQuadForm2 ℚ) ![(1 / 2 : ℚ), 0]) ![(1 / 3 : ℚ), 1 / 3]) =
      5 / 26 := by
  have ha : ![(1 / 2 : ℚ), 0] ∈ poincareBall (euclideanQuadForm2 ℚ) := by
    rw [mem_poincareBall_iff, euclideanQuadForm2_apply]; norm_num
  have hx : ![(0 : ℚ), 1 / 2] ∈ poincareBall (euclideanQuadForm2 ℚ) := by
    rw [mem_poincareBall_iff, euclideanQuadForm2_apply]; norm_num
  have hy : ![(1 / 3 : ℚ), 1 / 3] ∈ poincareBall (euclideanQuadForm2 ℚ) := by
    rw [mem_poincareBall_iff, euclideanQuadForm2_apply]; norm_num
  rw [poincareChordalSq_moebiusAct_ballTransvection euclideanQuadForm2_nonneg ha hx hy,
    poincareChordalSq_euclideanQuadForm2_rat]

end RationalWitnesses

end PaperLib.CliffordAlgebra
