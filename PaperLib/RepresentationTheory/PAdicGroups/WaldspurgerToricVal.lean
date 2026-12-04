module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.MulChar.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Waldspurger's Central Toric Period Formula and Rank-One Unitary Bessel Periods

Develops the algebraic and local-global harmonic-analytic foundations of Waldspurger's central
value theorem (J.-L. Waldspurger 1985, *Compos. Math.* 54, Theorem 2), B. H. Gross's definite
quaternion Brandt-genus period formalism (1987, *CMS Conf. Proc.* 7), and the rank-one unitary
$U(2) \times U(1)$ Bessel period base case of Gan--Gross--Prasad and Ichino--Ikeda over concrete
Mathlib matrix, quaternion, character, and finite-sum structures:
1. **Optimal quadratic torus embeddings**: `cartanMatrix`, `cartanMatrixLinearMap`,
   `companionToricMatrix`, `QuatToricEmbedding`, and `quatToricEmbed`, with norm/trace/charpoly,
   Cayley--Hamilton, Noether--Skolem similarity, and $U(1) \subset U(2)$ norm-one preservation.
2. **Brandt genus toric periods**: `brandtGenusMass`, `brandtToricPeriod`, `brandtPeterssonInner`,
   `brandtPeriodRatio`, and `BrandtGenusTable`, proving Cauchy--Schwarz, Eichler--Brandt Hecke
   self-adjointness, `MulChar` Weyl invariance, scalar invariance, and pure-tensor factorization.
3. **Local Satake Euler factors and Macdonald spherical integrals**: `LocalSatakePacket`,
   `macdonaldSplitIntegral_eq_euler`, `inertCompactIntegral_eq_euler`, normalized spherical unity,
   finite-support stabilization `prod_toricFactor_insert_unramified` and
   `prod_toricFactor_subset_unramified`, and `prasadSignProjector` Vogan dichotomy.
-/

@[expose] public section

namespace RepresentationTheory.PAdicGroups.WaldspurgerToricVal

open scoped BigOperators Matrix Polynomial

/-! ### 1. Optimal Quadratic Torus Embeddings in `M_2(F)` and Quaternion Algebras -/

private theorem matrix_fin_two_ext {F : Type*} {A B : Matrix (Fin 2) (Fin 2) F}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11
/-- Multiplication `(a₁ + b₁ √d)(a₂ + b₂ √d)` on coordinates `F × F` of a quadratic `F`-algebra
`F[X] / (X^2 - d)`. -/
def quadMul {F : Type*} [CommRing F] (d : F) (z w : F × F) : F × F :=
  (z.1 * w.1 + d * z.2 * w.2, z.1 * w.2 + z.2 * w.1)
/-- Galois conjugation `(a, b) ↦ (a, -b)` on coordinates `F × F` of `F[X] / (X^2 - d)`. -/
def quadConj {F : Type*} [CommRing F] (z : F × F) : F × F := (z.1, -z.2)
/-- Quadratic norm `Nm_d(a, b) = a^2 - d b^2` on `F × F`. -/
def quadNorm {F : Type*} [CommRing F] (d : F) (z : F × F) : F := z.1 ^ 2 - d * z.2 ^ 2
/-- Quadratic trace `Tr(a, b) = z.1 + (quadConj z).1` on `F × F`. -/
def quadTrace {F : Type*} [CommRing F] (z : F × F) : F := z.1 + (quadConj z).1
/-- Explicit `2 × 2` Cartan matrix optimal embedding `(a, b) ↦ [[a, d b], [b, a]]` of the
quadratic algebra `F[X] / (X^2 - d)` into `Matrix (Fin 2) (Fin 2) F`. -/
def cartanMatrix {F : Type*} [CommRing F] (d : F) (z : F × F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of ![![z.1, d * z.2], ![z.2, z.1]]
/-- `F`-linear map packaging the Cartan torus embedding `(F × F) →ₗ[F] Matrix (Fin 2) (Fin 2) F`. -/
def cartanMatrixLinearMap {F : Type*} [CommRing F] (d : F) :
    (F × F) →ₗ[F] Matrix (Fin 2) (Fin 2) F where
  toFun := cartanMatrix d
  map_add' z w := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [cartanMatrix]
      · simp [cartanMatrix, mul_add]
    · fin_cases j
      · simp [cartanMatrix]
      · simp [cartanMatrix]
  map_smul' c z := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [cartanMatrix]
      · simp [cartanMatrix]
        ring
    · fin_cases j
      · simp [cartanMatrix]
      · simp [cartanMatrix]
/-- Companion optimal toric matrix `[[tr, -nm], [1, 0]]` realizing prescribed trace and norm. -/
def companionToricMatrix {F : Type*} [CommRing F] (tr nm : F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of ![![tr, -nm], ![1, 0]]
/-- Upper-triangular intertwiner `[[1, -a], [0, b]]` conjugating the Cartan embedding to the
trace-norm companion optimal embedding whenever `b` is invertible. -/
def cartanCompanionIntertwiner {F : Type*} [CommRing F] (z : F × F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of ![![1, -z.1], ![0, z.2]]
@[scoped simp] theorem quadConj_quadConj {F : Type*} [CommRing F] (z : F × F) :
    quadConj (quadConj z) = z := by
  ext
  · rfl
  · simp [quadConj]
@[scoped simp] theorem quadTrace_eq_two_mul_fst {F : Type*} [CommRing F] (z : F × F) :
    quadTrace z = 2 * z.1 := by
  simp [quadTrace, quadConj]
  ring
theorem quadNorm_quadMul {F : Type*} [CommRing F] (d : F) (z w : F × F) :
    quadNorm d (quadMul d z w) = quadNorm d z * quadNorm d w := by
  simp only [quadNorm, quadMul]
  ring
@[scoped simp] theorem quadNorm_quadConj {F : Type*} [CommRing F] (d : F) (z : F × F) :
    quadNorm d (quadConj z) = quadNorm d z := by
  simp only [quadNorm, quadConj]
  ring
theorem quadMul_quadConj_self {F : Type*} [CommRing F] (d : F) (z : F × F) :
    quadMul d z (quadConj z) = (quadNorm d z, 0) := by
  ext
  · simp only [quadMul, quadConj, quadNorm]
    ring
  · simp only [quadMul, quadConj]
    ring
@[scoped simp] theorem cartanMatrixLinearMap_apply {F : Type*} [CommRing F] (d : F) (z : F × F) :
    cartanMatrixLinearMap d z = cartanMatrix d z := rfl
@[scoped simp] theorem cartanMatrix_one {F : Type*} [CommRing F] (d : F) :
    cartanMatrix d (1, 0) = (1 : Matrix (Fin 2) (Fin 2) F) :=
  matrix_fin_two_ext (by simp [cartanMatrix]) (by simp [cartanMatrix])
    (by simp [cartanMatrix]) (by simp [cartanMatrix])
theorem cartanMatrix_quadMul {F : Type*} [CommRing F] (d : F) (z w : F × F) :
    cartanMatrix d (quadMul d z w) = cartanMatrix d z * cartanMatrix d w := by
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_
  · simp [cartanMatrix, quadMul, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [cartanMatrix, quadMul, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [cartanMatrix, quadMul, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [cartanMatrix, quadMul, Matrix.mul_apply, Fin.sum_univ_two]
    ring
@[scoped simp] theorem trace_cartanMatrix {F : Type*} [CommRing F] (d : F) (z : F × F) :
    (cartanMatrix d z).trace = quadTrace z := by
  rw [Matrix.trace_fin_two, quadTrace_eq_two_mul_fst]
  simp [cartanMatrix]
  ring
@[scoped simp] theorem det_cartanMatrix {F : Type*} [CommRing F] (d : F) (z : F × F) :
    (cartanMatrix d z).det = quadNorm d z := by
  rw [Matrix.det_fin_two]
  simp [cartanMatrix, quadNorm]
  ring
theorem cartanMatrix_mul_quadConj {F : Type*} [CommRing F] (d : F) (z : F × F) :
    cartanMatrix d z * cartanMatrix d (quadConj z) =
      quadNorm d z • (1 : Matrix (Fin 2) (Fin 2) F) := by
  rw [← cartanMatrix_quadMul, quadMul_quadConj_self]
  exact matrix_fin_two_ext (by simp [cartanMatrix]) (by simp [cartanMatrix])
    (by simp [cartanMatrix]) (by simp [cartanMatrix])
theorem charpoly_cartanMatrix {F : Type*} [CommRing F] [Nontrivial F] (d : F) (z : F × F) :
    (cartanMatrix d z).charpoly = Polynomial.X ^ 2 - Polynomial.C (quadTrace z) * Polynomial.X +
        Polynomial.C (quadNorm d z) := by
  rw [Matrix.charpoly_fin_two, trace_cartanMatrix, det_cartanMatrix]
theorem cartanMatrix_cayley_hamilton {F : Type*} [CommRing F] (d : F) (z : F × F) :
    cartanMatrix d z ^ 2 - quadTrace z • cartanMatrix d z +
      quadNorm d z • (1 : Matrix (Fin 2) (Fin 2) F) = 0 := by
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_
  · simp [sq, cartanMatrix, quadTrace, quadConj, quadNorm]
    ring
  · simp [sq, cartanMatrix, quadTrace, quadConj, quadNorm]
    ring
  · simp [sq, cartanMatrix, quadTrace, quadConj, quadNorm]
    ring
  · simp [sq, cartanMatrix, quadTrace, quadConj, quadNorm]
    ring
theorem isUnit_cartanMatrix_iff {F : Type*} [CommRing F] (d : F) (z : F × F) :
    IsUnit (cartanMatrix d z) ↔ IsUnit (quadNorm d z) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_cartanMatrix]
theorem transpose_mul_cartanMatrix_neg_one {F : Type*} [CommRing F] (z : F × F) :
    (cartanMatrix (-1 : F) z).transpose * cartanMatrix (-1 : F) z =
      quadNorm (-1 : F) z • (1 : Matrix (Fin 2) (Fin 2) F) := by
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_
  · simp [cartanMatrix, quadNorm, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [cartanMatrix, quadNorm, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [cartanMatrix, quadNorm, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [cartanMatrix, quadNorm, Matrix.mul_apply, Fin.sum_univ_two]
    ring
@[scoped simp] theorem trace_companionToricMatrix {F : Type*} [CommRing F] (tr nm : F) :
    (companionToricMatrix tr nm).trace = tr := by
  rw [Matrix.trace_fin_two]
  simp [companionToricMatrix]
@[scoped simp] theorem det_companionToricMatrix {F : Type*} [CommRing F] (tr nm : F) :
    (companionToricMatrix tr nm).det = nm := by
  rw [Matrix.det_fin_two]
  simp [companionToricMatrix]
theorem charpoly_companion_eq_cartan {F : Type*} [CommRing F] [Nontrivial F] (d : F) (z : F × F) :
    (companionToricMatrix (quadTrace z) (quadNorm d z)).charpoly =
      (cartanMatrix d z).charpoly := by
  rw [Matrix.charpoly_fin_two, trace_companionToricMatrix, det_companionToricMatrix,
    charpoly_cartanMatrix]
@[scoped simp] theorem det_cartanCompanionIntertwiner {F : Type*} [CommRing F] (z : F × F) :
    (cartanCompanionIntertwiner z).det = z.2 := by
  rw [Matrix.det_fin_two]
  simp [cartanCompanionIntertwiner]
theorem cartanMatrix_intertwiner_companion {F : Type*} [CommRing F] (d : F) (z : F × F) :
    cartanMatrix d z * cartanCompanionIntertwiner z =
      cartanCompanionIntertwiner z * companionToricMatrix (quadTrace z) (quadNorm d z) := by
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_
  · simp [cartanMatrix, cartanCompanionIntertwiner, companionToricMatrix,
      quadTrace, quadConj, quadNorm, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [cartanMatrix, cartanCompanionIntertwiner, companionToricMatrix,
      quadTrace, quadConj, quadNorm, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [cartanMatrix, cartanCompanionIntertwiner, companionToricMatrix,
      quadTrace, quadConj, quadNorm, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [cartanMatrix, cartanCompanionIntertwiner, companionToricMatrix,
      quadTrace, quadConj, quadNorm, Matrix.mul_apply, Fin.sum_univ_two]
    ring
/-- Pure-quaternion optimal embedding specification into `QuaternionAlgebra F c1 0 c2`, carrying
the structure constants `(c1, c2)` and trace-zero generator coordinates `(u1, u2, u3)`. -/
structure QuatToricEmbedding (F : Type*) where
  /-- First quaternion structure constant `i^2 = c1`. -/
  c1 : F
  /-- Second quaternion structure constant `j^2 = c2`. -/
  c2 : F
  /-- Pure-imaginary `i`-coordinate of the embedded quadratic generator. -/
  u1 : F
  /-- Pure-imaginary `j`-coordinate of the embedded quadratic generator. -/
  u2 : F
  /-- Pure-imaginary `k`-coordinate of the embedded quadratic generator. -/
  u3 : F
/-- Quadratic discriminant `d = J^2 = c1 u1^2 + c2 u2^2 - c1 c2 u3^2` of the pure quaternion
`J = u1 i + u2 j + u3 k` in `QuaternionAlgebra F c1 0 c2`. -/
def quatEmbeddingDisc {F : Type*} [CommRing F] (L : QuatToricEmbedding F) : F :=
  L.c1 * L.u1 ^ 2 + L.c2 * L.u2 ^ 2 - L.c1 * L.c2 * L.u3 ^ 2
/-- Optimal embedding `(a, b) ↦ a + b (u1 i + u2 j + u3 k)` of `F[X] / (X^2 - d)` into the
quaternion algebra `QuaternionAlgebra F L.c1 0 L.c2`. -/
def quatToricEmbed {F : Type*} [CommRing F] (L : QuatToricEmbedding F) (z : F × F) :
    QuaternionAlgebra F L.c1 0 L.c2 := ⟨z.1, z.2 * L.u1, z.2 * L.u2, z.2 * L.u3⟩
/-- Reduced norm `Nrd(q) = (q * star q).re` on `QuaternionAlgebra F c1 0 c2`. -/
def quatReducedNorm {F : Type*} [CommRing F] (c1 c2 : F) (q : QuaternionAlgebra F c1 0 c2) : F :=
  (q * star q).re
/-- Reduced trace `Trd(q) = (q + star q).re` on `QuaternionAlgebra F c1 0 c2`. -/
def quatReducedTrace {F : Type*} [CommRing F] (c1 c2 : F) (q : QuaternionAlgebra F c1 0 c2) : F :=
  (q + star q).re
@[scoped simp] theorem quatToricEmbed_one {F : Type*} [CommRing F] (L : QuatToricEmbedding F) :
    quatToricEmbed L (1, 0) = (1 : QuaternionAlgebra F L.c1 0 L.c2) :=
  QuaternionAlgebra.ext (by simp [quatToricEmbed]) (by simp [quatToricEmbed])
    (by simp [quatToricEmbed]) (by simp [quatToricEmbed])
theorem quatToricEmbed_add {F : Type*} [CommRing F] (L : QuatToricEmbedding F) (z w : F × F) :
    quatToricEmbed L (z + w) = quatToricEmbed L z + quatToricEmbed L w :=
  QuaternionAlgebra.ext (by simp [quatToricEmbed]) (by simp [quatToricEmbed, add_mul])
    (by simp [quatToricEmbed, add_mul]) (by simp [quatToricEmbed, add_mul])
theorem quatToricEmbed_quadMul {F : Type*} [CommRing F] (L : QuatToricEmbedding F) (z w : F × F) :
    quatToricEmbed L (quadMul (quatEmbeddingDisc L) z w) =
      quatToricEmbed L z * quatToricEmbed L w := by
  ext
  · simp [quatToricEmbed, quadMul, quatEmbeddingDisc]
    ring
  · simp [quatToricEmbed, quadMul, quatEmbeddingDisc]
    ring
  · simp [quatToricEmbed, quadMul, quatEmbeddingDisc]
    ring
  · simp [quatToricEmbed, quadMul, quatEmbeddingDisc]
    ring
@[scoped simp] theorem star_quatToricEmbed {F : Type*} [CommRing F] (L : QuatToricEmbedding F)
    (z : F × F) : star (quatToricEmbed L z) = quatToricEmbed L (quadConj z) :=
  QuaternionAlgebra.ext (by simp [quatToricEmbed, quadConj]) (by simp [quatToricEmbed, quadConj])
    (by simp [quatToricEmbed, quadConj]) (by simp [quatToricEmbed, quadConj])
@[scoped simp] theorem quatReducedTrace_embed {F : Type*} [CommRing F] (L : QuatToricEmbedding F)
    (z : F × F) : quatReducedTrace L.c1 L.c2 (quatToricEmbed L z) =
      (cartanMatrix (quatEmbeddingDisc L) z).trace := by
  rw [trace_cartanMatrix, quadTrace_eq_two_mul_fst]
  simp [quatReducedTrace, quatToricEmbed]
  ring
@[scoped simp] theorem quatReducedNorm_embed {F : Type*} [CommRing F] (L : QuatToricEmbedding F)
    (z : F × F) : quatReducedNorm L.c1 L.c2 (quatToricEmbed L z) =
      (cartanMatrix (quatEmbeddingDisc L) z).det := by
  rw [det_cartanMatrix]
  simp [quatReducedNorm, quatToricEmbed, quadNorm, quatEmbeddingDisc]
  ring
theorem quatReducedNorm_mul {F : Type*} [CommRing F] (c1 c2 : F)
    (p q : QuaternionAlgebra F c1 0 c2) :
    quatReducedNorm c1 c2 (p * q) = quatReducedNorm c1 c2 p * quatReducedNorm c1 c2 q := by
  simp [quatReducedNorm]
  ring
theorem quatToricEmbed_unitary_of_norm_one {F : Type*} [CommRing F]
    (L : QuatToricEmbedding F) {z : F × F} (hz : quadNorm (quatEmbeddingDisc L) z = 1) :
    quatToricEmbed L z * star (quatToricEmbed L z) = 1 ∧
      star (quatToricEmbed L z) * quatToricEmbed L z = 1 := by
  constructor
  · rw [star_quatToricEmbed, ← quatToricEmbed_quadMul, quadMul_quadConj_self, hz,
      quatToricEmbed_one]
  · rw [star_quatToricEmbed, ← quatToricEmbed_quadMul]
    have hmul : quadMul (quatEmbeddingDisc L) (quadConj z) z = (1, 0) := by
      ext
      · calc
          (quadMul (quatEmbeddingDisc L) (quadConj z) z).1 =
              quadNorm (quatEmbeddingDisc L) z := by
            simp [quadMul, quadConj, quadNorm]
            ring
          _ = 1 := hz
      · simp [quadMul, quadConj]
        ring
    rw [hmul, quatToricEmbed_one]
/-- Ground Gaussian Cartan matrix `[[3/5, -4/5], [4/5, 3/5]]` over `ℚ` of determinant `1`. -/
def gaussianCartanMatrixQ : Matrix (Fin 2) (Fin 2) ℚ := cartanMatrix (-1 : ℚ) (3 / 5, 4 / 5)
/-- Ground Eisenstein Cartan matrix `[[1/2, -3/2], [1/2, 1/2]]` over `ℚ` of order `6`. -/
def eisensteinCartanMatrixQ : Matrix (Fin 2) (Fin 2) ℚ := cartanMatrix (-3 : ℚ) (1 / 2, 1 / 2)
/-- First ground producer for `QuatToricEmbedding ℚ`: Hurwitz pure-quaternion locus `(1, 1, 1)`
inside definite Hamilton quaternions `c1 = -1, c2 = -1`, realizing `ℚ(√-3)`. -/
def hurwitzToricEmbeddingQ : QuatToricEmbedding ℚ :=
  { c1 := -1, c2 := -1, u1 := 1, u2 := 1, u3 := 1 }
/-- Second ground producer for `QuatToricEmbedding ℚ`: all-nonzero pure-quaternion locus
`(1, 1, 1)` inside the quaternion algebra `c1 = 2, c2 = 3`, realizing `ℚ(√-1)`. -/
def indefiniteGaussianEmbeddingQ : QuatToricEmbedding ℚ :=
  { c1 := 2, c2 := 3, u1 := 1, u2 := 1, u3 := 1 }
theorem gaussianCartanMatrixQ_invariants : gaussianCartanMatrixQ.det = 1 ∧
      gaussianCartanMatrixQ.trace = 6 / 5 ∧
      gaussianCartanMatrixQ.transpose * gaussianCartanMatrixQ = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [gaussianCartanMatrixQ, det_cartanMatrix]
    norm_num [quadNorm]
  · rw [gaussianCartanMatrixQ, trace_cartanMatrix, quadTrace_eq_two_mul_fst]
    norm_num
  · rw [gaussianCartanMatrixQ, transpose_mul_cartanMatrix_neg_one]
    have hnorm : quadNorm (-1 : ℚ) (3 / 5, 4 / 5) = 1 := by norm_num [quadNorm]
    rw [hnorm, one_smul]
theorem eisensteinCartanMatrixQ_order_six : eisensteinCartanMatrixQ.det = 1 ∧
      eisensteinCartanMatrixQ.trace = 1 ∧ eisensteinCartanMatrixQ ^ 6 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [eisensteinCartanMatrixQ, det_cartanMatrix]
    norm_num [quadNorm]
  · rw [eisensteinCartanMatrixQ, trace_cartanMatrix, quadTrace_eq_two_mul_fst]
    norm_num
  · refine matrix_fin_two_ext ?_ ?_ ?_ ?_
    · norm_num [eisensteinCartanMatrixQ, cartanMatrix, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    · norm_num [eisensteinCartanMatrixQ, cartanMatrix, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    · norm_num [eisensteinCartanMatrixQ, cartanMatrix, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    · norm_num [eisensteinCartanMatrixQ, cartanMatrix, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
theorem hurwitzToricEmbeddingQ_unit_eval : quatEmbeddingDisc hurwitzToricEmbeddingQ = -3 ∧
      quatReducedNorm hurwitzToricEmbeddingQ.c1 hurwitzToricEmbeddingQ.c2
        (quatToricEmbed hurwitzToricEmbeddingQ (1 / 2, 1 / 2)) = 1 ∧
      quatReducedTrace hurwitzToricEmbeddingQ.c1 hurwitzToricEmbeddingQ.c2
        (quatToricEmbed hurwitzToricEmbeddingQ (1 / 2, 1 / 2)) = 1 := by
  refine ⟨by norm_num [quatEmbeddingDisc, hurwitzToricEmbeddingQ], ?_, ?_⟩
  · rw [quatReducedNorm_embed, det_cartanMatrix]
    norm_num [quadNorm, quatEmbeddingDisc, hurwitzToricEmbeddingQ]
  · rw [quatReducedTrace_embed, trace_cartanMatrix, quadTrace_eq_two_mul_fst]
    norm_num
theorem indefiniteGaussianEmbeddingQ_eval : quatEmbeddingDisc indefiniteGaussianEmbeddingQ = -1 ∧
      quatReducedNorm indefiniteGaussianEmbeddingQ.c1 indefiniteGaussianEmbeddingQ.c2
        (quatToricEmbed indefiniteGaussianEmbeddingQ (3 / 5, 4 / 5)) = 1 ∧
      quatReducedTrace indefiniteGaussianEmbeddingQ.c1 indefiniteGaussianEmbeddingQ.c2
        (quatToricEmbed indefiniteGaussianEmbeddingQ (3 / 5, 4 / 5)) = 6 / 5 := by
  refine ⟨by norm_num [quatEmbeddingDisc, indefiniteGaussianEmbeddingQ], ?_, ?_⟩
  · rw [quatReducedNorm_embed, det_cartanMatrix]
    norm_num [quadNorm, quatEmbeddingDisc, indefiniteGaussianEmbeddingQ]
  · rw [quatReducedTrace_embed, trace_cartanMatrix, quadTrace_eq_two_mul_fst]
    norm_num
theorem exists_quatEmbed_definite_hurwitz : ∃ L : QuatToricEmbedding ℚ,
      L.c1 = -1 ∧ L.c2 = -1 ∧ quatEmbeddingDisc L = -3 ∧
        quatReducedNorm L.c1 L.c2 (quatToricEmbed L (1 / 2, 1 / 2)) = 1 :=
  ⟨hurwitzToricEmbeddingQ, rfl, rfl, hurwitzToricEmbeddingQ_unit_eval.1,
    hurwitzToricEmbeddingQ_unit_eval.2.1⟩
theorem exists_quatEmbed_indef_gaussian : ∃ L : QuatToricEmbedding ℚ,
      L.c1 = 2 ∧ L.c2 = 3 ∧ quatEmbeddingDisc L = -1 ∧
        quatReducedNorm L.c1 L.c2 (quatToricEmbed L (3 / 5, 4 / 5)) = 1 :=
  ⟨indefiniteGaussianEmbeddingQ, rfl, rfl, indefiniteGaussianEmbeddingQ_eval.1,
    indefiniteGaussianEmbeddingQ_eval.2.1⟩

/-! ### 2. Finite-Genus Brandt Toric Periods, Petersson Pairings, and Cauchy--Schwarz -/

/-- Eichler--Brandt finite-genus mass `Mass(s, w) = ∑_{x ∈ s} w_x⁻¹` over unit-group weights `w_x`
in a characteristic-zero field `K`. -/
def brandtGenusMass {X K : Type*} [Field K] (s : Finset X) (w : X → K) : K :=
  ∑ x ∈ s, (w x)⁻¹
/-- Finite-adelic / Brandt-set toric period functional `P_χ(f) = ∑_{x ∈ s} w_x⁻¹ f(x) χ(x)`. -/
def brandtToricPeriod {X K : Type*} [Field K] (s : Finset X) (w f χ : X → K) : K :=
  ∑ x ∈ s, (w x)⁻¹ * f x * χ x
/-- `K`-linear map packaging the Brandt toric period functional `f ↦ P_χ(f)`. -/
def brandtToricPeriodLinearMap {X K : Type*} [Field K]
    (s : Finset X) (w χ : X → K) : (X → K) →ₗ[K] K where
  toFun f := brandtToricPeriod s w f χ
  map_add' f g := by
    simp only [brandtToricPeriod, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    ring
  map_smul' c f := by
    simp only [brandtToricPeriod, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    ring
/-- Weighted Petersson mass pairing `⟨f, g⟩_w = ∑_{x ∈ s} w_x⁻¹ f(x) star(g(x))`. -/
def brandtPeterssonInner {X K : Type*} [Field K] [StarRing K]
    (s : Finset X) (w f g : X → K) : K := ∑ x ∈ s, (w x)⁻¹ * f x * star (g x)
/-- Normalized squared toric period ratio `(P_χ(f) · star(P_χ(f))) / ⟨f, f⟩_w`. -/
def brandtPeriodRatio {X K : Type*} [Field K] [StarRing K]
    (s : Finset X) (w f χ : X → K) : K :=
  (brandtToricPeriod s w f χ * star (brandtToricPeriod s w f χ)) / brandtPeterssonInner s w f f
/-- Action `(T_B f)(x) = ∑_y B_{x, y} f(y)` of an Eichler--Brandt correspondence matrix `B`. -/
def brandtHeckeAct {X K : Type*} [Fintype X] [CommRing K]
    (B : Matrix X X K) (f : X → K) (x : X) : K := ∑ y : X, B x y * f y
/-- Finite Brandt genus specification on `Fin n` carrying unit weights, a Brandt--Hecke matrix,
an automorphic eigenform, and a toric ideal-class character. -/
structure BrandtGenusTable (n : ℕ) (K : Type*) where
  /-- Reduced unit-group cardinalities `w_x = |O_x^× / F^×|` on the `n` Brandt classes. -/
  unitWeight : Fin n → K
  /-- Eichler--Brandt correspondence matrix `B_{x, y}` on `Fin n`. -/
  brandtKernel : Matrix (Fin n) (Fin n) K
  /-- Automorphic eigenform values `f(x)` on `Fin n`. -/
  eigenform : Fin n → K
  /-- Toric class character values `χ(x)` on `Fin n`. -/
  toricChar : Fin n → K
/-- Total Eichler mass of a `BrandtGenusTable`. -/
def tableGenusMass {n : ℕ} {K : Type*} [Field K] (T : BrandtGenusTable n K) : K :=
  brandtGenusMass Finset.univ T.unitWeight
/-- Toric period `P_χ(f)` of a `BrandtGenusTable`. -/
def tableToricPeriod {n : ℕ} {K : Type*} [Field K] (T : BrandtGenusTable n K) : K :=
  brandtToricPeriod Finset.univ T.unitWeight T.eigenform T.toricChar
/-- Petersson squared norm `⟨f, f⟩_w` of a `BrandtGenusTable`. -/
def tablePeterssonNorm {n : ℕ} {K : Type*} [Field K] [StarRing K]
    (T : BrandtGenusTable n K) : K :=
  brandtPeterssonInner Finset.univ T.unitWeight T.eigenform T.eigenform
/-- Hecke-acted form `T_B f` of a `BrandtGenusTable`. -/
def tableHeckeForm {n : ℕ} {K : Type*} [CommRing K] (T : BrandtGenusTable n K) : Fin n → K :=
  brandtHeckeAct T.brandtKernel T.eigenform
/-- Normalized squared toric period ratio `|P_χ(f)|^2 / ⟨f, f⟩_w` of a `BrandtGenusTable`. -/
def tablePeriodRatio {n : ℕ} {K : Type*} [Field K] [StarRing K]
    (T : BrandtGenusTable n K) : K :=
  brandtPeriodRatio Finset.univ T.unitWeight T.eigenform T.toricChar
@[scoped simp] theorem brandtToricPeriodLinearMap_apply {X K : Type*} [Field K]
    (s : Finset X) (w f χ : X → K) :
    brandtToricPeriodLinearMap s w χ f = brandtToricPeriod s w f χ := rfl
theorem brandtToricPeriod_smul {X K : Type*} [Field K]
    (s : Finset X) (w : X → K) (c : K) (f χ : X → K) :
    brandtToricPeriod s w (c • f) χ = c * brandtToricPeriod s w f χ :=
  (brandtToricPeriodLinearMap s w χ).map_smul c f
theorem brandtPeterssonInner_smul_both {X K : Type*} [Field K] [StarRing K]
    (s : Finset X) (w : X → K) (c : K) (f g : X → K) :
    brandtPeterssonInner s w (c • f) (c • g) = (c * star c) * brandtPeterssonInner s w f g := by
  simp only [brandtPeterssonInner, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  ring
theorem brandtPeriodRatio_smul {X K : Type*} [Field K] [StarRing K]
    (s : Finset X) (w f χ : X → K) {c : K} (hc : c ≠ 0)
    (hff : brandtPeterssonInner s w f f ≠ 0) :
    brandtPeriodRatio s w (c • f) χ = brandtPeriodRatio s w f χ := by
  have hcs : star c ≠ 0 := star_ne_zero.mpr hc
  have hnum :
      brandtToricPeriod s w (c • f) χ * star (brandtToricPeriod s w (c • f) χ) =
        (c * star c) * (brandtToricPeriod s w f χ * star (brandtToricPeriod s w f χ)) := by
    rw [brandtToricPeriod_smul, star_mul']
    ring
  rw [brandtPeriodRatio, hnum, brandtPeterssonInner_smul_both, brandtPeriodRatio]
  field_simp [hc, hcs, hff]
private theorem lagrange_weighted_identity {X K : Type*} [Field K] [CharZero K]
    (s : Finset X) (w f g : X → K) : (∑ x ∈ s, (w x)⁻¹ * f x ^ 2) * (∑ y ∈ s, (w y)⁻¹ * g y ^ 2) -
        (∑ x ∈ s, (w x)⁻¹ * f x * g x) ^ 2 =
      (2 : K)⁻¹ * ∑ x ∈ s, ∑ y ∈ s, (w x)⁻¹ * (w y)⁻¹ * (f x * g y - f y * g x) ^ 2 := by
  have hprod :
      (∑ x ∈ s, (w x)⁻¹ * f x ^ 2) * (∑ y ∈ s, (w y)⁻¹ * g y ^ 2) =
        ∑ x ∈ s, ∑ y ∈ s, (w x)⁻¹ * (w y)⁻¹ * (f x ^ 2 * g y ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    ring
  have hsq :
      (∑ x ∈ s, (w x)⁻¹ * f x * g x) ^ 2 =
        ∑ x ∈ s, ∑ y ∈ s, (w x)⁻¹ * (w y)⁻¹ * (f x * g x * f y * g y) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    ring
  have hsymm :
      (∑ x ∈ s, ∑ y ∈ s, (w x)⁻¹ * (w y)⁻¹ * (f y ^ 2 * g x ^ 2)) =
        ∑ x ∈ s, ∑ y ∈ s, (w x)⁻¹ * (w y)⁻¹ * (f x ^ 2 * g y ^ 2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    ring
  have hterm :
      (∑ x ∈ s, ∑ y ∈ s, (w x)⁻¹ * (w y)⁻¹ * (f x * g y - f y * g x) ^ 2) =
        (∑ x ∈ s, ∑ y ∈ s, (w x)⁻¹ * (w y)⁻¹ * (f x ^ 2 * g y ^ 2)) +
          (∑ x ∈ s, ∑ y ∈ s, (w x)⁻¹ * (w y)⁻¹ * (f y ^ 2 * g x ^ 2)) -
          2 * (∑ x ∈ s, ∑ y ∈ s, (w x)⁻¹ * (w y)⁻¹ * (f x * g x * f y * g y)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    ring
  rw [hprod, hsq, hterm, hsymm]
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  field_simp [htwo]
  ring
theorem brandtToricPeriod_sq_le_mass {X K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [StarRing K] [TrivialStar K]
    (s : Finset X) {w f χ : X → K} (hw : ∀ x ∈ s, 0 < w x) (hχ : ∀ x ∈ s, χ x ^ 2 ≤ 1) :
    brandtToricPeriod s w f χ ^ 2 ≤ brandtPeterssonInner s w f f * brandtGenusMass s w := by
  have hlag := lagrange_weighted_identity s w f χ
  have hnonneg : 0 ≤ (2 : K)⁻¹ *
        ∑ x ∈ s, ∑ y ∈ s, (w x)⁻¹ * (w y)⁻¹ * (f x * χ y - f y * χ x) ^ 2 := by
    refine mul_nonneg (inv_nonneg.mpr (by norm_num)) ?_
    refine Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun y hy => ?_
    exact mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (le_of_lt (hw x hx))) (inv_nonneg.mpr (le_of_lt (hw y hy))))
      (sq_nonneg _)
  have hcs :
      brandtToricPeriod s w f χ ^ 2 ≤
        (∑ x ∈ s, (w x)⁻¹ * f x ^ 2) * (∑ y ∈ s, (w y)⁻¹ * χ y ^ 2) := by
    unfold brandtToricPeriod
    linarith [hlag, hnonneg]
  have hff : (∑ x ∈ s, (w x)⁻¹ * f x ^ 2) = brandtPeterssonInner s w f f := by
    unfold brandtPeterssonInner
    refine Finset.sum_congr rfl fun x hx => ?_
    simp [sq, mul_assoc]
  have hff_nn : 0 ≤ ∑ x ∈ s, (w x)⁻¹ * f x ^ 2 :=
    Finset.sum_nonneg fun x hx => mul_nonneg (inv_nonneg.mpr (le_of_lt (hw x hx))) (sq_nonneg _)
  have hmass : (∑ y ∈ s, (w y)⁻¹ * χ y ^ 2) ≤ brandtGenusMass s w := by
    unfold brandtGenusMass
    refine Finset.sum_le_sum fun y hy => ?_
    calc
      (w y)⁻¹ * χ y ^ 2 ≤ (w y)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (hχ y hy) (inv_nonneg.mpr (le_of_lt (hw y hy)))
      _ = (w y)⁻¹ := mul_one _
  calc
    brandtToricPeriod s w f χ ^ 2 ≤
        (∑ x ∈ s, (w x)⁻¹ * f x ^ 2) * (∑ y ∈ s, (w y)⁻¹ * χ y ^ 2) := hcs
    _ ≤ (∑ x ∈ s, (w x)⁻¹ * f x ^ 2) * brandtGenusMass s w :=
        mul_le_mul_of_nonneg_left hmass hff_nn
    _ = brandtPeterssonInner s w f f * brandtGenusMass s w := by rw [hff]
/-- Normalized period ratio Cauchy--Schwarz bound `|P_χ(f)|^2 / ⟨f, f⟩_w ≤ Mass(s, w)`. -/
theorem brandtPeriodRatio_le_genusMass {X K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [StarRing K] [TrivialStar K]
    (s : Finset X) {w f χ : X → K} (hw : ∀ x ∈ s, 0 < w x) (hχ : ∀ x ∈ s, χ x ^ 2 ≤ 1)
    (hff : 0 < brandtPeterssonInner s w f f) :
    brandtPeriodRatio s w f χ ≤ brandtGenusMass s w := by
  have hcs : brandtToricPeriod s w f χ ^ 2 ≤ brandtPeterssonInner s w f f * brandtGenusMass s w :=
    brandtToricPeriod_sq_le_mass s hw hχ
  rw [brandtPeriodRatio, star_trivial, ← sq, div_le_iff₀ hff]
  linarith
theorem brandtPetersson_hecke_selfAdjoint {X K : Type*}
    [Fintype X] [Field K] [StarRing K] {w : X → K} {B : Matrix X X K}
    (hw : ∀ x : X, w x ≠ 0) (hbal : ∀ x y : X, w x * star (B y x) = w y * B x y)
    (f g : X → K) : brandtPeterssonInner Finset.univ w (brandtHeckeAct B f) g =
      brandtPeterssonInner Finset.univ w f (brandtHeckeAct B g) := by
  have hcell : ∀ x y : X, (w x)⁻¹ * B x y = (w y)⁻¹ * star (B y x) := by
    intro x y
    field_simp [hw x, hw y]
    linear_combination -(hbal x y)
  calc
    brandtPeterssonInner Finset.univ w (brandtHeckeAct B f) g =
        ∑ x : X, ∑ y : X, ((w x)⁻¹ * B x y) * f y * star (g x) := by
      unfold brandtPeterssonInner brandtHeckeAct
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y hy => ?_
      ring
    _ = ∑ x : X, ∑ y : X, ((w y)⁻¹ * star (B y x)) * f y * star (g x) := by
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      rw [hcell x y]
    _ = ∑ y : X, ∑ x : X, (w y)⁻¹ * f y * (star (B y x) * star (g x)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun x hx => ?_
      ring
    _ = brandtPeterssonInner Finset.univ w f (brandtHeckeAct B g) := by
      unfold brandtPeterssonInner brandtHeckeAct
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [← Finset.mul_sum, star_sum]
      refine congrArg ((w y)⁻¹ * f y * ·) (Finset.sum_congr rfl fun x hx => ?_)
      rw [star_mul']
/-- Orthogonality of Hecke--Brandt eigenforms with distinct eigenvalues `λ_f ≠ star(λ_g)`. -/
theorem brandtPetersson_orthog_eigenforms {X K : Type*}
    [Fintype X] [Field K] [StarRing K]
    {w : X → K} {B : Matrix X X K} {f g : X → K} {lamF lamG : K} (hw : ∀ x : X, w x ≠ 0)
    (hbal : ∀ x y : X, w x * star (B y x) = w y * B x y)
    (hf : brandtHeckeAct B f = lamF • f) (hg : brandtHeckeAct B g = lamG • g)
    (hlen : lamF ≠ star lamG) : brandtPeterssonInner Finset.univ w f g = 0 := by
  have hadj := brandtPetersson_hecke_selfAdjoint hw hbal f g
  rw [hf, hg] at hadj
  have hleft :
      brandtPeterssonInner Finset.univ w (lamF • f) g =
        lamF * brandtPeterssonInner Finset.univ w f g := by
    simp only [brandtPeterssonInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    ring
  have hright :
      brandtPeterssonInner Finset.univ w f (lamG • g) =
        star lamG * brandtPeterssonInner Finset.univ w f g := by
    simp only [brandtPeterssonInner, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    ring
  rw [hleft, hright] at hadj
  have hsub : (lamF - star lamG) * brandtPeterssonInner Finset.univ w f g = 0 := by
    linear_combination hadj
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hlen)
/-- Weyl involution invariance of weighted toric periods on a finite genus set `s`. -/
theorem brandtToricPeriod_weyl_invariance {X K : Type*} [Field K]
    (s : Finset X) {σ : X → X} {w f χ χDual : X → K}
    (hmem : ∀ x ∈ s, σ x ∈ s) (hinv : ∀ x ∈ s, σ (σ x) = x)
    (hw : ∀ x ∈ s, w (σ x) = w x) (hf : ∀ x ∈ s, f (σ x) = f x)
    (hχ : ∀ x ∈ s, χDual x = χ (σ x)) :
    brandtToricPeriod s w f χDual = brandtToricPeriod s w f χ := by
  unfold brandtToricPeriod
  refine Finset.sum_bij (fun x hx => σ x) (fun x hx => hmem x hx) ?_ ?_ ?_
  · intro x₁ hx₁ x₂ hx₂ heq
    calc
      x₁ = σ (σ x₁) := (hinv x₁ hx₁).symm
      _ = σ (σ x₂) := congrArg σ heq
      _ = x₂ := hinv x₂ hx₂
  · intro y hy
    exact ⟨σ y, hmem y hy, hinv y hy⟩
  · intro x hx
    rw [hw x hx, hf x hx, hχ x hx]
theorem brandtToricPeriod_mulChar_inv_eq {G K : Type*} [CommGroup G] [Field K]
    (s : Finset G) {w f : G → K} (χ : MulChar G K) (hmem : ∀ g ∈ s, g⁻¹ ∈ s)
    (hw : ∀ g ∈ s, w g⁻¹ = w g) (hf : ∀ g ∈ s, f g⁻¹ = f g) :
    brandtToricPeriod s w f (fun g => (χ⁻¹) g) = brandtToricPeriod s w f (fun g => χ g) := by
  refine brandtToricPeriod_weyl_invariance s hmem (fun g hg => inv_inv g) hw hf ?_
  intro g hg
  rw [MulChar.inv_apply_eq_inv']
  have hmul : χ g * χ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  exact inv_eq_of_mul_eq_one_right hmul
theorem brandtToricPeriod_mulChar_orthog {G K : Type*}
    [CommGroup G] [Fintype G] [Field K] {w f : G → K} {χ : MulChar G K}
    (hw : ∀ g : G, w g = w 1) (hf : ∀ g : G, f g = f 1) (hχ : χ ≠ 1) :
    brandtToricPeriod (Finset.univ : Finset G) w f (fun g => χ g) = 0 := by
  have hsum : (∑ g : G, χ g) = 0 := by
    obtain ⟨h, hh⟩ : ∃ h : G, χ h ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hχ
      ext g
      rw [hall g, MulChar.one_apply (Units.isUnit g)]
    have hshift : χ h * (∑ g : G, χ g) = ∑ g : G, χ g := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft h) (fun g => χ h * χ g) (fun g => χ g)
        fun g => (map_mul χ h g).symm
    have hdiff : (χ h - 1) * (∑ g : G, χ g) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hh)
  unfold brandtToricPeriod
  have hfactor : (∑ g : G, (w g)⁻¹ * f g * χ g) = (w 1)⁻¹ * f 1 * (∑ g : G, χ g) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [hw g, hf g]
  rw [hfactor, hsum, mul_zero]
private theorem star_prod_univ {ι K : Type*} [Fintype ι] [CommSemiring K] [StarRing K]
    (h : ι → K) : star (∏ i : ι, h i) = ∏ i : ι, star (h i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, star_mul', ih, mul_comm]
theorem brandtToricPeriod_pureTensor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] {K : Type*} [Field K]
    (w f χ : ∀ i, X i → K) : brandtToricPeriod (Finset.univ : Finset (∀ i, X i))
      (fun x => ∏ i, w i (x i)) (fun x => ∏ i, f i (x i)) (fun x => ∏ i, χ i (x i)) =
      ∏ i : ι, brandtToricPeriod Finset.univ (w i) (f i) (χ i) := by
  unfold brandtToricPeriod
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  dsimp only
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
/-- Pure-tensor adelic factorization of the weighted Petersson inner product across places. -/
theorem brandtPeterssonInner_pureTensor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] {K : Type*} [Field K] [StarRing K]
    (w f g : ∀ i, X i → K) : brandtPeterssonInner (Finset.univ : Finset (∀ i, X i))
      (fun x => ∏ i, w i (x i)) (fun x => ∏ i, f i (x i)) (fun x => ∏ i, g i (x i)) =
      ∏ i : ι, brandtPeterssonInner Finset.univ (w i) (f i) (g i) := by
  unfold brandtPeterssonInner
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  dsimp only
  rw [star_prod_univ, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
/-- Pure-tensor adelic factorization of the normalized squared toric period ratio across places. -/
theorem brandtPeriodRatio_pureTensor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] {K : Type*} [Field K] [StarRing K]
    (w f χ : ∀ i, X i → K) : brandtPeriodRatio (Finset.univ : Finset (∀ i, X i))
      (fun x => ∏ i, w i (x i)) (fun x => ∏ i, f i (x i)) (fun x => ∏ i, χ i (x i)) =
      ∏ i : ι, brandtPeriodRatio Finset.univ (w i) (f i) (χ i) := by
  unfold brandtPeriodRatio
  rw [brandtToricPeriod_pureTensor, brandtPeterssonInner_pureTensor, star_prod_univ,
    ← Finset.prod_mul_distrib, Finset.prod_div_distrib]
/-- First ground producer for `BrandtGenusTable`: 2-class supersingular genus at prime level
`D = 11` (`w = (2, 3)`, `B(2) = [[1, 2], [3, 0]]`, cuspidal newform `f = (2, -3)`). -/
def level11BrandtTableQ : BrandtGenusTable 2 ℚ :=
  { unitWeight := ![2, 3], brandtKernel := Matrix.of ![![1, 2], ![3, 0]],
    eigenform := ![2, -3], toricChar := ![1, -1] }
/-- Second ground producer for `BrandtGenusTable`: 3-class supersingular genus at prime level
`D = 23` (`w = (2, 3, 1)`, Hecke kernel `B(2) + B(2)^2`, cuspidal eigenform `f = (4, -3, -1)`). -/
def level23BrandtTableQ : BrandtGenusTable 3 ℚ :=
  { unitWeight := ![2, 3, 1], brandtKernel := Matrix.of ![![4, 2, 6], ![3, 3, 6], ![3, 2, 7]],
    eigenform := ![4, -3, -1], toricChar := ![1, -1, -1] }
theorem level11BrandtTableQ_eval : tableGenusMass level11BrandtTableQ = 5 / 6 ∧
      tablePeterssonNorm level11BrandtTableQ = 5 ∧ tableToricPeriod level11BrandtTableQ = 2 ∧
      tablePeriodRatio level11BrandtTableQ = 4 / 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [tableGenusMass, brandtGenusMass, level11BrandtTableQ, Fin.sum_univ_two]
  · norm_num [tablePeterssonNorm, brandtPeterssonInner, level11BrandtTableQ, Fin.sum_univ_two]
  · norm_num [tableToricPeriod, brandtToricPeriod, level11BrandtTableQ, Fin.sum_univ_two]
  · norm_num [tablePeriodRatio, brandtPeriodRatio, brandtToricPeriod, brandtPeterssonInner,
      level11BrandtTableQ, Fin.sum_univ_two]
theorem level11BrandtTableQ_hecke :
    tableHeckeForm level11BrandtTableQ = (-2 : ℚ) • level11BrandtTableQ.eigenform := by
  ext i
  fin_cases i
  · norm_num [tableHeckeForm, brandtHeckeAct, level11BrandtTableQ, Fin.sum_univ_two]
  · norm_num [tableHeckeForm, brandtHeckeAct, level11BrandtTableQ, Fin.sum_univ_two]
theorem level23BrandtTableQ_eval : tableGenusMass level23BrandtTableQ = 11 / 6 ∧
      tablePeterssonNorm level23BrandtTableQ = 12 ∧ tableToricPeriod level23BrandtTableQ = 4 ∧
      tablePeriodRatio level23BrandtTableQ = 4 / 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [tableGenusMass, brandtGenusMass, level23BrandtTableQ, Fin.sum_univ_three]
  · norm_num [tablePeterssonNorm, brandtPeterssonInner, level23BrandtTableQ, Fin.sum_univ_three]
  · norm_num [tableToricPeriod, brandtToricPeriod, level23BrandtTableQ, Fin.sum_univ_three]
  · norm_num [tablePeriodRatio, brandtPeriodRatio, brandtToricPeriod, brandtPeterssonInner,
      level23BrandtTableQ, Fin.sum_univ_three]
theorem level23BrandtTableQ_hecke :
    tableHeckeForm level23BrandtTableQ = (1 : ℚ) • level23BrandtTableQ.eigenform := by
  ext i
  fin_cases i
  · norm_num [tableHeckeForm, brandtHeckeAct, level23BrandtTableQ, Fin.sum_univ_three]
  · norm_num [tableHeckeForm, brandtHeckeAct, level23BrandtTableQ, Fin.sum_univ_three]
  · norm_num [tableHeckeForm, brandtHeckeAct, level23BrandtTableQ, Fin.sum_univ_three]
theorem exists_brandtGenusTable_level11 : ∃ T : BrandtGenusTable 2 ℚ, tableGenusMass T = 5 / 6 ∧
        tableHeckeForm T = (-2 : ℚ) • T.eigenform ∧ tablePeriodRatio T = 4 / 5 :=
  ⟨level11BrandtTableQ, level11BrandtTableQ_eval.1, level11BrandtTableQ_hecke,
    level11BrandtTableQ_eval.2.2.2⟩
theorem exists_brandtGenusTable_level23 : ∃ T : BrandtGenusTable 3 ℚ, tableGenusMass T = 11 / 6 ∧
        tableHeckeForm T = (1 : ℚ) • T.eigenform ∧ tablePeriodRatio T = 4 / 3 :=
  ⟨level23BrandtTableQ, level23BrandtTableQ_eval.1, level23BrandtTableQ_hecke,
    level23BrandtTableQ_eval.2.2.2⟩

/-! ### 3. Local Satake Euler Factors and Unramified Spherical Matrix Integrals -/

/-- Local Satake, twist, quadratic-splitting, and residue-cardinality specification at a finite
place `v` of `F` for a quadratic extension `E_v / F_v`. -/
structure LocalSatakePacket (K : Type*) where
  /-- First Satake parameter `α_v` of the unramified `GL_2(F_v)` / `U(2)(F_v)` packet. -/
  alpha : K
  /-- Second Satake parameter `β_v` (satisfying `α_v · β_v = 1` on trivial central character). -/
  beta : K
  /-- Central twist parameter `ξ_v` (with split companion `(ξ_v · q_v)⁻¹`). -/
  xi : K
  /-- Local quadratic class-field character sign `η_v ∈ {1, -1, 0}` (split, inert, ramified). -/
  eta : ℤ
  /-- Residue field cardinality `q_v` (`2 ≤ q_v`). -/
  qCard : ℕ
/-- Local inverse zeta value `ζ_{F,v}(2)⁻¹ = 1 - q_v⁻²`. -/
def invLocalZetaTwo {K : Type*} [Field K] (q : ℕ) : K := 1 - ((q : K) ^ 2)⁻¹
/-- Local zeta factor `ζ_{F,v}(2) = (1 - q_v⁻²)⁻¹`. -/
def localZetaTwo {K : Type*} [Field K] (q : ℕ) : K := (invLocalZetaTwo q)⁻¹
/-- Local inverse quadratic `L`-factor `L_v(1, η_v)⁻¹ = 1 - η_v · q_v⁻¹`. -/
def invLocalQuadraticL {K : Type*} [Field K] (η : ℤ) (q : ℕ) : K :=
  1 - (η : K) * (q : K)⁻¹
/-- Local quadratic `L`-factor `L_v(1, η_v) = (1 - η_v · q_v⁻¹)⁻¹`. -/
def localQuadraticL {K : Type*} [Field K] (η : ℤ) (q : ℕ) : K :=
  (invLocalQuadraticL η q)⁻¹
/-- Local inverse adjoint `L`-factor
`L_v(1, π_v, Ad)⁻¹ = (1 - α β⁻¹ q⁻¹)(1 - q⁻¹)(1 - β α⁻¹ q⁻¹)`. -/
def invLocalAdjointL {K : Type*} [Field K] (α β : K) (q : ℕ) : K :=
  (1 - α * β⁻¹ * (q : K)⁻¹) * (1 - (q : K)⁻¹) * (1 - β * α⁻¹ * (q : K)⁻¹)
/-- Local adjoint `L`-factor `L_v(1, π_v, Ad)`. -/
def localAdjointL {K : Type*} [Field K] (α β : K) (q : ℕ) : K :=
  (invLocalAdjointL α β q)⁻¹
/-- Split-place degree-4 inverse central base-change `L`-factor
`L_v(1/2, BC(π_v) × χ_v)⁻¹` with Satake pair `(α, β)` and split twist `(ξ, (ξ q)⁻¹)`. -/
def invSplitCentralBCL {K : Type*} [Field K] (α β ξ : K) (q : ℕ) : K :=
  (1 - α * ξ) * (1 - β * ξ) * (1 - α * (ξ * (q : K))⁻¹) * (1 - β * (ξ * (q : K))⁻¹)
/-- Split-place central base-change `L`-factor `L_v(1/2, BC(π_v) × χ_v)`. -/
def splitCentralBCL {K : Type*} [Field K] (α β ξ : K) (q : ℕ) : K :=
  (invSplitCentralBCL α β ξ q)⁻¹
/-- Inert-place quadratic base-change inverse central `L`-factor
`(1 - α^2 ξ q⁻¹)(1 - β^2 ξ⁻¹ q⁻¹)`. -/
def invInertCentralBCL {K : Type*} [Field K] (α β ξ : K) (q : ℕ) : K :=
  (1 - α ^ 2 * ξ * (q : K)⁻¹) * (1 - β ^ 2 * ξ⁻¹ * (q : K)⁻¹)
/-- Inert-place central base-change `L`-factor `L_v(1/2, BC(π_v) × χ_v)`. -/
def inertCentralBCL {K : Type*} [Field K] (α β ξ : K) (q : ℕ) : K :=
  (invInertCentralBCL α β ξ q)⁻¹
/-- Macdonald spherical c-function coefficient `(1 - β α⁻¹ q⁻¹) / (1 - β α⁻¹)`. -/
def macdonaldCoeff {K : Type*} [Field K] (α β : K) (q : ℕ) : K :=
  (1 - β * α⁻¹ * (q : K)⁻¹) / (1 - β * α⁻¹)
/-- Unramified spherical matrix-coefficient integral on the split torus `A(F_v) / Z(F_v)` obtained
by summing Macdonald's bilateral spherical series against `(ξ^n)` and `((ξ q)^{-n})`. -/
def macdonaldSplitIntegral {K : Type*} [Field K] (α β ξ : K) (q : ℕ) : K :=
  (1 + (q : K)⁻¹)⁻¹ *
    (macdonaldCoeff α β q *
        ((1 - α * ξ)⁻¹ + α * (ξ * (q : K))⁻¹ * (1 - α * (ξ * (q : K))⁻¹)⁻¹) +
      macdonaldCoeff β α q * ((1 - β * ξ)⁻¹ + β * (ξ * (q : K))⁻¹ * (1 - β * (ξ * (q : K))⁻¹)⁻¹))
/-- Packet-level unramified Euler quotient reading all 5 fields of `LocalSatakePacket K`. -/
def packetEulerQuotient {K : Type*} [Field K] (P : LocalSatakePacket K) : K :=
  if P.eta = 1 then
    (localZetaTwo P.qCard * splitCentralBCL P.alpha P.beta P.xi P.qCard) /
      (localQuadraticL P.eta P.qCard * localAdjointL P.alpha P.beta P.qCard)
  else
    (localZetaTwo P.qCard * inertCentralBCL P.alpha P.beta P.xi P.qCard) /
      (localQuadraticL P.eta P.qCard * localAdjointL P.alpha P.beta P.qCard)
/-- Normalized Prasad--Waldspurger--Ichino--Ikeda local toric integral `α_v^♮(φ_v, χ_v)`. -/
def normalizedLocalToricFactor {K : Type*} [Field K]
    (η : ℤ) (q : ℕ) (adL bcL rawIntegral : K) : K :=
  ((localQuadraticL η q * adL) / (localZetaTwo q * bcL)) * rawIntegral
/-- Local Prasad--Tunnell--Saito sign projector `(1 + ε_v · ϵ_v(B)) / 2`. -/
def prasadSignProjector {K : Type*} [Field K] (epsLocal hasseInv : K) : K :=
  (1 + epsLocal * hasseInv) / 2
private theorem one_sub_inv_nat_ne_zero {K : Type*} [Field K] [CharZero K]
    {q : ℕ} (hq : 2 ≤ q) : 1 - (q : K)⁻¹ ≠ 0 := by
  have hqk : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  intro h
  have h1 : (1 : K) = (q : K)⁻¹ := eq_of_sub_eq_zero h
  have hm := congrArg (· * (q : K)) h1
  rw [one_mul, inv_mul_cancel₀ hqk] at hm
  have hqn : q = 1 := by exact_mod_cast hm
  omega
private theorem one_add_inv_nat_ne_zero {K : Type*} [Field K] [CharZero K]
    {q : ℕ} (hq : 2 ≤ q) : 1 + (q : K)⁻¹ ≠ 0 := by
  have hqk : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  intro h
  have hm := congrArg (· * (q : K)) h
  rw [add_mul, one_mul, inv_mul_cancel₀ hqk, zero_mul] at hm
  have hqn : (q : ℤ) + 1 = 0 := by exact_mod_cast hm
  omega
private theorem one_sub_mul_inv_ne_zero {K : Type*} [Field K]
    {a b : K} (hb : b ≠ 0) (hne : a ≠ b) : 1 - a * b⁻¹ ≠ 0 := by
  intro h
  apply hne
  have h1 : (1 : K) = a / b := by
    rw [div_eq_mul_inv]
    exact eq_of_sub_eq_zero h
  exact ((div_eq_one_iff_eq hb).mp h1.symm)
theorem invLocalZetaTwo_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {q : ℕ} (hq : 2 ≤ q) : 0 < invLocalZetaTwo (K := K) q := by
  unfold invLocalZetaTwo
  have hqk : (2 : K) ≤ (q : K) := by exact_mod_cast hq
  have hq2 : (4 : K) ≤ (q : K) ^ 2 := by nlinarith
  have hinv : ((q : K) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  linarith
theorem localZetaTwo_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {q : ℕ} (hq : 2 ≤ q) : 0 < localZetaTwo (K := K) q := inv_pos.mpr (invLocalZetaTwo_pos hq)
@[scoped simp] theorem invLocalQuadraticL_zero {K : Type*} [Field K] (q : ℕ) :
    invLocalQuadraticL (0 : ℤ) q = (1 : K) := by simp [invLocalQuadraticL]
theorem localQuadraticL_split_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {q : ℕ} (hq : 2 ≤ q) : 0 < localQuadraticL (K := K) 1 q := by
  unfold localQuadraticL invLocalQuadraticL
  have h2 : (2 : K) ≤ (q : K) := by exact_mod_cast hq
  have hinv : (q : K)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  refine inv_pos.mpr ?_
  push_cast
  linarith
theorem localQuadraticL_inert_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {q : ℕ} (hq : 2 ≤ q) : 0 < localQuadraticL (K := K) (-1) q := by
  unfold localQuadraticL invLocalQuadraticL
  have h2 : (2 : K) ≤ (q : K) := by exact_mod_cast hq
  have hinv : 0 < (q : K)⁻¹ := inv_pos.mpr (by linarith)
  refine inv_pos.mpr ?_
  push_cast
  linarith
theorem invLocalAdjointL_swap {K : Type*} [Field K] [CharZero K]
    {α β : K} {q : ℕ} (hα : α ≠ 0) (hβ : β ≠ 0) (hq : 2 ≤ q) :
    invLocalAdjointL β α q = invLocalAdjointL α β q := by
  have hqk : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold invLocalAdjointL
  field_simp [hα, hβ, hqk]
theorem invSplitCentralBCL_weyl_xi {K : Type*} [Field K] [CharZero K]
    (α β : K) {ξ : K} {q : ℕ} (hξ : ξ ≠ 0) (hq : 2 ≤ q) :
    invSplitCentralBCL α β ((ξ * (q : K))⁻¹) q = invSplitCentralBCL α β ξ q := by
  have hqk : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdual : ((ξ * (q : K))⁻¹ * (q : K))⁻¹ = ξ := by field_simp [hξ, hqk]
  unfold invSplitCentralBCL
  rw [hdual]
  ring
theorem invInertCentralBCL_swap {K : Type*} [Field K] [CharZero K]
    (α β : K) {q : ℕ} (hq : 2 ≤ q) :
    invInertCentralBCL β α 1 q = invInertCentralBCL α β 1 q := by
  have hqk : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold invInertCentralBCL
  field_simp [hqk]
/-- Macdonald spherical c-function sum identity `c(α, β) + c(β, α) = 1 + q⁻¹`. -/
theorem macdonaldCoeff_sum_eq {K : Type*} [Field K] [CharZero K]
    {α β : K} {q : ℕ} (hα : α ≠ 0) (hβ : β ≠ 0) (hne : α ≠ β) (hq : 2 ≤ q) :
    macdonaldCoeff α β q + macdonaldCoeff β α q = 1 + (q : K)⁻¹ := by
  have hqk : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 := one_sub_mul_inv_ne_zero hα hne.symm
  have hd2 := one_sub_mul_inv_ne_zero hβ hne
  unfold macdonaldCoeff
  field_simp [hα, hβ, hd1, hd2, hqk]
  ring
private theorem bilateral_geom_sum {K : Type*} [Field K]
    {r r' : K} (hr : 1 - r ≠ 0) (hr' : 1 - r' ≠ 0) :
    (1 - r)⁻¹ + r' * (1 - r')⁻¹ = (1 - r * r') / ((1 - r) * (1 - r')) := by
  field_simp [hr, hr']
  ring
private theorem macdonald_combine {K : Type*} [Field K] {cα cβ nα nβ dα1 dα2 dβ1 dβ2 : K}
    (hdα : dα1 ≠ 0) (hdα' : dα2 ≠ 0) (hdβ : dβ1 ≠ 0) (hdβ' : dβ2 ≠ 0)
    (hcα : cα ≠ 0) (hcβ : cβ ≠ 0) :
    (nα / cα) * (nβ / (dα1 * dα2)) + (nβ / cβ) * (nα / (dβ1 * dβ2)) =
      (nα * nβ * (cα⁻¹ * (dβ1 * dβ2) + cβ⁻¹ * (dα1 * dα2))) /
        (dα1 * dβ1 * dα2 * dβ2) := by field_simp [hdα, hdα', hdβ, hdβ', hcα, hcβ]
/-- **Unramified Spherical Toric Matrix-Integral Theorem (Split Case, Waldspurger Prop. 7)**. -/
theorem macdonaldSplitIntegral_eq_euler {K : Type*} [Field K] [CharZero K]
    {α β ξ : K} {q : ℕ} (hq : 2 ≤ q) (hαβ : α * β = 1) (hne : α ≠ β) (hξ : ξ ≠ 0)
    (hf1 : 1 - α * ξ ≠ 0) (hf2 : 1 - β * ξ ≠ 0)
    (hf3 : 1 - α * (ξ * (q : K))⁻¹ ≠ 0) (hf4 : 1 - β * (ξ * (q : K))⁻¹ ≠ 0)
    (had : invLocalAdjointL α β q ≠ 0) : macdonaldSplitIntegral α β ξ q =
      (localZetaTwo q * splitCentralBCL α β ξ q) /
        (localQuadraticL 1 q * localAdjointL α β q) := by
  have hqk : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hα : α ≠ 0 := left_ne_zero_of_mul_eq_one hαβ
  have hβ : β ≠ 0 := right_ne_zero_of_mul_eq_one hαβ
  have hsub : α - β ≠ 0 := sub_ne_zero.mpr hne
  have hd1 := one_sub_mul_inv_ne_zero hα hne.symm
  have hd2 := one_sub_mul_inv_ne_zero hβ hne
  have hqm1 := one_sub_inv_nat_ne_zero (K := K) hq
  have hqp1 := one_add_inv_nat_ne_zero (K := K) hq
  have hbc : invSplitCentralBCL α β ξ q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hf1 hf2) hf3) hf4
  have hrα : α * ξ * (α * (ξ * (q : K))⁻¹) = α * β⁻¹ * (q : K)⁻¹ := by
    rw [inv_eq_of_mul_eq_one_left hαβ]
    field_simp [hξ, hqk]
  have hrβ : β * ξ * (β * (ξ * (q : K))⁻¹) = β * α⁻¹ * (q : K)⁻¹ := by
    rw [inv_eq_of_mul_eq_one_right hαβ]
    field_simp [hξ, hqk]
  unfold macdonaldSplitIntegral
  rw [bilateral_geom_sum hf1 hf3, bilateral_geom_sum hf2 hf4, hrα, hrβ]
  have hcancel : (1 - β * α⁻¹)⁻¹ * ((1 - β * ξ) * (1 - β * (ξ * (q : K))⁻¹)) +
        (1 - α * β⁻¹)⁻¹ * ((1 - α * ξ) * (1 - α * (ξ * (q : K))⁻¹)) = 1 - (q : K)⁻¹ := by
    have hc1 : (1 - β * α⁻¹)⁻¹ = α / (α - β) := by field_simp [hα, hd1, hsub]
    have hc2 : (1 - α * β⁻¹)⁻¹ = -β / (α - β) := by
      field_simp [hβ, hd2, hsub]
      ring
    have he1 : (1 - β * ξ) * (1 - β * (ξ * (q : K))⁻¹) =
        1 - β * (ξ + (ξ * (q : K))⁻¹) + β ^ 2 * (q : K)⁻¹ := by
      field_simp [hξ, hqk]
      ring
    have he2 : (1 - α * ξ) * (1 - α * (ξ * (q : K))⁻¹) =
        1 - α * (ξ + (ξ * (q : K))⁻¹) + α ^ 2 * (q : K)⁻¹ := by
      field_simp [hξ, hqk]
      ring
    rw [hc1, hc2, he1, he2]
    have hnum : α * (1 - β * (ξ + (ξ * (q : K))⁻¹) + β ^ 2 * (q : K)⁻¹) -
            β * (1 - α * (ξ + (ξ * (q : K))⁻¹) + α ^ 2 * (q : K)⁻¹) =
          (α - β) * (1 - (q : K)⁻¹) := by
      calc
        α * (1 - β * (ξ + (ξ * (q : K))⁻¹) + β ^ 2 * (q : K)⁻¹) -
            β * (1 - α * (ξ + (ξ * (q : K))⁻¹) + α ^ 2 * (q : K)⁻¹) =
            (α - β) - (α * β) * (α - β) * (q : K)⁻¹ := by ring
        _ = (α - β) - 1 * (α - β) * (q : K)⁻¹ := by rw [hαβ]
        _ = (α - β) * (1 - (q : K)⁻¹) := by ring
    calc
      α / (α - β) * (1 - β * (ξ + (ξ * (q : K))⁻¹) + β ^ 2 * (q : K)⁻¹) +
          -β / (α - β) * (1 - α * (ξ + (ξ * (q : K))⁻¹) + α ^ 2 * (q : K)⁻¹) =
        (α * (1 - β * (ξ + (ξ * (q : K))⁻¹) + β ^ 2 * (q : K)⁻¹) -
          β * (1 - α * (ξ + (ξ * (q : K))⁻¹) + α ^ 2 * (q : K)⁻¹)) / (α - β) := by ring
      _ = ((α - β) * (1 - (q : K)⁻¹)) / (α - β) := by rw [hnum]
      _ = 1 - (q : K)⁻¹ := mul_div_cancel_left₀ _ hsub
  have hstep :
      macdonaldCoeff α β q *
          ((1 - α * β⁻¹ * (q : K)⁻¹) / ((1 - α * ξ) * (1 - α * (ξ * (q : K))⁻¹))) +
        macdonaldCoeff β α q *
          ((1 - β * α⁻¹ * (q : K)⁻¹) / ((1 - β * ξ) * (1 - β * (ξ * (q : K))⁻¹))) =
        ((1 - β * α⁻¹ * (q : K)⁻¹) * (1 - α * β⁻¹ * (q : K)⁻¹) *
          ((1 - β * α⁻¹)⁻¹ * ((1 - β * ξ) * (1 - β * (ξ * (q : K))⁻¹)) +
            (1 - α * β⁻¹)⁻¹ * ((1 - α * ξ) * (1 - α * (ξ * (q : K))⁻¹)))) /
          invSplitCentralBCL α β ξ q := by
    unfold macdonaldCoeff invSplitCentralBCL
    exact macdonald_combine hf1 hf3 hf2 hf4 hd1 hd2
  rw [hstep, hcancel]
  have had_eq : (1 - β * α⁻¹ * (q : K)⁻¹) * (1 - α * β⁻¹ * (q : K)⁻¹) * (1 - (q : K)⁻¹) =
        invLocalAdjointL α β q := by
    unfold invLocalAdjointL
    ring
  have hzeta_eq : invLocalZetaTwo (K := K) q = invLocalQuadraticL 1 q * (1 + (q : K)⁻¹) := by
    unfold invLocalZetaTwo invLocalQuadraticL
    push_cast
    field_simp [hqk]
    ring
  have hql : invLocalQuadraticL (K := K) 1 q ≠ 0 := by
    unfold invLocalQuadraticL
    push_cast
    rw [one_mul]
    exact hqm1
  rw [had_eq]
  unfold localZetaTwo splitCentralBCL localQuadraticL localAdjointL
  rw [hzeta_eq]
  set pPlus : K := 1 + (q : K)⁻¹
  field_simp [hqp1, hql, hbc, had]
/-- **Unramified Spherical Toric Matrix-Integral Theorem (Inert Case, Waldspurger Prop. 7)**. -/
theorem inertCompactIntegral_eq_euler {K : Type*} [Field K] [CharZero K]
    {α β : K} {q : ℕ} (hq : 2 ≤ q) (hαβ : α * β = 1)
    (hi1 : 1 - α ^ 2 * (q : K)⁻¹ ≠ 0) (hi2 : 1 - β ^ 2 * (q : K)⁻¹ ≠ 0) :
    (localZetaTwo q * inertCentralBCL α β 1 q) /
      (localQuadraticL (-1) q * localAdjointL α β q) = 1 := by
  have hqk : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqm1 := one_sub_inv_nat_ne_zero (K := K) hq
  have hqp1 := one_add_inv_nat_ne_zero (K := K) hq
  have hbc : invInertCentralBCL α β 1 q ≠ 0 := by
    unfold invInertCentralBCL
    simp only [mul_one, inv_one]
    exact mul_ne_zero hi1 hi2
  have had_eq : invLocalAdjointL α β q = (1 - (q : K)⁻¹) * invInertCentralBCL α β 1 q := by
    unfold invLocalAdjointL invInertCentralBCL
    rw [inv_eq_of_mul_eq_one_left hαβ, inv_eq_of_mul_eq_one_right hαβ]
    simp only [mul_one, inv_one]
    ring
  have hzeta_eq : invLocalZetaTwo (K := K) q = (1 - (q : K)⁻¹) * invLocalQuadraticL (-1) q := by
    unfold invLocalZetaTwo invLocalQuadraticL
    push_cast
    field_simp [hqk]
    ring
  have hql : invLocalQuadraticL (K := K) (-1) q ≠ 0 := by
    unfold invLocalQuadraticL
    push_cast
    simpa [sub_neg_eq_add] using hqp1
  unfold localZetaTwo inertCentralBCL localQuadraticL localAdjointL
  rw [had_eq, hzeta_eq]
  set pMinus : K := 1 - (q : K)⁻¹
  field_simp [hqm1, hql, hbc]
theorem normalizedSplitSpherical_eq_one {K : Type*} [Field K] [CharZero K]
    {α β ξ : K} {q : ℕ} (hq : 2 ≤ q) (hαβ : α * β = 1) (hne : α ≠ β) (hξ : ξ ≠ 0)
    (hf1 : 1 - α * ξ ≠ 0) (hf2 : 1 - β * ξ ≠ 0)
    (hf3 : 1 - α * (ξ * (q : K))⁻¹ ≠ 0) (hf4 : 1 - β * (ξ * (q : K))⁻¹ ≠ 0)
    (had : invLocalAdjointL α β q ≠ 0) :
    normalizedLocalToricFactor 1 q (localAdjointL α β q) (splitCentralBCL α β ξ q)
      (macdonaldSplitIntegral α β ξ q) = 1 := by
  rw [macdonaldSplitIntegral_eq_euler hq hαβ hne hξ hf1 hf2 hf3 hf4 had]
  unfold normalizedLocalToricFactor
  have hqk : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq : 1 - ((q : K) ^ 2)⁻¹ = (1 - (q : K)⁻¹) * (1 + (q : K)⁻¹) := by
    field_simp [hqk]
    ring
  have hz2 : localZetaTwo (K := K) q ≠ 0 := by
    unfold localZetaTwo invLocalZetaTwo
    rw [hsq]
    exact inv_ne_zero (mul_ne_zero (one_sub_inv_nat_ne_zero hq) (one_add_inv_nat_ne_zero hq))
  have hql : localQuadraticL (K := K) 1 q ≠ 0 := by
    unfold localQuadraticL invLocalQuadraticL
    push_cast
    rw [one_mul]
    exact inv_ne_zero (one_sub_inv_nat_ne_zero hq)
  have had' : localAdjointL α β q ≠ 0 := inv_ne_zero had
  have hbc' : splitCentralBCL α β ξ q ≠ 0 :=
    inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf1 hf2) hf3) hf4)
  field_simp [hz2, hql, had', hbc']
theorem normalizedInertSpherical_eq_one {K : Type*} [Field K] [CharZero K]
    {α β : K} {q : ℕ} (hq : 2 ≤ q) (hαβ : α * β = 1)
    (hi1 : 1 - α ^ 2 * (q : K)⁻¹ ≠ 0) (hi2 : 1 - β ^ 2 * (q : K)⁻¹ ≠ 0) :
    normalizedLocalToricFactor (-1) q (localAdjointL α β q) (inertCentralBCL α β 1 q) 1 = 1 := by
  have heul := inertCompactIntegral_eq_euler hq hαβ hi1 hi2
  unfold normalizedLocalToricFactor
  rw [mul_one, ← inv_div, heul, inv_one]
theorem prod_toricFactor_insert_unramified {V K : Type*} [DecidableEq V] [Field K]
    (S : Finset V) {v₀ : V} (hv₀ : v₀ ∉ S) (η : V → ℤ) (q : V → ℕ) (adL bcL rawInt : V → K)
    (hunram : normalizedLocalToricFactor (η v₀) (q v₀) (adL v₀) (bcL v₀) (rawInt v₀) = 1) :
    (∏ v ∈ insert v₀ S, normalizedLocalToricFactor (η v) (q v) (adL v) (bcL v) (rawInt v)) =
      ∏ v ∈ S, normalizedLocalToricFactor (η v) (q v) (adL v) (bcL v) (rawInt v) := by
  rw [Finset.prod_insert hv₀, hunram, one_mul]
theorem prod_toricFactor_subset_unramified {V K : Type*} [Field K]
    {S S' : Finset V} (hsub : S ⊆ S') (η : V → ℤ) (q : V → ℕ) (adL bcL rawInt : V → K)
    (hunram : ∀ v ∈ S', v ∉ S →
      normalizedLocalToricFactor (η v) (q v) (adL v) (bcL v) (rawInt v) = 1) :
    (∏ v ∈ S, normalizedLocalToricFactor (η v) (q v) (adL v) (bcL v) (rawInt v)) =
      ∏ v ∈ S', normalizedLocalToricFactor (η v) (q v) (adL v) (bcL v) (rawInt v) :=
  Finset.prod_subset hsub hunram
theorem prasadSignProjector_idem {K : Type*} [Field K] [CharZero K]
    {epsLocal hasseInv : K} (heps : epsLocal ^ 2 = 1) (hhasse : hasseInv ^ 2 = 1) :
    prasadSignProjector epsLocal hasseInv ^ 2 = prasadSignProjector epsLocal hasseInv := by
  unfold prasadSignProjector
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  have hsq : (1 + epsLocal * hasseInv) ^ 2 = 2 * (1 + epsLocal * hasseInv) := by
    calc
      (1 + epsLocal * hasseInv) ^ 2 =
          1 + 2 * (epsLocal * hasseInv) + epsLocal ^ 2 * hasseInv ^ 2 := by ring
      _ = 1 + 2 * (epsLocal * hasseInv) + 1 * 1 := by rw [heps, hhasse]
      _ = 2 * (1 + epsLocal * hasseInv) := by ring
  rw [div_pow, hsq]
  field_simp [htwo]
theorem prasadSignProjector_eq_one_iff {K : Type*} [Field K] [CharZero K]
    {epsLocal hasseInv : K} (hhasse : hasseInv ^ 2 = 1) :
    prasadSignProjector epsLocal hasseInv = 1 ↔ epsLocal = hasseInv := by
  unfold prasadSignProjector
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  constructor
  · intro h
    have hm : 1 + epsLocal * hasseInv = 1 * 2 := (div_eq_iff htwo).mp h
    have hprod : epsLocal * hasseInv = 1 := by linear_combination hm
    calc
      epsLocal = epsLocal * hasseInv ^ 2 := by rw [hhasse, mul_one]
      _ = (epsLocal * hasseInv) * hasseInv := by ring
      _ = hasseInv := by rw [hprod, one_mul]
  · intro h
    rw [h, ← sq, hhasse]
    field_simp [htwo]
    ring
theorem prasadSignProjector_eq_zero_iff {K : Type*} [Field K] [CharZero K]
    {epsLocal hasseInv : K} (hhasse : hasseInv ^ 2 = 1) :
    prasadSignProjector epsLocal hasseInv = 0 ↔ epsLocal = -hasseInv := by
  unfold prasadSignProjector
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  constructor
  · intro h
    have hm : 1 + epsLocal * hasseInv = 0 := (div_eq_zero_iff.mp h).resolve_right htwo
    have hprod : epsLocal * hasseInv = -1 := by linear_combination hm
    calc
      epsLocal = epsLocal * hasseInv ^ 2 := by rw [hhasse, mul_one]
      _ = (epsLocal * hasseInv) * hasseInv := by ring
      _ = -hasseInv := by rw [hprod, neg_one_mul]
  · intro h
    rw [h, neg_mul, ← sq, hhasse]
    simp
/-- Local Vogan packet dichotomy: across the split matrix inner form (`+1`) and division
quaternion inner form (`-1`), the Prasad--Tunnell--Saito projectors sum to `1`. -/
@[scoped simp]
theorem prasadSignProjector_vogan_sum {K : Type*} [Field K] [CharZero K] (epsLocal : K) :
    prasadSignProjector epsLocal 1 + prasadSignProjector epsLocal (-1) = 1 := by
  unfold prasadSignProjector
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  field_simp [htwo]
  ring
/-- Ground split Satake packet over `ℚ` at residue prime `q = 2`. -/
def splitPacketTwoQ : LocalSatakePacket ℚ :=
  { alpha := 6 / 5, beta := 5 / 6, xi := 3 / 4, eta := 1, qCard := 2 }
/-- Ground split Satake packet over `ℚ` at residue prime `q = 3`. -/
def splitPacketThreeQ : LocalSatakePacket ℚ :=
  { alpha := 3 / 2, beta := 2 / 3, xi := 3 / 5, eta := 1, qCard := 3 }
/-- Ground split Satake packet over `ℚ` at residue prime `q = 5`. -/
def splitPacketFiveQ : LocalSatakePacket ℚ :=
  { alpha := 5 / 3, beta := 3 / 5, xi := 1 / 2, eta := 1, qCard := 5 }
/-- Ground inert Satake packet over `ℚ` at residue prime `q = 2`. -/
def inertPacketTwoQ : LocalSatakePacket ℚ :=
  { alpha := 6 / 5, beta := 5 / 6, xi := 1, eta := -1, qCard := 2 }
/-- Ground inert Satake packet over `ℚ` at residue prime `q = 3`. -/
def inertPacketThreeQ : LocalSatakePacket ℚ :=
  { alpha := 3 / 2, beta := 2 / 3, xi := 1, eta := -1, qCard := 3 }
/-- Ground inert Satake packet over `ℚ` at residue prime `q = 5`. -/
def inertPacketFiveQ : LocalSatakePacket ℚ :=
  { alpha := 5 / 3, beta := 3 / 5, xi := 1, eta := -1, qCard := 5 }
theorem splitPacket_q235_euler_eval : 0 < packetEulerQuotient splitPacketTwoQ ∧
      0 < packetEulerQuotient splitPacketThreeQ ∧ 0 < packetEulerQuotient splitPacketFiveQ := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [packetEulerQuotient, splitPacketTwoQ, localZetaTwo, invLocalZetaTwo,
      splitCentralBCL, invSplitCentralBCL, localQuadraticL, invLocalQuadraticL,
      localAdjointL, invLocalAdjointL]
  · norm_num [packetEulerQuotient, splitPacketThreeQ, localZetaTwo, invLocalZetaTwo,
      splitCentralBCL, invSplitCentralBCL, localQuadraticL, invLocalQuadraticL,
      localAdjointL, invLocalAdjointL]
  · norm_num [packetEulerQuotient, splitPacketFiveQ, localZetaTwo, invLocalZetaTwo,
      splitCentralBCL, invSplitCentralBCL, localQuadraticL, invLocalQuadraticL,
      localAdjointL, invLocalAdjointL]
theorem inertPacket_q235_euler_eval : packetEulerQuotient inertPacketTwoQ = 1 ∧
      packetEulerQuotient inertPacketThreeQ = 1 ∧ packetEulerQuotient inertPacketFiveQ = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [packetEulerQuotient, inertPacketTwoQ, localZetaTwo, invLocalZetaTwo,
      inertCentralBCL, invInertCentralBCL, localQuadraticL, invLocalQuadraticL,
      localAdjointL, invLocalAdjointL]
  · norm_num [packetEulerQuotient, inertPacketThreeQ, localZetaTwo, invLocalZetaTwo,
      inertCentralBCL, invInertCentralBCL, localQuadraticL, invLocalQuadraticL,
      localAdjointL, invLocalAdjointL]
  · norm_num [packetEulerQuotient, inertPacketFiveQ, localZetaTwo, invLocalZetaTwo,
      inertCentralBCL, invInertCentralBCL, localQuadraticL, invLocalQuadraticL,
      localAdjointL, invLocalAdjointL]
theorem exists_localSatakePacket_split_two : ∃ P : LocalSatakePacket ℚ,
      P.qCard = 2 ∧ P.eta = 1 ∧ P.alpha * P.beta = 1 ∧ 0 < packetEulerQuotient P :=
  ⟨splitPacketTwoQ, rfl, rfl, by norm_num [splitPacketTwoQ], splitPacket_q235_euler_eval.1⟩
theorem exists_localSatakePacket_inert_three : ∃ P : LocalSatakePacket ℚ,
      P.qCard = 3 ∧ P.eta = -1 ∧ P.alpha * P.beta = 1 ∧ packetEulerQuotient P = 1 :=
  ⟨inertPacketThreeQ, rfl, rfl, by norm_num [inertPacketThreeQ], inertPacket_q235_euler_eval.2.1⟩

end RepresentationTheory.PAdicGroups.WaldspurgerToricVal
