module

public import PaperLib.AlgebraicGeometry.ThetaFunction.Characteristic
public import PaperLib.NumericalAnalysis.FastFourier.CircuitCombinators
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Sylvester Walsh–Hadamard Matrices, Fast Walsh–Hadamard Transforms, and Quadratic Sign Circuits

This module formalizes Sylvester and normalized Walsh–Hadamard matrices on Boolean hypercubes
$\mathbb{F}_2^k = (\mathrm{Fin}\, k \to \mathrm{ZMod}\, 2)$, straight-line Fast Walsh–Hadamard
Transform (FWHT) arithmetic circuits built on `NumericalAnalysis.ArithmeticCircuit` using native
addition and subtraction gates (`addPair`, `subPair`), and linear-size recursive sign-table
circuits for binary linear and quadratic forms:

1. **Binary sign character helpers and orthogonality** (`AlgebraicGeometry.zmod2Sign`):
   unitary membership over $\ast$-rings (`NumericalAnalysis.zmod2Sign_mem_unitary`), ring-hom
   naturality (`NumericalAnalysis.map_zmod2Sign`), and hypercube character orthogonality
   (`NumericalAnalysis.sum_zmod2Sign_dotProduct`) derived from `AlgebraicGeometry.sum_walshSign`.
2. **Sylvester and normalized Walsh–Hadamard matrices** (`Matrix.zmod2SylvesterHadamard`,
   `Matrix.walshHadamardMatrix`): symmetry, square identity $S_{R, k}^2 = 2^k I$, the
   `Matrix.IsHadamard` property over any commutative $\ast$-ring, Kronecker product recurrences,
   and real orthogonality and involutivity $H_k^2 = I$.
3. **Fast Walsh–Hadamard Transform arithmetic circuits**
   (`NumericalAnalysis.ArithmeticCircuit.fwhtUnnormCircuit`,
   `NumericalAnalysis.ArithmeticCircuit.fwhtCircuit`): recursive butterfly circuits computing
   $v \mapsto S_{K, k} v$ in exact gate size $k \cdot 2^k$ and depth $\le k$ (using native
   size-$1$, depth-$1$ `subPair`), together with the normalized real FWHT circuit computing
   $v \mapsto H_k v$ in exact gate size $(k + 1) 2^k$ and depth $\le k + 1$.
4. **Fast diagonal linear and quadratic sign circuits**
   (`NumericalAnalysis.ArithmeticCircuit.linearSignCircuit`, `NumericalAnalysis.strictUpperQuad`,
   `NumericalAnalysis.ArithmeticCircuit.upperQuadSignCircuit`): zero-input recursive fan-out
   circuits computing $x \mapsto \chi_K(r \cdot x)$ in gate size $2^k - 1 \le 2^k$ and depth
   $\le k$, and computing $x \mapsto \chi_K(Q_M(x))$ in gate size $2 \cdot 2^k - k - 2 \le 2 \cdot
   2^k$ and depth $\le k$, together with explicit $k = 2$ separation witnesses.

## Main declarations

- **Sign character helpers**:
  `NumericalAnalysis.zmod2Sign_eq_neg_one_pow`, `NumericalAnalysis.zmod2Sign_eq_one_or_neg_one`,
  `NumericalAnalysis.zmod2Sign_neg`, `NumericalAnalysis.zmod2Sign_sq`,
  `NumericalAnalysis.map_zmod2Sign`, `NumericalAnalysis.star_zmod2Sign`,
  `NumericalAnalysis.zmod2Sign_mem_unitary`, `NumericalAnalysis.sum_zmod2Sign_dotProduct`.
- **Walsh–Hadamard matrices**:
  `Matrix.finOneProdEquiv`, `Matrix.zmod2SylvesterHadamard`, `Matrix.zmod2SylvesterHadamard_symm`,
  `Matrix.zmod2SylvesterHadamard_mul_self`, `Matrix.isHadamard_zmod2SylvesterHadamard`,
  `Matrix.zmod2SylvesterHadamard_succ_eq_kronecker`, `Matrix.walshHadamardMatrix`,
  `Matrix.walshHadamardMatrix_symm`, `Matrix.walshHadamardMatrix_mul_self`,
  `Matrix.walshHadamardMatrix_mem_unitary`, `Matrix.mulVec_walshHadamardMatrix_mulVec`,
  `Matrix.walshHadamardMatrix_succ_eq_kronecker`.
- **Hypercube combinators and FWHT circuits**:
  `NumericalAnalysis.ArithmeticCircuit.cubeMap`,
  `NumericalAnalysis.ArithmeticCircuit.scaleCube`,
  `NumericalAnalysis.ArithmeticCircuit.mulCube`,
  `NumericalAnalysis.ArithmeticCircuit.butterflyPair`,
  `NumericalAnalysis.ArithmeticCircuit.butterflyLayer`,
  `NumericalAnalysis.ArithmeticCircuit.fwhtHalves`,
  `NumericalAnalysis.ArithmeticCircuit.fwhtUnnormCircuit`,
  `NumericalAnalysis.ArithmeticCircuit.eval_fwhtUnnormCircuit`,
  `NumericalAnalysis.ArithmeticCircuit.size_fwhtUnnormCircuit`,
  `NumericalAnalysis.ArithmeticCircuit.size_fwhtUnnormCircuit_le`,
  `NumericalAnalysis.ArithmeticCircuit.depth_fwhtUnnormCircuit_le`,
  `NumericalAnalysis.hasCircuitSize_zmod2SylvesterHadamard_mulVec`,
  `NumericalAnalysis.ArithmeticCircuit.fwhtCircuit`,
  `NumericalAnalysis.ArithmeticCircuit.eval_fwhtCircuit`,
  `NumericalAnalysis.ArithmeticCircuit.size_fwhtCircuit`,
  `NumericalAnalysis.ArithmeticCircuit.size_fwhtCircuit_le`,
  `NumericalAnalysis.ArithmeticCircuit.depth_fwhtCircuit_le`,
  `NumericalAnalysis.hasCircuitSize_walshHadamardMatrix_mulVec`.
- **Linear and quadratic sign circuits & witnesses**:
  `NumericalAnalysis.ArithmeticCircuit.linearSignCircuit`,
  `NumericalAnalysis.ArithmeticCircuit.eval_linearSignCircuit`,
  `NumericalAnalysis.ArithmeticCircuit.size_linearSignCircuit_add_one`,
  `NumericalAnalysis.ArithmeticCircuit.size_linearSignCircuit_le`,
  `NumericalAnalysis.ArithmeticCircuit.depth_linearSignCircuit_le`,
  `NumericalAnalysis.strictUpperQuad`, `NumericalAnalysis.strictUpperQuad_cons`,
  `NumericalAnalysis.ArithmeticCircuit.upperQuadSignCircuit`,
  `NumericalAnalysis.ArithmeticCircuit.eval_upperQuadSignCircuit`,
  `NumericalAnalysis.ArithmeticCircuit.eval_upperQuadSignCircuit_of_strictUpper`,
  `NumericalAnalysis.ArithmeticCircuit.size_upperQuadSignCircuit_add`,
  `NumericalAnalysis.ArithmeticCircuit.size_upperQuadSignCircuit_le`,
  `NumericalAnalysis.ArithmeticCircuit.depth_upperQuadSignCircuit_le`,
  `NumericalAnalysis.not_hasCircuitSize_zmod2SylvesterHadamard_two_zero`,
  `NumericalAnalysis.fwht_two_real_witness`.
-/

public section

open scoped Matrix

namespace NumericalAnalysis

/-! ### Binary Sign Character Helpers and Hypercube Orthogonality -/

section ZMod2Sign

private lemma zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 :=
  (zmod2_eq_zero_or_one a).resolve_left ha

private lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    (∑ b : ZMod 2, f b) = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rw [huniv, Finset.sum_pair h01]

/-- `AlgebraicGeometry.zmod2Sign R a` equals `(-1 : R) ^ a.val` in any commutative ring `R`. -/
theorem zmod2Sign_eq_neg_one_pow (R : Type*) [CommRing R] (a : ZMod 2) :
    AlgebraicGeometry.zmod2Sign R a = (-1 : R) ^ a.val := by
  rw [AlgebraicGeometry.zmod2Sign_def]

/-- Every value of `AlgebraicGeometry.zmod2Sign R` is either `1` or `-1`. -/
theorem zmod2Sign_eq_one_or_neg_one (R : Type*) [CommRing R] (a : ZMod 2) :
    AlgebraicGeometry.zmod2Sign R a = 1 ∨ AlgebraicGeometry.zmod2Sign R a = -1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp

/-- `AlgebraicGeometry.zmod2Sign R` is invariant under negation in `ZMod 2`. -/
@[grind =]
theorem zmod2Sign_neg (R : Type*) [CommRing R] (a : ZMod 2) :
    AlgebraicGeometry.zmod2Sign R (-a) = AlgebraicGeometry.zmod2Sign R a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rfl

/-- Square of `AlgebraicGeometry.zmod2Sign R a` equals `1`. -/
@[simp, grind =]
theorem zmod2Sign_sq (R : Type*) [CommRing R] (a : ZMod 2) :
    AlgebraicGeometry.zmod2Sign R a ^ 2 = 1 := by
  rw [sq, AlgebraicGeometry.zmod2Sign_mul_self]

/-- `AlgebraicGeometry.zmod2Sign` commutes with any ring homomorphism `f : R →+* S`. -/
theorem map_zmod2Sign {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : ZMod 2) :
    f (AlgebraicGeometry.zmod2Sign R a) = AlgebraicGeometry.zmod2Sign S a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp

/-- `AlgebraicGeometry.zmod2Sign R` is fixed by `star` in any commutative `*-ring`. -/
@[simp, grind =]
theorem star_zmod2Sign (R : Type*) [CommRing R] [StarRing R] (a : ZMod 2) :
    star (AlgebraicGeometry.zmod2Sign R a) = AlgebraicGeometry.zmod2Sign R a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp

/-- Every value of `AlgebraicGeometry.zmod2Sign R` lies in `unitary R` for any commutative
`*-ring` `R`. -/
theorem zmod2Sign_mem_unitary (R : Type*) [CommRing R] [StarRing R] (a : ZMod 2) :
    AlgebraicGeometry.zmod2Sign R a ∈ unitary R := by
  rw [Unitary.mem_iff, star_zmod2Sign, AlgebraicGeometry.zmod2Sign_mul_self]
  exact ⟨rfl, rfl⟩

/-- Character orthogonality on `Fin k → ZMod 2` over any commutative ring `R`: summing
`AlgebraicGeometry.zmod2Sign R (z ⬝ᵥ u)` over `u : Fin k → ZMod 2` yields `2 ^ k` if `z = 0`
and `0` otherwise. -/
theorem sum_zmod2Sign_dotProduct (R : Type*) [CommRing R] (k : ℕ) (z : Fin k → ZMod 2) :
    (∑ u : Fin k → ZMod 2, AlgebraicGeometry.zmod2Sign R (z ⬝ᵥ u)) =
      if z = 0 then (2 ^ k : R) else 0 := by
  simpa [AlgebraicGeometry.walshSign_apply, dotProduct] using
    AlgebraicGeometry.sum_walshSign (R := R) k z

end ZMod2Sign

end NumericalAnalysis

/-! ### Sylvester Walsh–Hadamard and Normalized Walsh–Hadamard Matrices -/

namespace Matrix

open scoped Matrix Kronecker
open NumericalAnalysis

/-- Explicit coordinate-splitting equivalence between `(Fin 1 → α) × (Fin k → α)` and
`Fin (k + 1) → α`. -/
def finOneProdEquiv (α : Type*) (k : ℕ) : (Fin 1 → α) × (Fin k → α) ≃ (Fin (k + 1) → α) where
  toFun p := Fin.cons (p.1 0) p.2
  invFun x := (fun _ ↦ x 0, Fin.tail x)
  left_inv p := by
    ext i
    · fin_cases i; simp
    · simp
  right_inv x := Fin.cons_self_tail x

/-- Unfolding equation for `Matrix.finOneProdEquiv`. -/
theorem finOneProdEquiv_def (α : Type*) (k : ℕ) (p : (Fin 1 → α) × (Fin k → α)) :
    finOneProdEquiv α k p = Fin.cons (p.1 0) p.2 := by rfl

/-- Evaluation of `Matrix.finOneProdEquiv`. -/
@[simp, grind =]
theorem finOneProdEquiv_apply (α : Type*) (k : ℕ) (p : (Fin 1 → α) × (Fin k → α)) :
    finOneProdEquiv α k p = Fin.cons (p.1 0) p.2 := by rfl

/-- Evaluation of `(Matrix.finOneProdEquiv α k).symm`. -/
@[simp, grind =]
theorem finOneProdEquiv_symm_apply (α : Type*) (k : ℕ) (x : Fin (k + 1) → α) :
    (finOneProdEquiv α k).symm x = (fun _ ↦ x 0, Fin.tail x) := by rfl

/-- The unnormalized Sylvester Walsh–Hadamard matrix on `Fin k → ZMod 2` over a commutative ring
`R`, with `(x, w)`-entry `AlgebraicGeometry.zmod2Sign R (x ⬝ᵥ w)`. -/
def zmod2SylvesterHadamard (R : Type*) [CommRing R] (k : ℕ) :
    Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) R :=
  Matrix.of fun x w ↦ AlgebraicGeometry.zmod2Sign R (x ⬝ᵥ w)

/-- Unfolding equation for `Matrix.zmod2SylvesterHadamard`. -/
theorem zmod2SylvesterHadamard_def (R : Type*) [CommRing R] (k : ℕ) :
    zmod2SylvesterHadamard R k =
      Matrix.of fun x w ↦ AlgebraicGeometry.zmod2Sign R (x ⬝ᵥ w) := by rfl

/-- Entry formula for `Matrix.zmod2SylvesterHadamard`. -/
@[simp, grind =]
theorem zmod2SylvesterHadamard_apply (R : Type*) [CommRing R] (k : ℕ) (x w : Fin k → ZMod 2) :
    zmod2SylvesterHadamard R k x w = AlgebraicGeometry.zmod2Sign R (x ⬝ᵥ w) := by rfl

/-- Entry formula of `Matrix.zmod2SylvesterHadamard` in terms of `(-1 : R) ^ (x ⬝ᵥ w).val`. -/
theorem zmod2SylvesterHadamard_apply_eq_neg_one_pow (R : Type*) [CommRing R] (k : ℕ)
    (x w : Fin k → ZMod 2) : zmod2SylvesterHadamard R k x w = (-1 : R) ^ (x ⬝ᵥ w).val :=
  zmod2Sign_eq_neg_one_pow R (x ⬝ᵥ w)

/-- Zeroth output coordinate of `(zmod2SylvesterHadamard R k) *ᵥ v` equals `∑ x, v x`. -/
@[simp, grind =]
theorem zmod2SylvesterHadamard_mulVec_zero_apply (R : Type*) [CommRing R] (k : ℕ)
    (v : (Fin k → ZMod 2) → R) :
    (zmod2SylvesterHadamard R k *ᵥ v) 0 = ∑ x : Fin k → ZMod 2, v x := by
  simp [Matrix.mulVec, dotProduct]

/-- Every Sylvester Walsh–Hadamard matrix is symmetric. -/
theorem zmod2SylvesterHadamard_symm (R : Type*) [CommRing R] (k : ℕ) :
    (zmod2SylvesterHadamard R k).IsSymm := by
  ext x w
  simp [Matrix.transpose_apply, dotProduct_comm]

/-- Transpose of `Matrix.zmod2SylvesterHadamard R k` is itself. -/
@[simp, grind =]
theorem transpose_zmod2SylvesterHadamard (R : Type*) [CommRing R] (k : ℕ) :
    (zmod2SylvesterHadamard R k)ᵀ = zmod2SylvesterHadamard R k :=
  zmod2SylvesterHadamard_symm R k

/-- Conjugate transpose of `Matrix.zmod2SylvesterHadamard R k` is itself over any commutative
`*-ring`. -/
@[simp, grind =]
theorem conjTranspose_zmod2SylvesterHadamard (R : Type*) [CommRing R] [StarRing R] (k : ℕ) :
    (zmod2SylvesterHadamard R k)ᴴ = zmod2SylvesterHadamard R k := by
  ext x w
  simp [Matrix.conjTranspose_apply, dotProduct_comm]

/-- Orthogonality identity `S * S = 2 ^ k • 1` for `Matrix.zmod2SylvesterHadamard R k`. -/
theorem zmod2SylvesterHadamard_mul_self (R : Type*) [CommRing R] (k : ℕ) :
    zmod2SylvesterHadamard R k * zmod2SylvesterHadamard R k =
      (2 ^ k : R) • (1 : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) R) := by
  ext x y
  rw [Matrix.mul_apply]
  have hterm : ∀ u : Fin k → ZMod 2,
      zmod2SylvesterHadamard R k x u * zmod2SylvesterHadamard R k u y =
        AlgebraicGeometry.zmod2Sign R ((x + y) ⬝ᵥ u) := by
    intro u
    rw [zmod2SylvesterHadamard_apply, zmod2SylvesterHadamard_apply, dotProduct_comm u y,
      ← AlgebraicGeometry.zmod2Sign_add, ← add_dotProduct]
  simp_rw [hterm]
  rw [sum_zmod2Sign_dotProduct R k (x + y)]
  have hab : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
  have hxy : x + y = 0 ↔ x = y := by simp [funext_iff, hab]
  simp [hxy, Matrix.one_apply]

/-- Over any commutative `*-ring` `R` (including `ℝ`, `ℤ`, and `ℂ`),
`Matrix.zmod2SylvesterHadamard R k` is a Hadamard matrix. -/
theorem isHadamard_zmod2SylvesterHadamard (R : Type*) [CommRing R] [StarRing R] (k : ℕ) :
    (zmod2SylvesterHadamard R k).IsHadamard where
  apply_mem x w := zmod2Sign_mem_unitary R (x ⬝ᵥ w)
  mul_conjTranspose := by
    rw [conjTranspose_zmod2SylvesterHadamard, zmod2SylvesterHadamard_mul_self]
    simp
  conjTranspose_mul := by
    rw [conjTranspose_zmod2SylvesterHadamard, zmod2SylvesterHadamard_mul_self]
    simp

/-- Kronecker product recurrence for Sylvester Walsh–Hadamard matrices along `finOneProdEquiv`. -/
theorem zmod2SylvesterHadamard_succ_eq_kronecker (R : Type*) [CommRing R] (k : ℕ) :
    zmod2SylvesterHadamard R (k + 1) =
      Matrix.reindex (finOneProdEquiv (ZMod 2) k) (finOneProdEquiv (ZMod 2) k)
        (zmod2SylvesterHadamard R 1 ⊗ₖ zmod2SylvesterHadamard R k) := by
  ext x w
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, dotProduct, Fin.sum_univ_succ, Fin.tail,
    AlgebraicGeometry.zmod2Sign_add]

/-- Kronecker product recurrence indexed by `Fin.consEquiv` on
`ZMod 2 × (Fin k → ZMod 2)`. -/
theorem zmod2SylvesterHadamard_succ_eq_consEquiv_kronecker (R : Type*) [CommRing R] (k : ℕ) :
    zmod2SylvesterHadamard R (k + 1) =
      Matrix.reindex (Fin.consEquiv (fun _ ↦ ZMod 2)) (Fin.consEquiv (fun _ ↦ ZMod 2))
        ((Matrix.of fun a b : ZMod 2 ↦ AlgebraicGeometry.zmod2Sign R (a * b)) ⊗ₖ
          zmod2SylvesterHadamard R k) := by
  ext x w
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, dotProduct, Fin.sum_univ_succ, Fin.tail,
    AlgebraicGeometry.zmod2Sign_add]

/-- The normalized real Walsh–Hadamard matrix `H_k = 2 ^ (-k / 2) • S_{ℝ, k}` on
`Fin k → ZMod 2`. -/
noncomputable def walshHadamardMatrix (k : ℕ) :
    Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℝ :=
  (2 : ℝ) ^ (-(k : ℝ) / 2) • zmod2SylvesterHadamard ℝ k

/-- Unfolding equation for `Matrix.walshHadamardMatrix`. -/
theorem walshHadamardMatrix_def (k : ℕ) :
    walshHadamardMatrix k = (2 : ℝ) ^ (-(k : ℝ) / 2) • zmod2SylvesterHadamard ℝ k := by rfl

/-- Entry formula for `Matrix.walshHadamardMatrix`. -/
@[simp, grind =]
theorem walshHadamardMatrix_apply (k : ℕ) (x w : Fin k → ZMod 2) :
    walshHadamardMatrix k x w =
      (2 : ℝ) ^ (-(k : ℝ) / 2) * AlgebraicGeometry.zmod2Sign ℝ (x ⬝ᵥ w) := by rfl

/-- The normalized real Walsh–Hadamard matrix is symmetric. -/
theorem walshHadamardMatrix_symm (k : ℕ) : (walshHadamardMatrix k).IsSymm := by
  rw [walshHadamardMatrix_def]
  exact (zmod2SylvesterHadamard_symm ℝ k).smul _

/-- Transpose of `Matrix.walshHadamardMatrix k` is itself. -/
@[simp, grind =]
theorem transpose_walshHadamardMatrix (k : ℕ) :
    (walshHadamardMatrix k)ᵀ = walshHadamardMatrix k :=
  walshHadamardMatrix_symm k

private lemma two_rpow_neg_half_sq_mul_pow (k : ℕ) :
    (2 : ℝ) ^ (-(k : ℝ) / 2) * (2 : ℝ) ^ (-(k : ℝ) / 2) * (2 : ℝ) ^ k = 1 := by
  rw [← Real.rpow_add two_pos, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_add two_pos]
  have hexp : -(k : ℝ) / 2 + -(k : ℝ) / 2 + (k : ℝ) = 0 := by ring
  rw [hexp, Real.rpow_zero]

/-- The normalized real Walsh–Hadamard matrix is an involution: `H_k * H_k = 1`. -/
@[simp, grind =]
theorem walshHadamardMatrix_mul_self (k : ℕ) :
    walshHadamardMatrix k * walshHadamardMatrix k = 1 := by
  rw [walshHadamardMatrix_def, smul_mul_assoc, mul_smul_comm, zmod2SylvesterHadamard_mul_self,
    smul_smul, smul_smul, two_rpow_neg_half_sq_mul_pow, one_smul]

/-- Row orthogonality `H_k * H_kᵀ = 1` of `Matrix.walshHadamardMatrix k`. -/
theorem walshHadamardMatrix_mul_transpose (k : ℕ) :
    walshHadamardMatrix k * (walshHadamardMatrix k)ᵀ = 1 := by
  rw [transpose_walshHadamardMatrix, walshHadamardMatrix_mul_self]

/-- Column orthogonality `H_kᵀ * H_k = 1` of `Matrix.walshHadamardMatrix k`. -/
theorem transpose_mul_walshHadamardMatrix (k : ℕ) :
    (walshHadamardMatrix k)ᵀ * walshHadamardMatrix k = 1 := by
  rw [transpose_walshHadamardMatrix, walshHadamardMatrix_mul_self]

/-- `Matrix.walshHadamardMatrix k` is orthogonal (lies in `unitary`). -/
theorem walshHadamardMatrix_mem_unitary (k : ℕ) :
    walshHadamardMatrix k ∈ unitary (Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℝ) := by
  rw [Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  exact ⟨transpose_mul_walshHadamardMatrix k, walshHadamardMatrix_mul_transpose k⟩

/-- Applying `Matrix.walshHadamardMatrix k` twice to a vector recovers the original vector. -/
@[grind =]
theorem mulVec_walshHadamardMatrix_mulVec (k : ℕ) (v : (Fin k → ZMod 2) → ℝ) :
    walshHadamardMatrix k *ᵥ (walshHadamardMatrix k *ᵥ v) = v := by
  rw [mulVec_mulVec, walshHadamardMatrix_mul_self, one_mulVec]

/-- Kronecker product recurrence for normalized real Walsh–Hadamard matrices along
`finOneProdEquiv`. -/
theorem walshHadamardMatrix_succ_eq_kronecker (k : ℕ) :
    walshHadamardMatrix (k + 1) =
      Matrix.reindex (finOneProdEquiv (ZMod 2) k) (finOneProdEquiv (ZMod 2) k)
        (walshHadamardMatrix 1 ⊗ₖ walshHadamardMatrix k) := by
  have hexp : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) / 2) =
      (2 : ℝ) ^ (-((1 : ℕ) : ℝ) / 2) * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
    rw [← Real.rpow_add two_pos]
    congr 1
    push_cast
    ring
  rw [walshHadamardMatrix_def, walshHadamardMatrix_def, walshHadamardMatrix_def, hexp,
    zmod2SylvesterHadamard_succ_eq_kronecker, smul_kronecker, kronecker_smul, smul_smul]
  ext x w
  simp [Matrix.reindex_apply]

end Matrix

namespace NumericalAnalysis

/-! ### Strictly Upper-Triangular Binary Quadratic Forms -/

section StrictUpperQuad

/-- Strictly upper-triangular binary quadratic form
`Q_M(x) = ∑ i, ∑ j, if i < j then x i * M i j * x j else 0` in `ZMod 2`. -/
def strictUpperQuad {k : ℕ} (M : Matrix (Fin k) (Fin k) (ZMod 2)) (x : Fin k → ZMod 2) :
    ZMod 2 :=
  ∑ i : Fin k, ∑ j : Fin k, if i < j then x i * M i j * x j else 0

/-- Unfolding equation for `NumericalAnalysis.strictUpperQuad`. -/
theorem strictUpperQuad_def {k : ℕ} (M : Matrix (Fin k) (Fin k) (ZMod 2))
    (x : Fin k → ZMod 2) :
    strictUpperQuad M x =
      ∑ i : Fin k, ∑ j : Fin k, if i < j then x i * M i j * x j else 0 := by rfl

/-- `strictUpperQuad M 0 = 0`. -/
@[simp, grind =]
theorem strictUpperQuad_zero_right {k : ℕ} (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    strictUpperQuad M 0 = 0 := by
  simp [strictUpperQuad_def]

/-- `strictUpperQuad 0 x = 0`. -/
@[simp, grind =]
theorem strictUpperQuad_zero_left {k : ℕ} (x : Fin k → ZMod 2) :
    strictUpperQuad 0 x = 0 := by
  simp [strictUpperQuad_def]

/-- `strictUpperQuad M x` equals `x ⬝ᵥ (M_upper *ᵥ x)`, where `M_upper` is the strictly
upper-triangular part of `M`. -/
theorem strictUpperQuad_eq_dotProduct_strictUpper {k : ℕ}
    (M : Matrix (Fin k) (Fin k) (ZMod 2)) (x : Fin k → ZMod 2) :
    strictUpperQuad M x =
      x ⬝ᵥ (Matrix.of (fun i j : Fin k ↦ if i < j then M i j else 0) *ᵥ x) := by
  simp only [strictUpperQuad_def, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- Whenever `U` is strictly upper triangular (`U i j = 0` for `j ≤ i`), `strictUpperQuad U x`
coincides with `x ⬝ᵥ (U *ᵥ x)`. -/
theorem strictUpperQuad_eq_dotProduct_of_strictUpper {k : ℕ}
    {U : Matrix (Fin k) (Fin k) (ZMod 2)} (hU : ∀ i j, j ≤ i → U i j = 0)
    (x : Fin k → ZMod 2) :
    strictUpperQuad U x = x ⬝ᵥ (U *ᵥ x) := by
  rw [strictUpperQuad_eq_dotProduct_strictUpper]
  congr 2
  ext i j
  simp only [Matrix.of_apply]
  split_ifs with hij
  · rfl
  · exact (hU i j (le_of_not_gt hij)).symm

/-- First-coordinate peeling identity for `NumericalAnalysis.strictUpperQuad`:
`strictUpperQuad M (Fin.cons b x')` equals
`b * (r ⬝ᵥ x') + strictUpperQuad (M.submatrix Fin.succ Fin.succ) x'`,
where `r j = M 0 j.succ`. -/
theorem strictUpperQuad_cons {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2))
    (b : ZMod 2) (x' : Fin k → ZMod 2) :
    strictUpperQuad M (Fin.cons b x') =
      b * ((fun j : Fin k ↦ M 0 j.succ) ⬝ᵥ x') +
        strictUpperQuad (M.submatrix Fin.succ Fin.succ) x' := by
  rw [strictUpperQuad_def, Fin.sum_univ_succ]
  congr 1
  · rw [Fin.sum_univ_succ]
    simp only [lt_self_iff_false, ↓reduceIte, zero_add, Fin.succ_pos, Fin.cons_zero,
      Fin.cons_succ, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [strictUpperQuad_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_succ]
    have hi0 : ¬ i.succ < 0 := not_lt_of_ge (Fin.zero_le _)
    simp [hi0, Fin.succ_lt_succ_iff]

end StrictUpperQuad

namespace ArithmeticCircuit

/-! ### Hypercube Parallel Combinators -/

section CubeCombinators

/-- Parallel product of a family of arithmetic circuits indexed by the Boolean hypercube
`Fin k → ZMod 2`, constructed recursively without choice. -/
def cubeMap {K α γ : Type*} :
    (k : ℕ) → ((Fin k → ZMod 2) → ArithmeticCircuit K α γ) →
    ArithmeticCircuit K α ((Fin k → ZMod 2) × γ)
  | 0, c => (c Fin.elim0).reindexOutput Prod.snd
  | k + 1, c =>
    ((cubeMap k fun x' ↦ c (Fin.cons 0 x')).prod
      (cubeMap k fun x' ↦ c (Fin.cons 1 x'))).reindexOutput
      fun p ↦ if p.1 0 = 0 then Sum.inl (Fin.tail p.1, p.2) else Sum.inr (Fin.tail p.1, p.2)

/-- Base equation for `ArithmeticCircuit.cubeMap` at `k = 0`. -/
@[simp, grind =]
theorem cubeMap_zero {K α γ : Type*} (c : (Fin 0 → ZMod 2) → ArithmeticCircuit K α γ) :
    cubeMap 0 c = (c Fin.elim0).reindexOutput Prod.snd := by rfl

/-- Recursive step equation for `ArithmeticCircuit.cubeMap` at `k + 1`. -/
theorem cubeMap_succ {K α γ : Type*} (k : ℕ)
    (c : (Fin (k + 1) → ZMod 2) → ArithmeticCircuit K α γ) :
    cubeMap (k + 1) c =
      ((cubeMap k fun x' ↦ c (Fin.cons 0 x')).prod
        (cubeMap k fun x' ↦ c (Fin.cons 1 x'))).reindexOutput
        fun p ↦ if p.1 0 = 0 then Sum.inl (Fin.tail p.1, p.2) else Sum.inr (Fin.tail p.1, p.2) := by
  rfl

/-- Exact gate size of `cubeMap k c` when every component circuit has fixed gate size `B`. -/
theorem size_cubeMap_eq_of_eq {K α γ : Type*} (k B : ℕ)
    (c : (Fin k → ZMod 2) → ArithmeticCircuit K α γ) (hc : ∀ x, (c x).size = B) :
    (cubeMap k c).size = B * 2 ^ k := by
  induction k with
  | zero => simp [hc Fin.elim0]
  | succ k ih =>
    rw [cubeMap_succ, reindexOutput_size, prod_size,
      ih (fun x' ↦ c (Fin.cons 0 x')) (fun x' ↦ hc (Fin.cons 0 x')),
      ih (fun x' ↦ c (Fin.cons 1 x')) (fun x' ↦ hc (Fin.cons 1 x'))]
    ring

/-- Upper bound on the gate size of `cubeMap k c` when every component has size at most `B`. -/
theorem size_cubeMap_le {K α γ : Type*} (k B : ℕ)
    (c : (Fin k → ZMod 2) → ArithmeticCircuit K α γ) (hc : ∀ x, (c x).size ≤ B) :
    (cubeMap k c).size ≤ B * 2 ^ k := by
  induction k with
  | zero => simpa using hc Fin.elim0
  | succ k ih =>
    rw [cubeMap_succ, reindexOutput_size, prod_size]
    have h0 := ih (fun x' ↦ c (Fin.cons 0 x')) (fun x' ↦ hc (Fin.cons 0 x'))
    have h1 := ih (fun x' ↦ c (Fin.cons 1 x')) (fun x' ↦ hc (Fin.cons 1 x'))
    calc
      (cubeMap k fun x' ↦ c (Fin.cons 0 x')).size +
          (cubeMap k fun x' ↦ c (Fin.cons 1 x')).size
        ≤ B * 2 ^ k + B * 2 ^ k := Nat.add_le_add h0 h1
      _ = B * 2 ^ (k + 1) := by ring

/-- Exact evaluation of `cubeMap k c` at `(x, g)`. -/
@[simp, grind =]
theorem eval_cubeMap {K α γ : Type*} [Field K] (k : ℕ)
    (c : (Fin k → ZMod 2) → ArithmeticCircuit K α γ) (env : α → K)
    (p : (Fin k → ZMod 2) × γ) :
    (cubeMap k c).eval env p = (c p.1).eval env p.2 := by
  induction k with
  | zero =>
    have hp : p.1 = Fin.elim0 := Subsingleton.elim p.1 Fin.elim0
    simp [hp]
  | succ k ih =>
    rw [cubeMap_succ, eval_reindexOutput]
    by_cases hp0 : p.1 0 = 0
    · simp only [hp0, ↓reduceIte, eval_prod_inl, ih]
      have hcons : Fin.cons (0 : ZMod 2) (Fin.tail p.1) = p.1 := by
        rw [← hp0, Fin.cons_self_tail]
      rw [hcons]
    · have hp1 : p.1 0 = 1 := zmod2_eq_one_of_ne_zero hp0
      simp only [hp0, ↓reduceIte, eval_prod_inr, ih]
      have hcons : Fin.cons (1 : ZMod 2) (Fin.tail p.1) = p.1 := by
        rw [← hp1, Fin.cons_self_tail]
      rw [hcons]

/-- Combinational depth of `cubeMap k c` is at most `d` whenever every component has depth `≤ d`.
-/
theorem depth_cubeMap_le {K α γ : Type*} (k d : ℕ)
    (c : (Fin k → ZMod 2) → ArithmeticCircuit K α γ) (hc : ∀ x, (c x).depth ≤ d) :
    (cubeMap k c).depth ≤ d := by
  induction k with
  | zero => exact le_trans (depth_reindexOutput_le _ _) (hc Fin.elim0)
  | succ k ih =>
    refine le_trans (depth_reindexOutput_le _ _) (le_trans (depth_prod_le _ _) ?_)
    exact max_le (ih _ fun x' ↦ hc (Fin.cons 0 x')) (ih _ fun x' ↦ hc (Fin.cons 1 x'))

/-- Parallel scalar multiplication layer scaling all `2 ^ k` wires on `Fin k → ZMod 2` by
`s : K` using `2 ^ k` gates in depth `≤ 1`. -/
def scaleCube (K : Type*) (k : ℕ) (s : K) :
    ArithmeticCircuit K (Fin k → ZMod 2) (Fin k → ZMod 2) :=
  (cubeMap k fun w ↦ (smulWire s).mapInput fun _ ↦ w).reindexOutput fun w ↦ (w, ())

/-- Unfolding equation for `ArithmeticCircuit.scaleCube`. -/
theorem scaleCube_def (K : Type*) (k : ℕ) (s : K) :
    scaleCube K k s =
      (cubeMap k fun w ↦ (smulWire s).mapInput fun _ ↦ w).reindexOutput fun w ↦ (w, ()) := by
  rfl

/-- `scaleCube K k s` has exact gate size `2 ^ k`. -/
@[simp, grind =]
theorem size_scaleCube (K : Type*) (k : ℕ) (s : K) : (scaleCube K k s).size = 2 ^ k := by
  rw [scaleCube_def, reindexOutput_size, size_cubeMap_eq_of_eq k 1 _ (fun _ ↦ by simp), one_mul]

/-- Combinational depth of `scaleCube K k s` is at most `1`. -/
theorem depth_scaleCube_le (K : Type*) (k : ℕ) (s : K) : (scaleCube K k s).depth ≤ 1 := by
  rw [scaleCube_def]
  exact le_trans (depth_reindexOutput_le _ _) (depth_cubeMap_le k 1 _ fun _ ↦ by simp)

/-- Exact evaluation of `scaleCube K k s`. -/
@[simp, grind =]
theorem eval_scaleCube {K : Type*} [Field K] (k : ℕ) (s : K)
    (env : (Fin k → ZMod 2) → K) :
    (scaleCube K k s).eval env = fun w ↦ s * env w := by
  ext w
  rw [scaleCube_def]
  simp

/-- Parallel coordinatewise multiplication layer multiplying two vectors on `Fin k → ZMod 2`
using `2 ^ k` gates in depth `≤ 1`. -/
def mulCube (K : Type*) (k : ℕ) :
    ArithmeticCircuit K ((Fin k → ZMod 2) ⊕ (Fin k → ZMod 2)) (Fin k → ZMod 2) :=
  (cubeMap k fun x ↦
    mulPair.mapInput (Sum.elim (fun _ ↦ Sum.inl x) (fun _ ↦ Sum.inr x))).reindexOutput
    fun x ↦ (x, ())

/-- Unfolding equation for `ArithmeticCircuit.mulCube`. -/
theorem mulCube_def (K : Type*) (k : ℕ) :
    mulCube K k =
      (cubeMap k fun x ↦
        mulPair.mapInput (Sum.elim (fun _ ↦ Sum.inl x) (fun _ ↦ Sum.inr x))).reindexOutput
        fun x ↦ (x, ()) := by rfl

/-- `mulCube K k` has exact gate size `2 ^ k`. -/
@[simp, grind =]
theorem size_mulCube (K : Type*) (k : ℕ) : (mulCube K k).size = 2 ^ k := by
  rw [mulCube_def, reindexOutput_size, size_cubeMap_eq_of_eq k 1 _ (fun _ ↦ by simp), one_mul]

/-- Combinational depth of `mulCube K k` is at most `1`. -/
theorem depth_mulCube_le (K : Type*) (k : ℕ) : (mulCube K k).depth ≤ 1 := by
  rw [mulCube_def]
  exact le_trans (depth_reindexOutput_le _ _) (depth_cubeMap_le k 1 _ fun _ ↦ by simp)

/-- Exact evaluation of `mulCube K k`. -/
@[simp, grind =]
theorem eval_mulCube {K : Type*} [Field K] (k : ℕ)
    (env : (Fin k → ZMod 2) ⊕ (Fin k → ZMod 2) → K) :
    (mulCube K k).eval env = fun x ↦ env (Sum.inl x) * env (Sum.inr x) := by
  ext x
  rw [mulCube_def]
  simp

end CubeCombinators

/-! ### Fast Walsh–Hadamard Transform Arithmetic Circuits -/

section FWHT

/-- Two-input, two-output radix-2 butterfly circuit mapping `(y₀, y₁)` to `(y₀ + y₁, y₀ - y₁)`
using `addPair` and native `subPair` in exact gate size `2` and depth `≤ 1`. -/
def butterflyPair (K : Type*) : ArithmeticCircuit K (ZMod 2) (ZMod 2) :=
  ((addPair.mapInput (Sum.elim (fun _ ↦ (0 : ZMod 2)) (fun _ ↦ (1 : ZMod 2)))).prod
    (subPair.mapInput (Sum.elim (fun _ ↦ (0 : ZMod 2)) (fun _ ↦ (1 : ZMod 2))))).reindexOutput
    fun b ↦ if b = 0 then Sum.inl () else Sum.inr ()

/-- Unfolding equation for `ArithmeticCircuit.butterflyPair`. -/
theorem butterflyPair_def (K : Type*) :
    butterflyPair K =
      ((addPair.mapInput (Sum.elim (fun _ ↦ (0 : ZMod 2)) (fun _ ↦ (1 : ZMod 2)))).prod
        (subPair.mapInput
          (Sum.elim (fun _ ↦ (0 : ZMod 2)) (fun _ ↦ (1 : ZMod 2))))).reindexOutput
        fun b ↦ if b = 0 then Sum.inl () else Sum.inr () := by rfl

/-- `butterflyPair K` has exact gate size `2`. -/
@[simp, grind =]
theorem size_butterflyPair (K : Type*) : (butterflyPair K).size = 2 := by
  rw [butterflyPair_def]
  simp

/-- Combinational depth of `butterflyPair K` is at most `1`. -/
theorem depth_butterflyPair_le (K : Type*) : (butterflyPair K).depth ≤ 1 := by
  rw [butterflyPair_def]
  refine le_trans (depth_reindexOutput_le _ _) (le_trans (depth_prod_le _ _) ?_)
  simp

/-- Exact evaluation of `butterflyPair K` at `b : ZMod 2`. -/
@[simp, grind =]
theorem eval_butterflyPair {K : Type*} [Field K] (env : ZMod 2 → K) (b : ZMod 2) :
    (butterflyPair K).eval env b = env 0 + AlgebraicGeometry.zmod2Sign K b * env 1 := by
  rw [butterflyPair_def, eval_reindexOutput]
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp
  · simp [show (1 : ZMod 2) ≠ 0 by decide, sub_eq_add_neg]

/-- Parallel radix-2 butterfly layer across `Fin k → ZMod 2` in exact gate size `2 * 2 ^ k`
and depth `≤ 1`. -/
def butterflyLayer (K : Type*) (k : ℕ) :
    ArithmeticCircuit K (ZMod 2 × (Fin k → ZMod 2)) (Fin (k + 1) → ZMod 2) :=
  (cubeMap k fun w' ↦ (butterflyPair K).mapInput fun b ↦ (b, w')).reindexOutput
    fun w ↦ (Fin.tail w, w 0)

/-- Unfolding equation for `ArithmeticCircuit.butterflyLayer`. -/
theorem butterflyLayer_def (K : Type*) (k : ℕ) :
    butterflyLayer K k =
      (cubeMap k fun w' ↦ (butterflyPair K).mapInput fun b ↦ (b, w')).reindexOutput
        fun w ↦ (Fin.tail w, w 0) := by rfl

/-- `butterflyLayer K k` has exact gate size `2 * 2 ^ k`. -/
@[simp, grind =]
theorem size_butterflyLayer (K : Type*) (k : ℕ) :
    (butterflyLayer K k).size = 2 * 2 ^ k := by
  rw [butterflyLayer_def, reindexOutput_size]
  exact size_cubeMap_eq_of_eq k 2 _ fun _ ↦ by simp

/-- Combinational depth of `butterflyLayer K k` is at most `1`. -/
theorem depth_butterflyLayer_le (K : Type*) (k : ℕ) : (butterflyLayer K k).depth ≤ 1 := by
  rw [butterflyLayer_def]
  refine le_trans (depth_reindexOutput_le _ _) (depth_cubeMap_le k 1 _ fun _ ↦ ?_)
  rw [depth_mapInput]
  exact depth_butterflyPair_le K

/-- Exact evaluation of `butterflyLayer K k`. -/
@[simp, grind =]
theorem eval_butterflyLayer {K : Type*} [Field K] (k : ℕ)
    (env : ZMod 2 × (Fin k → ZMod 2) → K) (w : Fin (k + 1) → ZMod 2) :
    (butterflyLayer K k).eval env w =
      env (0, Fin.tail w) + AlgebraicGeometry.zmod2Sign K (w 0) * env (1, Fin.tail w) := by
  rw [butterflyLayer_def]
  simp

/-- Parallel split of a circuit `c` on `Fin k → ZMod 2` across the even (`Fin.cons 0`) and odd
(`Fin.cons 1`) input halves of `Fin (k + 1) → ZMod 2`. -/
def fwhtHalves {K : Type*} {k : ℕ}
    (c : ArithmeticCircuit K (Fin k → ZMod 2) (Fin k → ZMod 2)) :
    ArithmeticCircuit K (Fin (k + 1) → ZMod 2) (ZMod 2 × (Fin k → ZMod 2)) :=
  ((c.mapInput (fun x' ↦ Fin.cons (0 : ZMod 2) x')).prod
    (c.mapInput (fun x' ↦ Fin.cons (1 : ZMod 2) x'))).reindexOutput
    fun p ↦ if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2

/-- Unfolding equation for `ArithmeticCircuit.fwhtHalves`. -/
theorem fwhtHalves_def {K : Type*} {k : ℕ}
    (c : ArithmeticCircuit K (Fin k → ZMod 2) (Fin k → ZMod 2)) :
    fwhtHalves c =
      ((c.mapInput (fun x' ↦ Fin.cons (0 : ZMod 2) x')).prod
        (c.mapInput (fun x' ↦ Fin.cons (1 : ZMod 2) x'))).reindexOutput
        fun p ↦ if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2 := by rfl

/-- `fwhtHalves c` has exact gate size `c.size + c.size`. -/
@[simp, grind =]
theorem size_fwhtHalves {K : Type*} {k : ℕ}
    (c : ArithmeticCircuit K (Fin k → ZMod 2) (Fin k → ZMod 2)) :
    (fwhtHalves c).size = c.size + c.size := by
  rw [fwhtHalves_def]
  simp

/-- Combinational depth of `fwhtHalves c` is at most `c.depth`. -/
theorem depth_fwhtHalves_le {K : Type*} {k : ℕ}
    (c : ArithmeticCircuit K (Fin k → ZMod 2) (Fin k → ZMod 2)) :
    (fwhtHalves c).depth ≤ c.depth := by
  rw [fwhtHalves_def]
  refine le_trans (depth_reindexOutput_le _ _) (le_trans (depth_prod_le _ _) ?_)
  simp

/-- Evaluation of `fwhtHalves c` at `(0, w')` and `(1, w')`. -/
@[simp, grind =]
theorem eval_fwhtHalves {K : Type*} [Field K] {k : ℕ}
    (c : ArithmeticCircuit K (Fin k → ZMod 2) (Fin k → ZMod 2))
    (v : (Fin (k + 1) → ZMod 2) → K) (p : ZMod 2 × (Fin k → ZMod 2)) :
    (fwhtHalves c).eval v p =
      if p.1 = 0 then c.eval (fun x' ↦ v (Fin.cons 0 x')) p.2
      else c.eval (fun x' ↦ v (Fin.cons 1 x')) p.2 := by
  rw [fwhtHalves_def, eval_reindexOutput]
  split_ifs <;> simp

/-- Recursive Cooley–Tukey Fast Walsh–Hadamard Transform (FWHT) circuit computing
`v ↦ zmod2SylvesterHadamard K k *ᵥ v` in exact gate size `k * 2 ^ k` and depth `≤ k`. -/
def fwhtUnnormCircuit (K : Type*) :
    (k : ℕ) → ArithmeticCircuit K (Fin k → ZMod 2) (Fin k → ZMod 2)
  | 0 => ArithmeticCircuit.id K (Fin 0 → ZMod 2)
  | k + 1 => (butterflyLayer K k).comp (fwhtHalves (fwhtUnnormCircuit K k))

/-- Base equation for `ArithmeticCircuit.fwhtUnnormCircuit` at `k = 0`. -/
@[simp, grind =]
theorem fwhtUnnormCircuit_zero (K : Type*) :
    fwhtUnnormCircuit K 0 = ArithmeticCircuit.id K (Fin 0 → ZMod 2) := by rfl

/-- Recursive step equation for `ArithmeticCircuit.fwhtUnnormCircuit` at `k + 1`. -/
theorem fwhtUnnormCircuit_succ (K : Type*) (k : ℕ) :
    fwhtUnnormCircuit K (k + 1) =
      (butterflyLayer K k).comp (fwhtHalves (fwhtUnnormCircuit K k)) := by rfl

/-- Exact functional correctness of `fwhtUnnormCircuit`: evaluating `fwhtUnnormCircuit K k` at
`v` yields `(Matrix.zmod2SylvesterHadamard K k) *ᵥ v`. -/
@[simp, grind =]
theorem eval_fwhtUnnormCircuit {K : Type*} [Field K] (k : ℕ)
    (v : (Fin k → ZMod 2) → K) :
    (fwhtUnnormCircuit K k).eval v = Matrix.zmod2SylvesterHadamard K k *ᵥ v := by
  induction k with
  | zero =>
    ext w
    simp only [fwhtUnnormCircuit_zero, eval_id, Matrix.mulVec, dotProduct, Finset.univ_unique,
      Finset.sum_singleton, Matrix.zmod2SylvesterHadamard_apply, Finset.univ_eq_empty,
      Finset.sum_empty, AlgebraicGeometry.zmod2Sign_zero, one_mul]
    exact congrArg v (Subsingleton.elim w _)
  | succ k ih =>
    ext w
    rw [fwhtUnnormCircuit_succ, eval_comp, eval_butterflyLayer]
    have h0 : (fwhtHalves (fwhtUnnormCircuit K k)).eval v (0, Fin.tail w) =
        (Matrix.zmod2SylvesterHadamard K k *ᵥ fun x' ↦ v (Fin.cons 0 x')) (Fin.tail w) := by
      simp [ih]
    have h1 : (fwhtHalves (fwhtUnnormCircuit K k)).eval v (1, Fin.tail w) =
        (Matrix.zmod2SylvesterHadamard K k *ᵥ fun x' ↦ v (Fin.cons 1 x')) (Fin.tail w) := by
      simp [show (1 : ZMod 2) ≠ 0 by decide, ih]
    rw [h0, h1]
    simp only [Matrix.mulVec, dotProduct, Matrix.zmod2SylvesterHadamard_apply, Finset.mul_sum]
    have h0_term : ∀ x' : Fin k → ZMod 2,
        AlgebraicGeometry.zmod2Sign K (∑ i, Fin.tail w i * x' i) * v (Fin.cons 0 x') =
          AlgebraicGeometry.zmod2Sign K (∑ i, x' i * Fin.tail w i) * v (Fin.cons 0 x') :=
      fun x' ↦ by
        congr 2
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have h1_term : ∀ x' : Fin k → ZMod 2,
        AlgebraicGeometry.zmod2Sign K (w 0) *
            (AlgebraicGeometry.zmod2Sign K (∑ i, Fin.tail w i * x' i) * v (Fin.cons 1 x')) =
          AlgebraicGeometry.zmod2Sign K (1 * w 0 + ∑ i, x' i * Fin.tail w i) *
            v (Fin.cons 1 x') :=
      fun x' ↦ by
        have hc : (∑ i, Fin.tail w i * x' i) = ∑ i, x' i * Fin.tail w i :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        rw [hc, one_mul, AlgebraicGeometry.zmod2Sign_add, mul_assoc]
    simp_rw [h0_term, h1_term]
    symm
    rw [← (Fin.consEquiv (fun _ : Fin (k + 1) ↦ ZMod 2)).sum_comp]
    simp only [Fintype.sum_prod_type]
    rw [sum_zmod2]
    congr 1
    · refine Finset.sum_congr rfl fun x' _ ↦ ?_
      simp only [Fin.consEquiv_apply]
      congr 2
      rw [Fin.sum_univ_succ]
      simp [Fin.tail, mul_comm]
    · refine Finset.sum_congr rfl fun x' _ ↦ ?_
      simp only [Fin.consEquiv_apply]
      congr 2
      rw [Fin.sum_univ_succ]
      simp [Fin.tail, mul_comm]

/-- `fwhtUnnormCircuit K k` computes `fun v ↦ Matrix.zmod2SylvesterHadamard K k *ᵥ v`. -/
theorem computes_fwhtUnnormCircuit {K : Type*} [Field K] (k : ℕ) :
    (fwhtUnnormCircuit K k).Computes (fun v ↦ Matrix.zmod2SylvesterHadamard K k *ᵥ v) :=
  computes_iff.mpr (eval_fwhtUnnormCircuit k)

/-- Exact gate-size identity `(fwhtUnnormCircuit K k).size = k * 2 ^ k` for all `k : ℕ`. -/
@[simp, grind =]
theorem size_fwhtUnnormCircuit (K : Type*) (k : ℕ) :
    (fwhtUnnormCircuit K k).size = k * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [fwhtUnnormCircuit_succ, comp_size, size_fwhtHalves, size_butterflyLayer, ih]
    ring

/-- Gate-size bound `(fwhtUnnormCircuit K k).size ≤ k * 2 ^ k` valid for all `k : ℕ`. -/
theorem size_fwhtUnnormCircuit_le (K : Type*) (k : ℕ) :
    (fwhtUnnormCircuit K k).size ≤ k * 2 ^ k :=
  (size_fwhtUnnormCircuit K k).le

/-- Combinational depth bound `(fwhtUnnormCircuit K k).depth ≤ k` valid for all `k : ℕ`. -/
theorem depth_fwhtUnnormCircuit_le (K : Type*) (k : ℕ) :
    (fwhtUnnormCircuit K k).depth ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [fwhtUnnormCircuit_succ]
    refine le_trans (depth_comp_le _ _) ?_
    have hb := depth_butterflyLayer_le K k
    have hh := le_trans (depth_fwhtHalves_le (fwhtUnnormCircuit K k)) ih
    omega

/-- Normalized real Fast Walsh–Hadamard Transform circuit scaling the outputs of
`fwhtUnnormCircuit ℝ k` by `2 ^ (-(k : ℝ) / 2)`. -/
noncomputable def fwhtCircuit (k : ℕ) :
    ArithmeticCircuit ℝ (Fin k → ZMod 2) (Fin k → ZMod 2) :=
  (scaleCube ℝ k ((2 : ℝ) ^ (-(k : ℝ) / 2))).comp (fwhtUnnormCircuit ℝ k)

/-- Unfolding equation for `ArithmeticCircuit.fwhtCircuit`. -/
theorem fwhtCircuit_def (k : ℕ) :
    fwhtCircuit k =
      (scaleCube ℝ k ((2 : ℝ) ^ (-(k : ℝ) / 2))).comp (fwhtUnnormCircuit ℝ k) := by rfl

/-- Exact functional correctness of `fwhtCircuit`: evaluating `fwhtCircuit k` at `v` yields
`Matrix.walshHadamardMatrix k *ᵥ v`. -/
@[simp, grind =]
theorem eval_fwhtCircuit (k : ℕ) (v : (Fin k → ZMod 2) → ℝ) :
    (fwhtCircuit k).eval v = Matrix.walshHadamardMatrix k *ᵥ v := by
  ext w
  rw [fwhtCircuit_def, eval_comp, eval_scaleCube, eval_fwhtUnnormCircuit,
    Matrix.walshHadamardMatrix_def, Matrix.smul_mulVec]
  rfl

/-- `fwhtCircuit k` computes `fun v ↦ Matrix.walshHadamardMatrix k *ᵥ v`. -/
theorem computes_fwhtCircuit (k : ℕ) :
    (fwhtCircuit k).Computes (fun v ↦ Matrix.walshHadamardMatrix k *ᵥ v) :=
  computes_iff.mpr (eval_fwhtCircuit k)

/-- Exact gate-size formula `(fwhtCircuit k).size = (k + 1) * 2 ^ k` valid for all `k : ℕ`. -/
@[simp, grind =]
theorem size_fwhtCircuit (k : ℕ) : (fwhtCircuit k).size = (k + 1) * 2 ^ k := by
  rw [fwhtCircuit_def, comp_size, size_scaleCube, size_fwhtUnnormCircuit]
  ring

/-- Gate-size bound `(fwhtCircuit k).size ≤ (k + 1) * 2 ^ k` valid for all `k : ℕ`. -/
theorem size_fwhtCircuit_le (k : ℕ) : (fwhtCircuit k).size ≤ (k + 1) * 2 ^ k :=
  (size_fwhtCircuit k).le

/-- Combinational depth bound `(fwhtCircuit k).depth ≤ k + 1` valid for all `k : ℕ`. -/
theorem depth_fwhtCircuit_le (k : ℕ) : (fwhtCircuit k).depth ≤ k + 1 := by
  rw [fwhtCircuit_def]
  have hc := depth_comp_le (scaleCube ℝ k ((2 : ℝ) ^ (-(k : ℝ) / 2))) (fwhtUnnormCircuit ℝ k)
  have hs := depth_scaleCube_le ℝ k ((2 : ℝ) ^ (-(k : ℝ) / 2))
  have hf := depth_fwhtUnnormCircuit_le ℝ k
  omega

end FWHT

/-! ### Fast Diagonal Linear and Strictly Upper-Triangular Quadratic Sign Circuits -/

section SignCircuits

/-- Zero-input recursive circuit over any commutative ring `K` computing the linear sign table
`fun x ↦ AlgebraicGeometry.zmod2Sign K (r ⬝ᵥ x)` across `x : Fin k → ZMod 2` in exact gate size
`2 ^ k - 1 ≤ 2 ^ k` and depth `≤ k`. -/
def linearSignCircuit (K : Type*) [CommRing K] :
    (k : ℕ) → (Fin k → ZMod 2) → ArithmeticCircuit K Empty (Fin k → ZMod 2)
  | 0, _ => const fun _ ↦ 1
  | k + 1, r =>
    let dup : ArithmeticCircuit K (Fin k → ZMod 2) (Fin (k + 1) → ZMod 2) :=
      ((ArithmeticCircuit.id K (Fin k → ZMod 2)).prod
        (scaleCube K k (AlgebraicGeometry.zmod2Sign K (r 0)))).reindexOutput
        fun x ↦ if x 0 = 0 then Sum.inl (Fin.tail x) else Sum.inr (Fin.tail x)
    dup.comp (linearSignCircuit K k (Fin.tail r))

/-- Base equation for `ArithmeticCircuit.linearSignCircuit` at `k = 0`. -/
@[simp, grind =]
theorem linearSignCircuit_zero (K : Type*) [CommRing K] (r : Fin 0 → ZMod 2) :
    linearSignCircuit K 0 r = const fun _ ↦ 1 := by rfl

/-- Recursive step equation for `ArithmeticCircuit.linearSignCircuit` at `k + 1`. -/
theorem linearSignCircuit_succ (K : Type*) [CommRing K] (k : ℕ) (r : Fin (k + 1) → ZMod 2) :
    linearSignCircuit K (k + 1) r =
      (((ArithmeticCircuit.id K (Fin k → ZMod 2)).prod
        (scaleCube K k (AlgebraicGeometry.zmod2Sign K (r 0)))).reindexOutput
        fun x ↦ if x 0 = 0 then Sum.inl (Fin.tail x) else Sum.inr (Fin.tail x)).comp
        (linearSignCircuit K k (Fin.tail r)) := by rfl

/-- Exact evaluation of `linearSignCircuit K k r`. -/
@[simp, grind =]
theorem eval_linearSignCircuit {K : Type*} [Field K] (k : ℕ) (r : Fin k → ZMod 2)
    (env : Empty → K) :
    (linearSignCircuit K k r).eval env = fun x ↦ AlgebraicGeometry.zmod2Sign K (r ⬝ᵥ x) := by
  induction k with
  | zero =>
    ext x
    simp [dotProduct]
  | succ k ih =>
    ext x
    rw [linearSignCircuit_succ, eval_comp, ih]
    by_cases hx0 : x 0 = 0
    · simp [hx0, dotProduct, Fin.sum_univ_succ, Fin.tail]
    · have hx1 : x 0 = 1 := zmod2_eq_one_of_ne_zero hx0
      simp [hx1, show (1 : ZMod 2) ≠ 0 by decide, dotProduct, Fin.sum_univ_succ, Fin.tail,
        AlgebraicGeometry.zmod2Sign_add]

/-- `linearSignCircuit K k r` computes `fun _ x ↦ AlgebraicGeometry.zmod2Sign K (r ⬝ᵥ x)`. -/
theorem computes_linearSignCircuit {K : Type*} [Field K] (k : ℕ) (r : Fin k → ZMod 2) :
    (linearSignCircuit K k r).Computes
      (fun _ x ↦ AlgebraicGeometry.zmod2Sign K (r ⬝ᵥ x)) :=
  computes_iff.mpr (eval_linearSignCircuit k r)

/-- Exact gate-size identity `(linearSignCircuit K k r).size + 1 = 2 ^ k` for all `k : ℕ`. -/
theorem size_linearSignCircuit_add_one (K : Type*) [CommRing K] (k : ℕ) (r : Fin k → ZMod 2) :
    (linearSignCircuit K k r).size + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [linearSignCircuit_succ, comp_size, reindexOutput_size, prod_size, id_size, size_scaleCube]
    have h := ih (Fin.tail r)
    calc
      (linearSignCircuit K k (Fin.tail r)).size + (0 + 2 ^ k) + 1
        = ((linearSignCircuit K k (Fin.tail r)).size + 1) + 2 ^ k := by ring
      _ = 2 ^ k + 2 ^ k := by rw [h]
      _ = 2 ^ (k + 1) := by ring

/-- Gate-size bound `(linearSignCircuit K k r).size ≤ 2 ^ k` valid for all `k : ℕ`. -/
theorem size_linearSignCircuit_le (K : Type*) [CommRing K] (k : ℕ) (r : Fin k → ZMod 2) :
    (linearSignCircuit K k r).size ≤ 2 ^ k := by
  have h := size_linearSignCircuit_add_one K k r
  omega

/-- Combinational depth bound `(linearSignCircuit K k r).depth ≤ k` valid for all `k : ℕ`. -/
theorem depth_linearSignCircuit_le (K : Type*) [CommRing K] (k : ℕ) (r : Fin k → ZMod 2) :
    (linearSignCircuit K k r).depth ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [linearSignCircuit_succ]
    refine le_trans (depth_comp_le _ _) ?_
    have hdup : (((ArithmeticCircuit.id K (Fin k → ZMod 2)).prod
        (scaleCube K k (AlgebraicGeometry.zmod2Sign K (r 0)))).reindexOutput
        fun x : Fin (k + 1) → ZMod 2 ↦
          if x 0 = 0 then Sum.inl (Fin.tail x) else Sum.inr (Fin.tail x)).depth ≤ 1 := by
      refine le_trans (depth_reindexOutput_le _ _) (le_trans (depth_prod_le _ _) ?_)
      rw [depth_id]
      exact max_le (Nat.zero_le 1) (depth_scaleCube_le K k _)
    have hrec := ih (Fin.tail r)
    omega

/-- Zero-input recursive circuit over any commutative ring `K` computing the quadratic sign table
`fun x ↦ AlgebraicGeometry.zmod2Sign K (strictUpperQuad M x)` across `x : Fin k → ZMod 2` in
gate size `2 * 2 ^ k - k - 2 ≤ 2 * 2 ^ k` and depth `≤ k`. -/
def upperQuadSignCircuit (K : Type*) [CommRing K] :
    (k : ℕ) → Matrix (Fin k) (Fin k) (ZMod 2) → ArithmeticCircuit K Empty (Fin k → ZMod 2)
  | 0, _ => const fun _ ↦ 1
  | k + 1, M =>
    let l := linearSignCircuit K k fun j ↦ M 0 j.succ
    let q := upperQuadSignCircuit K k (M.submatrix Fin.succ Fin.succ)
    let combine :
        ArithmeticCircuit K ((Fin k → ZMod 2) ⊕ (Fin k → ZMod 2)) (Fin (k + 1) → ZMod 2) :=
      ((((ArithmeticCircuit.id K (Fin k → ZMod 2)).mapInput Sum.inr).prod
        (mulCube K k)).reindexOutput
        fun x ↦ if x 0 = 0 then Sum.inl (Fin.tail x) else Sum.inr (Fin.tail x))
    combine.comp (l.prod q)

/-- Base equation for `ArithmeticCircuit.upperQuadSignCircuit` at `k = 0`. -/
@[simp, grind =]
theorem upperQuadSignCircuit_zero (K : Type*) [CommRing K]
    (M : Matrix (Fin 0) (Fin 0) (ZMod 2)) :
    upperQuadSignCircuit K 0 M = const fun _ ↦ 1 := by rfl

/-- Recursive step equation for `ArithmeticCircuit.upperQuadSignCircuit` at `k + 1`. -/
theorem upperQuadSignCircuit_succ (K : Type*) [CommRing K] (k : ℕ)
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2)) :
    upperQuadSignCircuit K (k + 1) M =
      ((((ArithmeticCircuit.id K (Fin k → ZMod 2)).mapInput Sum.inr).prod
        (mulCube K k)).reindexOutput
        fun x ↦ if x 0 = 0 then Sum.inl (Fin.tail x) else Sum.inr (Fin.tail x)).comp
        ((linearSignCircuit K k fun j ↦ M 0 j.succ).prod
          (upperQuadSignCircuit K k (M.submatrix Fin.succ Fin.succ))) := by rfl

/-- Exact functional correctness of `upperQuadSignCircuit`: evaluating `upperQuadSignCircuit K k M`
yields `fun x ↦ AlgebraicGeometry.zmod2Sign K (strictUpperQuad M x)`. -/
@[simp, grind =]
theorem eval_upperQuadSignCircuit {K : Type*} [Field K] (k : ℕ)
    (M : Matrix (Fin k) (Fin k) (ZMod 2)) (env : Empty → K) :
    (upperQuadSignCircuit K k M).eval env =
      fun x ↦ AlgebraicGeometry.zmod2Sign K (strictUpperQuad M x) := by
  induction k with
  | zero =>
    ext x
    simp [strictUpperQuad_def]
  | succ k ih =>
    ext x
    rw [upperQuadSignCircuit_succ, eval_comp]
    have hx_cons : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
    by_cases hx0 : x 0 = 0
    · simp only [eval_reindexOutput, hx0, ↓reduceIte, eval_prod_inl, eval_mapInput, eval_id,
        eval_prod_inr, ih]
      conv_rhs => rw [hx_cons, hx0, strictUpperQuad_cons]
      simp
    · have hx1 : x 0 = 1 := zmod2_eq_one_of_ne_zero hx0
      simp only [eval_reindexOutput, hx0, ↓reduceIte, eval_prod_inr, eval_mulCube, eval_prod_inl,
        eval_linearSignCircuit, ih]
      conv_rhs => rw [hx_cons, hx1, strictUpperQuad_cons]
      rw [one_mul, AlgebraicGeometry.zmod2Sign_add]

/-- When `U` is strictly upper triangular, `upperQuadSignCircuit K k U` evaluates to
`fun x ↦ AlgebraicGeometry.zmod2Sign K (x ⬝ᵥ (U *ᵥ x))`. -/
theorem eval_upperQuadSignCircuit_of_strictUpper {K : Type*} [Field K] {k : ℕ}
    {U : Matrix (Fin k) (Fin k) (ZMod 2)} (hU : ∀ i j, j ≤ i → U i j = 0)
    (env : Empty → K) :
    (upperQuadSignCircuit K k U).eval env =
      fun x ↦ AlgebraicGeometry.zmod2Sign K (x ⬝ᵥ (U *ᵥ x)) := by
  ext x
  rw [eval_upperQuadSignCircuit]
  dsimp only
  rw [strictUpperQuad_eq_dotProduct_of_strictUpper hU]

/-- `upperQuadSignCircuit K k M` computes
`fun _ x ↦ AlgebraicGeometry.zmod2Sign K (strictUpperQuad M x)`. -/
theorem computes_upperQuadSignCircuit {K : Type*} [Field K] (k : ℕ)
    (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    (upperQuadSignCircuit K k M).Computes
      (fun _ x ↦ AlgebraicGeometry.zmod2Sign K (strictUpperQuad M x)) :=
  computes_iff.mpr (eval_upperQuadSignCircuit k M)

/-- Exact gate-size identity `(upperQuadSignCircuit K k M).size + k + 2 = 2 * 2 ^ k` valid for
all `k : ℕ`. -/
theorem size_upperQuadSignCircuit_add (K : Type*) [CommRing K] (k : ℕ)
    (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    (upperQuadSignCircuit K k M).size + k + 2 = 2 * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [upperQuadSignCircuit_succ, comp_size, reindexOutput_size, prod_size, prod_size,
      mapInput_size, id_size, size_mulCube]
    have hl := size_linearSignCircuit_add_one K k (fun j ↦ M 0 j.succ)
    have hq := ih (M.submatrix Fin.succ Fin.succ)
    calc
      ((linearSignCircuit K k fun j ↦ M 0 j.succ).size +
          (upperQuadSignCircuit K k (M.submatrix Fin.succ Fin.succ)).size + (0 + 2 ^ k)) +
          (k + 1) + 2
        = ((linearSignCircuit K k fun j ↦ M 0 j.succ).size + 1) +
            ((upperQuadSignCircuit K k (M.submatrix Fin.succ Fin.succ)).size + k + 2) +
            2 ^ k := by ring
      _ = 2 ^ k + 2 * 2 ^ k + 2 ^ k := by rw [hl, hq]
      _ = 2 * 2 ^ (k + 1) := by ring

/-- Gate-size bound `(upperQuadSignCircuit K k M).size ≤ 2 * 2 ^ k` valid for all `k : ℕ`. -/
theorem size_upperQuadSignCircuit_le (K : Type*) [CommRing K] (k : ℕ)
    (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    (upperQuadSignCircuit K k M).size ≤ 2 * 2 ^ k := by
  have h := size_upperQuadSignCircuit_add K k M
  omega

/-- Combinational depth bound `(upperQuadSignCircuit K k M).depth ≤ k` valid for all `k : ℕ`. -/
theorem depth_upperQuadSignCircuit_le (K : Type*) [CommRing K] (k : ℕ)
    (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    (upperQuadSignCircuit K k M).depth ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [upperQuadSignCircuit_succ]
    refine le_trans (depth_comp_le _ _) ?_
    have hcomb : ((((ArithmeticCircuit.id K (Fin k → ZMod 2)).mapInput Sum.inr).prod
        (mulCube K k)).reindexOutput
        fun x : Fin (k + 1) → ZMod 2 ↦
          if x 0 = 0 then Sum.inl (Fin.tail x) else Sum.inr (Fin.tail x)).depth ≤ 1 := by
      refine le_trans (depth_reindexOutput_le _ _) (le_trans (depth_prod_le _ _) ?_)
      rw [depth_mapInput, depth_id]
      exact max_le (Nat.zero_le 1) (depth_mulCube_le K k)
    have hpar : ((linearSignCircuit K k fun j ↦ M 0 j.succ).prod
        (upperQuadSignCircuit K k (M.submatrix Fin.succ Fin.succ))).depth ≤ k := by
      refine le_trans (depth_prod_le _ _) ?_
      exact max_le (depth_linearSignCircuit_le K k _) (ih _)
    omega

end SignCircuits

end ArithmeticCircuit

/-! ### Circuit Complexity Bounds and Explicit $k = 2$ Separation Witnesses -/

section ComplexityAndWitnesses

/-- Unnormalized Walsh–Hadamard matrix-vector multiplication over any field `K` has arithmetic
circuit size at most `k * 2 ^ k`. -/
theorem hasCircuitSize_zmod2SylvesterHadamard_mulVec (K : Type*) [Field K] (k : ℕ) :
    HasCircuitSize (fun v ↦ Matrix.zmod2SylvesterHadamard K k *ᵥ v) (k * 2 ^ k) :=
  hasCircuitSize_iff.mpr
    ⟨ArithmeticCircuit.fwhtUnnormCircuit K k,
      ArithmeticCircuit.size_fwhtUnnormCircuit_le K k,
      ArithmeticCircuit.computes_fwhtUnnormCircuit k⟩

/-- Normalized real Walsh–Hadamard matrix-vector multiplication has arithmetic circuit size at
most `(k + 1) * 2 ^ k`. -/
theorem hasCircuitSize_walshHadamardMatrix_mulVec (k : ℕ) :
    HasCircuitSize (fun v ↦ Matrix.walshHadamardMatrix k *ᵥ v) ((k + 1) * 2 ^ k) :=
  hasCircuitSize_iff.mpr
    ⟨ArithmeticCircuit.fwhtCircuit k,
      ArithmeticCircuit.size_fwhtCircuit_le k,
      ArithmeticCircuit.computes_fwhtCircuit k⟩

/-- Concrete `k = 2` Hadamard witness: `Matrix.zmod2SylvesterHadamard ℝ 2` is a `4 × 4` real
Hadamard matrix. -/
theorem isHadamard_zmod2SylvesterHadamard_two_real :
    (Matrix.zmod2SylvesterHadamard ℝ 2).IsHadamard :=
  Matrix.isHadamard_zmod2SylvesterHadamard ℝ 2

/-- Negative Hadamard witness on `Fin 2 → ZMod 2`: the `4 × 4` real zero matrix is not Hadamard. -/
theorem not_isHadamard_zero_two_real :
    ¬ (0 : Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℝ).IsHadamard := by
  intro h
  have hmem := h.apply_mem 0 0
  rw [Matrix.zero_apply, Unitary.mem_iff] at hmem
  simpa using hmem.1

/-- Positive and negative witnesses for `Matrix.IsHadamard` on `Fin 2 → ZMod 2` over `ℝ`. -/
theorem exists_isHadamard_and_not_isHadamard_two_real :
    ∃ A B : Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℝ, A.IsHadamard ∧ ¬ B.IsHadamard :=
  ⟨Matrix.zmod2SylvesterHadamard ℝ 2, 0, isHadamard_zmod2SylvesterHadamard_two_real,
    not_isHadamard_zero_two_real⟩

/-- Exact gate count at `k = 2`: `(ArithmeticCircuit.fwhtUnnormCircuit K 2).size = 8`. -/
theorem size_fwhtUnnormCircuit_two (K : Type*) :
    (ArithmeticCircuit.fwhtUnnormCircuit K 2).size = 8 := by
  simp

/-- Positive gate-count witness at `k = 2`: `0 < (ArithmeticCircuit.fwhtUnnormCircuit K 2).size`.
-/
theorem size_fwhtUnnormCircuit_two_pos (K : Type*) :
    0 < (ArithmeticCircuit.fwhtUnnormCircuit K 2).size := by
  simp

/-- Gate-count upper bound at `k = 2`: `(ArithmeticCircuit.fwhtUnnormCircuit K 2).size ≤ 8`. -/
theorem size_fwhtUnnormCircuit_two_le (K : Type*) :
    (ArithmeticCircuit.fwhtUnnormCircuit K 2).size ≤ 8 :=
  ArithmeticCircuit.size_fwhtUnnormCircuit_le K 2

/-- Over any field `K`, no size-`0` arithmetic circuit can compute the `k = 2` Walsh–Hadamard
transform `v ↦ Matrix.zmod2SylvesterHadamard K 2 *ᵥ v`. -/
theorem not_hasCircuitSize_zmod2SylvesterHadamard_two_zero (K : Type*) [Field K] :
    ¬ HasCircuitSize (fun v : (Fin 2 → ZMod 2) → K ↦ Matrix.zmod2SylvesterHadamard K 2 *ᵥ v) 0 := by
  rw [hasCircuitSize_iff]
  rintro ⟨c, hs, hcomp⟩
  rw [ArithmeticCircuit.computes_iff] at hcomp
  have hsize : c.size = 0 := Nat.eq_zero_of_le_zero hs
  obtain ⟨s, g, out⟩ := c
  dsimp only at hsize
  subst hsize
  cases hout : out 0 with
  | const r =>
    have h0 := congrFun (hcomp 0) 0
    have h1 := congrFun (hcomp fun x ↦ if x = 0 then 1 else 0) 0
    simp only [ArithmeticCircuit.eval_def, ArithmeticCircuit.wireVal_def, hout,
      ArithmeticWire.evalVal_const, Matrix.zmod2SylvesterHadamard_mulVec_zero_apply, Pi.zero_apply,
      Finset.sum_const_zero] at h0
    simp only [ArithmeticCircuit.eval_def, ArithmeticCircuit.wireVal_def, hout,
      ArithmeticWire.evalVal_const, Matrix.zmod2SylvesterHadamard_mulVec_zero_apply,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
    exact zero_ne_one (h0.symm.trans h1)
  | input x₀ =>
    let x₁ : Fin 2 → ZMod 2 := fun i ↦ x₀ i + 1
    have hx : x₀ ≠ x₁ := by
      intro h
      have h0 : x₀ 0 = x₀ 0 + 1 := congrFun h 0
      rcases zmod2_eq_zero_or_one (x₀ 0) with hx0 | hx0 <;> rw [hx0] at h0
      · exact absurd h0.symm (by decide)
      · exact absurd h0 (by decide)
    have h1 := congrFun (hcomp fun x ↦ if x = x₁ then 1 else 0) 0
    simp only [ArithmeticCircuit.eval_def, ArithmeticCircuit.wireVal_def, hout,
      ArithmeticWire.evalVal_input, hx, ↓reduceIte, Matrix.zmod2SylvesterHadamard_mulVec_zero_apply,
      Finset.sum_ite_eq', Finset.mem_univ] at h1
    exact zero_ne_one h1
  | gate j => exact Fin.elim0 j

/-- Bundled `k = 2` real FWHT witness: `Matrix.zmod2SylvesterHadamard ℝ 2` is Hadamard,
`ArithmeticCircuit.fwhtUnnormCircuit ℝ 2` computes `v ↦ Matrix.zmod2SylvesterHadamard ℝ 2 *ᵥ v` in
exact positive gate size `8 ≤ 8`, and no size-`0` circuit computes this transform. -/
theorem fwht_two_real_witness :
    (Matrix.zmod2SylvesterHadamard ℝ 2).IsHadamard ∧
      (ArithmeticCircuit.fwhtUnnormCircuit ℝ 2).Computes
        (fun v ↦ Matrix.zmod2SylvesterHadamard ℝ 2 *ᵥ v) ∧
      (ArithmeticCircuit.fwhtUnnormCircuit ℝ 2).size ≤ 8 ∧
      0 < (ArithmeticCircuit.fwhtUnnormCircuit ℝ 2).size ∧
      ¬ HasCircuitSize (fun v ↦ Matrix.zmod2SylvesterHadamard ℝ 2 *ᵥ v) 0 :=
  ⟨isHadamard_zmod2SylvesterHadamard_two_real,
    ArithmeticCircuit.computes_fwhtUnnormCircuit 2,
    size_fwhtUnnormCircuit_two_le ℝ,
    size_fwhtUnnormCircuit_two_pos ℝ,
    not_hasCircuitSize_zmod2SylvesterHadamard_two_zero ℝ⟩

end ComplexityAndWitnesses

end NumericalAnalysis
