module

public import PaperLib.Analysis.Matrix.HadamardProduct
public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Kronecker
public import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Operator Inference, Kronecker Symmetrization, and Markovian Re-Projection

Reusable numerical-analysis and matrix-algebraic infrastructure for non-intrusive Operator
Inference (Peherstorfer–Willcox) and Markovian re-projection (Peherstorfer) on linear–quadratic
dynamical systems:

1. **Vector Kronecker bilinearity, Hadamard extraction, and Khatri–Rao row factorization**:
   bilinearity complements for `PaperLib.Matrix.kroneckerVec`, Hadamard diagonal extraction,
   row-wise Khatri–Rao compression `(diagSelect R n)ᵀ * (A ⊗ₖ B) = (Aᵀ.khatriRao Bᵀ)ᵀ`, and
   outer-product row vectorizations.
2. **Kronecker commutation, symmetrization, duplicate-column rank bounds, and exact recovery**:
   `PaperLib.Matrix.kroneckerSwap`, `PaperLib.Matrix.kroneckerSymmetrize`, quadratic action
   invariance, `PaperLib.Matrix.SymQuadIdx`, `PaperLib.Matrix.symQuadMat`,
   `PaperLib.Matrix.symQuadDup`, `PaperLib.Matrix.symQuadDupBlock`, strict rank deficiency for
   `2 ≤ r`, MacDuffee's reverse-order pseudoinverse law, and exact minimum-norm recovery of
   `fromCols (kroneckerSymmetrize H_quad) H_other`.
3. **Galerkin projection and Peherstorfer Markovian re-projection
   (`namespace PaperLib.ReducedOrder`)**:
   `PaperLib.ReducedOrder.lqEval`, `PaperLib.ReducedOrder.galerkinLin`,
   `PaperLib.ReducedOrder.galerkinQuad`, `PaperLib.ReducedOrder.lqClosureError`,
   `PaperLib.ReducedOrder.reProjectLift`, `PaperLib.ReducedOrder.reProjectCoord`, and
   `PaperLib.ReducedOrder.reProjectDeriv` achieving exact Markovian closure under `Φᵀ * Φ = 1`.
4. **Multi-snapshot Frobenius least squares, truncated-SVD stability, and convergence**:
   `PaperLib.ReducedOrder.frobNormSq`, `PaperLib.ReducedOrder.sum_frobNormSq_eq_stacked`,
   `PaperLib.ReducedOrder.IsFrobeniusLeastSquares`, Pythagorean minimum-norm uniqueness of
   `(D.pinv * R)ᵀ`, `Matrix.truncSvdPinv` stability and exactness below `D.posSingularValueSet`,
   filter convergence as `Δt → 0`, and `Fin 2` witnesses.

## Main declarations

- `PaperLib.Matrix.transpose_diagSelect_mulVec_kroneckerVec`,
  `PaperLib.Matrix.transpose_diagSelect_mul_kronecker_eq_transpose_khatriRao`,
  `PaperLib.Matrix.vec_of_mul_row_swap`, `PaperLib.Matrix.vec_of_mul_row_comp_prodComm`,
  `PaperLib.Matrix.kroneckerSwap`, `PaperLib.Matrix.kroneckerSymmetrize`,
  `PaperLib.Matrix.kroneckerSymmetrize_mulVec_kroneckerVec_self`.
- `PaperLib.Matrix.SymQuadIdx`, `PaperLib.Matrix.card_symQuadIdx`, `PaperLib.Matrix.symQuadMat`,
  `PaperLib.Matrix.symQuadDup`, `PaperLib.Matrix.symQuadDupBlock`,
  `PaperLib.Matrix.rank_fromCols_transpose_khatriRao_self_le`,
  `PaperLib.Matrix.rank_fromCols_transpose_khatriRao_self_lt`,
  `PaperLib.Matrix.symQuadDupBlock_pinv_mul_self`,
  `PaperLib.Matrix.pinv_mul_of_mulVec_injective`,
  `PaperLib.Matrix.pinv_fromCols_khatriRao_self_recovery`.
- `PaperLib.ReducedOrder.lqEval`, `PaperLib.ReducedOrder.galerkinLin`,
  `PaperLib.ReducedOrder.galerkinQuad`, `PaperLib.ReducedOrder.lqEval_galerkin_eq`,
  `PaperLib.ReducedOrder.lqClosureError`, `PaperLib.ReducedOrder.reProjectLift`,
  `PaperLib.ReducedOrder.reProjectCoord`, `PaperLib.ReducedOrder.reProjectDeriv`,
  `PaperLib.ReducedOrder.reProjectDeriv_lqEval_eq_galerkin`.
- `PaperLib.ReducedOrder.frobNormSq`, `PaperLib.ReducedOrder.sum_frobNormSq_eq_stacked`,
  `PaperLib.ReducedOrder.IsFrobeniusLeastSquares`,
  `PaperLib.ReducedOrder.isFrobeniusLeastSquares_pinv`,
  `PaperLib.ReducedOrder.frobNormSq_eq_frobNormSq_pinv_add_sub`,
  `PaperLib.ReducedOrder.existsUnique_isFrobeniusLeastSquares_frobNormSq_le`,
  `PaperLib.ReducedOrder.eq_transpose_pinv_mul_of_isFrobeniusLeastSquares`,
  `PaperLib.ReducedOrder.frobNormSq_transpose_truncSvdPinv_mul_le`,
  `PaperLib.ReducedOrder.transpose_truncSvdPinv_mul_eq_pinv_of_forall_ge`,
  `PaperLib.ReducedOrder.tendsto_transpose_pinv_mul`,
  `PaperLib.ReducedOrder.tendsto_opInf_symmetrized_recovery`,
  `PaperLib.Matrix.exists_asymmetric_quad_witness_fin_two`,
  `PaperLib.Matrix.exists_opInf_symmetrized_recovery_witness_fin_two`.
-/

public section

open Filter
open scoped Kronecker Matrix BigOperators Topology

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Vector Kronecker bilinearity, Hadamard extraction, and Khatri–Rao row factorization -/

section KroneckerVecHadamard

/-- Left zero annihilation for `PaperLib.Matrix.kroneckerVec`. -/
@[simp, grind =] theorem kroneckerVec_zero_left {m n R : Type*} [MulZeroClass R] (y : n → R) :
    kroneckerVec (0 : m → R) y = 0 := by ext ⟨_, _⟩; simp

/-- Right zero annihilation for `PaperLib.Matrix.kroneckerVec`. -/
@[simp, grind =] theorem kroneckerVec_zero_right {m n R : Type*} [MulZeroClass R] (x : m → R) :
    kroneckerVec x (0 : n → R) = 0 := by ext ⟨_, _⟩; simp

/-- Left additivity of `PaperLib.Matrix.kroneckerVec`. -/
theorem kroneckerVec_add_left {m n R : Type*} [Distrib R] (x₁ x₂ : m → R) (y : n → R) :
    kroneckerVec (x₁ + x₂) y = kroneckerVec x₁ y + kroneckerVec x₂ y := by
  ext ⟨_, _⟩; simp [add_mul]

/-- Right additivity of `PaperLib.Matrix.kroneckerVec`. -/
theorem kroneckerVec_add_right {m n R : Type*} [Distrib R] (x : m → R) (y₁ y₂ : n → R) :
    kroneckerVec x (y₁ + y₂) = kroneckerVec x y₁ + kroneckerVec x y₂ := by
  ext ⟨_, _⟩; simp [mul_add]

/-- Left scalar homogeneity of `PaperLib.Matrix.kroneckerVec`. -/
theorem kroneckerVec_smul_left {m n S R : Type*} [Mul R] [SMul S R] [IsScalarTower S R R]
    (c : S) (x : m → R) (y : n → R) :
    kroneckerVec (c • x) y = c • kroneckerVec x y := by ext ⟨_, _⟩; simp [smul_mul_assoc]

/-- Right scalar homogeneity of `PaperLib.Matrix.kroneckerVec`. -/
theorem kroneckerVec_smul_right {m n S R : Type*} [Mul R] [SMul S R] [SMulCommClass S R R]
    (c : S) (x : m → R) (y : n → R) :
    kroneckerVec x (c • y) = c • kroneckerVec x y := by ext ⟨_, _⟩; simp [mul_smul_comm]

/-- **Hadamard diagonal extraction**: `(diagSelect R n)ᵀ *ᵥ kroneckerVec x y` equals
`fun i ↦ x i * y i`. -/
@[simp] theorem transpose_diagSelect_mulVec_kroneckerVec {R n : Type*} [NonAssocSemiring R]
    [Fintype n] [DecidableEq n] (x y : n → R) :
    (diagSelect R n)ᵀ *ᵥ kroneckerVec x y = fun i ↦ x i * y i := by
  ext i
  rw [mulVec, dotProduct, Finset.sum_eq_single (i, i)]
  · simp
  · rintro ⟨i₁, i₂⟩ _ hne; simp [show ¬ (i₁ = i ∧ i₂ = i) from fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Entrywise evaluation of the compressed Kronecker product `(diagSelect R n)ᵀ * (A ⊗ₖ B)`. -/
@[simp, grind =] theorem transpose_diagSelect_mul_kronecker_apply {R n r₁ r₂ : Type*}
    [NonAssocSemiring R] [Fintype n] [DecidableEq n]
    (A : Matrix n r₁ R) (B : Matrix n r₂ R) (i : n) (p : r₁ × r₂) :
    ((diagSelect R n)ᵀ * (A ⊗ₖ B)) i p = A i p.1 * B i p.2 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (i, i)]
  · simp
  · rintro ⟨i₁, i₂⟩ _ hne; simp [show ¬ (i₁ = i ∧ i₂ = i) from fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- **Row-wise Khatri–Rao factorization**: `(diagSelect R n)ᵀ * (A ⊗ₖ B) = (Aᵀ.khatriRao Bᵀ)ᵀ`. -/
theorem transpose_diagSelect_mul_kronecker_eq_transpose_khatriRao {R n r₁ r₂ : Type*}
    [NonAssocSemiring R] [Fintype n] [DecidableEq n] (A : Matrix n r₁ R) (B : Matrix n r₂ R) :
    (diagSelect R n)ᵀ * (A ⊗ₖ B) = (Aᵀ.khatriRao Bᵀ)ᵀ := by ext i ⟨_, _⟩; simp

/-- Column-major outer-product row vectorization over a commutative multiplicative type:
`fun p : r₁ × r₂ ↦ A i p.1 * B i p.2` equals `(Matrix.of fun q p ↦ B i q * A i p).vec`. -/
theorem vec_of_mul_row_swap {R n r₁ r₂ : Type*} [CommMagma R]
    (A : Matrix n r₁ R) (B : Matrix n r₂ R) (i : n) :
    (fun p : r₁ × r₂ ↦ A i p.1 * B i p.2) = (Matrix.of fun q p ↦ B i q * A i p).vec := by
  ext ⟨_, _⟩; simp [Matrix.vec, mul_comm]

/-- Reindexed outer-product row vectorization over any multiplicative type:
`fun p : r₁ × r₂ ↦ A i p.1 * B i p.2` equals
`(Matrix.of fun p q ↦ A i p * B i q).vec ∘ (Equiv.prodComm r₁ r₂)`. -/
theorem vec_of_mul_row_comp_prodComm {R n r₁ r₂ : Type*} [Mul R]
    (A : Matrix n r₁ R) (B : Matrix n r₂ R) (i : n) :
    (fun p : r₁ × r₂ ↦ A i p.1 * B i p.2) =
      (Matrix.of fun p q ↦ A i p * B i q).vec ∘ (Equiv.prodComm r₁ r₂) := by ext ⟨_, _⟩; rfl

end KroneckerVecHadamard

/-! ### 2. Kronecker commutation and quadratic operator symmetrization -/

section KroneckerSwap

/-- The Kronecker swap (box-commutation) permutation matrix of shape `(m × n) × (n × m)` over any
type `R` with `0` and `1`, permuting rows of `1 : Matrix (n × m) (n × m) R` by `Equiv.prodComm`. -/
def kroneckerSwap (R m n : Type*) [Zero R] [One R] [DecidableEq m] [DecidableEq n] :
    Matrix (m × n) (n × m) R :=
  Matrix.submatrix (1 : Matrix (n × m) (n × m) R) (Equiv.prodComm m n) id

theorem kroneckerSwap_def (R m n : Type*) [Zero R] [One R] [DecidableEq m] [DecidableEq n] :
    kroneckerSwap R m n =
      Matrix.submatrix (1 : Matrix (n × m) (n × m) R) (Equiv.prodComm m n) id := by rfl

@[simp, grind =] theorem kroneckerSwap_apply {R m n : Type*} [Zero R] [One R]
    [DecidableEq m] [DecidableEq n] (ij : m × n) (kl : n × m) :
    kroneckerSwap R m n ij kl = if ij.swap = kl then 1 else 0 := by
  simp [kroneckerSwap, Matrix.one_apply]

/-- Transposing `PaperLib.Matrix.kroneckerSwap R m n` swaps the factor types `m` and `n`. -/
@[simp, grind =] theorem transpose_kroneckerSwap (R m n : Type*) [Zero R] [One R]
    [DecidableEq m] [DecidableEq n] :
    (kroneckerSwap R m n)ᵀ = kroneckerSwap R n m := by ext ⟨_, _⟩ ⟨_, _⟩; simp [and_comm, eq_comm]

/-- `kroneckerSwap R m n` and `kroneckerSwap R n m` are mutual inverses. -/
@[simp, grind =] theorem kroneckerSwap_mul_self (R m n : Type*) [NonAssocSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    kroneckerSwap R m n * kroneckerSwap R n m = 1 := by
  ext ij pq
  rw [Matrix.mul_apply, Finset.sum_eq_single ij.swap]
  · simp [Matrix.one_apply]
  · intro _ _ hne; simp [hne.symm]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Right multiplication by `kroneckerSwap R n m` swaps column index pairs `(p, q) ↦ (q, p)`. -/
@[simp, grind =] theorem mul_kroneckerSwap_apply {R l m n : Type*} [NonAssocSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (H : Matrix l (n × m) R) (i : l) (pq : m × n) :
    (H * kroneckerSwap R n m) i pq = H i pq.swap := by
  rw [Matrix.mul_apply, Finset.sum_eq_single pq.swap]
  · simp
  · intro kl _ hne; simp [show ¬ kl.swap = pq from fun h ↦ hne (by rw [← h, Prod.swap_swap])]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Over a commutative semiring, `kroneckerSwap R m n` swaps the factors of `kroneckerVec y x`. -/
@[simp] theorem kroneckerSwap_mulVec_kroneckerVec {R m n : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (x : m → R) (y : n → R) :
    kroneckerSwap R m n *ᵥ kroneckerVec y x = kroneckerVec x y := by
  ext ⟨i, j⟩
  rw [mulVec, dotProduct, Finset.sum_eq_single (j, i)]
  · simp [mul_comm]
  · intro _ _ hne; simp [hne.symm]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Right-multiplying `H` by `kroneckerSwap R n m` swaps arguments in `H *ᵥ kroneckerVec x y`. -/
theorem mul_kroneckerSwap_mulVec_kroneckerVec {R l m n : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (H : Matrix l (n × m) R) (x : m → R) (y : n → R) :
    (H * kroneckerSwap R n m) *ᵥ kroneckerVec x y = H *ᵥ kroneckerVec y x := by
  rw [← mulVec_mulVec, kroneckerSwap_mulVec_kroneckerVec]

/-- Self-Kronecker vectors `kroneckerVec x x` are fixed by `kroneckerSwap R n n`. -/
theorem kroneckerSwap_mulVec_kroneckerVec_self {R n : Type*} [CommSemiring R]
    [Fintype n] [DecidableEq n] (x : n → R) :
    kroneckerSwap R n n *ᵥ kroneckerVec x x = kroneckerVec x x :=
  kroneckerSwap_mulVec_kroneckerVec x x

end KroneckerSwap

section KroneckerSymmetrize

variable {K m n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- **Quadratic Kronecker symmetrization** `(2 : K)⁻¹ • (H + H * kroneckerSwap K n n)` of a
quadratic operator matrix `H : Matrix m (n × n) K` over a field `K`. -/
def kroneckerSymmetrize (H : Matrix m (n × n) K) : Matrix m (n × n) K :=
  (2 : K)⁻¹ • (H + H * kroneckerSwap K n n)

theorem kroneckerSymmetrize_def (H : Matrix m (n × n) K) :
    kroneckerSymmetrize H = (2 : K)⁻¹ • (H + H * kroneckerSwap K n n) := by rfl

@[simp, grind =] theorem kroneckerSymmetrize_apply (H : Matrix m (n × n) K) (i : m) (pq : n × n) :
    kroneckerSymmetrize H i pq = (2 : K)⁻¹ * (H i pq + H i pq.swap) := by
  simp [kroneckerSymmetrize]

/-- Symmetry of `PaperLib.Matrix.kroneckerSymmetrize H` under swapping the quadratic column
indices. -/
theorem kroneckerSymmetrize_apply_swap (H : Matrix m (n × n) K) (i : m) (p q : n) :
    kroneckerSymmetrize H i (p, q) = kroneckerSymmetrize H i (q, p) := by simp [add_comm]

/-- Right multiplication by `kroneckerSwap K n n` fixes `kroneckerSymmetrize H`. -/
@[simp] theorem kroneckerSymmetrize_mul_kroneckerSwap (H : Matrix m (n × n) K) :
    kroneckerSymmetrize H * kroneckerSwap K n n = kroneckerSymmetrize H := by
  ext i ⟨p, q⟩; rw [mul_kroneckerSwap_apply]; exact kroneckerSymmetrize_apply_swap H i q p

/-- `kroneckerSymmetrize H = H` holds if and only if `H * kroneckerSwap K n n = H`. -/
theorem kroneckerSymmetrize_eq_self_iff [NeZero (2 : K)] (H : Matrix m (n × n) K) :
    kroneckerSymmetrize H = H ↔ H * kroneckerSwap K n n = H := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc H * kroneckerSwap K n n
        = kroneckerSymmetrize H * kroneckerSwap K n n := by rw [h]
      _ = H := (kroneckerSymmetrize_mul_kroneckerSwap H).trans h
  · rw [kroneckerSymmetrize_def, h, ← two_smul K H, smul_smul, inv_mul_cancel₀ (NeZero.ne (2 : K)),
      one_smul]

/-- Idempotence of `PaperLib.Matrix.kroneckerSymmetrize`. -/
@[simp] theorem kroneckerSymmetrize_idem [NeZero (2 : K)] (H : Matrix m (n × n) K) :
    kroneckerSymmetrize (kroneckerSymmetrize H) = kroneckerSymmetrize H :=
  (kroneckerSymmetrize_eq_self_iff _).mpr (kroneckerSymmetrize_mul_kroneckerSwap H)

/-- **Quadratic action invariance** of `PaperLib.Matrix.kroneckerSymmetrize` on
`kroneckerVec x x`. -/
@[simp] theorem kroneckerSymmetrize_mulVec_kroneckerVec_self [NeZero (2 : K)]
    (H : Matrix m (n × n) K) (x : n → K) :
    kroneckerSymmetrize H *ᵥ kroneckerVec x x = H *ᵥ kroneckerVec x x := by
  rw [kroneckerSymmetrize_def, smul_mulVec, add_mulVec, mul_kroneckerSwap_mulVec_kroneckerVec,
    ← two_smul K (H *ᵥ kroneckerVec x x), smul_smul, inv_mul_cancel₀ (NeZero.ne (2 : K)), one_smul]

end KroneckerSymmetrize

/-! ### 3. Self-Khatri–Rao duplicate columns, rank deficiency, and exact symmetrized recovery -/

section SelfKhatriRaoRecovery

/-- Self-Khatri–Rao transposed snapshot matrices have identical `(p, q)` and `(q, p)` columns. -/
theorem transpose_khatriRao_self_swap {R k : Type*} {r : ℕ} [CommMagma R]
    (W : Matrix (Fin r) k R) (t : k) (p q : Fin r) :
    (W.khatriRao W)ᵀ t (p, q) = (W.khatriRao W)ᵀ t (q, p) := by simp [mul_comm]

/-- Non-redundant upper-triangular index pairs `(fst, snd)` on `Fin r` with `fst ≤ snd`. -/
@[ext]
structure SymQuadIdx (r : ℕ) : Type where
  /-- First index in the upper-triangular quadratic pair. -/
  fst : Fin r
  /-- Second index in the upper-triangular quadratic pair. -/
  snd : Fin r
  /-- Upper-triangular ordering constraint `fst ≤ snd`. -/
  le : fst ≤ snd
  deriving DecidableEq

/-- `Fintype` instance on `SymQuadIdx r` transferred from `{p : Fin r × Fin r // p.1 ≤ p.2}`. -/
instance instFintypeSymQuadIdx (r : ℕ) : Fintype (SymQuadIdx r) :=
  Fintype.ofEquiv {p : Fin r × Fin r // p.1 ≤ p.2}
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun u ↦ ⟨(u.fst, u.snd), u.le⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- The number of non-redundant upper-triangular quadratic pairs on `Fin r` is `r * (r + 1) / 2`. -/
theorem card_symQuadIdx (r : ℕ) : Fintype.card (SymQuadIdx r) = r * (r + 1) / 2 := by
  let S : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let T : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.2 ≤ p.1
  have hST : T.card = S.card := Finset.card_bij (fun p _ ↦ p.swap)
    (fun ⟨_, _⟩ h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩)
    (fun _ _ _ _ h ↦ Prod.swap_injective h)
    (fun ⟨p, q⟩ h ↦ ⟨(q, p),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩, rfl⟩)
  have hunion : S ∪ T = Finset.univ := by ext ⟨p, q⟩; simp [S, T, le_total]
  have hinter : (S ∩ T).card = r := by
    refine (Finset.card_bij (t := Finset.univ (α := Fin r))
      (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun ⟨p₁, q₁⟩ h₁ ⟨p₂, q₂⟩ h₂ h ↦ by
        dsimp only at h; simp only [Finset.mem_inter, Finset.mem_filter, S, T] at h₁ h₂
        exact Prod.ext h ((le_antisymm h₁.1.2 h₁.2.2).symm.trans
          (h.trans (le_antisymm h₂.1.2 h₂.2.2))))
      (fun p _ ↦ ⟨(p, p), by simp [S, T], rfl⟩)).trans (by simp)
  have hsum := Finset.card_union_add_card_inter S T
  rw [hunion, hinter, hST, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsum
  have hcard : Fintype.card (SymQuadIdx r) = Fintype.card {p : Fin r × Fin r // p.1 ≤ p.2} :=
    Fintype.card_congr
      { toFun := fun u ↦ ⟨(u.fst, u.snd), u.le⟩
        invFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have htwo : 2 * Fintype.card (SymQuadIdx r) = r * (r + 1) := by
    rw [hcard, Fintype.card_subtype]
    change 2 * S.card = r * (r + 1); linarith
  rw [← htwo, Nat.mul_div_right _ zero_lt_two]

/-- The non-redundant upper-triangular quadratic snapshot matrix `symQuadMat W`. -/
def symQuadMat {R k : Type*} {r : ℕ} [Mul R] (W : Matrix (Fin r) k R) :
    Matrix k (SymQuadIdx r) R := Matrix.of fun t u ↦ W u.fst t * W u.snd t

theorem symQuadMat_def {R k : Type*} {r : ℕ} [Mul R] (W : Matrix (Fin r) k R) :
    symQuadMat W = Matrix.of fun t u ↦ W u.fst t * W u.snd t := by rfl

@[simp, grind =] theorem symQuadMat_apply {R k : Type*} {r : ℕ} [Mul R]
    (W : Matrix (Fin r) k R) (t : k) (u : SymQuadIdx r) :
    symQuadMat W t u = W u.fst t * W u.snd t := by rfl

/-- The quadratic column-duplication matrix `L_r : Matrix (SymQuadIdx r) (Fin r × Fin r) R`. -/
def symQuadDup (R : Type*) [Zero R] [One R] (r : ℕ) :
    Matrix (SymQuadIdx r) (Fin r × Fin r) R :=
  Matrix.of fun u pq ↦ if (min pq.1 pq.2, max pq.1 pq.2) = (u.fst, u.snd) then 1 else 0

theorem symQuadDup_def (R : Type*) [Zero R] [One R] (r : ℕ) :
    symQuadDup R r =
      Matrix.of fun u pq ↦ if (min pq.1 pq.2, max pq.1 pq.2) = (u.fst, u.snd) then 1 else 0 := by
  rfl

@[simp, grind =] theorem symQuadDup_apply {R : Type*} [Zero R] [One R] {r : ℕ}
    (u : SymQuadIdx r) (pq : Fin r × Fin r) :
    symQuadDup R r u pq = if (min pq.1 pq.2, max pq.1 pq.2) = (u.fst, u.snd) then 1 else 0 := by rfl

private def symQuadCanon {r : ℕ} (pq : Fin r × Fin r) : SymQuadIdx r :=
  ⟨min pq.1 pq.2, max pq.1 pq.2, min_le_max⟩

/-- **Exact duplication factorization**: `symQuadMat W * symQuadDup R r = (W.khatriRao W)ᵀ`. -/
@[simp] theorem symQuadMat_mul_symQuadDup {R k : Type*} [CommSemiring R] {r : ℕ}
    (W : Matrix (Fin r) k R) : symQuadMat W * symQuadDup R r = (W.khatriRao W)ᵀ := by
  ext t ⟨p, q⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (symQuadCanon (p, q))]
  · simp only [symQuadMat_apply, symQuadDup_apply, symQuadCanon, ↓reduceIte, mul_one,
      transpose_apply, khatriRao_apply]
    rcases le_total p q with hpq | hqp
    · rw [min_eq_left hpq, max_eq_right hpq]
    · rw [min_eq_right hqp, max_eq_left hqp, mul_comm]
  · intro u _ hne
    have hne' : (min p q, max p q) ≠ (u.fst, u.snd) := fun h ↦
      hne (SymQuadIdx.ext (Prod.mk.inj h).1.symm (Prod.mk.inj h).2.symm)
    simp [hne']
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Block duplication matrix `fromBlocks (symQuadDup R r) 0 0 1`. -/
def symQuadDupBlock (R col₂ : Type*) [Zero R] [One R] [DecidableEq col₂] (r : ℕ) :
    Matrix (SymQuadIdx r ⊕ col₂) ((Fin r × Fin r) ⊕ col₂) R :=
  Matrix.fromBlocks (symQuadDup R r) 0 0 1

theorem symQuadDupBlock_def (R col₂ : Type*) [Zero R] [One R] [DecidableEq col₂] (r : ℕ) :
    symQuadDupBlock R col₂ r = Matrix.fromBlocks (symQuadDup R r) 0 0 1 := by rfl

/-- Factorization `fromCols (W.khatriRao W)ᵀ B = fromCols (symQuadMat W) B * symQuadDupBlock`. -/
theorem fromCols_transpose_khatriRao_self_eq_mul {R k col₂ : Type*} [CommSemiring R]
    [Fintype col₂] [DecidableEq col₂] {r : ℕ} (W : Matrix (Fin r) k R) (B : Matrix k col₂ R) :
    Matrix.fromCols (W.khatriRao W)ᵀ B =
      Matrix.fromCols (symQuadMat W) B * symQuadDupBlock R col₂ r := by
  rw [symQuadDupBlock_def, fromCols_mul_fromBlocks]; simp

/-- **Duplicate-column rank bound** for `fromCols (W.khatriRao W)ᵀ B`. -/
theorem rank_fromCols_transpose_khatriRao_self_le {K k col₂ : Type*} [Field K]
    [Fintype col₂] {r : ℕ} (W : Matrix (Fin r) k K) (B : Matrix k col₂ K) :
    (Matrix.fromCols (W.khatriRao W)ᵀ B).rank ≤ r * (r + 1) / 2 + Fintype.card col₂ := by
  classical
  calc (Matrix.fromCols (W.khatriRao W)ᵀ B).rank
      = (Matrix.fromCols (symQuadMat W) B * symQuadDupBlock K col₂ r).rank :=
        congrArg Matrix.rank (fromCols_transpose_khatriRao_self_eq_mul W B)
    _ ≤ (Matrix.fromCols (symQuadMat W) B).rank := rank_mul_le_left _ _
    _ ≤ Fintype.card (SymQuadIdx r ⊕ col₂) := rank_le_card_width _
    _ = r * (r + 1) / 2 + Fintype.card col₂ := by rw [Fintype.card_sum, card_symQuadIdx]

/-- **Strict rank deficiency for `2 ≤ r`**: rank is strictly less than `r * r + card col₂`. -/
theorem rank_fromCols_transpose_khatriRao_self_lt {K k col₂ : Type*} [Field K]
    [Fintype col₂] {r : ℕ} (hr : 2 ≤ r)
    (W : Matrix (Fin r) k K) (B : Matrix k col₂ K) :
    (Matrix.fromCols (W.khatriRao W)ᵀ B).rank < r * r + Fintype.card col₂ := by
  refine lt_of_le_of_lt (rank_fromCols_transpose_khatriRao_self_le W B) ?_
  have hlt : r * (r + 1) / 2 < r * r := Nat.div_lt_of_lt_mul (by nlinarith)
  omega

/-- Whenever `2 ≤ r`, `mulVec` for `fromCols (W.khatriRao W)ᵀ B` is never injective. -/
theorem not_injective_mulVec_fromCols_transpose_khatriRao_self {K k col₂ : Type*} [Field K]
    [Fintype col₂] {r : ℕ} (hr : 2 ≤ r)
    (W : Matrix (Fin r) k K) (B : Matrix k col₂ K) :
    ¬ Function.Injective (Matrix.fromCols (W.khatriRao W)ᵀ B).mulVec := by
  intro hinj
  have hrank : (Matrix.fromCols (W.khatriRao W)ᵀ B).rank = r * r + Fintype.card col₂ := by
    rw [(rank_eq_card_iff_mulVec_injective _).mpr hinj, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin]
  exact (rank_fromCols_transpose_khatriRao_self_lt hr W B).ne hrank

private lemma min_max_eq_iff {α : Type*} [LinearOrder α] {p q a b : α} (hab : a ≤ b) :
    (min p q, max p q) = (a, b) ↔ (p = a ∧ q = b) ∨ (p = b ∧ q = a) := by
  rcases le_total p q with hpq | hqp
  · rw [min_eq_left hpq, max_eq_right hpq, Prod.mk.injEq]
    exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨rfl, rfl⟩ ↦ ⟨le_antisymm hpq hab, le_antisymm hab hpq⟩⟩
  · rw [min_eq_right hqp, max_eq_left hqp, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩,
      fun h ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ ⟨le_antisymm hqp hab, le_antisymm hab hqp⟩)
        fun ⟨rfl, rfl⟩ ↦ ⟨rfl, rfl⟩⟩

/-- Diagonal Gram identity for `symQuadDup ℝ r` (`1` on `p = q`, `2` on `p < q`). -/
theorem symQuadDup_mul_transpose (r : ℕ) :
    symQuadDup ℝ r * (symQuadDup ℝ r)ᵀ =
      Matrix.diagonal (fun u : SymQuadIdx r ↦ if u.fst = u.snd then (1 : ℝ) else 2) := by
  ext u v; rw [Matrix.mul_apply]
  by_cases huv : u = v
  · subst huv; rw [diagonal_apply_eq]; rcases u with ⟨a, b, hab⟩
    by_cases heq : a = b
    · subst heq; simp only [↓reduceIte]; rw [Finset.sum_eq_single (a, a)]
      · simp
      · rintro ⟨p, q⟩ _ hne
        have hnot : (min p q, max p q) ≠ (a, a) := fun h ↦ by
          rw [min_max_eq_iff le_rfl, or_self] at h; exact hne (Prod.ext h.1 h.2)
        simp [hnot]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · simp only [heq, ↓reduceIte]
      have hpair_ne : ((a, b) : Fin r × Fin r) ≠ (b, a) := fun h ↦ heq (Prod.mk.inj h).1
      have hsub : (Finset.univ.filter
          (fun pq : Fin r × Fin r ↦ (min pq.1 pq.2, max pq.1 pq.2) = (a, b))) =
          {(a, b), (b, a)} := by ext ⟨p, q⟩; simp [min_max_eq_iff hab, Prod.mk.injEq]
      have hsum : (∑ pq : Fin r × Fin r,
          symQuadDup ℝ r ⟨a, b, hab⟩ pq * (symQuadDup ℝ r)ᵀ pq ⟨a, b, hab⟩) =
          ((Finset.univ.filter
            (fun pq : Fin r × Fin r ↦ (min pq.1 pq.2, max pq.1 pq.2) = (a, b))).card : ℝ) := by
        rw [Finset.card_filter]; push_cast
        exact Finset.sum_congr rfl fun _ _ ↦ by
          simp only [symQuadDup_apply, transpose_apply]; split_ifs <;> norm_num
      rw [hsum, hsub, Finset.card_pair hpair_ne]; norm_num
  · rw [diagonal_apply_ne _ huv]; refine Finset.sum_eq_zero fun pq _ ↦ ?_
    simp only [symQuadDup_apply, transpose_apply]
    split_ifs with h1 h2
    · have h12 := h1.symm.trans h2
      exact absurd (SymQuadIdx.ext (Prod.mk.inj h12).1 (Prod.mk.inj h12).2) huv
    · ring
    · ring
    · ring

/-- Diagonal weight vector (`1` on `p = q` and `col₂`, `2` on `p < q`) of `dupBlock * dupBlockᵀ`. -/
def symQuadDupWeight (col₂ : Type*) (r : ℕ) : SymQuadIdx r ⊕ col₂ → ℝ :=
  Sum.elim (fun u : SymQuadIdx r ↦ if u.fst = u.snd then (1 : ℝ) else 2) (fun _ : col₂ ↦ (1 : ℝ))

theorem symQuadDupWeight_def (col₂ : Type*) (r : ℕ) :
    symQuadDupWeight col₂ r =
      Sum.elim (fun u : SymQuadIdx r ↦ if u.fst = u.snd then (1 : ℝ) else 2)
        (fun _ : col₂ ↦ (1 : ℝ)) := by rfl

private lemma symQuadDupWeight_pos {col₂ : Type*} {r : ℕ} (x : SymQuadIdx r ⊕ col₂) :
    0 < symQuadDupWeight col₂ r x := by
  cases x with
  | inl _ => simp only [symQuadDupWeight, Sum.elim_inl]; split_ifs <;> norm_num
  | inr _ => simp only [symQuadDupWeight, Sum.elim_inr]; norm_num

private lemma transpose_symQuadDup_mul_diagonal_mul_apply {r : ℕ} (d : SymQuadIdx r → ℝ)
    (pq₁ pq₂ : Fin r × Fin r) :
    ((symQuadDup ℝ r)ᵀ * Matrix.diagonal d * symQuadDup ℝ r) pq₁ pq₂ =
      if symQuadCanon pq₂ = symQuadCanon pq₁ then d (symQuadCanon pq₁) else 0 := by
  have hL : ∀ u, ((symQuadDup ℝ r)ᵀ * Matrix.diagonal d) pq₁ u =
      if symQuadCanon pq₁ = u then d u else 0 := fun u ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single u]
    · simp only [transpose_apply, symQuadDup_apply, diagonal_apply_eq]
      by_cases h : symQuadCanon pq₁ = u
      · rw [← h]; simp [symQuadCanon]
      · have hne : (min pq₁.1 pq₁.2, max pq₁.1 pq₁.2) ≠ (u.fst, u.snd) := fun hc ↦
          h (SymQuadIdx.ext (Prod.mk.inj hc).1 (Prod.mk.inj hc).2)
        simp [h, hne]
    · intro _ _ hne; exact mul_eq_zero_of_right _ (diagonal_apply_ne _ hne)
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [Matrix.mul_apply, Finset.sum_eq_single (symQuadCanon pq₁)]
  · rw [hL]; simp only [↓reduceIte, symQuadDup_apply]
    by_cases h : symQuadCanon pq₂ = symQuadCanon pq₁
    · have heq : (min pq₂.1 pq₂.2, max pq₂.1 pq₂.2) =
          ((symQuadCanon pq₁).fst, (symQuadCanon pq₁).snd) :=
        Prod.ext (congrArg SymQuadIdx.fst h) (congrArg SymQuadIdx.snd h)
      simp [heq, h]
    · have hne : (min pq₂.1 pq₂.2, max pq₂.1 pq₂.2) ≠
          ((symQuadCanon pq₁).fst, (symQuadCanon pq₁).snd) := fun hc ↦
        h (SymQuadIdx.ext (Prod.mk.inj hc).1 (Prod.mk.inj hc).2)
      simp [hne, h]
  · intro u _ hne; rw [hL]; simp [hne.symm]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

section SymQuadDupBlockReal

variable {col₂ : Type*} [Fintype col₂] [DecidableEq col₂] (r : ℕ)

/-- **Positive diagonal Gram identity for `symQuadDupBlock`.** -/
theorem symQuadDupBlock_mul_transpose :
    symQuadDupBlock ℝ col₂ r * (symQuadDupBlock ℝ col₂ r)ᵀ =
      Matrix.diagonal (symQuadDupWeight col₂ r) := by
  rw [symQuadDupBlock_def, fromBlocks_transpose, fromBlocks_multiply]
  simp only [transpose_zero, transpose_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_one, symQuadDup_mul_transpose]
  ext (_ | _) (_ | _) <;> simp [symQuadDupWeight, diagonal, Matrix.one_apply]

/-- `symQuadDupBlock ℝ col₂ r * (symQuadDupBlock ℝ col₂ r)ᵀ` is symmetric positive definite. -/
theorem posDef_symQuadDupBlock_mul_transpose :
    (symQuadDupBlock ℝ col₂ r * (symQuadDupBlock ℝ col₂ r)ᵀ).PosDef := by
  rw [symQuadDupBlock_mul_transpose]; exact PosDef.diagonal fun x ↦ symQuadDupWeight_pos x

/-- `symQuadDupBlock ℝ col₂ r * (symQuadDupBlock ℝ col₂ r)ᵀ` is invertible (`IsUnit`). -/
theorem isUnit_symQuadDupBlock_mul_transpose :
    IsUnit (symQuadDupBlock ℝ col₂ r * (symQuadDupBlock ℝ col₂ r)ᵀ) :=
  (posDef_symQuadDupBlock_mul_transpose r).isUnit

/-- `(symQuadDupBlock ℝ col₂ r)ᵀ.mulVec` is injective (full row rank of `symQuadDupBlock`). -/
theorem injective_mulVec_transpose_symQuadDupBlock :
    Function.Injective (symQuadDupBlock ℝ col₂ r)ᵀ.mulVec := by
  have hu : IsUnit (symQuadDupBlock ℝ col₂ r * (symQuadDupBlock ℝ col₂ r)ᴴ) := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      isUnit_symQuadDupBlock_mul_transpose (col₂ := col₂) r
  have hvec := (isUnit_self_mul_conjTranspose_iff_vecMul_injective _).mp hu
  exact fun _ _ hxy ↦ hvec (by simpa only [mulVec_transpose] using hxy)

/-- Closed-form Moore–Penrose pseudoinverse
`dupBlock.pinv = dupBlockᵀ * (dupBlock * dupBlockᵀ)⁻¹`. -/
theorem symQuadDupBlock_pinv_eq :
    (symQuadDupBlock ℝ col₂ r).pinv =
      (symQuadDupBlock ℝ col₂ r)ᵀ *
        (symQuadDupBlock ℝ col₂ r * (symQuadDupBlock ℝ col₂ r)ᵀ)⁻¹ := by
  have hvec : Function.Injective (symQuadDupBlock ℝ col₂ r).vecMul := fun _ _ hxy ↦
    injective_mulVec_transpose_symQuadDupBlock r (by simpa only [mulVec_transpose] using hxy)
  simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_eq_of_vecMul_injective hvec

/-- **Row-space projector of `symQuadDupBlock`** onto Kronecker-symmetric quadratic operators. -/
theorem symQuadDupBlock_pinv_mul_self :
    (symQuadDupBlock ℝ col₂ r).pinv * symQuadDupBlock ℝ col₂ r =
      Matrix.fromBlocks ((2 : ℝ)⁻¹ • (1 + kroneckerSwap ℝ (Fin r) (Fin r))) 0 0 1 := by
  have hu : IsUnit (symQuadDupWeight col₂ r) :=
    Pi.isUnit_iff.mpr fun x ↦ isUnit_iff_ne_zero.mpr (symQuadDupWeight_pos x).ne'
  rw [symQuadDupBlock_pinv_eq, symQuadDupBlock_mul_transpose, inv_diagonal]
  have hdiag : Matrix.diagonal (Ring.inverse (symQuadDupWeight col₂ r)) =
      Matrix.fromBlocks
        (Matrix.diagonal (fun u : SymQuadIdx r ↦ (if u.fst = u.snd then (1 : ℝ) else 2)⁻¹))
        0 0 1 := by
    rw [Ring.inverse_of_isUnit hu]
    ext (u | c) (v | d) <;>
      simp [symQuadDupWeight, diagonal, Matrix.one_apply, Units.val_inv_eq_inv_val]
  rw [hdiag, symQuadDupBlock_def, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [transpose_zero, transpose_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_one]
  congr 1; ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
  rw [transpose_symQuadDup_mul_diagonal_mul_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, kroneckerSwap_apply, smul_eq_mul, Prod.swap_prod_mk]
  simp only [SymQuadIdx.ext_iff, ← Prod.mk.injEq, symQuadCanon]
  by_cases hpq : p₁ = q₁
  · subst hpq; simp only [min_self, max_self, min_max_eq_iff le_rfl, or_self, ↓reduceIte, inv_one]
    by_cases h₂ : p₂ = p₁ ∧ q₂ = p₁
    · rcases h₂ with ⟨rfl, rfl⟩; norm_num
    · simp [h₂, show ¬ ((p₁, p₁) = (p₂, q₂)) from fun h ↦
        h₂ ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩]
  · have hmin_ne : min p₁ q₁ ≠ max p₁ q₁ := by
      rcases le_total p₁ q₁ with h | h
      · rw [min_eq_left h, max_eq_right h]; exact hpq
      · rw [min_eq_right h, max_eq_left h]; exact Ne.symm hpq
    simp only [hmin_ne, ↓reduceIte, min_max_eq_iff min_le_max]
    have hcase : ((p₂ = min p₁ q₁ ∧ q₂ = max p₁ q₁) ∨ (p₂ = max p₁ q₁ ∧ q₂ = min p₁ q₁)) ↔
        ((p₁, q₁) = (p₂, q₂) ∨ (q₁, p₁) = (p₂, q₂)) := by
      rcases le_total p₁ q₁ with h | h
      · rw [min_eq_left h, max_eq_right h]; simp [Prod.ext_iff, eq_comm]
      · rw [min_eq_right h, max_eq_left h, or_comm]; simp [Prod.ext_iff, eq_comm]
    simp only [hcase]
    by_cases h1 : (p₁, q₁) = (p₂, q₂)
    · simp [h1, show ¬ ((q₁, p₁) = (p₂, q₂)) from fun h ↦ hpq ((Prod.mk.inj (h1.trans h.symm)).1)]
    · by_cases h2 : (q₁, p₁) = (p₂, q₂) <;> simp [h1, h2]

end SymQuadDupBlockReal

/-- **MacDuffee's full-rank reverse-order pseudoinverse law**: `(L * R₀).pinv = R₀.pinv * L.pinv`
when `L.mulVec` and `R₀ᵀ.mulVec` are injective. -/
theorem pinv_mul_of_mulVec_injective {R m k n : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype m] [Fintype k] [Fintype n]
    {L : Matrix m k R} {R₀ : Matrix k n R}
    (hL : Function.Injective L.mulVec) (hR₀ : Function.Injective R₀ᵀ.mulVec) :
    (L * R₀).pinv = R₀.pinv * L.pinv := by
  classical
  have hR₀_vec : Function.Injective R₀.vecMul := fun _ _ hxy ↦
    hR₀ (by simpa only [mulVec_transpose] using hxy)
  have hL_rank : L.rank = Fintype.card k := (rank_eq_card_iff_mulVec_injective L).mpr hL
  have hR₀_rank : R₀.rank = Fintype.card k := (rank_eq_card_iff_vecMul_injective R₀).mpr hR₀_vec
  rw [(isMoorePenroseInverse_of_full_rank_mul rfl hL_rank hR₀_rank).eq_pinv.symm,
    pinv_eq_of_vecMul_injective hR₀_vec, pinv_eq_of_mulVec_injective hL]
  simp only [Matrix.mul_assoc]

/-- **Exact Minimum-Norm Symmetrized Recovery Theorem.** When `D_sym := fromCols (symQuadMat W) B`
is column-injective and `R_rhs = (W.khatriRao W)ᵀ * H_quadᵀ + B * H_otherᵀ`, the Moore–Penrose
minimum-norm estimator `((fromCols (W.khatriRao W)ᵀ B).pinv * R_rhs)ᵀ` equals
`fromCols (kroneckerSymmetrize H_quad) H_other`. -/
theorem pinv_fromCols_khatriRao_self_recovery {k col₂ p : Type*}
    [Fintype k] [Fintype col₂] {r : ℕ}
    (W : Matrix (Fin r) k ℝ) (B : Matrix k col₂ ℝ)
    (H_quad : Matrix p (Fin r × Fin r) ℝ) (H_other : Matrix p col₂ ℝ) (R_rhs : Matrix k p ℝ)
    (hD : Function.Injective (Matrix.fromCols (symQuadMat W) B).mulVec)
    (hR : R_rhs = (W.khatriRao W)ᵀ * H_quadᵀ + B * H_otherᵀ) :
    ((Matrix.fromCols (W.khatriRao W)ᵀ B).pinv * R_rhs)ᵀ =
      Matrix.fromCols (kroneckerSymmetrize H_quad) H_other := by
  classical
  let D_sym := Matrix.fromCols (symQuadMat W) B
  let M_r := symQuadDupBlock ℝ col₂ r
  let X_true := Matrix.fromCols H_quad H_other
  have hR_eq : R_rhs = (D_sym * M_r) * X_trueᵀ := by
    rw [← fromCols_transpose_khatriRao_self_eq_mul W B, hR, transpose_fromCols,
      fromCols_mul_fromRows]
  have hpinv : (Matrix.fromCols (W.khatriRao W)ᵀ B).pinv = M_r.pinv * D_sym.pinv := by
    rw [fromCols_transpose_khatriRao_self_eq_mul W B]
    exact pinv_mul_of_mulVec_injective hD (injective_mulVec_transpose_symQuadDupBlock r)
  have hD_left : D_sym.pinv * D_sym = 1 := by
    have hu : IsUnit (D_symᴴ * D_sym) :=
      (isUnit_conjTranspose_mul_self_iff_mulVec_injective _).mpr hD
    rw [pinv_eq_of_mulVec_injective hD, Matrix.mul_assoc,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu)]
  have hprod : (Matrix.fromCols (W.khatriRao W)ᵀ B).pinv * R_rhs = (M_r.pinv * M_r) * X_trueᵀ := by
    calc (Matrix.fromCols (W.khatriRao W)ᵀ B).pinv * R_rhs
        = (M_r.pinv * D_sym.pinv) * ((D_sym * M_r) * X_trueᵀ) := by rw [hpinv, hR_eq]
      _ = M_r.pinv * (D_sym.pinv * D_sym) * M_r * X_trueᵀ := by simp only [Matrix.mul_assoc]
      _ = (M_r.pinv * M_r) * X_trueᵀ := by rw [hD_left, Matrix.mul_one]
  have hproj_symm : (M_r.pinv * M_r)ᵀ = M_r.pinv * M_r := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_pinv_mul M_r).eq
  rw [hprod, transpose_mul, transpose_transpose, hproj_symm, symQuadDupBlock_pinv_mul_self,
    fromCols_mul_fromBlocks]
  simp [Matrix.mul_smul, Matrix.mul_add, kroneckerSymmetrize_def]

/-- Blockwise submatrix corollary of `PaperLib.Matrix.pinv_fromCols_khatriRao_self_recovery`. -/
theorem pinv_fromCols_khatriRao_self_recovery_blocks {k col₂ p : Type*}
    [Fintype k] [Fintype col₂] {r : ℕ}
    (W : Matrix (Fin r) k ℝ) (B : Matrix k col₂ ℝ)
    (H_quad : Matrix p (Fin r × Fin r) ℝ) (H_other : Matrix p col₂ ℝ) (R_rhs : Matrix k p ℝ)
    (hD : Function.Injective (Matrix.fromCols (symQuadMat W) B).mulVec)
    (hR : R_rhs = (W.khatriRao W)ᵀ * H_quadᵀ + B * H_otherᵀ) :
    let X_min := ((Matrix.fromCols (W.khatriRao W)ᵀ B).pinv * R_rhs)ᵀ
    X_min.submatrix id Sum.inl = kroneckerSymmetrize H_quad ∧
      X_min.submatrix id Sum.inr = H_other := by
  dsimp only
  rw [pinv_fromCols_khatriRao_self_recovery W B H_quad H_other R_rhs hD hR]
  exact ⟨by ext _ _; rfl, by ext _ _; rfl⟩

end SelfKhatriRaoRecovery

end PaperLib.Matrix

namespace PaperLib.ReducedOrder

/-! ### 4. Intrusive Galerkin projection and Peherstorfer Markovian re-projection -/

section GalerkinDefs
/-- Full-order linear–quadratic drift evaluation `A *ᵥ w + H *ᵥ PaperLib.Matrix.kroneckerVec w w`.
-/
def lqEval {N R : Type*} [CommSemiring R] [Fintype N]
    (A : Matrix N N R) (H : Matrix N (N × N) R) (w : N → R) : N → R :=
  A *ᵥ w + H *ᵥ PaperLib.Matrix.kroneckerVec w w

theorem lqEval_def {N R : Type*} [CommSemiring R] [Fintype N]
    (A : Matrix N N R) (H : Matrix N (N × N) R) (w : N → R) :
    lqEval A H w = A *ᵥ w + H *ᵥ PaperLib.Matrix.kroneckerVec w w := by rfl

@[simp, grind =] theorem lqEval_zero {N R : Type*} [CommSemiring R] [Fintype N]
    (A : Matrix N N R) (H : Matrix N (N × N) R) : lqEval A H 0 = 0 := by simp [lqEval]

/-- Intrusive Galerkin reduced linear operator `Φᵀ * A * Φ`. -/
def galerkinLin {N r R : Type*} [Semiring R] [Fintype N]
    (Φ : Matrix N r R) (A : Matrix N N R) : Matrix r r R := Φᵀ * A * Φ

theorem galerkinLin_def {N r R : Type*} [Semiring R] [Fintype N]
    (Φ : Matrix N r R) (A : Matrix N N R) : galerkinLin Φ A = Φᵀ * A * Φ := by rfl

/-- Intrusive Galerkin reduced quadratic operator `Φᵀ * H * (Φ ⊗ₖ Φ)`. -/
def galerkinQuad {N r R : Type*} [CommSemiring R] [Fintype N]
    (Φ : Matrix N r R) (H : Matrix N (N × N) R) : Matrix r (r × r) R := Φᵀ * H * (Φ ⊗ₖ Φ)

theorem galerkinQuad_def {N r R : Type*} [CommSemiring R] [Fintype N]
    (Φ : Matrix N r R) (H : Matrix N (N × N) R) : galerkinQuad Φ H = Φᵀ * H * (Φ ⊗ₖ Φ) := by rfl

/-- **Exact Galerkin intertwining**:
`lqEval (galerkinLin Φ A) (galerkinQuad Φ H) w_red = Φᵀ *ᵥ lqEval A H (Φ *ᵥ w_red)`. -/
theorem lqEval_galerkin_eq {N r R : Type*} [CommSemiring R] [Fintype N] [Fintype r]
    (Φ : Matrix N r R) (A : Matrix N N R) (H : Matrix N (N × N) R) (w_red : r → R) :
    lqEval (galerkinLin Φ A) (galerkinQuad Φ H) w_red = Φᵀ *ᵥ lqEval A H (Φ *ᵥ w_red) := by
  rw [lqEval_def, galerkinLin_def, galerkinQuad_def, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, PaperLib.Matrix.kronecker_mulVec_kroneckerVec, ← Matrix.mulVec_add,
    lqEval_def]

/-- Non-Markovian Galerkin projection closure error
`Φᵀ *ᵥ lqEval A H w - lqEval (galerkinLin Φ A) (galerkinQuad Φ H) (Φᵀ *ᵥ w)`. -/
def lqClosureError {N r R : Type*} [CommRing R] [Fintype N] [Fintype r]
    (Φ : Matrix N r R) (A : Matrix N N R) (H : Matrix N (N × N) R) (w : N → R) : r → R :=
  Φᵀ *ᵥ lqEval A H w - lqEval (galerkinLin Φ A) (galerkinQuad Φ H) (Φᵀ *ᵥ w)

theorem lqClosureError_def {N r R : Type*} [CommRing R] [Fintype N] [Fintype r]
    (Φ : Matrix N r R) (A : Matrix N N R) (H : Matrix N (N × N) R) (w : N → R) :
    lqClosureError Φ A H w =
      Φᵀ *ᵥ lqEval A H w - lqEval (galerkinLin Φ A) (galerkinQuad Φ H) (Φᵀ *ᵥ w) := by rfl

/-- When `w` lies in the projected subspace (`Φ *ᵥ (Φᵀ *ᵥ w) = w`), `lqClosureError` vanishes. -/
theorem lqClosureError_eq_zero_of_proj_eq {N r R : Type*} [CommRing R] [Fintype N] [Fintype r]
    (Φ : Matrix N r R) (A : Matrix N N R) (H : Matrix N (N × N) R) {w : N → R}
    (hw : Φ *ᵥ (Φᵀ *ᵥ w) = w) : lqClosureError Φ A H w = 0 := by
  rw [lqClosureError_def, lqEval_galerkin_eq, hw, sub_self]
end GalerkinDefs

section ReProjection
variable {N r R : Type*} [Semiring R] [Fintype N] [Fintype r]
/-- Peherstorfer re-projected full-order state lift `Φ *ᵥ (Φᵀ *ᵥ w)`. -/
def reProjectLift (Φ : Matrix N r R) (w : N → R) : N → R := Φ *ᵥ (Φᵀ *ᵥ w)

theorem reProjectLift_def (Φ : Matrix N r R) (w : N → R) :
    reProjectLift Φ w = Φ *ᵥ (Φᵀ *ᵥ w) := by rfl

/-- Peherstorfer re-projected reduced coordinate `Φᵀ *ᵥ reProjectLift Φ w`. -/
def reProjectCoord (Φ : Matrix N r R) (w : N → R) : r → R := Φᵀ *ᵥ reProjectLift Φ w

theorem reProjectCoord_def (Φ : Matrix N r R) (w : N → R) :
    reProjectCoord Φ w = Φᵀ *ᵥ reProjectLift Φ w := by rfl

/-- Peherstorfer re-projected reduced time-derivative target `Φᵀ *ᵥ F (reProjectLift Φ w)`. -/
def reProjectDeriv (Φ : Matrix N r R) (F : (N → R) → (N → R)) (w : N → R) : r → R :=
  Φᵀ *ᵥ F (reProjectLift Φ w)

theorem reProjectDeriv_def (Φ : Matrix N r R) (F : (N → R) → (N → R)) (w : N → R) :
    reProjectDeriv Φ F w = Φᵀ *ᵥ F (reProjectLift Φ w) := by rfl

/-- Under `Φᵀ * Φ = 1`, the re-projected reduced coordinate equals `Φᵀ *ᵥ w`. -/
theorem reProjectCoord_eq_of_orthonormal [DecidableEq r] {Φ : Matrix N r R}
    (hΦ : Φᵀ * Φ = 1) (w : N → R) : reProjectCoord Φ w = Φᵀ *ᵥ w := by
  rw [reProjectCoord_def, reProjectLift_def, Matrix.mulVec_mulVec, hΦ, Matrix.one_mulVec]

/-- Under `Φᵀ * Φ = 1`, `reProjectLift Φ w` equals `Φ *ᵥ reProjectCoord Φ w`. -/
theorem reProjectLift_eq_mulVec_reProjectCoord [DecidableEq r] {Φ : Matrix N r R}
    (hΦ : Φᵀ * Φ = 1) (w : N → R) : reProjectLift Φ w = Φ *ᵥ reProjectCoord Φ w := by
  rw [reProjectCoord_eq_of_orthonormal hΦ, reProjectLift_def]

/-- Under `Φᵀ * Φ = 1`, `reProjectLift Φ` is idempotent on `N → R`. -/
theorem reProjectLift_idem [DecidableEq r] {Φ : Matrix N r R}
    (hΦ : Φᵀ * Φ = 1) (w : N → R) : reProjectLift Φ (reProjectLift Φ w) = reProjectLift Φ w := by
  rw [reProjectLift_def, ← reProjectCoord_def, reProjectCoord_eq_of_orthonormal hΦ,
    ← reProjectLift_def]
end ReProjection

/-- **Peherstorfer Markovian Closure Theorem.** For any basis `Φ` satisfying `Φᵀ * Φ = 1` and any
full-order state `w : N → R`, the re-projected linear–quadratic derivative equals the exact
intrusive Galerkin drift evaluated at `reProjectCoord Φ w`, with zero closure error. -/
theorem reProjectDeriv_lqEval_eq_galerkin {N r R : Type*} [CommSemiring R] [Fintype N]
    [Fintype r] [DecidableEq r] {Φ : Matrix N r R} (hΦ : Φᵀ * Φ = 1)
    (A : Matrix N N R) (H : Matrix N (N × N) R) (w : N → R) :
    reProjectDeriv Φ (lqEval A H) w =
      lqEval (galerkinLin Φ A) (galerkinQuad Φ H) (reProjectCoord Φ w) := by
  rw [reProjectDeriv_def, reProjectLift_eq_mulVec_reProjectCoord hΦ, lqEval_galerkin_eq]

/-! ### 5. Multi-snapshot Frobenius least squares, TSVD stability, and convergence -/

open _root_.Matrix PaperLib.Matrix

section FrobeniusNormSq

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Squared Frobenius norm `∑ i, ∑ j, (M i j) ^ 2` of a real rectangular matrix `M`. -/
def frobNormSq (M : Matrix m n ℝ) : ℝ := ∑ i : m, ∑ j : n, (M i j) ^ 2

theorem frobNormSq_def (M : Matrix m n ℝ) : frobNormSq M = ∑ i : m, ∑ j : n, (M i j) ^ 2 := by rfl

@[simp, grind =] theorem frobNormSq_zero : frobNormSq (0 : Matrix m n ℝ) = 0 := by simp [frobNormSq]

@[simp, grind =] theorem frobNormSq_neg (M : Matrix m n ℝ) : frobNormSq (-M) = frobNormSq M := by
  simp [frobNormSq]

@[simp, grind =] theorem frobNormSq_transpose (M : Matrix m n ℝ) :
    frobNormSq Mᵀ = frobNormSq M := by rw [frobNormSq_def, frobNormSq_def, Finset.sum_comm]; rfl

theorem frobNormSq_smul (c : ℝ) (M : Matrix m n ℝ) :
    frobNormSq (c • M) = c ^ 2 * frobNormSq M := by
  rw [frobNormSq_def, frobNormSq_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.smul_apply, smul_eq_mul, mul_pow]

/-- Nonnegativity of `PaperLib.ReducedOrder.frobNormSq`. -/
theorem frobNormSq_nonneg (M : Matrix m n ℝ) : 0 ≤ frobNormSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `frobNormSq M = 0` holds if and only if `M = 0`. -/
@[simp, grind =] theorem frobNormSq_eq_zero_iff {M : Matrix m n ℝ} :
    frobNormSq M = 0 ↔ M = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ frobNormSq_zero⟩
  ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j))

end FrobeniusNormSq

/-- **Multi-trajectory ensemble row-stacking identity.** Summing `frobNormSq (D μ * Xᵀ - R μ)` over
`μ : P` equals `frobNormSq` of the row-stacked system on `P × k`. -/
theorem sum_frobNormSq_eq_stacked {P k n p : Type*} [Fintype P] [Fintype k] [Fintype n] [Fintype p]
    (D : P → Matrix k n ℝ) (R : P → Matrix k p ℝ) (X : Matrix p n ℝ) :
    (∑ μ : P, frobNormSq (D μ * Xᵀ - R μ)) =
      frobNormSq ((Matrix.of fun (q : P × k) c ↦ D q.1 q.2 c) * Xᵀ -
        Matrix.of fun (q : P × k) j ↦ R q.1 q.2 j) := by
  simp only [frobNormSq_def]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.mul_apply]

section FrobeniusLeastSquares
variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
private lemma frobNormSq_eq_sum_row_norm_sq (X : Matrix p n ℝ) :
    frobNormSq X = ∑ j : p, ‖WithLp.toLp 2 (X j)‖ ^ 2 := by
  rw [frobNormSq_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private lemma frobNormSq_mul_transpose_sub_eq_sum_col [DecidableEq n]
    (D : Matrix m n ℝ) (R : Matrix m p ℝ) (Y : Matrix p n ℝ) :
    frobNormSq (D * Yᵀ - R) =
      ∑ j : p, ‖D.toEuclideanLin (WithLp.toLp 2 (Y j)) - WithLp.toLp 2 (fun i ↦ R i j)‖ ^ 2 := by
  rw [frobNormSq_def, Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hentry : (D * Yᵀ - R) i j =
      (D.toEuclideanLin (WithLp.toLp 2 (Y j)) - WithLp.toLp 2 (fun r ↦ R r j)).ofLp i := by
    simp [Matrix.mul_apply, mulVec_eq_sum, mul_comm]
  rw [Real.norm_eq_abs, sq_abs, ← hentry]

omit [Fintype n] [Fintype p] in
private lemma row_transpose_mul_eq_toEuclideanLin [DecidableEq m]
    (G : Matrix n m ℝ) (R : Matrix m p ℝ) (j : p) :
    WithLp.toLp 2 ((G * R)ᵀ j) = G.toEuclideanLin (WithLp.toLp 2 (fun i ↦ R i j)) :=
  (WithLp.ofLp_injective 2) (funext fun _ ↦ by simp [Matrix.mul_apply, mulVec_eq_sum, mul_comm])

/-- Multi-right-hand-side **Frobenius least-squares optimality**: `X : Matrix p n ℝ` minimizes
`frobNormSq (D * Yᵀ - R)` over all `Y : Matrix p n ℝ`. -/
def IsFrobeniusLeastSquares (D : Matrix m n ℝ) (R : Matrix m p ℝ) (X : Matrix p n ℝ) : Prop :=
  ∀ Y : Matrix p n ℝ, frobNormSq (D * Xᵀ - R) ≤ frobNormSq (D * Yᵀ - R)

theorem isFrobeniusLeastSquares_def (D : Matrix m n ℝ) (R : Matrix m p ℝ) (X : Matrix p n ℝ) :
    IsFrobeniusLeastSquares D R X ↔
      ∀ Y : Matrix p n ℝ, frobNormSq (D * Xᵀ - R) ≤ frobNormSq (D * Yᵀ - R) := Iff.rfl

theorem isFrobeniusLeastSquares_iff
    {D : Matrix m n ℝ} {R : Matrix m p ℝ} {X : Matrix p n ℝ} :
    IsFrobeniusLeastSquares D R X ↔
      ∀ Y : Matrix p n ℝ, frobNormSq (D * Xᵀ - R) ≤ frobNormSq (D * Yᵀ - R) := Iff.rfl

/-- **Columnwise decoupling equivalence**: `IsFrobeniusLeastSquares D R X` holds iff each row `X j`
is a Euclidean least-squares solution for `(D, R(:, j))`. -/
theorem isFrobeniusLeastSquares_iff_forall_col [DecidableEq n]
    (D : Matrix m n ℝ) (R : Matrix m p ℝ) (X : Matrix p n ℝ) :
    IsFrobeniusLeastSquares D R X ↔
      ∀ j : p, D.IsLeastSquaresSol (WithLp.toLp 2 (fun i ↦ R i j)) (WithLp.toLp 2 (X j)) := by
  classical
  refine ⟨fun hX j₀ y ↦ ?_, fun hcol Y ↦ ?_⟩
  · let Y : Matrix p n ℝ := Matrix.of fun j c ↦ if j = j₀ then y c else X j c
    have hle := hX Y
    rw [frobNormSq_mul_transpose_sub_eq_sum_col, frobNormSq_mul_transpose_sub_eq_sum_col,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hle
    have hrest : (∑ j ∈ Finset.univ.erase j₀,
        ‖D.toEuclideanLin (WithLp.toLp 2 (Y j)) - WithLp.toLp 2 (fun i ↦ R i j)‖ ^ 2) =
        ∑ j ∈ Finset.univ.erase j₀,
        ‖D.toEuclideanLin (WithLp.toLp 2 (X j)) - WithLp.toLp 2 (fun i ↦ R i j)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hYj : Y j = X j := by ext c; simp [Y, Finset.ne_of_mem_erase hj]
      rw [hYj]
    have hY0 : WithLp.toLp 2 (Y j₀) = y := by ext c; simp [Y]
    rw [hrest, hY0] at hle
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (le_of_add_le_add_right hle)
  · rw [frobNormSq_mul_transpose_sub_eq_sum_col, frobNormSq_mul_transpose_sub_eq_sum_col]
    exact Finset.sum_le_sum fun j _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hcol j (WithLp.toLp 2 (Y j))) 2

/-- `(D.pinv * R)ᵀ` is a Frobenius least-squares minimizer for `(D, R)`. -/
theorem isFrobeniusLeastSquares_pinv (D : Matrix m n ℝ) (R : Matrix m p ℝ) :
    IsFrobeniusLeastSquares D R (D.pinv * R)ᵀ := by
  classical
  rw [isFrobeniusLeastSquares_iff_forall_col]; intro j; rw [row_transpose_mul_eq_toEuclideanLin]
  exact isLeastSquaresSol_pinv D (WithLp.toLp 2 (fun i ↦ R i j))

/-- **Pythagorean minimum-Frobenius-norm decomposition** for Frobenius least-squares solutions. -/
theorem frobNormSq_eq_frobNormSq_pinv_add_sub
    {D : Matrix m n ℝ} {R : Matrix m p ℝ} {X : Matrix p n ℝ}
    (hX : IsFrobeniusLeastSquares D R X) :
    frobNormSq X = frobNormSq (D.pinv * R)ᵀ + frobNormSq (X - (D.pinv * R)ᵀ) := by
  classical
  have hcol := (isFrobeniusLeastSquares_iff_forall_col D R X).mp hX
  rw [frobNormSq_eq_sum_row_norm_sq X, frobNormSq_eq_sum_row_norm_sq (D.pinv * R)ᵀ,
    frobNormSq_eq_sum_row_norm_sq (X - (D.pinv * R)ᵀ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdiff : WithLp.toLp 2 ((X - (D.pinv * R)ᵀ) j) =
      WithLp.toLp 2 (X j) - D.pinv.toEuclideanLin (WithLp.toLp 2 (fun i ↦ R i j)) := by
    rw [← row_transpose_mul_eq_toEuclideanLin]; exact (WithLp.ofLp_injective 2) rfl
  rw [row_transpose_mul_eq_toEuclideanLin, hdiff]
  exact norm_sq_eq_norm_pinv_sq_add_norm_sub_sq (hcol j)

/-- `(D.pinv * R)ᵀ` minimizes `frobNormSq` among all Frobenius least-squares solutions. -/
theorem frobNormSq_transpose_pinv_mul_le {D : Matrix m n ℝ} {R : Matrix m p ℝ} {X : Matrix p n ℝ}
    (hX : IsFrobeniusLeastSquares D R X) : frobNormSq (D.pinv * R)ᵀ ≤ frobNormSq X := by
  rw [frobNormSq_eq_frobNormSq_pinv_add_sub hX]; exact le_add_of_nonneg_right (frobNormSq_nonneg _)

/-- Equality `frobNormSq X = frobNormSq (D.pinv * R)ᵀ` holds iff `X = (D.pinv * R)ᵀ`. -/
theorem frobNormSq_eq_frobNormSq_pinv_iff_eq
    {D : Matrix m n ℝ} {R : Matrix m p ℝ} {X : Matrix p n ℝ}
    (hX : IsFrobeniusLeastSquares D R X) :
    frobNormSq X = frobNormSq (D.pinv * R)ᵀ ↔ X = (D.pinv * R)ᵀ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ congrArg frobNormSq h⟩
  have hpyth := frobNormSq_eq_frobNormSq_pinv_add_sub hX
  exact sub_eq_zero.mp (frobNormSq_eq_zero_iff.mp (by linarith))

/-- **Unique minimum-Frobenius-norm least-squares theorem** for `(D.pinv * R)ᵀ`. -/
theorem existsUnique_isFrobeniusLeastSquares_frobNormSq_le (D : Matrix m n ℝ) (R : Matrix m p ℝ) :
    ∃! X : Matrix p n ℝ,
      IsFrobeniusLeastSquares D R X ∧
        ∀ Y : Matrix p n ℝ, IsFrobeniusLeastSquares D R Y → frobNormSq X ≤ frobNormSq Y := by
  refine ⟨(D.pinv * R)ᵀ,
    ⟨isFrobeniusLeastSquares_pinv D R, fun _ hY ↦ frobNormSq_transpose_pinv_mul_le hY⟩, ?_⟩
  rintro X ⟨hX, hmin⟩
  exact (frobNormSq_eq_frobNormSq_pinv_iff_eq hX).mp
    (le_antisymm (hmin _ (isFrobeniusLeastSquares_pinv D R)) (frobNormSq_transpose_pinv_mul_le hX))

/-- **Full-column-rank uniqueness** of `(D.pinv * R)ᵀ` when `D.mulVec` is injective. -/
theorem eq_transpose_pinv_mul_of_isFrobeniusLeastSquares
    {D : Matrix m n ℝ} {R : Matrix m p ℝ} {X : Matrix p n ℝ}
    (hD : Function.Injective D.mulVec) (hX : IsFrobeniusLeastSquares D R X) :
    X = (D.pinv * R)ᵀ := by
  classical
  have hcolX := (isFrobeniusLeastSquares_iff_forall_col D R X).mp hX
  have hcolP := (isFrobeniusLeastSquares_iff_forall_col D R (D.pinv * R)ᵀ).mp
    (isFrobeniusLeastSquares_pinv D R)
  ext j c
  have heq_lin : D.toEuclideanLin (WithLp.toLp 2 (X j)) =
      D.toEuclideanLin (WithLp.toLp 2 ((D.pinv * R)ᵀ j)) :=
    (isLeastSquaresSol_iff_toEuclideanLin_eq.mp (hcolX j)).trans
      (isLeastSquaresSol_iff_toEuclideanLin_eq.mp (hcolP j)).symm
  exact congr_fun (hD (congrArg WithLp.ofLp heq_lin)) c

/-- `(D.truncSvdPinv tol * R)ᵀ` solves Frobenius least squares for `(D.truncSvdTol tol, R)`. -/
theorem isFrobeniusLeastSquares_truncSvdPinv [DecidableEq n]
    (D : Matrix m n ℝ) (R : Matrix m p ℝ) (tol : ℝ) :
    IsFrobeniusLeastSquares (D.truncSvdTol tol) R (D.truncSvdPinv tol * R)ᵀ := by
  rw [truncSvdPinv_eq_pinv_truncSvdTol]; exact isFrobeniusLeastSquares_pinv (D.truncSvdTol tol) R

/-- **Frobenius stability of tolerance-truncated SVD regularization** (`0 < tol`). -/
theorem frobNormSq_transpose_truncSvdPinv_mul_le [DecidableEq n]
    (D : Matrix m n ℝ) (R : Matrix m p ℝ) {tol : ℝ} (htol : 0 < tol) :
    frobNormSq (D.truncSvdPinv tol * R)ᵀ ≤ tol⁻¹ ^ 2 * frobNormSq R := by
  classical
  have hR_col : frobNormSq R = ∑ j : p, ‖WithLp.toLp 2 (fun i ↦ R i j)‖ ^ 2 := by
    rw [← frobNormSq_transpose, frobNormSq_eq_sum_row_norm_sq]; rfl
  rw [frobNormSq_eq_sum_row_norm_sq, hR_col, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [row_transpose_mul_eq_toEuclideanLin, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_truncSvdPinv_toEuclideanLin_le_inv_mul D (WithLp.toLp 2 (fun i ↦ R i j)) htol) 2
end FrobeniusLeastSquares

section Convergence
/-- **No-truncation exactness** when `tol ≤ s` for every `s ∈ D.posSingularValueSet`. -/
theorem transpose_truncSvdPinv_mul_eq_pinv_of_forall_ge {m n p : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (D : Matrix m n ℝ) (R : Matrix m p ℝ) {tol : ℝ}
    (h : ∀ s ∈ D.posSingularValueSet, tol ≤ s) :
    (D.truncSvdPinv tol * R)ᵀ = (D.pinv * R)ᵀ := by rw [truncSvdPinv_eq_pinv_of_forall_ge h]

/-- **Filter convergence of inferred operators (`Δt → 0`)** as `R_approx → R_exact`. -/
theorem tendsto_transpose_pinv_mul {ι m n p : Type*} [Fintype m] [Fintype n]
    {l : Filter ι} (D : Matrix m n ℝ) {R_approx : ι → Matrix m p ℝ} {R_exact : Matrix m p ℝ}
    (hR : Filter.Tendsto R_approx l (nhds R_exact)) :
    Filter.Tendsto (fun h ↦ (D.pinv * R_approx h)ᵀ) l (nhds (D.pinv * R_exact)ᵀ) :=
  ((continuous_const.matrix_mul continuous_id).matrix_transpose.tendsto R_exact).comp hR

/-- **Asymptotic recovery of symmetrized operators under derivative approximation (`Δt → 0`).** -/
theorem tendsto_opInf_symmetrized_recovery {ι k col₂ p : Type*}
    [Fintype k] [Fintype col₂] {r : ℕ} {l : Filter ι}
    (W : Matrix (Fin r) k ℝ) (B : Matrix k col₂ ℝ)
    (H_quad : Matrix p (Fin r × Fin r) ℝ) (H_other : Matrix p col₂ ℝ)
    {R_approx : ι → Matrix k p ℝ}
    (hD : Function.Injective (Matrix.fromCols (symQuadMat W) B).mulVec)
    (hR : Filter.Tendsto R_approx l (nhds ((W.khatriRao W)ᵀ * H_quadᵀ + B * H_otherᵀ))) :
    Filter.Tendsto (fun h ↦ ((Matrix.fromCols (W.khatriRao W)ᵀ B).pinv * R_approx h)ᵀ) l
      (nhds (Matrix.fromCols (kroneckerSymmetrize H_quad) H_other)) := by
  rw [← pinv_fromCols_khatriRao_self_recovery W B H_quad H_other _ hD rfl]
  exact tendsto_transpose_pinv_mul _ hR
end Convergence

end PaperLib.ReducedOrder

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 6. Concrete `Fin 2` witnesses and non-vacuity checks -/

section FinTwoWitnesses
/-- Explicit asymmetric `2 × 4` real quadratic operator matrix with entry `2` at `0, (0, 1)`. -/
def asymQuadWitnessFinTwo : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun i pq ↦ if i = 0 ∧ pq = (0, 1) then 2 else 0

/-- `asymQuadWitnessFinTwo` is strictly asymmetric (`kroneckerSymmetrize H ≠ H`). -/
theorem kroneckerSymmetrize_asymQuadWitnessFinTwo_ne :
    kroneckerSymmetrize asymQuadWitnessFinTwo ≠ asymQuadWitnessFinTwo := by
  intro h; have h01 := congr_fun (congr_fun h 0) (0, 1); simp [asymQuadWitnessFinTwo] at h01

/-- Positive and negative witness on `Fin 2`: `asymQuadWitnessFinTwo` is not Kronecker-symmetric,
yet its Kronecker symmetrization is swap-invariant and agrees on all
`PaperLib.Matrix.kroneckerVec x x`. -/
theorem exists_asymmetric_quad_witness_fin_two :
    ∃ H : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ,
      kroneckerSymmetrize H ≠ H ∧
        kroneckerSymmetrize H * kroneckerSwap ℝ (Fin 2) (Fin 2) = kroneckerSymmetrize H ∧
        ∀ x : Fin 2 → ℝ, kroneckerSymmetrize H *ᵥ kroneckerVec x x = H *ᵥ kroneckerVec x x :=
  ⟨asymQuadWitnessFinTwo, kroneckerSymmetrize_asymQuadWitnessFinTwo_ne,
    kroneckerSymmetrize_mul_kroneckerSwap asymQuadWitnessFinTwo,
    kroneckerSymmetrize_mulVec_kroneckerVec_self asymQuadWitnessFinTwo⟩

/-- Intended-domain non-vacuity witness on `r = 2`, `k = 4`, `col₂ = Fin 1`. -/
theorem exists_opInf_symmetrized_recovery_witness_fin_two :
    ∃ (W : Matrix (Fin 2) (Fin 4) ℝ) (B : Matrix (Fin 4) (Fin 1) ℝ)
      (H_quad : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ) (H_other : Matrix (Fin 2) (Fin 1) ℝ),
      kroneckerSymmetrize H_quad ≠ H_quad ∧
      Function.Injective (Matrix.fromCols (symQuadMat W) B).mulVec ∧
      ¬ Function.Injective (Matrix.fromCols (W.khatriRao W)ᵀ B).mulVec ∧
      (((Matrix.fromCols (W.khatriRao W)ᵀ B).pinv *
          ((W.khatriRao W)ᵀ * H_quadᵀ + B * H_otherᵀ))ᵀ =
        Matrix.fromCols (kroneckerSymmetrize H_quad) H_other) := by
  let W : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun p t ↦
    if p = 0 then (if t = 1 ∨ t = 3 then 1 else 0) else (if t = 2 ∨ t = 3 then 1 else 0)
  let B : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let H_other : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 3 else -1
  have hinj : Function.Injective (Matrix.fromCols (symQuadMat W) B).mulVec := by
    rw [← coe_mulVecLin, injective_iff_map_eq_zero]; intro v hv
    have row_eq (t : Fin 4) : (Matrix.fromCols (symQuadMat W) B *ᵥ v) t = 0 := congr_fun hv t
    have h0 := row_eq 0; have h1 := row_eq 1; have h2 := row_eq 2; have h3 := row_eq 3
    let u00 : SymQuadIdx 2 := ⟨0, 0, le_rfl⟩
    let u01 : SymQuadIdx 2 := ⟨0, 1, by decide⟩
    let u11 : SymQuadIdx 2 := ⟨1, 1, le_rfl⟩
    have hsum_u (f : SymQuadIdx 2 → ℝ) : (∑ u : SymQuadIdx 2, f u) = f u00 + f u01 + f u11 := by
      have huniv : (Finset.univ : Finset (SymQuadIdx 2)) = {u00, u01, u11} := by decide
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton, add_assoc]
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, hsum_u, Fintype.sum_unique,
      Fin.default_eq_zero, fromCols_apply_inl, fromCols_apply_inr, symQuadMat_apply, W, B, u00, u01,
      u11, of_apply] at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    ext x; rcases x with (⟨i, j, hij⟩ | c)
    · fin_cases i <;> fin_cases j
      · change v (Sum.inl u00) = 0; linarith
      · change v (Sum.inl u01) = 0; linarith
      · exact absurd hij (by decide)
      · change v (Sum.inl u11) = 0; linarith
    · rw [Fin.eq_zero c]; exact h0
  exact ⟨W, B, asymQuadWitnessFinTwo, H_other, kroneckerSymmetrize_asymQuadWitnessFinTwo_ne, hinj,
    not_injective_mulVec_fromCols_transpose_khatriRao_self (by decide) W B,
    pinv_fromCols_khatriRao_self_recovery W B asymQuadWitnessFinTwo H_other _ hinj rfl⟩
end FinTwoWitnesses

end PaperLib.Matrix
