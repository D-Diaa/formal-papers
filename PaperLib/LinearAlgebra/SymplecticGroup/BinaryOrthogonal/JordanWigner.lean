module

public import PaperLib.LinearAlgebra.BilinearForm.CharTwo
public import PaperLib.LinearAlgebra.SymplecticGroup.BinaryOrthogonal.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# Jordan–Wigner Conjugation and Symplectic Embedding of $\mathrm{O}(2n, \mathbb{F}_2)$

This module develops the strictly triangular and alternating matrices $\omega_L$, $\omega_U$, and
$\omega_N = \omega_L + \omega_U = \mathbf{1}_N \mathbf{1}_N^{\mathsf{T}} + I_N$ over
$\mathbb{F}_2$, the binary Jordan–Wigner conjugation matrix $W_{2n}$, and the canonical injective
group homomorphism embedding $\mathrm{O}(2n, \mathbb{F}_2)$ into the binary symplectic group
$\mathrm{Sp}_{2n}(\mathbb{F}_2)$:

1. Triangular decomposition $\omega_N = \omega_L + \omega_U$, symmetry, alternation
   ($v \cdot (\omega_N v) = 0$), rank-one decomposition $\omega_N = \mathbf{1}_N
   \mathbf{1}_N^{\mathsf{T}} + I_N$, involutivity $\omega_{2n}^2 = I_{2n}$ in even dimension,
   and invariance under $\mathrm{O}(N, \mathbb{F}_2)$.
2. The binary Jordan–Wigner matrix $W_{2n} = I_{2n} + B_{2n}$, where $B_{2n}$ has entries $1$ iff
   $\lfloor i / 2 \rfloor < \lfloor j / 2 \rfloor$, proving $W_{2n}^2 = I_{2n}$ and the normal-form
   conjugation identity $W_{2n}^{\mathsf{T}} \eta_{2n} W_{2n} = \omega_{2n}$ via the
   block-constant factorization $B_{2n}^2 = B_{2n}^{\mathsf{T}} B_{2n} = 0$.
3. The injective group homomorphism
   `Matrix.SymplecticGroup.orthogonalToSymplecticHom` sending $A \in \mathrm{O}(2n, \mathbb{F}_2)$
   to the block-reindexed matrix $W_{2n} A W_{2n}$ in `Matrix.symplecticGroup (Fin n) (ZMod 2)`.

## Main declarations

* `Matrix.SymplecticGroup.omegaLower`, `Matrix.SymplecticGroup.omegaUpper`,
  `Matrix.SymplecticGroup.omegaMat`: strictly triangular parts and alternating form $\omega_N$ over
  $\mathbb{F}_2$.
* `Matrix.SymplecticGroup.isSymm_omegaMat`,
  `Matrix.SymplecticGroup.dotProduct_omegaMat_mulVec_self`,
  `Matrix.SymplecticGroup.omegaMat_eq_vecMulVec_add_one`,
  `Matrix.SymplecticGroup.omegaMat_mul_self`,
  `Matrix.SymplecticGroup.transpose_mul_omegaMat_mul_of_mem_orthogonalGroup`: algebraic and
  invariance properties of $\omega_N$.
* `Matrix.SymplecticGroup.jordanWignerBin`, `Matrix.SymplecticGroup.jordanWignerBin_mul_self`,
  `Matrix.SymplecticGroup.jordanWignerBin_transpose_mul_blockHyperbolic_mul`: binary Jordan–Wigner
  involution conjugating `Matrix.blockHyperbolic (ZMod 2) n` to `omegaMat (2 * n)`.
* `Matrix.SymplecticGroup.mem_symplecticGroup_reindex_of_mem_orthogonalGroup`,
  `Matrix.SymplecticGroup.orthogonalToSymplecticHom`,
  `Matrix.SymplecticGroup.coe_orthogonalToSymplecticHom`,
  `Matrix.SymplecticGroup.orthogonalToSymplecticHom_injective`: injective embedding
  $\mathrm{O}(2n, \mathbb{F}_2) \hookrightarrow \mathrm{Sp}_{2n}(\mathbb{F}_2)$.
-/

public section

namespace Matrix.SymplecticGroup

/-- Local commutative star structure on `ZMod 2`. -/
private local instance instStarRingZModTwo : StarRing (ZMod 2) := starRingOfComm

private lemma zmodTwo_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide

private lemma dotProduct_mulVec_transpose {N : ℕ} (A : Matrix (Fin N) (Fin N) (ZMod 2))
    (u v : Fin N → ZMod 2) : u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (Aᵀ *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]

/-! ### Part 1: Alternating Form $\omega_N$ and Triangular Decomposition -/

section OmegaMatrix

/-- Strictly lower-triangular binary matrix $\omega_L$ with $(\omega_L)_{ij} = 1$ iff $j < i$. -/
def omegaLower (N : ℕ) : Matrix (Fin N) (Fin N) (ZMod 2) :=
  Matrix.of fun i j ↦ if j < i then 1 else 0

/-- Definitional unfolding of `omegaLower`. -/
theorem omegaLower_def (N : ℕ) :
    omegaLower N = Matrix.of fun i j : Fin N ↦ if j < i then (1 : ZMod 2) else 0 := by rfl

/-- Entry evaluation of `omegaLower`. -/
@[simp, grind =]
theorem omegaLower_apply (N : ℕ) (i j : Fin N) :
    omegaLower N i j = if j < i then 1 else 0 := by rfl

/-- Strictly upper-triangular binary matrix $\omega_U = \omega_L^{\mathsf{T}}$. -/
def omegaUpper (N : ℕ) : Matrix (Fin N) (Fin N) (ZMod 2) := (omegaLower N)ᵀ

/-- Definitional unfolding of `omegaUpper`. -/
theorem omegaUpper_def (N : ℕ) : omegaUpper N = (omegaLower N)ᵀ := by rfl

/-- Entry evaluation of `omegaUpper`. -/
@[simp, grind =]
theorem omegaUpper_apply (N : ℕ) (i j : Fin N) :
    omegaUpper N i j = if i < j then 1 else 0 := by rfl

/-- The alternating matrix $\omega_N = \omega_L + \omega_U$ over $\mathbb{F}_2$ (zeros on the
diagonal, ones off the diagonal). -/
def omegaMat (N : ℕ) : Matrix (Fin N) (Fin N) (ZMod 2) := omegaLower N + omegaUpper N

/-- Definitional unfolding of `omegaMat`. -/
theorem omegaMat_def (N : ℕ) : omegaMat N = omegaLower N + omegaUpper N := by rfl

/-- Entry evaluation of `omegaMat`: `0` on the diagonal and `1` off the diagonal. -/
@[simp, grind =]
theorem omegaMat_apply (N : ℕ) (i j : Fin N) :
    omegaMat N i j = if i = j then 0 else 1 := by
  rw [omegaMat_def, Matrix.add_apply, omegaLower_apply, omegaUpper_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, hij.ne, hij.not_gt]
  · simp
  · simp [hji, hji.ne', hji.not_gt]

/-- `omegaMat N` is symmetric over $\mathbb{F}_2$. -/
theorem isSymm_omegaMat (N : ℕ) : (omegaMat N).IsSymm := by
  ext i j; simp [eq_comm]

/-- `omegaMat N` defines an alternating bilinear pairing over $\mathbb{F}_2$. -/
theorem dotProduct_omegaMat_mulVec_self (N : ℕ) (v : Fin N → ZMod 2) :
    v ⬝ᵥ (omegaMat N *ᵥ v) = 0 := by
  have htr : v ⬝ᵥ (omegaUpper N *ᵥ v) = v ⬝ᵥ (omegaLower N *ᵥ v) := by
    rw [omegaUpper_def, dotProduct_mulVec_transpose, Matrix.transpose_transpose]
  rw [omegaMat_def, Matrix.add_mulVec, dotProduct_add, htr]
  exact zmodTwo_add_self _

/-- `omegaMat N` decomposes as `Matrix.vecMulVec (allOnes N) (allOnes N) + 1`. -/
theorem omegaMat_eq_vecMulVec_add_one (N : ℕ) :
    omegaMat N = Matrix.vecMulVec (allOnes N) (allOnes N) + 1 := by
  ext i j
  rw [omegaMat_apply, Matrix.add_apply, Matrix.vecMulVec_apply, allOnes_apply,
    allOnes_apply, mul_one, Matrix.one_apply]
  by_cases hij : i = j
  · simp [hij, zmodTwo_add_self]
  · simp [hij]

/-- In even dimension `2 * n`, `omegaMat (2 * n)` is an involution: $\omega_{2n}^2 = I_{2n}$. -/
@[simp]
theorem omegaMat_mul_self (n : ℕ) : omegaMat (2 * n) * omegaMat (2 * n) = 1 := by
  rw [omegaMat_eq_vecMulVec_add_one, add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.vecMulVec_mul_vecMulVec, ← parity_def, parity_allOnes_two_mul,
    zero_smul, Matrix.vecMulVec_zero, zero_add, ← add_assoc]
  have hzero : Matrix.vecMulVec (allOnes (2 * n)) (allOnes (2 * n)) +
      Matrix.vecMulVec (allOnes (2 * n)) (allOnes (2 * n)) = 0 := by
    ext i j; exact zmodTwo_add_self _
  rw [hzero, zero_add]

/-- Every matrix in `Matrix.orthogonalGroup (Fin N) (ZMod 2)` preserves `omegaMat N`. -/
theorem transpose_mul_omegaMat_mul_of_mem_orthogonalGroup {N : ℕ}
    {A : Matrix (Fin N) (Fin N) (ZMod 2)}
    (hA : A ∈ Matrix.orthogonalGroup (Fin N) (ZMod 2)) :
    Aᵀ * omegaMat N * A = omegaMat N := by
  have hAt : Aᵀ ∈ Matrix.orthogonalGroup (Fin N) (ZMod 2) :=
    Matrix.transpose_mem_unitaryGroup_iff.mpr hA
  have h1 : Aᵀ *ᵥ allOnes N = allOnes N := mulVec_allOnes_eq_of_mem_orthogonalGroup hAt
  have h1' : allOnes N ᵥ* A = allOnes N := by rw [← Matrix.mulVec_transpose]; exact h1
  rw [omegaMat_eq_vecMulVec_add_one, mul_add, add_mul, Matrix.mul_one,
    (Matrix.mem_orthogonalGroup_iff' (Fin N) (ZMod 2)).mp hA, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, h1, h1']

end OmegaMatrix

/-! ### Part 2: Binary Jordan–Wigner Conjugation and Symplectic Embedding -/

section JordanWignerEmbedding

/-- The binary Jordan–Wigner conjugation matrix $W_{2n} \in M_{2n}(\mathbb{F}_2)$ with entries
$W_{ij} = 1$ iff $i = j$ or $\lfloor i / 2 \rfloor < \lfloor j / 2 \rfloor$. -/
def jordanWignerBin (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = j ∨ i.1 / 2 < j.1 / 2 then 1 else 0

/-- Definitional unfolding of `jordanWignerBin`. -/
theorem jordanWignerBin_def (n : ℕ) :
    jordanWignerBin n =
      Matrix.of fun i j : Fin (2 * n) ↦ if i = j ∨ i.1 / 2 < j.1 / 2 then 1 else 0 := by rfl

/-- Entry evaluation of `jordanWignerBin`. -/
@[simp, grind =]
theorem jordanWignerBin_apply (n : ℕ) (i j : Fin (2 * n)) :
    jordanWignerBin n i j = if i = j ∨ i.1 / 2 < j.1 / 2 then 1 else 0 := by rfl

private def blockFlip {n : ℕ} (k : Fin (2 * n)) : Fin (2 * n) :=
  ⟨2 * (k.1 / 2) + (1 - k.1 % 2), by omega⟩

private lemma blockFlip_div_two {n : ℕ} (k : Fin (2 * n)) :
    (blockFlip k : ℕ) / 2 = (k : ℕ) / 2 := by dsimp [blockFlip]; omega

private lemma blockFlip_ne {n : ℕ} (k : Fin (2 * n)) : blockFlip k ≠ k := by
  intro h; have := congrArg Fin.val h; dsimp [blockFlip] at this; omega

private lemma blockHyperbolic_mulVec_entry {n : ℕ} (v : Fin (2 * n) → ZMod 2)
    (k : Fin (2 * n)) :
    (Matrix.blockHyperbolic (ZMod 2) n *ᵥ v) k = v (blockFlip k) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (blockFlip k)]
  · simp [Matrix.blockHyperbolic_apply, blockFlip_div_two, (blockFlip_ne k).symm]
  · intro j _ hj
    have hnot : ¬ ((k : ℕ) / 2 = (j : ℕ) / 2 ∧ k ≠ j) := by
      rintro ⟨hdiv, hne⟩; apply hj; ext; dsimp [blockFlip]
      have hne' : (k : ℕ) ≠ (j : ℕ) := fun h ↦ hne (Fin.ext h); omega
    simp [Matrix.blockHyperbolic_apply, hnot]
  · intro h; exact absurd (Finset.mem_univ (blockFlip k)) h

private def blockUpperMat (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2) :=
  Matrix.of fun i j ↦ if (i : ℕ) / 2 < (j : ℕ) / 2 then 1 else 0

private lemma jordanWignerBin_eq_one_add_blockUpper (n : ℕ) :
    jordanWignerBin n = 1 + blockUpperMat n := by
  ext i j
  rw [jordanWignerBin_apply, Matrix.add_apply, Matrix.one_apply, blockUpperMat, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hlt : (i : ℕ) / 2 < (j : ℕ) / 2 <;> simp [hij, hlt]

private lemma sum_fin_two_mul_blocks {n : ℕ} (f : Fin (2 * n) → ZMod 2) :
    ∑ k : Fin (2 * n), f k =
      ∑ m : Fin n, (f ⟨2 * m.1, by omega⟩ + f ⟨2 * m.1 + 1, by omega⟩) := by
  rw [← Equiv.sum_comp (Matrix.finSumEquivTwoMul n), Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  simp_rw [Matrix.finSumEquivTwoMul_inl, Matrix.finSumEquivTwoMul_inr]

private lemma mul_eq_zero_of_block_const {n : ℕ}
    (A B : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2))
    (hA : ∀ i (m : Fin n), A i ⟨2 * m.1, by omega⟩ = A i ⟨2 * m.1 + 1, by omega⟩)
    (hB : ∀ (m : Fin n) j, B ⟨2 * m.1, by omega⟩ j = B ⟨2 * m.1 + 1, by omega⟩ j) :
    A * B = 0 := by
  ext i j; rw [Matrix.mul_apply, Matrix.zero_apply, sum_fin_two_mul_blocks]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [hA i m, hB m j]
  exact zmodTwo_add_self _

private lemma blockUpperMat_mul_self (n : ℕ) : blockUpperMat n * blockUpperMat n = 0 := by
  refine mul_eq_zero_of_block_const _ _ (fun i m ↦ ?_) (fun m j ↦ ?_) <;>
    simp [blockUpperMat, show (2 * m.1) / 2 = m.1 from by omega,
      show (2 * m.1 + 1) / 2 = m.1 from by omega]

private lemma transpose_blockUpperMat_mul_self (n : ℕ) :
    (blockUpperMat n)ᵀ * blockUpperMat n = 0 := by
  refine mul_eq_zero_of_block_const _ _ (fun i m ↦ ?_) (fun m j ↦ ?_) <;>
    simp [blockUpperMat, show (2 * m.1) / 2 = m.1 from by omega,
      show (2 * m.1 + 1) / 2 = m.1 from by omega]

private lemma blockHyperbolic_mul_blockUpperMat (n : ℕ) :
    Matrix.blockHyperbolic (ZMod 2) n * blockUpperMat n = blockUpperMat n := by
  ext i j
  change (Matrix.blockHyperbolic (ZMod 2) n *ᵥ fun r ↦ blockUpperMat n r j) i =
    blockUpperMat n i j
  rw [blockHyperbolic_mulVec_entry]
  simp [blockUpperMat, blockFlip_div_two]

private lemma transpose_blockUpperMat_mul_blockHyperbolic (n : ℕ) :
    (blockUpperMat n)ᵀ * Matrix.blockHyperbolic (ZMod 2) n = (blockUpperMat n)ᵀ := by
  rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose,
    (Matrix.isSymm_blockHyperbolic (ZMod 2) n).eq]
  exact blockHyperbolic_mul_blockUpperMat n

/-- The binary Jordan–Wigner matrix is an involution: $W_{2n}^2 = I_{2n}$. -/
@[simp]
theorem jordanWignerBin_mul_self (n : ℕ) : jordanWignerBin n * jordanWignerBin n = 1 := by
  rw [jordanWignerBin_eq_one_add_blockUpper, add_mul, mul_add, mul_add]
  simp only [one_mul, mul_one, blockUpperMat_mul_self, add_zero, add_assoc]
  have h2 : blockUpperMat n + blockUpperMat n = 0 := by ext i j; exact zmodTwo_add_self _
  rw [h2, add_zero]

/-- Conjugating `Matrix.blockHyperbolic (ZMod 2) n` by `jordanWignerBin n` yields
`omegaMat (2 * n)`. -/
theorem jordanWignerBin_transpose_mul_blockHyperbolic_mul (n : ℕ) :
    (jordanWignerBin n)ᵀ * Matrix.blockHyperbolic (ZMod 2) n * jordanWignerBin n =
      omegaMat (2 * n) := by
  rw [jordanWignerBin_eq_one_add_blockUpper, Matrix.transpose_add, Matrix.transpose_one,
    add_mul, one_mul, transpose_blockUpperMat_mul_blockHyperbolic, mul_add, mul_one, add_mul,
    blockHyperbolic_mul_blockUpperMat, transpose_blockUpperMat_mul_self, add_zero]
  ext i j
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.blockHyperbolic_apply,
    blockUpperMat, Matrix.of_apply, omegaMat_apply]
  rcases lt_trichotomy ((i : ℕ) / 2) ((j : ℕ) / 2) with h | h | h
  · have hne : i ≠ j := fun heq ↦ by subst heq; exact h.ne rfl
    simp [hne, h.ne, h, h.not_gt]
  · by_cases hne : i = j <;> simp [h, hne]
  · have hne : i ≠ j := fun heq ↦ by subst heq; exact h.ne rfl
    simp [hne, h.ne', h, h.not_gt]

private lemma reindex_twoMul_symm_mul (n : ℕ)
    (M N : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2)) :
    Matrix.reindex (Matrix.finSumEquivTwoMul n).symm (Matrix.finSumEquivTwoMul n).symm
        (M * N) =
      Matrix.reindex (Matrix.finSumEquivTwoMul n).symm (Matrix.finSumEquivTwoMul n).symm M *
        Matrix.reindex (Matrix.finSumEquivTwoMul n).symm (Matrix.finSumEquivTwoMul n).symm
          N := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, Equiv.symm_symm]
  exact (Equiv.sum_comp (Matrix.finSumEquivTwoMul n) _).symm

private lemma reindex_twoMul_symm_transpose (n : ℕ)
    (M : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2)) :
    (Matrix.reindex (Matrix.finSumEquivTwoMul n).symm
      (Matrix.finSumEquivTwoMul n).symm M)ᵀ =
      Matrix.reindex (Matrix.finSumEquivTwoMul n).symm
        (Matrix.finSumEquivTwoMul n).symm Mᵀ := by
  ext i j; rfl

private lemma reindex_twoMul_symm_blockHyperbolic (n : ℕ) :
    Matrix.reindex (Matrix.finSumEquivTwoMul n).symm (Matrix.finSumEquivTwoMul n).symm
        (Matrix.blockHyperbolic (ZMod 2) n) =
      Matrix.J (Fin n) (ZMod 2) := by
  ext i j
  simp [Matrix.reindex_apply,
    ← Matrix.reindex_J_eq_blockHyperbolic (R := ZMod 2) (by decide) n]

private lemma mem_symplecticGroup_reindex_iff_blockHyperbolic {n : ℕ}
    {M : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2)} :
    Matrix.reindex (Matrix.finSumEquivTwoMul n).symm (Matrix.finSumEquivTwoMul n).symm M ∈
        Matrix.symplecticGroup (Fin n) (ZMod 2) ↔
      Mᵀ * Matrix.blockHyperbolic (ZMod 2) n * M = Matrix.blockHyperbolic (ZMod 2) n := by
  rw [_root_.SymplecticGroup.mem_iff', reindex_twoMul_symm_transpose,
    ← reindex_twoMul_symm_blockHyperbolic n, ← reindex_twoMul_symm_mul,
    ← reindex_twoMul_symm_mul]
  exact (Matrix.reindex (Matrix.finSumEquivTwoMul n).symm
    (Matrix.finSumEquivTwoMul n).symm).injective.eq_iff

/-- Every binary orthogonal matrix $A \in \mathrm{O}(2n, \mathbb{F}_2)$ maps under Jordan–Wigner
conjugation $W_{2n} A W_{2n}$ and reindexing by `Matrix.finSumEquivTwoMul n` into
`Matrix.symplecticGroup (Fin n) (ZMod 2)`. -/
theorem mem_symplecticGroup_reindex_of_mem_orthogonalGroup {n : ℕ}
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2)}
    (hA : A ∈ Matrix.orthogonalGroup (Fin (2 * n)) (ZMod 2)) :
    Matrix.reindex (Matrix.finSumEquivTwoMul n).symm (Matrix.finSumEquivTwoMul n).symm
        (jordanWignerBin n * A * jordanWignerBin n) ∈
      Matrix.symplecticGroup (Fin n) (ZMod 2) := by
  rw [mem_symplecticGroup_reindex_iff_blockHyperbolic]
  have hWtW : (jordanWignerBin n)ᵀ * (jordanWignerBin n)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, jordanWignerBin_mul_self, Matrix.transpose_one]
  have hW_omega : (jordanWignerBin n)ᵀ * omegaMat (2 * n) * jordanWignerBin n =
      Matrix.blockHyperbolic (ZMod 2) n := by
    rw [← jordanWignerBin_transpose_mul_blockHyperbolic_mul n]
    calc
      (jordanWignerBin n)ᵀ *
          ((jordanWignerBin n)ᵀ * Matrix.blockHyperbolic (ZMod 2) n * jordanWignerBin n) *
          jordanWignerBin n
          = ((jordanWignerBin n)ᵀ * (jordanWignerBin n)ᵀ) *
              Matrix.blockHyperbolic (ZMod 2) n *
              (jordanWignerBin n * jordanWignerBin n) := by simp only [Matrix.mul_assoc]
      _ = Matrix.blockHyperbolic (ZMod 2) n := by
          rw [hWtW, jordanWignerBin_mul_self, Matrix.one_mul, Matrix.mul_one]
  calc
    (jordanWignerBin n * A * jordanWignerBin n)ᵀ * Matrix.blockHyperbolic (ZMod 2) n *
        (jordanWignerBin n * A * jordanWignerBin n)
        = (jordanWignerBin n)ᵀ *
            (Aᵀ * ((jordanWignerBin n)ᵀ * Matrix.blockHyperbolic (ZMod 2) n *
              jordanWignerBin n) * A) * jordanWignerBin n := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (jordanWignerBin n)ᵀ * (Aᵀ * omegaMat (2 * n) * A) * jordanWignerBin n := by
          rw [jordanWignerBin_transpose_mul_blockHyperbolic_mul]
    _ = (jordanWignerBin n)ᵀ * omegaMat (2 * n) * jordanWignerBin n := by
          rw [transpose_mul_omegaMat_mul_of_mem_orthogonalGroup hA]
    _ = Matrix.blockHyperbolic (ZMod 2) n := hW_omega

/-- Canonical injective group homomorphism
$\mathrm{O}(2n, \mathbb{F}_2) \hookrightarrow \mathrm{Sp}_{2n}(\mathbb{F}_2)$ via
Jordan–Wigner conjugation $A \mapsto W_{2n} A W_{2n}$. -/
def orthogonalToSymplecticHom (n : ℕ) :
    Matrix.orthogonalGroup (Fin (2 * n)) (ZMod 2) →*
      Matrix.symplecticGroup (Fin n) (ZMod 2) where
  toFun A :=
    ⟨Matrix.reindex (Matrix.finSumEquivTwoMul n).symm (Matrix.finSumEquivTwoMul n).symm
        (jordanWignerBin n * (A : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2)) *
          jordanWignerBin n),
      mem_symplecticGroup_reindex_of_mem_orthogonalGroup A.2⟩
  map_one' := by
    ext i j
    simp [jordanWignerBin_mul_self, Matrix.reindex_apply, Matrix.one_apply,
      (Matrix.finSumEquivTwoMul n).injective.eq_iff]
  map_mul' A B := by
    refine Subtype.ext ?_
    change Matrix.reindex _ _
        (jordanWignerBin n *
          ((A : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2)) *
            (B : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2))) *
          jordanWignerBin n) =
      Matrix.reindex _ _
          (jordanWignerBin n * (A : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2)) *
            jordanWignerBin n) *
        Matrix.reindex _ _
          (jordanWignerBin n * (B : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2)) *
            jordanWignerBin n)
    rw [← reindex_twoMul_symm_mul]
    congr 1
    calc
      jordanWignerBin n *
          ((A : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2)) *
            (B : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2))) *
          jordanWignerBin n
          = jordanWignerBin n * (A : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2)) *
              (jordanWignerBin n * jordanWignerBin n) *
              (B : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2)) *
              jordanWignerBin n := by
            rw [jordanWignerBin_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = jordanWignerBin n * (A : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2)) *
            jordanWignerBin n *
            (jordanWignerBin n * (B : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2)) *
              jordanWignerBin n) := by simp only [Matrix.mul_assoc]

/-- Underlying matrix of `orthogonalToSymplecticHom n A`. -/
@[simp, grind =]
theorem coe_orthogonalToSymplecticHom (n : ℕ)
    (A : Matrix.orthogonalGroup (Fin (2 * n)) (ZMod 2)) :
    ((orthogonalToSymplecticHom n A : Matrix.symplecticGroup (Fin n) (ZMod 2)) :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) =
      Matrix.reindex (Matrix.finSumEquivTwoMul n).symm (Matrix.finSumEquivTwoMul n).symm
        (jordanWignerBin n * (A : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2)) *
          jordanWignerBin n) := by rfl

/-- `orthogonalToSymplecticHom n` is injective. -/
theorem orthogonalToSymplecticHom_injective (n : ℕ) :
    Function.Injective (orthogonalToSymplecticHom n) := by
  intro A B hAB
  have hmat := (Matrix.reindex (Matrix.finSumEquivTwoMul n).symm
    (Matrix.finSumEquivTwoMul n).symm).injective (congrArg Subtype.val hAB)
  have hconj :
      jordanWignerBin n *
          (jordanWignerBin n * (A : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2)) *
            jordanWignerBin n) *
          jordanWignerBin n =
      jordanWignerBin n *
          (jordanWignerBin n * (B : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2)) *
            jordanWignerBin n) *
          jordanWignerBin n := by
    rw [hmat]
  simp only [← Matrix.mul_assoc, jordanWignerBin_mul_self, Matrix.one_mul] at hconj
  simp only [Matrix.mul_assoc, jordanWignerBin_mul_self, Matrix.mul_one] at hconj
  exact Subtype.ext hconj

end JordanWignerEmbedding

end Matrix.SymplecticGroup
