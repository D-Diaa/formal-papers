module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

/-!
# Block-Banded Infinite Matrices, Parameter Derivatives, and $\ell^2$ Operators

This module develops dependent block-banded infinite matrices indexed by a disjoint union
$\mathcal{I} = \bigsqcup_{n \in \mathbb{N}} \iota_n$ of finite block-index types `ι n`, supporting
truncation-free algebraic recurrences, Lax commutator deformations, and bounded self-adjoint
realizations on $\ell^2(\mathcal{I}; \mathbb{K})$ for bivariate orthogonal polynomial systems.

## Main declarations

* `Matrix.BlockBanded`, `Matrix.BlockBanded.block`, `Matrix.BlockBanded.IsBandwidthLe`,
  `Matrix.BlockBanded.ofBlocks`, `Matrix.BlockBanded.blockDiag`, `Matrix.BlockBanded.tridiag`,
  `Matrix.BlockBanded.subdiag`, `Matrix.BlockBanded.transpose`: carrier, blocks, bandwidth, and
  constructors.
* `Matrix.BlockBanded.instRing`, `Matrix.BlockBanded.instAlgebra`,
  `Matrix.BlockBanded.finite_mul_support`, `Matrix.BlockBanded.block_mul_of_left`,
  `Matrix.BlockBanded.block_mul_of_right`, `Matrix.BlockBanded.mulColSeq`,
  `Matrix.BlockBanded.mulSeq`: ring/algebra structure, finite product support, block-product
  formulas, and associative block-column and scalar sequence actions.
* `Matrix.BlockBanded.HasEntrywiseDerivWithinAt`, `Matrix.BlockBanded.HasEntrywiseDerivAt`,
  `Matrix.BlockBanded.hasEntrywiseDerivWithinAt_iff_block`,
  `Matrix.BlockBanded.HasEntrywiseDerivWithinAt.mul`,
  `Matrix.BlockBanded.hasEntrywiseDerivWithinAt_pow_mul_pow_of_commutator`: parameter derivatives
  and Lax commutator Leibniz rules.
* `Matrix.BlockBanded.HasUniformBlockBound`, `Matrix.BlockBanded.toLpCLM`,
  `Matrix.BlockBanded.norm_toLpCLM_le`, `Matrix.BlockBanded.toLpCLM_mul`,
  `Matrix.BlockBanded.adjoint_toLpCLM`, `Matrix.BlockBanded.isSelfAdjoint_toLpCLM`,
  `Matrix.BlockBanded.spectrum_complex_toLpCLM_eq_image_real`,
  `Matrix.BlockBanded.im_eq_zero_of_hasEigenvalue_toLpCLM`: bounded $\ell^2$ operators, adjoint and
  spectral properties, and concrete positive/negative witnesses on `Fin (n + 1)`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace ENNReal Topology

namespace Matrix

/-- Dependent block-banded infinite matrices indexed by `Sigma ι` with entries in `R`, vanishing
outside a finite block bandwidth `b : ℕ`. -/
structure BlockBanded (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (R : Type*) [Zero R] where
  /-- The underlying infinite matrix entry function on `Sigma ι × Sigma ι`. -/
  toFun : Sigma ι → Sigma ι → R
  /-- Existence of a uniform block bandwidth outside which all entries vanish. -/
  exists_bandwidth :
    ∃ b : ℕ, ∀ u v : Sigma ι, b < Int.natAbs ((u.1 : ℤ) - (v.1 : ℤ)) → toFun u v = 0

namespace BlockBanded

/-! ### Part 1: Carrier, Blocks, Bandwidth, and Standard Constructors -/

section Basic

variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {R : Type*} [Zero R]

/-- Evaluation coercion viewing a block-banded matrix as `Sigma ι → Sigma ι → R`. -/
instance instCoeFun : CoeFun (BlockBanded ι R) (fun _ ↦ Sigma ι → Sigma ι → R) := ⟨toFun⟩
@[simp] theorem coe_mk (f : Sigma ι → Sigma ι → R) (hf) : ⇑(⟨f, hf⟩ : BlockBanded ι R) = f := rfl
/-- Pointwise extensionality for block-banded infinite matrices. -/
@[ext] theorem ext {M N : BlockBanded ι R} (h : ∀ u v : Sigma ι, M u v = N u v) : M = N := by
  cases M; cases N; simp only [mk.injEq]; funext u v; exact h u v

/-- The `(n, m)` finite rectangular block `Matrix (ι n) (ι m) R` of `M`. -/
def block (M : BlockBanded ι R) (n m : ℕ) : Matrix (ι n) (ι m) R :=
  Matrix.of fun i j ↦ M ⟨n, i⟩ ⟨m, j⟩
/-- Definitional expansion of `Matrix.BlockBanded.block`. -/
theorem block_def (M : BlockBanded ι R) (n m : ℕ) :
    M.block n m = Matrix.of fun i j ↦ M ⟨n, i⟩ ⟨m, j⟩ := rfl
@[simp, grind =] theorem block_apply (M : BlockBanded ι R) (n m : ℕ) (i : ι n) (j : ι m) :
    M.block n m i j = M ⟨n, i⟩ ⟨m, j⟩ := rfl
/-- Blockwise extensionality for block-banded infinite matrices. -/
theorem ext_block {M N : BlockBanded ι R} (h : ∀ n m : ℕ, M.block n m = N.block n m) : M = N :=
  ext fun ⟨n, i⟩ ⟨m, j⟩ ↦ congr_arg (fun B ↦ B i j) (h n m)

/-- Predicate asserting that `M` has block bandwidth at most `b`. -/
def IsBandwidthLe (M : BlockBanded ι R) (b : ℕ) : Prop :=
  ∀ n m : ℕ, b < Int.natAbs ((n : ℤ) - (m : ℤ)) → M.block n m = 0
/-- Definitional expansion of `Matrix.BlockBanded.IsBandwidthLe`. -/
theorem isBandwidthLe_def (M : BlockBanded ι R) (b : ℕ) :
    M.IsBandwidthLe b = (∀ n m : ℕ, b < Int.natAbs ((n : ℤ) - (m : ℤ)) → M.block n m = 0) := rfl
@[simp, grind =] theorem isBandwidthLe_iff {M : BlockBanded ι R} {b : ℕ} :
    M.IsBandwidthLe b ↔ ∀ n m : ℕ, b < Int.natAbs ((n : ℤ) - (m : ℤ)) → M.block n m = 0 := Iff.rfl
/-- Every `BlockBanded` matrix admits some finite bandwidth bound `b : ℕ`. -/
theorem exists_isBandwidthLe (M : BlockBanded ι R) : ∃ b : ℕ, M.IsBandwidthLe b :=
  let ⟨b, hb⟩ := M.exists_bandwidth
  ⟨b, fun n m hnm ↦ Matrix.ext fun i j ↦ hb ⟨n, i⟩ ⟨m, j⟩ hnm⟩
/-- Monotonicity of block bandwidth bounds. -/
theorem IsBandwidthLe.mono {M : BlockBanded ι R} {b₁ b₂ : ℕ}
    (hM : M.IsBandwidthLe b₁) (hle : b₁ ≤ b₂) : M.IsBandwidthLe b₂ :=
  fun n m h ↦ hM n m (lt_of_le_of_lt hle h)
/-- Blocks outside a valid bandwidth bound vanish. -/
theorem block_eq_zero_of_isBandwidthLe {M : BlockBanded ι R} {b n m : ℕ}
    (hM : M.IsBandwidthLe b) (hnm : b < Int.natAbs ((n : ℤ) - (m : ℤ))) : M.block n m = 0 :=
  hM n m hnm
/-- Scalar entries outside a valid bandwidth bound vanish. -/
theorem apply_eq_zero_of_isBandwidthLe {M : BlockBanded ι R} {b : ℕ} (hM : M.IsBandwidthLe b)
    {u v : Sigma ι} (huv : b < Int.natAbs ((u.1 : ℤ) - (v.1 : ℤ))) : M u v = 0 := by
  rcases u with ⟨n, i⟩; rcases v with ⟨m, j⟩; rw [← block_apply, hM n m huv, Matrix.zero_apply]

/-- Construct a block-banded matrix of bandwidth `b` from a block family `B`. -/
def ofBlocks (b : ℕ) (B : (n m : ℕ) → Matrix (ι n) (ι m) R)
    (hB : ∀ n m : ℕ, b < Int.natAbs ((n : ℤ) - (m : ℤ)) → B n m = 0) : BlockBanded ι R :=
  ⟨fun u v ↦ B u.1 v.1 u.2 v.2, ⟨b, fun ⟨n, i⟩ ⟨m, j⟩ h ↦ by simp [hB n m h]⟩⟩
/-- Definitional expansion of `Matrix.BlockBanded.ofBlocks`. -/
theorem ofBlocks_def (b : ℕ) (B : (n m : ℕ) → Matrix (ι n) (ι m) R)
    (hB : ∀ n m : ℕ, b < Int.natAbs ((n : ℤ) - (m : ℤ)) → B n m = 0) :
    ofBlocks b B hB = ⟨fun u v ↦ B u.1 v.1 u.2 v.2, (ofBlocks b B hB).exists_bandwidth⟩ := rfl
@[simp, grind =] theorem ofBlocks_apply (b : ℕ) (B : (n m : ℕ) → Matrix (ι n) (ι m) R) (hB)
    (u v : Sigma ι) : ofBlocks b B hB u v = B u.1 v.1 u.2 v.2 := rfl
@[simp, grind =] theorem block_ofBlocks (b : ℕ) (B : (n m : ℕ) → Matrix (ι n) (ι m) R) (hB)
    (n m : ℕ) : (ofBlocks b B hB).block n m = B n m := Matrix.ext fun _ _ ↦ rfl
/-- `ofBlocks b B hB` has block bandwidth at most `b`. -/
theorem isBandwidthLe_ofBlocks (b : ℕ) (B : (n m : ℕ) → Matrix (ι n) (ι m) R) (hB) :
    (ofBlocks b B hB).IsBandwidthLe b := fun n m h ↦ by simp [hB n m h]

/-- Block-diagonal infinite matrix (bandwidth `0`) with `(n, n)` blocks `D n`. -/
def blockDiag (D : (n : ℕ) → Matrix (ι n) (ι n) R) : BlockBanded ι R :=
  ofBlocks 0 (fun n m ↦ if h : n = m then (h ▸ D n : Matrix (ι n) (ι m) R) else 0)
    fun _ _ _ ↦ dite_eq_right_iff.mpr fun _ ↦ by omega
/-- Definitional expansion of `Matrix.BlockBanded.blockDiag`. -/
theorem blockDiag_def (D : (n : ℕ) → Matrix (ι n) (ι n) R) :
    blockDiag D = ofBlocks 0 (fun n m ↦ if h : n = m then (h ▸ D n : Matrix (ι n) (ι m) R) else 0)
      (fun _ _ _ ↦ dite_eq_right_iff.mpr fun _ ↦ by omega) := rfl
@[simp, grind =] theorem block_blockDiag_self (D : (n : ℕ) → Matrix (ι n) (ι n) R) (n : ℕ) :
    (blockDiag D).block n n = D n := by simp [blockDiag]
/-- Off-diagonal blocks of `blockDiag D` vanish. -/
theorem block_blockDiag_of_ne (D : (n : ℕ) → Matrix (ι n) (ι n) R) {n m : ℕ} (h : n ≠ m) :
    (blockDiag D).block n m = 0 := by simp [blockDiag, h]
/-- Every block-diagonal matrix has bandwidth at most `0`. -/
theorem isBandwidthLe_blockDiag_zero (D : (n : ℕ) → Matrix (ι n) (ι n) R) :
    (blockDiag D).IsBandwidthLe 0 := isBandwidthLe_ofBlocks _ _ _

section Tridiag
variable (L : (n : ℕ) → Matrix (ι n) (ι (n + 1)) R)
  (D : (n : ℕ) → Matrix (ι n) (ι n) R) (C : (n : ℕ) → Matrix (ι (n + 1)) (ι n) R)
/-- Block-tridiagonal infinite matrix (bandwidth `1`) with superdiagonal blocks `L n` at
`(n, n + 1)`, diagonal blocks `D n` at `(n, n)`, and subdiagonal blocks `C n` at `(n + 1, n)`. -/
def tridiag : BlockBanded ι R :=
  ofBlocks 1
    (fun n m ↦ if hm : m = n then (hm ▸ D n : Matrix (ι n) (ι m) R)
      else if hL : m = n + 1 then (hL ▸ L n : Matrix (ι n) (ι m) R)
      else if hC : n = m + 1 then (hC ▸ C m : Matrix (ι n) (ι m) R) else 0)
    fun _ _ _ ↦ by
      rw [dite_eq_right_iff.mpr fun _ ↦ by omega, dite_eq_right_iff.mpr fun _ ↦ by omega,
        dite_eq_right_iff.mpr fun _ ↦ by omega]
/-- Definitional expansion of `Matrix.BlockBanded.tridiag`. -/
theorem tridiag_def :
    tridiag L D C = ofBlocks 1
      (fun n m ↦ if hm : m = n then (hm ▸ D n : Matrix (ι n) (ι m) R)
        else if hL : m = n + 1 then (hL ▸ L n : Matrix (ι n) (ι m) R)
        else if hC : n = m + 1 then (hC ▸ C m : Matrix (ι n) (ι m) R) else 0)
      (fun _ _ _ ↦ by
        rw [dite_eq_right_iff.mpr fun _ ↦ by omega, dite_eq_right_iff.mpr fun _ ↦ by omega,
          dite_eq_right_iff.mpr fun _ ↦ by omega]) := rfl
@[simp, grind =] theorem block_tridiag_self (n : ℕ) : (tridiag L D C).block n n = D n := by
  simp [tridiag]
@[simp, grind =] theorem block_tridiag_succ_right (n : ℕ) :
    (tridiag L D C).block n (n + 1) = L n := by simp [tridiag]
@[simp, grind =] theorem block_tridiag_succ_left (n : ℕ) :
    (tridiag L D C).block (n + 1) n = C n := by
  rw [tridiag, block_ofBlocks]; split_ifs with h₁ h₂ h₃ <;> first | omega | (cases h₃; rfl)
/-- Off-tridiagonal blocks of `tridiag L D C` vanish. -/
theorem block_tridiag_eq_zero {n m : ℕ} (h₁ : m ≠ n) (h₂ : m ≠ n + 1) (h₃ : n ≠ m + 1) :
    (tridiag L D C).block n m = 0 := by simp [tridiag, h₁, h₂, h₃]
/-- Every block-tridiagonal matrix has bandwidth at most `1`. -/
theorem isBandwidthLe_tridiag_one : (tridiag L D C).IsBandwidthLe 1 := isBandwidthLe_ofBlocks _ _ _
end Tridiag

/-- Purely block-subdiagonal infinite matrix with `(n + 1, n)` blocks `C n` and zero elsewhere. -/
def subdiag (C : (n : ℕ) → Matrix (ι (n + 1)) (ι n) R) : BlockBanded ι R := tridiag 0 0 C
/-- Definitional expansion of `Matrix.BlockBanded.subdiag`. -/
theorem subdiag_def (C : (n : ℕ) → Matrix (ι (n + 1)) (ι n) R) : subdiag C = tridiag 0 0 C := rfl
@[simp, grind =] theorem block_subdiag_succ_left (C : (n : ℕ) → Matrix (ι (n + 1)) (ι n) R)
    (n : ℕ) : (subdiag C).block (n + 1) n = C n := by simp [subdiag]
@[simp] theorem block_subdiag_self (C : (n : ℕ) → Matrix (ι (n + 1)) (ι n) R) (n : ℕ) :
    (subdiag C).block n n = 0 := by simp [subdiag]
@[simp] theorem block_subdiag_succ_right (C : (n : ℕ) → Matrix (ι (n + 1)) (ι n) R) (n : ℕ) :
    (subdiag C).block n (n + 1) = 0 := by simp [subdiag]
/-- Every block `(n, m)` of `subdiag C` with `n ≠ m + 1` vanishes. -/
theorem block_subdiag_eq_zero (C : (n : ℕ) → Matrix (ι (n + 1)) (ι n) R) {n m : ℕ}
    (h : n ≠ m + 1) : (subdiag C).block n m = 0 := by
  rcases eq_or_ne m n with rfl | h₁
  · simp
  · rcases eq_or_ne m (n + 1) with rfl | h₂
    · simp
    · exact block_tridiag_eq_zero 0 0 C h₁ h₂ h
@[simp, grind =] theorem block_subdiag_zero_left (C : (n : ℕ) → Matrix (ι (n + 1)) (ι n) R)
    (m : ℕ) : (subdiag C).block 0 m = 0 := block_subdiag_eq_zero C (by omega)
/-- Every block-subdiagonal matrix has bandwidth at most `1`. -/
theorem isBandwidthLe_subdiag_one (C : (n : ℕ) → Matrix (ι (n + 1)) (ι n) R) :
    (subdiag C).IsBandwidthLe 1 := isBandwidthLe_tridiag_one 0 0 C

/-- Transpose involution on block-banded infinite matrices. -/
def transpose (M : BlockBanded ι R) : BlockBanded ι R :=
  ⟨fun u v ↦ M v u, let ⟨b, hb⟩ := M.exists_bandwidth; ⟨b, fun u v _ ↦ hb v u (by omega)⟩⟩
/-- Definitional expansion of `Matrix.BlockBanded.transpose`. -/
theorem transpose_def (M : BlockBanded ι R) :
    M.transpose = ⟨fun u v ↦ M v u, M.transpose.exists_bandwidth⟩ := rfl
@[simp, grind =] theorem transpose_apply (M : BlockBanded ι R) (u v : Sigma ι) :
    M.transpose u v = M v u := rfl
@[simp, grind =] theorem block_transpose (M : BlockBanded ι R) (n m : ℕ) :
    M.transpose.block n m = (M.block m n)ᵀ := rfl
@[simp] theorem transpose_transpose (M : BlockBanded ι R) : M.transpose.transpose = M := rfl
/-- Transposition preserves any block bandwidth bound `b`. -/
theorem IsBandwidthLe.transpose {M : BlockBanded ι R} {b : ℕ} (hM : M.IsBandwidthLe b) :
    M.transpose.IsBandwidthLe b :=
  fun n m _ ↦ by rw [block_transpose, hM m n (by omega), Matrix.transpose_zero]
@[simp] theorem transpose_blockDiag (D : (n : ℕ) → Matrix (ι n) (ι n) R) :
    (blockDiag D).transpose = blockDiag (fun n ↦ (D n)ᵀ) :=
  ext_block fun n m ↦ by
    rw [block_transpose]
    rcases eq_or_ne n m with rfl | h
    · simp
    · rw [block_blockDiag_of_ne D (Ne.symm h), block_blockDiag_of_ne _ h, Matrix.transpose_zero]
@[simp] theorem transpose_tridiag (L : (n : ℕ) → Matrix (ι n) (ι (n + 1)) R)
    (D : (n : ℕ) → Matrix (ι n) (ι n) R) (C : (n : ℕ) → Matrix (ι (n + 1)) (ι n) R) :
    (tridiag L D C).transpose =
      tridiag (fun n ↦ (C n)ᵀ) (fun n ↦ (D n)ᵀ) (fun n ↦ (L n)ᵀ) :=
  ext_block fun n m ↦ by
    rw [block_transpose]
    rcases eq_or_ne m n with rfl | h₁
    · simp
    · rcases eq_or_ne m (n + 1) with rfl | h₂
      · simp
      · rcases eq_or_ne n (m + 1) with rfl | h₃
        · simp
        · rw [block_tridiag_eq_zero L D C (Ne.symm h₁) h₃ h₂,
            block_tridiag_eq_zero _ _ _ h₁ h₂ h₃, Matrix.transpose_zero]
end Basic

/-! ### Part 2: Associative Algebra, Transpose Homomorphism, and Block Actions -/

section ZeroOne
variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {R : Type*}

/-- The zero block-banded infinite matrix. -/
instance instZero [Zero R] : Zero (BlockBanded ι R) := ⟨⟨0, 0, fun _ _ _ ↦ rfl⟩⟩
@[simp, grind =] theorem zero_apply [Zero R] (u v : Sigma ι) : (0 : BlockBanded ι R) u v = 0 := rfl
@[simp, grind =] theorem block_zero [Zero R] (n m : ℕ) : (0 : BlockBanded ι R).block n m = 0 := rfl
@[simp] theorem transpose_zero [Zero R] : (0 : BlockBanded ι R).transpose = 0 := rfl

/-- The zero matrix has bandwidth at most `b` for every `b : ℕ`. -/
theorem isBandwidthLe_zero [Zero R] (b : ℕ) : (0 : BlockBanded ι R).IsBandwidthLe b :=
  fun _ _ _ ↦ rfl

@[simp] theorem blockDiag_zero [Zero R] : blockDiag (0 : (n : ℕ) → Matrix (ι n) (ι n) R) = 0 :=
  ext_block fun n m ↦ by
    rcases eq_or_ne n m with rfl | h
    · simp
    · rw [block_blockDiag_of_ne _ h, block_zero]

/-- The identity block-banded infinite matrix with identity diagonal blocks `I_{\iota_n}`. -/
noncomputable instance instOne [Zero R] [One R] : One (BlockBanded ι R) where
  one := by classical exact blockDiag fun _ ↦ 1

@[simp] theorem blockDiag_one [Zero R] [One R] [∀ n, DecidableEq (ι n)] :
    blockDiag (fun n ↦ (1 : Matrix (ι n) (ι n) R)) = 1 := by
  change blockDiag (fun n ↦ (1 : Matrix (ι n) (ι n) R)) =
    blockDiag (fun n ↦ @OfNat.ofNat (Matrix (ι n) (ι n) R) 1 (@One.toOfNat1 _
      (@Matrix.one _ _ (Classical.decEq (ι n)) _ _)))
  congr 1; funext n; congr!

@[simp] theorem block_one_self [Zero R] [One R] [∀ n, DecidableEq (ι n)] (n : ℕ) :
    (1 : BlockBanded ι R).block n n = 1 := by rw [← blockDiag_one, block_blockDiag_self]

/-- Off-diagonal blocks of `1 : BlockBanded ι R` vanish. -/
theorem block_one_of_ne [Zero R] [One R] {n m : ℕ} (h : n ≠ m) :
    (1 : BlockBanded ι R).block n m = 0 := by
  classical rw [← blockDiag_one]; exact block_blockDiag_of_ne _ h

@[simp] theorem one_apply_self [Zero R] [One R] (u : Sigma ι) : (1 : BlockBanded ι R) u u = 1 := by
  classical rcases u with ⟨n, i⟩; rw [← block_apply, block_one_self, Matrix.one_apply_eq]

/-- Off-diagonal scalar entries of `1 : BlockBanded ι R` vanish. -/
theorem one_apply_of_ne [Zero R] [One R] {u v : Sigma ι} (h : u ≠ v) :
    (1 : BlockBanded ι R) u v = 0 := by
  classical
  rcases u with ⟨n, i⟩; rcases v with ⟨m, j⟩; rw [← block_apply]
  rcases eq_or_ne n m with rfl | hnm
  · rw [block_one_self, Matrix.one_apply_ne fun hij ↦ h (congrArg (Sigma.mk n) hij)]
  · rw [block_one_of_ne hnm, Matrix.zero_apply]

/-- The identity block-banded matrix has bandwidth at most `0`. -/
theorem isBandwidthLe_one_zero [Zero R] [One R] : (1 : BlockBanded ι R).IsBandwidthLe 0 := by
  classical rw [← blockDiag_one]; exact isBandwidthLe_blockDiag_zero _

@[simp] theorem transpose_one [Zero R] [One R] : (1 : BlockBanded ι R).transpose = 1 := by
  classical rw [← blockDiag_one, transpose_blockDiag]; simp [Matrix.transpose_one]
end ZeroOne

section Additive
variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {S R : Type*}

/-- Entrywise addition of block-banded infinite matrices. -/
instance instAdd [AddZeroClass R] : Add (BlockBanded ι R) where
  add M N := ⟨fun u v ↦ M u v + N u v,
    let ⟨b₁, hb₁⟩ := M.exists_bandwidth; let ⟨b₂, hb₂⟩ := N.exists_bandwidth
    ⟨max b₁ b₂, fun u v h ↦ by
      rw [hb₁ u v (lt_of_le_of_lt (le_max_left _ _) h),
        hb₂ u v (lt_of_le_of_lt (le_max_right _ _) h), add_zero]⟩⟩
@[simp, grind =] theorem add_apply [AddZeroClass R] (M N : BlockBanded ι R) (u v : Sigma ι) :
    (M + N) u v = M u v + N u v := rfl
@[simp, grind =] theorem block_add [AddZeroClass R] (M N : BlockBanded ι R) (n m : ℕ) :
    (M + N).block n m = M.block n m + N.block n m := rfl
@[simp] theorem transpose_add [AddZeroClass R] (M N : BlockBanded ι R) :
    (M + N).transpose = M.transpose + N.transpose := rfl

/-- Addition preserves a common block bandwidth bound. -/
theorem IsBandwidthLe.add [AddZeroClass R] {M N : BlockBanded ι R} {b : ℕ}
    (hM : M.IsBandwidthLe b) (hN : N.IsBandwidthLe b) : (M + N).IsBandwidthLe b :=
  fun n m h ↦ Matrix.ext fun _ _ ↦ by
    rw [block_add, Matrix.add_apply, hM n m h, hN n m h, Matrix.zero_apply, add_zero]

@[simp] theorem blockDiag_add [AddZeroClass R] (D₁ D₂ : (n : ℕ) → Matrix (ι n) (ι n) R) :
    blockDiag (fun n ↦ D₁ n + D₂ n) = blockDiag D₁ + blockDiag D₂ :=
  ext_block fun n m ↦ by
    rcases eq_or_ne n m with rfl | h
    · simp
    · rw [block_blockDiag_of_ne _ h, block_add, block_blockDiag_of_ne _ h,
        block_blockDiag_of_ne _ h, add_zero]

/-- Entrywise negation of block-banded infinite matrices. -/
instance instNeg [NegZeroClass R] : Neg (BlockBanded ι R) where
  neg M := ⟨fun u v ↦ -M u v,
    let ⟨b, hb⟩ := M.exists_bandwidth; ⟨b, fun u v h ↦ by rw [hb u v h, neg_zero]⟩⟩
@[simp, grind =] theorem neg_apply [NegZeroClass R] (M : BlockBanded ι R) (u v : Sigma ι) :
    (-M) u v = -M u v := rfl
@[simp, grind =] theorem block_neg [NegZeroClass R] (M : BlockBanded ι R) (n m : ℕ) :
    (-M).block n m = -M.block n m := rfl
@[simp] theorem transpose_neg [NegZeroClass R] (M : BlockBanded ι R) :
    (-M).transpose = -M.transpose := rfl

/-- Negation preserves any block bandwidth bound. -/
theorem IsBandwidthLe.neg [NegZeroClass R] {M : BlockBanded ι R} {b : ℕ}
    (hM : M.IsBandwidthLe b) : (-M).IsBandwidthLe b :=
  fun n m h ↦ Matrix.ext fun _ _ ↦ by
    rw [block_neg, Matrix.neg_apply, hM n m h, Matrix.zero_apply, neg_zero]

@[simp] theorem blockDiag_neg [NegZeroClass R] (D : (n : ℕ) → Matrix (ι n) (ι n) R) :
    blockDiag (fun n ↦ -D n) = -blockDiag D :=
  ext_block fun n m ↦ Matrix.ext fun _ _ ↦ by
    rcases eq_or_ne n m with rfl | h
    · rw [block_blockDiag_self, block_neg, block_blockDiag_self, Matrix.neg_apply]
    · rw [block_blockDiag_of_ne _ h, block_neg, block_blockDiag_of_ne _ h,
        Matrix.neg_apply, Matrix.zero_apply, neg_zero]

/-- Entrywise subtraction of block-banded infinite matrices. -/
instance instSub [SubNegZeroMonoid R] : Sub (BlockBanded ι R) where
  sub M N := ⟨fun u v ↦ M u v - N u v,
    let ⟨b₁, hb₁⟩ := M.exists_bandwidth; let ⟨b₂, hb₂⟩ := N.exists_bandwidth
    ⟨max b₁ b₂, fun u v h ↦ by
      rw [hb₁ u v (lt_of_le_of_lt (le_max_left _ _) h),
        hb₂ u v (lt_of_le_of_lt (le_max_right _ _) h), sub_zero]⟩⟩
@[simp, grind =] theorem sub_apply [SubNegZeroMonoid R] (M N : BlockBanded ι R) (u v : Sigma ι) :
    (M - N) u v = M u v - N u v := rfl
@[simp, grind =] theorem block_sub [SubNegZeroMonoid R] (M N : BlockBanded ι R) (n m : ℕ) :
    (M - N).block n m = M.block n m - N.block n m := rfl
@[simp] theorem transpose_sub [SubNegZeroMonoid R] (M N : BlockBanded ι R) :
    (M - N).transpose = M.transpose - N.transpose := rfl

/-- Subtraction preserves a common block bandwidth bound. -/
theorem IsBandwidthLe.sub [SubNegZeroMonoid R] {M N : BlockBanded ι R} {b : ℕ}
    (hM : M.IsBandwidthLe b) (hN : N.IsBandwidthLe b) : (M - N).IsBandwidthLe b :=
  fun n m h ↦ Matrix.ext fun _ _ ↦ by
    rw [block_sub, Matrix.sub_apply, hM n m h, hN n m h, Matrix.zero_apply, sub_zero]

@[simp] theorem blockDiag_sub [SubNegZeroMonoid R] (D₁ D₂ : (n : ℕ) → Matrix (ι n) (ι n) R) :
    blockDiag (fun n ↦ D₁ n - D₂ n) = blockDiag D₁ - blockDiag D₂ :=
  ext_block fun n m ↦ Matrix.ext fun _ _ ↦ by
    rcases eq_or_ne n m with rfl | h
    · rw [block_blockDiag_self, block_sub, block_blockDiag_self, block_blockDiag_self]
    · rw [block_blockDiag_of_ne _ h, block_sub, block_blockDiag_of_ne _ h,
        block_blockDiag_of_ne _ h, Matrix.sub_apply, Matrix.zero_apply, sub_zero]

/-- Entrywise scalar multiplication on block-banded infinite matrices. -/
instance instSMul [Zero R] [SMulZeroClass S R] : SMul S (BlockBanded ι R) where
  smul c M := ⟨fun u v ↦ c • M u v,
    let ⟨b, hb⟩ := M.exists_bandwidth; ⟨b, fun u v h ↦ by rw [hb u v h, smul_zero]⟩⟩
@[simp, grind =] theorem smul_apply [Zero R] [SMulZeroClass S R] (c : S) (M : BlockBanded ι R)
    (u v : Sigma ι) : (c • M) u v = c • M u v := rfl
@[simp, grind =] theorem block_smul [Zero R] [SMulZeroClass S R] (c : S) (M : BlockBanded ι R)
    (n m : ℕ) : (c • M).block n m = c • M.block n m := rfl
@[simp] theorem transpose_smul [Zero R] [SMulZeroClass S R] (c : S) (M : BlockBanded ι R) :
    (c • M).transpose = c • M.transpose := rfl

/-- Scalar multiplication preserves any block bandwidth bound. -/
theorem IsBandwidthLe.smul [Zero R] [SMulZeroClass S R] {M : BlockBanded ι R} {b : ℕ}
    (hM : M.IsBandwidthLe b) (c : S) : (c • M).IsBandwidthLe b :=
  fun n m h ↦ Matrix.ext fun _ _ ↦ by
    rw [block_smul, Matrix.smul_apply, hM n m h, Matrix.zero_apply, smul_zero]

@[simp] theorem blockDiag_smul [Zero R] [SMulZeroClass S R] (c : S)
    (D : (n : ℕ) → Matrix (ι n) (ι n) R) :
    blockDiag (fun n ↦ c • D n) = c • blockDiag D :=
  ext_block fun n m ↦ Matrix.ext fun _ _ ↦ by
    rcases eq_or_ne n m with rfl | h
    · rw [block_blockDiag_self, block_smul, block_blockDiag_self]
    · rw [block_blockDiag_of_ne _ h, block_smul, block_blockDiag_of_ne _ h,
        Matrix.smul_apply, Matrix.zero_apply, smul_zero]

/-- Additive commutative monoid structure on `BlockBanded ι R`. -/
instance instAddCommMonoid [AddCommMonoid R] : AddCommMonoid (BlockBanded ι R) where
  add_assoc _ _ _ := ext fun _ _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ _ ↦ zero_add _
  add_zero _ := ext fun _ _ ↦ add_zero _
  add_comm _ _ := ext fun _ _ ↦ add_comm _ _
  nsmul n M := n • M
  nsmul_zero _ := ext fun _ _ ↦ zero_nsmul _
  nsmul_succ _ _ := ext fun _ _ ↦ succ_nsmul _ _

/-- Additive commutative group structure on `BlockBanded ι R`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (BlockBanded ι R) where
  neg_add_cancel _ := ext fun _ _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := ext fun _ _ ↦ sub_eq_add_neg _ _
  zsmul z M := z • M
  zsmul_zero' _ := ext fun _ _ ↦ zero_zsmul _
  zsmul_succ' _ _ := ext fun _ _ ↦ SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := ext fun _ _ ↦ SubNegMonoid.zsmul_neg' _ _

/-- Module structure on `BlockBanded ι R` over any semiring acting linearly on `R`. -/
instance instModule [Semiring S] [AddCommMonoid R] [Module S R] : Module S (BlockBanded ι R) where
  one_smul _ := ext fun _ _ ↦ one_smul S _
  mul_smul _ _ _ := ext fun _ _ ↦ mul_smul _ _ _
  smul_zero _ := ext fun _ _ ↦ smul_zero _
  smul_add _ _ _ := ext fun _ _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext fun _ _ ↦ add_smul _ _ _
  zero_smul _ := ext fun _ _ ↦ zero_smul S _
end Additive

section MulRingAlgebra
variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {S R : Type*}

private theorem finsum_sigma_eq_sum_range {M₀ : Type*} [AddCommMonoid M₀] {b n K : ℕ}
    (f : Sigma ι → M₀) (hf : ∀ k (j : ι k), b < Int.natAbs ((n : ℤ) - (k : ℤ)) → f ⟨k, j⟩ = 0)
    (hK : n + b < K) : (∑ᶠ w : Sigma ι, f w) = ∑ k ∈ Finset.range K, ∑ j : ι k, f ⟨k, j⟩ := by
  let s : Finset (Sigma ι) := (Finset.range K).sigma fun _ ↦ Finset.univ
  have hsub : Function.support f ⊆ ↑s := fun ⟨k, j⟩ hw ↦ by
    have hle : Int.natAbs ((n : ℤ) - (k : ℤ)) ≤ b := by
      by_contra hlt; exact Function.mem_support.mp hw (hf k j (Nat.lt_of_not_le hlt))
    simp only [s, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_range,
      Finset.mem_univ, and_true]; omega
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_sigma]

/-- Every row of a block-banded matrix has finite support in `Sigma ι`. -/
theorem finite_support_row [Zero R] (M : BlockBanded ι R) (u : Sigma ι) :
    {w : Sigma ι | M u w ≠ 0}.Finite := by
  obtain ⟨b, hb⟩ := M.exists_isBandwidthLe
  let s : Finset (Sigma ι) := (Finset.range (u.1 + b + 1)).sigma fun _ ↦ Finset.univ
  refine s.finite_toSet.subset fun w hw ↦ ?_
  have hle : Int.natAbs ((u.1 : ℤ) - (w.1 : ℤ)) ≤ b := by
    by_contra hlt; exact hw (apply_eq_zero_of_isBandwidthLe hb (Nat.lt_of_not_le hlt))
  simp only [s, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_range,
    Finset.mem_univ, and_true]; omega

/-- Every column of a block-banded matrix has finite support in `Sigma ι`. -/
theorem finite_support_col [Zero R] (M : BlockBanded ι R) (v : Sigma ι) :
    {w : Sigma ι | M w v ≠ 0}.Finite := M.transpose.finite_support_row v

/-- For any `M, N` and `u, v : Sigma ι`, `{w : Sigma ι | M u w * N w v ≠ 0}` is finite. -/
theorem finite_mul_support [MulZeroClass R] (M N : BlockBanded ι R) (u v : Sigma ι) :
    {w : Sigma ι | M u w * N w v ≠ 0}.Finite :=
  (M.finite_support_row u).subset fun _ hw ↦ left_ne_zero_of_mul hw

/-- Infinite matrix multiplication on `BlockBanded ι R` via finite-support summation. -/
noncomputable instance instMul [NonUnitalNonAssocSemiring R] : Mul (BlockBanded ι R) where
  mul M N := ⟨fun u v ↦ ∑ᶠ w : Sigma ι, M u w * N w v, by
    obtain ⟨b₁, hb₁⟩ := M.exists_bandwidth; obtain ⟨b₂, hb₂⟩ := N.exists_bandwidth
    refine ⟨b₁ + b₂, fun u v _ ↦ ?_⟩
    have hzero : ∀ w : Sigma ι, M u w * N w v = 0 := fun w ↦ by
      by_cases h₁ : b₁ < Int.natAbs ((u.1 : ℤ) - (w.1 : ℤ))
      · rw [hb₁ u w h₁, zero_mul]
      · rw [hb₂ w v (by omega), mul_zero]
    simp [hzero]⟩

/-- Entrywise expansion of `(M * N) u v` as a finite-support sum over `Sigma ι`. -/
theorem mul_apply [NonUnitalNonAssocSemiring R] (M N : BlockBanded ι R) (u v : Sigma ι) :
    (M * N) u v = ∑ᶠ w : Sigma ι, M u w * N w v := rfl

private theorem block_mul_eq_sum_range_of_le_left [NonUnitalNonAssocSemiring R]
    {M : BlockBanded ι R} (N : BlockBanded ι R) {b n m K : ℕ} (hM : M.IsBandwidthLe b)
    (hK : n + b < K) : (M * N).block n m = ∑ k ∈ Finset.range K, M.block n k * N.block k m := by
  ext i j
  rw [block_apply, mul_apply, Matrix.sum_apply, finsum_sigma_eq_sum_range (b := b) (n := n) _
    (fun k r h ↦ by rw [apply_eq_zero_of_isBandwidthLe hM h, zero_mul]) hK]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.mul_apply]

/-- Left-bandwidth finite block-sum formula for `(M * N).block n m`. -/
theorem block_mul_of_left [NonUnitalNonAssocSemiring R] {M : BlockBanded ι R}
    (N : BlockBanded ι R) {b : ℕ} (hM : M.IsBandwidthLe b) (n m : ℕ) :
    (M * N).block n m = ∑ k ∈ Finset.range (n + b + 1), M.block n k * N.block k m :=
  block_mul_eq_sum_range_of_le_left N hM (Nat.lt_succ_self _)

/-- Right-bandwidth finite block-sum formula for `(M * N).block n m`. -/
theorem block_mul_of_right [NonUnitalNonAssocSemiring R] (M : BlockBanded ι R)
    {N : BlockBanded ι R} {b : ℕ} (hN : N.IsBandwidthLe b) (n m : ℕ) :
    (M * N).block n m = ∑ k ∈ Finset.range (m + b + 1), M.block n k * N.block k m := by
  ext i j
  rw [block_apply, mul_apply, Matrix.sum_apply, finsum_sigma_eq_sum_range (b := b) (n := m) _
    (fun k r _ ↦ by
      have hkm : b < Int.natAbs ((k : ℤ) - (m : ℤ)) := by omega
      rw [apply_eq_zero_of_isBandwidthLe hN (u := ⟨k, r⟩) (v := ⟨m, j⟩) hkm, mul_zero])
    (Nat.lt_succ_self _)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.mul_apply]

/-- Bandwidth subadditivity under multiplication of block-banded matrices. -/
theorem IsBandwidthLe.mul [NonUnitalNonAssocSemiring R] {M N : BlockBanded ι R} {b₁ b₂ : ℕ}
    (hM : M.IsBandwidthLe b₁) (hN : N.IsBandwidthLe b₂) : (M * N).IsBandwidthLe (b₁ + b₂) := by
  intro n m _; rw [block_mul_of_left N hM]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases h₁ : b₁ < Int.natAbs ((n : ℤ) - (k : ℤ))
  · rw [hM n k h₁, Matrix.zero_mul]
  · rw [hN k m (by omega), Matrix.mul_zero]

@[simp] theorem blockDiag_mul_blockDiag [NonUnitalNonAssocSemiring R]
    (D₁ D₂ : (n : ℕ) → Matrix (ι n) (ι n) R) :
    blockDiag D₁ * blockDiag D₂ = blockDiag (fun n ↦ D₁ n * D₂ n) :=
  ext_block fun n m ↦ by
    rw [block_mul_of_left _ (isBandwidthLe_blockDiag_zero D₁), Finset.sum_eq_single n]
    · rcases eq_or_ne n m with rfl | hnm
      · simp
      · rw [block_blockDiag_self, block_blockDiag_of_ne _ hnm, block_blockDiag_of_ne _ hnm,
          Matrix.mul_zero]
    · intro k _ hkn; rw [block_blockDiag_of_ne D₁ hkn.symm, Matrix.zero_mul]
    · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn

/-- Non-unital associative semiring structure on `BlockBanded ι R`. -/
noncomputable instance instNonUnitalSemiring [NonUnitalSemiring R] :
    NonUnitalSemiring (BlockBanded ι R) where
  zero_mul N := ext_block fun n m ↦ by rw [block_mul_of_left N (isBandwidthLe_zero 0)]; simp
  mul_zero M := let ⟨_, hb⟩ := M.exists_isBandwidthLe
    ext_block fun n m ↦ by rw [block_mul_of_left 0 hb]; simp
  left_distrib L M N := let ⟨_, hbL⟩ := L.exists_isBandwidthLe
    ext_block fun n m ↦ by
      rw [block_mul_of_left _ hbL, block_add, block_mul_of_left _ hbL, block_mul_of_left _ hbL,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [block_add, Matrix.mul_add]
  right_distrib L M N := by
    obtain ⟨bL, hbL⟩ := L.exists_isBandwidthLe; obtain ⟨bM, hbM⟩ := M.exists_isBandwidthLe
    have hbL' : L.IsBandwidthLe (max bL bM) := hbL.mono (le_max_left _ _)
    have hbM' : M.IsBandwidthLe (max bL bM) := hbM.mono (le_max_right _ _)
    refine ext_block fun n m ↦ ?_
    rw [block_mul_of_left _ (hbL'.add hbM'), block_add, block_mul_of_left _ hbL',
      block_mul_of_left _ hbM', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [block_add, Matrix.add_mul]
  mul_assoc L M N := by
    obtain ⟨bL, hbL⟩ := L.exists_isBandwidthLe; obtain ⟨bM, hbM⟩ := M.exists_isBandwidthLe
    refine ext_block fun n m ↦ ?_
    let K₁ := n + bL + 1; let K₂ := n + (bL + bM) + 1
    rw [block_mul_eq_sum_range_of_le_left N (hbL.mul hbM) (K := K₂) (by omega),
      block_mul_eq_sum_range_of_le_left (M * N) hbL (K := K₁) (by omega)]
    have hLHS : ∑ j ∈ Finset.range K₂, (L * M).block n j * N.block j m =
        ∑ j ∈ Finset.range K₂, ∑ k ∈ Finset.range K₁, L.block n k * M.block k j * N.block j m :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [block_mul_eq_sum_range_of_le_left M hbL (K := K₁) (by omega)]
        refine Matrix.ext fun _ _ ↦ ?_
        simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_mul]; exact Finset.sum_comm
    have hRHS : ∑ k ∈ Finset.range K₁, L.block n k * (M * N).block k m =
        ∑ k ∈ Finset.range K₁, ∑ j ∈ Finset.range K₂, L.block n k * (M.block k j * N.block j m) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hk_lt : k < K₁ := Finset.mem_range.mp hk
        rw [block_mul_eq_sum_range_of_le_left N hbM (K := K₂) (by omega)]
        refine Matrix.ext fun _ _ ↦ ?_
        simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.mul_sum]; exact Finset.sum_comm
    rw [hLHS, hRHS, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Matrix.mul_assoc _ _ _

/-- Natural number cast on `BlockBanded ι R` via scalar diagonal blocks. -/
noncomputable instance instNatCast [AddMonoidWithOne R] : NatCast (BlockBanded ι R) where
  natCast k := by classical exact blockDiag fun _ ↦ (k : Matrix _ _ R)
/-- Integer cast on `BlockBanded ι R` via scalar diagonal blocks. -/
noncomputable instance instIntCast [AddGroupWithOne R] : IntCast (BlockBanded ι R) where
  intCast z := by classical exact blockDiag fun _ ↦ (z : Matrix _ _ R)
/-- Associative unital semiring structure on `BlockBanded ι R`. -/
noncomputable instance instSemiring [Semiring R] : Semiring (BlockBanded ι R) where
  one_mul M := ext_block fun n m ↦ by
    classical
    rw [block_mul_of_left M isBandwidthLe_one_zero, Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; rw [block_one_of_ne hkn.symm, Matrix.zero_mul]
    · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
  mul_one M := ext_block fun n m ↦ by
    classical
    rw [block_mul_of_right M isBandwidthLe_one_zero, Finset.sum_eq_single m]
    · simp
    · intro k _ hkm; rw [block_one_of_ne hkm, Matrix.mul_zero]
    · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
  natCast_zero := by
    classical
    change blockDiag (fun n ↦ ((0 : ℕ) : Matrix (ι n) (ι n) R)) = 0
    simp_rw [Nat.cast_zero]; exact blockDiag_zero
  natCast_succ k := by
    classical
    change blockDiag (fun n ↦ ((k + 1 : ℕ) : Matrix (ι n) (ι n) R)) =
      blockDiag (fun n ↦ (k : Matrix (ι n) (ι n) R)) + 1
    simp_rw [Nat.cast_succ, blockDiag_add, blockDiag_one]
  npow n M := npowRec n M
/-- Associative unital ring structure on `BlockBanded ι R`. -/
noncomputable instance instRing [Ring R] : Ring (BlockBanded ι R) where
  intCast_ofNat k := by
    classical
    change blockDiag (fun n ↦ ((k : ℤ) : Matrix (ι n) (ι n) R)) =
      blockDiag (fun n ↦ (k : Matrix (ι n) (ι n) R)); simp
  intCast_negSucc k := by
    classical
    change blockDiag (fun n ↦ (Int.negSucc k : Matrix (ι n) (ι n) R)) =
      -blockDiag (fun n ↦ ((k + 1 : ℕ) : Matrix (ι n) (ι n) R))
    simp_rw [Int.cast_negSucc, blockDiag_neg]
/-- Powers `M ^ h` of a bandwidth-`b` block-banded matrix have bandwidth at most `h * b`. -/
theorem IsBandwidthLe.pow [Semiring R] {M : BlockBanded ι R} {b : ℕ}
    (hM : M.IsBandwidthLe b) (h : ℕ) : (M ^ h).IsBandwidthLe (h * b) := by
  induction h with
  | zero => rw [pow_zero, Nat.zero_mul]; exact isBandwidthLe_one_zero
  | succ h ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hM
@[simp] theorem blockDiag_pow [Semiring R] [∀ n, DecidableEq (ι n)]
    (D : (n : ℕ) → Matrix (ι n) (ι n) R) (h : ℕ) :
    blockDiag D ^ h = blockDiag (fun n ↦ D n ^ h) := by
  induction h with
  | zero => simp [pow_zero]
  | succ h ih => simp [pow_succ, ih]
/-- Left scalar-multiplication compatibility `(c • M) * N = c • (M * N)` on `BlockBanded ι R`. -/
theorem smul_mul_assoc_blockBanded [CommSemiring S] [Semiring R] [Algebra S R]
    (c : S) (M N : BlockBanded ι R) : (c • M) * N = c • (M * N) :=
  let ⟨_, hb⟩ := M.exists_isBandwidthLe
  ext_block fun n m ↦ by
    rw [block_mul_of_left N (hb.smul c), block_smul, block_mul_of_left N hb, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [block_smul, Matrix.smul_mul]
/-- Right scalar-multiplication compatibility `M * (c • N) = c • (M * N)` on `BlockBanded ι R`. -/
theorem mul_smul_comm_blockBanded [CommSemiring S] [Semiring R] [Algebra S R]
    (c : S) (M N : BlockBanded ι R) : M * (c • N) = c • (M * N) :=
  let ⟨_, hb⟩ := M.exists_isBandwidthLe
  ext_block fun n m ↦ by
    rw [block_mul_of_left _ hb, block_smul, block_mul_of_left _ hb, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [block_smul, Matrix.mul_smul]
/-- Unital `S`-algebra structure on `BlockBanded ι R` whenever `R` is an `S`-algebra. -/
noncomputable instance instAlgebra [CommSemiring S] [Semiring R] [Algebra S R] :
    Algebra S (BlockBanded ι R) :=
  Algebra.ofModule smul_mul_assoc_blockBanded mul_smul_comm_blockBanded
@[simp] theorem transpose_mul [CommSemiring R] (M N : BlockBanded ι R) :
    (M * N).transpose = N.transpose * M.transpose :=
  let ⟨_, hb⟩ := M.exists_isBandwidthLe
  ext_block fun n m ↦ by
    rw [block_transpose, block_mul_of_left N hb, Matrix.transpose_sum,
      block_mul_of_right _ hb.transpose]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Matrix.transpose_mul, block_transpose, block_transpose]
end MulRingAlgebra

section BlockAction
variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)]

section ModuleAction
variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- Formal left action of `M : BlockBanded ι R` on `v : (n : ℕ) → Matrix (ι n) (Fin 1) V`. -/
noncomputable def mulColSeq (M : BlockBanded ι R) (v : (n : ℕ) → Matrix (ι n) (Fin 1) V) :
    (n : ℕ) → Matrix (ι n) (Fin 1) V :=
  fun n ↦ Matrix.of fun i o ↦ ∑ᶠ w : Sigma ι, M ⟨n, i⟩ w • v w.1 w.2 o
/-- Definitional expansion of `Matrix.BlockBanded.mulColSeq`. -/
theorem mulColSeq_def (M : BlockBanded ι R) (v : (n : ℕ) → Matrix (ι n) (Fin 1) V) (n : ℕ) :
    M.mulColSeq v n = Matrix.of fun i o ↦ ∑ᶠ w : Sigma ι, M ⟨n, i⟩ w • v w.1 w.2 o := rfl

private theorem mulColSeq_apply_eq_sum_range_of_le
    {M : BlockBanded ι R} (v : (n : ℕ) → Matrix (ι n) (Fin 1) V) {b n K : ℕ}
    (hM : M.IsBandwidthLe b) (hK : n + b < K) (i : ι n) (o : Fin 1) :
    M.mulColSeq v n i o = ∑ k ∈ Finset.range K, ∑ j : ι k, M.block n k i j • v k j o := by
  rw [mulColSeq_def, Matrix.of_apply, finsum_sigma_eq_sum_range (b := b) (n := n) _
    (fun k j h ↦ by rw [apply_eq_zero_of_isBandwidthLe hM h, zero_smul]) hK]; rfl

/-- Entrywise finite-sum expansion of `(M.mulColSeq v n) i 0` for a bandwidth-`b` matrix `M`. -/
theorem mulColSeq_eq_sum_of_isBandwidthLe {M : BlockBanded ι R} {b : ℕ} (hM : M.IsBandwidthLe b)
    (v : (n : ℕ) → Matrix (ι n) (Fin 1) V) (n : ℕ) (i : ι n) :
    M.mulColSeq v n i 0 =
      ∑ k ∈ Finset.range (n + b + 1), ∑ j : ι k, M.block n k i j • v k j 0 :=
  mulColSeq_apply_eq_sum_range_of_le v hM (Nat.lt_succ_self _) i 0

private theorem finite_smul_support (M : BlockBanded ι R)
    (v : (n : ℕ) → Matrix (ι n) (Fin 1) V) (n : ℕ) (i : ι n) (o : Fin 1) :
    (Function.support fun w : Sigma ι ↦ M ⟨n, i⟩ w • v w.1 w.2 o).Finite :=
  (M.finite_support_row ⟨n, i⟩).subset fun _ hw h0 ↦ hw (by simp [h0])

@[simp] theorem mulColSeq_zero (v : (n : ℕ) → Matrix (ι n) (Fin 1) V) :
    (0 : BlockBanded ι R).mulColSeq v = 0 :=
  funext fun _ ↦ Matrix.ext fun _ _ ↦ by simp [mulColSeq_def]
@[simp] theorem mulColSeq_zero_right (M : BlockBanded ι R) :
    M.mulColSeq (0 : (n : ℕ) → Matrix (ι n) (Fin 1) V) = 0 :=
  funext fun _ ↦ Matrix.ext fun _ _ ↦ by simp [mulColSeq_def]
@[simp] theorem mulColSeq_one (v : (n : ℕ) → Matrix (ι n) (Fin 1) V) :
    (1 : BlockBanded ι R).mulColSeq v = v := by
  classical
  funext n; refine Matrix.ext fun i o ↦ ?_
  rw [mulColSeq_apply_eq_sum_range_of_le v isBandwidthLe_one_zero (Nat.lt_succ_self _) i o,
    Finset.sum_eq_single n]
  · rw [block_one_self]; simp [Matrix.one_apply]
  · intro k _ hkn; rw [block_one_of_ne hkn.symm]; simp
  · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn

/-- Additivity of `mulColSeq` in the block-banded matrix argument. -/
theorem mulColSeq_add (M N : BlockBanded ι R) (v : (n : ℕ) → Matrix (ι n) (Fin 1) V) :
    (M + N).mulColSeq v = M.mulColSeq v + N.mulColSeq v :=
  funext fun n ↦ Matrix.ext fun i o ↦ by
    simp only [mulColSeq_def, Matrix.of_apply, add_apply, add_smul, Pi.add_apply, Matrix.add_apply]
    exact finsum_add_distrib (finite_smul_support M v n i o) (finite_smul_support N v n i o)
/-- Additivity of `mulColSeq` in the column-vector sequence argument. -/
theorem mulColSeq_add_right (M : BlockBanded ι R) (v w : (n : ℕ) → Matrix (ι n) (Fin 1) V) :
    M.mulColSeq (v + w) = M.mulColSeq v + M.mulColSeq w :=
  funext fun n ↦ Matrix.ext fun i o ↦ by
    simp only [mulColSeq_def, Matrix.of_apply, Pi.add_apply, Matrix.add_apply, smul_add]
    exact finsum_add_distrib (finite_smul_support M v n i o) (finite_smul_support M w n i o)

/-- Associativity `(M * N).mulColSeq v = M.mulColSeq (N.mulColSeq v)`. -/
theorem mulColSeq_mul (M N : BlockBanded ι R) (v : (n : ℕ) → Matrix (ι n) (Fin 1) V) :
    (M * N).mulColSeq v = M.mulColSeq (N.mulColSeq v) := by
  obtain ⟨bM, hbM⟩ := M.exists_isBandwidthLe; obtain ⟨bN, hbN⟩ := N.exists_isBandwidthLe
  funext n; refine Matrix.ext fun i o ↦ ?_
  let K₁ := n + bM + 1; let K₂ := n + (bM + bN) + 1
  rw [mulColSeq_apply_eq_sum_range_of_le v (hbM.mul hbN) (K := K₂) (by omega) i o,
    mulColSeq_apply_eq_sum_range_of_le (N.mulColSeq v) hbM (K := K₁) (by omega) i o]
  have hLHS : ∑ l ∈ Finset.range K₂, ∑ s : ι l, (M * N).block n l i s • v l s o =
      ∑ l ∈ Finset.range K₂, ∑ k ∈ Finset.range K₁, ∑ r : ι k, ∑ s : ι l,
        (M.block n k i r * N.block k l r s) • v l s o :=
    Finset.sum_congr rfl fun l _ ↦ by
      have hblk := block_mul_eq_sum_range_of_le_left N hbM (n := n) (m := l) (K := K₁) (by omega)
      have hsum : ∑ s : ι l, (M * N).block n l i s • v l s o =
          ∑ s : ι l, ∑ k ∈ Finset.range K₁, ∑ r : ι k,
            (M.block n k i r * N.block k l r s) • v l s o :=
        Finset.sum_congr rfl fun s _ ↦ by
          have hs := congr_arg (fun B ↦ B i s) hblk
          simp only [Matrix.sum_apply, Matrix.mul_apply] at hs
          rw [hs, Finset.sum_smul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_smul
      rw [hsum, Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hRHS : ∑ k ∈ Finset.range K₁, ∑ r : ι k, M.block n k i r • N.mulColSeq v k r o =
      ∑ k ∈ Finset.range K₁, ∑ l ∈ Finset.range K₂, ∑ r : ι k, ∑ s : ι l,
        M.block n k i r • (N.block k l r s • v l s o) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk_lt : k < K₁ := Finset.mem_range.mp hk
      have hsum : ∑ r : ι k, M.block n k i r • N.mulColSeq v k r o =
          ∑ r : ι k, ∑ l ∈ Finset.range K₂, ∑ s : ι l,
            M.block n k i r • (N.block k l r s • v l s o) :=
        Finset.sum_congr rfl fun r _ ↦ by
          rw [mulColSeq_apply_eq_sum_range_of_le v hbN (K := K₂) (by omega) r o, Finset.smul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.smul_sum
      rw [hsum, Finset.sum_comm]
  rw [hLHS, hRHS, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_smul _ _ _

@[simp] theorem mulColSeq_subdiag_zero (C : (n : ℕ) → Matrix (ι (n + 1)) (ι n) R)
    (v : (n : ℕ) → Matrix (ι n) (Fin 1) V) : (subdiag C).mulColSeq v 0 = 0 :=
  Matrix.ext fun i o ↦ by
    rw [mulColSeq_apply_eq_sum_range_of_le v (isBandwidthLe_subdiag_one C) (Nat.lt_succ_self _) i o]
    exact Finset.sum_eq_zero fun _ _ ↦ by rw [block_subdiag_zero_left]; simp
end ModuleAction

section RingAction
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
/-- Negation compatibility of `mulColSeq` in the matrix argument. -/
theorem mulColSeq_neg (M : BlockBanded ι R) (v : (n : ℕ) → Matrix (ι n) (Fin 1) V) :
    (-M).mulColSeq v = -M.mulColSeq v :=
  funext fun _ ↦ Matrix.ext fun _ _ ↦ by simp [mulColSeq_def, neg_smul, finsum_neg_distrib]
/-- Subtraction compatibility of `mulColSeq` in the matrix argument. -/
theorem mulColSeq_sub (M N : BlockBanded ι R) (v : (n : ℕ) → Matrix (ι n) (Fin 1) V) :
    (M - N).mulColSeq v = M.mulColSeq v - N.mulColSeq v := by
  rw [sub_eq_add_neg, mulColSeq_add, mulColSeq_neg, ← sub_eq_add_neg]
/-- Subtraction compatibility of `mulColSeq` in the column-vector sequence argument. -/
theorem mulColSeq_sub_right (M : BlockBanded ι R) (v w : (n : ℕ) → Matrix (ι n) (Fin 1) V) :
    M.mulColSeq (v - w) = M.mulColSeq v - M.mulColSeq w := by
  have hneg : M.mulColSeq (-w) = -M.mulColSeq w :=
    funext fun _ ↦ Matrix.ext fun _ _ ↦ by simp [mulColSeq_def, smul_neg, finsum_neg_distrib]
  rw [sub_eq_add_neg, mulColSeq_add_right, hneg, ← sub_eq_add_neg]
end RingAction

section AlgebraAction
/-- Block-matrix finite-sum formula for `M.mulColSeq v n` when `v` has entries in `R`. -/
theorem mulColSeq_eq_sum_mul_of_isBandwidthLe {R : Type*} [Semiring R]
    {M : BlockBanded ι R} {b : ℕ} (hM : M.IsBandwidthLe b)
    (v : (n : ℕ) → Matrix (ι n) (Fin 1) R) (n : ℕ) :
    M.mulColSeq v n = ∑ k ∈ Finset.range (n + b + 1), M.block n k * v k :=
  Matrix.ext fun i o ↦ by
    rw [mulColSeq_apply_eq_sum_range_of_le v hM (Nat.lt_succ_self _) i o, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.mul_apply]

variable {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
/-- Block-matrix finite-sum formula for `M.mulColSeq v n` over an `R`-algebra `S`. -/
theorem mulColSeq_eq_sum_map_mul_of_isBandwidthLe {M : BlockBanded ι R} {b : ℕ}
    (hM : M.IsBandwidthLe b) (v : (n : ℕ) → Matrix (ι n) (Fin 1) S) (n : ℕ) :
    M.mulColSeq v n = ∑ k ∈ Finset.range (n + b + 1), (M.block n k).map (algebraMap R S) * v k :=
  Matrix.ext fun i o ↦ by
    rw [mulColSeq_apply_eq_sum_range_of_le v hM (Nat.lt_succ_self _) i o, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.mul_apply, Algebra.smul_def]
@[simp] theorem mulColSeq_blockDiag (D : (n : ℕ) → Matrix (ι n) (ι n) R)
    (v : (n : ℕ) → Matrix (ι n) (Fin 1) S) (n : ℕ) :
    (blockDiag D).mulColSeq v n = (D n).map (algebraMap R S) * v n := by
  rw [mulColSeq_eq_sum_map_mul_of_isBandwidthLe (isBandwidthLe_blockDiag_zero D),
    Finset.sum_eq_single n]
  · simp
  · intro k _ hkn; rw [block_blockDiag_of_ne D hkn.symm]; simp
  · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
/-- Evaluation of `(tridiag L D C).mulColSeq v` at degree `0` in any `R`-algebra `S`. -/
theorem mulColSeq_tridiag_zero (L : (n : ℕ) → Matrix (ι n) (ι (n + 1)) R)
    (D : (n : ℕ) → Matrix (ι n) (ι n) R) (C : (n : ℕ) → Matrix (ι (n + 1)) (ι n) R)
    (v : (n : ℕ) → Matrix (ι n) (Fin 1) S) :
    (tridiag L D C).mulColSeq v 0 =
      (L 0).map (algebraMap R S) * v 1 + (D 0).map (algebraMap R S) * v 0 := by
  rw [mulColSeq_eq_sum_map_mul_of_isBandwidthLe (isBandwidthLe_tridiag_one L D C)]
  simp [Finset.sum_range_succ, add_comm]
/-- Evaluation of `(tridiag L D C).mulColSeq v` at degree `n + 1` in any `R`-algebra `S`. -/
theorem mulColSeq_tridiag_succ (L : (n : ℕ) → Matrix (ι n) (ι (n + 1)) R)
    (D : (n : ℕ) → Matrix (ι n) (ι n) R) (C : (n : ℕ) → Matrix (ι (n + 1)) (ι n) R)
    (v : (n : ℕ) → Matrix (ι n) (Fin 1) S) (n : ℕ) :
    (tridiag L D C).mulColSeq v (n + 1) =
      (L (n + 1)).map (algebraMap R S) * v (n + 2) +
        (D (n + 1)).map (algebraMap R S) * v (n + 1) + (C n).map (algebraMap R S) * v n := by
  rw [mulColSeq_eq_sum_map_mul_of_isBandwidthLe (isBandwidthLe_tridiag_one L D C)]
  have hsplit : n + 1 + 1 + 1 = n + 3 := by omega
  rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have hzero : ∑ k ∈ Finset.range n,
      ((tridiag L D C).block (n + 1) k).map (algebraMap R S) * v k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hk_lt : k < n := Finset.mem_range.mp hk
      rw [block_tridiag_eq_zero L D C (by omega) (by omega) (by omega)]; simp
  rw [hzero, zero_add, block_tridiag_succ_left, block_tridiag_self, block_tridiag_succ_right]
  ac_rfl
/-- Evaluation of `(subdiag C).mulColSeq v` at degree `n + 1` in any `R`-algebra `S`. -/
theorem mulColSeq_subdiag_succ (C : (n : ℕ) → Matrix (ι (n + 1)) (ι n) R)
    (v : (n : ℕ) → Matrix (ι n) (Fin 1) S) (n : ℕ) :
    (subdiag C).mulColSeq v (n + 1) = (C n).map (algebraMap R S) * v n := by
  rw [subdiag_def, mulColSeq_tridiag_succ]; simp
/-- Commutation of `mulColSeq` with scalar multiplication in a commutative `R`-algebra `A`. -/
theorem smul_mulColSeq_apply {R₀ A : Type*} [CommRing R₀] [CommRing A] [Algebra R₀ A]
    (M : BlockBanded ι R₀) (a : A) (P : (n : ℕ) → Matrix (ι n) (Fin 1) A) (n : ℕ) :
    a • M.mulColSeq P n = M.mulColSeq (fun k ↦ a • P k) n := by
  obtain ⟨b, hb⟩ := M.exists_isBandwidthLe; refine Matrix.ext fun i o ↦ ?_
  rw [Matrix.smul_apply, mulColSeq_apply_eq_sum_range_of_le P hb (Nat.lt_succ_self _) i o,
    mulColSeq_apply_eq_sum_range_of_le _ hb (Nat.lt_succ_self _) i o, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.smul_apply, smul_comm]
/-- Function-level commutation of `mulColSeq` with algebra scalar multiplication. -/
theorem mulColSeq_smul_right {R₀ A : Type*} [CommRing R₀] [CommRing A] [Algebra R₀ A]
    (M : BlockBanded ι R₀) (a : A) (P : (n : ℕ) → Matrix (ι n) (Fin 1) A) :
    M.mulColSeq (fun k ↦ a • P k) = fun n ↦ a • M.mulColSeq P n :=
  funext fun n ↦ (smul_mulColSeq_apply M a P n).symm
end AlgebraAction

section ScalarSeqAction
variable {R 𝕜 : Type*} [CommSemiring R] [Semiring 𝕜] [Algebra R 𝕜]
/-- Formal scalar sequence action of `M : BlockBanded ι R` on `ψ : Sigma ι → 𝕜`. -/
noncomputable def mulSeq (M : BlockBanded ι R) (ψ : Sigma ι → 𝕜) : Sigma ι → 𝕜 :=
  fun u ↦ ∑ᶠ w : Sigma ι, algebraMap R 𝕜 (M u w) * ψ w
/-- Definitional expansion of `Matrix.BlockBanded.mulSeq`. -/
theorem mulSeq_def (M : BlockBanded ι R) (ψ : Sigma ι → 𝕜) (u : Sigma ι) :
    M.mulSeq ψ u = ∑ᶠ w : Sigma ι, algebraMap R 𝕜 (M u w) * ψ w := rfl
private def seqToCol (ψ : Sigma ι → 𝕜) (n : ℕ) : Matrix (ι n) (Fin 1) 𝕜 :=
  Matrix.of fun i _ ↦ ψ ⟨n, i⟩
private theorem mulSeq_eq_mulColSeq (M : BlockBanded ι R) (ψ : Sigma ι → 𝕜)
    (n : ℕ) (i : ι n) (o : Fin 1) : M.mulSeq ψ ⟨n, i⟩ = M.mulColSeq (seqToCol ψ) n i o := by
  rw [mulSeq_def, mulColSeq_def, Matrix.of_apply]
  exact finsum_congr fun w ↦ (Algebra.smul_def (M ⟨n, i⟩ w) (ψ w)).symm
private theorem mulColSeq_seqToCol (M : BlockBanded ι R) (ψ : Sigma ι → 𝕜) :
    M.mulColSeq (seqToCol ψ) = seqToCol (M.mulSeq ψ) :=
  funext fun n ↦ Matrix.ext fun i o ↦ (mulSeq_eq_mulColSeq M ψ n i o).symm
/-- Finite-sum expansion of `M.mulSeq ψ ⟨n, i⟩` over `Finset.range (n + b + 1)`. -/
theorem mulSeq_eq_sum_of_isBandwidthLe {M : BlockBanded ι R} {b : ℕ} (hM : M.IsBandwidthLe b)
    (ψ : Sigma ι → 𝕜) (n : ℕ) (i : ι n) :
    M.mulSeq ψ ⟨n, i⟩ =
      ∑ k ∈ Finset.range (n + b + 1), ∑ j : ι k, algebraMap R 𝕜 (M.block n k i j) * ψ ⟨k, j⟩ := by
  rw [mulSeq_eq_mulColSeq M ψ n i 0, mulColSeq_eq_sum_of_isBandwidthLe hM]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Algebra.smul_def _ _
/-- Banded interval finite-sum expansion of `M.mulSeq ψ ⟨n, i⟩` over
`Finset.Icc (n - b) (n + b)`. -/
theorem mulSeq_eq_sum_Icc_of_isBandwidthLe {M : BlockBanded ι R} {b : ℕ} (hM : M.IsBandwidthLe b)
    (ψ : Sigma ι → 𝕜) (n : ℕ) (i : ι n) :
    M.mulSeq ψ ⟨n, i⟩ =
      ∑ m ∈ Finset.Icc (n - b) (n + b), ∑ j : ι m, algebraMap R 𝕜 (M.block n m i j) * ψ ⟨m, j⟩ := by
  rw [mulSeq_eq_sum_of_isBandwidthLe hM]; symm
  refine Finset.sum_subset (fun m hm ↦ ?_) fun m hm hnotIcc ↦ ?_
  · rw [Finset.mem_Icc] at hm; exact Finset.mem_range.mpr (by omega)
  · rw [Finset.mem_Icc] at hnotIcc; rw [Finset.mem_range] at hm; rw [hM n m (by omega)]; simp
@[simp] theorem mulSeq_zero (ψ : Sigma ι → 𝕜) : (0 : BlockBanded ι R).mulSeq ψ = 0 := by
  funext ⟨n, i⟩; rw [mulSeq_eq_mulColSeq _ _ n i 0, mulColSeq_zero]; rfl
@[simp] theorem mulSeq_zero_right (M : BlockBanded ι R) : M.mulSeq (0 : Sigma ι → 𝕜) = 0 := by
  funext ⟨n, i⟩
  have h0 : seqToCol (0 : Sigma ι → 𝕜) = 0 := funext fun _ ↦ Matrix.ext fun _ _ ↦ rfl
  rw [mulSeq_eq_mulColSeq _ _ n i 0, h0, mulColSeq_zero_right]; rfl
@[simp] theorem mulSeq_one (ψ : Sigma ι → 𝕜) : (1 : BlockBanded ι R).mulSeq ψ = ψ := by
  funext ⟨n, i⟩; rw [mulSeq_eq_mulColSeq _ _ n i 0, mulColSeq_one]; rfl
/-- Additivity of `mulSeq` in the matrix argument. -/
theorem mulSeq_add (M N : BlockBanded ι R) (ψ : Sigma ι → 𝕜) :
    (M + N).mulSeq ψ = M.mulSeq ψ + N.mulSeq ψ := by
  funext ⟨n, i⟩
  rw [Pi.add_apply, mulSeq_eq_mulColSeq _ _ n i 0, mulColSeq_add, Pi.add_apply, Matrix.add_apply,
    ← mulSeq_eq_mulColSeq, ← mulSeq_eq_mulColSeq]
/-- Additivity of `mulSeq` in the sequence argument. -/
theorem mulSeq_add_right (M : BlockBanded ι R) (φ ψ : Sigma ι → 𝕜) :
    M.mulSeq (φ + ψ) = M.mulSeq φ + M.mulSeq ψ := by
  funext ⟨n, i⟩
  have hadd : seqToCol (φ + ψ) = seqToCol φ + seqToCol ψ := funext fun _ ↦ Matrix.ext fun _ _ ↦ rfl
  rw [Pi.add_apply, mulSeq_eq_mulColSeq _ _ n i 0, hadd, mulColSeq_add_right, Pi.add_apply,
    Matrix.add_apply, ← mulSeq_eq_mulColSeq, ← mulSeq_eq_mulColSeq]
/-- Scalar-linearity of `mulSeq` over a commutative `R`-algebra `𝕜`. -/
theorem mulSeq_smul_right {𝕜₀ : Type*} [CommSemiring 𝕜₀] [Algebra R 𝕜₀]
    (M : BlockBanded ι R) (c : 𝕜₀) (ψ : Sigma ι → 𝕜₀) : M.mulSeq (c • ψ) = c • M.mulSeq ψ := by
  obtain ⟨b, hb⟩ := M.exists_isBandwidthLe; funext ⟨n, i⟩
  rw [Pi.smul_apply, smul_eq_mul, mulSeq_eq_sum_of_isBandwidthLe hb,
    mulSeq_eq_sum_of_isBandwidthLe hb, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
/-- Associativity `(M * N).mulSeq ψ = M.mulSeq (N.mulSeq ψ)`. -/
theorem mulSeq_mul (M N : BlockBanded ι R) (ψ : Sigma ι → 𝕜) :
    (M * N).mulSeq ψ = M.mulSeq (N.mulSeq ψ) := by
  funext ⟨n, i⟩
  rw [mulSeq_eq_mulColSeq _ _ n i 0, mulColSeq_mul, mulColSeq_seqToCol,
    ← mulSeq_eq_mulColSeq _ _ n i 0]
end ScalarSeqAction
end BlockAction

/-! ### Part 3: Parameter Differentiation and Lax Commutator Leibniz Rules -/

section Deriv
variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
/-- Entrywise derivative within `s : Set ℝ` at `t₀ : ℝ` for `M : ℝ → BlockBanded ι ℝ`. -/
def HasEntrywiseDerivWithinAt (M : ℝ → BlockBanded ι ℝ) (M' : BlockBanded ι ℝ)
    (s : Set ℝ) (t₀ : ℝ) : Prop :=
  ∀ u v : Sigma ι, HasDerivWithinAt (fun t ↦ M t u v) (M' u v) s t₀
/-- Definitional expansion of `Matrix.BlockBanded.HasEntrywiseDerivWithinAt`. -/
theorem hasEntrywiseDerivWithinAt_def (M : ℝ → BlockBanded ι ℝ) (M' : BlockBanded ι ℝ)
    (s : Set ℝ) (t₀ : ℝ) :
    HasEntrywiseDerivWithinAt M M' s t₀ =
      (∀ u v : Sigma ι, HasDerivWithinAt (fun t ↦ M t u v) (M' u v) s t₀) := rfl
@[simp, grind =] theorem hasEntrywiseDerivWithinAt_iff {M : ℝ → BlockBanded ι ℝ}
    {M' : BlockBanded ι ℝ} {s : Set ℝ} {t₀ : ℝ} :
    HasEntrywiseDerivWithinAt M M' s t₀ ↔
      ∀ u v : Sigma ι, HasDerivWithinAt (fun t ↦ M t u v) (M' u v) s t₀ := Iff.rfl
/-- Entrywise derivative at `t₀ : ℝ` for `M : ℝ → BlockBanded ι ℝ`. -/
def HasEntrywiseDerivAt (M : ℝ → BlockBanded ι ℝ) (M' : BlockBanded ι ℝ) (t₀ : ℝ) : Prop :=
  ∀ u v : Sigma ι, HasDerivAt (fun t ↦ M t u v) (M' u v) t₀
/-- Definitional expansion of `Matrix.BlockBanded.HasEntrywiseDerivAt`. -/
theorem hasEntrywiseDerivAt_def (M : ℝ → BlockBanded ι ℝ) (M' : BlockBanded ι ℝ) (t₀ : ℝ) :
    HasEntrywiseDerivAt M M' t₀ = ∀ u v : Sigma ι, HasDerivAt (fun t ↦ M t u v) (M' u v) t₀ := rfl
@[simp, grind =] theorem hasEntrywiseDerivAt_iff {M : ℝ → BlockBanded ι ℝ} {M' : BlockBanded ι ℝ}
    {t₀ : ℝ} :
    HasEntrywiseDerivAt M M' t₀ ↔ ∀ u v : Sigma ι, HasDerivAt (fun t ↦ M t u v) (M' u v) t₀ :=
  Iff.rfl
/-- Equivalence between `HasEntrywiseDerivAt` and `HasEntrywiseDerivWithinAt` on `Set.univ`. -/
theorem hasEntrywiseDerivAt_iff_within_univ {M : ℝ → BlockBanded ι ℝ} {M' : BlockBanded ι ℝ}
    {t₀ : ℝ} : HasEntrywiseDerivAt M M' t₀ ↔ HasEntrywiseDerivWithinAt M M' Set.univ t₀ := by
  simp [hasDerivWithinAt_univ]

private def matrixContinuousLinearEquiv (n m : ℕ) :
    (ι n → ι m → ℝ) ≃L[ℝ] Matrix (ι n) (ι m) ℝ :=
  { Matrix.ofLinearEquiv ℝ with
    continuous_toFun := continuous_id.matrixOf
    continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_id.matrix_elem i j }
private theorem hasDerivAtFilter_block_iff (M : ℝ → BlockBanded ι ℝ) (M' : BlockBanded ι ℝ)
    (L : Filter (ℝ × ℝ)) (n m : ℕ) :
    HasDerivAtFilter (fun t ↦ (M t).block n m) (M'.block n m) L ↔
      ∀ (i : ι n) (j : ι m), HasDerivAtFilter (fun t ↦ M t ⟨n, i⟩ ⟨m, j⟩) (M' ⟨n, i⟩ ⟨m, j⟩) L := by
  let e := matrixContinuousLinearEquiv (ι := ι) n m
  let f : ℝ → ι n → ι m → ℝ := fun t i j ↦ M t ⟨n, i⟩ ⟨m, j⟩
  let f' : ι n → ι m → ℝ := fun i j ↦ M' ⟨n, i⟩ ⟨m, j⟩
  have hiff : HasDerivAtFilter (fun t ↦ e (f t)) (e f') L ↔ HasDerivAtFilter f f' L :=
    ⟨fun h ↦ .of_isLittleOTVS <|
      ((e.symm : Matrix (ι n) (ι m) ℝ →L[ℝ] _).isBigOTVS_fun_comp.trans_isLittleOTVS
        h.isLittleOTVS).congr_left fun _ ↦ by simp [ContinuousLinearMap.toSpanSingleton_apply],
     fun h ↦ .of_isLittleOTVS <|
      ((e : _ →L[ℝ] Matrix (ι n) (ι m) ℝ).isBigOTVS_fun_comp.trans_isLittleOTVS
        h.isLittleOTVS).congr_left fun _ ↦ by simp [ContinuousLinearMap.toSpanSingleton_apply]⟩
  exact hiff.trans (by simp only [hasDerivAtFilter_pi, f, f'])
/-- Block-level characterization of `HasEntrywiseDerivWithinAt`. -/
theorem hasEntrywiseDerivWithinAt_iff_block {M : ℝ → BlockBanded ι ℝ} {M' : BlockBanded ι ℝ}
    {s : Set ℝ} {t₀ : ℝ} :
    HasEntrywiseDerivWithinAt M M' s t₀ ↔
      ∀ n m : ℕ, HasDerivWithinAt (fun t ↦ (M t).block n m) (M'.block n m) s t₀ := by
  simp_rw [HasDerivWithinAt, hasDerivAtFilter_block_iff]
  exact ⟨fun h n m i j ↦ h ⟨n, i⟩ ⟨m, j⟩, fun h ⟨n, i⟩ ⟨m, j⟩ ↦ h n m i j⟩
/-- Block-level characterization of `HasEntrywiseDerivAt`. -/
theorem hasEntrywiseDerivAt_iff_block {M : ℝ → BlockBanded ι ℝ} {M' : BlockBanded ι ℝ} {t₀ : ℝ} :
    HasEntrywiseDerivAt M M' t₀ ↔
      ∀ n m : ℕ, HasDerivAt (fun t ↦ (M t).block n m) (M'.block n m) t₀ := by
  simp_rw [HasDerivAt, hasDerivAtFilter_block_iff]
  exact ⟨fun h n m i j ↦ h ⟨n, i⟩ ⟨m, j⟩, fun h ⟨n, i⟩ ⟨m, j⟩ ↦ h n m i j⟩
/-- Constant families of block-banded matrices have zero entrywise derivative within `s`. -/
theorem hasEntrywiseDerivWithinAt_const (C : BlockBanded ι ℝ) (s : Set ℝ) (t₀ : ℝ) :
    HasEntrywiseDerivWithinAt (fun _ ↦ C) 0 s t₀ := fun u v ↦ hasDerivWithinAt_const t₀ s (C u v)

/-- Product rule for `HasEntrywiseDerivWithinAt` under locally bounded bandwidth on
`nhdsWithin t₀ s`. -/
theorem HasEntrywiseDerivWithinAt.mul {M N : ℝ → BlockBanded ι ℝ} {M' N' : BlockBanded ι ℝ}
    {s : Set ℝ} {t₀ : ℝ} (hM : HasEntrywiseDerivWithinAt M M' s t₀)
    (hN : HasEntrywiseDerivWithinAt N N' s t₀)
    (hbM : ∃ b : ℕ, ∀ᶠ t in nhdsWithin t₀ s, (M t).IsBandwidthLe b) :
    HasEntrywiseDerivWithinAt (fun t ↦ M t * N t) (M' * N t₀ + M t₀ * N') s t₀ := by
  obtain ⟨b₁, hb₁⟩ := hbM; obtain ⟨b₀, hb₀⟩ := (M t₀).exists_isBandwidthLe
  obtain ⟨b', hb'⟩ := M'.exists_isBandwidthLe; let B := max (max b₁ b₀) b'
  have hB₀ : (M t₀).IsBandwidthLe B := hb₀.mono ((le_max_right _ _).trans (le_max_left _ _))
  have hB' : M'.IsBandwidthLe B := hb'.mono (le_max_right _ _)
  intro ⟨n, i⟩ ⟨m, j⟩; let K := n + B + 1
  have hsum_deriv : HasDerivWithinAt
      (fun t ↦ ∑ k ∈ Finset.range K, ∑ r : ι k, M t ⟨n, i⟩ ⟨k, r⟩ * N t ⟨k, r⟩ ⟨m, j⟩)
      (∑ k ∈ Finset.range K, ∑ r : ι k,
        (M' ⟨n, i⟩ ⟨k, r⟩ * N t₀ ⟨k, r⟩ ⟨m, j⟩ + M t₀ ⟨n, i⟩ ⟨k, r⟩ * N' ⟨k, r⟩ ⟨m, j⟩)) s t₀ :=
    HasDerivWithinAt.fun_sum fun k _ ↦
      HasDerivWithinAt.fun_sum fun r _ ↦ (hM ⟨n, i⟩ ⟨k, r⟩).mul (hN ⟨k, r⟩ ⟨m, j⟩)
  have hev : (fun t ↦ (M t * N t) ⟨n, i⟩ ⟨m, j⟩) =ᶠ[nhdsWithin t₀ s]
      fun t ↦ ∑ k ∈ Finset.range K, ∑ r : ι k, M t ⟨n, i⟩ ⟨k, r⟩ * N t ⟨k, r⟩ ⟨m, j⟩ :=
    hb₁.mono fun t ht ↦ by
      have htB : (M t).IsBandwidthLe B := ht.mono ((le_max_left _ _).trans (le_max_left _ _))
      simpa [K, Matrix.sum_apply, Matrix.mul_apply] using
        congr_arg (fun X ↦ X i j) (block_mul_of_left (N t) htB n m)
  have ht₀ : (M t₀ * N t₀) ⟨n, i⟩ ⟨m, j⟩ =
      ∑ k ∈ Finset.range K, ∑ r : ι k, M t₀ ⟨n, i⟩ ⟨k, r⟩ * N t₀ ⟨k, r⟩ ⟨m, j⟩ := by
    simpa [K, Matrix.sum_apply, Matrix.mul_apply] using
      congr_arg (fun X ↦ X i j) (block_mul_of_left (N t₀) hB₀ n m)
  have hval : (M' * N t₀ + M t₀ * N') ⟨n, i⟩ ⟨m, j⟩ =
      ∑ k ∈ Finset.range K, ∑ r : ι k,
        (M' ⟨n, i⟩ ⟨k, r⟩ * N t₀ ⟨k, r⟩ ⟨m, j⟩ + M t₀ ⟨n, i⟩ ⟨k, r⟩ * N' ⟨k, r⟩ ⟨m, j⟩) := by
    have h₁ := congr_arg (fun X ↦ X i j) (block_mul_of_left (N t₀) hB' n m)
    have h₂ := congr_arg (fun X ↦ X i j) (block_mul_of_left N' hB₀ n m)
    simp only [block_apply, Matrix.sum_apply, Matrix.mul_apply] at h₁ h₂
    rw [add_apply, h₁, h₂, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_add_distrib.symm
  rw [hval]; exact hsum_deriv.congr_of_eventuallyEq hev ht₀
/-- Product rule for `HasEntrywiseDerivAt` under locally bounded bandwidth on `𝓝 t₀`. -/
theorem HasEntrywiseDerivAt.mul {M N : ℝ → BlockBanded ι ℝ} {M' N' : BlockBanded ι ℝ} {t₀ : ℝ}
    (hM : HasEntrywiseDerivAt M M' t₀) (hN : HasEntrywiseDerivAt N N' t₀)
    (hbM : ∃ b : ℕ, ∀ᶠ t in 𝓝 t₀, (M t).IsBandwidthLe b) :
    HasEntrywiseDerivAt (fun t ↦ M t * N t) (M' * N t₀ + M t₀ * N') t₀ := by
  rw [hasEntrywiseDerivAt_iff_within_univ] at hM hN ⊢
  exact hM.mul hN (by simpa [nhdsWithin_univ] using hbM)

private theorem commutator_mul_add_mul_commutator {R₀ : Type*} [Ring R₀] (a x y : R₀) :
    (a * x - x * a) * y + x * (a * y - y * a) = a * (x * y) - (x * y) * a := by
  simp only [sub_mul, mul_sub, mul_assoc, sub_add_sub_cancel]
/-- Lax commutator power rule within `s`. -/
theorem hasEntrywiseDerivWithinAt_pow_of_commutator {M : ℝ → BlockBanded ι ℝ}
    {A : BlockBanded ι ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hM : HasEntrywiseDerivWithinAt M (A * M t₀ - M t₀ * A) s t₀)
    (hbM : ∃ b : ℕ, ∀ᶠ t in nhdsWithin t₀ s, (M t).IsBandwidthLe b) (h : ℕ) :
    HasEntrywiseDerivWithinAt (fun t ↦ M t ^ h) (A * M t₀ ^ h - M t₀ ^ h * A) s t₀ := by
  obtain ⟨b, hb⟩ := hbM
  induction h with
  | zero =>
    simpa [pow_zero, mul_one, one_mul, sub_self] using hasEntrywiseDerivWithinAt_const 1 s t₀
  | succ h ih =>
    simpa only [pow_succ, commutator_mul_add_mul_commutator] using
      ih.mul hM ⟨h * b, hb.mono fun _ ht ↦ ht.pow h⟩
/-- Lax commutator product-of-powers rule within `s`. -/
theorem hasEntrywiseDerivWithinAt_pow_mul_pow_of_commutator {M N : ℝ → BlockBanded ι ℝ}
    {A : BlockBanded ι ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hM : HasEntrywiseDerivWithinAt M (A * M t₀ - M t₀ * A) s t₀)
    (hN : HasEntrywiseDerivWithinAt N (A * N t₀ - N t₀ * A) s t₀)
    (hbM : ∃ b : ℕ, ∀ᶠ t in nhdsWithin t₀ s, (M t).IsBandwidthLe b)
    (hbN : ∃ b : ℕ, ∀ᶠ t in nhdsWithin t₀ s, (N t).IsBandwidthLe b) (h k : ℕ) :
    HasEntrywiseDerivWithinAt (fun t ↦ M t ^ h * N t ^ k)
      (A * (M t₀ ^ h * N t₀ ^ k) - (M t₀ ^ h * N t₀ ^ k) * A) s t₀ := by
  obtain ⟨b, hb⟩ := hbM
  simpa only [commutator_mul_add_mul_commutator] using
    (hasEntrywiseDerivWithinAt_pow_of_commutator hM ⟨b, hb⟩ h).mul
      (hasEntrywiseDerivWithinAt_pow_of_commutator hN hbN k) ⟨h * b, hb.mono fun _ ht ↦ ht.pow h⟩
/-- Lax commutator power rule at `t₀`. -/
theorem hasEntrywiseDerivAt_pow_of_commutator {M : ℝ → BlockBanded ι ℝ}
    {A : BlockBanded ι ℝ} {t₀ : ℝ} (hM : HasEntrywiseDerivAt M (A * M t₀ - M t₀ * A) t₀)
    (hbM : ∃ b : ℕ, ∀ᶠ t in 𝓝 t₀, (M t).IsBandwidthLe b) (h : ℕ) :
    HasEntrywiseDerivAt (fun t ↦ M t ^ h) (A * M t₀ ^ h - M t₀ ^ h * A) t₀ := by
  rw [hasEntrywiseDerivAt_iff_within_univ] at hM ⊢
  exact hasEntrywiseDerivWithinAt_pow_of_commutator hM (by simpa [nhdsWithin_univ] using hbM) h
/-- Lax commutator product-of-powers rule at `t₀`. -/
theorem hasEntrywiseDerivAt_pow_mul_pow_of_commutator {M N : ℝ → BlockBanded ι ℝ}
    {A : BlockBanded ι ℝ} {t₀ : ℝ} (hM : HasEntrywiseDerivAt M (A * M t₀ - M t₀ * A) t₀)
    (hN : HasEntrywiseDerivAt N (A * N t₀ - N t₀ * A) t₀)
    (hbM : ∃ b : ℕ, ∀ᶠ t in 𝓝 t₀, (M t).IsBandwidthLe b)
    (hbN : ∃ b : ℕ, ∀ᶠ t in 𝓝 t₀, (N t).IsBandwidthLe b) (h k : ℕ) :
    HasEntrywiseDerivAt (fun t ↦ M t ^ h * N t ^ k)
      (A * (M t₀ ^ h * N t₀ ^ k) - (M t₀ ^ h * N t₀ ^ k) * A) t₀ := by
  rw [hasEntrywiseDerivAt_iff_within_univ] at hM hN ⊢
  exact hasEntrywiseDerivWithinAt_pow_mul_pow_of_commutator hM hN
    (by simpa [nhdsWithin_univ] using hbM) (by simpa [nhdsWithin_univ] using hbN) h k
end Deriv

/-! ### Part 4: Bounded Self-Adjoint Realizations on $\ell^2$ -/

section LpOperator
variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
/-- Uniform Euclidean $\ell^2 \to \ell^2$ spectral block bound predicate on `BlockBanded ι ℝ`. -/
def HasUniformBlockBound (M : BlockBanded ι ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ, ∀ x : ι m → ℝ,
    ∑ i : ι n, (∑ j : ι m, M.block n m i j * x j) ^ 2 ≤ C ^ 2 * ∑ j : ι m, (x j) ^ 2
/-- Definitional expansion of `Matrix.BlockBanded.HasUniformBlockBound`. -/
theorem hasUniformBlockBound_def (M : BlockBanded ι ℝ) :
    M.HasUniformBlockBound = (∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ, ∀ x : ι m → ℝ,
      ∑ i : ι n, (∑ j : ι m, M.block n m i j * x j) ^ 2 ≤ C ^ 2 * ∑ j : ι m, (x j) ^ 2) := rfl
@[simp, grind =] theorem hasUniformBlockBound_iff {M : BlockBanded ι ℝ} :
    M.HasUniformBlockBound ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ, ∀ x : ι m → ℝ,
      ∑ i : ι n, (∑ j : ι m, M.block n m i j * x j) ^ 2 ≤ C ^ 2 * ∑ j : ι m, (x j) ^ 2 := Iff.rfl
private theorem card_Icc_band_le (k b : ℕ) :
    ((Finset.Icc (k - b) (k + b)).card : ℝ) ≤ 2 * (b : ℝ) + 1 := by
  rw [Nat.card_Icc]; exact_mod_cast (show k + b + 1 - (k - b) ≤ 2 * b + 1 by omega)
private theorem sq_sum_le_band_mul_sum_sq (k b : ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ Finset.Icc (k - b) (k + b), f m) ^ 2 ≤
      (2 * (b : ℝ) + 1) * ∑ m ∈ Finset.Icc (k - b) (k + b), f m ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc (k - b) (k + b)) (fun _ ↦ (1 : ℝ)) f
  simp only [one_pow, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right (card_Icc_band_le k b)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Transposition preserves any explicit uniform Euclidean block-norm constant `C`. -/
theorem transpose_block_bound_of_bound {M : BlockBanded ι ℝ} {C : ℝ}
    (hC : ∀ n m : ℕ, ∀ x : ι m → ℝ,
      ∑ i : ι n, (∑ j : ι m, M.block n m i j * x j) ^ 2 ≤ C ^ 2 * ∑ j : ι m, (x j) ^ 2)
    (n m : ℕ) (x : ι m → ℝ) :
    ∑ i : ι n, (∑ j : ι m, M.transpose.block n m i j * x j) ^ 2 ≤
      C ^ 2 * ∑ j : ι m, (x j) ^ 2 := by
  let y : ι n → ℝ := fun i ↦ ∑ j : ι m, M.block m n j i * x j
  change ∑ i : ι n, y i ^ 2 ≤ C ^ 2 * ∑ j : ι m, x j ^ 2; set S : ℝ := ∑ i : ι n, y i ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hS0 with hSz | hSpos
  · rw [← hSz]; positivity
  · have hswap : S = ∑ j : ι m, x j * ∑ i : ι n, M.block m n j i * y i := by
      calc S = ∑ i : ι n, ∑ j : ι m, x j * (M.block m n j i * y i) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [sq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ j : ι m, x j * ∑ i : ι n, M.block m n j i * y i := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    have hsq : S * S ≤ (C ^ 2 * ∑ j : ι m, x j ^ 2) * S := calc
      S * S = (∑ j : ι m, x j * ∑ i : ι n, M.block m n j i * y i) ^ 2 := by rw [← sq, hswap]
      _ ≤ (∑ j : ι m, x j ^ 2) * ∑ j : ι m, (∑ i : ι n, M.block m n j i * y i) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ ≤ (∑ j : ι m, x j ^ 2) * (C ^ 2 * S) :=
        mul_le_mul_of_nonneg_left (hC m n y) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = (C ^ 2 * ∑ j : ι m, x j ^ 2) * S := by ring
    exact le_of_mul_le_mul_right hsq hSpos
/-- Transposition preserves `HasUniformBlockBound`. -/
theorem HasUniformBlockBound.transpose {M : BlockBanded ι ℝ} (hM : M.HasUniformBlockBound) :
    M.transpose.HasUniformBlockBound :=
  let ⟨C, hC0, hC⟩ := hM; ⟨C, hC0, transpose_block_bound_of_bound hC⟩
/-- Multiplication preserves `HasUniformBlockBound`. -/
theorem HasUniformBlockBound.mul {M N : BlockBanded ι ℝ}
    (hM : M.HasUniformBlockBound) (hN : N.HasUniformBlockBound) :
    (M * N).HasUniformBlockBound := by
  obtain ⟨b, hb⟩ := M.exists_isBandwidthLe
  obtain ⟨C₁, hC₁0, hC₁⟩ := hM; obtain ⟨C₂, hC₂0, hC₂⟩ := hN
  refine ⟨(2 * (b : ℝ) + 1) * C₁ * C₂, by positivity, fun n m x ↦ ?_⟩
  let S := Finset.Icc (n - b) (n + b)
  have hblk : (M * N).block n m = ∑ k ∈ S, M.block n k * N.block k m := by
    rw [block_mul_of_left N hb]; symm
    refine Finset.sum_subset (fun k hk ↦ ?_) fun k hk hnotS ↦ ?_
    · rw [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_Icc] at hnotS; rw [Finset.mem_range] at hk
      rw [hb n k (by omega), Matrix.zero_mul]
  let y : (k : ℕ) → ι k → ℝ := fun k r ↦ ∑ j : ι m, N.block k m r j * x j
  have hrow (i : ι n) :
      ∑ j : ι m, (M * N).block n m i j * x j = ∑ k ∈ S, ∑ r : ι k, M.block n k i r * y k r := by
    calc ∑ j : ι m, (M * N).block n m i j * x j
        = ∑ j : ι m, ∑ k ∈ S, ∑ r : ι k, M.block n k i r * N.block k m r j * x j :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [hblk, Matrix.sum_apply, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.mul_apply, Finset.sum_mul]
      _ = ∑ k ∈ S, ∑ r : ι k, M.block n k i r * y k r := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
            simp only [y, Finset.mul_sum, mul_assoc]
  calc ∑ i : ι n, (∑ j : ι m, (M * N).block n m i j * x j) ^ 2
      ≤ ∑ i : ι n, (2 * (b : ℝ) + 1) * ∑ k ∈ S, (∑ r : ι k, M.block n k i r * y k r) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hrow i ▸ sq_sum_le_band_mul_sum_sq n b _
    _ = (2 * (b : ℝ) + 1) * ∑ k ∈ S, ∑ i : ι n, (∑ r : ι k, M.block n k i r * y k r) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (2 * (b : ℝ) + 1) * ∑ _k ∈ S, C₁ ^ 2 * (C₂ ^ 2 * ∑ j : ι m, x j ^ 2) := by
        gcongr with k _
        exact (hC₁ n k (y k)).trans (mul_le_mul_of_nonneg_left (hC₂ k m x) (sq_nonneg C₁))
    _ = (2 * (b : ℝ) + 1) * (S.card : ℝ) * C₁ ^ 2 * C₂ ^ 2 * ∑ j : ι m, x j ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ((2 * (b : ℝ) + 1) * C₁ * C₂) ^ 2 * ∑ j : ι m, x j ^ 2 := by
        have hcard : (S.card : ℝ) ≤ 2 * (b : ℝ) + 1 := card_Icc_band_le n b
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        calc (2 * (b : ℝ) + 1) * (S.card : ℝ) * C₁ ^ 2 * C₂ ^ 2
            ≤ (2 * (b : ℝ) + 1) * (2 * (b : ℝ) + 1) * C₁ ^ 2 * C₂ ^ 2 := by gcongr
          _ = ((2 * (b : ℝ) + 1) * C₁ * C₂) ^ 2 := by ring

/-- Extension of a real Euclidean block bound `C` to `RCLike 𝕜` vectors. -/
theorem sum_norm_sq_block_mul_le_of_rclike (𝕜 : Type*) [RCLike 𝕜] {M : BlockBanded ι ℝ} {C : ℝ}
    (hC : ∀ n m : ℕ, ∀ x : ι m → ℝ,
      ∑ i : ι n, (∑ j : ι m, M.block n m i j * x j) ^ 2 ≤ C ^ 2 * ∑ j : ι m, (x j) ^ 2)
    (n m : ℕ) (z : ι m → 𝕜) :
    ∑ i : ι n, ‖∑ j : ι m, (M.block n m i j : 𝕜) * z j‖ ^ 2 ≤ C ^ 2 * ∑ j : ι m, ‖z j‖ ^ 2 := by
  have hre (i : ι n) : RCLike.re (∑ j : ι m, (M.block n m i j : 𝕜) * z j) =
      ∑ j : ι m, M.block n m i j * RCLike.re (z j) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← RCLike.real_smul_eq_coe_mul, RCLike.smul_re]
  have him (i : ι n) : RCLike.im (∑ j : ι m, (M.block n m i j : 𝕜) * z j) =
      ∑ j : ι m, M.block n m i j * RCLike.im (z j) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← RCLike.real_smul_eq_coe_mul, RCLike.smul_im]
  have hnorm_lhs : ∑ i : ι n, ‖∑ j : ι m, (M.block n m i j : 𝕜) * z j‖ ^ 2 =
      (∑ i : ι n, (∑ j : ι m, M.block n m i j * RCLike.re (z j)) ^ 2) +
        ∑ i : ι n, (∑ j : ι m, M.block n m i j * RCLike.im (z j)) ^ 2 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.norm_sq_eq_def, hre i, him i, ← sq, ← sq]
  have hnorm_rhs : ∑ j : ι m, ‖z j‖ ^ 2 =
      (∑ j : ι m, RCLike.re (z j) ^ 2) + ∑ j : ι m, RCLike.im (z j) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [RCLike.norm_sq_eq_def, ← sq, ← sq]
  rw [hnorm_lhs, hnorm_rhs, mul_add]
  exact add_le_add (hC n m fun j ↦ RCLike.re (z j)) (hC n m fun j ↦ RCLike.im (z j))

/-- Partial-sum $\ell^2$ estimate for `M.mulSeq ψ` under bandwidth `b` and block bound `C`. -/
theorem sum_mulSeq_rpow_two_le (𝕜 : Type*) [RCLike 𝕜] {M : BlockBanded ι ℝ} {b : ℕ}
    (hb : M.IsBandwidthLe b) {C : ℝ}
    (hC : ∀ n m : ℕ, ∀ x : ι m → ℝ,
      ∑ i : ι n, (∑ j : ι m, M.block n m i j * x j) ^ 2 ≤ C ^ 2 * ∑ j : ι m, (x j) ^ 2)
    (ψ : lp (fun _ : Sigma ι ↦ 𝕜) 2) (s : Finset (Sigma ι)) :
    ∑ u ∈ s, ‖M.mulSeq ψ u‖ ^ (2 : ℝ≥0∞).toReal ≤
      ((2 * (b : ℝ) + 1) * C * ‖ψ‖) ^ (2 : ℝ≥0∞).toReal := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2, Real.rpow_two]; simp_rw [Real.rpow_two]
  let T : Finset ℕ := s.image Sigma.fst; let g : ℕ → ℝ := fun m ↦ ∑ j : ι m, ‖ψ ⟨m, j⟩‖ ^ 2
  have hg0 (m : ℕ) : 0 ≤ g m := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs_sub : s ⊆ T.sigma fun _ ↦ Finset.univ := fun ⟨n, i⟩ hu ↦
    Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem Sigma.fst hu, Finset.mem_univ i⟩
  have hstep1 : ∑ u ∈ s, ‖M.mulSeq ψ u‖ ^ 2 ≤ ∑ n ∈ T, ∑ i : ι n, ‖M.mulSeq ψ ⟨n, i⟩‖ ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ ↦ sq_nonneg _).trans_eq
      (Finset.sum_sigma T (fun _ ↦ Finset.univ) fun u ↦ ‖M.mulSeq ψ u‖ ^ 2)
  have hblock (n : ℕ) : ∑ i : ι n, ‖M.mulSeq ψ ⟨n, i⟩‖ ^ 2 ≤
      (2 * (b : ℝ) + 1) * C ^ 2 * ∑ m ∈ Finset.Icc (n - b) (n + b), g m := calc
    ∑ i : ι n, ‖M.mulSeq ψ ⟨n, i⟩‖ ^ 2
      ≤ ∑ i : ι n, (∑ m ∈ Finset.Icc (n - b) (n + b),
          ‖∑ j : ι m, (M.block n m i j : 𝕜) * ψ ⟨m, j⟩‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [mulSeq_eq_sum_Icc_of_isBandwidthLe hb]; simp only [RCLike.algebraMap_eq_ofReal]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ ∑ i : ι n, (2 * (b : ℝ) + 1) * ∑ m ∈ Finset.Icc (n - b) (n + b),
          ‖∑ j : ι m, (M.block n m i j : 𝕜) * ψ ⟨m, j⟩‖ ^ 2 :=
        Finset.sum_le_sum fun _ _ ↦ sq_sum_le_band_mul_sum_sq n b _
    _ = (2 * (b : ℝ) + 1) * ∑ m ∈ Finset.Icc (n - b) (n + b),
          ∑ i : ι n, ‖∑ j : ι m, (M.block n m i j : 𝕜) * ψ ⟨m, j⟩‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (2 * (b : ℝ) + 1) * ∑ m ∈ Finset.Icc (n - b) (n + b), C ^ 2 * g m := by
        gcongr with m _; exact sum_norm_sq_block_mul_le_of_rclike 𝕜 hC n m fun j ↦ ψ ⟨m, j⟩
    _ = (2 * (b : ℝ) + 1) * C ^ 2 * ∑ m ∈ Finset.Icc (n - b) (n + b), g m := by
        rw [← Finset.mul_sum]; ring
  let U : Finset ℕ := T.biUnion fun n ↦ Finset.Icc (n - b) (n + b)
  have hswap : ∑ n ∈ T, ∑ m ∈ Finset.Icc (n - b) (n + b), g m ≤
      (2 * (b : ℝ) + 1) * ∑ m ∈ U, g m := by
    have hrew : ∑ n ∈ T, ∑ m ∈ Finset.Icc (n - b) (n + b), g m =
        ∑ m ∈ U, ∑ n ∈ T, if m ∈ Finset.Icc (n - b) (n + b) then g m else 0 := by
      rw [← Finset.sum_comm]; refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [← Finset.sum_filter]; refine Finset.sum_congr (Finset.ext fun m ↦ ?_) fun _ _ ↦ rfl
      simp only [Finset.mem_filter]
      exact ⟨fun hm ↦ ⟨Finset.mem_biUnion.mpr ⟨n, hn, hm⟩, hm⟩, fun hm ↦ hm.2⟩
    rw [hrew, Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [← Finset.sum_filter]
    have hsub : T.filter (fun n ↦ m ∈ Finset.Icc (n - b) (n + b)) ⊆ Finset.Icc (m - b) (m + b) :=
      fun n hn ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega
    calc ∑ _n ∈ T.filter (fun n ↦ m ∈ Finset.Icc (n - b) (n + b)), g m
        ≤ ∑ _n ∈ Finset.Icc (m - b) (m + b), g m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hg0 m
      _ = ((Finset.Icc (m - b) (m + b)).card : ℝ) * g m := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (b : ℝ) + 1) * g m := mul_le_mul_of_nonneg_right (card_Icc_band_le m b) (hg0 m)
  have hU_le : ∑ m ∈ U, g m ≤ ‖ψ‖ ^ 2 := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have hfin := (memℓp_gen_iff' hp).mp (lp.memℓp ψ) (U.sigma fun _ ↦ Finset.univ)
    rw [← lp.norm_rpow_eq_tsum hp ψ, h2, Real.rpow_two] at hfin
    simp_rw [Real.rpow_two] at hfin; rwa [Finset.sum_sigma] at hfin
  calc ∑ u ∈ s, ‖M.mulSeq ψ u‖ ^ 2
      ≤ ∑ n ∈ T, (2 * (b : ℝ) + 1) * C ^ 2 * ∑ m ∈ Finset.Icc (n - b) (n + b), g m :=
        hstep1.trans (Finset.sum_le_sum fun n _ ↦ hblock n)
    _ = (2 * (b : ℝ) + 1) * C ^ 2 * ∑ n ∈ T, ∑ m ∈ Finset.Icc (n - b) (n + b), g m :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * (b : ℝ) + 1) * C ^ 2 * ((2 * (b : ℝ) + 1) * ‖ψ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (hswap.trans (mul_le_mul_of_nonneg_left hU_le (by positivity))) (by positivity)
    _ = ((2 * (b : ℝ) + 1) * C * ‖ψ‖) ^ 2 := by ring
/-- When `M` has uniformly bounded block norms, `M.mulSeq ψ` belongs to `ℓ²(Sigma ι; 𝕜)`. -/
theorem memℓp_mulSeq (𝕜 : Type*) [RCLike 𝕜] {M : BlockBanded ι ℝ}
    (hM : M.HasUniformBlockBound) (ψ : lp (fun _ : Sigma ι ↦ 𝕜) 2) : Memℓp (M.mulSeq ψ) 2 := by
  obtain ⟨b, hb⟩ := M.exists_isBandwidthLe; obtain ⟨_, _, hC⟩ := hM
  exact memℓp_gen' (sum_mulSeq_rpow_two_le 𝕜 hb hC ψ)
/-- Bounded `𝕜`-linear operator on `ℓ²(Sigma ι; 𝕜)` induced by a uniformly block-bounded `M`. -/
noncomputable def toLpCLM (𝕜 : Type*) [RCLike 𝕜] (M : BlockBanded ι ℝ)
    (hM : M.HasUniformBlockBound) :
    lp (fun _ : Sigma ι ↦ 𝕜) 2 →L[𝕜] lp (fun _ : Sigma ι ↦ 𝕜) 2 := by
  let b := M.exists_isBandwidthLe.choose
  have hb : M.IsBandwidthLe b := M.exists_isBandwidthLe.choose_spec
  let C := hM.choose
  refine LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟨M.mulSeq ψ, memℓp_mulSeq 𝕜 hM ψ⟩
      map_add' := fun φ ψ ↦ lp.ext (M.mulSeq_add_right φ ψ)
      map_smul' := fun c ψ ↦ lp.ext (M.mulSeq_smul_right c ψ) }
    ((2 * (b : ℝ) + 1) * C) fun ψ ↦
      lp.norm_le_of_forall_sum_le (by norm_num)
        (have hC0 : 0 ≤ C := hM.choose_spec.1; by positivity)
        (sum_mulSeq_rpow_two_le 𝕜 hb hM.choose_spec.2 ψ)

/-- Definitional expansion of `Matrix.BlockBanded.toLpCLM` on sequence entries. -/
theorem toLpCLM_def (𝕜 : Type*) [RCLike 𝕜] (M : BlockBanded ι ℝ) (hM : M.HasUniformBlockBound)
    (ψ : lp (fun _ : Sigma ι ↦ 𝕜) 2) (u : Sigma ι) : (M.toLpCLM 𝕜 hM ψ) u = M.mulSeq ψ u := rfl
@[simp, grind =] theorem toLpCLM_apply (𝕜 : Type*) [RCLike 𝕜] (M : BlockBanded ι ℝ)
    (hM : M.HasUniformBlockBound) (ψ : lp (fun _ : Sigma ι ↦ 𝕜) 2) (u : Sigma ι) :
    (M.toLpCLM 𝕜 hM ψ) u = M.mulSeq ψ u := rfl

/-- Explicit operator-norm bound `‖M.toLpCLM 𝕜 hM‖ ≤ (2 * b + 1) * C`. -/
theorem norm_toLpCLM_le (𝕜 : Type*) [RCLike 𝕜] {M : BlockBanded ι ℝ}
    (hM : M.HasUniformBlockBound) {b : ℕ} (hb : M.IsBandwidthLe b) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ n m : ℕ, ∀ x : ι m → ℝ,
      ∑ i : ι n, (∑ j : ι m, M.block n m i j * x j) ^ 2 ≤ C ^ 2 * ∑ j : ι m, (x j) ^ 2) :
    ‖M.toLpCLM 𝕜 hM‖ ≤ (2 * (b : ℝ) + 1) * C :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ ↦
    lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) (sum_mulSeq_rpow_two_le 𝕜 hb hC ψ)

/-- The operator assignment `M ↦ M.toLpCLM 𝕜 _` respects multiplication. -/
theorem toLpCLM_mul (𝕜 : Type*) [RCLike 𝕜] {M N : BlockBanded ι ℝ}
    (hM : M.HasUniformBlockBound) (hN : N.HasUniformBlockBound)
    (hMN : (M * N).HasUniformBlockBound) :
    (M * N).toLpCLM 𝕜 hMN = M.toLpCLM 𝕜 hM ∘L N.toLpCLM 𝕜 hN := by
  ext ψ : 1; exact lp.ext (M.mulSeq_mul N ψ)

/-- Commuting block-banded matrices induce commuting bounded operators on `ℓ²(Sigma ι; 𝕜)`. -/
theorem toLpCLM_commute_of_commute (𝕜 : Type*) [RCLike 𝕜] {M N : BlockBanded ι ℝ}
    (hM : M.HasUniformBlockBound) (hN : N.HasUniformBlockBound) (hcomm : M * N = N * M) :
    Commute (M.toLpCLM 𝕜 hM) (N.toLpCLM 𝕜 hN) := by
  change M.toLpCLM 𝕜 hM ∘L N.toLpCLM 𝕜 hN = N.toLpCLM 𝕜 hN ∘L M.toLpCLM 𝕜 hM
  rw [← toLpCLM_mul 𝕜 hM hN (hM.mul hN), ← toLpCLM_mul 𝕜 hN hM (hN.mul hM)]
  ext ψ : 1; exact lp.ext (funext fun _ ↦ by simp [hcomm])

/-- Explicit composition commutativity `T_M ∘L T_N = T_N ∘L T_M` when `M * N = N * M`. -/
theorem toLpCLM_comp_comm (𝕜 : Type*) [RCLike 𝕜] {M N : BlockBanded ι ℝ}
    (hM : M.HasUniformBlockBound) (hN : N.HasUniformBlockBound) (hcomm : M * N = N * M) :
    M.toLpCLM 𝕜 hM ∘L N.toLpCLM 𝕜 hN = N.toLpCLM 𝕜 hN ∘L M.toLpCLM 𝕜 hM :=
  toLpCLM_commute_of_commute 𝕜 hM hN hcomm

/-- The Hilbert-space adjoint of `M.toLpCLM 𝕜 hM` is `M.transpose.toLpCLM 𝕜 hM.transpose`. -/
theorem adjoint_toLpCLM (𝕜 : Type*) [RCLike 𝕜] (M : BlockBanded ι ℝ)
    (hM : M.HasUniformBlockBound) :
    ContinuousLinearMap.adjoint (M.toLpCLM 𝕜 hM) = M.transpose.toLpCLM 𝕜 hM.transpose := by
  classical
  have hp : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  refine lp.ext_continuousLinearMap hp fun u ↦ ContinuousLinearMap.ext fun a ↦
    ext_inner_right 𝕜 fun ψ ↦ ?_
  let x := lp.single (E := fun _ : Sigma ι ↦ 𝕜) 2 u a
  have hclm : innerSL 𝕜 (ContinuousLinearMap.adjoint (M.toLpCLM 𝕜 hM) x) =
      innerSL 𝕜 (M.transpose.toLpCLM 𝕜 hM.transpose x) := by
    refine lp.ext_continuousLinearMap hp fun v ↦ ContinuousLinearMap.ext fun b ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
      innerSL_apply_apply]
    let y := lp.single (E := fun _ : Sigma ι ↦ 𝕜) 2 v b
    change ⟪ContinuousLinearMap.adjoint (M.toLpCLM 𝕜 hM) x, y⟫_𝕜 =
      ⟪M.transpose.toLpCLM 𝕜 hM.transpose x, y⟫_𝕜
    have hmul_y : M.mulSeq y u = (M u v : 𝕜) * b := by
      rw [mulSeq_def, finsum_eq_single _ v]; · simp [y]
      intro w hw; simp [y, Pi.single_eq_of_ne hw]
    have hmul_x : M.transpose.mulSeq x v = (M u v : 𝕜) * a := by
      rw [mulSeq_def, finsum_eq_single _ u]; · simp [x]
      intro w hw; simp [x, Pi.single_eq_of_ne hw]
    rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_single_left, lp.inner_single_right]
    change ⟪a, M.mulSeq y u⟫_𝕜 = ⟪M.transpose.mulSeq x v, b⟫_𝕜
    rw [hmul_y, hmul_x]; simp only [RCLike.inner_apply, map_mul, RCLike.conj_ofReal]; ring
  exact congr_arg (fun L : lp (fun _ : Sigma ι ↦ 𝕜) 2 →L[𝕜] 𝕜 ↦ L ψ) hclm

/-- Symmetric real block-banded matrices with uniform block bounds induce self-adjoint operators. -/
theorem isSelfAdjoint_toLpCLM (𝕜 : Type*) [RCLike 𝕜] {M : BlockBanded ι ℝ}
    (hM : M.HasUniformBlockBound) (hsymm : M.transpose = M) : IsSelfAdjoint (M.toLpCLM 𝕜 hM) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_toLpCLM]
  ext ψ : 1; exact lp.ext (funext fun _ ↦ by simp [hsymm])

/-- The complex spectrum of a symmetric bounded block-banded operator on `ℓ²(Sigma ι; ℂ)` equals
the image of its real spectrum. -/
theorem spectrum_complex_toLpCLM_eq_image_real {M : BlockBanded ι ℝ}
    (hM : M.HasUniformBlockBound) (hsymm : M.transpose = M) :
    spectrum ℂ (M.toLpCLM ℂ hM) = algebraMap ℝ ℂ '' spectrum ℝ (M.toLpCLM ℂ hM) :=
  (isSelfAdjoint_toLpCLM ℂ hM hsymm).spectrumRestricts.algebraMap_image.symm

/-- Every point of the complex spectrum of a symmetric bounded block-banded operator on
`ℓ²(Sigma ι; ℂ)` has zero imaginary part. -/
theorem im_eq_zero_of_mem_spectrum_toLpCLM {M : BlockBanded ι ℝ}
    (hM : M.HasUniformBlockBound) (hsymm : M.transpose = M)
    {z : ℂ} (hz : z ∈ spectrum ℂ (M.toLpCLM ℂ hM)) : z.im = 0 :=
  (isSelfAdjoint_toLpCLM ℂ hM hsymm).im_eq_zero_of_mem_spectrum hz

/-- Direct inner-product proof that any nonzero eigenvector `ψ ∈ ℓ²(Sigma ι; ℂ)` of
`M.toLpCLM ℂ hM` for a symmetric matrix `M` has a real eigenvalue `μ.im = 0`. -/
theorem im_eq_zero_of_toLpCLM_eq_smul {M : BlockBanded ι ℝ}
    (hM : M.HasUniformBlockBound) (hsymm : M.transpose = M)
    {μ : ℂ} {ψ : lp (fun _ : Sigma ι ↦ ℂ) 2} (hψ : ψ ≠ 0)
    (heig : M.toLpCLM ℂ hM ψ = μ • ψ) : μ.im = 0 := by
  have hsa := isSelfAdjoint_toLpCLM ℂ hM hsymm
  have h1 : ⟪ψ, M.toLpCLM ℂ hM ψ⟫_ℂ = μ * ⟪ψ, ψ⟫_ℂ := by rw [heig, inner_smul_right]
  have h2 : ⟪ψ, M.toLpCLM ℂ hM ψ⟫_ℂ = starRingEnd ℂ μ * ⟪ψ, ψ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hsa, heig, inner_smul_left]
  exact Complex.conj_eq_iff_im.mp
    (mul_right_cancel₀ (inner_self_ne_zero.mpr hψ) (h2.symm.trans h1))

/-- Every complex eigenvalue of `(M.toLpCLM ℂ hM).toLinearMap` for a symmetric `M` is real. -/
theorem im_eq_zero_of_hasEigenvalue_toLpCLM {M : BlockBanded ι ℝ}
    (hM : M.HasUniformBlockBound) (hsymm : M.transpose = M) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (M.toLpCLM ℂ hM).toLinearMap μ) : μ.im = 0 :=
  let ⟨_, hψ⟩ := hμ.exists_hasEigenvector
  im_eq_zero_of_toLpCLM_eq_smul hM hsymm hψ.2 hψ.apply_eq_smul

/-- The identity block-banded matrix has uniform block-norm bound `1`. -/
theorem hasUniformBlockBound_one : (1 : BlockBanded ι ℝ).HasUniformBlockBound := by
  classical
  refine ⟨1, zero_le_one, fun n m x ↦ ?_⟩; rw [one_pow, one_mul]
  rcases eq_or_ne n m with rfl | hnm
  · rw [block_one_self]; simp [Matrix.one_apply]
  · rw [block_one_of_ne hnm]; simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact Finset.sum_nonneg fun (j : ι m) _ ↦ sq_nonneg (x j)

/-- Positive witness on `Fin (n + 1)`: `(1 : BlockBanded (fun n ↦ Fin (n + 1)) ℝ)` satisfies
`HasUniformBlockBound`. -/
theorem hasUniformBlockBound_one_finSucc :
    (1 : BlockBanded (fun n ↦ Fin (n + 1)) ℝ).HasUniformBlockBound := hasUniformBlockBound_one

/-- Negative witness on `Fin (n + 1)`: `blockDiag (fun n ↦ n • 1)` does not satisfy
`HasUniformBlockBound`. -/
theorem not_hasUniformBlockBound_blockDiag_nat_smul :
    ¬ (blockDiag fun n ↦
        (n : ℝ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).HasUniformBlockBound := by
  rintro ⟨C, hC0, hC⟩; obtain ⟨n, hn⟩ := exists_nat_gt C
  let x : Fin (n + 1) → ℝ := fun k ↦ if k = 0 then 1 else 0
  have hx_sq : ∑ j : Fin (n + 1), x j ^ 2 = 1 := by
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]; · simp [x]
    · intro j _ hj0; simp [x, hj0]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hbound := hC n n x; rw [block_blockDiag_self, hx_sq, mul_one] at hbound
  let row : Fin (n + 1) → ℝ := fun i ↦
    ∑ j : Fin (n + 1), ((n : ℝ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) i j * x j
  have h0_le : row (0 : Fin (n + 1)) ^ 2 ≤ ∑ i : Fin (n + 1), row i ^ 2 :=
    Finset.single_le_sum (f := fun i : Fin (n + 1) ↦ row i ^ 2)
      (fun i _ ↦ sq_nonneg (row i)) (Finset.mem_univ (0 : Fin (n + 1)))
  have heval : row (0 : Fin (n + 1)) = (n : ℝ) := by
    dsimp [row]; rw [Finset.sum_eq_single (0 : Fin (n + 1))]; · simp [x]
    · intro j _ hj0; simp [x, hj0]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [heval] at h0_le
  have hlt : C ^ 2 < (n : ℝ) ^ 2 :=
    sq_lt_sq.mpr (by rwa [abs_of_nonneg hC0, abs_of_nonneg (Nat.cast_nonneg n)])
  linarith
end LpOperator
end BlockBanded
end Matrix
