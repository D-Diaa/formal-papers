module

public import PaperLib.LinearAlgebra.Matrix.HermitianPerturbation.InertiaHomotopy
public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import PaperLib.LinearAlgebra.Matrix.SymmetricInertia
public import Mathlib.Algebra.Group.Prod

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Haynsworth Inertia Additivity and Gould's Saddle-Point Theorem

This module complements `PaperLib.LinearAlgebra.Matrix.HermitianPerturbation.InertiaHomotopy`,
`PaperLib.LinearAlgebra.Matrix.SymmetricInertia`, and
`PaperLib.LinearAlgebra.Matrix.SchurComplement` with supplementary real inertia identities,
generalized (nonsymmetric-generalized-inverse and dual) Haynsworth inertia-triple additivity, and
Gould's saddle-point congruence and inertia theorem:

1. **Supplementary real matrix inertia identities**: dimension exhaustion
   `Matrix.inertia_pos_add_neg_add_zero`, signature identity `Matrix.inertia_pos_sub_neg`,
   additive block-diagonal form `Matrix.inertia_fromBlocks_zero_add`, symmetrization
   `Matrix.inertia_add_transpose`, right congruence `Matrix.inertia_congr_transpose`, hyperbolic
   evaluations (`Matrix.inertia_hyperbolicGram`, `Matrix.inertia_hyperbolicBlock`), symmetric
   radical-kernel, rank, invertibility, and definiteness characterizations
   (`Matrix.radical_toQuadraticForm'_of_isSymm`, `Matrix.inertia_zero_eq_finrank_ker`,
   `Matrix.inertia_zero_add_rank`, `Matrix.inertia_pos_add_neg_eq_rank`,
   `Matrix.inertia_zero_eq_zero_of_isUnit_det`, `Matrix.inertia_zero_eq_zero_iff_isUnit_det`,
   `Matrix.posDef_iff_isSymm_and_inertia_eq`, `Matrix.posSemidef_iff_inertia_neg_eq_zero`), and
   the spectral triple formula `Matrix.IsHermitian.inertia_eq`.
2. **Generalized and transposed Haynsworth inertia-triple additivity over `ℝ`**:
   singular-pivot `(1,1)` and `(2,2)` theorems (`Matrix.inertia_fromBlocks_of_mul_eq_transpose`,
   `Matrix.inertia_fromBlocks_of_isSymm_mul_eq`, `Matrix.inertia_fromBlocks_of_mul_eq₂₂`,
   `Matrix.inertia_fromBlocks_of_isSymm_mul_eq₂₂`) and the transposed invertible-pivot formula
   (`Matrix.inertia_fromBlocks_transpose_of_isUnit₂₂`), complementing
   `Matrix.inertia_fromBlocks_of_mul_eq`, `Matrix.inertia_fromBlocks_of_isUnit₁₁`, and
   `Matrix.inertia_fromBlocks_of_isUnit₂₂` in `PaperLib.LinearAlgebra.Matrix.SymmetricInertia`.
3. **Gould's saddle-point congruence, invertibility, inertia, and KKT partition theorems**
   (Gould 1985, Lemma 3.2): explicit block inverse and invertibility over any commutative ring
   (`Matrix.isSymm_fromBlocks_zero₂₂`, `Matrix.inv_fromBlocks_zero₂₂`,
   `Matrix.isUnit_fromBlocks_zero₂₂`), the left congruence factor `Matrix.saddleCongruenceLeft`
   and exact hyperbolic reduction over any field of characteristic different from `2`
   (`Matrix.saddleCongruenceLeft_mul_fromBlocks_mul_transpose`), the real inertia evaluations
   `Matrix.inertia_fromBlocks_zero₂₂` and `Matrix.inertia_kktPartition_eq`, and the ordered-field
   signature formulas `Matrix.signature_fromBlocks_zero₂₂` and `Matrix.signature_kktPartition_eq`.

## Main declarations

* `Matrix.inertia_pos_add_neg_add_zero`, `Matrix.inertia_pos_sub_neg`,
  `Matrix.inertia_fromBlocks_zero_add`, `Matrix.inertia_add_transpose`,
  `Matrix.inertia_congr_transpose`, `Matrix.inertia_hyperbolicGram`,
  `Matrix.inertia_hyperbolicBlock`: supplementary real matrix inertia calculus.
* `Matrix.radical_toQuadraticForm'_of_isSymm`, `Matrix.inertia_zero_eq_finrank_ker`,
  `Matrix.inertia_zero_add_rank`, `Matrix.inertia_pos_add_neg_eq_rank`,
  `Matrix.inertia_zero_eq_zero_of_isUnit_det`, `Matrix.inertia_zero_eq_zero_iff_isUnit_det`,
  `Matrix.posDef_iff_isSymm_and_inertia_eq`, `Matrix.posSemidef_iff_inertia_neg_eq_zero`,
  `Matrix.IsHermitian.inertia_eq`: symmetric kernel, rank, invertibility, definiteness, and
  spectral characterizations.
* `Matrix.inertia_fromBlocks_of_mul_eq_transpose`, `Matrix.inertia_fromBlocks_of_isSymm_mul_eq`,
  `Matrix.inertia_fromBlocks_of_mul_eq₂₂`, `Matrix.inertia_fromBlocks_of_isSymm_mul_eq₂₂`,
  `Matrix.inertia_fromBlocks_transpose_of_isUnit₂₂`: generalized and transposed Haynsworth
  inertia-triple additivity over `ℝ`.
* `Matrix.isSymm_fromBlocks_zero₂₂`, `Matrix.inv_fromBlocks_zero₂₂`,
  `Matrix.isUnit_fromBlocks_zero₂₂`, `Matrix.saddleCongruenceLeft`,
  `Matrix.saddleCongruenceLeft_def`, `Matrix.saddleCongruenceLeft_toBlocks₁₁`,
  `Matrix.saddleCongruenceLeft_toBlocks₁₂`, `Matrix.saddleCongruenceLeft_toBlocks₂₁`,
  `Matrix.saddleCongruenceLeft_toBlocks₂₂`, `Matrix.saddleCongruenceLeft_apply_inl_inl`,
  `Matrix.saddleCongruenceLeft_apply_inl_inr`, `Matrix.saddleCongruenceLeft_apply_inr_inl`,
  `Matrix.saddleCongruenceLeft_apply_inr_inr`, `Matrix.det_saddleCongruenceLeft`,
  `Matrix.isUnit_det_saddleCongruenceLeft`,
  `Matrix.saddleCongruenceLeft_mul_fromBlocks_mul_transpose`, `Matrix.inertia_fromBlocks_zero₂₂`,
  `Matrix.inertia_kktPartition_eq`, `Matrix.signature_fromBlocks_zero₂₂`,
  `Matrix.signature_kktPartition_eq`: Gould's saddle-point congruence, inertia, and signature
  theorems.
-/

public section

open Finset Module QuadraticMap

namespace Matrix

open PaperLib.Matrix (inertia inertia_def inertia_congr inertia_fromBlocks_zero)

/-! ### 1. Supplementary real matrix inertia calculus -/

section RealInertiaSupplement

variable {ι κ : Type*} [Fintype ι]

/-- The positive, negative, and zero indices of inertia of a real `ι × ι` matrix sum to
`Fintype.card ι`. -/
theorem inertia_pos_add_neg_add_zero (A : Matrix ι ι ℝ) :
    (inertia A).1 + (inertia A).2.1 + (inertia A).2.2 = Fintype.card ι := by
  classical
  simpa [inertia_def, Module.finrank_pi] using
    QuadraticForm.sigPos_add_sigNeg_add_radical (Q := A.toQuadraticForm')

/-- The signature of a real square matrix equals its positive inertia minus its negative
inertia. -/
theorem inertia_pos_sub_neg (A : Matrix ι ι ℝ) :
    A.signature = ((inertia A).1 : ℤ) - ((inertia A).2.1 : ℤ) := by
  classical
  rw [signature_def, inertia_def]

/-- Additive form of two-block diagonal inertia additivity using product addition on
`ℕ × ℕ × ℕ`. -/
theorem inertia_fromBlocks_zero_add [Fintype κ] (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) :
    inertia (fromBlocks A 0 0 B) = inertia A + inertia B :=
  inertia_fromBlocks_zero A B

/-- Symmetrizing a real square matrix via `A + Aᵀ` preserves its inertia triple. -/
@[simp]
theorem inertia_add_transpose (A : Matrix ι ι ℝ) : inertia (A + Aᵀ) = inertia A := by
  classical
  have h2pos : (0 : ℝ) < 2 := two_pos
  have h2unit : IsUnit (2 : ℝ) := two_ne_zero.isUnit
  rw [inertia_def, inertia_def, toQuadraticForm'_add_transpose,
    QuadraticForm.sigPos_smul_of_pos _ h2pos,
    QuadraticForm.sigNeg_smul_of_pos _ h2pos,
    QuadraticMap.radical_smul h2unit]

/-- **Sylvester's law of inertia (right congruence)**: replacing `A` by `Pᵀ * A * P` for a real
matrix `P` with unit determinant preserves the inertia triple. -/
theorem inertia_congr_transpose [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : IsUnit P.det)
    (A : Matrix ι ι ℝ) : inertia (Pᵀ * A * P) = inertia A := by
  have hPT : IsUnit Pᵀ.det := by rwa [det_transpose]
  simpa only [transpose_transpose] using inertia_congr hPT A

private theorem inertia_diagonal_fin_two_of_pos_neg {a b : ℝ} (ha : 0 < a) (hb : b < 0) :
    inertia (diagonal ![a, b]) = (1, 1, 0) := by
  rw [inertia_diagonal]
  have hpos : Finset.univ.filter (fun i : Fin 2 ↦ 0 < ![a, b] i) = {0} := by
    ext i
    fin_cases i <;> simp [ha, hb.asymm]
  have hneg : Finset.univ.filter (fun i : Fin 2 ↦ ![a, b] i < 0) = {1} := by
    ext i
    fin_cases i <;> simp [ha.asymm, hb]
  have hzero : Finset.univ.filter (fun i : Fin 2 ↦ ![a, b] i = 0) = ∅ := by
    ext i
    fin_cases i <;> simp [ha.ne', hb.ne]
  rw [hpos, hneg, hzero, Finset.card_singleton, Finset.card_singleton, Finset.card_empty]

/-- The `2 × 2` real hyperbolic plane Gram matrix `!![0, 1; 1, 0]` has inertia `(1, 1, 0)`. -/
@[simp]
theorem inertia_hyperbolicGram :
    inertia (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) = (1, 1, 0) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
  have hP : IsUnit P.det := by
    rw [det_fin_two_of, isUnit_iff_ne_zero]
    norm_num
  have hd : P * !![0, 1; 1, 0] * Pᵀ = diagonal ![2, -2] := by
    rw [diagonal_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [← inertia_congr hP _, hd]
  exact inertia_diagonal_fin_two_of_pos_neg two_pos (neg_lt_zero.mpr two_pos)

/-- The `2|ι| × 2|ι|` real hyperbolic block matrix `fromBlocks 0 1 1 0` has inertia
`(|ι|, |ι|, 0)`. -/
@[simp]
theorem inertia_hyperbolicBlock [DecidableEq ι] :
    inertia (fromBlocks (0 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ) 1 0) =
      (Fintype.card ι, Fintype.card ι, 0) := by
  let P : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
    fromBlocks (1 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ) (-1 : Matrix ι ι ℝ)
  have hPP : P * ((2⁻¹ : ℝ) • P) = 1 := by
    rw [Matrix.mul_smul]
    have hsq : P * P = (2 : ℝ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
      simp only [P, fromBlocks_multiply, Matrix.mul_one, Matrix.mul_neg, neg_neg,
        add_neg_cancel, ← two_smul ℝ (1 : Matrix ι ι ℝ)]
      rw [← fromBlocks_one, fromBlocks_smul, smul_zero]
    rw [hsq, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hP : IsUnit P.det := isUnit_det_of_right_inverse hPP
  let d : ι ⊕ ι → ℝ := Sum.elim (fun _ ↦ 2) (fun _ ↦ -2)
  have hd : P * fromBlocks (0 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ) 1 0 * Pᵀ = diagonal d := by
    have hPT : Pᵀ = P := by
      simp [P, fromBlocks_transpose]
    have hmul : P * fromBlocks (0 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ) 1 0 * Pᵀ =
        fromBlocks ((2 : ℝ) • (1 : Matrix ι ι ℝ)) 0 0 (-((2 : ℝ) • (1 : Matrix ι ι ℝ))) := by
      rw [hPT]
      simp only [P, fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg,
        zero_add, add_zero, neg_add_cancel, add_neg_cancel, ← two_smul ℝ (1 : Matrix ι ι ℝ)]
      congr 1
      rw [← neg_add, ← two_smul ℝ (1 : Matrix ι ι ℝ)]
    rw [hmul]
    ext (i | i) (j | j) <;>
      simp [d, diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [← inertia_congr hP _, hd, inertia_diagonal]
  have htwo_pos : (0 : ℝ) < 2 := two_pos
  have hneg_lt : -(2 : ℝ) < 0 := neg_lt_zero.mpr htwo_pos
  have hpos : Finset.univ.filter (fun x : ι ⊕ ι ↦ 0 < d x) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext (i | i) <;> simp [d, htwo_pos, hneg_lt.not_gt]
  have hneg : Finset.univ.filter (fun x : ι ⊕ ι ↦ d x < 0) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext (i | i) <;> simp [d, htwo_pos.not_gt, hneg_lt]
  have hzero : Finset.univ.filter (fun x : ι ⊕ ι ↦ d x = 0) = ∅ := by
    ext (i | i) <;> simp [d, htwo_pos.ne', hneg_lt.ne]
  rw [hpos, hneg, hzero, Finset.card_map, Finset.card_map, Finset.card_univ, Finset.card_empty]

end RealInertiaSupplement

/-! ### 2. Symmetric kernel, rank, invertibility, definiteness, and spectral formulas -/

section SymmetricKernelAndSpectral

/-- Over any field of characteristic different from `2`, the radical of the quadratic form of a
symmetric matrix coincides with the kernel of `A.mulVecLin`. -/
theorem radical_toQuadraticForm'_of_isSymm {𝕜 ι : Type*} [Field 𝕜] [NeZero (2 : 𝕜)]
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι 𝕜} (hA : A.IsSymm) :
    A.toQuadraticForm'.radical = LinearMap.ker A.mulVecLin := by
  have h2 : Invertible (2 : 𝕜) := invertibleOfNonzero (NeZero.ne (2 : 𝕜))
  have hB : (Matrix.toBilin' A).IsSymm := isSymm_toBilin'_iff_isSymm.mpr hA
  have hq : (Matrix.toBilin' A).toQuadraticMap = A.toQuadraticForm' := by
    ext x
    rw [LinearMap.BilinMap.toQuadraticMap_apply, toBilin'_apply', toQuadraticForm'_apply]
  rw [← hq, LinearMap.BilinForm.radical_toQuadraticMap (Matrix.toBilin' A) hB]
  ext x
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, toBilin'_apply',
    mulVecLin_apply]
  constructor
  · intro hx
    ext i
    have hi := hx (Pi.single i 1)
    rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_single, mul_one] at hi
    exact hi
  · intro hx y
    rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, hx, zero_dotProduct]

variable {ι : Type*} [Fintype ι]

/-- For a real symmetric matrix, the zero component `(inertia A).2.2` equals the dimension of
`LinearMap.ker A.mulVecLin`. -/
theorem inertia_zero_eq_finrank_ker {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (inertia A).2.2 = Module.finrank ℝ (LinearMap.ker A.mulVecLin) := by
  classical
  rw [inertia_def, radical_toQuadraticForm'_of_isSymm hA]

/-- Rank-nullity decomposition of a real symmetric matrix in terms of `(inertia A).2.2`:
`(inertia A).2.2 + A.rank = Fintype.card ι`. -/
theorem inertia_zero_add_rank {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (inertia A).2.2 + A.rank = Fintype.card ι := by
  rw [inertia_zero_eq_finrank_ker hA, Matrix.rank, add_comm,
    LinearMap.finrank_range_add_finrank_ker A.mulVecLin, Module.finrank_pi]

/-- For a real symmetric matrix, the positive and negative indices of inertia sum to `A.rank`. -/
theorem inertia_pos_add_neg_eq_rank {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (inertia A).1 + (inertia A).2.1 = A.rank := by
  have hsum := inertia_pos_add_neg_add_zero A
  have hrk := inertia_zero_add_rank hA
  omega

/-- An invertible real symmetric matrix (`IsUnit A.det`) has zero index of inertia `0`. -/
theorem inertia_zero_eq_zero_of_isUnit_det [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hdet : IsUnit A.det) : (inertia A).2.2 = 0 := by
  have hrk := inertia_zero_add_rank hA
  have hrank : A.rank = Fintype.card ι := rank_of_isUnit A ((isUnit_iff_isUnit_det A).mpr hdet)
  omega

/-- A real symmetric matrix has `(inertia A).2.2 = 0` if and only if `IsUnit A.det`. -/
theorem inertia_zero_eq_zero_iff_isUnit_det [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) : (inertia A).2.2 = 0 ↔ IsUnit A.det := by
  refine ⟨fun h0 ↦ ?_, inertia_zero_eq_zero_of_isUnit_det hA⟩
  have hker : LinearMap.ker A.mulVecLin = ⊥ := by
    rw [← Submodule.finrank_eq_zero (R := ℝ), ← inertia_zero_eq_finrank_ker hA, h0]
  have hinj : Function.Injective A.mulVec := by
    rw [← coe_mulVecLin]
    exact LinearMap.ker_eq_bot.mp hker
  have hunit : IsUnit A := by
    rw [← mulVec_injective_iff_isUnit]
    exact hinj
  exact (isUnit_iff_isUnit_det A).mp hunit

/-- A real square matrix is positive definite if and only if it is symmetric and its inertia triple
is `(Fintype.card ι, 0, 0)`. -/
theorem posDef_iff_isSymm_and_inertia_eq {A : Matrix ι ι ℝ} :
    A.PosDef ↔ A.IsSymm ∧ inertia A = (Fintype.card ι, 0, 0) :=
  ⟨fun hA ↦
      let hS := isHermitian_iff_isSymm.mp hA.isHermitian
      ⟨hS, (posDef_iff_inertia_eq hS).mp hA⟩,
   fun ⟨hS, hin⟩ ↦ (posDef_iff_inertia_eq hS).mpr hin⟩

/-- A real square matrix is positive semidefinite if and only if it is symmetric and its negative
index of inertia is `0`. -/
theorem posSemidef_iff_inertia_neg_eq_zero {A : Matrix ι ι ℝ} :
    A.PosSemidef ↔ A.IsSymm ∧ (inertia A).2.1 = 0 := by
  classical
  rw [posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm, inertia_def]
  simp only [star_trivial, ← toQuadraticForm'_apply,
    QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero]

/-- **Spectral eigenvalue-count triple formula**: for a real symmetric (`IsHermitian`) matrix `A`,
`inertia A` equals the triple of multiplicities of strictly positive, strictly negative, and zero
eigenvalues of `A`. -/
theorem IsHermitian.inertia_eq [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    inertia A =
      (#{i | 0 < hA.eigenvalues i}, #{i | hA.eigenvalues i < 0},
        #{i | hA.eigenvalues i = 0}) := by
  let U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU_unit : IsUnit U := Unitary.isUnit_coe
  have hU : IsUnit U.det := (isUnit_iff_isUnit_det U).mp hU_unit
  have hspec : Uᵀ * A * U = diagonal hA.eigenvalues := by
    have hconj := hA.conjStarAlgAut_star_eigenvectorUnitary
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.comp_def] using hconj
  rw [← inertia_congr_transpose hU A, hspec, inertia_diagonal]

end SymmetricKernelAndSpectral

/-! ### 3. Generalized and classical Haynsworth inertia-triple additivity over `ℝ` -/

section HaynsworthInertiaTriple

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Generalized singular-pivot Haynsworth inertia-triple additivity** (without symmetry on `G`):
over `ℝ`, if `A` is symmetric and `A * G * B = B`, then
`inertia (fromBlocks A B Bᵀ D) = inertia A + inertia (D - Bᵀ * Gᵀ * B)`. -/
theorem inertia_fromBlocks_of_mul_eq_transpose {A G : Matrix m m ℝ} {B : Matrix m n ℝ}
    (D : Matrix n n ℝ) (hA : A.IsSymm) (hB : A * G * B = B) :
    inertia (fromBlocks A B Bᵀ D) = inertia A + inertia (D - Bᵀ * Gᵀ * B) := by
  classical
  let P : Matrix (m ⊕ n) (m ⊕ n) ℝ := blockLowerShear (-(Bᵀ * Gᵀ))
  have hP : IsUnit P.det := by
    rw [det_blockLowerShear]
    exact isUnit_one
  have hPT : Pᵀ = blockUpperShear (-(G * B)) := by
    rw [transpose_blockLowerShear, transpose_neg, transpose_mul, transpose_transpose,
      transpose_transpose]
  have hC : Bᵀ * Gᵀ * A = Bᵀ := by
    have ht := congrArg Matrix.transpose hB
    simpa [transpose_mul, hA.eq, Matrix.mul_assoc] using ht
  have hAGB : A * (G * B) = B := by rwa [← Matrix.mul_assoc]
  have hcongr : P * fromBlocks A B Bᵀ D * Pᵀ = fromBlocks A 0 0 (D - Bᵀ * Gᵀ * B) := by
    rw [blockLowerShear_mul_fromBlocks_of_mul_eq B D hC, hPT, blockUpperShear_def,
      fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, neg_zero, zero_add, add_zero,
      Matrix.mul_neg, hAGB, neg_add_cancel, genSchurComplement₁₁_def]
  rw [← inertia_congr hP (fromBlocks A B Bᵀ D), hcongr, inertia_fromBlocks_zero_add]

/-- Generalized Haynsworth inertia-triple additivity for a symmetric generalized inverse `G`:
if `A` and `G` are symmetric and `A * G * B = B`, then
`inertia (fromBlocks A B Bᵀ D) = inertia A + inertia (D - Bᵀ * G * B)`. -/
theorem inertia_fromBlocks_of_isSymm_mul_eq {A G : Matrix m m ℝ} {B : Matrix m n ℝ}
    (D : Matrix n n ℝ) (hA : A.IsSymm) (hG : G.IsSymm) (hB : A * G * B = B) :
    inertia (fromBlocks A B Bᵀ D) = inertia A + inertia (D - Bᵀ * G * B) := by
  have h := inertia_fromBlocks_of_mul_eq_transpose D hA hB
  rwa [hG.eq] at h

/-- Dual `(2,2)` generalized Haynsworth inertia-triple additivity: if `D` is symmetric and
`D * H * Bᵀ = Bᵀ`, then
`inertia (fromBlocks A B Bᵀ D) = inertia D + inertia (A - B * Hᵀ * Bᵀ)`. -/
theorem inertia_fromBlocks_of_mul_eq₂₂ (A : Matrix m m ℝ) {B : Matrix m n ℝ}
    {D H : Matrix n n ℝ} (hD : D.IsSymm) (hB : D * H * Bᵀ = Bᵀ) :
    inertia (fromBlocks A B Bᵀ D) = inertia D + inertia (A - B * Hᵀ * Bᵀ) := by
  have hre : (fromBlocks D Bᵀ (Bᵀ)ᵀ A).submatrix (Equiv.sumComm n m).symm
      (Equiv.sumComm n m).symm = fromBlocks A B Bᵀ D := by
    rw [Equiv.sumComm_symm, Equiv.sumComm_apply, fromBlocks_submatrix_sum_swap_sum_swap,
      transpose_transpose]
  rw [← hre, inertia_submatrix_equiv_self (Equiv.sumComm n m),
    inertia_fromBlocks_of_mul_eq_transpose A hD hB, transpose_transpose]

/-- Dual `(2,2)` generalized Haynsworth inertia-triple additivity for a symmetric generalized
inverse `H`: if `D` and `H` are symmetric and `D * H * Bᵀ = Bᵀ`, then
`inertia (fromBlocks A B Bᵀ D) = inertia D + inertia (A - B * H * Bᵀ)`. -/
theorem inertia_fromBlocks_of_isSymm_mul_eq₂₂ (A : Matrix m m ℝ) {B : Matrix m n ℝ}
    {D H : Matrix n n ℝ} (hD : D.IsSymm) (hH : H.IsSymm) (hB : D * H * Bᵀ = Bᵀ) :
    inertia (fromBlocks A B Bᵀ D) = inertia D + inertia (A - B * H * Bᵀ) := by
  have h := inertia_fromBlocks_of_mul_eq₂₂ A hD hB
  rwa [hH.eq] at h

/-- Transposed off-diagonal variant of `(2,2)` **classical Haynsworth inertia-triple additivity**:
for `C` symmetric and invertible and `B : Matrix n m ℝ`,
`inertia (fromBlocks A Bᵀ B C) = inertia C + inertia (A - Bᵀ * C⁻¹ * B)`. -/
theorem inertia_fromBlocks_transpose_of_isUnit₂₂ [DecidableEq n] (A : Matrix m m ℝ)
    (B : Matrix n m ℝ) {C : Matrix n n ℝ} (hC : C.IsSymm) (hu : IsUnit C) :
    inertia (fromBlocks A Bᵀ B C) = inertia C + inertia (A - Bᵀ * C⁻¹ * B) := by
  have h := inertia_fromBlocks_of_isUnit₂₂ A (B := Bᵀ) hC hu
  rw [transpose_transpose] at h
  rw [h]
  exact Prod.ext (Nat.add_comm _ _) (Prod.ext (Nat.add_comm _ _) (Nat.add_comm _ _))

end HaynsworthInertiaTriple

/-! ### 4. Gould's saddle-point congruence, invertibility, inertia, and signature theorems -/

section GouldSaddleCommRing

variable {R n : Type*} [CommRing R]

/-- Symmetry of a saddle-point block matrix `fromBlocks W Jᵀ J 0` when `W` is symmetric. -/
theorem isSymm_fromBlocks_zero₂₂ {W : Matrix n n R} (hW : W.IsSymm) (J : Matrix n n R) :
    (fromBlocks W Jᵀ J 0).IsSymm := by
  change (fromBlocks W Jᵀ J 0)ᵀ = fromBlocks W Jᵀ J 0
  rw [fromBlocks_transpose, hW.eq, transpose_transpose, transpose_zero]

variable [Fintype n] [DecidableEq n]

private theorem fromBlocks_zero₂₂_mul_inv_eq_one (W : Matrix n n R) {J : Matrix n n R}
    (hJ : IsUnit J) :
    fromBlocks W Jᵀ J 0 * fromBlocks 0 J⁻¹ (J⁻¹)ᵀ (-((J⁻¹)ᵀ * W * J⁻¹)) = 1 := by
  have hJdet : IsUnit J.det := (isUnit_iff_isUnit_det J).mp hJ
  have hJTdet : IsUnit Jᵀ.det := by rwa [det_transpose]
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, neg_zero, zero_add, add_zero,
    transpose_nonsing_inv, mul_nonsing_inv _ hJTdet, mul_nonsing_inv _ hJdet, Matrix.mul_neg]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hJTdet, one_mul,
    add_neg_cancel, fromBlocks_one]

/-- Explicit inverse of a saddle-point matrix `fromBlocks W Jᵀ J 0` over any commutative ring when
`J` is a unit: `fromBlocks 0 J⁻¹ (J⁻¹)ᵀ (-((J⁻¹)ᵀ * W * J⁻¹))`. -/
theorem inv_fromBlocks_zero₂₂ (W : Matrix n n R) {J : Matrix n n R} (hJ : IsUnit J) :
    (fromBlocks W Jᵀ J 0)⁻¹ = fromBlocks 0 J⁻¹ (J⁻¹)ᵀ (-((J⁻¹)ᵀ * W * J⁻¹)) :=
  Matrix.inv_eq_right_inv (fromBlocks_zero₂₂_mul_inv_eq_one W hJ)

/-- Over any commutative ring, a saddle-point matrix `fromBlocks W Jᵀ J 0` is a unit whenever
`J` is a unit. -/
theorem isUnit_fromBlocks_zero₂₂ (W : Matrix n n R) {J : Matrix n n R} (hJ : IsUnit J) :
    IsUnit (fromBlocks W Jᵀ J 0) :=
  (isUnit_iff_isUnit_det _).mpr
    (isUnit_det_of_right_inverse (fromBlocks_zero₂₂_mul_inv_eq_one W hJ))

end GouldSaddleCommRing

section GouldSaddleCongruence

variable {𝕜 n : Type*} [Field 𝕜] [Fintype n] [DecidableEq n]

/-- Left congruence matrix `fromBlocks 1 (-(2 : 𝕜)⁻¹ • (W * J⁻¹)) 0 J⁻¹` reducing a symmetric
saddle-point matrix `fromBlocks W Jᵀ J 0` to the hyperbolic block `fromBlocks 0 1 1 0`
(Gould 1985, Lemma 3.2). -/
noncomputable def saddleCongruenceLeft (W J : Matrix n n 𝕜) : Matrix (n ⊕ n) (n ⊕ n) 𝕜 :=
  fromBlocks 1 (-(2 : 𝕜)⁻¹ • (W * J⁻¹)) 0 J⁻¹

/-- Definitional formula for `Matrix.saddleCongruenceLeft`. -/
theorem saddleCongruenceLeft_def (W J : Matrix n n 𝕜) :
    saddleCongruenceLeft W J = fromBlocks 1 (-(2 : 𝕜)⁻¹ • (W * J⁻¹)) 0 J⁻¹ := by
  rfl

/-- Top-left block of `Matrix.saddleCongruenceLeft W J`. -/
@[simp, grind =]
theorem saddleCongruenceLeft_toBlocks₁₁ (W J : Matrix n n 𝕜) :
    (saddleCongruenceLeft W J).toBlocks₁₁ = 1 := by
  rfl

/-- Top-right block of `Matrix.saddleCongruenceLeft W J`. -/
@[simp, grind =]
theorem saddleCongruenceLeft_toBlocks₁₂ (W J : Matrix n n 𝕜) :
    (saddleCongruenceLeft W J).toBlocks₁₂ = -((2 : 𝕜)⁻¹ • (W * J⁻¹)) := by
  rw [saddleCongruenceLeft_def, toBlocks_fromBlocks₁₂, neg_smul]

/-- Bottom-left block of `Matrix.saddleCongruenceLeft W J`. -/
@[simp, grind =]
theorem saddleCongruenceLeft_toBlocks₂₁ (W J : Matrix n n 𝕜) :
    (saddleCongruenceLeft W J).toBlocks₂₁ = 0 := by
  rfl

/-- Bottom-right block of `Matrix.saddleCongruenceLeft W J`. -/
@[simp, grind =]
theorem saddleCongruenceLeft_toBlocks₂₂ (W J : Matrix n n 𝕜) :
    (saddleCongruenceLeft W J).toBlocks₂₂ = J⁻¹ := by
  rfl

/-- Top-left block entry evaluation of `Matrix.saddleCongruenceLeft W J`. -/
@[simp, grind =]
theorem saddleCongruenceLeft_apply_inl_inl (W J : Matrix n n 𝕜) (i j : n) :
    saddleCongruenceLeft W J (Sum.inl i) (Sum.inl j) = (1 : Matrix n n 𝕜) i j := by
  rfl

/-- Top-right block entry evaluation of `Matrix.saddleCongruenceLeft W J`. -/
@[simp, grind =]
theorem saddleCongruenceLeft_apply_inl_inr (W J : Matrix n n 𝕜) (i j : n) :
    saddleCongruenceLeft W J (Sum.inl i) (Sum.inr j) = -((2 : 𝕜)⁻¹ * (W * J⁻¹) i j) := by
  simp only [saddleCongruenceLeft_def, fromBlocks_apply₁₂, neg_smul, Matrix.neg_apply,
    Matrix.smul_apply, smul_eq_mul]

/-- Bottom-left block entry evaluation of `Matrix.saddleCongruenceLeft W J`. -/
@[simp, grind =]
theorem saddleCongruenceLeft_apply_inr_inl (W J : Matrix n n 𝕜) (i j : n) :
    saddleCongruenceLeft W J (Sum.inr i) (Sum.inl j) = 0 := by
  rfl

/-- Bottom-right block entry evaluation of `Matrix.saddleCongruenceLeft W J`. -/
@[simp, grind =]
theorem saddleCongruenceLeft_apply_inr_inr (W J : Matrix n n 𝕜) (i j : n) :
    saddleCongruenceLeft W J (Sum.inr i) (Sum.inr j) = J⁻¹ i j := by
  rfl

/-- Determinant of `Matrix.saddleCongruenceLeft W J`: equals `J.det⁻¹`. -/
@[simp, grind =]
theorem det_saddleCongruenceLeft (W J : Matrix n n 𝕜) :
    (saddleCongruenceLeft W J).det = J.det⁻¹ := by
  rw [saddleCongruenceLeft_def, det_fromBlocks_zero₂₁, det_one, one_mul, det_nonsing_inv,
    Ring.inverse_eq_inv']

/-- When `J` is a unit, `Matrix.saddleCongruenceLeft W J` has unit determinant. -/
theorem isUnit_det_saddleCongruenceLeft (W : Matrix n n 𝕜) {J : Matrix n n 𝕜} (hJ : IsUnit J) :
    IsUnit (saddleCongruenceLeft W J).det := by
  rw [det_saddleCongruenceLeft]
  exact ((isUnit_iff_isUnit_det J).mp hJ).inv

/-- **Gould's congruence identity** (Gould 1985, Lemma 3.2): over any field of characteristic
different from `2`, if `W` is symmetric and `J` is a unit, then `saddleCongruenceLeft W J`
congruently transforms `fromBlocks W Jᵀ J 0` into `fromBlocks 0 1 1 0`. -/
theorem saddleCongruenceLeft_mul_fromBlocks_mul_transpose [NeZero (2 : 𝕜)]
    {W J : Matrix n n 𝕜} (hW : W.IsSymm) (hJ : IsUnit J) :
    saddleCongruenceLeft W J * fromBlocks W Jᵀ J 0 * (saddleCongruenceLeft W J)ᵀ =
      fromBlocks (0 : Matrix n n 𝕜) 1 1 0 := by
  have hJdet : IsUnit J.det := (isUnit_iff_isUnit_det J).mp hJ
  have hJJinv : J⁻¹ * J = 1 := nonsing_inv_mul J hJdet
  have hJT : Jᵀ * (J⁻¹)ᵀ = 1 := by
    rw [← transpose_mul, hJJinv, transpose_one]
  have hhalf : (1 : 𝕜) - (2 : 𝕜)⁻¹ = (2 : 𝕜)⁻¹ := by
    have h2 : (2 : 𝕜) ≠ 0 := NeZero.ne (2 : 𝕜)
    apply eq_of_sub_eq_zero
    calc
      (1 : 𝕜) - (2 : 𝕜)⁻¹ - (2 : 𝕜)⁻¹ = 1 - (2 * (2 : 𝕜)⁻¹) := by ring
      _ = 0 := by rw [mul_inv_cancel₀ h2, sub_self]
  have hleft : saddleCongruenceLeft W J * fromBlocks W Jᵀ J 0 =
      fromBlocks ((2 : 𝕜)⁻¹ • W) Jᵀ 1 0 := by
    rw [saddleCongruenceLeft_def, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]
    rw [smul_mul_assoc, Matrix.mul_assoc, hJJinv, Matrix.mul_one, neg_smul, ← sub_eq_add_neg]
    conv_lhs =>
      arg 1
      arg 1
      rw [← one_smul 𝕜 W]
    rw [← sub_smul, hhalf]
  rw [hleft, saddleCongruenceLeft_def, fromBlocks_transpose, transpose_one, transpose_zero,
    transpose_smul, transpose_mul, hW.eq, fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.one_mul, Matrix.zero_mul, smul_zero, neg_zero,
    zero_add, add_zero, hJT, neg_smul, Matrix.mul_neg, Matrix.mul_smul, ← Matrix.mul_assoc,
    add_neg_cancel]

end GouldSaddleCongruence

section GouldSaddleInertiaReal

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Gould's saddle-point inertia theorem** (Gould 1985, Lemma 3.2): over `ℝ`, if `W` is
symmetric and `J` is a unit, then `fromBlocks W Jᵀ J 0` has inertia
`(Fintype.card n, Fintype.card n, 0)`. -/
theorem inertia_fromBlocks_zero₂₂ {W J : Matrix n n ℝ} (hW : W.IsSymm) (hJ : IsUnit J) :
    inertia (fromBlocks W Jᵀ J 0) = (Fintype.card n, Fintype.card n, 0) := by
  rw [← inertia_congr (isUnit_det_saddleCongruenceLeft W hJ) (fromBlocks W Jᵀ J 0),
    saddleCongruenceLeft_mul_fromBlocks_mul_transpose hW hJ, inertia_hyperbolicBlock]

/-- **KKT partition inertia formula** over `ℝ` combining Gould's saddle-point theorem and
Haynsworth additivity: for any `A : Matrix m m ℝ`, `B : Matrix (n ⊕ n) m ℝ`, symmetric `W`, and
unit `J`, `inertia (fromBlocks A Bᵀ B K) = (|n|, |n|, 0) + inertia (A - Bᵀ * K⁻¹ * B)` where
`K = fromBlocks W Jᵀ J 0`. -/
theorem inertia_kktPartition_eq (A : Matrix m m ℝ) (B : Matrix (n ⊕ n) m ℝ)
    {W J : Matrix n n ℝ} (hW : W.IsSymm) (hJ : IsUnit J) :
    inertia (fromBlocks A Bᵀ B (fromBlocks W Jᵀ J 0)) =
      (Fintype.card n, Fintype.card n, 0) +
        inertia (A - Bᵀ * (fromBlocks W Jᵀ J 0)⁻¹ * B) := by
  rw [inertia_fromBlocks_transpose_of_isUnit₂₂ A B (isSymm_fromBlocks_zero₂₂ hW J)
    (isUnit_fromBlocks_zero₂₂ W hJ), inertia_fromBlocks_zero₂₂ hW hJ]

end GouldSaddleInertiaReal

section GouldSaddleSignature

variable {𝕜 m n : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [Fintype m] [Fintype n] [DecidableEq n]

/-- Over a strictly linearly ordered field, if `W` is symmetric and `J` is a unit, then the
saddle-point matrix `fromBlocks W Jᵀ J 0` has signature `0`. -/
theorem signature_fromBlocks_zero₂₂ {W J : Matrix n n 𝕜} (hW : W.IsSymm) (hJ : IsUnit J) :
    signature (fromBlocks W Jᵀ J 0) = 0 := by
  rw [← signature_congr (isUnit_det_saddleCongruenceLeft W hJ) (fromBlocks W Jᵀ J 0),
    saddleCongruenceLeft_mul_fromBlocks_mul_transpose hW hJ]
  let P : Matrix (n ⊕ n) (n ⊕ n) 𝕜 :=
    fromBlocks (1 : Matrix n n 𝕜) (1 : Matrix n n 𝕜) (1 : Matrix n n 𝕜) (-1 : Matrix n n 𝕜)
  have hPP : P * ((2⁻¹ : 𝕜) • P) = 1 := by
    rw [Matrix.mul_smul]
    have hsq : P * P = (2 : 𝕜) • (1 : Matrix (n ⊕ n) (n ⊕ n) 𝕜) := by
      simp only [P, fromBlocks_multiply, Matrix.mul_one, Matrix.mul_neg, neg_neg,
        add_neg_cancel, ← two_smul 𝕜 (1 : Matrix n n 𝕜)]
      rw [← fromBlocks_one, fromBlocks_smul, smul_zero]
    rw [hsq, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hP : IsUnit P.det := isUnit_det_of_right_inverse hPP
  have hPT : Pᵀ = P := by
    simp [P, fromBlocks_transpose]
  have hmul : P * fromBlocks (0 : Matrix n n 𝕜) (1 : Matrix n n 𝕜) 1 0 * Pᵀ =
      fromBlocks ((2 : 𝕜) • (1 : Matrix n n 𝕜)) 0 0 (-((2 : 𝕜) • (1 : Matrix n n 𝕜))) := by
    rw [hPT]
    simp only [P, fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg,
      zero_add, add_zero, neg_add_cancel, add_neg_cancel, ← two_smul 𝕜 (1 : Matrix n n 𝕜)]
    congr 1
    rw [← neg_add, ← two_smul 𝕜 (1 : Matrix n n 𝕜)]
  rw [← signature_congr hP _, hmul, signature_fromBlocks_zero, signature_neg, add_neg_cancel]

/-- **KKT partition signature formula**: over any strictly linearly ordered field, for `W`
symmetric and `J` a unit, the signature of `fromBlocks A Bᵀ B (fromBlocks W Jᵀ J 0)` equals the
signature of the Schur complement `A - Bᵀ * (fromBlocks W Jᵀ J 0)⁻¹ * B`. -/
theorem signature_kktPartition_eq (A : Matrix m m 𝕜) (B : Matrix (n ⊕ n) m 𝕜)
    {W J : Matrix n n 𝕜} (hW : W.IsSymm) (hJ : IsUnit J) :
    signature (fromBlocks A Bᵀ B (fromBlocks W Jᵀ J 0)) =
      signature (A - Bᵀ * (fromBlocks W Jᵀ J 0)⁻¹ * B) := by
  have h := signature_fromBlocks_of_isUnit₂₂ A Bᵀ (isSymm_fromBlocks_zero₂₂ hW J)
    (isUnit_fromBlocks_zero₂₂ W hJ)
  rw [transpose_transpose, signature_fromBlocks_zero₂₂ hW hJ, zero_add] at h
  exact h

end GouldSaddleSignature

end Matrix
