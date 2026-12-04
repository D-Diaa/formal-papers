module

public import PaperLib.Analysis.Matrix.WeightedGeometricMean
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import PaperLib.Analysis.Matrix.BhatiaDavis
import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Loewner Interval Norm Bounds, Shift Subadditivity, and Bhatia's Hölder Continuity

For Hermitian and positive semidefinite finite matrices over an `RCLike` scalar field `𝕜`
($\mathbb{R}$ or $\mathbb{C}$), this module establishes under standard Lean axioms:

1. **Hermitian Loewner interval ↔ Euclidean operator norm**:
   `Matrix.IsHermitian.le_l2_opNorm_smul_one`, `Matrix.IsHermitian.neg_l2_opNorm_smul_one_le`,
   and `Matrix.IsHermitian.l2_opNorm_le_iff_smul_one_bounds`.
2. **Square-root Loewner monotonicity**: `Matrix.PosSemidef.sqrt_le_sqrt` (complementing
   `Matrix.PosSemidef.rpow_le_rpow_of_mem_Icc_zero_one` re-exported from
   `PaperLib.Analysis.Matrix.WeightedGeometricMean`).
3. **Shift subadditivity**: `Matrix.PosSemidef.add_smul_one_rpow_le` proving
   `(A + c • 1) ^ q ≤ A ^ q + (c ^ q) • 1` for `A.PosSemidef`, `0 ≤ c`, and `q ∈ [0, 1]`.
4. **Bhatia Theorem X.1.1 (operator-norm Hölder continuity)**:
   `Matrix.PosSemidef.l2_opNorm_rpow_sub_le` (`‖A ^ q - B ^ q‖ ≤ ‖A - B‖ ^ q`) and
   `Matrix.PosSemidef.l2_opNorm_sqrt_sub_le` (`‖CFC.sqrt A - CFC.sqrt B‖ ≤ Real.sqrt ‖A - B‖`).
5. **Sharpness and boundary witnesses (`Fin 2`)**:
   - `Matrix.sqrt_holder_equality_witness_fin_two`: sharp equality attainment for `diag(4, 0)` and
     `diag(0, 1)` across `q ∈ (0, 1]` and for `CFC.sqrt`.
   - `Matrix.sqrt_holder_noncommuting_witness_fin_two`: non-commuting `Fin 2` witness with an
     explicit rank-one projection.
   - `Matrix.not_rpow_holder_sq_fin_two`: failure of global operator-norm Hölder continuity for
     exponent `p = 2 > 1`.

## Main declarations

- `Matrix.IsHermitian.le_l2_opNorm_smul_one`,
  `Matrix.IsHermitian.neg_l2_opNorm_smul_one_le`,
  `Matrix.IsHermitian.l2_opNorm_le_iff_smul_one_bounds`.
- `Matrix.PosSemidef.sqrt_le_sqrt`, `Matrix.PosSemidef.add_smul_one_rpow_le`.
- `Matrix.PosSemidef.l2_opNorm_rpow_sub_le`, `Matrix.PosSemidef.l2_opNorm_sqrt_sub_le`.
- `Matrix.sqrt_holder_equality_witness_fin_two`,
  `Matrix.sqrt_holder_noncommuting_witness_fin_two`,
  `Matrix.not_rpow_holder_sq_fin_two`.
-/

public section

noncomputable section

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Hermitian Loewner Intervals and Euclidean Operator Norm -/

section LoewnerNormInterval

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Every Hermitian matrix `H` satisfies the upper Loewner bound `H ≤ ‖H‖ • 1` in the Euclidean
operator norm. -/
theorem IsHermitian.le_l2_opNorm_smul_one {H : Matrix n n 𝕜} (hH : H.IsHermitian) :
    H ≤ ‖H‖ • (1 : Matrix n n 𝕜) := by
  rw [hH.le_smul_one_iff_spectrum_le, hH.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  rw [hH.l2_opNorm_eq_norm_eigenvalues]
  exact (Real.le_norm_self _).trans (norm_le_pi_norm hH.eigenvalues i)

/-- Every Hermitian matrix `H` satisfies the lower Loewner bound `-(‖H‖ • 1) ≤ H` in the Euclidean
operator norm. -/
theorem IsHermitian.neg_l2_opNorm_smul_one_le {H : Matrix n n 𝕜} (hH : H.IsHermitian) :
    -(‖H‖ • (1 : Matrix n n 𝕜)) ≤ H := by
  rw [neg_le, ← norm_neg H]
  exact hH.neg.le_l2_opNorm_smul_one

/-- For a Hermitian matrix `H` and nonnegative scalar `c ≥ 0`, `‖H‖ ≤ c` in the Euclidean operator
norm if and only if `-(c • 1) ≤ H ∧ H ≤ c • 1` in the Loewner order. -/
theorem IsHermitian.l2_opNorm_le_iff_smul_one_bounds {H : Matrix n n 𝕜} (hH : H.IsHermitian)
    {c : ℝ} (hc : 0 ≤ c) :
    ‖H‖ ≤ c ↔ -(c • (1 : Matrix n n 𝕜)) ≤ H ∧ H ≤ c • (1 : Matrix n n 𝕜) := by
  constructor
  · intro hle
    have h1 : ‖H‖ • (1 : Matrix n n 𝕜) ≤ c • (1 : Matrix n n 𝕜) :=
      smul_le_smul_of_nonneg_right hle Matrix.PosSemidef.one.nonneg
    exact ⟨(neg_le_neg h1).trans hH.neg_l2_opNorm_smul_one_le,
      hH.le_l2_opNorm_smul_one.trans h1⟩
  · rintro ⟨hlo, hhi⟩
    rcases isEmpty_or_nonempty n with hne | hne
    · have hH0 : H = 0 := Matrix.ext fun i _ ↦ (IsEmpty.false i).elim
      simpa [hH0] using hc
    · rw [hH.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg hc]
      intro i
      have hi : hH.eigenvalues i ∈ spectrum ℝ H :=
        hH.spectrum_real_eq_range_eigenvalues ▸ Set.mem_range_self i
      rw [← neg_smul] at hlo
      have hlo_i := (hH.smul_one_le_iff_le_spectrum (-c)).mp hlo _ hi
      have hhi_i := (hH.le_smul_one_iff_spectrum_le c).mp hhi _ hi
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨hlo_i, hhi_i⟩

end LoewnerNormInterval

/-! ### 2. Square-Root Monotonicity, Shift Subadditivity, and Bhatia's Hölder Bound -/

section SqrtMono

/-- Section-local classical decidable equality for square-root Loewner monotonicity. -/
local instance (priority := low) instSqrtHolderDecidableEq (m : Type*) : DecidableEq m :=
  Classical.decEq m

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- Loewner monotonicity of the matrix square root: if `A.PosSemidef` and `A ≤ B`, then
`CFC.sqrt A ≤ CFC.sqrt B`. -/
theorem PosSemidef.sqrt_le_sqrt {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hab : A ≤ B) :
    CFC.sqrt A ≤ CFC.sqrt B := by
  rw [CFC.sqrt_eq_rpow, CFC.sqrt_eq_rpow]
  exact hA.rpow_le_rpow_of_mem_Icc_zero_one ⟨by norm_num, by norm_num⟩ hab

end SqrtMono

section SqrtHolderTheory

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Shift subadditivity for positive semidefinite powers on `[0, 1]`: for `q ∈ [0, 1]`,
`A.PosSemidef`, and `0 ≤ c`, `(A + c • 1) ^ q ≤ A ^ q + (c ^ q) • 1`. -/
theorem PosSemidef.add_smul_one_rpow_le {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (A + c • (1 : Matrix n n 𝕜)) ^ q ≤ A ^ q + (c ^ q) • (1 : Matrix n n 𝕜) := by
  let instAlg : NormedAlgebra ℝ (Matrix n n 𝕜) :=
    Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
  have hAc : 0 ≤ A + c • (1 : Matrix n n 𝕜) :=
    add_nonneg hA.nonneg (smul_nonneg hc Matrix.PosSemidef.one.nonneg)
  have hfin : (spectrum ℝ A).Finite := A.finite_real_spectrum
  have hshift_eq : A + c • (1 : Matrix n n 𝕜) = cfc (fun r : ℝ ↦ r + c) A := by
    rw [cfc_add_const c (fun r : ℝ ↦ r) A (hfin.continuousOn _) hA.isHermitian.isSelfAdjoint,
      cfc_id' ℝ A hA.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  have hlhs : (A + c • (1 : Matrix n n 𝕜)) ^ q = cfc (fun r : ℝ ↦ (r + c) ^ q) A := by
    rw [CFC.rpow_eq_cfc_real hAc, hshift_eq,
      ← cfc_comp' (fun r : ℝ ↦ r ^ q) (fun r : ℝ ↦ r + c) A
        ((hfin.image _).continuousOn _) (hfin.continuousOn _) hA.isHermitian.isSelfAdjoint]
  have hrhs : A ^ q + (c ^ q) • (1 : Matrix n n 𝕜) = cfc (fun r : ℝ ↦ r ^ q + c ^ q) A := by
    rw [CFC.rpow_eq_cfc_real hA.nonneg,
      cfc_add_const (c ^ q) (fun r : ℝ ↦ r ^ q) A (hfin.continuousOn _)
        hA.isHermitian.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
  rw [hlhs, hrhs]
  refine (cfc_le_iff _ _ A (hfin.continuousOn _) (hfin.continuousOn _)
    hA.isHermitian.isSelfAdjoint).mpr fun r hr ↦ ?_
  exact Real.rpow_add_le_add_rpow (spectrum_nonneg_of_nonneg hA.nonneg hr) hc hq.1 hq.2

/-- **Bhatia Theorem X.1.1 (power Hölder continuity)**: for `q ∈ [0, 1]` and positive semidefinite
matrices `A` and `B`, `‖A ^ q - B ^ q‖ ≤ ‖A - B‖ ^ q` in the Euclidean operator norm. -/
theorem PosSemidef.l2_opNorm_rpow_sub_le {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ‖A ^ q - B ^ q‖ ≤ ‖A - B‖ ^ q := by
  set c : ℝ := ‖A - B‖
  have hc : 0 ≤ c := norm_nonneg _
  have hHerm_diff : (A - B).IsHermitian := hA.isHermitian.sub hB.isHermitian
  have hAB : A ≤ B + c • (1 : Matrix n n 𝕜) :=
    sub_le_iff_le_add'.mp hHerm_diff.le_l2_opNorm_smul_one
  have hBA : B ≤ A + c • (1 : Matrix n n 𝕜) := by
    have hle : -(A - B) ≤ c • (1 : Matrix n n 𝕜) := neg_le.mp hHerm_diff.neg_l2_opNorm_smul_one_le
    rw [neg_sub] at hle
    exact sub_le_iff_le_add'.mp hle
  have h1 : A ^ q - B ^ q ≤ (c ^ q) • (1 : Matrix n n 𝕜) := by
    have hmono := hA.rpow_le_rpow_of_mem_Icc_zero_one hq hAB
    have hshift := hB.add_smul_one_rpow_le hq hc
    exact sub_le_iff_le_add'.mpr (hmono.trans (add_comm (B ^ q) _ ▸ hshift))
  have h2 : -((c ^ q) • (1 : Matrix n n 𝕜)) ≤ A ^ q - B ^ q := by
    have hmono := hB.rpow_le_rpow_of_mem_Icc_zero_one hq hBA
    have hshift := hA.add_smul_one_rpow_le hq hc
    have hle : B ^ q - A ^ q ≤ (c ^ q) • (1 : Matrix n n 𝕜) :=
      sub_le_iff_le_add'.mpr (hmono.trans (add_comm (A ^ q) _ ▸ hshift))
    rw [← neg_sub (B ^ q) (A ^ q)]
    exact neg_le_neg hle
  have hAq_herm : (A ^ q).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := A) (y := q))).isHermitian
  have hBq_herm : (B ^ q).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := B) (y := q))).isHermitian
  exact ((hAq_herm.sub hBq_herm).l2_opNorm_le_iff_smul_one_bounds
    (Real.rpow_nonneg hc q)).mpr ⟨h2, h1⟩

/-- **Bhatia Theorem X.1.1 (square-root Hölder continuity)**: for positive semidefinite matrices
`A` and `B`, `‖CFC.sqrt A - CFC.sqrt B‖ ≤ Real.sqrt ‖A - B‖` in the Euclidean operator norm. -/
theorem PosSemidef.l2_opNorm_sqrt_sub_le {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ‖CFC.sqrt A - CFC.sqrt B‖ ≤ Real.sqrt ‖A - B‖ := by
  rw [CFC.sqrt_eq_rpow, CFC.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  exact hA.l2_opNorm_rpow_sub_le ⟨by norm_num, by norm_num⟩ hB

end SqrtHolderTheory

/-! ### 3. Sharpness and Boundary Witnesses (`Fin 2`) -/

section FinTwoWitnesses

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma pi_norm_fin_two {α : Type*} [SeminormedAddCommGroup α] (v : Fin 2 → α) :
    ‖v‖ = max ‖v 0‖ ‖v 1‖ := by
  refine le_antisymm ?_ (max_le (norm_le_pi_norm v 0) (norm_le_pi_norm v 1))
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).mpr fun i ↦ ?_
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Sharpness witness for Bhatia's Hölder inequality on `Fin 2`: taking `A = diag(4, 0)` and
`B = diag(0, 1)` yields equality `‖A ^ q - B ^ q‖ = ‖A - B‖ ^ q` for all `q ∈ (0, 1]`, and in
particular `‖CFC.sqrt A - CFC.sqrt B‖ = Real.sqrt ‖A - B‖` (`2 = √4`). -/
theorem sqrt_holder_equality_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![(4 : 𝕜), 0]
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![0, (1 : 𝕜)]
    A.PosSemidef ∧ B.PosSemidef ∧ A ≠ B ∧
      ‖CFC.sqrt A - CFC.sqrt B‖ = Real.sqrt ‖A - B‖ ∧
      ∀ q ∈ Set.Ioc (0 : ℝ) 1, ‖A ^ q - B ^ q‖ = ‖A - B‖ ^ q := by
  intro A B
  have hA : A.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB : B.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hne : A ≠ B := by
    intro h
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝕜 ↦ M 0 0) h
    norm_num [A, B] at h0
  have hdiff : A - B = diagonal ![(4 : 𝕜), -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]
  have hnorm_diff : ‖A - B‖ = 4 := by
    rw [hdiff, l2_opNorm_diagonal, pi_norm_fin_two]
    norm_num
  have hrpow : ∀ q ∈ Set.Ioc (0 : ℝ) 1, ‖A ^ q - B ^ q‖ = ‖A - B‖ ^ q := by
    intro q hq
    have hA_eq : A = diagonal (fun i ↦ ((![(4 : ℝ), 0] i : ℝ) : 𝕜)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]; norm_cast
    have hB_eq : B = diagonal (fun i ↦ ((![(0 : ℝ), 1] i : ℝ) : 𝕜)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B]
    have hAq := hA_eq ▸ rpow_diagonal_ofReal (𝕜 := 𝕜)
      (fun i ↦ by fin_cases i <;> norm_num) q
    have hBq := hB_eq ▸ rpow_diagonal_ofReal (𝕜 := 𝕜)
      (fun i ↦ by fin_cases i <;> norm_num) q
    have hsub : A ^ q - B ^ q = diagonal (fun i : Fin 2 ↦
        if i = 0 then ((4 ^ q : ℝ) : 𝕜) else -1) := by
      rw [hAq, hBq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Real.zero_rpow hq.1.ne']
    rw [hsub, l2_opNorm_diagonal, pi_norm_fin_two, hnorm_diff]
    have h4q : (1 : ℝ) ≤ 4 ^ q := Real.one_le_rpow (by norm_num) hq.1.le
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, RCLike.norm_ofReal, norm_neg, norm_one,
      abs_of_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) q)]
    exact max_eq_left h4q
  have hsqrt : ‖CFC.sqrt A - CFC.sqrt B‖ = Real.sqrt ‖A - B‖ := by
    rw [CFC.sqrt_eq_rpow, CFC.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    exact hrpow (1 / 2) ⟨by norm_num, by norm_num⟩
  exact ⟨hA, hB, hne, hsqrt, hrpow⟩

/-- Non-commuting `Fin 2` witness: for `A = diag(4, 0)` and the rank-one orthogonal projection
`B = [[1 / 2, 1 / 2], [1 / 2, 1 / 2]]`, `A` and `B` do not commute, `CFC.sqrt A = diag(2, 0)`,
`CFC.sqrt B = B`, and `‖CFC.sqrt A - CFC.sqrt B‖ ≤ Real.sqrt ‖A - B‖`. -/
theorem sqrt_holder_noncommuting_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![(4 : 𝕜), 0]
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![(1 / 2 : 𝕜), 1 / 2], ![1 / 2, 1 / 2]]
    A.PosSemidef ∧ B.PosSemidef ∧ A * B ≠ B * A ∧
      CFC.sqrt A = diagonal ![(2 : 𝕜), 0] ∧ CFC.sqrt B = B ∧
      ‖CFC.sqrt A - CFC.sqrt B‖ ≤ Real.sqrt ‖A - B‖ := by
  intro A B
  have hA : A.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB_herm : B.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hB_sq : B * B = B := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hB : B.PosSemidef := by
    have h : Bᴴ * B = B := by rw [hB_herm.eq, hB_sq]
    exact h ▸ posSemidef_conjTranspose_mul_self B
  have hnc : A * B ≠ B * A := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝕜 ↦ M 0 1) h
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hsqrtA : CFC.sqrt A = diagonal ![(2 : 𝕜), 0] := by
    refine (CFC.sqrt_eq_iff A _ hA.nonneg
      (PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num).nonneg).mpr ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hsqrtB : CFC.sqrt B = B :=
    (CFC.sqrt_eq_iff B B hB.nonneg hB.nonneg).mpr hB_sq
  exact ⟨hA, hB, hnc, hsqrtA, hsqrtB, hA.l2_opNorm_sqrt_sub_le hB⟩

/-- Negative contrast showing failure of global operator-norm Hölder continuity for exponent
`p = 2 > 1`: taking `A = 2 • 1` and `B = 1` on `Fin 2` yields `‖A - B‖ = 1` while
`‖A ^ (2 : ℝ) - B ^ (2 : ℝ)‖ = 3 > 1 = ‖A - B‖ ^ (2 : ℝ)`. -/
theorem not_rpow_holder_sq_fin_two :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := 1
    A.PosSemidef ∧ B.PosSemidef ∧
      ‖A - B‖ = 1 ∧ ‖A ^ (2 : ℝ) - B ^ (2 : ℝ)‖ = 3 ∧
      ¬ (‖A ^ (2 : ℝ) - B ^ (2 : ℝ)‖ ≤ ‖A - B‖ ^ (2 : ℝ)) := by
  intro A B
  have hA : A.PosSemidef := Matrix.PosSemidef.one.smul (by norm_num)
  have hB : B.PosSemidef := Matrix.PosSemidef.one
  have hsub : A - B = 1 := by
    calc A - B = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) - (1 : ℝ) • 1 := by rw [one_smul]
      _ = (2 - 1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by rw [sub_smul]
      _ = 1 := by norm_num
  have hnorm_sub : ‖A - B‖ = 1 := by rw [hsub, l2_opNorm_one]
  have hA2 : A ^ (2 : ℝ) = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
    have hnat : A ^ (2 : ℝ) = A ^ (2 : ℕ) := by
      simpa using CFC.rpow_natCast A 2 hA.nonneg
    rw [hnat, pow_two]
    simp only [A, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have hB2 : B ^ (2 : ℝ) = 1 := CFC.one_rpow
  have hdiff2 : A ^ (2 : ℝ) - B ^ (2 : ℝ) = ((3 : ℝ) : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
    rw [hA2, hB2]
    calc (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) - 1
        = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) - (1 : ℝ) • 1 := by rw [one_smul]
      _ = (4 - 1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by rw [sub_smul]
      _ = ((3 : ℝ) : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
          rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]; norm_num
  have hnorm_diff2 : ‖A ^ (2 : ℝ) - B ^ (2 : ℝ)‖ = 3 := by
    rw [hdiff2, l2_opNorm_smul_one, RCLike.norm_ofReal]
    norm_num
  have hnot : ¬ (‖A ^ (2 : ℝ) - B ^ (2 : ℝ)‖ ≤ ‖A - B‖ ^ (2 : ℝ)) := by
    rw [hnorm_diff2, hnorm_sub]
    norm_num
  exact ⟨hA, hB, hnorm_sub, hnorm_diff2, hnot⟩

end FinTwoWitnesses

end Matrix
