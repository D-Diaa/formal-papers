module

public import PaperLib.RingTheory.GeneralizedInverse.Cline
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.Endomorphism.AscentDescent
import PaperLib.LinearAlgebra.Matrix.MoorePenrose
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Matrix Drazin Inverses, Minimal Polynomials, Cline's Formula, and Core–Nilpotent Splitting

Specializations of the algebraic Drazin inverse (`Drazin`, `Cline`) and finite-index
ascent/descent splitting (`AscentDescent`) to square and rectangular matrices:

1. **Equivalence, similarity, and permutation invariance**: invariance under `Matrix.submatrix`,
   unit conjugation `U * A * ↑U⁻¹`, and permutation similarity over any semiring `R`.
2. **Universal matrix Drazin invertibility over fields**: `IsDrazinInvertible A` and
   `drazinIndex A ≤ Fintype.card n` over any field `K`, with index-`0`/`1`/power criteria.
3. **Minimal polynomial characterization**: `drazinIndex A = (minpoly K A).rootMultiplicity 0`,
   `IsUnit A ↔ (minpoly K A).coeff 0 ≠ 0`, and closed-form polynomial formula.
4. **Rectangular Cline's formula & full-rank Cline**: `drazinInverse (F * G) = F *
   drazinInverse (G * F) ^ 2 * G`, `|ind(F * G) - ind(G * F)| ≤ 1`,
   `X ^ drazinIndex (G * F) * minpoly K (F * G) = X ^ drazinIndex (F * G) * minpoly K (G * F)`, and
   full-rank `IsGroupInvertible (F * G) ↔ IsUnit (G * F)` with inverse `F * (G * F)⁻¹ ^ 2 * G`.
5. **Core–nilpotent decomposition**: similarity to `fromBlocks C 0 0 N` with `C` a unit and
   `N ^ drazinIndex A = 0` (`N ^ (drazinIndex A - 1) ≠ 0` when `¬ IsUnit A`), plus converse.
6. **Witnesses and sharpness**: `Fin 1` unit witness and `Fin 3` index-`2` witness over `ℚ`.

## Main declarations

- `Matrix.isDrazinInverseOf_submatrix_iff`, `Matrix.IsDrazinInverseOf.submatrix`,
  `Matrix.isDrazinInvertible_submatrix_iff`, `Matrix.isGroupInvertible_submatrix_iff`,
  `Matrix.drazinIndex_submatrix_equiv`, `Matrix.drazinInverse_submatrix_equiv`,
  `Matrix.isDrazinInverseOf_conj_iff`, `Matrix.isDrazinInvertible_conj_iff`,
  `Matrix.isGroupInvertible_conj_iff`, `Matrix.drazinIndex_units_conj`,
  `Matrix.drazinInverse_units_conj`,
  `Matrix.isDrazinInverseOf_permMatrix_mul_permMatrix_iff`,
  `Matrix.isDrazinInvertible_permMatrix_mul_permMatrix_iff`,
  `Matrix.isGroupInvertible_permMatrix_mul_permMatrix_iff`,
  `Matrix.drazinIndex_permMatrix_mul_permMatrix`, `Matrix.drazinInverse_permMatrix_mul_permMatrix`,
  `Matrix.drazinInverse_permMatrix_mul_permMatrix_eq_submatrix`.
- `Matrix.isDrazinInvertible_of_field`,
  `Matrix.drazinIndex_le_fintypeCard`, `Matrix.drazinIndex_eq_zero_iff_isUnit_of_field`,
  `Matrix.one_le_drazinIndex_iff_not_isUnit`,
  `Matrix.isGroupInvertible_iff_drazinIndex_le_one_of_field`,
  `Matrix.drazinInverse_eq_pow_mul_pow_succ_of_le`,
  `Matrix.drazinIndex_eq_iff_isGroupInvertible_pow`,
  `Matrix.isDrazinInverseOf_of_pow_mul_aeval_eq_zero`,
  `Matrix.drazinIndex_le_of_pow_mul_aeval_eq_zero`,
  `Matrix.drazinInverse_eq_of_pow_mul_aeval_eq_zero`,
  `Matrix.drazinIndex_eq_succ_of_pow_mul_aeval_eq_zero`,
  `Matrix.drazinIndex_eq_minpoly_rootMultiplicity_zero`,
  `Matrix.isUnit_iff_not_isRoot_zero_minpoly`,
  `Matrix.isUnit_iff_coeff_zero_minpoly_ne_zero`, `Matrix.minpoly_eq_X_pow_mul_of_drazinIndex`,
  `Matrix.minpoly_eq_of_pow_mul_aeval_eq_zero`, `Matrix.drazinInverse_eq_of_minpoly`.
- `Matrix.IsDrazinInverseOf.mul_swap_rect`, `Matrix.isDrazinInvertible_mul_comm_rect`,
  `Matrix.drazinInverse_mul_rect`, `Matrix.drazinIndex_mul_le_succ_rect`,
  `Matrix.intAbs_drazinIndex_mul_sub_le_one_rect`,
  `Matrix.isGroupInvertible_mul_iff_isUnit_of_left_inv_of_right_inv_rect`,
  `Matrix.aeval_mul_X_mul_eq_mul_aeval_mul`, `Matrix.IsUnit.drazinInverse_mul_eq`,
  `Matrix.minpoly_mul_dvd_X_mul_minpoly`, `Matrix.divByMonic_minpoly_mul_eq`,
  `Matrix.X_pow_drazinIndex_mul_minpoly_eq`, `Matrix.isGroupInvertible_mul_iff_isUnit_of_full_rank`.
- `Matrix.drazinInverse_of_coreNilpotent`, `Matrix.drazinIndex_of_coreNilpotent`,
  `Matrix.exists_coreNilpotent_decomposition`,
  `Matrix.exists_coreNilpotent_decomposition_of_not_isUnit`.
- `Matrix.isGroupInvertible_one_pow_one_and_drazinIndex_fin_one_ne_one`,
  `Matrix.drazinWitnessThree`, `Matrix.drazinWitnessThree_def`,
  `Matrix.not_isUnit_drazinWitnessThree`, `Matrix.not_isNilpotent_drazinWitnessThree`,
  `Matrix.drazinIndex_drazinWitnessThree`, `Matrix.drazinInverse_drazinWitnessThree`.
-/

public section

namespace Matrix

/-! ### 1. Equivalence, similarity, and permutation invariance -/

private lemma reindexRingEquiv_symm_eq_submatrix {m n R : Type*} [Semiring R] [Fintype m]
    [Fintype n] (e : m ≃ n) (M : Matrix n n R) :
    reindexRingEquiv R e.symm M = M.submatrix e e := by ext i j; simp

section EquivalenceAndSimilarity

variable {m n R : Type*} [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private def conjRingEquiv (U : (Matrix n n R)ˣ) : Matrix n n R ≃+* Matrix n n R where
  toFun M := (U : Matrix n n R) * M * (↑U⁻¹ : Matrix n n R)
  invFun M := (↑U⁻¹ : Matrix n n R) * M * (U : Matrix n n R)
  left_inv M := by
    simp only [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
    rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  right_inv M := by
    simp only [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  map_mul' M N := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (↑U⁻¹ : Matrix n n R) (U : Matrix n n R), ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.one_mul]
  map_add' M N := by rw [Matrix.mul_add, Matrix.add_mul]

private def permMatrixUnit (σ : Equiv.Perm n) : (Matrix n n R)ˣ where
  val := σ.permMatrix R
  inv := σ⁻¹.permMatrix R
  val_inv := by rw [← permMatrix_mul, inv_mul_cancel, permMatrix_one]
  inv_val := by rw [← permMatrix_mul, mul_inv_cancel, permMatrix_one]

private lemma permMatrix_mul_mul_inv_permMatrix (σ : Equiv.Perm n) (A : Matrix n n R) :
    σ.permMatrix R * A * σ⁻¹.permMatrix R = A.submatrix σ σ := by
  rw [Matrix.mul_assoc, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
    submatrix_submatrix]
  rfl

/-- Reindexing rows and columns of a square matrix along `e : m ≃ n` preserves and reflects
`IsDrazinInverseOf` over any semiring `R`. -/
theorem isDrazinInverseOf_submatrix_iff (e : m ≃ n) {A : Matrix n n R} {X : Matrix m m R}
    {k : ℕ} :
  IsDrazinInverseOf (A.submatrix e e) X k ↔ IsDrazinInverseOf A (X.submatrix e.symm e.symm) k := by
  have hX : reindexRingEquiv R e.symm (X.submatrix e.symm e.symm) = X := by ext i j; simp
  have h := isDrazinInverseOf_map_iff_of_injective (f := reindexRingEquiv R e.symm)
    (a := A) (x := X.submatrix e.symm e.symm) (k := k) (reindexRingEquiv R e.symm).injective
  rwa [reindexRingEquiv_symm_eq_submatrix, hX] at h

/-- Transporting an index-`k` Drazin inverse along `e : m ≃ n` over any semiring `R`. -/
theorem IsDrazinInverseOf.submatrix {A X : Matrix n n R} {k : ℕ}
    (h : IsDrazinInverseOf A X k) (e : m ≃ n) :
    IsDrazinInverseOf (A.submatrix e e) (X.submatrix e e) k := by
  refine (isDrazinInverseOf_submatrix_iff e).mpr ?_
  simpa only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] using h

/-- Existence of a Drazin inverse is invariant under `Matrix.submatrix e e` over `R`. -/
theorem isDrazinInvertible_submatrix_iff (e : m ≃ n) (A : Matrix n n R) :
    IsDrazinInvertible (A.submatrix e e) ↔ IsDrazinInvertible A := by
  rw [← reindexRingEquiv_symm_eq_submatrix]
  exact (reindexRingEquiv R e.symm).isDrazinInvertible_iff

/-- Group invertibility is invariant under `Matrix.submatrix e e` over any semiring `R`. -/
theorem isGroupInvertible_submatrix_iff (e : m ≃ n) (A : Matrix n n R) :
    IsGroupInvertible (A.submatrix e e) ↔ IsGroupInvertible A :=
  ⟨fun ⟨X, hX⟩ ↦ ⟨X.submatrix e.symm e.symm, (isDrazinInverseOf_submatrix_iff e).mp hX⟩,
    fun ⟨X, hX⟩ ↦ ⟨X.submatrix e e, IsDrazinInverseOf.submatrix hX e⟩⟩

/-- The Drazin index is invariant under `Matrix.submatrix e e` over any semiring `R`. -/
theorem drazinIndex_submatrix_equiv (e : m ≃ n) (A : Matrix n n R) :
    drazinIndex (A.submatrix e e) = drazinIndex A := by
  rw [← reindexRingEquiv_symm_eq_submatrix]
  exact (reindexRingEquiv R e.symm).drazinIndex_apply A

/-- Over any semiring `R`, `drazinInverse (A.submatrix e e) = (drazinInverse A).submatrix e e`. -/
theorem drazinInverse_submatrix_equiv (e : m ≃ n) (A : Matrix n n R) :
    drazinInverse (A.submatrix e e) = (drazinInverse A).submatrix e e := by
  rw [← reindexRingEquiv_symm_eq_submatrix e A,
    ← reindexRingEquiv_symm_eq_submatrix e (drazinInverse A)]
  exact ((reindexRingEquiv R e.symm).map_drazinInverse A).symm

/-- Conjugation by `U : (Matrix n n R)ˣ` preserves and reflects `IsDrazinInverseOf`. -/
theorem isDrazinInverseOf_conj_iff (U : (Matrix n n R)ˣ) {A X : Matrix n n R} {k : ℕ} :
    IsDrazinInverseOf ((U : Matrix n n R) * A * (↑U⁻¹ : Matrix n n R))
      ((U : Matrix n n R) * X * (↑U⁻¹ : Matrix n n R)) k ↔ IsDrazinInverseOf A X k :=
  isDrazinInverseOf_map_iff_of_injective (f := conjRingEquiv U) (a := A) (x := X) (k := k)
    (conjRingEquiv U).injective

/-- Drazin invertibility is invariant under similarity by `U : (Matrix n n R)ˣ`. -/
theorem isDrazinInvertible_conj_iff (U : (Matrix n n R)ˣ) (A : Matrix n n R) :
    IsDrazinInvertible ((U : Matrix n n R) * A * (↑U⁻¹ : Matrix n n R)) ↔ IsDrazinInvertible A :=
  (conjRingEquiv U).isDrazinInvertible_iff

/-- Group invertibility is invariant under similarity by `U : (Matrix n n R)ˣ`. -/
theorem isGroupInvertible_conj_iff (U : (Matrix n n R)ˣ) (A : Matrix n n R) :
    IsGroupInvertible ((U : Matrix n n R) * A * (↑U⁻¹ : Matrix n n R)) ↔ IsGroupInvertible A :=
  ⟨fun h ↦ by
    have h' : IsGroupInvertible ((conjRingEquiv U).symm ((conjRingEquiv U) A)) :=
      IsGroupInvertible.map (conjRingEquiv U).symm.toMonoidHom h
    rwa [RingEquiv.symm_apply_apply] at h',
    fun h ↦ IsGroupInvertible.map (conjRingEquiv U).toMonoidHom h⟩

/-- The Drazin index is invariant under similarity by `U : (Matrix n n R)ˣ`. -/
theorem drazinIndex_units_conj (U : (Matrix n n R)ˣ) (A : Matrix n n R) :
    drazinIndex ((U : Matrix n n R) * A * (↑U⁻¹ : Matrix n n R)) = drazinIndex A :=
  (conjRingEquiv U).drazinIndex_apply A

/-- Over any semiring `R` and matrix unit `U : (Matrix n n R)ˣ`,
`drazinInverse (U * A * ↑U⁻¹) = U * drazinInverse A * ↑U⁻¹`. -/
theorem drazinInverse_units_conj (U : (Matrix n n R)ˣ) (A : Matrix n n R) :
    drazinInverse ((U : Matrix n n R) * A * (↑U⁻¹ : Matrix n n R)) =
      (U : Matrix n n R) * drazinInverse A * (↑U⁻¹ : Matrix n n R) :=
  ((conjRingEquiv U).map_drazinInverse A).symm

/-- Permutation similarity preserves and reflects `IsDrazinInverseOf` over any semiring `R`. -/
theorem isDrazinInverseOf_permMatrix_mul_permMatrix_iff (σ : Equiv.Perm n)
    {A X : Matrix n n R} {k : ℕ} :
    IsDrazinInverseOf (σ.permMatrix R * A * σ⁻¹.permMatrix R)
      (σ.permMatrix R * X * σ⁻¹.permMatrix R) k ↔ IsDrazinInverseOf A X k :=
  isDrazinInverseOf_conj_iff (permMatrixUnit σ)

/-- Drazin invertibility is invariant under permutation similarity over any semiring `R`. -/
theorem isDrazinInvertible_permMatrix_mul_permMatrix_iff (σ : Equiv.Perm n) (A : Matrix n n R) :
    IsDrazinInvertible (σ.permMatrix R * A * σ⁻¹.permMatrix R) ↔ IsDrazinInvertible A :=
  isDrazinInvertible_conj_iff (permMatrixUnit σ) A

/-- Group invertibility is invariant under permutation similarity over any semiring `R`. -/
theorem isGroupInvertible_permMatrix_mul_permMatrix_iff (σ : Equiv.Perm n) (A : Matrix n n R) :
    IsGroupInvertible (σ.permMatrix R * A * σ⁻¹.permMatrix R) ↔ IsGroupInvertible A :=
  isGroupInvertible_conj_iff (permMatrixUnit σ) A

/-- The Drazin index is invariant under permutation similarity over any semiring `R`. -/
theorem drazinIndex_permMatrix_mul_permMatrix (σ : Equiv.Perm n) (A : Matrix n n R) :
    drazinIndex (σ.permMatrix R * A * σ⁻¹.permMatrix R) = drazinIndex A :=
  drazinIndex_units_conj (permMatrixUnit σ) A

/-- Over any semiring `R`, `drazinInverse (σ.permMatrix R * A * σ⁻¹.permMatrix R) =
σ.permMatrix R * drazinInverse A * σ⁻¹.permMatrix R`. -/
theorem drazinInverse_permMatrix_mul_permMatrix (σ : Equiv.Perm n) (A : Matrix n n R) :
    drazinInverse (σ.permMatrix R * A * σ⁻¹.permMatrix R) =
      σ.permMatrix R * drazinInverse A * σ⁻¹.permMatrix R :=
  drazinInverse_units_conj (permMatrixUnit σ) A

/-- `submatrix` form of permutation-similarity invariance for `drazinInverse`. -/
theorem drazinInverse_permMatrix_mul_permMatrix_eq_submatrix (σ : Equiv.Perm n)
    (A : Matrix n n R) :
    drazinInverse (σ.permMatrix R * A * σ⁻¹.permMatrix R) = (drazinInverse A).submatrix σ σ := by
  rw [permMatrix_mul_mul_inv_permMatrix, drazinInverse_submatrix_equiv]

end EquivalenceAndSimilarity

/-! ### 2. Universal matrix Drazin invertibility over an arbitrary field -/

section FieldDrazin

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Every square matrix over an arbitrary field `K` is Drazin invertible. -/
theorem isDrazinInvertible_of_field (A : Matrix n n K) : IsDrazinInvertible A :=
  (Matrix.toLinAlgEquiv' : Matrix n n K ≃ₐ[K] _).toRingEquiv.isDrazinInvertible_iff.mp
    (Module.End.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mpr
      ⟨Module.End.hasFiniteAscent_of_isNoetherian _,
        Module.End.hasFiniteDescent_of_isArtinian _⟩)

private lemma isDrazinInverseOf_drazinInverse (A : Matrix n n K) :
    IsDrazinInverseOf A (drazinInverse A) (drazinIndex A) :=
  (isDrazinInvertible_of_field A).isDrazinInverseOf_drazinInverse

/-- Over any field `K`, the Drazin index of an `n × n` matrix is at most `Fintype.card n`. -/
theorem drazinIndex_le_fintypeCard (A : Matrix n n K) : drazinIndex A ≤ Fintype.card n := by
  rw [← (Matrix.toLinAlgEquiv' : Matrix n n K ≃ₐ[K] _).toRingEquiv.drazinIndex_apply A]
  change drazinIndex (Matrix.toLinAlgEquiv' A) ≤ Fintype.card n
  rw [Module.End.drazinIndex_eq_toNat_ascent
    ((isDrazinInvertible_of_field A).map (Matrix.toLinAlgEquiv' : Matrix n n K ≃ₐ[K] _)),
    ← Module.finrank_fintype_fun_eq_card K]
  exact Module.End.toNat_ascent_le_finrank _

/-- Over any field `K`, `drazinIndex A = 0 ↔ IsUnit A`. -/
theorem drazinIndex_eq_zero_iff_isUnit_of_field (A : Matrix n n K) :
    drazinIndex A = 0 ↔ IsUnit A :=
  (isDrazinInvertible_of_field A).drazinIndex_eq_zero_iff_isUnit

/-- Over any field `K`, `1 ≤ drazinIndex A ↔ ¬ IsUnit A`. -/
theorem one_le_drazinIndex_iff_not_isUnit (A : Matrix n n K) : 1 ≤ drazinIndex A ↔ ¬ IsUnit A :=
  (isDrazinInvertible_of_field A).one_le_drazinIndex_iff_not_isUnit

/-- Over any field `K`, `IsGroupInvertible A ↔ drazinIndex A ≤ 1`. -/
theorem isGroupInvertible_iff_drazinIndex_le_one_of_field (A : Matrix n n K) :
    IsGroupInvertible A ↔ drazinIndex A ≤ 1 := by
  simpa only [pow_one] using
    (isDrazinInvertible_of_field A).isGroupInvertible_pow_iff (m := 1) le_rfl

/-- Over any field `K`, `drazinIndex A ≤ k` and `A ^ (k + 1) * X = A ^ k` imply
`drazinInverse A = A ^ k * X ^ (k + 1)` without assuming `A * X = X * A`. -/
theorem drazinInverse_eq_pow_mul_pow_succ_of_le {A X : Matrix n n K} {k : ℕ}
    (hk : drazinIndex A ≤ k) (hx : A ^ (k + 1) * X = A ^ k) :
    drazinInverse A = A ^ k * X ^ (k + 1) :=
  (isDrazinInvertible_of_field A).drazinInverse_eq_pow_mul_pow_succ hk hx

/-- Over any field `K`, if `¬ IsUnit A`, then `drazinIndex A = k` iff `0 < k`,
`IsGroupInvertible (A ^ k)`, and `¬ IsGroupInvertible (A ^ i)` for `0 < i < k`. -/
theorem drazinIndex_eq_iff_isGroupInvertible_pow {A : Matrix n n K} (hnu : ¬ IsUnit A) {k : ℕ} :
    drazinIndex A = k ↔
      0 < k ∧ IsGroupInvertible (A ^ k) ∧ ∀ i, 0 < i → i < k → ¬ IsGroupInvertible (A ^ i) :=
  (isDrazinInvertible_of_field A).drazinIndex_eq_iff_isGroupInvertible_pow hnu

end FieldDrazin

/-! ### 3. Minimal polynomial characterization and closed-form polynomial formula -/

section MinpolyDrazin

open Polynomial

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

private lemma isDrazinInverseOf_of_commute_pow_succ_mul {M : Type*} [Monoid M] {a x : M}
    {k : ℕ} (hc : Commute a x) (hx : a ^ (k + 1) * x = a ^ k) :
    IsDrazinInverseOf a (a ^ k * x ^ (k + 1)) k := by
  have hpow : ∀ j : ℕ, a ^ (k + j) * x ^ j = a ^ k := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, pow_succ' a (k + j), pow_succ x j]
      calc a * a ^ (k + j) * (x ^ j * x) = a * (a ^ (k + j) * x ^ j) * x := by
            simp only [mul_assoc]
        _ = a * a ^ k * x := by rw [ih]
        _ = a ^ k := by rw [← pow_succ' a k, hx]
  have hy_pow : a ^ (k + 1) * (a ^ k * x ^ (k + 1)) = a ^ k := by
    rw [← mul_assoc, ← pow_add, add_comm (k + 1) k]; exact hpow (k + 1)
  have hcomm : Commute a (a ^ k * x ^ (k + 1)) :=
    ((Commute.refl a).pow_right k).mul_right (hc.pow_right (k + 1))
  refine isDrazinInverseOf_iff_pow_succ_mul.mpr ⟨hcomm, ?_, hy_pow⟩
  have hcx : x ^ (k + 1) * (a ^ k * x ^ (k + 1)) = (a ^ k * x ^ (k + 1)) * x ^ (k + 1) :=
    (((hc.pow_right (k + 1)).pow_left k).mul_left (Commute.refl _)).symm.eq
  calc (a ^ k * x ^ (k + 1)) * a * (a ^ k * x ^ (k + 1))
      = a ^ k * (x ^ (k + 1) * a) * (a ^ k * x ^ (k + 1)) := by simp only [mul_assoc]
    _ = a ^ k * (a * x ^ (k + 1)) * (a ^ k * x ^ (k + 1)) := by rw [(hc.symm.pow_left (k + 1)).eq]
    _ = a ^ (k + 1) * (x ^ (k + 1) * (a ^ k * x ^ (k + 1))) := by
        rw [← mul_assoc (a ^ k) a, ← pow_succ a k, mul_assoc]
    _ = (a ^ (k + 1) * (a ^ k * x ^ (k + 1))) * x ^ (k + 1) := by rw [hcx, ← mul_assoc]
    _ = a ^ k * x ^ (k + 1) := by rw [hy_pow]

/-- If `g : K[X]` has `g.eval 0 ≠ 0` and `A ^ k * aeval A g = 0`, then
`A ^ k * ((-(g.eval 0)⁻¹) • aeval A g.divX) ^ (k + 1)` is an index-`k` Drazin inverse of `A`. -/
theorem isDrazinInverseOf_of_pow_mul_aeval_eq_zero {A : Matrix n n K} {g : K[X]}
    (hg : g.eval 0 ≠ 0) {k : ℕ} (hA : A ^ k * aeval A g = 0) :
    IsDrazinInverseOf A (A ^ k * ((-(g.eval 0)⁻¹) • aeval A g.divX) ^ (k + 1)) k := by
  let c : K := -(g.eval 0)⁻¹
  have hpoly : X ^ (k + 1) * g.divX + C (g.eval 0) * X ^ k = X ^ k * g := by
    rw [pow_succ, mul_assoc, ← coeff_zero_eq_eval_zero, mul_comm (C _) (X ^ k), ← mul_add,
      X_mul_divX_add]
  have haeval := congrArg (aeval A) hpoly
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, hA] at haeval
  rw [← Algebra.smul_def] at haeval
  have hmul : A ^ (k + 1) * aeval A g.divX = -(g.eval 0) • A ^ k := by
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left haeval
  have hpow : A ^ (k + 1) * (c • aeval A g.divX) = A ^ k := by
    rw [Matrix.mul_smul, hmul, smul_smul]; simp [c, hg]
  have hc : Commute A (aeval A g.divX) := by
    have h := (Commute.all (X : K[X]) g.divX).map (aeval A)
    rwa [aeval_X] at h
  exact isDrazinInverseOf_of_commute_pow_succ_mul (hc.smul_right c) hpow

/-- If `g : K[X]` has `g.eval 0 ≠ 0` and `A ^ k * aeval A g = 0`, then `drazinIndex A ≤ k`. -/
theorem drazinIndex_le_of_pow_mul_aeval_eq_zero {A : Matrix n n K} {g : K[X]}
    (hg : g.eval 0 ≠ 0) {k : ℕ} (hA : A ^ k * aeval A g = 0) : drazinIndex A ≤ k :=
  (isDrazinInverseOf_of_pow_mul_aeval_eq_zero hg hA).drazinIndex_le

/-- If `g : K[X]` has `g.eval 0 ≠ 0` and `A ^ k * aeval A g = 0`, then
`drazinInverse A = A ^ k * ((-(g.eval 0)⁻¹) • aeval A g.divX) ^ (k + 1)`. -/
theorem drazinInverse_eq_of_pow_mul_aeval_eq_zero {A : Matrix n n K} {g : K[X]}
    (hg : g.eval 0 ≠ 0) {k : ℕ} (hA : A ^ k * aeval A g = 0) :
    drazinInverse A = A ^ k * ((-(g.eval 0)⁻¹) • aeval A g.divX) ^ (k + 1) :=
  (isDrazinInverseOf_of_pow_mul_aeval_eq_zero hg hA).eq_drazinInverse.symm

/-- If `g : K[X]` has `g.eval 0 ≠ 0`, `A ^ (k + 1) * aeval A g = 0`, and `A ^ k * aeval A g ≠ 0`,
then `drazinIndex A = k + 1`. -/
theorem drazinIndex_eq_succ_of_pow_mul_aeval_eq_zero {A : Matrix n n K} {g : K[X]}
    (hg : g.eval 0 ≠ 0) {k : ℕ} (hA : A ^ (k + 1) * aeval A g = 0)
    (hA_ne : A ^ k * aeval A g ≠ 0) : drazinIndex A = k + 1 := by
  refine le_antisymm (drazinIndex_le_of_pow_mul_aeval_eq_zero hg hA) ?_
  by_contra! hlt
  have hpow : drazinInverse A * A ^ (k + 1) = A ^ k :=
    (isDrazinInverseOf_drazinInverse A).mul_pow_succ_eq_pow (Nat.lt_succ_iff.mp hlt)
  exact hA_ne (by rw [← hpow, Matrix.mul_assoc, hA, Matrix.mul_zero])

/-- **Minimal-polynomial index formula**: over any field `K`, `drazinIndex A` equals the
multiplicity of `0` as a root of `minpoly K A`. -/
theorem drazinIndex_eq_minpoly_rootMultiplicity_zero (A : Matrix n n K) :
    drazinIndex A = (minpoly K A).rootMultiplicity 0 := by
  set μ := minpoly K A
  set m := μ.rootMultiplicity 0
  set g := μ /ₘ X ^ m
  have hμ_ne : μ ≠ 0 := minpoly.ne_zero (Matrix.isIntegral A)
  have hμ_mon : μ.Monic := minpoly.monic (Matrix.isIntegral A)
  have hfac : X ^ m * g = μ := by
    simpa only [C_0, sub_zero] using pow_mul_divByMonic_rootMultiplicity_eq μ 0
  have hg0 : g.eval 0 ≠ 0 := by
    simpa only [C_0, sub_zero] using eval_divByMonic_pow_rootMultiplicity_ne_zero (p := μ) 0 hμ_ne
  have hg_mon : g.Monic := Monic.of_mul_monic_left (monic_X_pow m) (hfac.symm ▸ hμ_mon)
  have hA_zero : A ^ m * aeval A g = 0 := by
    calc A ^ m * aeval A g = aeval A (X ^ m * g) := by simp
      _ = aeval A μ := by rw [hfac]
      _ = 0 := minpoly.aeval K A
  refine le_antisymm (drazinIndex_le_of_pow_mul_aeval_eq_zero hg0 hA_zero) ?_
  by_contra! hlt
  have hm_pos : 1 ≤ m := by omega
  have hle : drazinIndex A ≤ m - 1 := by omega
  have hpow : drazinInverse A * A ^ m = A ^ (m - 1) := by
    have h1 := (isDrazinInverseOf_drazinInverse A).mul_pow_succ_eq_pow hle
    rwa [Nat.sub_add_cancel hm_pos] at h1
  let q : K[X] := X ^ (m - 1) * g
  have hq_aeval : aeval A q = 0 := by
    simp only [q, map_mul, map_pow, aeval_X]
    rw [← hpow, Matrix.mul_assoc, hA_zero, Matrix.mul_zero]
  have hnat_le : μ.natDegree ≤ q.natDegree :=
    natDegree_le_natDegree (minpoly.min K A ((monic_X_pow (m - 1)).mul hg_mon) hq_aeval)
  have hq_deg : q.natDegree = (m - 1) + g.natDegree := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hg_mon.ne_zero, natDegree_X_pow]
  have hμ_deg : μ.natDegree = m + g.natDegree := by
    rw [← hfac, natDegree_mul (pow_ne_zero _ X_ne_zero) hg_mon.ne_zero, natDegree_X_pow]
  omega

/-- Over any field `K`, `A` is a unit if and only if `0` is not a root of `minpoly K A`. -/
theorem isUnit_iff_not_isRoot_zero_minpoly (A : Matrix n n K) :
    IsUnit A ↔ ¬ (minpoly K A).IsRoot 0 := by
  rw [← drazinIndex_eq_zero_iff_isUnit_of_field, drazinIndex_eq_minpoly_rootMultiplicity_zero,
    rootMultiplicity_eq_zero_iff]
  have hne : minpoly K A ≠ 0 := minpoly.ne_zero (Matrix.isIntegral A)
  exact ⟨fun h hr ↦ hne (h hr), fun h hr ↦ absurd hr h⟩

/-- Over any field `K`, `A` is a unit iff `(minpoly K A).coeff 0 ≠ 0`. -/
theorem isUnit_iff_coeff_zero_minpoly_ne_zero (A : Matrix n n K) :
    IsUnit A ↔ (minpoly K A).coeff 0 ≠ 0 := by
  rw [isUnit_iff_not_isRoot_zero_minpoly, IsRoot.def, coeff_zero_eq_eval_zero]

/-- Factorization of `minpoly K A` at `drazinIndex A` over any field `K`. -/
theorem minpoly_eq_X_pow_mul_of_drazinIndex (A : Matrix n n K) :
    minpoly K A = X ^ drazinIndex A * (minpoly K A /ₘ X ^ drazinIndex A) := by
  rw [drazinIndex_eq_minpoly_rootMultiplicity_zero A]
  simpa only [C_0, sub_zero] using (pow_mul_divByMonic_rootMultiplicity_eq (minpoly K A) 0).symm

/-- Reconstructing `minpoly K A` from a minimal annihilator `A ^ k * aeval A g = 0` with
`g.eval 0 ≠ 0` and minimal degree. -/
theorem minpoly_eq_of_pow_mul_aeval_eq_zero {A : Matrix n n K} {g : K[X]}
    (hg_mon : g.Monic) (hg0 : g.eval 0 ≠ 0) {k : ℕ} (hk : A ^ k * aeval A g = 0)
    (hprev : k = 0 ∨ A ^ (k - 1) * aeval A g ≠ 0)
    (hmin : ∀ q : K[X], q ≠ 0 → A ^ k * aeval A q = 0 → g.degree ≤ q.degree) :
    minpoly K A = X ^ k * g := by
  have hd : drazinIndex A = k := by
    rcases k with _ | k
    · exact Nat.eq_zero_of_le_zero (drazinIndex_le_of_pow_mul_aeval_eq_zero hg0 hk)
    · refine drazinIndex_eq_succ_of_pow_mul_aeval_eq_zero hg0 hk ?_
      rcases hprev with h0 | hne
      · omega
      · simpa only [Nat.add_sub_cancel] using hne
  set h : K[X] := minpoly K A /ₘ X ^ k
  have hfac : minpoly K A = X ^ k * h := by
    simpa only [hd] using minpoly_eq_X_pow_mul_of_drazinIndex A
  have hdvd : X ^ k * h ∣ X ^ k * g := by
    rw [← hfac]; exact minpoly.dvd K A (by simpa only [map_mul, map_pow, aeval_X] using hk)
  have h_dvd_g : h ∣ g := (mul_dvd_mul_iff_left (pow_ne_zero k X_ne_zero)).mp hdvd
  have hh_ne : h ≠ 0 := fun h0 ↦
    minpoly.ne_zero (Matrix.isIntegral A) (by rw [hfac, h0, mul_zero])
  have hh_aeval : A ^ k * aeval A h = 0 := by
    have h0 := minpoly.aeval K A; rwa [hfac, map_mul, map_pow, aeval_X] at h0
  have hh_mon : h.Monic :=
    Monic.of_mul_monic_left (monic_X_pow k) (hfac ▸ minpoly.monic (Matrix.isIntegral A))
  rw [hfac, ← eq_of_monic_of_dvd_of_natDegree_le hh_mon hg_mon h_dvd_g
    (natDegree_le_natDegree (hmin h hh_ne hh_aeval))]

/-- Closed-form minimal-polynomial formula for `drazinInverse A` over any field `K`. -/
theorem drazinInverse_eq_of_minpoly (A : Matrix n n K) :
    let g := minpoly K A /ₘ X ^ drazinIndex A
    drazinInverse A =
      A ^ drazinIndex A * ((-(g.eval 0)⁻¹) • aeval A g.divX) ^ (drazinIndex A + 1) := by
  intro g
  have hg0 : g.eval 0 ≠ 0 := by
    dsimp only [g]; rw [drazinIndex_eq_minpoly_rootMultiplicity_zero A]
    simpa only [C_0, sub_zero] using eval_divByMonic_pow_rootMultiplicity_ne_zero
      (p := minpoly K A) 0 (minpoly.ne_zero (Matrix.isIntegral A))
  have hA : A ^ drazinIndex A * aeval A g = 0 := by
    have h0 := minpoly.aeval K A
    rwa [minpoly_eq_X_pow_mul_of_drazinIndex A, map_mul, map_pow, aeval_X] at h0
  exact drazinInverse_eq_of_pow_mul_aeval_eq_zero hg0 hA

end MinpolyDrazin

/-! ### 4. Rectangular Cline's formula, minimal-polynomial intertwining, and full-rank Cline -/

section RectangularClineSemiring

variable {m r R : Type*} [Semiring R] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]

private lemma pow_mul_eq_mul_pow_rect (F : Matrix m r R) (G : Matrix r m R) (k : ℕ) :
    (F * G) ^ k * F = F * (G * F) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (F * G) ^ (k + 1) * F = ((F * G) ^ k * F) * (G * F) := by
          rw [pow_succ]; simp only [Matrix.mul_assoc]
      _ = F * (G * F) ^ (k + 1) := by rw [ih, Matrix.mul_assoc, ← pow_succ]

/-- **Rectangular Cline's formula at the index-`k` relation**: over any semiring `R`, if `y` is
an index-`k` Drazin inverse of `G * F`, then `F * y ^ 2 * G` is an index-`(k + 1)` Drazin inverse
of `F * G`. -/
theorem IsDrazinInverseOf.mul_swap_rect {F : Matrix m r R} {G : Matrix r m R} {y : Matrix r r R}
    {k : ℕ} (h : IsDrazinInverseOf (G * F) y k) :
    IsDrazinInverseOf (F * G) (F * y ^ 2 * G) (k + 1) := by
  have hleft : (F * G) * (F * y ^ 2 * G) = F * y * G := by
    calc (F * G) * (F * y ^ 2 * G) = F * (((G * F) * y) * y) * G := by
          rw [sq]; simp only [Matrix.mul_assoc]
      _ = F * (y * (G * F) * y) * G := by rw [h.1.eq]
      _ = F * y * G := by rw [h.2.1]
  have hright : (F * y ^ 2 * G) * (F * G) = F * y * G := by
    calc (F * y ^ 2 * G) * (F * G) = F * (y * (y * (G * F))) * G := by
          rw [sq]; simp only [Matrix.mul_assoc]
      _ = F * (y * ((G * F) * y)) * G := by rw [h.1.symm.eq]
      _ = F * (y * (G * F) * y) * G := by simp only [Matrix.mul_assoc]
      _ = F * y * G := by rw [h.2.1]
  refine isDrazinInverseOf_iff.mpr ⟨hleft.trans hright.symm, ?_, ?_⟩
  · calc (F * y ^ 2 * G) * (F * G) * (F * y ^ 2 * G)
        = (F * y * G) * (F * y ^ 2 * G) := by rw [hright]
      _ = F * ((y * (G * F) * y) * y) * G := by rw [sq]; simp only [Matrix.mul_assoc]
      _ = F * y ^ 2 * G := by rw [h.2.1, ← sq]
  · calc (F * G) ^ (k + 1) * (F * y ^ 2 * G) * (F * G)
        = ((F * G) ^ k * F * G) * (F * y * G) := by
          rw [Matrix.mul_assoc, hright, pow_succ]; simp only [Matrix.mul_assoc]
      _ = F * ((G * F) ^ (k + 1) * y) * G := by
          rw [pow_mul_eq_mul_pow_rect, pow_succ]; simp only [Matrix.mul_assoc]
      _ = F * (G * F) ^ k * G := by rw [h.pow_succ_mul_eq_pow le_rfl]
      _ = (F * G) ^ (k + 1) := by
          rw [← pow_mul_eq_mul_pow_rect, pow_succ]; simp only [Matrix.mul_assoc]

/-- Over any semiring `R` and rectangular `F : Matrix m r R`, `G : Matrix r m R`,
`IsDrazinInvertible (F * G) ↔ IsDrazinInvertible (G * F)`. -/
theorem isDrazinInvertible_mul_comm_rect (F : Matrix m r R) (G : Matrix r m R) :
    IsDrazinInvertible (F * G) ↔ IsDrazinInvertible (G * F) :=
  ⟨fun ⟨y, k, hy⟩ ↦ ⟨G * y ^ 2 * F, k + 1, IsDrazinInverseOf.mul_swap_rect hy⟩,
    fun ⟨y, k, hy⟩ ↦ ⟨F * y ^ 2 * G, k + 1, IsDrazinInverseOf.mul_swap_rect hy⟩⟩

/-- **Unconditional rectangular Cline formula**: over any semiring `R`,
`drazinInverse (F * G) = F * drazinInverse (G * F) ^ 2 * G`. -/
theorem drazinInverse_mul_rect (F : Matrix m r R) (G : Matrix r m R) :
    drazinInverse (F * G) = F * drazinInverse (G * F) ^ 2 * G := by
  by_cases h : IsDrazinInvertible (G * F)
  · exact (IsDrazinInverseOf.mul_swap_rect h.isDrazinInverseOf_drazinInverse).eq_drazinInverse.symm
  · have h' : ¬ IsDrazinInvertible (F * G) := mt (isDrazinInvertible_mul_comm_rect F G).mp h
    rw [drazinInverse_eq_zero_of_not_isDrazinInvertible h',
      drazinInverse_eq_zero_of_not_isDrazinInvertible h, sq, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.zero_mul]

/-- Over any semiring `R`, if `IsDrazinInvertible (G * F)`, then
`drazinIndex (F * G) ≤ drazinIndex (G * F) + 1`. -/
theorem drazinIndex_mul_le_succ_rect {F : Matrix m r R} {G : Matrix r m R}
    (h : IsDrazinInvertible (G * F)) : drazinIndex (F * G) ≤ drazinIndex (G * F) + 1 := by
  rcases h.exists_isDrazinInverseOf_drazinIndex with ⟨y, hy⟩
  exact (IsDrazinInverseOf.mul_swap_rect hy).drazinIndex_le

/-- **Rectangular Cline index-gap inequality**: over any semiring `R`, if
`IsDrazinInvertible (F * G)`, then
`Int.natAbs ((drazinIndex (F * G) : ℤ) - drazinIndex (G * F)) ≤ 1`. -/
theorem intAbs_drazinIndex_mul_sub_le_one_rect {F : Matrix m r R} {G : Matrix r m R}
    (h : IsDrazinInvertible (F * G)) :
    Int.natAbs ((drazinIndex (F * G) : ℤ) - drazinIndex (G * F)) ≤ 1 := by
  have h1 := drazinIndex_mul_le_succ_rect ((isDrazinInvertible_mul_comm_rect F G).mp h)
  have h2 := drazinIndex_mul_le_succ_rect h
  omega

/-- **Split-factor group-invertibility criterion (rectangular Cline's theorem)** over any
semiring `R`: if `L * F = 1` and `G * R₀ = 1`, then `IsGroupInvertible (F * G) ↔ IsUnit (G * F)`. -/
theorem isGroupInvertible_mul_iff_isUnit_of_left_inv_of_right_inv_rect
    {F : Matrix m r R} {G : Matrix r m R} {L : Matrix r m R} {R₀ : Matrix m r R}
    (hL : L * F = 1) (hR : G * R₀ = 1) :
    IsGroupInvertible (F * G) ↔ IsUnit (G * F) := by
  refine ⟨fun h ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · rcases isGroupInvertible_iff.mp h with ⟨X, hX⟩
    have hX1 : (F * G) ^ 2 * X = F * G := by
      simpa only [pow_one] using hX.pow_succ_mul_eq_pow le_rfl
    have hX2 : X * (F * G) ^ 2 = F * G := by
      simpa only [pow_one] using hX.mul_pow_succ_eq_pow le_rfl
    have hright : (G * F) * (G * X * R₀) = 1 := by
      calc (G * F) * (G * X * R₀) = (L * F) * (G * F) * (G * X * R₀) := by rw [hL, Matrix.one_mul]
        _ = L * ((F * G) ^ 2 * X) * R₀ := by rw [sq]; simp only [Matrix.mul_assoc]
        _ = (L * F) * (G * R₀) := by rw [hX1]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hL, hR, Matrix.one_mul]
    have hleft : (L * X * F) * (G * F) = 1 := by
      calc (L * X * F) * (G * F) = (L * X * F) * (G * F) * (G * R₀) := by rw [hR, Matrix.mul_one]
        _ = L * (X * (F * G) ^ 2) * R₀ := by rw [sq]; simp only [Matrix.mul_assoc]
        _ = (L * F) * (G * R₀) := by rw [hX2]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hL, hR, Matrix.one_mul]
    have hinv : L * X * F = G * X * R₀ := by
      calc L * X * F = (L * X * F) * ((G * F) * (G * X * R₀)) := by rw [hright, Matrix.mul_one]
        _ = G * X * R₀ := by rw [← Matrix.mul_assoc, hleft, Matrix.one_mul]
    exact ⟨⟨G * F, L * X * F, by rw [hinv, hright], hleft⟩, rfl⟩
  · exact ⟨F * (↑u⁻¹ : Matrix r r R) ^ 2 * G,
      IsDrazinInverseOf.mul_swap_rect (hu ▸ u.isDrazinInverseOf_inv)⟩

end RectangularClineSemiring

section RectangularCommSemiring

open Polynomial

variable {m r R : Type*} [CommSemiring R] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]

/-- **Rectangular polynomial intertwining**: over any commutative semiring `R`,
`aeval (F * G) (X * p) = F * aeval (G * F) p * G`. -/
theorem aeval_mul_X_mul_eq_mul_aeval_mul (F : Matrix m r R) (G : Matrix r m R) (p : R[X]) :
    aeval (F * G) (X * p) = F * aeval (G * F) p * G := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, Matrix.mul_add, Matrix.add_mul]
  | monomial k a =>
    calc aeval (F * G) (X * monomial k a)
        = (F * G) * (a • (F * G) ^ k) := by rw [map_mul, aeval_X, aeval_monomial, Algebra.smul_def]
      _ = a • ((F * G) ^ (k + 1)) := by rw [Matrix.mul_smul, ← pow_succ']
      _ = a • ((F * (G * F) ^ k) * G) := by
          rw [pow_succ, ← Matrix.mul_assoc ((F * G) ^ k), pow_mul_eq_mul_pow_rect]
      _ = F * (a • (G * F) ^ k) * G := by rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = F * aeval (G * F) (monomial k a) * G := by rw [aeval_monomial, Algebra.smul_def]

end RectangularCommSemiring

section RectangularCommRing

variable {m r R : Type*} [CommRing R] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]

/-- Over any commutative ring `R`, if `IsUnit (G * F)`, then
`drazinInverse (F * G) = F * (G * F)⁻¹ ^ 2 * G`. -/
theorem IsUnit.drazinInverse_mul_eq {F : Matrix m r R} {G : Matrix r m R} (h : IsUnit (G * F)) :
    drazinInverse (F * G) = F * (G * F)⁻¹ ^ 2 * G := by
  have hu : (↑h.unit⁻¹ : Matrix r r R) = (G * F)⁻¹ := by rw [coe_units_inv h.unit, h.unit_spec]
  rw [drazinInverse_mul_rect, drazinInverse_of_isUnit h, hu]

end RectangularCommRing

section RectangularFieldCline

open Polynomial

variable {m r K : Type*} [Field K] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]

private lemma dvd_of_dvd_X_pow_mul {g₁ g₂ : K[X]} (hg₁ : g₁.eval 0 ≠ 0) {k : ℕ}
    (hdvd : g₁ ∣ X ^ k * g₂) : g₁ ∣ g₂ := by
  induction k with
  | zero => simpa only [pow_zero, one_mul] using hdvd
  | succ k ih =>
    apply ih
    obtain ⟨q, hq⟩ := hdvd
    have hX : (X : K[X]) ∣ g₁ * q := ⟨X ^ k * g₂, by rw [← hq, pow_succ', mul_assoc]⟩
    rcases Polynomial.prime_X.dvd_or_dvd hX with hg | ⟨q', rfl⟩
    · exact absurd ((coeff_zero_eq_eval_zero g₁).symm.trans (Polynomial.X_dvd_iff.mp hg)) hg₁
    · refine ⟨q', mul_left_cancel₀ Polynomial.X_ne_zero ?_⟩
      calc X * (X ^ k * g₂) = X ^ (k + 1) * g₂ := by rw [← mul_assoc, ← pow_succ']
        _ = g₁ * (X * q') := hq
        _ = X * (g₁ * q') := by rw [mul_left_comm]

/-- Over any field `K`, `minpoly K (F * G) ∣ X * minpoly K (G * F)`. -/
theorem minpoly_mul_dvd_X_mul_minpoly (F : Matrix m r K) (G : Matrix r m K) :
    minpoly K (F * G) ∣ X * minpoly K (G * F) := by
  refine minpoly.dvd K (F * G) ?_
  rw [aeval_mul_X_mul_eq_mul_aeval_mul, minpoly.aeval, Matrix.mul_zero, Matrix.zero_mul]

/-- Over any field `K`, the zero-deflated minimal polynomials of `F * G` and `G * F` coincide:
`minpoly K (F * G) /ₘ X ^ drazinIndex (F * G) = minpoly K (G * F) /ₘ X ^ drazinIndex (G * F)`. -/
theorem divByMonic_minpoly_mul_eq (F : Matrix m r K) (G : Matrix r m K) :
    minpoly K (F * G) /ₘ X ^ drazinIndex (F * G) =
      minpoly K (G * F) /ₘ X ^ drazinIndex (G * F) := by
  set g₁ := minpoly K (F * G) /ₘ X ^ drazinIndex (F * G)
  set g₂ := minpoly K (G * F) /ₘ X ^ drazinIndex (G * F)
  have h1 : minpoly K (F * G) = X ^ drazinIndex (F * G) * g₁ :=
    minpoly_eq_X_pow_mul_of_drazinIndex (F * G)
  have h2 : minpoly K (G * F) = X ^ drazinIndex (G * F) * g₂ :=
    minpoly_eq_X_pow_mul_of_drazinIndex (G * F)
  have hg1_0 : g₁.eval 0 ≠ 0 := by
    dsimp only [g₁]; rw [drazinIndex_eq_minpoly_rootMultiplicity_zero]
    simpa only [C_0, sub_zero] using eval_divByMonic_pow_rootMultiplicity_ne_zero
      (p := minpoly K (F * G)) 0 (minpoly.ne_zero (Matrix.isIntegral (F * G)))
  have hg2_0 : g₂.eval 0 ≠ 0 := by
    dsimp only [g₂]; rw [drazinIndex_eq_minpoly_rootMultiplicity_zero]
    simpa only [C_0, sub_zero] using eval_divByMonic_pow_rootMultiplicity_ne_zero
      (p := minpoly K (G * F)) 0 (minpoly.ne_zero (Matrix.isIntegral (G * F)))
  have hg1_mon : g₁.Monic :=
    Monic.of_mul_monic_left (monic_X_pow _) (h1 ▸ minpoly.monic (Matrix.isIntegral (F * G)))
  have hg2_mon : g₂.Monic :=
    Monic.of_mul_monic_left (monic_X_pow _) (h2 ▸ minpoly.monic (Matrix.isIntegral (G * F)))
  have hdvd12 : g₁ ∣ g₂ := by
    have hdiv := (dvd_mul_left g₁ (X ^ drazinIndex (F * G))).trans
      (h1 ▸ minpoly_mul_dvd_X_mul_minpoly F G)
    exact dvd_of_dvd_X_pow_mul hg1_0 (k := drazinIndex (G * F) + 1)
      (by simpa only [h2, pow_succ', mul_assoc] using hdiv)
  have hdvd21 : g₂ ∣ g₁ := by
    have hdiv := (dvd_mul_left g₂ (X ^ drazinIndex (G * F))).trans
      (h2 ▸ minpoly_mul_dvd_X_mul_minpoly G F)
    exact dvd_of_dvd_X_pow_mul hg2_0 (k := drazinIndex (F * G) + 1)
      (by simpa only [h1, pow_succ', mul_assoc] using hdiv)
  exact eq_of_monic_of_associated hg1_mon hg2_mon (associated_of_dvd_dvd hdvd12 hdvd21)

/-- Over any field `K` and rectangular `F : Matrix m r K`, `G : Matrix r m K`,
`X ^ drazinIndex (G * F) * minpoly K (F * G) = X ^ drazinIndex (F * G) * minpoly K (G * F)`. -/
theorem X_pow_drazinIndex_mul_minpoly_eq (F : Matrix m r K) (G : Matrix r m K) :
    X ^ drazinIndex (G * F) * minpoly K (F * G) =
      X ^ drazinIndex (F * G) * minpoly K (G * F) := by
  conv_lhs => rw [minpoly_eq_X_pow_mul_of_drazinIndex (F * G), divByMonic_minpoly_mul_eq F G]
  conv_rhs => rw [minpoly_eq_X_pow_mul_of_drazinIndex (G * F)]
  ring

/-- **Full-rank Cline's theorem**: over any field `K`, if `F : Matrix m r K` and
`G : Matrix r m K` both have full rank `Fintype.card r`, then
`IsGroupInvertible (F * G) ↔ IsUnit (G * F)`. -/
theorem isGroupInvertible_mul_iff_isUnit_of_full_rank
    {F : Matrix m r K} {G : Matrix r m K}
    (hF : F.rank = Fintype.card r) (hG : G.rank = Fintype.card r) :
    IsGroupInvertible (F * G) ↔ IsUnit (G * F) := by
  obtain ⟨L, hL⟩ := exists_left_inv_of_rank_eq_card F hF
  obtain ⟨R₀, hR₀⟩ := exists_right_inv_of_rank_eq_card G hG
  exact isGroupInvertible_mul_iff_isUnit_of_left_inv_of_right_inv_rect hL hR₀

end RectangularFieldCline

/-! ### 5. Core–nilpotent decomposition over a field and converse recovery -/

section CoreNilpotent

section SemiringConverse

variable {m₁ m₂ n R : Type*} [Semiring R]
  [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] [Fintype n] [DecidableEq n]

private lemma isDrazinInverseOf_fromBlocks_unit_nilpotent
    (C : (Matrix m₁ m₁ R)ˣ) {N : Matrix m₂ m₂ R} {k : ℕ} (hN : N ^ k = 0) :
    IsDrazinInverseOf (fromBlocks (C : Matrix m₁ m₁ R) 0 0 N)
      (fromBlocks (↑C⁻¹ : Matrix m₁ m₁ R) 0 0 0) k := by
  have h1 : fromBlocks (C : Matrix m₁ m₁ R) 0 0 N * fromBlocks (↑C⁻¹ : Matrix m₁ m₁ R) 0 0 0 =
      fromBlocks 1 0 0 0 := by
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, ← Units.val_mul,
      mul_inv_cancel, Units.val_one]
  have h2 : fromBlocks (↑C⁻¹ : Matrix m₁ m₁ R) 0 0 0 * fromBlocks (C : Matrix m₁ m₁ R) 0 0 N =
      fromBlocks 1 0 0 0 := by
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, ← Units.val_mul,
      inv_mul_cancel, Units.val_one]
  refine isDrazinInverseOf_iff.mpr ⟨h1.trans h2.symm, ?_, ?_⟩
  · rw [h2, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  · rw [fromBlocks_diagonal_pow, Matrix.mul_assoc, h2, fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, hN]

/-- Converse Drazin-inverse recovery from a core–nilpotent block form over any semiring `R`. -/
theorem drazinInverse_of_coreNilpotent (e : m₁ ⊕ m₂ ≃ n) (U : (Matrix n n R)ˣ)
    (C : (Matrix m₁ m₁ R)ˣ) {N : Matrix m₂ m₂ R} {k : ℕ} (hN : N ^ k = 0) {A : Matrix n n R}
    (hA : A = (U : Matrix n n R) *
      (fromBlocks (C : Matrix m₁ m₁ R) 0 0 N).reindex e e * (↑U⁻¹ : Matrix n n R)) :
    drazinInverse A = (U : Matrix n n R) *
      (fromBlocks (↑C⁻¹ : Matrix m₁ m₁ R) 0 0 0).reindex e e * (↑U⁻¹ : Matrix n n R) := by
  subst hA
  rw [drazinInverse_units_conj, reindex_apply, reindex_apply, drazinInverse_submatrix_equiv,
    (isDrazinInverseOf_fromBlocks_unit_nilpotent C hN).eq_drazinInverse.symm]

/-- Converse Drazin-index recovery from a core–nilpotent block form over any semiring `R`. -/
theorem drazinIndex_of_coreNilpotent (e : m₁ ⊕ m₂ ≃ n) (U : (Matrix n n R)ˣ)
    (C : (Matrix m₁ m₁ R)ˣ) {N : Matrix m₂ m₂ R} {k : ℕ} (hk : 1 ≤ k)
    (hN : N ^ k = 0) (hNpred : N ^ (k - 1) ≠ 0) {A : Matrix n n R}
    (hA : A = (U : Matrix n n R) *
      (fromBlocks (C : Matrix m₁ m₁ R) 0 0 N).reindex e e * (↑U⁻¹ : Matrix n n R)) :
    drazinIndex A = k := by
  subst hA
  rw [drazinIndex_units_conj, reindex_apply, drazinIndex_submatrix_equiv]
  set M : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) R := fromBlocks (C : Matrix m₁ m₁ R) 0 0 N
  set Y : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) R := fromBlocks (↑C⁻¹ : Matrix m₁ m₁ R) 0 0 0
  have hMY : IsDrazinInverseOf M Y k := isDrazinInverseOf_fromBlocks_unit_nilpotent C hN
  refine le_antisymm hMY.drazinIndex_le ?_
  by_contra! hlt
  have hmono : IsDrazinInverseOf M Y (k - 1) := by
    rw [← hMY.eq_drazinInverse.symm]
    exact IsDrazinInvertible.isDrazinInverseOf_drazinInverse ⟨Y, k, hMY⟩ |>.mono
      ((Nat.lt_iff_le_pred hk).mp hlt)
  have hpow : M ^ (k - 1) * Y * M = M ^ (k - 1) := hmono.pow_mul_self
  have hYM : Y * M = fromBlocks (1 : Matrix m₁ m₁ R) 0 0 0 := by
    simp only [Y, M, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      ← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [Matrix.mul_assoc, hYM, fromBlocks_diagonal_pow, fromBlocks_multiply] at hpow
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero] at hpow
  have hblock := congrArg Matrix.toBlocks₂₂ hpow
  simp only [toBlocks_fromBlocks₂₂] at hblock
  exact hNpred hblock.symm

end SemiringConverse

section FieldCoreNilpotent

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- **Core–nilpotent decomposition over an arbitrary field `K`**: every `A : Matrix n n K` is
similar to `fromBlocks C 0 0 N` with `C` a unit and `N ^ drazinIndex A = 0`
(and `N ^ (drazinIndex A - 1) ≠ 0` when `¬ IsUnit A`), yielding an explicit similarity formula
for `drazinInverse A`. -/
theorem exists_coreNilpotent_decomposition (A : Matrix n n K) :
    ∃ (r s : ℕ) (e : Fin r ⊕ Fin s ≃ n) (U : (Matrix n n K)ˣ)
      (C : (Matrix (Fin r) (Fin r) K)ˣ) (N : Matrix (Fin s) (Fin s) K),
      N ^ drazinIndex A = 0 ∧
      (¬ IsUnit A → 1 ≤ drazinIndex A ∧ N ^ (drazinIndex A - 1) ≠ 0) ∧
      A = (U : Matrix n n K) *
        (fromBlocks (C : Matrix (Fin r) (Fin r) K) 0 0 N).reindex e e * (↑U⁻¹ : Matrix n n K) ∧
      drazinInverse A = (U : Matrix n n K) *
        (fromBlocks (↑C⁻¹ : Matrix (Fin r) (Fin r) K) 0 0 0).reindex e e *
        (↑U⁻¹ : Matrix n n K) := by
  let f : Module.End K (n → K) := Matrix.toLinAlgEquiv' A
  have hf_inv : IsDrazinInvertible f :=
    (isDrazinInvertible_of_field A).map (Matrix.toLinAlgEquiv' : Matrix n n K ≃ₐ[K] _)
  have ha : f.HasFiniteAscent := Module.End.hasFiniteAscent_of_isNoetherian f
  have hd : f.HasFiniteDescent := Module.End.hasFiniteDescent_of_isArtinian f
  have hd_eq : f.ascent.toNat = drazinIndex A := by
    rw [← Module.End.drazinIndex_eq_toNat_ascent hf_inv]
    exact (Matrix.toLinAlgEquiv' : Matrix n n K ≃ₐ[K] _).toRingEquiv.drazinIndex_apply A
  set d := f.ascent.toNat
  set W₁ := LinearMap.range (f ^ d); set W₂ := LinearMap.ker (f ^ d)
  let f₁ : Module.End K W₁ := f.restrict (f.mapsTo_range_pow d)
  let f₂ : Module.End K W₂ := f.restrict (f.mapsTo_ker_pow d)
  let α : W₁ ≃ₗ[K] W₁ := Module.End.restrictRangePowAscentEquiv ha hd
  have hα : α.toLinearMap = f₁ := LinearMap.ext fun _ ↦ Subtype.ext rfl
  let u₁ : (Module.End K W₁)ˣ :=
    ⟨f₁, α.symm.toLinearMap, by rw [← hα]; ext x; simp, by rw [← hα]; ext x; simp⟩
  let r := Module.finrank K W₁; let s := Module.finrank K W₂
  let b₁ := Module.finBasis K W₁; let b₂ := Module.finBasis K W₂
  let eProd := Submodule.prodEquivOfIsCompl W₁ W₂
    (Module.End.isCompl_ker_pow_toNat_ascent_range_pow_toNat_ascent ha hd).symm
  let bSum : Module.Basis (Fin r ⊕ Fin s) K (n → K) := (b₁.prod b₂).map eProd
  let bStd : Module.Basis n K (n → K) := Pi.basisFun K n
  let e : Fin r ⊕ Fin s ≃ n := Fintype.equivOfCardEq
    ((Module.finrank_eq_card_basis bSum).symm.trans (Module.finrank_fintype_fun_eq_card K))
  let b : Module.Basis n K (n → K) := bSum.reindex e
  let Cunit : (Matrix (Fin r) (Fin r) K)ˣ :=
    Units.map (LinearMap.toMatrixAlgEquiv b₁).toMonoidHom u₁
  let N : Matrix (Fin s) (Fin s) K := LinearMap.toMatrix b₂ b₂ f₂
  let U : (Matrix n n K)ˣ := ⟨bStd.toMatrix b, b.toMatrix bStd,
    Module.Basis.toMatrix_mul_toMatrix_flip bStd b,
    Module.Basis.toMatrix_mul_toMatrix_flip b bStd⟩
  have hN_pow : N ^ d = 0 := by
    change (LinearMap.toMatrixAlgEquiv b₂ f₂) ^ d = 0
    rw [← map_pow, Module.End.pow_restrict_ker_pow_toNat_ascent_eq_zero, map_zero]
  have hf_prod : eProd.symm.toLinearMap ∘ₗ f ∘ₗ eProd.toLinearMap = f₁.prodMap f₂ := by
    apply LinearMap.ext; rintro ⟨w₁, w₂⟩; apply eProd.injective
    change eProd (eProd.symm (f (w₁ + w₂))) = eProd (f₁ w₁, f₂ w₂)
    rw [eProd.apply_symm_apply]; exact (map_add f w₁.1 w₂.1).trans rfl
  have hMat_b : LinearMap.toMatrix b b f =
      (fromBlocks (Cunit : Matrix (Fin r) (Fin r) K) 0 0 N).reindex e e := by
    have hMat_bSum : LinearMap.toMatrix bSum bSum f =
        fromBlocks (Cunit : Matrix (Fin r) (Fin r) K) 0 0 N := by
      change LinearMap.toMatrix bSum bSum f = fromBlocks (LinearMap.toMatrix b₁ b₁ f₁) 0 0 N
      dsimp only [bSum, N]
      rw [LinearMap.toMatrix_map_left, LinearMap.toMatrix_map_right, hf_prod,
        LinearMap.toMatrix_prodMap]
    rw [← hMat_bSum]; ext i j; simp [b, LinearMap.toMatrix_apply, Matrix.reindex_apply]
  have hA : A = (U : Matrix n n K) *
      (fromBlocks (Cunit : Matrix (Fin r) (Fin r) K) 0 0 N).reindex e e *
      (↑U⁻¹ : Matrix n n K) := by
    change A = bStd.toMatrix b * (fromBlocks (Cunit : Matrix (Fin r) (Fin r) K) 0 0 N).reindex e e *
      b.toMatrix bStd
    rw [← show LinearMap.toMatrix bStd bStd f = A by ext i j; simp [bStd, f], ← hMat_b]
    exact (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix bStd b bStd b f).symm
  have hd_neg : ¬ IsUnit A → 1 ≤ drazinIndex A ∧ N ^ (drazinIndex A - 1) ≠ 0 := by
    intro hnu
    have hd1 : 1 ≤ d := hd_eq ▸ (one_le_drazinIndex_iff_not_isUnit A).mpr hnu
    refine ⟨hd_eq ▸ hd1, ?_⟩
    rw [← hd_eq]; intro hNpred
    have hf₂_pred : f₂ ^ (d - 1) = 0 := by
      apply (LinearMap.toMatrixAlgEquiv b₂).injective; rw [map_pow, map_zero]; exact hNpred
    have hlt : ((d - 1 : ℕ) : ℕ∞) < f.ascent := by
      rw [← ha.natCast_toNat_ascent, ENat.natCast_lt_natCast]; exact Nat.sub_lt hd1 zero_lt_one
    have hle_ker : LinearMap.ker (f ^ ((d - 1) + 1)) ≤ LinearMap.ker (f ^ (d - 1)) := by
      intro x hx; rw [Nat.sub_add_cancel hd1] at hx
      have hpow_val : ∀ k : ℕ, ((f₂ ^ k) ⟨x, hx⟩ : n → K) = (f ^ k) x := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ', pow_succ']; exact congrArg f ih
      have hval := congrArg Subtype.val (LinearMap.congr_fun hf₂_pred ⟨x, hx⟩)
      rw [hpow_val (d - 1), LinearMap.zero_apply, ZeroMemClass.coe_zero] at hval
      exact LinearMap.mem_ker.mpr hval
    exact (Module.End.lt_ker_pow_succ_of_lt_ascent hlt).not_ge hle_ker
  exact ⟨r, s, e, U, Cunit, N, hd_eq ▸ hN_pow, hd_neg, hA,
    drazinInverse_of_coreNilpotent e U Cunit (hd_eq ▸ hN_pow) hA⟩

/-- Core–nilpotent decomposition for a non-invertible square matrix `A` over an arbitrary field `K`,
with `1 ≤ drazinIndex A` and `N ^ (drazinIndex A - 1) ≠ 0`. -/
theorem exists_coreNilpotent_decomposition_of_not_isUnit {A : Matrix n n K} (hnu : ¬ IsUnit A) :
    ∃ (r s : ℕ) (e : Fin r ⊕ Fin s ≃ n) (U : (Matrix n n K)ˣ)
      (C : (Matrix (Fin r) (Fin r) K)ˣ) (N : Matrix (Fin s) (Fin s) K),
      1 ≤ drazinIndex A ∧ N ^ drazinIndex A = 0 ∧ N ^ (drazinIndex A - 1) ≠ 0 ∧
      A = (U : Matrix n n K) *
        (fromBlocks (C : Matrix (Fin r) (Fin r) K) 0 0 N).reindex e e * (↑U⁻¹ : Matrix n n K) ∧
      drazinInverse A = (U : Matrix n n K) *
        (fromBlocks (↑C⁻¹ : Matrix (Fin r) (Fin r) K) 0 0 0).reindex e e *
        (↑U⁻¹ : Matrix n n K) := by
  obtain ⟨r, s, e, U, C, N, hNk, hneg, hA, hD⟩ := exists_coreNilpotent_decomposition A
  obtain ⟨hd1, hNpred⟩ := hneg hnu
  exact ⟨r, s, e, U, C, N, hd1, hNk, hNpred, hA, hD⟩

end FieldCoreNilpotent

end CoreNilpotent

/-! ### 6. Witnesses and sharpness -/

section Witnesses

/-- Sharpness witness for `drazinIndex_eq_iff_isGroupInvertible_pow`: over `ℚ`,
`A = Matrix.of ![![1]]` has `IsGroupInvertible (A ^ 1)` yet `drazinIndex A = 0 ≠ 1`. -/
theorem isGroupInvertible_one_pow_one_and_drazinIndex_fin_one_ne_one :
    let A : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of ![![1]]
    IsUnit A ∧ IsGroupInvertible (A ^ 1) ∧ drazinIndex A = 0 ∧ drazinIndex A ≠ 1 := by
  intro A
  have hA1 : A = 1 := by ext i j; fin_cases i; fin_cases j; simp [A]
  rw [hA1, one_pow, drazinIndex_one]
  exact ⟨isUnit_one, isGroupInvertible_one, rfl, zero_ne_one⟩

/-- Concrete `3 × 3` matrix over `ℚ` with core block `(1)` and nilpotent Jordan block
`![![0, 1], ![0, 0]]`, serving as a non-unit, non-nilpotent witness of exact Drazin index `2`. -/
def drazinWitnessThree : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 0, 0]]

/-- Definitional unfolding of `Matrix.drazinWitnessThree`. -/
theorem drazinWitnessThree_def :
    drazinWitnessThree = Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 0, 0]] := by rfl

private lemma isDrazinInverseOf_drazinWitnessThree :
    IsDrazinInverseOf drazinWitnessThree (Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]) 2 := by
  let Y : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]
  have hMY : drazinWitnessThree * Y = Y := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [drazinWitnessThree, Y, Matrix.mul_apply, Fin.sum_univ_three]
  have hYM : Y * drazinWitnessThree = Y := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [drazinWitnessThree, Y, Matrix.mul_apply, Fin.sum_univ_three]
  have hYY : Y * Y = Y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y, Matrix.mul_apply, Fin.sum_univ_three]
  have hM2 : drazinWitnessThree ^ 2 = Y := by rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [drazinWitnessThree, Y, Matrix.mul_apply, Fin.sum_univ_three]
  exact isDrazinInverseOf_iff.mpr ⟨hMY.trans hYM.symm, by rw [hYM, hYY], by rw [hM2, hYY, hYM]⟩

/-- `Matrix.drazinWitnessThree` has exact Drazin inverse
`Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]`. -/
theorem drazinInverse_drazinWitnessThree :
    drazinInverse drazinWitnessThree = Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]] :=
  isDrazinInverseOf_drazinWitnessThree.eq_drazinInverse.symm

/-- `Matrix.drazinWitnessThree` has exact Drazin index `2`. -/
theorem drazinIndex_drazinWitnessThree : drazinIndex drazinWitnessThree = 2 := by
  refine le_antisymm isDrazinInverseOf_drazinWitnessThree.drazinIndex_le ?_
  by_contra! hlt
  have h1 := (isDrazinInverseOf_drazinInverse drazinWitnessThree).mono (Nat.lt_succ_iff.mp hlt)
  let Y : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]
  rw [show drazinInverse drazinWitnessThree = Y from drazinInverse_drazinWitnessThree] at h1
  have hpow := h1.pow_mul_self
  rw [pow_one] at hpow
  simpa [drazinWitnessThree, Y, Matrix.mul_apply, Fin.sum_univ_three] using
    congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ ↦ M 1 2) hpow

/-- `Matrix.drazinWitnessThree` is not a unit. -/
theorem not_isUnit_drazinWitnessThree : ¬ IsUnit drazinWitnessThree := by
  rw [← one_le_drazinIndex_iff_not_isUnit, drazinIndex_drazinWitnessThree]; omega

/-- `Matrix.drazinWitnessThree` is not nilpotent. -/
theorem not_isNilpotent_drazinWitnessThree : ¬ IsNilpotent drazinWitnessThree := fun hnil ↦ by
  have h0 := drazinInverse_of_isNilpotent hnil
  rw [drazinInverse_drazinWitnessThree] at h0
  simpa using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ ↦ M 0 0) h0

end Witnesses

end Matrix
