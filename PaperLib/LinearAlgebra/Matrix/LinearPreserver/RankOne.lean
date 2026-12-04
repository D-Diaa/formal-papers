module

public import Mathlib.LinearAlgebra.Matrix.Rank

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Rectangular Rank-One Subspaces and Linear Rank-One Preservers

This module characterizes rank-at-most-one matrices via outer products `Matrix.vecMulVec`,
classifies linear subspaces of matrices of rank at most `1` over an arbitrary field `F`, and proves
the rectangular linear rank-one preserver theorem (Marcus–Moyls / Westwick 1967) together with a
concrete `3 × 2` positive witness and a `2 × 2` transpose sharpness counterexample over `ℚ`, all
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Matrix.colVecSubmodule`: the `F`-submodule of matrices with columns in the line
  spanned by `u`.
- `PaperLib.Matrix.rowVecSubmodule`: the `F`-submodule of matrices with rows in the line spanned
  by `v`.

## Main results

- `PaperLib.Matrix.rank_vecMulVec_eq_one_iff`: `(vecMulVec u v).rank = 1` iff `u ≠ 0 ∧ v ≠ 0`.
- `PaperLib.Matrix.rank_eq_one_iff_exists_vecMulVec_ne_zero`: `A.rank = 1` iff
  `A = vecMulVec u v` with nonzero `u` and `v`.
- `PaperLib.Matrix.rank_vecMulVec_add_le_one_iff`: for any `u₁, u₂` and `v₁, v₂`,
  `(vecMulVec u₁ v₁ + vecMulVec u₂ v₂).rank ≤ 1` iff `u₁, u₂` or `v₁, v₂` are linearly dependent.
- `PaperLib.Matrix.colVecSubmodule_def`, `PaperLib.Matrix.mem_colVecSubmodule_iff`,
  `PaperLib.Matrix.colVecSubmodule_zero`, `PaperLib.Matrix.finrank_colVecSubmodule`,
  `PaperLib.Matrix.rowVecSubmodule_def`, `PaperLib.Matrix.mem_rowVecSubmodule_iff`,
  `PaperLib.Matrix.rowVecSubmodule_zero`, `PaperLib.Matrix.map_colVecSubmodule_transpose`,
  `PaperLib.Matrix.map_rowVecSubmodule_transpose`, `PaperLib.Matrix.finrank_rowVecSubmodule`:
  structural properties, transpose duality, and dimensions of column-line and row-line subspaces.
- `PaperLib.Matrix.rank_le_one_subspace_dichotomy`: every subspace of matrices of rank at most `1`
  is contained in some `colVecSubmodule F u` or some `rowVecSubmodule F v`.
- `PaperLib.Matrix.exists_isUnit_mul_mul_of_preserves_rank_one`: **Rectangular linear rank-one
  preserver theorem** — an injective `F`-linear map `Matrix m n F →ₗ[F] Matrix m n F` preserving
  rank `1` with `2 ≤ |m|`, `2 ≤ |n|`, and `|m| ≠ |n|` is of the form `X ↦ A * X * B` with `A, B`
  units.
- `PaperLib.Matrix.exists_linearMap_preserves_rank_one_fin_three_two`: non-identity
  `Fin 3 × Fin 2` witness over `ℚ`.
- `PaperLib.Matrix.transpose_fin_two_rat_preserves_rank_one_not_two_sided_mul`: `Fin 2 × Fin 2`
  transpose sharpness counterexample over `ℚ`.

## References

- R. Westwick, *Transformations on tensor spaces*, Pacific Journal of Mathematics 23 (1967),
  613–620, doi:10.2140/pjm.1967.23.613.
- M. D. Marcus and B. N. Moyls, *Transformations on tensor product spaces*, Pacific Journal of
  Mathematics 9 (1959), 1215–1221, doi:10.2140/pjm.1959.9.1215.
- M. D. Marcus and B. N. Moyls, *Linear Transformations on Algebras of Matrices*, Canadian Journal
  of Mathematics 11 (1959), 61–66, doi:10.4153/cjm-1959-008-0.
- C.-K. Li and N.-K. Tsing, *Linear preserver problems: A brief introduction and some special
  techniques*, Linear Algebra and its Applications 162–164 (1992), 217–235,
  doi:10.1016/0024-3795(92)90377-m.
- C.-K. Li and S. J. Pierce, *Linear Preserver Problems*, American Mathematical Monthly 108 (2001),
  591–605, doi:10.1080/00029890.2001.11919790.
- L. B. Beasley, *Linear operators on matrices: The invariance of rank-k matrices*, Linear Algebra
  and its Applications 107 (1988), 161–167, doi:10.1016/0024-3795(88)90242-x.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Rank-One Factorization and Two-Matrix Addition Criterion -/

section RankOneFactorization

variable {F m n : Type*} [Field F] [Fintype n]

private lemma vecMulVec_zero_right {F m n : Type*} [MulZeroClass F] (u : m → F) :
    vecMulVec u (0 : n → F) = 0 :=
  ext fun _ _ ↦ mul_zero _

private lemma zero_vecMulVec_left {F m n : Type*} [MulZeroClass F] (v : n → F) :
    vecMulVec (0 : m → F) v = 0 :=
  ext fun _ _ ↦ zero_mul _

private lemma vecMulVec_eq_zero_iff {F m n : Type*} [MulZeroClass F] [NoZeroDivisors F]
    {u : m → F} {v : n → F} :
    vecMulVec u v = 0 ↔ u = 0 ∨ v = 0 := by
  simp only [← Matrix.ext_iff, vecMulVec_apply, Matrix.zero_apply, mul_eq_zero, funext_iff,
    Pi.zero_apply, forall_or_left, forall_or_right]

private lemma vecMulVec_ne_zero_of_ne {F m n : Type*} [MulZeroClass F] [NoZeroDivisors F]
    {u : m → F} {v : n → F} (hu : u ≠ 0) (hv : v ≠ 0) :
    vecMulVec u v ≠ 0 :=
  fun h ↦ (vecMulVec_eq_zero_iff.mp h).elim hu hv

private theorem rank_le_one_iff_exists_vecMulVec (A : Matrix m n F) :
    A.rank ≤ 1 ↔ ∃ (u : m → F) (v : n → F), A = vecMulVec u v := by
  refine ⟨fun h ↦ ?_, fun ⟨u, v, hA⟩ ↦ hA ▸ rank_vecMulVec_le u v⟩
  obtain ⟨L, R, rfl⟩ := (rank_le_iff_exists_eq_mul A 1).mp h
  refine ⟨fun i ↦ L i 0, fun j ↦ R 0 j, ?_⟩
  ext i j
  simp [Matrix.mul_apply, vecMulVec_apply]

/-- An outer product `Matrix.vecMulVec u v` over a field has rank `1` if and only if both `u` and
`v` are nonzero. -/
theorem rank_vecMulVec_eq_one_iff (u : m → F) (v : n → F) :
    (vecMulVec u v).rank = 1 ↔ u ≠ 0 ∧ v ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hu, hv⟩ ↦ ?_⟩
  · have hne : vecMulVec u v ≠ 0 := fun h0 ↦ by simp [h0] at h
    simpa [not_or] using vecMulVec_eq_zero_iff.not.mp hne
  · have hle : (vecMulVec u v).rank ≤ 1 := rank_vecMulVec_le u v
    have hpos : 0 < (vecMulVec u v).rank := by
      by_contra! hr0
      obtain ⟨L, R, hLR⟩ := (rank_le_iff_exists_eq_mul (vecMulVec u v) 0).mp hr0
      have h0 : vecMulVec u v = 0 := by
        rw [hLR]
        ext i j
        simp [Matrix.mul_apply]
      exact vecMulVec_ne_zero_of_ne hu hv h0
    omega

/-- A matrix `A : Matrix m n F` over a field has rank `1` if and only if `A = vecMulVec u v` for
nonzero vectors `u` and `v`. -/
theorem rank_eq_one_iff_exists_vecMulVec_ne_zero (A : Matrix m n F) :
    A.rank = 1 ↔ ∃ (u : m → F) (v : n → F), u ≠ 0 ∧ v ≠ 0 ∧ A = vecMulVec u v := by
  refine ⟨fun h ↦ ?_, fun ⟨u, v, hu, hv, hA⟩ ↦ hA ▸ (rank_vecMulVec_eq_one_iff u v).mpr ⟨hu, hv⟩⟩
  obtain ⟨u, v, rfl⟩ := (rank_le_one_iff_exists_vecMulVec A).mp h.le
  obtain ⟨hu, hv⟩ := (rank_vecMulVec_eq_one_iff u v).mp h
  exact ⟨u, v, hu, hv, rfl⟩

/-- For `u₁, u₂ : m → F` and `v₁, v₂ : n → F`, the sum `vecMulVec u₁ v₁ + vecMulVec u₂ v₂` has
rank at most `1` if and only if either `u₁, u₂` are linearly dependent or `v₁, v₂` are linearly
dependent. -/
theorem rank_vecMulVec_add_le_one_iff (u₁ u₂ : m → F) (v₁ v₂ : n → F) :
    (vecMulVec u₁ v₁ + vecMulVec u₂ v₂).rank ≤ 1 ↔
      ¬ LinearIndependent F ![u₁, u₂] ∨ ¬ LinearIndependent F ![v₁, v₂] := by
  constructor
  · intro hr
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hu_li, hv_li⟩
    let M : Matrix (Fin 2) n F := Matrix.of ![v₁, v₂]
    have hM_row : LinearIndependent F M.row := hv_li
    have hM_surj : Function.Surjective M.mulVec := hM_row.mulVec_surjective
    obtain ⟨x₀, hx₀⟩ := hM_surj ![1, 0]
    obtain ⟨x₁, hx₁⟩ := hM_surj ![0, 1]
    have hx₀_v₁ : v₁ ⬝ᵥ x₀ = 1 := by
      simpa [M, mulVec] using congrFun hx₀ 0
    have hx₀_v₂ : v₂ ⬝ᵥ x₀ = 0 := by
      simpa [M, mulVec] using congrFun hx₀ 1
    have hx₁_v₁ : v₁ ⬝ᵥ x₁ = 0 := by
      simpa [M, mulVec] using congrFun hx₁ 0
    have hx₁_v₂ : v₂ ⬝ᵥ x₁ = 1 := by
      simpa [M, mulVec] using congrFun hx₁ 1
    have hu₁_mem : u₁ ∈ LinearMap.range (vecMulVec u₁ v₁ + vecMulVec u₂ v₂).mulVecLin := by
      refine ⟨x₀, ?_⟩
      rw [mulVecLin_apply, add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec,
        hx₀_v₁, hx₀_v₂]
      simp
    have hu₂_mem : u₂ ∈ LinearMap.range (vecMulVec u₁ v₁ + vecMulVec u₂ v₂).mulVecLin := by
      refine ⟨x₁, ?_⟩
      rw [mulVecLin_apply, add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec,
        hx₁_v₁, hx₁_v₂]
      simp
    have hspan_le : Submodule.span F (Set.range ![u₁, u₂]) ≤
        LinearMap.range (vecMulVec u₁ v₁ + vecMulVec u₂ v₂).mulVecLin := by
      refine Submodule.span_le.mpr ?_
      rintro y ⟨k, rfl⟩
      fin_cases k
      · exact hu₁_mem
      · exact hu₂_mem
    have hfin_span : Module.finrank F (Submodule.span F (Set.range ![u₁, u₂])) = 2 := by
      simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hu_li).symm
    have hle_rank : 2 ≤ (vecMulVec u₁ v₁ + vecMulVec u₂ v₂).rank := by
      rw [← hfin_span]
      exact Submodule.finrank_mono hspan_le
    omega
  · rintro (hu_dep | hv_dep)
    · by_cases hu₂ : u₂ = 0
      · subst hu₂
        rw [zero_vecMulVec_left, add_zero]
        exact rank_vecMulVec_le u₁ v₁
      · rw [linearIndependent_fin2] at hu_dep
        push Not at hu_dep
        obtain ⟨c, hc⟩ := hu_dep hu₂
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
        rw [← hc, smul_vecMulVec, ← vecMulVec_smul, ← vecMulVec_add]
        exact rank_vecMulVec_le u₂ (c • v₁ + v₂)
    · by_cases hv₂ : v₂ = 0
      · subst hv₂
        rw [vecMulVec_zero_right, add_zero]
        exact rank_vecMulVec_le u₁ v₁
      · rw [linearIndependent_fin2] at hv_dep
        push Not at hv_dep
        obtain ⟨c, hc⟩ := hv_dep hv₂
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
        rw [← hc, vecMulVec_smul, ← smul_vecMulVec, ← add_vecMulVec]
        exact rank_vecMulVec_le (c • u₁ + u₂) v₂

end RankOneFactorization

/-! ### 2. Column-Line and Row-Line Rank-One Subspaces -/

section RankOneSubspaces

/-- The `F`-subspace of `m × n` matrices of the form `Matrix.vecMulVec u v` for `v : n → F`
(all columns lie in the line spanned by `u`). -/
def colVecSubmodule (F : Type*) [Field F] {m n : Type*} (u : m → F) :
    Submodule F (Matrix m n F) where
  carrier := {M : Matrix m n F | ∃ v : n → F, M = vecMulVec u v}
  add_mem' := by rintro _ _ ⟨v₁, rfl⟩ ⟨v₂, rfl⟩; exact ⟨v₁ + v₂, (vecMulVec_add u v₁ v₂).symm⟩
  zero_mem' := ⟨0, by ext i j; simp [vecMulVec_apply]⟩
  smul_mem' := by rintro c _ ⟨v, rfl⟩; exact ⟨c • v, (vecMulVec_smul c u v).symm⟩

/-- Definitional carrier equation for `PaperLib.Matrix.colVecSubmodule`. -/
theorem colVecSubmodule_def (F : Type*) [Field F] {m n : Type*} (u : m → F) :
    (colVecSubmodule (n := n) F u : Set (Matrix m n F)) =
      {M : Matrix m n F | ∃ v : n → F, M = vecMulVec u v} := by
  rfl

/-- Membership characterization for `PaperLib.Matrix.colVecSubmodule`. -/
@[grind =]
theorem mem_colVecSubmodule_iff {F : Type*} [Field F] {m n : Type*} {u : m → F}
    {M : Matrix m n F} :
    M ∈ colVecSubmodule F u ↔ ∃ v : n → F, M = vecMulVec u v :=
  Iff.rfl

/-- `PaperLib.Matrix.colVecSubmodule F 0` is the zero subspace. -/
@[simp]
theorem colVecSubmodule_zero (F : Type*) [Field F] {m n : Type*} :
    colVecSubmodule (n := n) F (0 : m → F) = ⊥ := by
  ext M
  simp [mem_colVecSubmodule_iff]

/-- When `u ≠ 0` and `n` is finite, `PaperLib.Matrix.colVecSubmodule F u` has dimension
`Fintype.card n`. -/
theorem finrank_colVecSubmodule {F m n : Type*} [Field F] [Fintype n]
    {u : m → F} (hu : u ≠ 0) :
    Module.finrank F (colVecSubmodule (n := n) F u) = Fintype.card n := by
  let φ : (n → F) →ₗ[F] Matrix m n F :=
    { toFun := vecMulVec u
      map_add' := vecMulVec_add u
      map_smul' := fun c v ↦ vecMulVec_smul c u v }
  have hrange : LinearMap.range φ = colVecSubmodule F u := by
    ext M
    simp [φ, mem_colVecSubmodule_iff, eq_comm]
  have hinj : Function.Injective φ := by
    intro v₁ v₂ h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    ext j
    have hij : u i * v₁ j = u i * v₂ j := by
      simpa [φ, vecMulVec_apply] using congrFun (congrFun h i) j
    exact mul_left_cancel₀ hi hij
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]

/-- The `F`-subspace of `m × n` matrices of the form `Matrix.vecMulVec u v` for `u : m → F`
(all rows lie in the line spanned by `v`). -/
def rowVecSubmodule (F : Type*) [Field F] {m n : Type*} (v : n → F) :
    Submodule F (Matrix m n F) where
  carrier := {M : Matrix m n F | ∃ u : m → F, M = vecMulVec u v}
  add_mem' := by rintro _ _ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩; exact ⟨u₁ + u₂, (add_vecMulVec u₁ u₂ v).symm⟩
  zero_mem' := ⟨0, by ext i j; simp [vecMulVec_apply]⟩
  smul_mem' := by rintro c _ ⟨u, rfl⟩; exact ⟨c • u, (smul_vecMulVec c u v).symm⟩

/-- Definitional carrier equation for `PaperLib.Matrix.rowVecSubmodule`. -/
theorem rowVecSubmodule_def (F : Type*) [Field F] {m n : Type*} (v : n → F) :
    (rowVecSubmodule (m := m) F v : Set (Matrix m n F)) =
      {M : Matrix m n F | ∃ u : m → F, M = vecMulVec u v} := by
  rfl

/-- Membership characterization for `PaperLib.Matrix.rowVecSubmodule`. -/
@[grind =]
theorem mem_rowVecSubmodule_iff {F : Type*} [Field F] {m n : Type*} {v : n → F}
    {M : Matrix m n F} :
    M ∈ rowVecSubmodule F v ↔ ∃ u : m → F, M = vecMulVec u v :=
  Iff.rfl

/-- `PaperLib.Matrix.rowVecSubmodule F 0` is the zero subspace. -/
@[simp]
theorem rowVecSubmodule_zero (F : Type*) [Field F] {m n : Type*} :
    rowVecSubmodule (m := m) F (0 : n → F) = ⊥ := by
  ext M
  simp [mem_rowVecSubmodule_iff]

/-- Transposing maps `PaperLib.Matrix.colVecSubmodule F u` onto
`PaperLib.Matrix.rowVecSubmodule F u`. -/
theorem map_colVecSubmodule_transpose (F : Type*) [Field F] {m n : Type*} (u : m → F) :
    (colVecSubmodule F u).map (transposeLinearEquiv m n F F).toLinearMap =
      rowVecSubmodule F u := by
  ext M
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, transposeLinearEquiv_apply,
    mem_colVecSubmodule_iff, mem_rowVecSubmodule_iff]
  refine ⟨?_, fun ⟨v, hv⟩ ↦ ⟨Mᵀ, ⟨v, by rw [hv, transpose_vecMulVec]⟩, transpose_transpose M⟩⟩
  rintro ⟨N, ⟨v, rfl⟩, rfl⟩
  exact ⟨v, transpose_vecMulVec u v⟩

/-- Transposing maps `PaperLib.Matrix.rowVecSubmodule F v` onto
`PaperLib.Matrix.colVecSubmodule F v`. -/
theorem map_rowVecSubmodule_transpose (F : Type*) [Field F] {m n : Type*} (v : n → F) :
    (rowVecSubmodule F v).map (transposeLinearEquiv m n F F).toLinearMap =
      colVecSubmodule F v := by
  ext M
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, transposeLinearEquiv_apply,
    mem_rowVecSubmodule_iff, mem_colVecSubmodule_iff]
  refine ⟨?_, fun ⟨u, hu⟩ ↦ ⟨Mᵀ, ⟨u, by rw [hu, transpose_vecMulVec]⟩, transpose_transpose M⟩⟩
  rintro ⟨N, ⟨u, rfl⟩, rfl⟩
  exact ⟨u, transpose_vecMulVec u v⟩

/-- When `v ≠ 0` and `m` is finite, `PaperLib.Matrix.rowVecSubmodule F v` has dimension
`Fintype.card m`. -/
theorem finrank_rowVecSubmodule {F m n : Type*} [Field F] [Fintype m]
    {v : n → F} (hv : v ≠ 0) :
    Module.finrank F (rowVecSubmodule (m := m) F v) = Fintype.card m := by
  rw [← (transposeLinearEquiv m n F F).finrank_map_eq (rowVecSubmodule F v),
    map_rowVecSubmodule_transpose]
  exact finrank_colVecSubmodule hv

/-- **Classification of bounded-rank-1 matrix subspaces**: over any field `F`, if every matrix in a
linear subspace `S : Submodule F (Matrix m n F)` has rank at most `1`, then either `S` is contained
in `PaperLib.Matrix.colVecSubmodule F u` for some `u : m → F` or in
`PaperLib.Matrix.rowVecSubmodule F v` for some `v : n → F`. -/
theorem rank_le_one_subspace_dichotomy {F m n : Type*} [Field F] [Fintype n]
    (S : Submodule F (Matrix m n F)) (hS : ∀ M ∈ S, M.rank ≤ 1) :
    (∃ u : m → F, S ≤ colVecSubmodule F u) ∨ (∃ v : n → F, S ≤ rowVecSubmodule F v) := by
  classical
  by_cases hbot : S = ⊥
  · left
    exact ⟨0, by simp [hbot]⟩
  obtain ⟨M₀, hM₀_mem, hM₀_ne⟩ : ∃ M₀ ∈ S, M₀ ≠ 0 := by
    by_contra! hzero
    exact hbot ((Submodule.eq_bot_iff S).mpr hzero)
  obtain ⟨u₀, v₀, rfl⟩ := (rank_le_one_iff_exists_vecMulVec M₀).mp (hS M₀ hM₀_mem)
  have hu₀ : u₀ ≠ 0 := fun h ↦ hM₀_ne (by rw [h, zero_vecMulVec_left])
  have hv₀ : v₀ ≠ 0 := fun h ↦ hM₀_ne (by rw [h, vecMulVec_zero_right])
  by_cases hsub : S ≤ colVecSubmodule F u₀
  · exact Or.inl ⟨u₀, hsub⟩
  · right
    refine ⟨v₀, fun M hM_mem ↦ ?_⟩
    rw [IsConcreteLE.not_le_iff_exists] at hsub
    obtain ⟨M₁, hM₁_mem, hM₁_not⟩ := hsub
    have hM₁_ne : M₁ ≠ 0 := fun h ↦ hM₁_not (h ▸ (colVecSubmodule F u₀).zero_mem)
    obtain ⟨u₁, v₁, rfl⟩ := (rank_le_one_iff_exists_vecMulVec M₁).mp (hS M₁ hM₁_mem)
    have hu₁ : u₁ ≠ 0 := fun h ↦ hM₁_ne (by rw [h, zero_vecMulVec_left])
    have hv₁ : v₁ ≠ 0 := fun h ↦ hM₁_ne (by rw [h, vecMulVec_zero_right])
    have hu₀₁_li : LinearIndependent F ![u₀, u₁] := by
      rw [linearIndependent_fin2]
      refine ⟨hu₁, fun a ha ↦ hM₁_not ?_⟩
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
      by_cases ha0 : a = 0
      · exact absurd (by simpa [ha0] using ha.symm) hu₀
      · refine ⟨a⁻¹ • v₁, ?_⟩
        rw [← ha, vecMulVec_smul, smul_vecMulVec, smul_smul, inv_mul_cancel₀ ha0, one_smul]
    have hv₀₁_dep : ¬ LinearIndependent F ![v₀, v₁] := by
      have hr01 : (vecMulVec u₀ v₀ + vecMulVec u₁ v₁).rank ≤ 1 :=
        hS _ (S.add_mem hM₀_mem hM₁_mem)
      exact ((rank_vecMulVec_add_le_one_iff u₀ u₁ v₀ v₁).mp hr01).resolve_left
        (not_not_intro hu₀₁_li)
    rw [linearIndependent_fin2] at hv₀₁_dep
    push Not at hv₀₁_dep
    obtain ⟨c, hc⟩ := hv₀₁_dep hv₁
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hc_ne : c ≠ 0 := fun h ↦ hv₀ (by simpa [h] using hc.symm)
    by_cases hM_zero : M = 0
    · simp [hM_zero]
    obtain ⟨u, v, rfl⟩ := (rank_le_one_iff_exists_vecMulVec M).mp (hS M hM_mem)
    have hu : u ≠ 0 := fun h ↦ hM_zero (by rw [h, zero_vecMulVec_left])
    have hv : v ≠ 0 := fun h ↦ hM_zero (by rw [h, vecMulVec_zero_right])
    have hv_dep : ¬ LinearIndependent F ![v₀, v] := by
      by_cases hu₀u : LinearIndependent F ![u₀, u]
      · have hr : (vecMulVec u₀ v₀ + vecMulVec u v).rank ≤ 1 := hS _ (S.add_mem hM₀_mem hM_mem)
        exact ((rank_vecMulVec_add_le_one_iff u₀ u v₀ v).mp hr).resolve_left
          (not_not_intro hu₀u)
      · rw [linearIndependent_fin2] at hu₀u
        push Not at hu₀u
        obtain ⟨d, hd⟩ := hu₀u hu
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hd
        have hd_ne : d ≠ 0 := fun h ↦ hu₀ (by simpa [h] using hd.symm)
        have hu_eq : u = d⁻¹ • u₀ := by
          rw [← hd, smul_smul, inv_mul_cancel₀ hd_ne, one_smul]
        have hM₁_eq : vecMulVec u₁ v₁ = vecMulVec (c⁻¹ • u₁) v₀ := by
          rw [← hc, vecMulVec_smul, smul_vecMulVec, smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
        have hu₁' : c⁻¹ • u₁ ≠ 0 := smul_ne_zero (inv_ne_zero hc_ne) hu₁
        have hu_li' : LinearIndependent F ![d⁻¹ • u₀, c⁻¹ • u₁] := by
          rw [linearIndependent_fin2]
          refine ⟨hu₁', fun a ha ↦ ?_⟩
          dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
          have ha' : (d * (a * c⁻¹)) • u₁ = u₀ := by
            rw [smul_smul] at ha
            rw [mul_smul, ha, smul_smul, mul_inv_cancel₀ hd_ne, one_smul]
          exact (linearIndependent_fin2.mp hu₀₁_li).2 _ ha'
        have hr : (vecMulVec (d⁻¹ • u₀) v + vecMulVec (c⁻¹ • u₁) v₀).rank ≤ 1 := by
          rw [← hu_eq, ← hM₁_eq]
          exact hS _ (S.add_mem hM_mem hM₁_mem)
        have hdep' :=
          ((rank_vecMulVec_add_le_one_iff (d⁻¹ • u₀) (c⁻¹ • u₁) v v₀).mp hr).resolve_left
            (not_not_intro hu_li')
        intro hli
        apply hdep'
        rw [linearIndependent_fin2] at hli ⊢
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hli ⊢
        refine ⟨hv₀, fun a ha ↦ ?_⟩
        by_cases ha0 : a = 0
        · rw [ha0, zero_smul] at ha
          exact hv (Eq.symm ha)
        · exact hli.2 a⁻¹ (by rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul])
    rw [linearIndependent_fin2] at hv_dep
    push Not at hv_dep
    obtain ⟨a, ha⟩ := hv_dep hv
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
    by_cases ha0 : a = 0
    · exact absurd (by simpa [ha0] using ha.symm) hv₀
    · refine ⟨a⁻¹ • u, ?_⟩
      rw [← ha, vecMulVec_smul, smul_vecMulVec, smul_smul, mul_inv_cancel₀ ha0, one_smul]

end RankOneSubspaces

/-! ### 3. Rectangular Linear Rank-One Preserver Theorem -/

section RectangularPreserver

private lemma exists_smul_eq_of_vecMulVec_eq {F m n : Type*} [Field F]
    {x₁ x₂ : m → F} {w₁ w₂ : n → F} (hne : vecMulVec x₁ w₁ ≠ 0)
    (heq : vecMulVec x₁ w₁ = vecMulVec x₂ w₂) :
    ∃ c : F, c ≠ 0 ∧ w₁ = c • w₂ := by
  obtain ⟨i, hi, j, hj⟩ : ∃ i, x₁ i ≠ 0 ∧ ∃ j, w₁ j ≠ 0 := by
    by_contra! hall
    apply hne
    ext a b
    rw [vecMulVec_apply, Matrix.zero_apply]
    by_cases ha : x₁ a = 0
    · simp [ha]
    · simp [hall a ha b]
  have hij : x₁ i * w₁ j = x₂ i * w₂ j := by
    simpa [vecMulVec_apply] using congrFun (congrFun heq i) j
  have hx₂i : x₂ i ≠ 0 := fun h ↦ by
    rw [h, zero_mul] at hij
    exact mul_ne_zero hi hj hij
  refine ⟨(x₁ i)⁻¹ * x₂ i, mul_ne_zero (inv_ne_zero hi) hx₂i, ?_⟩
  ext k
  have hik : x₁ i * w₁ k = x₂ i * w₂ k := by
    simpa [vecMulVec_apply] using congrFun (congrFun heq i) k
  simp only [Pi.smul_apply, smul_eq_mul]
  calc
    w₁ k = (x₁ i)⁻¹ * (x₁ i * w₁ k) := by rw [← mul_assoc, inv_mul_cancel₀ hi, one_mul]
    _ = (x₁ i)⁻¹ * (x₂ i * w₂ k) := by rw [hik]
    _ = (x₁ i)⁻¹ * x₂ i * w₂ k := by ring

private lemma rank_le_one_map_of_preserves_rank_one {F m n : Type*} [Field F] [Fintype n]
    {T : Matrix m n F →ₗ[F] Matrix m n F}
    (hT_rank : ∀ X : Matrix m n F, X.rank = 1 → (T X).rank = 1)
    {X : Matrix m n F} (hX : X.rank ≤ 1) : (T X).rank ≤ 1 := by
  by_cases hX0 : X = 0
  · simp [hX0]
  · obtain ⟨u, v, rfl⟩ := (rank_le_one_iff_exists_vecMulVec X).mp hX
    have hu : u ≠ 0 := fun h ↦ hX0 (by rw [h, zero_vecMulVec_left])
    have hv : v ≠ 0 := fun h ↦ hX0 (by rw [h, vecMulVec_zero_right])
    exact (hT_rank _ ((rank_vecMulVec_eq_one_iff u v).mpr ⟨hu, hv⟩)).le

private lemma map_rowVecSubmodule_le_of_lt {F m n : Type*} [Field F] [Fintype m] [Fintype n]
    (hlt : Fintype.card n < Fintype.card m) {T : Matrix m n F →ₗ[F] Matrix m n F}
    (hT_inj : Function.Injective T) (hT_rank : ∀ X : Matrix m n F, X.rank = 1 → (T X).rank = 1)
    {v : n → F} (hv : v ≠ 0) :
    ∃ w : n → F, w ≠ 0 ∧ (rowVecSubmodule F v).map T ≤ rowVecSubmodule F w := by
  have hS_rank : ∀ M ∈ (rowVecSubmodule F v).map T, M.rank ≤ 1 := by
    rintro _ ⟨X, hX, rfl⟩
    obtain ⟨u, rfl⟩ := (mem_rowVecSubmodule_iff).mp hX
    exact rank_le_one_map_of_preserves_rank_one hT_rank (rank_vecMulVec_le u v)
  have hS_fin : Module.finrank F ((rowVecSubmodule F v).map T) = Fintype.card m := by
    rw [(Submodule.equivMapOfInjective T hT_inj (rowVecSubmodule F v)).finrank_eq.symm]
    exact finrank_rowVecSubmodule hv
  rcases rank_le_one_subspace_dichotomy _ hS_rank with ⟨u, hu⟩ | ⟨w, hw⟩
  · exfalso
    by_cases hu0 : u = 0
    · have hbot : (rowVecSubmodule F v).map T = ⊥ :=
        le_bot_iff.mp (hu.trans (by simp [hu0]))
      rw [hbot, finrank_bot] at hS_fin
      omega
    · have hle := (Submodule.finrank_mono hu).trans_eq (finrank_colVecSubmodule hu0)
      rw [hS_fin] at hle
      omega
  · have hw0 : w ≠ 0 := by
      intro h0
      have hbot : (rowVecSubmodule F v).map T = ⊥ :=
        le_bot_iff.mp (hw.trans (by simp [h0]))
      rw [hbot, finrank_bot] at hS_fin
      omega
    exact ⟨w, hw0, hw⟩

private lemma map_colVecSubmodule_le_of_lt {F m n : Type*} [Field F] [Fintype m] [Fintype n]
    (hn : 2 ≤ Fintype.card n) (hlt : Fintype.card n < Fintype.card m)
    {T : Matrix m n F →ₗ[F] Matrix m n F} (hT_inj : Function.Injective T)
    (hT_rank : ∀ X : Matrix m n F, X.rank = 1 → (T X).rank = 1) {u : m → F} (hu : u ≠ 0) :
    ∃ a : m → F, a ≠ 0 ∧ (colVecSubmodule F u).map T ≤ colVecSubmodule F a := by
  classical
  have hS_rank : ∀ M ∈ (colVecSubmodule F u).map T, M.rank ≤ 1 := by
    rintro _ ⟨X, hX, rfl⟩
    obtain ⟨v, rfl⟩ := (mem_colVecSubmodule_iff).mp hX
    exact rank_le_one_map_of_preserves_rank_one hT_rank (rank_vecMulVec_le u v)
  have hS_fin : Module.finrank F ((colVecSubmodule F u).map T) = Fintype.card n := by
    rw [(Submodule.equivMapOfInjective T hT_inj (colVecSubmodule F u)).finrank_eq.symm]
    exact finrank_colVecSubmodule hu
  rcases rank_le_one_subspace_dichotomy _ hS_rank with ⟨a, ha⟩ | ⟨w₀, hw₀⟩
  · have ha0 : a ≠ 0 := by
      intro h0
      have hbot : (colVecSubmodule F u).map T = ⊥ :=
        le_bot_iff.mp (ha.trans (by simp [h0]))
      rw [hbot, finrank_bot] at hS_fin
      omega
    exact ⟨a, ha0, ha⟩
  · exfalso
    have hw₀_ne : w₀ ≠ 0 := by
      intro h0
      have hbot : (colVecSubmodule F u).map T = ⊥ :=
        le_bot_iff.mp (hw₀.trans (by simp [h0]))
      rw [hbot, finrank_bot] at hS_fin
      omega
    have hrange : LinearMap.range T ≤ rowVecSubmodule F w₀ := by
      rintro _ ⟨X, rfl⟩
      have hX_sum : X = ∑ i : m, vecMulVec (Pi.single i 1) (X i) := by
        ext r s
        rw [Matrix.sum_apply, Finset.sum_eq_single r]
        · simp [vecMulVec_apply]
        · intro i _ hir
          simp [vecMulVec_apply, Pi.single_eq_of_ne hir.symm]
        · simp
      rw [hX_sum, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hXi : X i = 0
      · rw [hXi, vecMulVec_zero_right, map_zero]
        exact (rowVecSubmodule F w₀).zero_mem
      · obtain ⟨w, _, hw⟩ := map_rowVecSubmodule_le_of_lt hlt hT_inj hT_rank hXi
        have hM_ne : T (vecMulVec u (X i)) ≠ 0 := by
          intro h0
          exact vecMulVec_ne_zero_of_ne hu hXi (hT_inj (h0.trans (map_zero T).symm))
        obtain ⟨x₀, hx₀⟩ := (mem_rowVecSubmodule_iff).mp (hw₀ (Submodule.mem_map_of_mem ⟨X i, rfl⟩))
        obtain ⟨x, hx⟩ := (mem_rowVecSubmodule_iff).mp (hw (Submodule.mem_map_of_mem ⟨u, rfl⟩))
        obtain ⟨c, _, hwc⟩ := exists_smul_eq_of_vecMulVec_eq (hx ▸ hM_ne) (hx.symm.trans hx₀)
        obtain ⟨y, hy⟩ :=
          (mem_rowVecSubmodule_iff).mp (hw (Submodule.mem_map_of_mem ⟨Pi.single i 1, rfl⟩))
        rw [hy, hwc, vecMulVec_smul]
        exact Submodule.smul_mem _ c ⟨y, rfl⟩
    have hdim_range : Module.finrank F (LinearMap.range T) =
        Fintype.card m * Fintype.card n := by
      rw [LinearMap.finrank_range_of_inj hT_inj, Module.finrank_matrix, Module.finrank_self,
        mul_one]
    have hdim_le : Fintype.card m * Fintype.card n ≤ Fintype.card m := by
      rw [← hdim_range, ← finrank_rowVecSubmodule hw₀_ne]
      exact Submodule.finrank_mono hrange
    nlinarith

private lemma coeff_eq_one_of_add_rank_le_one {F m n : Type*} [Field F] [Fintype n]
    {a₀ a₁ : m → F} {b₀ b₁ : n → F} {d : F} (hb₁ : b₁ ≠ 0)
    (ha_li : LinearIndependent F ![a₀, a₁]) (hb_li : LinearIndependent F ![b₀, b₁])
    (hrank : (vecMulVec a₀ (b₀ + b₁) + vecMulVec a₁ (b₀ + d • b₁)).rank ≤ 1) :
    d = 1 := by
  have hbv₂ : b₀ + d • b₁ ≠ 0 := by
    intro h0
    have hneg : (-d) • b₁ = b₀ := by
      rw [neg_smul]
      exact (eq_neg_of_add_eq_zero_left h0).symm
    exact (linearIndependent_fin2.mp hb_li).2 (-d) hneg
  have hdep := ((rank_vecMulVec_add_le_one_iff a₀ a₁ (b₀ + b₁) (b₀ + d • b₁)).mp
    hrank).resolve_left (not_not_intro ha_li)
  rw [linearIndependent_fin2] at hdep
  push Not at hdep
  obtain ⟨k, hk⟩ := hdep hbv₂
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hk
  have hk_rearr : (k * d - 1) • b₁ = (1 - k) • b₀ := by
    ext s
    have hs := congrFun hk s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs ⊢
    calc
      (k * d - 1) * b₁ s = k * (d * b₁ s) - b₁ s := by ring
      _ = (k * (b₀ s + d * b₁ s)) - k * b₀ s - b₁ s := by ring
      _ = (b₀ s + b₁ s) - k * b₀ s - b₁ s := by rw [hs]
      _ = (1 - k) * b₀ s := by ring
  have hk1 : k = 1 := by
    by_contra hne1
    have h1k : 1 - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hne1)
    have hcontra : ((1 - k)⁻¹ * (k * d - 1)) • b₁ = b₀ := by
      rw [mul_smul, hk_rearr, smul_smul, inv_mul_cancel₀ h1k, one_smul]
    exact (linearIndependent_fin2.mp hb_li).2 _ hcontra
  rw [hk1, one_mul, sub_self, zero_smul] at hk_rearr
  have hsub : d - 1 = 0 := by
    by_contra hne_d
    exact hb₁ (by
      ext s
      have hs := congrFun hk_rearr s
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs ⊢
      exact (mul_eq_zero.mp hs).resolve_left hne_d)
  exact sub_eq_zero.mp hsub

private lemma exists_vecMulVec_basis_of_preserves_rank_one_of_lt {F m n : Type*} [Field F]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) (hlt : Fintype.card n < Fintype.card m)
    (T : Matrix m n F →ₗ[F] Matrix m n F) (hT_inj : Function.Injective T)
    (hT_rank : ∀ X : Matrix m n F, X.rank = 1 → (T X).rank = 1) :
    ∃ (a : m → m → F) (b : n → n → F),
      (∀ i, a i ≠ 0) ∧ (∀ j, b j ≠ 0) ∧
        ∀ (i : m) (j : n), T (single i j 1) = vecMulVec (a i) (b j) := by
  have hm_pos : 0 < Fintype.card m := lt_trans (by omega) hlt
  have hn_pos : 0 < Fintype.card n := by omega
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hm_pos
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hn_pos
  let e (i : m) : m → F := Pi.single i 1
  let f (j : n) : n → F := Pi.single j 1
  have he_ne : ∀ i : m, e i ≠ 0 := fun i h ↦ by have hi := congrFun h i; simp [e] at hi
  have hf_ne : ∀ j : n, f j ≠ 0 := fun j h ↦ by have hj := congrFun h j; simp [f] at hj
  choose a₀ ha₀_ne ha₀_map using
    fun i ↦ map_colVecSubmodule_le_of_lt hn hlt hT_inj hT_rank (he_ne i)
  choose b₀ hb₀_ne hb₀_map using
    fun j ↦ map_rowVecSubmodule_le_of_lt hlt hT_inj hT_rank (hf_ne j)
  have hsingle_scale : ∀ (i : m) (j : n),
      ∃ c : F, c ≠ 0 ∧ T (single i j 1) = c • vecMulVec (a₀ i) (b₀ j) := by
    intro i j
    have hE : single i j (1 : F) = vecMulVec (e i) (f j) := single_eq_single_vecMulVec_single i j
    have hE_ne : single i j (1 : F) ≠ 0 := fun h0 ↦ by
      have hij := congrFun (congrFun h0 i) j
      simp at hij
    have hT_ne : T (single i j 1) ≠ 0 := fun h0 ↦
      hE_ne (hT_inj (h0.trans (map_zero T).symm))
    obtain ⟨v, hv⟩ := (mem_colVecSubmodule_iff).mp (ha₀_map i (Submodule.mem_map_of_mem ⟨f j, hE⟩))
    obtain ⟨u, hu⟩ := (mem_rowVecSubmodule_iff).mp (hb₀_map j (Submodule.mem_map_of_mem ⟨e i, hE⟩))
    obtain ⟨c, hc_ne, hvc⟩ := exists_smul_eq_of_vecMulVec_eq (hv ▸ hT_ne) (hv.symm.trans hu)
    refine ⟨c, hc_ne, ?_⟩
    rw [hv, hvc, vecMulVec_smul]
  choose c hc_ne hc_eq using hsingle_scale
  let a (i : m) : m → F := c i j₀ • a₀ i
  let b (j : n) : n → F := ((c i₀ j₀)⁻¹ * c i₀ j) • b₀ j
  let d (i : m) (j : n) : F := (c i j₀)⁻¹ * c i₀ j₀ * (c i₀ j)⁻¹ * c i j
  have ha_ne : ∀ i : m, a i ≠ 0 := fun i ↦ smul_ne_zero (hc_ne i j₀) (ha₀_ne i)
  have hb_ne : ∀ j : n, b j ≠ 0 := fun j ↦
    smul_ne_zero (mul_ne_zero (inv_ne_zero (hc_ne i₀ j₀)) (hc_ne i₀ j)) (hb₀_ne j)
  have hT_d : ∀ (i : m) (j : n), T (single i j 1) = d i j • vecMulVec (a i) (b j) := by
    intro i j
    rw [hc_eq i j]
    dsimp only [a, b, d]
    rw [smul_vecMulVec, vecMulVec_smul, smul_smul, smul_smul]
    congr 1
    have h1 : c i j₀ ≠ 0 := hc_ne i j₀
    have h2 : c i₀ j₀ ≠ 0 := hc_ne i₀ j₀
    have h3 : c i₀ j ≠ 0 := hc_ne i₀ j
    field_simp
  have hT_row₀ : ∀ j : n, T (single i₀ j 1) = vecMulVec (a i₀) (b j) := by
    intro j
    rw [hT_d i₀ j]
    have hd : d i₀ j = 1 := by
      dsimp only [d]
      have h2 : c i₀ j₀ ≠ 0 := hc_ne i₀ j₀
      have h3 : c i₀ j ≠ 0 := hc_ne i₀ j
      field_simp
    rw [hd, one_smul]
  have hT_col₀ : ∀ i : m, T (single i j₀ 1) = vecMulVec (a i) (b j₀) := by
    intro i
    rw [hT_d i j₀]
    have hd : d i j₀ = 1 := by
      dsimp only [d]
      have h1 : c i j₀ ≠ 0 := hc_ne i j₀
      have h2 : c i₀ j₀ ≠ 0 := hc_ne i₀ j₀
      field_simp
    rw [hd, one_smul]
  have ha_li : ∀ i : m, i ≠ i₀ → LinearIndependent F ![a i₀, a i] := by
    intro i hi
    rw [linearIndependent_fin2]
    refine ⟨ha_ne i, fun t ht ↦ ?_⟩
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ht
    have hT_eq : T (t • single i j₀ 1) = T (single i₀ j₀ 1) := by
      rw [map_smul, hT_col₀ i, ← smul_vecMulVec, ht, hT_col₀ i₀]
    have hi_eval := congrFun (congrFun (hT_inj hT_eq) i₀) j₀
    simp [Matrix.smul_apply, single_apply_of_row_ne hi] at hi_eval
  have hb_li : ∀ j : n, j ≠ j₀ → LinearIndependent F ![b j₀, b j] := by
    intro j hj
    rw [linearIndependent_fin2]
    refine ⟨hb_ne j, fun t ht ↦ ?_⟩
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ht
    have hT_eq : T (t • single i₀ j 1) = T (single i₀ j₀ 1) := by
      rw [map_smul, hT_row₀ j, ← vecMulVec_smul, ht, hT_row₀ j₀]
    have hj_eval := congrFun (congrFun (hT_inj hT_eq) i₀) j₀
    simp [Matrix.smul_apply, single_apply_of_col_ne i₀ i₀ hj] at hj_eval
  refine ⟨a, b, ha_ne, hb_ne, fun i j ↦ ?_⟩
  by_cases hi : i = i₀
  · subst hi; exact hT_row₀ j
  · by_cases hj : j = j₀
    · subst hj; exact hT_col₀ i
    · have hsum_X : vecMulVec (e i₀ + e i) (f j₀ + f j) =
          single i₀ j₀ 1 + single i₀ j 1 + single i j₀ 1 + single i j 1 := by
        rw [add_vecMulVec, vecMulVec_add, vecMulVec_add,
          ← single_eq_single_vecMulVec_single, ← single_eq_single_vecMulVec_single,
          ← single_eq_single_vecMulVec_single, ← single_eq_single_vecMulVec_single, ← add_assoc]
      have hTX_eq : T (vecMulVec (e i₀ + e i) (f j₀ + f j)) =
          vecMulVec (a i₀) (b j₀ + b j) + vecMulVec (a i) (b j₀ + d i j • b j) := by
        rw [hsum_X, map_add, map_add, map_add, hT_row₀ j₀, hT_row₀ j, hT_col₀ i, hT_d i j,
          ← vecMulVec_smul, ← vecMulVec_add, add_assoc, ← vecMulVec_add]
      have hTX_rank : (vecMulVec (a i₀) (b j₀ + b j) +
          vecMulVec (a i) (b j₀ + d i j • b j)).rank ≤ 1 := by
        rw [← hTX_eq]
        exact rank_le_one_map_of_preserves_rank_one hT_rank (rank_vecMulVec_le _ _)
      have hd_eq := coeff_eq_one_of_add_rank_le_one (hb_ne j)
        (ha_li i hi) (hb_li j hj) hTX_rank
      rw [hT_d i j, hd_eq, one_smul]

private lemma exists_isUnit_mul_mul_of_preserves_rank_one_of_lt {F m n : Type*} [Field F]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) (hlt : Fintype.card n < Fintype.card m)
    (T : Matrix m n F →ₗ[F] Matrix m n F) (hT_inj : Function.Injective T)
    (hT_rank : ∀ X : Matrix m n F, X.rank = 1 → (T X).rank = 1) :
    ∃ (A : Matrix m m F) (B : Matrix n n F), IsUnit A ∧ IsUnit B ∧ ∀ X, T X = A * X * B := by
  have hm_pos : 0 < Fintype.card m := lt_trans (by omega) hlt
  have hn_pos : 0 < Fintype.card n := by omega
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hm_pos
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hn_pos
  let e (i : m) : m → F := Pi.single i 1
  let f (j : n) : n → F := Pi.single j 1
  have he_ne : ∀ i : m, e i ≠ 0 := fun i h ↦ by have hi := congrFun h i; simp [e] at hi
  have hf_ne : ∀ j : n, f j ≠ 0 := fun j h ↦ by have hj := congrFun h j; simp [f] at hj
  obtain ⟨a, b, _, _, hT_single⟩ :=
    exists_vecMulVec_basis_of_preserves_rank_one_of_lt hn hlt T hT_inj hT_rank
  let A : Matrix m m F := Matrix.of fun r i ↦ a i r
  let B : Matrix n n F := Matrix.of fun j s ↦ b j s
  have hAe : ∀ i : m, A *ᵥ e i = a i := fun i ↦ by
    ext r
    simp only [A, e, mulVec, dotProduct, of_apply]
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk]) (by simp)]
    simp
  have hfB : ∀ j : n, f j ᵥ* B = b j := fun j ↦ by
    ext s
    simp only [B, f, vecMul, dotProduct, of_apply]
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk]) (by simp)]
    simp
  have hT_eq : ∀ X : Matrix m n F, T X = A * X * B := by
    intro X
    have hsum_X : X = ∑ i : m, ∑ j : n, X i j • single i j 1 := by
      conv_lhs => rw [matrix_eq_sum_single X]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_single, smul_eq_mul, mul_one]
    conv_lhs => rw [hsum_X]
    conv_rhs => rw [hsum_X]
    simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [hT_single i j, single_eq_single_vecMulVec_single, mul_vecMulVec, vecMulVec_mul,
      hAe i, hfB j]
  have hA_inj : Function.Injective A.mulVec := by
    intro v₁ v₂ hv
    have hTX : T (vecMulVec v₁ (f j₀)) = T (vecMulVec v₂ (f j₀)) := by
      rw [hT_eq, hT_eq, mul_vecMulVec, mul_vecMulVec, hv]
    have hvec := hT_inj hTX
    by_contra hne
    have hsub : vecMulVec (v₁ - v₂) (f j₀) = 0 := by
      rw [sub_vecMulVec, hvec, sub_self]
    rcases vecMulVec_eq_zero_iff.mp hsub with h0 | h0
    · exact hne (sub_eq_zero.mp h0)
    · exact hf_ne j₀ h0
  have hB_inj : Function.Injective B.vecMul := by
    intro w₁ w₂ hw
    dsimp only at hw
    have hTX : T (vecMulVec (e i₀) w₁) = T (vecMulVec (e i₀) w₂) := by
      rw [hT_eq, hT_eq, Matrix.mul_assoc, Matrix.mul_assoc, vecMulVec_mul, vecMulVec_mul, hw]
    have hvec := hT_inj hTX
    by_contra hne
    have hsub : vecMulVec (e i₀) (w₁ - w₂) = 0 := by
      rw [vecMulVec_sub, hvec, sub_self]
    rcases vecMulVec_eq_zero_iff.mp hsub with h0 | h0
    · exact he_ne i₀ h0
    · exact hne (sub_eq_zero.mp h0)
  exact ⟨A, B, mulVec_injective_iff_isUnit.mp hA_inj, vecMul_injective_iff_isUnit.mp hB_inj,
    hT_eq⟩

/-- **Rectangular linear rank-one preserver theorem** (Marcus–Moyls / Westwick 1967):
over an arbitrary field `F`, if `2 ≤ Fintype.card m`, `2 ≤ Fintype.card n`,
`Fintype.card m ≠ Fintype.card n`, and `T : Matrix m n F →ₗ[F] Matrix m n F` is injective and maps
every rank-`1` matrix to a rank-`1` matrix, then there exist invertible matrices
`A : Matrix m m F` and `B : Matrix n n F` such that `T X = A * X * B` for all `X`. -/
theorem exists_isUnit_mul_mul_of_preserves_rank_one {F m n : Type*} [Field F]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (hm : 2 ≤ Fintype.card m) (hn : 2 ≤ Fintype.card n)
    (hne : Fintype.card m ≠ Fintype.card n)
    (T : Matrix m n F →ₗ[F] Matrix m n F) (hT_inj : Function.Injective T)
    (hT_rank : ∀ X : Matrix m n F, X.rank = 1 → (T X).rank = 1) :
    ∃ (A : Matrix m m F) (B : Matrix n n F), IsUnit A ∧ IsUnit B ∧ ∀ X, T X = A * X * B := by
  rcases hne.lt_or_gt with hlt | hlt
  · let T' : Matrix n m F →ₗ[F] Matrix n m F :=
      (transposeLinearEquiv m n F F).toLinearMap.comp
        (T.comp (transposeLinearEquiv n m F F).toLinearMap)
    have hT'_inj : Function.Injective T' := by
      intro Y₁ Y₂ hY
      apply transpose_injective
      exact hT_inj (transpose_injective hY)
    have hT'_rank : ∀ Y : Matrix n m F, Y.rank = 1 → (T' Y).rank = 1 := by
      intro Y hY
      change (T Yᵀ)ᵀ.rank = 1
      rw [rank_transpose]
      exact hT_rank Yᵀ (by rwa [rank_transpose])
    obtain ⟨A', B', hA', hB', hT'⟩ :=
      exists_isUnit_mul_mul_of_preserves_rank_one_of_lt hm hlt T' hT'_inj hT'_rank
    have hB'_unit : IsUnit B'ᵀ := by
      rw [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
      exact hB'
    have hA'_unit : IsUnit A'ᵀ := by
      rw [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
      exact hA'
    refine ⟨B'ᵀ, A'ᵀ, hB'_unit, hA'_unit, fun X ↦ ?_⟩
    have hX := congrArg transpose (hT' Xᵀ)
    simpa [T', Matrix.transpose_mul, Matrix.mul_assoc] using hX
  · exact exists_isUnit_mul_mul_of_preserves_rank_one_of_lt hn hlt T hT_inj hT_rank

end RectangularPreserver

/-! ### 4. Concrete Witnesses and Sharpness Counterexample -/

section Witnesses

/-- **Positive `Fin 3 × Fin 2` witness**: over `ℚ`, the non-identity linear map
`X ↦ (1 + single 0 1 1) * X * (1 + single 1 0 1)` on `Matrix (Fin 3) (Fin 2) ℚ` satisfies all
hypotheses of `PaperLib.Matrix.exists_isUnit_mul_mul_of_preserves_rank_one` and is represented by
two-sided multiplication by invertible matrices. -/
theorem exists_linearMap_preserves_rank_one_fin_three_two :
    ∃ (T : Matrix (Fin 3) (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin 3) (Fin 2) ℚ),
      T ≠ LinearMap.id ∧
      Function.Injective T ∧
      (∀ X : Matrix (Fin 3) (Fin 2) ℚ, X.rank = 1 → (T X).rank = 1) ∧
      ∃ (A : Matrix (Fin 3) (Fin 3) ℚ) (B : Matrix (Fin 2) (Fin 2) ℚ),
        IsUnit A ∧ IsUnit B ∧ ∀ X, T X = A * X * B := by
  let A₀ : Matrix (Fin 3) (Fin 3) ℚ := 1 + single 0 1 1
  let A₀_inv : Matrix (Fin 3) (Fin 3) ℚ := 1 - single 0 1 1
  let B₀ : Matrix (Fin 2) (Fin 2) ℚ := 1 + single 1 0 1
  let B₀_inv : Matrix (Fin 2) (Fin 2) ℚ := 1 - single 1 0 1
  have hAA : A₀ * A₀_inv = 1 := by
    simp [A₀, A₀_inv, Matrix.add_mul, Matrix.mul_sub, single_mul_single_of_ne]
  have hAA' : A₀_inv * A₀ = 1 := by
    simp [A₀, A₀_inv, Matrix.sub_mul, Matrix.mul_add, single_mul_single_of_ne]
  have hBB : B₀ * B₀_inv = 1 := by
    simp [B₀, B₀_inv, Matrix.add_mul, Matrix.mul_sub, single_mul_single_of_ne]
  have hBB' : B₀_inv * B₀ = 1 := by
    simp [B₀, B₀_inv, Matrix.sub_mul, Matrix.mul_add, single_mul_single_of_ne]
  have hA₀_unit : IsUnit A₀ := ⟨⟨A₀, A₀_inv, hAA, hAA'⟩, rfl⟩
  have hB₀_unit : IsUnit B₀ := ⟨⟨B₀, B₀_inv, hBB, hBB'⟩, rfl⟩
  let T : Matrix (Fin 3) (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin 3) (Fin 2) ℚ :=
    { toFun := fun X ↦ A₀ * X * B₀
      map_add' := fun X Y ↦ by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
  have hT_inj : Function.Injective T := by
    intro X Y hXY
    have h1 := congrArg (fun M ↦ A₀_inv * M * B₀_inv) hXY
    simpa [T, Matrix.mul_assoc, hAA', hBB, Matrix.one_mul, Matrix.mul_one,
      ← Matrix.mul_assoc A₀_inv A₀] using h1
  have hT_rank : ∀ X : Matrix (Fin 3) (Fin 2) ℚ, X.rank = 1 → (T X).rank = 1 := by
    intro X hX
    change (A₀ * X * B₀).rank = 1
    rw [rank_mul_eq_left_of_isUnit_det B₀ (A₀ * X) ((isUnit_iff_isUnit_det _).mp hB₀_unit),
      rank_mul_eq_right_of_isUnit_det A₀ X ((isUnit_iff_isUnit_det _).mp hA₀_unit), hX]
  have hT_ne : T ≠ LinearMap.id := by
    intro hid
    have h00 := congrArg (fun f : Matrix (Fin 3) (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin 3) (Fin 2) ℚ ↦
      f (single 1 0 1) 0 0) hid
    simp [T, A₀, B₀, Matrix.add_mul, Matrix.mul_add] at h00
  exact ⟨T, hT_ne, hT_inj, hT_rank,
    exists_isUnit_mul_mul_of_preserves_rank_one (by decide) (by decide) (by decide)
      T hT_inj hT_rank⟩

/-- **Sharpness `Fin 2 × Fin 2` counterexample**: on `Matrix (Fin 2) (Fin 2) ℚ`, the transpose
map `X ↦ Xᵀ` is injective and preserves rank `1`, yet cannot be represented as `X ↦ A * X * B`.
Hence the rectangularity assumption `Fintype.card m ≠ Fintype.card n` in
`PaperLib.Matrix.exists_isUnit_mul_mul_of_preserves_rank_one` is sharp. -/
theorem transpose_fin_two_rat_preserves_rank_one_not_two_sided_mul :
    Function.Injective (fun X : Matrix (Fin 2) (Fin 2) ℚ ↦ Xᵀ) ∧
    (∀ X : Matrix (Fin 2) (Fin 2) ℚ, X.rank = 1 → Xᵀ.rank = 1) ∧
    ¬ ∃ (A B : Matrix (Fin 2) (Fin 2) ℚ), ∀ X, Xᵀ = A * X * B := by
  refine ⟨transpose_injective, fun X hX ↦ by rwa [rank_transpose], ?_⟩
  rintro ⟨A, B, hAB⟩
  have h1 : A * B = 1 := by
    have h := hAB 1
    simpa [transpose_one, Matrix.mul_one] using h.symm
  have hBA : B * A = 1 := mul_eq_one_comm.mp h1
  let E01 : Matrix (Fin 2) (Fin 2) ℚ := single 0 1 1
  let E10 : Matrix (Fin 2) (Fin 2) ℚ := single 1 0 1
  have hmul : (E01 * E10)ᵀ = E01ᵀ * E10ᵀ := by
    rw [hAB (E01 * E10), hAB E01, hAB E10]
    calc
      A * (E01 * E10) * B = A * E01 * (B * A) * E10 * B := by
        rw [hBA, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = (A * E01 * B) * (A * E10 * B) := by simp [Matrix.mul_assoc]
  have hL : (E01 * E10)ᵀ = single 0 0 (1 : ℚ) := by
    simp [E01, E10]
  have hR : E01ᵀ * E10ᵀ = single 1 1 (1 : ℚ) := by
    simp [E01, E10]
  rw [hL, hR] at hmul
  have h00 := congrFun (congrFun hmul 0) 0
  simp at h00

end Witnesses

end PaperLib.Matrix
