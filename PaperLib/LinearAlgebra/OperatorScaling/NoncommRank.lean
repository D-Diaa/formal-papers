module

public import PaperLib.LinearAlgebra.OperatorScaling.HigmanLinearization
public import PaperLib.LinearAlgebra.OperatorScaling.RationalLinearization
public import PaperLib.LinearAlgebra.OperatorScaling.ShrunkSubspace
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Noncommutative Matrix Rank, Cohn's Inner Rank Equality, and Singularity Equivalences

Develops noncommutative matrix rank $\mathrm{ncrk}(M)$ over `FreeSkewField F X` for
characteristic-zero fields $F$: Cohn's inner-rank equality on degree-$\le 1$ matrices,
shrunk-subspace and Hall zero-block characterizations, Fortin--Reutenauer's factor-$2$ bound,
Higman co-rank preservation, and generic sandwich fullness reduction.

## Main declarations

- `ncRank`, `ncRank_le_innerRank`, `ncRank_le_card_cols`, `ncRank_le_card_rows`,
  `isUnit_map_toFreeSkewField_iff_ncRank_eq`, `rank_evalMatrixBlock_le_mul_ncRank`,
  `dvd_maxBlowupRank_of_charZero`, `not_hasCShrunkSubspace_iff_exists_blowup_rank_of_charZero`.
-/

@[expose] public section

open scoped Kronecker

namespace Matrix

section NoncommRankBasic

/-- **Noncommutative Matrix Rank** $\mathrm{ncrk}(M)$:
division-ring rank of `M : Matrix m n (FreeAlgebra F X)` over Amitsur's universal free skew field
`FreeSkewField F X`. -/
noncomputable def ncRank {m n F X : Type*} [Fintype n] [Field F] [CharZero F]
    (M : Matrix m n (FreeAlgebra F X)) : ℕ :=
  (M.map (FreeAlgebra.toFreeSkewField (F := F) (X := X))).divRingRank

/-- Definitional expansion of `Matrix.ncRank`. -/
theorem ncRank_def {m n F X : Type*} [Fintype n] [Field F] [CharZero F]
    (M : Matrix m n (FreeAlgebra F X)) :
    ncRank M = (M.map (FreeAlgebra.toFreeSkewField (F := F) (X := X))).divRingRank :=
  rfl

/-- `ncRank M` is bounded above by Cohn's inner rank `innerRank M` over `FreeAlgebra F X`. -/
theorem ncRank_le_innerRank {m n F X : Type*} [Fintype n] [Field F] [CharZero F]
    (M : Matrix m n (FreeAlgebra F X)) :
    ncRank M ≤ innerRank M := by
  rw [ncRank_def]
  exact divRingRank_map_le_innerRank FreeAlgebra.toFreeSkewField.toRingHom M

/-- Column bound `ncRank M ≤ Fintype.card n`. -/
theorem ncRank_le_card_cols {m n F X : Type*} [Fintype n] [Field F] [CharZero F]
    (M : Matrix m n (FreeAlgebra F X)) :
    ncRank M ≤ Fintype.card n := by
  rw [ncRank_def]; exact divRingRank_le_card_cols _

/-- Row bound `ncRank M ≤ Fintype.card m`. -/
theorem ncRank_le_card_rows {m n F X : Type*} [Fintype m] [Fintype n] [Field F] [CharZero F]
    (M : Matrix m n (FreeAlgebra F X)) :
    ncRank M ≤ Fintype.card m := by
  rw [ncRank_def]; exact divRingRank_le_card_rows _

/-- Square invertibility over `FreeSkewField F X` is equivalent to `ncRank M = Fintype.card n`. -/
theorem isUnit_map_toFreeSkewField_iff_ncRank_eq {n F X : Type*} [Fintype n] [DecidableEq n]
    [Field F] [CharZero F] (M : Matrix n n (FreeAlgebra F X)) :
    IsUnit (M.map (FreeAlgebra.toFreeSkewField (F := F) (X := X))) ↔
      ncRank M = Fintype.card n := by
  rw [ncRank_def, isUnit_iff_divRingRank_eq]

end NoncommRankBasic

section SchurSpecializationAndBlowupDivisibility

private def finOneSumEquiv (k : ℕ) : Fin 1 ⊕ Fin k ≃ Fin (k + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv x := by
    rcases x with ⟨i, hi⟩ | j
    · obtain rfl : i = 0 := by omega
      rfl
    · simp
  right_inv i := Fin.cases rfl (fun _ ↦ rfl) i

private lemma isUnit_submatrix_equiv_self {n m R : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Ring R] (e : m ≃ n) (M : Matrix n n R) :
    IsUnit (M.submatrix e e) ↔ IsUnit M := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · refine ⟨⟨(u : Matrix m m R).submatrix e.symm e.symm,
      (↑u⁻¹ : Matrix m m R).submatrix e.symm e.symm, ?_, ?_⟩, ?_⟩
    · rw [Matrix.submatrix_mul_equiv _ _ _ e.symm, u.mul_inv, Matrix.submatrix_one_equiv]
    · rw [Matrix.submatrix_mul_equiv _ _ _ e.symm, u.inv_mul, Matrix.submatrix_one_equiv]
    · change (u : Matrix m m R).submatrix e.symm e.symm = M; rw [hu]; ext i j; simp
  · refine ⟨⟨(u : Matrix n n R).submatrix e e, (↑u⁻¹ : Matrix n n R).submatrix e e, ?_, ?_⟩,
      congrArg (fun N ↦ N.submatrix e e) hu⟩
    · rw [Matrix.submatrix_mul_equiv _ _ _ e, u.mul_inv, Matrix.submatrix_one_equiv]
    · rw [Matrix.submatrix_mul_equiv _ _ _ e, u.inv_mul, Matrix.submatrix_one_equiv]

private lemma isUnit_submatrix_row_equiv {m R : Type*} [Fintype m] [DecidableEq m] [Ring R]
    (σ : m ≃ m) (M : Matrix m m R) : IsUnit (M.submatrix σ id) ↔ IsUnit M := by
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨⟨(u : Matrix m m R).submatrix σ.symm id,
    (↑u⁻¹ : Matrix m m R).submatrix id σ.symm, ?_, ?_⟩, ?_⟩,
    fun ⟨u, hu⟩ ↦ ⟨⟨(u : Matrix m m R).submatrix σ id,
      (↑u⁻¹ : Matrix m m R).submatrix id σ, ?_, ?_⟩, congrArg (fun N ↦ N.submatrix σ id) hu⟩⟩
  · change (u : Matrix m m R).submatrix σ.symm (Equiv.refl m) *
        (↑u⁻¹ : Matrix m m R).submatrix (Equiv.refl m) σ.symm = 1
    rw [Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl m), u.mul_inv, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv _ _ _ σ.symm, u.inv_mul, Matrix.submatrix_id_id]
  · change (u : Matrix m m R).submatrix σ.symm id = M; rw [hu]; ext i j; simp
  · change (u : Matrix m m R).submatrix σ (Equiv.refl m) *
        (↑u⁻¹ : Matrix m m R).submatrix (Equiv.refl m) σ = 1
    rw [Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl m), u.mul_inv, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv _ _ _ σ, u.inv_mul, Matrix.submatrix_id_id]

private lemma isUnit_fin_succ_iff_schur {k : ℕ} {R : Type*} [Ring R]
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (u₀ : Rˣ) (hu₀ : (u₀ : R) = M 0 0) :
    IsUnit M ↔
      IsUnit (Matrix.of fun i j : Fin k ↦
        M i.succ j.succ - M i.succ 0 * (↑u₀⁻¹ : R) * M 0 j.succ) := by
  rw [← isUnit_submatrix_equiv_self (finOneSumEquiv k) M]
  let A₁₁ : Matrix (Fin 1) (Fin 1) R := Matrix.of fun _ _ ↦ (u₀ : R)
  let A₁₁_inv : Matrix (Fin 1) (Fin 1) R := Matrix.of fun _ _ ↦ (↑u₀⁻¹ : R)
  let A₁₂ : Matrix (Fin 1) (Fin k) R := Matrix.of fun _ j ↦ M 0 j.succ
  let A₂₁ : Matrix (Fin k) (Fin 1) R := Matrix.of fun i _ ↦ M i.succ 0
  let A₂₂ : Matrix (Fin k) (Fin k) R := Matrix.of fun i j ↦ M i.succ j.succ
  set S : Matrix (Fin k) (Fin k) R :=
    Matrix.of fun i j : Fin k ↦ M i.succ j.succ - M i.succ 0 * (↑u₀⁻¹ : R) * M 0 j.succ
  have hA₁₁_mul : A₁₁ * A₁₁_inv = 1 ∧ A₁₁_inv * A₁₁ = 1 := by
    constructor <;> ext i j <;> obtain rfl : i = 0 := Subsingleton.elim _ _ <;>
      obtain rfl : j = 0 := Subsingleton.elim _ _ <;> simp [A₁₁, A₁₁_inv, Matrix.mul_apply]
  have hS_eq : A₂₂ - A₂₁ * A₁₁_inv * A₁₂ = S := by
    ext i j; simp [S, A₂₂, A₂₁, A₁₁_inv, A₁₂, Matrix.mul_apply, mul_assoc]
  have hM_blk : M.submatrix (finOneSumEquiv k) (finOneSumEquiv k) =
      Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ := by
    ext i j
    rcases i with ⟨i₀, hi₀⟩ | i <;> rcases j with ⟨j₀, hj₀⟩ | j
    · obtain rfl : i₀ = 0 := by omega
      obtain rfl : j₀ = 0 := by omega
      simp [finOneSumEquiv, A₁₁, hu₀]
    · obtain rfl : i₀ = 0 := by omega
      simp [finOneSumEquiv, A₁₂]
    · obtain rfl : j₀ = 0 := by omega
      simp [finOneSumEquiv, A₂₁]
    · simp [finOneSumEquiv, A₂₂]
  let uL : (Matrix (Fin 1 ⊕ Fin k) (Fin 1 ⊕ Fin k) R)ˣ :=
    ⟨Matrix.fromBlocks 1 0 (-(A₂₁ * A₁₁_inv)) 1, Matrix.fromBlocks 1 0 (A₂₁ * A₁₁_inv) 1,
      by simp [Matrix.fromBlocks_multiply], by simp [Matrix.fromBlocks_multiply]⟩
  let uR : (Matrix (Fin 1 ⊕ Fin k) (Fin 1 ⊕ Fin k) R)ˣ :=
    ⟨Matrix.fromBlocks 1 (-(A₁₁_inv * A₁₂)) 0 1, Matrix.fromBlocks 1 (A₁₁_inv * A₁₂) 0 1,
      by simp [Matrix.fromBlocks_multiply], by simp [Matrix.fromBlocks_multiply]⟩
  have hLMR : (uL : Matrix _ _ R) * Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * (uR : Matrix _ _ R) =
      Matrix.fromBlocks A₁₁ 0 0 S := by
    dsimp only [uL, uR]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      Matrix.neg_mul, Matrix.mul_neg]
    have h21 : -(A₂₁ * A₁₁_inv * A₁₁) + A₂₁ = 0 := by
      rw [Matrix.mul_assoc, hA₁₁_mul.2, Matrix.mul_one, neg_add_cancel]
    have h12 : -(A₁₁ * (A₁₁_inv * A₁₂)) + A₁₂ = 0 := by
      rw [← Matrix.mul_assoc, hA₁₁_mul.1, Matrix.one_mul, neg_add_cancel]
    have h22 : -(A₂₁ * A₁₁_inv * A₁₂) + A₂₂ = S := by rw [← hS_eq, sub_eq_add_neg, add_comm]
    rw [h21, h12, h22, Matrix.zero_mul, neg_zero, zero_add]
  rw [hM_blk]
  have hu_conj : IsUnit (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) ↔
      IsUnit (Matrix.fromBlocks A₁₁ 0 0 S) := by
    rw [← hLMR]
    exact ⟨fun h ↦ (uL.isUnit.mul h).mul uR.isUnit, fun h ↦ by
      have h' := (uL⁻¹.isUnit.mul h).mul uR⁻¹.isUnit
      rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
        Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at h'⟩
  rw [hu_conj]
  refine ⟨fun ⟨uB, huB⟩ ↦ ?_, fun ⟨uS, huS⟩ ↦ ?_⟩
  · let W := (↑uB⁻¹ : Matrix (Fin 1 ⊕ Fin k) (Fin 1 ⊕ Fin k) R)
    let W₂₂ : Matrix (Fin k) (Fin k) R := Matrix.of fun i j ↦ W (Sum.inr i) (Sum.inr j)
    have hmul1 := uB.mul_inv; have hmul2 := uB.inv_mul
    rw [huB] at hmul1 hmul2
    have hSW : S * W₂₂ = 1 := Matrix.ext fun i j ↦ by
      have h := congrArg (fun N ↦ N (Sum.inr i) (Sum.inr j)) hmul1
      simpa [W, W₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using h
    have hWS : W₂₂ * S = 1 := Matrix.ext fun i j ↦ by
      have h := congrArg (fun N ↦ N (Sum.inr i) (Sum.inr j)) hmul2
      simpa [W, W₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using h
    exact ⟨⟨S, W₂₂, hSW, hWS⟩, rfl⟩
  · rw [← huS]
    exact ⟨⟨Matrix.fromBlocks A₁₁ 0 0 uS.1, Matrix.fromBlocks A₁₁_inv 0 0 (↑uS⁻¹),
      by simp [Matrix.fromBlocks_multiply, hA₁₁_mul.1],
      by simp [Matrix.fromBlocks_multiply, hA₁₁_mul.2]⟩, rfl⟩

private lemma ratExpr_eval_neg {F X L : Type*} [Field F] [Field L] [Algebra F L] {d : ℕ}
    (G : X → Matrix (Fin d) (Fin d) L) (r : NoncommRatExpr F X) :
    (NoncommRatExpr.neg r).evalMatrix L G = (r.evalMatrix L G).map Neg.neg := by
  rw [NoncommRatExpr.evalMatrix_def]

private lemma ratExpr_eval_add {F X L : Type*} [Field F] [Field L] [Algebra F L] {d : ℕ}
    (G : X → Matrix (Fin d) (Fin d) L) (r₁ r₂ : NoncommRatExpr F X) :
    (NoncommRatExpr.add r₁ r₂).evalMatrix L G =
      match r₁.evalMatrix L G, r₂.evalMatrix L G with
      | some M₁, some M₂ => some (M₁ + M₂) | _, _ => none := by
  rw [NoncommRatExpr.evalMatrix_def]; rfl

private lemma ratExpr_eval_mul {F X L : Type*} [Field F] [Field L] [Algebra F L] {d : ℕ}
    (G : X → Matrix (Fin d) (Fin d) L) (r₁ r₂ : NoncommRatExpr F X) :
    (NoncommRatExpr.mul r₁ r₂).evalMatrix L G =
      match r₁.evalMatrix L G, r₂.evalMatrix L G with
      | some M₁, some M₂ => some (M₁ * M₂) | _, _ => none := by
  rw [NoncommRatExpr.evalMatrix_def]; rfl

private lemma exists_ratExpr_of_poly {F X : Type*} [Field F] [CharZero F] (p : FreeAlgebra F X) :
    ∃ r : { u : NoncommRatExpr F X // u.IsNonDegenerate },
      NoncommRatExpr.toFreeSkewField r = FreeAlgebra.toFreeSkewField p ∧
      ∀ (L : Type*) [Field L] [Algebra F L] {d : ℕ} (G : X → Matrix (Fin d) (Fin d) L),
        r.1.evalMatrix L G = some (FreeAlgebra.lift F G p) := by
  induction p using FreeAlgebra.induction with
  | grade0 c =>
    refine ⟨⟨.const c, NoncommRatExpr.isNonDegenerate_const c⟩,
      (AlgHom.commutes FreeAlgebra.toFreeSkewField c).symm, fun L _ _ d G ↦ ?_⟩
    rw [NoncommRatExpr.evalMatrix_def, Option.some.injEq]
    ext i j; by_cases hij : i = j <;> simp [AlgHom.commutes, Matrix.algebraMap_eq_diagonal, hij]
  | grade1 x =>
    refine ⟨⟨.var x, NoncommRatExpr.isNonDegenerate_var x⟩, ?_, fun L _ _ d G ↦ ?_⟩
    · rw [FreeAlgebra.toFreeSkewField_ι, FreeSkewField.var_def]
    · rw [NoncommRatExpr.evalMatrix_def]; simp
  | add p₁ p₂ ih1 ih2 =>
    obtain ⟨r₁, hr₁, hev₁⟩ := ih1; obtain ⟨r₂, hr₂, hev₂⟩ := ih2
    refine ⟨⟨.add r₁.1 r₂.1, r₁.2.add r₂.2⟩, ?_, fun L _ _ d G ↦ ?_⟩
    · rw [map_add, ← hr₁, ← hr₂, NoncommRatExpr.toFreeSkewField_add]
    · rw [ratExpr_eval_add, hev₁, hev₂, map_add]
  | mul p₁ p₂ ih1 ih2 =>
    obtain ⟨r₁, hr₁, hev₁⟩ := ih1; obtain ⟨r₂, hr₂, hev₂⟩ := ih2
    refine ⟨⟨.mul r₁.1 r₂.1, r₁.2.mul r₂.2⟩, ?_, fun L _ _ d G ↦ ?_⟩
    · rw [map_mul, ← hr₁, ← hr₂, NoncommRatExpr.toFreeSkewField_mul]
    · rw [ratExpr_eval_mul, hev₁, hev₂, map_mul]

private lemma isUnit_toFreeSkewField_of_isUnit_genDiv {F X L D : Type*} [Field F] [CharZero F]
    [Field L] [Algebra F L] [DivisionRing D] {d : ℕ}
    (G : X → Matrix (Fin d) (Fin d) L) (embed : D →+* Matrix (Fin d) (Fin d) L)
    (hinv_spec : ∀ (r : NoncommRatExpr F X) (y : D),
      r.evalMatrix L G = some (embed y) → y ≠ 0 →
        ¬ r.IsRatIdentity ∧ (NoncommRatExpr.inv r).evalMatrix L G = some (embed y⁻¹)) :
    ∀ {r : ℕ} (S : Matrix (Fin r) (Fin r) { u : NoncommRatExpr F X // u.IsNonDegenerate })
      (Y : Matrix (Fin r) (Fin r) D),
      (∀ i j, (S i j).1.evalMatrix L G = some (embed (Y i j))) →
      IsUnit Y → IsUnit (S.map NoncommRatExpr.toFreeSkewField)
  | 0, S, _, _, _ =>
      ⟨⟨1, 1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
  | k + 1, S, Y, hev, hY => by
      obtain ⟨uY, huY⟩ := hY
      have hex_col : ∃ i₀ : Fin (k + 1), Y i₀ 0 ≠ 0 := by
        by_contra hall; push Not at hall
        have hmul := congrArg (fun N : Matrix (Fin (k + 1)) (Fin (k + 1)) D ↦ N 0 0) uY.inv_mul
        rw [huY] at hmul
        simp [Matrix.mul_apply, hall] at hmul
      obtain ⟨i₀, hi₀⟩ := hex_col
      let σ : Fin (k + 1) ≃ Fin (k + 1) := Equiv.swap 0 i₀
      let S' := S.submatrix σ id
      let Y' := Y.submatrix σ id
      have hY'_unit : IsUnit Y' := (isUnit_submatrix_row_equiv σ Y).mpr ⟨uY, huY⟩
      have hY'00 : Y' 0 0 ≠ 0 := by simp [Y', σ, hi₀]
      have hev' : ∀ i j, (S' i j).1.evalMatrix L G = some (embed (Y' i j)) :=
        fun i j ↦ hev (σ i) j
      obtain ⟨hnot_id, hev_inv⟩ := hinv_spec (S' 0 0).1 (Y' 0 0) (hev' 0 0) hY'00
      have hnd_inv : (NoncommRatExpr.inv (S' 0 0).1).IsNonDegenerate :=
        NoncommRatExpr.isNonDegenerate_inv_of_not_isRatIdentity hnot_id
      have hF00_ne : NoncommRatExpr.toFreeSkewField (S' 0 0) ≠ 0 :=
        mt (NoncommRatExpr.toFreeSkewField_eq_zero_iff_isRatIdentity (S' 0 0)).mp hnot_id
      let uF₀ : (FreeSkewField F X)ˣ := Units.mk0 _ hF00_ne
      let uD₀ : Dˣ := Units.mk0 _ hY'00
      let S_sc : Matrix (Fin k) (Fin k) { u : NoncommRatExpr F X // u.IsNonDegenerate } :=
        Matrix.of fun i j ↦
          ⟨.add (S' i.succ j.succ).1
              (.neg (.mul (.mul (S' i.succ 0).1 (.inv (S' 0 0).1)) (S' 0 j.succ).1)),
            (S' i.succ j.succ).2.add (((S' i.succ 0).2.mul hnd_inv).mul (S' 0 j.succ).2).neg⟩
      let Y_sc : Matrix (Fin k) (Fin k) D := Matrix.of fun i j ↦
        Y' i.succ j.succ - Y' i.succ 0 * (↑uD₀⁻¹ : D) * Y' 0 j.succ
      have hev_sc : ∀ i j : Fin k, (S_sc i j).1.evalMatrix L G = some (embed (Y_sc i j)) :=
        fun i j ↦ by
          simp only [S_sc, Y_sc, Matrix.of_apply]
          rw [ratExpr_eval_add, hev' i.succ j.succ, ratExpr_eval_neg, ratExpr_eval_mul,
            ratExpr_eval_mul, hev' i.succ 0, hev_inv, hev' 0 j.succ]
          simp [uD₀, sub_eq_add_neg, map_add, map_neg, map_mul]
      have hY_sc_unit : IsUnit Y_sc := (isUnit_fin_succ_iff_schur Y' uD₀ rfl).mp hY'_unit
      have hF_sc_unit :=
        isUnit_toFreeSkewField_of_isUnit_genDiv G embed hinv_spec S_sc Y_sc hev_sc hY_sc_unit
      have hF_sc_eq : S_sc.map NoncommRatExpr.toFreeSkewField =
          Matrix.of fun i j : Fin k ↦
            (S'.map NoncommRatExpr.toFreeSkewField) i.succ j.succ -
              (S'.map NoncommRatExpr.toFreeSkewField) i.succ 0 * (↑uF₀⁻¹ : FreeSkewField F X) *
                (S'.map NoncommRatExpr.toFreeSkewField) 0 j.succ := by
        ext i j
        simp only [S_sc, Matrix.map_apply, Matrix.of_apply]
        rw [NoncommRatExpr.toFreeSkewField_add (S' i.succ j.succ).2
            (((S' i.succ 0).2.mul hnd_inv).mul (S' 0 j.succ).2).neg,
          NoncommRatExpr.toFreeSkewField_neg (((S' i.succ 0).2.mul hnd_inv).mul (S' 0 j.succ).2),
          NoncommRatExpr.toFreeSkewField_mul ((S' i.succ 0).2.mul hnd_inv) (S' 0 j.succ).2,
          NoncommRatExpr.toFreeSkewField_mul (S' i.succ 0).2 hnd_inv,
          ← NoncommRatExpr.toFreeSkewField_inv (S' 0 0).2 hnot_id hnd_inv]
        simp [uF₀, sub_eq_add_neg]
      have hS'_unit : IsUnit (S'.map NoncommRatExpr.toFreeSkewField) :=
        (isUnit_fin_succ_iff_schur _ uF₀ rfl).mpr (hF_sc_eq ▸ hF_sc_unit)
      have hS'_map : S'.map NoncommRatExpr.toFreeSkewField =
          (S.map NoncommRatExpr.toFreeSkewField).submatrix σ id := rfl
      exact (isUnit_submatrix_row_equiv σ (S.map NoncommRatExpr.toFreeSkewField)).mp
        (hS'_map ▸ hS'_unit)

private def blockFlattenHom {m q D L : Type*} {d : ℕ} [Semiring D] [Semiring L]
    (embed : D →+* Matrix (Fin d) (Fin d) L) (M : Matrix m q D) :
    Matrix (Fin d × m) (Fin d × q) L :=
  Matrix.of fun ki lj ↦ embed (M ki.2 lj.2) ki.1 lj.1

private lemma blockFlattenHom_mul {m p q D L : Type*} [Fintype p] {d : ℕ}
    [Semiring D] [Semiring L] (embed : D →+* Matrix (Fin d) (Fin d) L)
    (P : Matrix m p D) (Q : Matrix p q D) :
    blockFlattenHom embed (P * Q) = blockFlattenHom embed P * blockFlattenHom embed Q := by
  refine Matrix.ext fun ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ ↦ ?_
  simp only [blockFlattenHom, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, map_sum,
    Matrix.sum_apply, map_mul]
  exact Finset.sum_comm

private lemma blockFlattenHom_one {m D L : Type*} [DecidableEq m] {d : ℕ}
    [Semiring D] [Semiring L] (embed : D →+* Matrix (Fin d) (Fin d) L) :
    blockFlattenHom embed (1 : Matrix m m D) = 1 := by
  refine Matrix.ext fun ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ ↦ ?_
  by_cases hj : j₁ = j₂ <;> by_cases hk : k₁ = k₂ <;>
    simp [blockFlattenHom, Matrix.one_apply, hj, hk]

private lemma exists_isUnit_submatrix_of_le_divRingRank {m q D : Type*} [Finite m] [Fintype q]
    [DivisionRing D] (M : Matrix m q D) {r : ℕ} (hr : r ≤ M.divRingRank) :
    ∃ (f_r : Fin r → m) (f_c : Fin r → q), IsUnit (M.submatrix f_r f_c) := by
  classical
  cases nonempty_fintype m
  obtain ⟨s_col, hs_card, hs_li⟩ := M.exists_linearIndependent_cols_card_eq_divRingRank
  have hs_ge : r ≤ s_col.card := hs_card ▸ hr
  let e_c_all : Fin s_col.card ≃ s_col :=
    (finCongr (Fintype.card_coe s_col).symm).trans (Fintype.equivFin s_col).symm
  let f_c : Fin r → q := fun k ↦ (e_c_all ⟨k.1, k.2.trans_le hs_ge⟩).1
  have hf_c_inj : Function.Injective (fun k : Fin r ↦ (⟨k.1, k.2.trans_le hs_ge⟩ :
      Fin s_col.card)) := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  let M₁ : Matrix m (Fin r) D := M.submatrix id f_c
  let uFin : Finset (Fin r) := Finset.univ
  have hM₁_ge := M₁.card_le_divRingRank_of_linearIndependent_cols (s := uFin)
    (((hs_li.comp e_c_all e_c_all.injective).comp _ hf_c_inj).comp
      (Subtype.val : uFin → Fin r) Subtype.val_injective)
  rw [Finset.card_univ, Fintype.card_fin] at hM₁_ge
  have hM₁_rk : M₁.divRingRank = r :=
    le_antisymm (M₁.divRingRank_le_card_cols.trans_eq (Fintype.card_fin r)) hM₁_ge
  let M₁_opT : Matrix (Fin r) m Dᵐᵒᵖ := (M₁.map MulOpposite.op)ᵀ
  obtain ⟨s_row, hs_row_card, hs_row_li⟩ :=
    M₁_opT.exists_linearIndependent_cols_card_eq_divRingRank
  have hT_rk : M₁_opT.divRingRank = r := (divRingRank_map_op_transpose M₁).trans hM₁_rk
  let e_row : Fin r ≃ s_row :=
    (finCongr (by rw [Fintype.card_coe, hs_row_card, hT_rk])).symm.trans
      (Fintype.equivFin s_row).symm
  let f_r : Fin r → m := fun k ↦ (e_row k).1
  let M₂_opT : Matrix (Fin r) (Fin r) Dᵐᵒᵖ := ((M.submatrix f_r f_c).map MulOpposite.op)ᵀ
  have hsub_ge := M₂_opT.card_le_divRingRank_of_linearIndependent_cols (s := uFin)
    ((hs_row_li.comp e_row e_row.injective).comp
      (Subtype.val : uFin → Fin r) Subtype.val_injective)
  rw [Finset.card_univ] at hsub_ge
  refine ⟨f_r, f_c, (isUnit_iff_divRingRank_eq _).mpr ?_⟩
  rw [← divRingRank_map_op_transpose]
  exact le_antisymm M₂_opT.divRingRank_le_card_cols hsub_ge

private lemma rank_blockFlattenHom {m q D L : Type*} [Finite m] [Fintype q] {d : ℕ}
    [DivisionRing D] [Field L] (embed : D →+* Matrix (Fin d) (Fin d) L)
    (M : Matrix m q D) :
    (blockFlattenHom embed M).rank = d * M.divRingRank := by
  classical
  cases nonempty_fintype m
  set ρ := M.divRingRank
  apply le_antisymm
  · obtain ⟨U, V, hUV⟩ := M.exists_eq_mul_fin_divRingRank
    rw [← (blockFlattenHom embed M).divRingRank_eq_rank_of_field,
      (congrArg (blockFlattenHom embed) hUV).trans (blockFlattenHom_mul embed U V)]
    exact (divRingRank_mul_le_left _ _).trans
      ((blockFlattenHom embed U).divRingRank_le_card_cols.trans_eq (by simp [ρ]))
  · obtain ⟨f_r, f_c, u_sub, hu_sub⟩ := exists_isUnit_submatrix_of_le_divRingRank M le_rfl
    have hflat_unit : IsUnit (blockFlattenHom embed (M.submatrix f_r f_c)) :=
      ⟨⟨blockFlattenHom embed u_sub.1, blockFlattenHom embed (↑u_sub⁻¹),
        by rw [← blockFlattenHom_mul, Units.mul_inv, blockFlattenHom_one],
        by rw [← blockFlattenHom_mul, Units.inv_mul, blockFlattenHom_one]⟩,
        congrArg (blockFlattenHom embed) hu_sub⟩
    rw [← (blockFlattenHom embed M).divRingRank_eq_rank_of_field,
      ← show (blockFlattenHom embed (M.submatrix f_r f_c)).divRingRank = d * ρ by
        simpa [ρ] using (isUnit_iff_divRingRank_eq _).mp hflat_unit]
    exact (blockFlattenHom embed M).divRingRank_submatrix_le (Prod.map id f_r) (Prod.map id f_c)

/-- **Block-Evaluation Rank Bound by Noncommutative Rank**: for any characteristic-zero field `F`,
`M : Matrix m n (FreeAlgebra F X)`, `1 ≤ d`, and
`B : X → Matrix (Fin d) (Fin d) (AlgebraicClosure F)`,
the matrix rank of the block evaluation of `M` at `B` is at most `d * ncRank M`. -/
theorem rank_evalMatrixBlock_le_mul_ncRank {m n F X : Type*} [Finite m] [Fintype n]
    [Field F] [CharZero F] {d : ℕ} (hd : 1 ≤ d) (M : Matrix m n (FreeAlgebra F X))
    (B : X → Matrix (Fin d) (Fin d) (AlgebraicClosure F)) :
    (Matrix.of fun (ki : Fin d × m) (lj : Fin d × n) ↦
        FreeAlgebra.lift F B (M ki.2 lj.2) ki.1 lj.1).rank ≤ d * ncRank M := by
  classical
  cases nonempty_fintype m
  obtain ⟨L, _, _, _, G, D, _, embed, _, hmem, hinv_spec, hrk_ge⟩ :=
    NoncommRatExpr.exists_generic_divRing_eval (F := F) (X := X) hd
  choose R_expr hR_fsk hR_ev using fun i j ↦ exists_ratExpr_of_poly (M i j)
  choose M_D hM_D using fun i j ↦ hmem (R_expr i j).1 _ (hR_ev i j L G)
  have hG_eq : (Matrix.of fun (ki : Fin d × m) (lj : Fin d × n) ↦
      FreeAlgebra.lift F G (M ki.2 lj.2) ki.1 lj.1) =
      blockFlattenHom embed (Matrix.of M_D) :=
    Matrix.ext fun ki lj ↦ by simp [blockFlattenHom, hM_D ki.2 lj.2]
  set M_D_mat : Matrix m n D := Matrix.of M_D
  set ρ := M_D_mat.divRingRank
  obtain ⟨f_r, f_c, hY_unit⟩ := exists_isUnit_submatrix_of_le_divRingRank M_D_mat le_rfl
  let S_sub : Matrix (Fin ρ) (Fin ρ) { u : NoncommRatExpr F X // u.IsNonDegenerate } :=
    Matrix.of fun k l ↦ R_expr (f_r k) (f_c l)
  have hS_unit := isUnit_toFreeSkewField_of_isUnit_genDiv G embed hinv_spec S_sub
    (M_D_mat.submatrix f_r f_c)
    (fun k l ↦ by
      dsimp only [S_sub, M_D_mat, Matrix.of_apply, Matrix.submatrix_apply]
      rw [hR_ev _ _ L G, hM_D])
    hY_unit
  have hS_map : S_sub.map NoncommRatExpr.toFreeSkewField =
      (M.map FreeAlgebra.toFreeSkewField).submatrix f_r f_c :=
    Matrix.ext fun k l ↦ hR_fsk (f_r k) (f_c l)
  have hρ_le : ρ ≤ ncRank M := by
    rw [ncRank_def]
    calc ρ = Fintype.card (Fin ρ) := (Fintype.card_fin ρ).symm
      _ = ((M.map FreeAlgebra.toFreeSkewField).submatrix f_r f_c).divRingRank :=
          ((isUnit_iff_divRingRank_eq _).mp (hS_map ▸ hS_unit)).symm
      _ ≤ (M.map FreeAlgebra.toFreeSkewField).divRingRank := divRingRank_submatrix_le _ _ _
  calc (Matrix.of fun (ki : Fin d × m) (lj : Fin d × n) ↦
          FreeAlgebra.lift F B (M ki.2 lj.2) ki.1 lj.1).rank
      ≤ (Matrix.of fun (ki : Fin d × m) (lj : Fin d × n) ↦
          FreeAlgebra.lift F G (M ki.2 lj.2) ki.1 lj.1).rank := hrk_ge M B
    _ = d * ρ := by rw [hG_eq, rank_blockFlattenHom]
    _ ≤ d * ncRank M := Nat.mul_le_mul_left d hρ_le

private lemma evalBlock_noncommPencil_eq_sum_kronecker {ι n F E : Type*} [Fintype ι]
    [Field F] [Field E] [Algebra F E] {d : ℕ} (A : ι → Matrix n n F)
    (B : ι → Matrix (Fin d) (Fin d) E) :
    (Matrix.of fun (ki : Fin d × n) (lj : Fin d × n) ↦
      FreeAlgebra.lift F B (noncommPencil A ki.2 lj.2) ki.1 lj.1) =
      ∑ i : ι, B i ⊗ₖ (A i).map (algebraMap F E) := by
  refine Matrix.ext fun ⟨k, j₁⟩ ⟨l, j₂⟩ ↦ ?_
  simp only [Matrix.of_apply]
  rw [noncommPencil_def, Matrix.sum_apply, map_sum, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, FreeAlgebra.lift_ι_apply,
    AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, Matrix.smul_apply,
    Algebra.smul_def, kroneckerMap_apply, Matrix.map_apply, mul_comm]

/-- **Blow-Up Rank Divisibility over Arbitrary Characteristic-Zero Fields**: for any
`[Field F] [CharZero F]`, `1 ≤ d`, and `A : ι → Matrix n n F`, `d ∣ maxBlowupRank d A`. -/
theorem dvd_maxBlowupRank_of_charZero {ι n F : Type*} [Fintype ι] [Fintype n]
    [Field F] [CharZero F] {d : ℕ} (hd : 1 ≤ d) (A : ι → Matrix n n F) :
    d ∣ maxBlowupRank d A := by
  let instCZ : CharZero (AlgebraicClosure F) :=
    (RingHom.charZero_iff (algebraMap F (AlgebraicClosure F)).injective).mp inferInstance
  obtain ⟨L, _, _, _, G, D, _, embed, _, hmem, _, hrk_ge⟩ :=
    NoncommRatExpr.exists_generic_divRing_eval (F := F) (X := ι) hd
  let instCZL : CharZero L :=
    (RingHom.charZero_iff (algebraMap F L).injective).mp inferInstance
  let M := noncommPencil A
  choose R_expr _ hR_ev using fun i j ↦ exists_ratExpr_of_poly (M i j)
  choose M_D hM_D using fun i j ↦ hmem (R_expr i j).1 _ (hR_ev i j L G)
  have hG_rk_eq : (∑ i : ι, G i ⊗ₖ (A i).map (algebraMap F L)).rank =
      d * (Matrix.of M_D).divRingRank := by
    rw [← evalBlock_noncommPencil_eq_sum_kronecker A G]
    have hG_flat : (Matrix.of fun (ki : Fin d × n) (lj : Fin d × n) ↦
        FreeAlgebra.lift F G (M ki.2 lj.2) ki.1 lj.1) =
        blockFlattenHom embed (Matrix.of M_D) :=
      Matrix.ext fun ki lj ↦ by simp [blockFlattenHom, hM_D ki.2 lj.2]
    rw [hG_flat, rank_blockFlattenHom]
  have hle1 : (∑ i : ι, G i ⊗ₖ (A i).map (algebraMap F L)).rank ≤ maxBlowupRank d A := by
    rw [← maxBlowupRank_map_ringHom d A (algebraMap F L), maxBlowupRank_def]
    refine le_csSup ⟨Fintype.card (Fin d × n), ?_⟩ ⟨G, rfl⟩
    rintro _ ⟨D', rfl⟩
    rw [← (∑ i : ι, D' i ⊗ₖ (A i).map (algebraMap F L)).divRingRank_eq_rank_of_field]
    exact divRingRank_le_card_cols _
  have hle2 : maxBlowupRank d A ≤ (∑ i : ι, G i ⊗ₖ (A i).map (algebraMap F L)).rank := by
    rw [← maxBlowupRank_map_ringHom d A (algebraMap F (AlgebraicClosure F)), maxBlowupRank_def]
    refine csSup_le ⟨0, 0, by simp⟩ ?_
    rintro _ ⟨B, rfl⟩
    rw [← evalBlock_noncommPencil_eq_sum_kronecker A B,
      ← evalBlock_noncommPencil_eq_sum_kronecker A G]
    exact hrk_ge M B
  exact ⟨(Matrix.of M_D).divRingRank, le_antisymm hle2 hle1 |>.trans hG_rk_eq⟩

/-- **Characteristic-Zero Blow-Up Rank Characterization**: over any characteristic-zero field `F`,
`A : ι → Matrix n n F` avoids `(card n - r + 1)`-shrunk subspaces (`r ≤ card n`) iff some `1 ≤ d`
satisfies `d * r ≤ maxBlowupRank d A`. -/
theorem not_hasCShrunkSubspace_iff_exists_blowup_rank_of_charZero {ι n F : Type*} [Fintype ι]
    [Fintype n] [Field F] [CharZero F] {r : ℕ} (hr : r ≤ Fintype.card n)
    (A : ι → Matrix n n F) :
    ¬ HasCShrunkSubspace (Fintype.card n - r + 1) A ↔
      ∃ d : ℕ, 1 ≤ d ∧ d * r ≤ maxBlowupRank d A :=
  not_hasCShrunkSubspace_iff_exists_blowup_rank_of_dvd hr A
    (fun hd ↦ dvd_maxBlowupRank_of_charZero hd A)

end SchurSpecializationAndBlowupDivisibility

section ZeroBlockAndCohnInnerRank

private lemma innerRank_le_card_cols {m n R : Type*} [Fintype n] [Semiring R] (M : Matrix m n R) :
    innerRank M ≤ Fintype.card n := by
  classical
  let e := (Fintype.equivFin n).symm
  refine innerRank_le_of_eq_mul (M.submatrix id e) ((1 : Matrix n n R).submatrix e id) ?_
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm j)]
  · simp
  · intro k _ hk; simp [show e k ≠ j from fun h ↦ hk (e.injective (by simpa using h))]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma innerRank_mul_le {a b R : Type*} [Fintype a] [Fintype b] [Semiring R]
    (X : Matrix a b R) (U : Matrix a a R) (V : Matrix b b R) :
    innerRank (U * X * V) ≤ innerRank X := by
  obtain ⟨K, N, hKN⟩ := exists_eq_mul_innerRank X
  refine innerRank_le_of_eq_mul (U * K) (N * V) ?_
  rw [← Matrix.mul_assoc, Matrix.mul_assoc U K N, ← hKN]

private lemma innerRank_mul_units_eq {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Semiring R] (M : Matrix m n R)
    {P : Matrix m m R} {Q : Matrix n n R}
    (hP : IsUnit P) (hQ : IsUnit Q) :
    innerRank (P * M * Q) = innerRank M := by
  obtain ⟨uP, rfl⟩ := hP; obtain ⟨uQ, rfl⟩ := hQ
  refine le_antisymm (innerRank_mul_le M uP.1 uQ.1) ?_
  have h' := innerRank_mul_le ((uP : Matrix m m R) * M * (uQ : Matrix n n R)) (↑uP⁻¹) (↑uQ⁻¹)
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
    Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at h'

private lemma map_mul_smul_ι_mul {n F X : Type*} [Fintype n] [Field F]
    (P M Q : Matrix n n F) (x : X) :
    P.map (algebraMap F (FreeAlgebra F X)) *
      ((FreeAlgebra.ι F x : FreeAlgebra F X) • M.map (algebraMap F (FreeAlgebra F X))) *
      Q.map (algebraMap F (FreeAlgebra F X)) =
      (FreeAlgebra.ι F x : FreeAlgebra F X) •
        (P * M * Q).map (algebraMap F (FreeAlgebra F X)) := by
  let alg := algebraMap F (FreeAlgebra F X); let z : FreeAlgebra F X := FreeAlgebra.ι F x
  have hL : P.map alg * (z • M.map alg) = z • (P.map alg * M.map alg) := Matrix.ext fun u k₂ ↦ by
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k₁ _ ↦ by
      rw [← mul_assoc, Algebra.commutes (P u k₁) z, mul_assoc]
  have hR (X_m : Matrix n n (FreeAlgebra F X)) : (z • X_m) * Q.map alg = z • (X_m * Q.map alg) :=
    Matrix.ext fun u v ↦ by simp [Matrix.mul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  change P.map alg * (z • M.map alg) * Q.map alg = z • (P * M * Q).map alg
  rw [hL, hR, ← Matrix.map_mul, ← Matrix.map_mul]

private lemma innerRank_le_of_zero_block {n R : Type*} [Fintype n] [Semiring R]
    {p q : ℕ} (M : Matrix n n R) (ep : Fin p ↪ n) (eq : Fin q ↪ n)
    (hzero : ∀ (a : Fin p) (b : Fin q), M (ep a) (eq b) = 0) :
    innerRank M ≤ (Fintype.card n - p) + (Fintype.card n - q) := by
  classical
  let S_r : Finset n := (Finset.univ.map ep)ᶜ
  let S_c : Finset n := (Finset.univ.map eq)ᶜ
  have hcard_r : S_r.card = Fintype.card n - p := by
    rw [Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hcard_c : S_c.card = Fintype.card n - q := by
    rw [Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let e_sum : (S_r ⊕ S_c) ≃ Fin (S_r.card + S_c.card) :=
    ((Fintype.equivFin S_r).sumCongr (Fintype.equivFin S_c)).trans
      (finSumFinEquiv.trans (finCongr (by rw [Fintype.card_coe, Fintype.card_coe])))
  let K₀ : Matrix n (S_r ⊕ S_c) R := Matrix.fromCols
    (Matrix.of fun i (r : S_r) ↦ if i = r.1 then 1 else 0)
    (Matrix.of fun i (s : S_c) ↦ if i ∈ S_r then 0 else M i s.1)
  let N₀ : Matrix (S_r ⊕ S_c) n R := Matrix.fromRows
    (Matrix.of fun (r : S_r) j ↦ M r.1 j)
    (Matrix.of fun (s : S_c) j ↦ if j = s.1 then 1 else 0)
  have hprod : M = (K₀.submatrix id e_sum.symm) * (N₀.submatrix e_sum.symm id) := by
    rw [Matrix.submatrix_mul_equiv K₀ N₀ id e_sum.symm id, Matrix.submatrix_id_id,
      Matrix.fromCols_mul_fromRows]
    refine Matrix.ext fun u v ↦ ?_
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.of_apply]
    by_cases hu : u ∈ S_r
    · have h1 : (∑ r : S_r, (if u = r.1 then (1 : R) else 0) * M r.1 v) = M u v := by
        rw [Finset.sum_eq_single ⟨u, hu⟩]
        · simp
        · rintro ⟨w, hw⟩ _ hne; simp [show u ≠ w from fun h ↦ hne (Subtype.ext h.symm)]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      have h2 : (∑ s : S_c, (if u ∈ S_r then (0 : R) else M u s.1) *
          (if v = s.1 then 1 else 0)) = 0 := by simp [hu]
      rw [h1, h2, add_zero]
    · have h1 : (∑ r : S_r, (if u = r.1 then (1 : R) else 0) * M r.1 v) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by simp [show u ≠ r.1 from fun h ↦ hu (h ▸ r.2)]
      rw [h1, zero_add]
      by_cases hv : v ∈ S_c
      · rw [Finset.sum_eq_single ⟨v, hv⟩]
        · simp [hu]
        · rintro ⟨w, hw⟩ _ hne; simp [show v ≠ w from fun h ↦ hne (Subtype.ext h.symm)]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · have h0 : M u v = 0 := by
          simp only [S_r, Finset.mem_compl, Finset.mem_map, Finset.mem_univ, true_and,
            not_exists] at hu
          simp only [S_c, Finset.mem_compl, Finset.mem_map, Finset.mem_univ, true_and,
            not_exists] at hv
          push Not at hu hv
          obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv
          exact hzero a b
        rw [h0, eq_comm]
        exact Finset.sum_eq_zero fun s _ ↦ by simp [show v ≠ s.1 from fun h ↦ hv (h ▸ s.2)]
  exact (innerRank_le_of_eq_mul _ _ hprod).trans_eq (by rw [hcard_r, hcard_c])

/-- **Hall Zero-Block Characterization of `c`-Shrunk Subspaces**: `A : ι → Matrix n n F` admits a
`c`-shrunk subspace (`c ≤ card n`) iff there exist invertible matrices `P, Q ∈ GL_n(F)` and
coordinate injections `ep : Fin p ↪ n`, `eq : Fin q ↪ n` with `card n + c ≤ p + q` such that every
`P * A i * Q` vanishes on `(ep a, eq b)`. -/
theorem hasCShrunkSubspace_iff_exists_zero_block {ι n F : Type*} [Fintype n] [DecidableEq n]
    [Field F] (c : ℕ) (A : ι → Matrix n n F) :
    HasCShrunkSubspace c A ↔
      ∃ (p q : ℕ) (P Q : Matrix n n F) (ep : Fin p ↪ n) (eq : Fin q ↪ n),
        IsUnit P ∧ IsUnit Q ∧ Fintype.card n + c ≤ p + q ∧
        ∀ i (a : Fin p) (b : Fin q), (P * A i * Q) (ep a) (eq b) = 0 := by
  classical
  refine ⟨fun hsh ↦ ?_, fun ⟨p, q, P, Q, ep, eq, hP, hQ, hpq, hzero⟩ ↦ ?_⟩
  · rw [hasCShrunkSubspace_def] at hsh; rcases hsh with ⟨U, hU⟩
    rw [isCShrunkSubspace_def] at hU; rcases hU with ⟨W, hUW, hdim⟩
    obtain ⟨U_c, hUc⟩ := U.exists_isCompl
    obtain ⟨W_c, hWc⟩ := W.exists_isCompl
    set q := Module.finrank F U
    set w := Module.finrank F W
    set p := Fintype.card n - w
    have hq_add : q + Module.finrank F U_c = Fintype.card n := by
      simpa [q, Module.finrank_pi] using Submodule.finrank_add_eq_of_isCompl hUc
    have hw_add : p + w = Fintype.card n := by
      have h := Submodule.finrank_add_eq_of_isCompl hWc
      rw [Module.finrank_pi] at h; omega
    have hp_eq : Module.finrank F W_c = p := by
      have h := Submodule.finrank_add_eq_of_isCompl hWc
      rw [Module.finrank_pi] at h; omega
    let bU := Module.finBasis F U
    let bUc := Module.finBasis F U_c
    let bWc := (Module.finBasis F W_c).reindex (finCongr hp_eq)
    let bW := Module.finBasis F W
    let e_n_U : (Fin q ⊕ Fin (Module.finrank F U_c)) ≃ n :=
      (finSumFinEquiv.trans (finCongr hq_add)).trans (Fintype.equivFin n).symm
    let e_n_W : (Fin p ⊕ Fin w) ≃ n :=
      (finSumFinEquiv.trans (finCongr hw_add)).trans (Fintype.equivFin n).symm
    let b_dom : Module.Basis n F (n → F) :=
      (bU.prod bUc).map (U.prodEquivOfIsCompl U_c hUc) |>.reindex e_n_U
    let b_cod : Module.Basis n F (n → F) :=
      (bWc.prod bW).map (W_c.prodEquivOfIsCompl W hWc.symm) |>.reindex e_n_W
    let Q : Matrix n n F := Matrix.of fun i j ↦ b_dom j i
    let Q_inv : Matrix n n F := Matrix.of fun j k ↦ b_dom.repr (Pi.single k 1) j
    have hQ_unit : IsUnit Q := by
      have h1 : Q * Q_inv = 1 := Matrix.ext fun i k ↦ by
        have hrepr := congrFun (b_dom.sum_repr (Pi.single k (1 : F))) i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hrepr
        simpa [Q, Q_inv, Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm] using hrepr
      exact isUnit_iff_exists_inv.mpr ⟨Q_inv, h1⟩
    let P_inv : Matrix n n F := Matrix.of fun i j ↦ b_cod j i
    let P : Matrix n n F := Matrix.of fun j k ↦ b_cod.repr (Pi.single k 1) j
    have hP_unit : IsUnit P := by
      have h1 : P_inv * P = 1 := Matrix.ext fun i k ↦ by
        have hrepr := congrFun (b_cod.sum_repr (Pi.single k (1 : F))) i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hrepr
        simpa [P, P_inv, Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm] using hrepr
      exact isUnit_iff_exists_inv'.mpr ⟨P_inv, h1⟩
    let ep : Fin p ↪ n := ⟨fun a ↦ e_n_W (Sum.inl a), fun a₁ a₂ h ↦ Sum.inl.inj (e_n_W.injective h)⟩
    let eq : Fin q ↪ n := ⟨fun b ↦ e_n_U (Sum.inl b), fun b₁ b₂ h ↦ Sum.inl.inj (e_n_U.injective h)⟩
    refine ⟨p, q, P, Q, ep, eq, hP_unit, hQ_unit, by omega, fun i a b ↦ ?_⟩
    have hQb : (fun k ↦ Q k (eq b)) = (bU b : n → F) := by
      ext k
      change b_dom (e_n_U (Sum.inl b)) k = (bU b : n → F) k
      rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
        Module.Basis.prod_apply]
      simp [Submodule.coe_prodEquivOfIsCompl']
    have hAQb_mem : (A i) *ᵥ (bU b : n → F) ∈ W := hUW i ⟨bU b, (bU b).2, rfl⟩
    have hP_vec : ∀ v : n → F, (P *ᵥ v) (ep a) = b_cod.repr v (ep a) := fun v ↦ by
      have hv : v = ∑ k : n, v k • Pi.single k (1 : F) := by ext m; simp [Pi.single_apply]
      conv_rhs => rw [hv, map_sum]
      simp [P, mulVec, dotProduct, mul_comm]
    have hmul_entry : (P * A i * Q) (ep a) (eq b) =
        (P *ᵥ ((A i) *ᵥ (fun k ↦ Q k (eq b)))) (ep a) := by
      simp only [Matrix.mul_apply, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [hmul_entry, hQb, hP_vec]
    have hw_repr : b_cod.repr ((A i) *ᵥ (bU b : n → F)) (ep a) = 0 := by
      set y := (A i) *ᵥ (bU b : n → F)
      have hy_eq : y = ∑ s : Fin w, bW.repr ⟨y, hAQb_mem⟩ s • (bW s : n → F) := by
        have hr := congrArg Subtype.val (bW.sum_repr ⟨y, hAQb_mem⟩)
        rw [Submodule.coe_sum] at hr
        exact hr.symm
      have hbW_cod : ∀ s : Fin w, (bW s : n → F) = b_cod (e_n_W (Sum.inr s)) := fun s ↦ by
        ext k
        rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
          Module.Basis.prod_apply]
        simp [Submodule.coe_prodEquivOfIsCompl']
      let ev_a : (n →₀ F) →+ F :=
        { toFun := fun f ↦ f (ep a), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
      change ev_a (b_cod.repr y) = 0
      rw [hy_eq, map_sum, map_sum]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [map_smul]; change (bW.repr ⟨y, hAQb_mem⟩ s • b_cod.repr (bW s)) (ep a) = 0
      rw [Finsupp.smul_apply, hbW_cod s, b_cod.repr_self, Finsupp.single_eq_of_ne, smul_zero]
      intro h
      cases e_n_W.injective h
    exact hw_repr
  · rw [← hasCShrunkSubspace_scale_iff c A hP hQ]
    set B := fun i ↦ P * A i * Q
    have hp_le : p ≤ Fintype.card n := by
      simpa using Fintype.card_le_of_injective ep ep.injective
    have hq_le : q ≤ Fintype.card n := by
      simpa using Fintype.card_le_of_injective eq eq.injective
    let vU : Fin q → (n → F) := fun b ↦ Pi.single (eq b) 1
    have hvU_li : LinearIndependent F vU := by
      rw [Fintype.linearIndependent_iff]; intro g hg b
      have h := congrFun hg (eq b)
      simpa [vU, Finset.sum_apply, Pi.single_apply, eq.injective.eq_iff] using h
    let U : Submodule F (n → F) := Submodule.span F (Set.range vU)
    have hfinU : Module.finrank F U = q := by rw [finrank_span_eq_card hvU_li, Fintype.card_fin]
    let projP : (n → F) →ₗ[F] (Fin p → F) :=
      { toFun := fun y a ↦ y (ep a)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hproj_surj : Function.Surjective projP := fun z ↦
      ⟨fun k ↦ if h : ∃ a, ep a = k then z h.choose else 0, funext fun a ↦ by
        change (if h : ∃ a', ep a' = ep a then z h.choose else 0) = z a
        have hex : ∃ a', ep a' = ep a := ⟨a, rfl⟩
        rw [dite_eq_left hex, ep.injective hex.choose_spec]⟩
    let W : Submodule F (n → F) := LinearMap.ker projP
    have hfinW : Module.finrank F W + p = Fintype.card n := by
      have hrn := projP.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hproj_surj, finrank_top, Module.finrank_pi,
        Module.finrank_pi, Fintype.card_fin] at hrn
      change p + Module.finrank F W = Fintype.card n at hrn
      omega
    rw [hasCShrunkSubspace_def]
    refine ⟨U, (isCShrunkSubspace_def c B U).mpr ⟨W, fun i ↦ ?_, by omega⟩⟩
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    change projP ((B i) *ᵥ Pi.single (eq b) 1) = 0
    ext a
    simpa [projP, mulVec, dotProduct, Pi.single_apply, B] using hzero i a b

private lemma degree_le_one_matrix_decomp {N F X : Type*} [Finite N] [Field F]
    {M : Matrix N N (FreeAlgebra F X)} (hdeg : ∀ u v, (M u v).totalDegree ≤ 1) :
    ∃ (S : Finset X) (A₀ : Matrix N N F) (A : S → Matrix N N F),
      M = A₀.map (algebraMap F (FreeAlgebra F X)) +
        ∑ x : S, (FreeAlgebra.ι F x.1 : FreeAlgebra F X) •
          (A x).map (algebraMap F (FreeAlgebra F X)) := by
  classical
  cases nonempty_fintype N
  let S : Finset X := Finset.univ.biUnion fun uv : N × N ↦
    ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (M uv.1 uv.2)).coeff.support).biUnion
      fun w ↦ w.toList.toFinset
  let A₀ : Matrix N N F := Matrix.of fun u v ↦ FreeAlgebra.wordCoeff (M u v) 1
  let A : S → Matrix N N F := fun x ↦
    Matrix.of fun u v ↦ FreeAlgebra.wordCoeff (M u v) (FreeMonoid.of x.1)
  refine ⟨S, A₀, A, Matrix.ext fun u v ↦ FreeAlgebra.ext fun w ↦ ?_⟩
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.of_apply, A₀, A, smul_eq_mul]
  have hterm : ∀ x : S,
      (FreeAlgebra.ι F x.1 : FreeAlgebra F X) *
        algebraMap F (FreeAlgebra F X) (FreeAlgebra.wordCoeff (M u v) (FreeMonoid.of x.1)) =
      FreeAlgebra.wordCoeff (M u v) (FreeMonoid.of x.1) • FreeAlgebra.ι F x.1 := fun x ↦ by
    rw [← Algebra.commutes, ← Algebra.smul_def]
  simp_rw [hterm]
  rw [FreeAlgebra.wordCoeff_add, FreeAlgebra.wordCoeff_algebraMap, FreeAlgebra.wordCoeff_sum]
  have hsum_eq : (∑ x : S, FreeAlgebra.wordCoeff
      (FreeAlgebra.wordCoeff (M u v) (FreeMonoid.of x.1) • FreeAlgebra.ι F x.1) w) =
      ∑ x : S, if w.toList = [x.1] then
        FreeAlgebra.wordCoeff (M u v) (FreeMonoid.of x.1) else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [FreeAlgebra.wordCoeff_smul, FreeAlgebra.wordCoeff_ι, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
  rw [hsum_eq]
  rcases hx_list : w.toList with _ | ⟨y, rest⟩
  · have hw1 : w = 1 := FreeMonoid.ext (by simpa using hx_list)
    subst hw1
    simp
  · rcases rest with _ | ⟨z, rest'⟩
    · have hwy : w = FreeMonoid.of y := FreeMonoid.ext (by simpa using hx_list)
      subst hwy
      rw [ite_eq_right (by simp), zero_add]
      by_cases hyS : y ∈ S
      · rw [Finset.sum_eq_single ⟨y, hyS⟩]
        · simp
        · rintro ⟨x, hx⟩ _ hne
          exact ite_eq_right fun h ↦ hne (Subtype.ext (by simpa using h.symm))
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · have h0 : FreeAlgebra.wordCoeff (M u v) (FreeMonoid.of y) = 0 := by
          by_contra hne
          apply hyS
          have hmem : FreeMonoid.of y ∈
              (FreeAlgebra.equivMonoidAlgebraFreeMonoid (M u v)).coeff.support :=
            Finsupp.mem_support_iff.mpr (by rwa [FreeAlgebra.wordCoeff_def] at hne)
          exact Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨FreeMonoid.of y, hmem, by simp⟩⟩
        rw [h0]; refine Eq.symm (Finset.sum_eq_zero fun (x : S) _ ↦ ?_)
        exact ite_eq_right fun (h : [y] = [x.1]) ↦ hyS ((by simpa using h : y = x.1) ▸ x.2)
    · have h0 : FreeAlgebra.wordCoeff (M u v) w = 0 := by
        by_contra hne
        have hlen := (FreeAlgebra.length_le_totalDegree hne).trans (hdeg u v)
        simp [hx_list] at hlen
      rw [h0]; simp

private lemma divRingRank_fromBlocks_offDiag {m n D : Type*} [Fintype m] [Fintype n]
    [DivisionRing D] (M : Matrix m n D) :
    (Matrix.fromBlocks (0 : Matrix m m D) M 0 (0 : Matrix n n D)).divRingRank = M.divRingRank := by
  set B := Matrix.fromBlocks (0 : Matrix m m D) M 0 (0 : Matrix n n D)
  apply le_antisymm
  · obtain ⟨U, V, hUV⟩ := M.exists_eq_mul_fin_divRingRank
    have hB : B = Matrix.fromRows U 0 * Matrix.fromCols 0 V := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;>
        simp [B, hUV, Matrix.mul_apply]
    rw [hB]
    exact (divRingRank_mul_le_left _ _).trans
      ((Matrix.fromRows U 0).divRingRank_le_card_cols.trans_eq (Fintype.card_fin _))
  · have hM : M = B.submatrix Sum.inl Sum.inr := by ext i j; rfl
    conv_lhs => rw [hM]
    exact B.divRingRank_submatrix_le Sum.inl Sum.inr

private lemma innerRank_fromBlocks_offDiag {m n R : Type*} [Finite m] [Finite n]
    [Semiring R] (M : Matrix m n R) :
    innerRank (Matrix.fromBlocks (0 : Matrix m m R) M 0 (0 : Matrix n n R)) = innerRank M := by
  classical
  cases nonempty_fintype m; cases nonempty_fintype n
  set B := Matrix.fromBlocks (0 : Matrix m m R) M 0 (0 : Matrix n n R)
  apply le_antisymm
  · obtain ⟨K, N, hKN⟩ := exists_eq_mul_innerRank M
    refine innerRank_le_of_eq_mul (Matrix.fromRows K 0) (Matrix.fromCols 0 N) ?_
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [B, hKN, Matrix.mul_apply]
  · obtain ⟨K, N, hKN⟩ := exists_eq_mul_innerRank B
    refine innerRank_le_of_eq_mul (K.submatrix Sum.inl id) (N.submatrix id Sum.inr) ?_
    ext i j
    have h := congrArg (fun X ↦ X (Sum.inl i) (Sum.inr j)) hKN
    simpa [B, Matrix.mul_apply] using h

private lemma map_ringHom_det {n R S : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CommRing S] (φ : R →+* S) (M : Matrix n n R) :
    (M.map φ).det = φ M.det := (φ.map_det M).symm

private lemma rank_ge_iff_submatrix_det {m n K : Type*} [Finite m] [Fintype n] [Field K]
    {A : Matrix m n K} {k : ℕ} :
    k ≤ A.rank ↔ ∃ (r : Fin k → m) (c : Fin k → n), (A.submatrix r c).det ≠ 0 := by
  rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨fun ⟨r, c, h⟩ ↦ ⟨r, c, h⟩, fun ⟨r, c, h⟩ ↦ ?_⟩
  have hr : Function.Injective r := fun i j hij ↦ by
    by_contra hne; exact h (Matrix.det_zero_of_row_eq hne (by ext q; simp [hij]))
  have hc : Function.Injective c := fun i j hij ↦ by
    by_contra hne; exact h (Matrix.det_zero_of_column_eq hne (by intro p; simp [hij]))
  exact ⟨⟨r, hr⟩, ⟨c, hc⟩, h⟩

private lemma rank_map_fieldHom {m n F E : Type*} [Finite m] [Fintype n] [Field F] [Field E]
    (f : F →+* E) (M : Matrix m n F) : (M.map f).rank = M.rank :=
  M.rank_map f

private lemma exists_unit_shift_blowup {S N F : Type*} [Fintype S] [Fintype N]
    [Field F] [CharZero F] {d r : ℕ} (A₀ : Matrix N N F) (A : S → Matrix N N F)
    (D : Option S → Matrix (Fin d) (Fin d) F)
    (hrk : d * (r + 1) ≤ (D none ⊗ₖ A₀ + ∑ x : S, D (some x) ⊗ₖ A x).rank) :
    ∃ B₀ : S → Matrix (Fin d) (Fin d) F,
      d * (r + 1) ≤ ((1 : Matrix (Fin d) (Fin d) F) ⊗ₖ A₀ + ∑ x : S, B₀ x ⊗ₖ A x).rank := by
  classical
  let instInf : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  let I_A₀ : Matrix (Fin d × N) (Fin d × N) F := (1 : Matrix (Fin d) (Fin d) F) ⊗ₖ A₀
  let Z_poly : Matrix (Fin d × N) (Fin d × N) (Polynomial F) :=
    (D none ⊗ₖ A₀).map Polynomial.C +
      (Polynomial.X : Polynomial F) • I_A₀.map Polynomial.C +
      ∑ x : S, (D (some x) ⊗ₖ A x).map Polynomial.C
  have heval_Z : ∀ t : F, Z_poly.map (Polynomial.eval t) =
      (D none + t • (1 : Matrix (Fin d) (Fin d) F)) ⊗ₖ A₀ + ∑ x : S, D (some x) ⊗ₖ A x :=
    fun t ↦ Matrix.ext fun ⟨k, u⟩ ⟨l, v⟩ ↦ by
      simp only [Z_poly, I_A₀, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.sum_apply, kroneckerMap_apply, smul_eq_mul, ← Polynomial.coe_evalRingHom,
        map_add, map_mul, map_sum]
      simp [Polynomial.coe_evalRingHom, add_mul, mul_assoc]
  obtain ⟨rF, cF, hdet0⟩ := rank_ge_iff_submatrix_det.mp hrk
  let q_poly : Polynomial F := (Z_poly.submatrix rF cF).det
  have hq_ne : q_poly ≠ 0 := fun h0 ↦ hdet0 <| by
    have hev := heval_Z 0
    simp only [zero_smul, add_zero] at hev
    rw [← hev]
    change (((Z_poly.submatrix rF cF).map (Polynomial.evalRingHom 0)).det) = 0
    rw [map_ringHom_det]
    change (Polynomial.evalRingHom 0) q_poly = 0
    rw [h0, map_zero]
  let p_poly : Polynomial F := (-D none).charpoly
  have hp_ne : p_poly ≠ 0 := (Matrix.charpoly_monic (-D none)).ne_zero
  have hprod_ne : p_poly * q_poly ≠ 0 := mul_ne_zero hp_ne hq_ne
  obtain ⟨t₀, ht₀_not_mem⟩ := Infinite.exists_notMem_finset (p_poly * q_poly).roots.toFinset
  have ht₀_eval : Polynomial.eval t₀ (p_poly * q_poly) ≠ 0 := fun h0 ↦
    ht₀_not_mem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hprod_ne).mpr h0))
  rw [Polynomial.eval_mul] at ht₀_eval
  have hP_det : (D none + t₀ • (1 : Matrix (Fin d) (Fin d) F)).det ≠ 0 := by
    have hchar : Polynomial.eval t₀ p_poly =
        (D none + t₀ • (1 : Matrix (Fin d) (Fin d) F)).det := by
      dsimp only [p_poly]
      rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1; ext k l
      by_cases hkl : k = l <;> simp [Matrix.charmatrix, Matrix.diagonal, hkl, add_comm]
    rw [← hchar]; exact left_ne_zero_of_mul ht₀_eval
  let P := D none + t₀ • (1 : Matrix (Fin d) (Fin d) F)
  have hP_inv : P⁻¹ * P = 1 ∧ P * P⁻¹ = 1 :=
    ⟨Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP_det),
      Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP_det)⟩
  have hZt_rk : d * (r + 1) ≤ (P ⊗ₖ A₀ + ∑ x : S, D (some x) ⊗ₖ A x).rank := by
    rw [← heval_Z t₀]
    refine rank_ge_iff_submatrix_det.mpr ⟨rF, cF, ?_⟩
    change (((Z_poly.submatrix rF cF).map (Polynomial.evalRingHom t₀)).det) ≠ 0
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact right_ne_zero_of_mul ht₀_eval
  refine ⟨fun x ↦ P⁻¹ * D (some x), ?_⟩
  let U_left : Matrix (Fin d × N) (Fin d × N) F := P⁻¹ ⊗ₖ (1 : Matrix N N F)
  let U_inv : Matrix (Fin d × N) (Fin d × N) F := P ⊗ₖ (1 : Matrix N N F)
  have hU_mul : U_inv * U_left = 1 := by
    dsimp only [U_inv, U_left]
    rw [← Matrix.mul_kronecker_mul, hP_inv.2, Matrix.mul_one, Matrix.one_kronecker_one]
  have hid_eq : U_left * (P ⊗ₖ A₀ + ∑ x : S, D (some x) ⊗ₖ A x) =
      (1 : Matrix (Fin d) (Fin d) F) ⊗ₖ A₀ + ∑ x : S, (P⁻¹ * D (some x)) ⊗ₖ A x := by
    dsimp only [U_left]
    rw [Matrix.mul_add, ← Matrix.mul_kronecker_mul, hP_inv.1, Matrix.one_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [← hid_eq, ← divRingRank_eq_rank_of_field]
  calc d * (r + 1) ≤ (P ⊗ₖ A₀ + ∑ x : S, D (some x) ⊗ₖ A x).divRingRank := by
          rwa [divRingRank_eq_rank_of_field]
    _ = (U_inv * (U_left * (P ⊗ₖ A₀ + ∑ x : S, D (some x) ⊗ₖ A x))).divRingRank := by
          rw [← Matrix.mul_assoc, hU_mul, Matrix.one_mul]
    _ ≤ (U_left * (P ⊗ₖ A₀ + ∑ x : S, D (some x) ⊗ₖ A x)).divRingRank :=
          divRingRank_mul_le_right _ _

/-- **Cohn's Theorem: Noncommutative Rank Equals Inner Rank on Degree-`≤ 1` Matrices**: for any
characteristic-zero field `F`, variable set `X`,
and matrix `M : Matrix m n (FreeAlgebra F X)` whose entries have total degree at most `1`,
`ncRank M = innerRank M`. -/
theorem ncRank_eq_innerRank_of_totalDegree_le_one {m n F X : Type*} [Finite m] [Fintype n]
    [Field F] [CharZero F] {M : Matrix m n (FreeAlgebra F X)}
    (hdeg : ∀ i j, (M i j).totalDegree ≤ 1) :
    ncRank M = innerRank M := by
  classical
  cases nonempty_fintype m
  refine le_antisymm (ncRank_le_innerRank M) ?_
  let N := m ⊕ n
  let M_sq : Matrix N N (FreeAlgebra F X) :=
    Matrix.fromBlocks (0 : Matrix m m _) M 0 (0 : Matrix n n _)
  have hnc_eq : ncRank M_sq = ncRank M := by
    rw [ncRank_def, ncRank_def]
    have hmap : M_sq.map FreeAlgebra.toFreeSkewField =
        Matrix.fromBlocks 0 (M.map FreeAlgebra.toFreeSkewField) 0 0 := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [M_sq]
    rw [hmap, divRingRank_fromBlocks_offDiag]
  have hin_eq : innerRank M_sq = innerRank M := innerRank_fromBlocks_offDiag M
  rw [← hnc_eq, ← hin_eq]
  have hdeg_sq : ∀ u v : N, (M_sq u v).totalDegree ≤ 1 := by
    rintro (u | u) (v | v)
    · simp [M_sq]
    · exact hdeg u v
    · simp [M_sq]
    · simp [M_sq]
  obtain ⟨S, A₀, A, hM_decomp⟩ := degree_le_one_matrix_decomp hdeg_sq
  set r := ncRank M_sq
  by_contra hnot_le
  push Not at hnot_le
  have hr_lt_N : r < Fintype.card N := hnot_le.trans_le (innerRank_le_card_cols M_sq)
  let T : Option S → Matrix N N F := fun j ↦ match j with | none => A₀ | some x => A x
  have hnot_shrunk : ¬ HasCShrunkSubspace (Fintype.card N - r) T := by
    intro hsh
    obtain ⟨p, q, P, Q, ep, eq, hP, hQ, hpq, hzero⟩ :=
      (hasCShrunkSubspace_iff_exists_zero_block _ T).mp hsh
    let alg := algebraMap F (FreeAlgebra F X)
    have hP_alg : IsUnit (P.map alg) := RingHom.mapMatrix alg |>.isUnit_map hP
    have hQ_alg : IsUnit (Q.map alg) := RingHom.mapMatrix alg |>.isUnit_map hQ
    have hPMQ_zero : ∀ (a : Fin p) (b : Fin q), (P.map alg * M_sq * Q.map alg) (ep a) (eq b) = 0 :=
      fun a b ↦ by
        rw [hM_decomp, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,
          ← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply, hzero none a b, map_zero, zero_add,
          Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [map_mul_smul_ι_mul P (A x) Q x.1, Matrix.smul_apply, Matrix.map_apply,
          hzero (some x) a b, map_zero, smul_zero]
    have hin_le := innerRank_le_of_zero_block (P.map alg * M_sq * Q.map alg) ep eq hPMQ_zero
    rw [innerRank_mul_units_eq M_sq hP_alg hQ_alg] at hin_le
    have hp_le : p ≤ Fintype.card N := by
      simpa using Fintype.card_le_of_injective ep ep.injective
    have hq_le : q ≤ Fintype.card N := by
      simpa using Fintype.card_le_of_injective eq eq.injective
    omega
  have hc_sub : Fintype.card N - (r + 1) + 1 = Fintype.card N - r := by omega
  obtain ⟨d, hd1, hdr⟩ := (not_hasCShrunkSubspace_iff_exists_blowup_rank_of_charZero
    (r := r + 1) (by omega) T).mp (hc_sub ▸ hnot_shrunk)
  obtain ⟨D, hD_rk⟩ : ∃ D : Option S → Matrix (Fin d) (Fin d) F,
      d * (r + 1) ≤ (∑ j : Option S, D j ⊗ₖ T j).rank := by
    rw [maxBlowupRank_def] at hdr
    by_contra hall; push Not at hall
    have hd_pos : 1 ≤ d * (r + 1) := Nat.mul_pos hd1 (Nat.succ_pos r)
    have hlt : sSup { k : ℕ | ∃ D : Option S → Matrix (Fin d) (Fin d) F,
        (∑ j, D j ⊗ₖ T j).rank = k } ≤ d * (r + 1) - 1 := by
      refine csSup_le ⟨0, 0, by simp⟩ ?_
      rintro _ ⟨D', rfl⟩; have := hall D'; omega
    omega
  have hsum_opt : (∑ j : Option S, D j ⊗ₖ T j) = D none ⊗ₖ A₀ + ∑ x : S, D (some x) ⊗ₖ A x := by
    rw [Fintype.sum_option]
  rw [hsum_opt] at hD_rk
  obtain ⟨B₀, hB₀_rk⟩ := exists_unit_shift_blowup A₀ A D hD_rk
  let K := AlgebraicClosure F
  let B_K : X → Matrix (Fin d) (Fin d) K := fun x ↦
    if hx : x ∈ S then (B₀ ⟨x, hx⟩).map (algebraMap F K) else 0
  have hlift_eq : (Matrix.of fun (ki : Fin d × N) (lj : Fin d × N) ↦
      FreeAlgebra.lift F B_K (M_sq ki.2 lj.2) ki.1 lj.1) =
      (((1 : Matrix (Fin d) (Fin d) F) ⊗ₖ A₀ + ∑ x : S, B₀ x ⊗ₖ A x).map (algebraMap F K)) := by
    refine Matrix.ext fun ⟨k, u⟩ ⟨l, v⟩ ↦ ?_
    simp only [Matrix.of_apply, hM_decomp, Matrix.add_apply, Matrix.map_apply,
      Matrix.sum_apply, map_add, map_sum]
    congr 1
    · by_cases hkl : k = l <;>
        simp [AlgHom.commutes, Matrix.algebraMap_eq_diagonal, kroneckerMap_apply, hkl]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, FreeAlgebra.lift_ι_apply,
        AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
        Matrix.smul_apply, Algebra.smul_def]
      dsimp only [B_K]; rw [dite_eq_left x.2]; simp [Matrix.map_apply, kroneckerMap_apply, mul_comm]
  have hrk_K := rank_map_fieldHom (algebraMap F K)
    ((1 : Matrix (Fin d) (Fin d) F) ⊗ₖ A₀ + ∑ x : S, B₀ x ⊗ₖ A x)
  have hub := rank_evalMatrixBlock_le_mul_ncRank hd1 M_sq B_K
  rw [hlift_eq, hrk_K] at hub
  have hcontra : d * (r + 1) ≤ d * r := hB₀_rk.trans hub
  nlinarith

/-- Every entry of `noncommPencil A` has total degree at most `1`. -/
theorem totalDegree_noncommPencil_le_one {ι m n F : Type*} [Fintype ι] [Field F]
    (A : ι → Matrix m n F) (i : m) (j : n) :
    (noncommPencil A i j).totalDegree ≤ 1 := by
  classical
  rw [noncommPencil_def, Matrix.sum_apply, FreeAlgebra.totalDegree_le_iff]
  intro w hw
  have hex : ∃ k : ι, FreeAlgebra.wordCoeff
      ((FreeAlgebra.ι F k : FreeAlgebra F ι) •
        algebraMap F (FreeAlgebra F ι) (A k i j)) w ≠ 0 := by
    by_contra hall; push Not at hall; apply hw
    have hsum : ∀ s : Finset ι, FreeAlgebra.wordCoeff
        (∑ k ∈ s, (FreeAlgebra.ι F k : FreeAlgebra F ι) •
          algebraMap F (FreeAlgebra F ι) (A k i j)) w = 0 := fun s ↦ by
      refine Finset.cons_induction (FreeAlgebra.wordCoeff_zero w) (fun a t _ ih ↦ ?_) s
      rw [Finset.sum_cons, FreeAlgebra.wordCoeff_add, hall a, ih, add_zero]
    exact hsum Finset.univ
  obtain ⟨k, hk⟩ := hex
  rw [smul_eq_mul, ← Algebra.commutes, ← Algebra.smul_def, FreeAlgebra.wordCoeff_smul,
    smul_eq_mul] at hk
  have hw_ι := right_ne_zero_of_mul hk
  rw [FreeAlgebra.wordCoeff_ι] at hw_ι
  split_ifs at hw_ι with hwk
  · rw [hwk]; simp
  · exact absurd rfl hw_ι

/-- **Shrunk-Subspace Characterization of Noncommutative Pencil Rank**: for `r ≤ Fintype.card n`
and `A : ι → Matrix n n F`,
`ncRank (noncommPencil A) ≤ r ↔ HasCShrunkSubspace (Fintype.card n - r) A`. -/
theorem ncRank_noncommPencil_le_iff_hasCShrunkSubspace {ι n F : Type*} [Fintype ι] [Fintype n]
    [Field F] [CharZero F] {r : ℕ} (hr : r ≤ Fintype.card n) (A : ι → Matrix n n F) :
    ncRank (noncommPencil A) ≤ r ↔ HasCShrunkSubspace (Fintype.card n - r) A := by
  classical
  refine ⟨fun hle ↦ ?_, fun hsh ↦ ?_⟩
  · by_contra hnot
    have hr_lt : r < Fintype.card n := by
      by_contra hge
      obtain rfl : r = Fintype.card n := by omega
      rw [Nat.sub_self] at hnot
      exact hnot (hasCShrunkSubspace_zero A)
    have hc_eq : Fintype.card n - (r + 1) + 1 = Fintype.card n - r := by omega
    obtain ⟨d, hd1, hdr⟩ := (not_hasCShrunkSubspace_iff_exists_blowup_rank_of_charZero
      (r := r + 1) (by omega) A).mp (hc_eq ▸ hnot)
    let K := AlgebraicClosure F
    have hdr_K : d * (r + 1) ≤
        maxBlowupRank d (fun i ↦ (A i).map (algebraMap F K)) := by rwa [maxBlowupRank_map_ringHom]
    rw [maxBlowupRank_def] at hdr_K
    have hexB : ∃ B : ι → Matrix (Fin d) (Fin d) K,
        d * (r + 1) ≤ (∑ i, B i ⊗ₖ (A i).map (algebraMap F K)).rank := by
      by_contra hall; push Not at hall
      have hd_pos : 1 ≤ d * (r + 1) := Nat.mul_pos hd1 (Nat.succ_pos r)
      have hsup : sSup { k : ℕ | ∃ B : ι → Matrix (Fin d) (Fin d) K,
          (∑ i, B i ⊗ₖ (A i).map (algebraMap F K)).rank = k } ≤ d * (r + 1) - 1 := by
        refine csSup_le ⟨0, 0, by simp⟩ ?_
        rintro _ ⟨B, rfl⟩; have := hall B; omega
      omega
    obtain ⟨B, hB_rk⟩ := hexB
    have hlift := evalBlock_noncommPencil_eq_sum_kronecker A B
    have hub := rank_evalMatrixBlock_le_mul_ncRank hd1 (noncommPencil A) B
    rw [hlift] at hub
    have hcontra : d * (r + 1) ≤ d * r := hB_rk.trans (hub.trans (Nat.mul_le_mul_left d hle))
    nlinarith
  · classical
    obtain ⟨p, q, P, Q, ep, eq, hP, hQ, hpq, hzero⟩ :=
      (hasCShrunkSubspace_iff_exists_zero_block _ A).mp hsh
    let alg := algebraMap F (FreeAlgebra F ι)
    have hP_alg : IsUnit (P.map alg) := RingHom.mapMatrix alg |>.isUnit_map hP
    have hQ_alg : IsUnit (Q.map alg) := RingHom.mapMatrix alg |>.isUnit_map hQ
    have hPMQ_zero : ∀ (a : Fin p) (b : Fin q),
        (P.map alg * noncommPencil A * Q.map alg) (ep a) (eq b) = 0 := fun a b ↦ by
      rw [noncommPencil_def, Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_mul_smul_ι_mul P (A i) Q i, Matrix.smul_apply, Matrix.map_apply,
        hzero i a b, map_zero, smul_zero]
    have hin_le := innerRank_le_of_zero_block (P.map alg * noncommPencil A * Q.map alg)
      ep eq hPMQ_zero
    rw [innerRank_mul_units_eq (noncommPencil A) hP_alg hQ_alg] at hin_le
    have hp_le : p ≤ Fintype.card n := by
      simpa using Fintype.card_le_of_injective ep ep.injective
    have hq_le : q ≤ Fintype.card n := by
      simpa using Fintype.card_le_of_injective eq eq.injective
    have hnc_le := ncRank_le_innerRank (noncommPencil A)
    omega

/-- **Shrunk-Subspace Characterization of Cohn Inner Rank on Linear Pencils**: for
`r ≤ Fintype.card n`, `innerRank (noncommPencil A) ≤ r ↔ HasCShrunkSubspace (Fintype.card n - r) A`.
-/
theorem innerRank_noncommPencil_le_iff_hasCShrunkSubspace {ι n F : Type*} [Fintype ι] [Fintype n]
    [Field F] [CharZero F] {r : ℕ} (hr : r ≤ Fintype.card n) (A : ι → Matrix n n F) :
    innerRank (noncommPencil A) ≤ r ↔ HasCShrunkSubspace (Fintype.card n - r) A := by
  rw [← ncRank_eq_innerRank_of_totalDegree_le_one (totalDegree_noncommPencil_le_one A),
    ncRank_noncommPencil_le_iff_hasCShrunkSubspace hr A]

/-- **Invertibility vs Fullness on Degree-`≤ 1` Matrices**: a square matrix
`M : Matrix n n (FreeAlgebra F X)` of degree at most `1` is invertible over `FreeSkewField F X`
if and only if `IsFullMatrix M`. -/
theorem isUnit_map_toFreeSkewField_iff_isFullMatrix {n F X : Type*} [Fintype n] [DecidableEq n]
    [Field F] [CharZero F] {M : Matrix n n (FreeAlgebra F X)}
    (hdeg : ∀ i j, (M i j).totalDegree ≤ 1) :
    IsUnit (M.map (FreeAlgebra.toFreeSkewField (F := F) (X := X))) ↔ IsFullMatrix M := by
  rw [isUnit_map_toFreeSkewField_iff_ncRank_eq, ncRank_eq_innerRank_of_totalDegree_le_one hdeg,
    isFullMatrix_def]

/-- **Non-Fullness of Linear Pencils via Shrunk Subspaces**: `noncommPencil A` is not full over
`FreeAlgebra F ι` (`[Nonempty n]`) if and only if `A` admits a shrunk subspace. -/
theorem not_isFullMatrix_noncommPencil_iff_hasShrunkSubspace {ι n F : Type*} [Fintype ι]
    [Fintype n] [Nonempty n] [Field F] [CharZero F] (A : ι → Matrix n n F) :
    ¬ IsFullMatrix (noncommPencil A) ↔ HasShrunkSubspace A := by
  have hn1 : 1 ≤ Fintype.card n := Fintype.card_pos
  have hle : innerRank (noncommPencil A) ≤ Fintype.card n := innerRank_le_card_cols _
  have hiff : ¬ IsFullMatrix (noncommPencil A) ↔
      innerRank (noncommPencil A) ≤ Fintype.card n - 1 := by
    rw [isFullMatrix_def]; omega
  rw [hiff, innerRank_noncommPencil_le_iff_hasCShrunkSubspace (by omega) A,
    show Fintype.card n - (Fintype.card n - 1) = 1 by omega, ← hasShrunkSubspace_def]

/-- **Hall's Bipartite Zero-Block Criterion for Non-Full Linear Pencils**: `noncommPencil A`
(`[Nonempty n]`) is not full if and only if invertible scalar matrices `P, Q ∈ GL_n(F)` create a
`p × q` zero block in `P * noncommPencil A * Q` with `Fintype.card n < p + q`. -/
theorem not_isFullMatrix_noncommPencil_iff_exists_hall_block {ι n F : Type*} [Fintype ι]
    [Fintype n] [DecidableEq n] [Nonempty n] [Field F] [CharZero F] (A : ι → Matrix n n F) :
    ¬ IsFullMatrix (noncommPencil A) ↔
      ∃ (p q : ℕ) (P Q : Matrix n n F) (ep : Fin p ↪ n) (eq : Fin q ↪ n),
        IsUnit P ∧ IsUnit Q ∧ Fintype.card n < p + q ∧
        ∀ (a : Fin p) (b : Fin q),
          (P.map (algebraMap F (FreeAlgebra F ι)) * noncommPencil A *
            Q.map (algebraMap F (FreeAlgebra F ι))) (ep a) (eq b) = 0 := by
  rw [not_isFullMatrix_noncommPencil_iff_hasShrunkSubspace, hasShrunkSubspace_def,
    hasCShrunkSubspace_iff_exists_zero_block 1 A]
  let alg := algebraMap F (FreeAlgebra F ι)
  refine ⟨fun ⟨p, q, P, Q, ep, eq, hP, hQ, hpq, hzero⟩ ↦
    ⟨p, q, P, Q, ep, eq, hP, hQ, by omega, fun a b ↦ ?_⟩,
    fun ⟨p, q, P, Q, ep, eq, hP, hQ, hpq, hzero⟩ ↦
      ⟨p, q, P, Q, ep, eq, hP, hQ, by omega, fun i a b ↦ ?_⟩⟩
  · rw [noncommPencil_def, Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_mul_smul_ι_mul P (A i) Q i, Matrix.smul_apply, Matrix.map_apply,
      hzero i a b, map_zero, smul_zero]
  · have h := hzero a b
    rw [noncommPencil_def, Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply] at h
    have hcoeff := congrArg (fun f ↦ FreeAlgebra.wordCoeff f (FreeMonoid.of i)) h
    rw [FreeAlgebra.wordCoeff_zero] at hcoeff
    have hsum_coeff : FreeAlgebra.wordCoeff
        (∑ j : ι, (P.map alg * ((FreeAlgebra.ι F j : FreeAlgebra F ι) • (A j).map alg) *
          Q.map alg) (ep a) (eq b)) (FreeMonoid.of i) = (P * A i * Q) (ep a) (eq b) := by
      have hterm : ∀ j : ι, (P.map alg * ((FreeAlgebra.ι F j : FreeAlgebra F ι) • (A j).map alg) *
          Q.map alg) (ep a) (eq b) =
          (P * A j * Q) (ep a) (eq b) • FreeAlgebra.ι F j := fun j ↦ by
        rw [map_mul_smul_ι_mul P (A j) Q j, Matrix.smul_apply, Matrix.map_apply,
          smul_eq_mul, ← Algebra.commutes, ← Algebra.smul_def]
      classical
      simp_rw [hterm]
      rw [FreeAlgebra.wordCoeff_sum, Finset.sum_eq_single i]
      · rw [FreeAlgebra.wordCoeff_smul, FreeAlgebra.wordCoeff_ι_self, smul_eq_mul, mul_one]
      · intro j _ hj
        rw [FreeAlgebra.wordCoeff_smul, FreeAlgebra.wordCoeff_ι, smul_eq_mul,
          ite_eq_right (fun heq ↦ hj (by simpa using heq.symm)),
          mul_zero]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    exact hsum_coeff.symm.trans hcoeff

/-- **Fortin--Reutenauer Factor-2 Bound for Noncommutative Rank**: over any characteristic-zero
field `F`,
`ncRank (noncommPencil A) ≤ 2 * commRank (commPencil A)`. -/
theorem ncRank_noncommPencil_le_two_mul_commRank {ι m n F : Type*} [Fintype ι] [Finite m]
    [Fintype n] [Field F] [CharZero F] (A : ι → Matrix m n F) :
    ncRank (noncommPencil A) ≤ 2 * commRank (commPencil A) :=
  (ncRank_le_innerRank (noncommPencil A)).trans (innerRank_noncommPencil_le_two_mul_commRank A)

end ZeroBlockAndCohnInnerRank

section HigmanAndGenericFullnessReduction

/-- **Higman Linearization Preserves Noncommutative Co-Rank**: `ncRank` of `higmanLinearize M`
equals `ncRank M` plus
the total number of multiplication gates `NoncommPolyFormula.matrixMulGates M`. -/
theorem ncRank_higmanLinearize {m n : ℕ} {F X : Type*} [Field F] [CharZero F]
    (M : Matrix (Fin m) (Fin n) (NoncommPolyFormula F X)) :
    ncRank ((NoncommPolyFormula.higmanLinearize M).linearFormulaMat.map NoncommPolyFormula.eval) =
      ncRank (M.map NoncommPolyFormula.eval) + NoncommPolyFormula.matrixMulGates M := by
  rw [ncRank_def, ncRank_def]
  exact NoncommPolyFormula.divRingRank_higmanLinearize FreeAlgebra.toFreeSkewField.toRingHom M

private def foldAddRatExpr {F X : Type*} [Field F] [CharZero F] :
    List { u : NoncommRatExpr F X // u.IsNonDegenerate } →
      { u : NoncommRatExpr F X // u.IsNonDegenerate }
  | [] => ⟨.const 0, NoncommRatExpr.isNonDegenerate_const 0⟩
  | r :: rs => ⟨.add r.1 (foldAddRatExpr rs).1, r.2.add (foldAddRatExpr rs).2⟩

private def sumProdRatExpr {r : ℕ} {F X : Type*} [Field F] [CharZero F]
    (R_S R_N : Fin r → Fin r → { u : NoncommRatExpr F X // u.IsNonDegenerate })
    (i j : Fin r) : ℕ → { u : NoncommRatExpr F X // u.IsNonDegenerate }
  | 0 => ⟨.const 0, NoncommRatExpr.isNonDegenerate_const 0⟩
  | m + 1 =>
    let acc := sumProdRatExpr R_S R_N i j m
    if hk : m < r then
      ⟨.add acc.1 (.mul (R_S i ⟨m, hk⟩).1 (R_N ⟨m, hk⟩ j).1),
        acc.2.add ((R_S i ⟨m, hk⟩).2.mul (R_N ⟨m, hk⟩ j).2)⟩
    else acc

private lemma inDomain_of_foldAddRatExpr {F X K : Type*} [Field F] [CharZero F] [Field K]
    [Algebra F K]
    {d : ℕ} {B : X → Matrix (Fin d) (Fin d) K} :
    ∀ {L_list : List { u : NoncommRatExpr F X // u.IsNonDegenerate }},
      (foldAddRatExpr L_list).1.InDomain K B → ∀ r ∈ L_list, r.1.InDomain K B
  | [], _, _, hr => absurd hr List.not_mem_nil
  | a :: as, hdom, r, hr => by
      rw [NoncommRatExpr.inDomain_def] at hdom
      dsimp only [foldAddRatExpr] at hdom
      rw [ratExpr_eval_add] at hdom
      cases ha : a.1.evalMatrix K B <;> cases has : (foldAddRatExpr as).1.evalMatrix K B <;>
        rw [ha, has] at hdom <;>
        simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true] at hdom
      rcases List.mem_cons.mp hr with rfl | hmem
      · rw [NoncommRatExpr.inDomain_def, ha]; rfl
      · exact inDomain_of_foldAddRatExpr
          (by rw [NoncommRatExpr.inDomain_def, has]; rfl) r hmem

private lemma exists_evalMatrixBlock_isUnit_of_isUnit_toFreeSkewField {r : ℕ} {F X : Type*}
    [Field F] [CharZero F] {S : Matrix (Fin r) (Fin r) (FreeAlgebra F X)}
    (hS : IsUnit (S.map (FreeAlgebra.toFreeSkewField (F := F) (X := X)))) :
    ∃ (d : ℕ) (_ : 1 ≤ d) (B : X → Matrix (Fin d) (Fin d) (AlgebraicClosure F)),
      IsUnit (Matrix.of fun (ki : Fin d × Fin r) (lj : Fin d × Fin r) ↦
        FreeAlgebra.lift F B (S ki.2 lj.2) ki.1 lj.1) := by
  classical
  obtain ⟨uS, huS⟩ := hS
  choose R_S hR_S_fsk hR_S_ev using fun i j : Fin r ↦ exists_ratExpr_of_poly (S i j)
  let N_fsk : Matrix (Fin r) (Fin r) (FreeSkewField F X) := ↑uS⁻¹
  let R_N : Fin r → Fin r → { u : NoncommRatExpr F X // u.IsNonDegenerate } :=
    fun i j ↦ Quotient.out (N_fsk i j)
  have hR_N_fsk : ∀ i j, NoncommRatExpr.toFreeSkewField (R_N i j) = N_fsk i j :=
    fun i j ↦ Quotient.out_eq (N_fsk i j)
  let sumProd := sumProdRatExpr R_S R_N
  let Err (i j : Fin r) : { u : NoncommRatExpr F X // u.IsNonDegenerate } :=
    let δ : F := if i = j then 1 else 0
    ⟨.add (sumProd i j r).1 (.neg (.const δ)),
      (sumProd i j r).2.add (NoncommRatExpr.isNonDegenerate_const δ).neg⟩
  let allExprs : List { u : NoncommRatExpr F X // u.IsNonDegenerate } :=
    ((Finset.univ : Finset (Fin r × Fin r)).toList.map fun ij ↦ R_N ij.1 ij.2) ++
      ((Finset.univ : Finset (Fin r × Fin r)).toList.map fun ij ↦ Err ij.1 ij.2)
  have hnd_all := (foldAddRatExpr allExprs).2
  rw [NoncommRatExpr.isNonDegenerate_def] at hnd_all
  obtain ⟨d, hd1, B, hdom_all⟩ := hnd_all
  let K := AlgebraicClosure F
  have hdom_mem := inDomain_of_foldAddRatExpr hdom_all
  have hN_dom : ∀ i j : Fin r, (R_N i j).1.InDomain K B := fun i j ↦
    hdom_mem (R_N i j) (List.mem_append_left _
      (List.mem_map.mpr ⟨(i, j), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩))
  choose N_B hN_B using fun i j : Fin r ↦
    Option.isSome_iff_exists.mp ((NoncommRatExpr.inDomain_def _ _ _).mp (hN_dom i j))
  have hsum_spec : ∀ (i j : Fin r) (m : ℕ), m ≤ r →
      NoncommRatExpr.toFreeSkewField (sumProd i j m) =
        (∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ k.1 < m),
          FreeAlgebra.toFreeSkewField (S i k) * N_fsk k j) ∧
      (sumProd i j m).1.evalMatrix K B =
        some (∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ k.1 < m),
          FreeAlgebra.lift F B (S i k) * N_B k j) := fun i j m ↦ by
    induction m with
    | zero =>
      intro _
      refine ⟨by simp [sumProd, sumProdRatExpr, NoncommRatExpr.toFreeSkewField_const], ?_⟩
      have hfilt0 : Finset.univ.filter (fun k : Fin r ↦ k.1 < 0) = ∅ := by ext k; simp
      rw [hfilt0, Finset.sum_empty]
      change (NoncommRatExpr.const (0 : F)).evalMatrix K B = some 0
      rw [NoncommRatExpr.evalMatrix_def]; simp
    | succ m ih =>
      intro hmr
      have hlt_r : m < r := hmr
      obtain ⟨ih_fsk, ih_ev⟩ := ih (by omega)
      have hfilt : Finset.univ.filter (fun k : Fin r ↦ k.1 < m + 1) =
          insert (⟨m, hlt_r⟩ : Fin r) (Finset.univ.filter fun k : Fin r ↦ k.1 < m) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot_m : (⟨m, hlt_r⟩ : Fin r) ∉ Finset.univ.filter (fun k : Fin r ↦ k.1 < m) := by simp
      have hstep : sumProd i j (m + 1) =
          ⟨.add (sumProd i j m).1 (.mul (R_S i ⟨m, hlt_r⟩).1 (R_N ⟨m, hlt_r⟩ j).1),
            (sumProd i j m).2.add ((R_S i ⟨m, hlt_r⟩).2.mul (R_N ⟨m, hlt_r⟩ j).2)⟩ := by
        simp only [sumProd, sumProdRatExpr, dite_eq_left hlt_r]
      rw [hstep, hfilt, Finset.sum_insert hnot_m, Finset.sum_insert hnot_m]
      refine ⟨?_, ?_⟩
      · rw [NoncommRatExpr.toFreeSkewField_add (sumProd i j m).2
            ((R_S i ⟨m, hlt_r⟩).2.mul (R_N ⟨m, hlt_r⟩ j).2), ih_fsk,
          NoncommRatExpr.toFreeSkewField_mul (R_S i ⟨m, hlt_r⟩).2 (R_N ⟨m, hlt_r⟩ j).2,
          hR_S_fsk, hR_N_fsk, add_comm]
      · change ((sumProd i j m).1.add
            ((R_S i ⟨m, hlt_r⟩).1.mul (R_N ⟨m, hlt_r⟩ j).1)).evalMatrix K B = _
        rw [ratExpr_eval_add, ih_ev, ratExpr_eval_mul, hR_S_ev i ⟨m, hlt_r⟩ K B, hN_B,
          Option.some.injEq, add_comm]
  have hmul_entry : ∀ i j : Fin r,
      (∑ k : Fin r, FreeAlgebra.lift F B (S i k) * N_B k j) =
        if i = j then 1 else 0 := fun i j ↦ by
    obtain ⟨hfsk, hev_sum⟩ := hsum_spec i j r le_rfl
    have hfilt_all : Finset.univ.filter (fun k : Fin r ↦ k.1 < r) = Finset.univ := by
      ext k; simp
    rw [hfilt_all] at hfsk hev_sum
    have hErr_fsk : NoncommRatExpr.toFreeSkewField (Err i j) = 0 := by
      let δ : F := if i = j then 1 else 0
      change NoncommRatExpr.toFreeSkewField
        ⟨.add (sumProd i j r).1 (.neg (.const δ)),
          (sumProd i j r).2.add (NoncommRatExpr.isNonDegenerate_const δ).neg⟩ = 0
      rw [NoncommRatExpr.toFreeSkewField_add (sumProd i j r).2
          (NoncommRatExpr.isNonDegenerate_const δ).neg, hfsk,
        NoncommRatExpr.toFreeSkewField_neg (NoncommRatExpr.isNonDegenerate_const δ),
        NoncommRatExpr.toFreeSkewField_const]
      have hunit := congrArg (fun M ↦ M i j) uS.mul_inv
      rw [huS] at hunit
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at hunit
      change (∑ k, FreeAlgebra.toFreeSkewField (S i k) * (↑uS⁻¹ : Matrix _ _ _) k j) +
        -algebraMap F _ δ = 0
      rw [hunit]; dsimp only [δ]; split_ifs <;> simp
    have hid_Err :=
      (NoncommRatExpr.toFreeSkewField_eq_zero_iff_isRatIdentity (Err i j)).mp hErr_fsk
    have hev_Err : (Err i j).1.evalMatrix K B =
        some ((∑ k : Fin r, FreeAlgebra.lift F B (S i k) * N_B k j) -
          (if i = j then 1 else 0)) := by
      dsimp only [Err]
      rw [ratExpr_eval_add, hev_sum, ratExpr_eval_neg, NoncommRatExpr.evalMatrix_def]
      simp only [Option.map_some, Option.some.injEq, sub_eq_add_neg]
      congr 1; split_ifs <;> simp
    rw [NoncommRatExpr.isRatIdentity_def] at hid_Err
    exact sub_eq_zero.mp (hid_Err d hd1 B _ hev_Err)
  let S_blk : Matrix (Fin d × Fin r) (Fin d × Fin r) K := Matrix.of fun ki lj ↦
    FreeAlgebra.lift F B (S ki.2 lj.2) ki.1 lj.1
  let N_blk : Matrix (Fin d × Fin r) (Fin d × Fin r) K := Matrix.of fun ki lj ↦
    N_B ki.2 lj.2 ki.1 lj.1
  have hblk_mul : S_blk * N_blk = 1 := Matrix.ext fun ⟨k₁, i⟩ ⟨k₂, j⟩ ↦ by
    have hij := congrArg (fun M : Matrix (Fin d) (Fin d) K ↦ M k₁ k₂) (hmul_entry i j)
    simp only [Matrix.sum_apply, Matrix.mul_apply] at hij
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    dsimp only [S_blk, N_blk, Matrix.of_apply]
    rw [hij]
    by_cases h1 : i = j <;> by_cases h2 : k₁ = k₂ <;> simp [Matrix.one_apply, h1, h2]
  exact ⟨d, hd1, B, isUnit_iff_exists_inv.mpr ⟨N_blk, hblk_mul⟩⟩

/-- Injective variable renamings `f : X → Y` preserve `ncRank`. -/
theorem ncRank_map_ι_injective {m n F X Y : Type*} [Finite m] [Fintype n] [Field F] [CharZero F]
    {f : X → Y} (hf : Function.Injective f) (M : Matrix m n (FreeAlgebra F X)) :
    ncRank (M.map (FreeAlgebra.lift F (fun x ↦ FreeAlgebra.ι F (f x)))) = ncRank M := by
  classical
  cases nonempty_fintype m
  set M_Y := M.map (FreeAlgebra.lift F (fun x ↦ FreeAlgebra.ι F (f x)))
  apply le_antisymm
  · obtain ⟨f_r, f_c, hunit_Y⟩ :=
      exists_isUnit_submatrix_of_le_divRingRank (M_Y.map FreeAlgebra.toFreeSkewField)
        (r := ncRank M_Y) (ncRank_def M_Y).le
    obtain ⟨d, hd1, B_Y, hB_Y_unit⟩ :=
      exists_evalMatrixBlock_isUnit_of_isUnit_toFreeSkewField (S := M_Y.submatrix f_r f_c) hunit_Y
    let B_X : X → Matrix (Fin d) (Fin d) (AlgebraicClosure F) := B_Y ∘ f
    have hcomp : (FreeAlgebra.lift F B_Y).comp (FreeAlgebra.lift F (fun x ↦ FreeAlgebra.ι F (f x)))
        = FreeAlgebra.lift F B_X := by
      apply FreeAlgebra.hom_ext; ext x; simp [B_X]
    have hblk_eq : (Matrix.of fun (ki : Fin d × Fin (ncRank M_Y))
        (lj : Fin d × Fin (ncRank M_Y)) ↦
        FreeAlgebra.lift F B_X ((M.submatrix f_r f_c) ki.2 lj.2) ki.1 lj.1) =
        (Matrix.of fun ki lj ↦
          FreeAlgebra.lift F B_Y ((M_Y.submatrix f_r f_c) ki.2 lj.2) ki.1 lj.1) := by
      ext ki lj; rw [← hcomp]; rfl
    have hrk_eq : (Matrix.of fun (ki : Fin d × Fin (ncRank M_Y))
        (lj : Fin d × Fin (ncRank M_Y)) ↦
        FreeAlgebra.lift F B_X ((M.submatrix f_r f_c) ki.2 lj.2) ki.1 lj.1).rank =
        d * ncRank M_Y := by
      rw [hblk_eq, ← divRingRank_eq_rank_of_field,
        (isUnit_iff_divRingRank_eq _).mp hB_Y_unit, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin]
    have hub := rank_evalMatrixBlock_le_mul_ncRank hd1 (M.submatrix f_r f_c) B_X
    rw [hrk_eq] at hub
    have hsub_le : ncRank (M.submatrix f_r f_c) ≤ ncRank M :=
      divRingRank_submatrix_le (M.map FreeAlgebra.toFreeSkewField) f_r f_c
    exact ((Nat.mul_le_mul_left_iff hd1).mp hub).trans hsub_le
  · obtain ⟨f_r, f_c, hunit_X⟩ :=
      exists_isUnit_submatrix_of_le_divRingRank (M.map FreeAlgebra.toFreeSkewField)
        (r := ncRank M) (ncRank_def M).le
    obtain ⟨d, hd1, B_X, hB_X_unit⟩ :=
      exists_evalMatrixBlock_isUnit_of_isUnit_toFreeSkewField (S := M.submatrix f_r f_c) hunit_X
    let B_Y : Y → Matrix (Fin d) (Fin d) (AlgebraicClosure F) := fun y ↦
      if hy : ∃ x, f x = y then B_X hy.choose else 0
    have hBY_f : B_Y ∘ f = B_X := funext fun x ↦ by
      dsimp only [Function.comp_apply, B_Y]
      have hex : ∃ x', f x' = f x := ⟨x, rfl⟩
      rw [dite_eq_left hex, hf hex.choose_spec]
    have hcomp : (FreeAlgebra.lift F B_Y).comp (FreeAlgebra.lift F (fun x ↦ FreeAlgebra.ι F (f x)))
        = FreeAlgebra.lift F B_X := by
      apply FreeAlgebra.hom_ext; ext x; simp [← hBY_f]
    have hblk_eq : (Matrix.of fun (ki : Fin d × Fin (ncRank M))
        (lj : Fin d × Fin (ncRank M)) ↦
        FreeAlgebra.lift F B_Y ((M_Y.submatrix f_r f_c) ki.2 lj.2) ki.1 lj.1) =
        (Matrix.of fun ki lj ↦
          FreeAlgebra.lift F B_X ((M.submatrix f_r f_c) ki.2 lj.2) ki.1 lj.1) := by
      ext ki lj; rw [← hcomp]; rfl
    have hrk_eq : (Matrix.of fun (ki : Fin d × Fin (ncRank M))
        (lj : Fin d × Fin (ncRank M)) ↦
        FreeAlgebra.lift F B_Y ((M_Y.submatrix f_r f_c) ki.2 lj.2) ki.1 lj.1).rank =
        d * ncRank M := by
      rw [hblk_eq, ← divRingRank_eq_rank_of_field,
        (isUnit_iff_divRingRank_eq _).mp hB_X_unit, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin]
    have hub := rank_evalMatrixBlock_le_mul_ncRank hd1 (M_Y.submatrix f_r f_c) B_Y
    rw [hrk_eq] at hub
    have hsub_le : ncRank (M_Y.submatrix f_r f_c) ≤ ncRank M_Y :=
      divRingRank_submatrix_le (M_Y.map FreeAlgebra.toFreeSkewField) f_r f_c
    exact ((Nat.mul_le_mul_left_iff hd1).mp hub).trans hsub_le

/-- **Generic Matrix Multiplication Reduction to Fullness Testing**: for `M : Matrix m n
(FreeAlgebra F X)` and fresh
noncommuting generic matrices `U : Matrix (Fin r) m` and `V : Matrix n (Fin r)` over
`X ⊕ (Fin r × m) ⊕ (n × Fin r)`, `r ≤ ncRank M` if and only if `ncRank (U * M_shift * V) = r`. -/
theorem le_ncRank_iff_ncRank_genericMul_eq {m n F X : Type*} [Fintype m] [Fintype n]
    [Field F] [CharZero F] (r : ℕ) (M : Matrix m n (FreeAlgebra F X)) :
    let Y := X ⊕ (Fin r × m) ⊕ (n × Fin r)
    let U : Matrix (Fin r) m (FreeAlgebra F Y) :=
      Matrix.of fun i a ↦ FreeAlgebra.ι F (Sum.inr (Sum.inl (i, a)))
    let V : Matrix n (Fin r) (FreeAlgebra F Y) :=
      Matrix.of fun b j ↦ FreeAlgebra.ι F (Sum.inr (Sum.inr (b, j)))
    let M_shift : Matrix m n (FreeAlgebra F Y) :=
      M.map (FreeAlgebra.lift F (fun x : X ↦ FreeAlgebra.ι F (Sum.inl x)))
    r ≤ ncRank M ↔ ncRank (U * M_shift * V) = r := by
  classical
  intro Y U V M_shift
  refine ⟨fun hle ↦ le_antisymm ((ncRank_le_card_cols _).trans_eq (Fintype.card_fin r)) ?_,
    fun heq ↦ ?_⟩
  · rw [ncRank_def] at hle
    obtain ⟨f_r, f_c, hunit_sub⟩ :=
      exists_isUnit_submatrix_of_le_divRingRank (M.map FreeAlgebra.toFreeSkewField) hle
    obtain ⟨d, hd1, B_X, hB_X_unit⟩ :=
      exists_evalMatrixBlock_isUnit_of_isUnit_toFreeSkewField (S := M.submatrix f_r f_c) hunit_sub
    let B_Y : Y → Matrix (Fin d) (Fin d) (AlgebraicClosure F) := fun y ↦ match y with
      | Sum.inl x => B_X x
      | Sum.inr (Sum.inl (i, a)) => if a = f_r i then 1 else 0
      | Sum.inr (Sum.inr (b, j)) => if b = f_c j then 1 else 0
    have hcomp : (FreeAlgebra.lift F B_Y).comp
        (FreeAlgebra.lift F (fun x ↦ FreeAlgebra.ι F (Sum.inl x))) =
        FreeAlgebra.lift F B_X := by
      apply FreeAlgebra.hom_ext; ext x; simp [B_Y]
    have hUMV_ev : ∀ i j : Fin r,
        FreeAlgebra.lift F B_Y ((U * M_shift * V) i j) =
          FreeAlgebra.lift F B_X (M (f_r i) (f_c j)) := fun i j ↦ by
      simp only [Matrix.mul_apply, map_sum, map_mul, U, V, M_shift, Matrix.of_apply,
        Matrix.map_apply]
      rw [Finset.sum_eq_single (f_c j)]
      · simp only [B_Y, FreeAlgebra.lift_ι_apply, ↓reduceIte, mul_one]
        rw [Finset.sum_eq_single (f_r i)]
        · simp only [↓reduceIte, one_mul]; rw [← hcomp]; rfl
        · intro a _ ha; simp [ha]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · intro b _ hb; simp [B_Y, hb]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    have hblk_eq : (Matrix.of fun (ki : Fin d × Fin r) (lj : Fin d × Fin r) ↦
        FreeAlgebra.lift F B_Y ((U * M_shift * V) ki.2 lj.2) ki.1 lj.1) =
        (Matrix.of fun ki lj ↦
          FreeAlgebra.lift F B_X ((M.submatrix f_r f_c) ki.2 lj.2) ki.1 lj.1) :=
      Matrix.ext fun ki lj ↦ by simp [hUMV_ev ki.2 lj.2]
    have hrk_eq : (Matrix.of fun (ki : Fin d × Fin r) (lj : Fin d × Fin r) ↦
        FreeAlgebra.lift F B_Y ((U * M_shift * V) ki.2 lj.2) ki.1 lj.1).rank = d * r := by
      rw [hblk_eq, ← divRingRank_eq_rank_of_field,
        (isUnit_iff_divRingRank_eq _).mp hB_X_unit, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin]
    have hub := rank_evalMatrixBlock_le_mul_ncRank hd1 (U * M_shift * V) B_Y
    rw [hrk_eq] at hub
    exact (Nat.mul_le_mul_left_iff hd1).mp hub
  · have hinj : Function.Injective (fun x : X ↦ (Sum.inl x : Y)) := fun _ _ h ↦ Sum.inl.inj h
    rw [← heq, ← ncRank_map_ι_injective hinj M, ncRank_def, ncRank_def]
    rw [Matrix.map_mul, Matrix.map_mul]
    exact (divRingRank_mul_le_left _ _).trans (divRingRank_mul_le_right _ _)

end HigmanAndGenericFullnessReduction

end Matrix
