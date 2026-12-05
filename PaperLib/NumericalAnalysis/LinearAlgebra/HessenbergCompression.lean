module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos

/-!
# Row-Vector-Aware Hessenberg Compression and Locked Arnoldi Compression

This module develops row-stacking (`Matrix.stackRow`), unitary upper-Hessenberg reduction fixing
the last standard basis vector (`Matrix.exists_hessenberg_fixing_last`), simultaneous unitary
upper-Hessenberg conjugation of a square block and compression of an accompanying row vector onto
its final coordinate (`Matrix.exists_unitary_conj_isUpperHessenberg_and_row_eq_single_last`), the
exact block-conjugation identity for upper two-block matrices stacked over a row, and the abstract
locked-Hessenberg Arnoldi compression theorem on arbitrary modules, normed spaces, and inner
product spaces.

## Main declarations

- `Matrix.stackRow`, `Matrix.stackRow_def`, `Matrix.stackRow_apply_castSucc`,
  `Matrix.stackRow_apply_last`, `Matrix.topSquare_stackRow`, `Matrix.stackRow_mul`,
  `Matrix.isRectUpperHessenberg_stackRow_iff`: stacking a row vector beneath a matrix and
  characterizing rectangular upper-Hessenberg structure.
- `Matrix.exists_hessenberg_fixing_last`: unitary upper-Hessenberg reduction fixing the final
  coordinate vector `e_{q - 1}`.
- `Matrix.exists_unitary_conj_isUpperHessenberg_and_row_eq_single_last`: simultaneous unitary
  conjugation of `R` to upper-Hessenberg form and compression of row `a` to `β e_{q - 1}ᵀ` with
  `‖β‖ = ‖a‖₂`, preserving rectangular upper-Hessenberg form of `stackRow (Pᴴ * R * P) (a ᵥ* P)`.
- `Matrix.fromBlocks_zero₂₁_conj_blockDiag`, `Matrix.vecMul_sumElim_fromBlocks_blockDiag`,
  `Matrix.stackRow_fromBlocks_zero₂₁_conj_blockDiag`: exact block-conjugation identity by
  `blockDiag(I, P₂, 1)`.
- `Matrix.arnoldiCompressedBasis`, `Matrix.locked_arnoldi_eq`, `Matrix.active_arnoldi_eq`,
  `Matrix.locked_arnoldi_invariant_of_eq_zero`, `Matrix.norm_locked_arnoldi_residual_eq`,
  `Matrix.norm_locked_arnoldi_residual_le`, `Matrix.active_arnoldi_residual_eq_zero`,
  `Matrix.orthonormal_arnoldiCompressedBasis`,
  `Matrix.orthonormal_lastCases_arnoldiCompressedBasis`,
  `Matrix.exists_locked_hessenberg_arnoldi_compression`: abstract locked-Hessenberg Arnoldi
  compression with exact locked/active identities, exact invariant-pair limit, normed residual
  bounds, and orthonormality preservation.
- `Matrix.exists_stackRow_isRectUpperHessenberg_and_not_fin_two`,
  `Matrix.exists_hessenberg_compression_witness_fin_two`,
  `Matrix.exists_locked_arnoldi_compression_witness_fin_three`: concrete non-vacuity witnesses.
-/

public section

open scoped Matrix InnerProductSpace

namespace Matrix

/-! ### 1. Row stacking (`Matrix.stackRow`) -/

section StackRow

variable {m n p : ℕ} {R : Type*}

/-- Stack a row vector `r : Fin n → R` beneath a matrix `A : Matrix (Fin m) (Fin n) R` to form an
`(m + 1) × n` matrix. -/
def stackRow (A : Matrix (Fin m) (Fin n) R) (r : Fin n → R) : Matrix (Fin (m + 1)) (Fin n) R :=
  Matrix.of fun i j ↦ Fin.lastCases (r j) (fun i' ↦ A i' j) i

/-- Definitional expansion of `Matrix.stackRow`. -/
theorem stackRow_def (A : Matrix (Fin m) (Fin n) R) (r : Fin n → R) :
    stackRow A r = Matrix.of fun i j ↦ Fin.lastCases (r j) (fun i' ↦ A i' j) i := by rfl

@[simp, grind =] theorem stackRow_apply_castSucc (A : Matrix (Fin m) (Fin n) R) (r : Fin n → R)
    (i : Fin m) (j : Fin n) : stackRow A r i.castSucc j = A i j := by simp [stackRow]

@[simp, grind =] theorem stackRow_apply_last (A : Matrix (Fin m) (Fin n) R) (r : Fin n → R)
    (j : Fin n) : stackRow A r (Fin.last m) j = r j := by simp [stackRow]

@[simp, grind =] theorem topSquare_stackRow (A : Matrix (Fin m) (Fin m) R) (r : Fin m → R) :
    (stackRow A r).topSquare = A := by ext i j; simp

@[simp, grind =] theorem stackRow_zero [Zero R] :
    stackRow (0 : Matrix (Fin m) (Fin n) R) (0 : Fin n → R) = 0 := by
  ext i j; cases i using Fin.lastCases <;> simp

/-- Right multiplication distributes over `Matrix.stackRow`:
`stackRow A r * P = stackRow (A * P) (r ᵥ* P)`. -/
theorem stackRow_mul [NonUnitalNonAssocSemiring R]
    (A : Matrix (Fin m) (Fin n) R) (r : Fin n → R) (P : Matrix (Fin n) (Fin p) R) :
    stackRow A r * P = stackRow (A * P) (r ᵥ* P) := by
  ext i j; cases i using Fin.lastCases with
  | last => simp [Matrix.mul_apply, vecMul, dotProduct]
  | cast i' => simp [Matrix.mul_apply]

/-- A stacked `(q + 1) × q` matrix `stackRow A r` is rectangular upper Hessenberg if and only if
`A` is upper Hessenberg and all entries of `r` except possibly the last vanish. -/
theorem isRectUpperHessenberg_stackRow_iff [Zero R] {q : ℕ}
    (A : Matrix (Fin q) (Fin q) R) (r : Fin q → R) :
    (stackRow A r).IsRectUpperHessenberg ↔
      A.IsUpperHessenberg ∧ ∀ j : Fin q, (j : ℕ) + 1 < q → r j = 0 := by
  rw [isRectUpperHessenberg_iff, isUpperHessenberg_fin_iff]
  constructor
  · intro h; refine ⟨fun i j hij ↦ ?_, fun j hj ↦ ?_⟩
    · simpa using h i.castSucc j (by simpa using hij)
    · simpa using h (Fin.last q) j (by simpa using hj)
  · rintro ⟨hA, hr⟩ i j hij; cases i using Fin.lastCases with
    | last => rw [stackRow_apply_last]; exact hr j (by simpa using hij)
    | cast i' => rw [stackRow_apply_castSucc]; exact hA i' j (by simpa using hij)

end StackRow

/-! ### 2. Row-Vector-Aware Householder Upper-Hessenberg Compression -/

section RowHessenbergCompression

variable {𝕜 : Type*} [RCLike 𝕜]

private def liftLast {m : ℕ} (U : Matrix (Fin m) (Fin m) 𝕜) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
  Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.lastCases 0 (fun j' ↦ U i' j') j) i

@[simp] private lemma liftLast_castSucc_castSucc {m : ℕ} (U : Matrix (Fin m) (Fin m) 𝕜)
    (i j : Fin m) : liftLast U i.castSucc j.castSucc = U i j := by simp [liftLast]

@[simp] private lemma liftLast_castSucc_last {m : ℕ} (U : Matrix (Fin m) (Fin m) 𝕜)
    (i : Fin m) : liftLast U i.castSucc (Fin.last m) = 0 := by simp [liftLast]

@[simp] private lemma liftLast_last_castSucc {m : ℕ} (U : Matrix (Fin m) (Fin m) 𝕜)
    (j : Fin m) : liftLast U (Fin.last m) j.castSucc = 0 := by simp [liftLast]

@[simp] private lemma liftLast_last_last {m : ℕ} (U : Matrix (Fin m) (Fin m) 𝕜) :
    liftLast U (Fin.last m) (Fin.last m) = 1 := by simp [liftLast]

private lemma liftLast_conjTranspose {m : ℕ} (U : Matrix (Fin m) (Fin m) 𝕜) :
    (liftLast U)ᴴ = liftLast Uᴴ := by
  ext i j; cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp

private lemma liftLast_mul {m : ℕ} (U V : Matrix (Fin m) (Fin m) 𝕜) :
    liftLast U * liftLast V = liftLast (U * V) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [Matrix.mul_apply]

private lemma liftLast_one {m : ℕ} : liftLast (1 : Matrix (Fin m) (Fin m) 𝕜) = 1 := by
  ext i j; cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [Matrix.one_apply, Fin.ne_of_lt (Fin.castSucc_lt_last _),
      Fin.ne_of_gt (Fin.castSucc_lt_last _)]

private lemma liftLast_mem_unitaryGroup {m : ℕ} {U : Matrix (Fin m) (Fin m) 𝕜}
    (hU : U ∈ unitaryGroup (Fin m) 𝕜) : liftLast U ∈ unitaryGroup (Fin (m + 1)) 𝕜 := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, liftLast_conjTranspose, liftLast_mul,
    ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hU, liftLast_one]

private lemma vecMul_eq_star_conjTranspose_mulVec_star {n : ℕ}
    (r : Fin n → 𝕜) (M : Matrix (Fin n) (Fin n) 𝕜) : r ᵥ* M = star (Mᴴ *ᵥ star r) := by
  ext j; simp only [vecMul, dotProduct, Pi.star_apply, mulVec, star_sum, conjTranspose_apply,
    star_mul', star_star]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma single_vecMul_of_mulVec_single {n : ℕ} {Q : Matrix (Fin n) (Fin n) 𝕜}
    (hQ : Q ∈ unitaryGroup (Fin n) 𝕜) {k : Fin n} (he : Q *ᵥ Pi.single k 1 = Pi.single k 1) :
    Pi.single k 1 ᵥ* Q = Pi.single k 1 := by
  have hQ_adj : Qᴴ *ᵥ Pi.single k 1 = Pi.single k 1 := by
    calc Qᴴ *ᵥ Pi.single k 1 = (Qᴴ * Q) *ᵥ Pi.single k 1 := by rw [← mulVec_mulVec, he]
      _ = Pi.single k 1 := by rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hQ, one_mulVec]
  have hstar_single : star (Pi.single (M := fun _ ↦ 𝕜) k 1) = Pi.single (M := fun _ ↦ 𝕜) k 1 := by
    ext i; by_cases hi : i = k <;> simp [hi]
  rw [vecMul_eq_star_conjTranspose_mulVec_star, hstar_single, hQ_adj, hstar_single]

private lemma norm_toLp_star {n : ℕ} (a : Fin n → 𝕜) :
    ‖WithLp.toLp 2 (star a)‖ = ‖WithLp.toLp 2 a‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; simp

private lemma exists_householder_vecMul_single_last {m : ℕ} (a : Fin (m + 1) → 𝕜) :
    ∃ H ∈ unitaryGroup (Fin (m + 1)) 𝕜, ∃ β : 𝕜,
      a ᵥ* H = β • Pi.single (Fin.last m) 1 ∧ ‖β‖ = ‖WithLp.toLp 2 a‖ := by
  let uL : EuclideanSpace 𝕜 (Fin (m + 1)) := WithLp.toLp 2 (star a)
  let H := householder (householderElimVec (Fin.last m) uL)
  let β := star (householderTarget (Fin.last m) uL)
  refine ⟨H, householder_mem_unitaryGroup _, β, ?_, ?_⟩
  · have hH_star : Hᴴ *ᵥ star a =
        householderTarget (Fin.last m) uL • Pi.single (Fin.last m) 1 := by
      rw [conjTranspose_householder]
      simpa [H, uL, toLpLin_apply] using
        congrArg WithLp.ofLp (householder_householderElimVec_toEuclideanLin (Fin.last m) uL)
    rw [vecMul_eq_star_conjTranspose_mulVec_star, hH_star]
    ext j; by_cases hj : j = Fin.last m <;> simp [β, hj]
  · simp only [β, norm_star, norm_householderTarget, uL, norm_toLp_star]

/-- **Unitary upper-Hessenberg reduction fixing the final coordinate vector**: every square matrix
`A : Matrix (Fin q) (Fin q) 𝕜` over `ℝ` or `ℂ` admits `Q ∈ unitaryGroup (Fin q) 𝕜` fixing
`e_{q - 1}` such that `Qᴴ * A * Q` is upper Hessenberg. -/
theorem exists_hessenberg_fixing_last (q : ℕ) (A : Matrix (Fin q) (Fin q) 𝕜) :
    ∃ Q ∈ unitaryGroup (Fin q) 𝕜,
      (∀ h : 0 < q,
        Q *ᵥ Pi.single ⟨q - 1, Nat.sub_lt h Nat.one_pos⟩ 1 =
          Pi.single ⟨q - 1, Nat.sub_lt h Nat.one_pos⟩ 1) ∧
      (Qᴴ * A * Q).IsUpperHessenberg := by
  match q, A with
  | 0, A =>
    exact ⟨1, Submonoid.one_mem _, fun h ↦ absurd h (Nat.not_lt_zero 0), by
      rw [isUpperHessenberg_fin_iff]; intro i; exact Fin.elim0 i⟩
  | 1, A =>
    exact ⟨1, Submonoid.one_mem _, fun _ ↦ one_mulVec _, by
      rw [isUpperHessenberg_fin_iff]; intro i j hij; omega⟩
  | m + 2, A =>
    let r : Fin (m + 1) → 𝕜 := fun j ↦ A (Fin.last (m + 1)) j.castSucc
    obtain ⟨H₁, hH₁_unit, τ, hH₁_r, -⟩ := exists_householder_vecMul_single_last r
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 := Matrix.of fun i j ↦ A i.castSucc j.castSucc
    obtain ⟨Q₁, hQ₁_unit, hQ₁_last, hQ₁_hess⟩ :=
      exists_hessenberg_fixing_last (m + 1) (H₁ᴴ * B * H₁)
    let W := H₁ * Q₁
    let Q := liftLast W
    refine ⟨Q, liftLast_mem_unitaryGroup (Submonoid.mul_mem _ hH₁_unit hQ₁_unit), ?_, ?_⟩
    · intro _
      have hidx : (⟨m + 2 - 1, Nat.sub_lt (Nat.succ_pos (m + 1)) Nat.one_pos⟩ : Fin (m + 2)) =
          Fin.last (m + 1) := Fin.ext rfl
      rw [hidx]; ext i; cases i using Fin.lastCases <;>
        simp [Q, mulVec, dotProduct, Fin.sum_univ_castSucc]
    · have hQ₁_row : Pi.single (Fin.last m) 1 ᵥ* Q₁ = Pi.single (Fin.last m) 1 :=
        single_vecMul_of_mulVec_single hQ₁_unit
          (by simpa [Fin.last] using hQ₁_last (Nat.succ_pos m))
      have hW_r : r ᵥ* W = τ • Pi.single (Fin.last m) 1 := by
        rw [show W = H₁ * Q₁ from rfl, ← vecMul_vecMul, hH₁_r, smul_vecMul, hQ₁_row]
      rw [isUpperHessenberg_fin_iff]; intro i j hji
      cases i using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last => simp at hji
        | cast j' =>
          have hj'_ne : j' ≠ Fin.last m :=
            Fin.ne_of_lt (by rw [Fin.lt_def, Fin.val_last]; simp at hji; omega)
          have hentry : (Qᴴ * A * Q) (Fin.last (m + 1)) j'.castSucc = (r ᵥ* W) j' := by
            simp only [Q, liftLast_conjTranspose, Matrix.mul_assoc]
            rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
            simp only [liftLast_last_castSucc, zero_mul, Finset.sum_const_zero, zero_add,
              liftLast_last_last, one_mul]
            rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
            simp only [liftLast_last_castSucc, mul_zero, add_zero, liftLast_castSucc_castSucc]; rfl
          rw [hentry, hW_r]; simp [hj'_ne]
      | cast i' =>
        cases j using Fin.lastCases with
        | last => simp at hji; omega
        | cast j' =>
          have hentry : (Qᴴ * A * Q) i'.castSucc j'.castSucc =
              (Q₁ᴴ * (H₁ᴴ * B * H₁) * Q₁) i' j' := by
            have hassoc : Q₁ᴴ * (H₁ᴴ * B * H₁) * Q₁ = Wᴴ * (B * W) := by
              simp [W, conjTranspose_mul, Matrix.mul_assoc]
            rw [hassoc]; simp only [Q, liftLast_conjTranspose, Matrix.mul_assoc]
            rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
            simp only [liftLast_castSucc_last, zero_mul, add_zero, liftLast_castSucc_castSucc]
            rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            congr 1; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]; simp [B, Matrix.mul_apply]
          rw [hentry]; exact (isUpperHessenberg_fin_iff.mp hQ₁_hess) i' j' (by simpa using hji)

/-- **Row-vector-aware unitary upper-Hessenberg compression**: for any square matrix
`R : Matrix (Fin q) (Fin q) 𝕜` and row vector `a : Fin q → 𝕜`, there exist
`P ∈ unitaryGroup (Fin q) 𝕜` and `β : 𝕜` such that `Pᴴ * R * P` is upper Hessenberg, `a ᵥ* P` is
supported on its final entry with value `β` and `‖β‖ = ‖WithLp.toLp 2 a‖`, and
`stackRow (Pᴴ * R * P) (a ᵥ* P)` is rectangular upper Hessenberg. -/
theorem exists_unitary_conj_isUpperHessenberg_and_row_eq_single_last {q : ℕ}
    (R : Matrix (Fin q) (Fin q) 𝕜) (a : Fin q → 𝕜) :
    ∃ P ∈ unitaryGroup (Fin q) 𝕜, ∃ β : 𝕜,
      (Pᴴ * R * P).IsUpperHessenberg ∧
      (∀ j : Fin q, (j : ℕ) + 1 < q → (a ᵥ* P) j = 0) ∧
      (∀ h : 0 < q, (a ᵥ* P) ⟨q - 1, Nat.sub_lt h Nat.one_pos⟩ = β) ∧
      ‖β‖ = ‖WithLp.toLp 2 a‖ ∧
      (stackRow (Pᴴ * R * P) (a ᵥ* P)).IsRectUpperHessenberg := by
  cases q with
  | zero =>
    refine ⟨1, Submonoid.one_mem _, 0, ?_, fun j ↦ Fin.elim0 j,
      fun h ↦ absurd h (Nat.not_lt_zero 0), ?_, ?_⟩
    · rw [isUpperHessenberg_fin_iff]; intro i; exact Fin.elim0 i
    · have ha0 : WithLp.toLp 2 a = 0 := Subsingleton.elim _ _; simp [ha0]
    · rw [isRectUpperHessenberg_stackRow_iff]
      exact ⟨by rw [isUpperHessenberg_fin_iff]; intro i; exact Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
  | succ m =>
    obtain ⟨H₀, hH₀_unit, β, hH₀_a, hβ_norm⟩ := exists_householder_vecMul_single_last a
    obtain ⟨Q, hQ_unit, hQ_last, hQ_hess⟩ := exists_hessenberg_fixing_last (m + 1) (H₀ᴴ * R * H₀)
    let P := H₀ * Q
    have hPR : Pᴴ * R * P = Qᴴ * (H₀ᴴ * R * H₀) * Q := by
      simp [P, conjTranspose_mul, Matrix.mul_assoc]
    have hQ_row : Pi.single (Fin.last m) 1 ᵥ* Q = Pi.single (Fin.last m) 1 :=
      single_vecMul_of_mulVec_single hQ_unit (by simpa [Fin.last] using hQ_last (Nat.succ_pos m))
    have haP : a ᵥ* P = β • Pi.single (Fin.last m) 1 := by
      rw [show P = H₀ * Q from rfl, ← vecMul_vecMul, hH₀_a, smul_vecMul, hQ_row]
    have hhess : (Pᴴ * R * P).IsUpperHessenberg := hPR ▸ hQ_hess
    have hzero : ∀ j : Fin (m + 1), (j : ℕ) + 1 < m + 1 → (a ᵥ* P) j = 0 := fun j hj ↦ by
      rw [haP]; simp [Fin.ne_of_lt (by simpa [Fin.lt_def] using hj : j < Fin.last m)]
    refine ⟨P, Submonoid.mul_mem _ hH₀_unit hQ_unit, β, hhess, hzero, fun _ ↦ ?_, hβ_norm,
      (isRectUpperHessenberg_stackRow_iff _ _).mpr ⟨hhess, hzero⟩⟩
    have hidx : (⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) Nat.one_pos⟩ : Fin (m + 1)) =
        Fin.last m := Fin.ext rfl
    rw [hidx, haP]; simp

end RowHessenbergCompression

/-! ### 3. Exact Block-Conjugation Identity -/

section BlockConjugation

variable {R : Type*}

/-- Block-diagonal conjugation of an upper two-block matrix by `diag(I, P)`:
`diag(I, Pᴴ) * fromBlocks R₁₁ R₁₂ 0 R₂₂ * diag(I, P) =
fromBlocks R₁₁ (R₁₂ * P) 0 (Pᴴ * R₂₂ * P)`. -/
theorem fromBlocks_zero₂₁_conj_blockDiag {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [Semiring R] [StarRing R]
    (R₁₁ : Matrix m m R) (R₁₂ : Matrix m n R) (R₂₂ : Matrix n n R) (P : Matrix n n R) :
    fromBlocks (1 : Matrix m m R) 0 0 Pᴴ * fromBlocks R₁₁ R₁₂ 0 R₂₂ * fromBlocks 1 0 0 P =
      fromBlocks R₁₁ (R₁₂ * P) 0 (Pᴴ * R₂₂ * P) := by
  simp [fromBlocks_multiply, Matrix.mul_assoc]

/-- Right action of `diag(I, P)` on a partitioned row vector `Sum.elim a₁ a₂`. -/
theorem vecMul_sumElim_fromBlocks_blockDiag {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [Semiring R] (a₁ : m → R) (a₂ : n → R) (P : Matrix n n R) :
    Sum.elim a₁ a₂ ᵥ* fromBlocks (1 : Matrix m m R) 0 0 P = Sum.elim a₁ (a₂ ᵥ* P) := by
  ext (j | j) <;> simp [vecMul, dotProduct, Matrix.one_apply]

private lemma reindex_mul_eq {m n : Type*} [Fintype m] [Fintype n] [NonUnitalNonAssocSemiring R]
    (e : m ≃ n) (A B : Matrix m m R) :
    reindex e e A * reindex e e B = reindex e e (A * B) := by
  ext i j; simp [reindex_apply, Matrix.mul_apply, ← e.sum_comp]

/-- **Exact stacked block-conjugation identity** by `blockDiag(I_{p₁}, P₂, 1)`:
conjugating `fromBlocks R₁₁ R₁₂ 0 R₂₂` stacked over `Sum.elim a₁ a₂` on the left by
`blockDiag(I_{p₁}, P₂, 1)ᴴ` and on the right by `blockDiag(I_{p₁}, P₂)` leaves `R₁₁` and `a₁`
unchanged while mapping `(R₁₂, R₂₂, a₂)` to `(R₁₂ * P₂, P₂ᴴ * R₂₂ * P₂, a₂ ᵥ* P₂)`. -/
theorem stackRow_fromBlocks_zero₂₁_conj_blockDiag {p₁ q : ℕ} [Semiring R] [StarRing R]
    (R₁₁ : Matrix (Fin p₁) (Fin p₁) R) (R₁₂ : Matrix (Fin p₁) (Fin q) R)
    (R₂₂ : Matrix (Fin q) (Fin q) R) (a₁ : Fin p₁ → R) (a₂ : Fin q → R)
    (P₂ : Matrix (Fin q) (Fin q) R) :
    let e := finSumFinEquiv (m := p₁) (n := q)
    let e₁ := finSumFinEquiv (m := p₁ + q) (n := 1)
    let U_mid := reindex e e (fromBlocks (1 : Matrix (Fin p₁) (Fin p₁) R) 0 0 P₂)
    let U_big := reindex e₁ e₁ (fromBlocks U_mid 0 0 (1 : Matrix (Fin 1) (Fin 1) R))
    U_bigᴴ * stackRow (reindex e e (fromBlocks R₁₁ R₁₂ 0 R₂₂)) (Sum.elim a₁ a₂ ∘ e.symm) * U_mid =
      stackRow (reindex e e (fromBlocks R₁₁ (R₁₂ * P₂) 0 (P₂ᴴ * R₂₂ * P₂)))
        (Sum.elim a₁ (a₂ ᵥ* P₂) ∘ e.symm) := by
  intro e e₁ U_mid U_big
  have hcast : ∀ k : Fin (p₁ + q), k.castSucc = e₁ (Sum.inl k) := fun k ↦ by ext; simp [e₁]
  have hlast : Fin.last (p₁ + q) = e₁ (Sum.inr 0) := by ext; simp [e₁]
  have hleft : ∀ (M : Matrix (Fin (p₁ + q)) (Fin (p₁ + q)) R) (r : Fin (p₁ + q) → R),
      U_bigᴴ * stackRow M r = stackRow (U_midᴴ * M) r := fun M r ↦ by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    cases i using Fin.lastCases with
    | last =>
      simp only [stackRow_apply_last]
      rw [hlast]; simp [U_big, hcast, conjTranspose_apply, reindex_apply]
    | cast i' =>
      simp only [stackRow_apply_castSucc, stackRow_apply_last]
      rw [hcast i', hlast]
      simp [U_big, hcast, conjTranspose_apply, reindex_apply, Matrix.mul_apply]
  rw [Matrix.mul_assoc, stackRow_mul, hleft, ← Matrix.mul_assoc]
  congr 1
  · have hU_mid_conj : U_midᴴ =
        reindex e e (fromBlocks (1 : Matrix (Fin p₁) (Fin p₁) R) 0 0 P₂ᴴ) := by
      simp [U_mid, fromBlocks_conjTranspose]
    rw [hU_mid_conj]; simp only [U_mid, reindex_mul_eq, fromBlocks_zero₂₁_conj_blockDiag]
  · ext j
    have hj : j = e (e.symm j) := (e.apply_symm_apply j).symm
    rw [hj, vecMul, dotProduct, ← e.sum_comp]
    have hcomp : (∑ x : Fin p₁ ⊕ Fin q,
        (Sum.elim a₁ a₂ ∘ e.symm) (e x) * U_mid (e x) (e (e.symm j))) =
        (Sum.elim a₁ a₂ ᵥ* fromBlocks (1 : Matrix (Fin p₁) (Fin p₁) R) 0 0 P₂) (e.symm j) := by
      simp only [U_mid, Function.comp_apply, Equiv.symm_apply_apply, reindex_apply, submatrix_apply,
        vecMul, dotProduct]
    rw [hcomp, vecMul_sumElim_fromBlocks_blockDiag]; simp

end BlockConjugation

/-! ### 4. Abstract Locked-Hessenberg Arnoldi Compression -/

section CompressedBasisDef

variable {𝕜 V : Type*} [CommSemiring 𝕜] [AddCommMonoid V] [Module 𝕜 V]

/-- Compressed Arnoldi basis vector family `G = F · (Q₁, Q₂ P₂)` on `Fin (p₁ + q)`: columns
`0, …, p₁ - 1` apply the leading `p₁` columns of `Q` to `F`, and columns `p₁, …, p₁ + q - 1`
apply `Q₂ * P₂` to `F`. -/
def arnoldiCompressedBasis {k p₁ q : ℕ} (hpq : p₁ + q ≤ k) (F : Fin k → V)
    (Q : Matrix (Fin k) (Fin k) 𝕜) (P₂ : Matrix (Fin q) (Fin q) 𝕜) : Fin (p₁ + q) → V :=
  fun idx ↦ Fin.addCases
    (fun j : Fin p₁ ↦ ∑ l : Fin k, Q l (Fin.castLE hpq (Fin.castAdd q j)) • F l)
    (fun j : Fin q ↦
      ∑ s : Fin q, P₂ s j • ∑ l : Fin k, Q l (Fin.castLE hpq (Fin.natAdd p₁ s)) • F l) idx

/-- Definitional expansion of `Matrix.arnoldiCompressedBasis`. -/
theorem arnoldiCompressedBasis_def {k p₁ q : ℕ} (hpq : p₁ + q ≤ k) (F : Fin k → V)
    (Q : Matrix (Fin k) (Fin k) 𝕜) (P₂ : Matrix (Fin q) (Fin q) 𝕜) :
    arnoldiCompressedBasis hpq F Q P₂ = fun idx ↦ Fin.addCases
      (fun j : Fin p₁ ↦ ∑ l : Fin k, Q l (Fin.castLE hpq (Fin.castAdd q j)) • F l)
      (fun j : Fin q ↦
        ∑ s : Fin q, P₂ s j • ∑ l : Fin k, Q l (Fin.castLE hpq (Fin.natAdd p₁ s)) • F l) idx := by
  rfl

@[simp, grind =] theorem arnoldiCompressedBasis_castAdd {k p₁ q : ℕ} (hpq : p₁ + q ≤ k)
    (F : Fin k → V) (Q : Matrix (Fin k) (Fin k) 𝕜) (P₂ : Matrix (Fin q) (Fin q) 𝕜) (j : Fin p₁) :
    arnoldiCompressedBasis hpq F Q P₂ (Fin.castAdd q j) =
      ∑ l : Fin k, Q l (Fin.castLE hpq (Fin.castAdd q j)) • F l := by simp [arnoldiCompressedBasis]

@[simp, grind =] theorem arnoldiCompressedBasis_natAdd {k p₁ q : ℕ} (hpq : p₁ + q ≤ k)
    (F : Fin k → V) (Q : Matrix (Fin k) (Fin k) 𝕜) (P₂ : Matrix (Fin q) (Fin q) 𝕜) (j : Fin q) :
    arnoldiCompressedBasis hpq F Q P₂ (Fin.natAdd p₁ j) =
      ∑ s : Fin q, P₂ s j • ∑ l : Fin k, Q l (Fin.castLE hpq (Fin.natAdd p₁ s)) • F l := by
  simp [arnoldiCompressedBasis]

/-- Matrix-product form of `Matrix.arnoldiCompressedBasis` on an active index `Fin.natAdd p₁ j`. -/
theorem arnoldiCompressedBasis_natAdd_eq_mul {k p₁ q : ℕ} (hpq : p₁ + q ≤ k) (F : Fin k → V)
    (Q : Matrix (Fin k) (Fin k) 𝕜) (P₂ : Matrix (Fin q) (Fin q) 𝕜) (j : Fin q) :
    arnoldiCompressedBasis hpq F Q P₂ (Fin.natAdd p₁ j) =
      ∑ l : Fin k, (Q.submatrix id (Fin.castLE hpq ∘ Fin.natAdd p₁) * P₂) l j • F l := by
  rw [arnoldiCompressedBasis_natAdd]; simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun s _ ↦ by simp [mul_comm]

end CompressedBasisDef

section LockedArnoldiAlgebraic

variable {𝕜 V : Type*} [CommRing 𝕜] [StarRing 𝕜] [AddCommGroup V] [Module 𝕜 V]

private lemma arnoldi_transformed_basis_eq {k : ℕ} {B : V →ₗ[𝕜] V} {F : Fin k → V} {f : V}
    {H : Matrix (Fin k) (Fin k) 𝕜} {lastRow : Fin k → 𝕜}
    (hArn : ∀ j : Fin k, B (F j) = ∑ i : Fin k, H i j • F i + lastRow j • f)
    {Q : Matrix (Fin k) (Fin k) 𝕜} (hQ : Q ∈ unitaryGroup (Fin k) 𝕜) (j : Fin k) :
    B (∑ l : Fin k, Q l j • F l) =
      ∑ r : Fin k, (Qᴴ * H * Q) r j • (∑ i : Fin k, Q i r • F i) + (lastRow ᵥ* Q) j • f := by
  have hHQ : H * Q = Q * (Qᴴ * H * Q) := by
    have hQQ : Q * Qᴴ = 1 := by
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
    calc H * Q = (Q * Qᴴ) * (H * Q) := by rw [hQQ, Matrix.one_mul]
      _ = Q * (Qᴴ * H * Q) := by simp only [Matrix.mul_assoc]
  rw [map_sum]
  simp_rw [map_smul, hArn, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  congr 1
  · rw [Finset.sum_comm]
    calc ∑ i : Fin k, ∑ l : Fin k, (Q l j * H i l) • F i
        = ∑ i : Fin k, (Q * (Qᴴ * H * Q)) i j • F i := by
          rw [← hHQ]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.mul_apply, Finset.sum_smul]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [mul_comm]
      _ = ∑ i : Fin k, ∑ r : Fin k, (Q i r * (Qᴴ * H * Q) r j) • F i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mul_apply, Finset.sum_smul]
      _ = ∑ r : Fin k, ∑ i : Fin k, ((Qᴴ * H * Q) r j * Q i r) • F i := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
  · rw [vecMul, dotProduct, Finset.sum_smul]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [mul_comm]

private lemma sum_fin_split_prefix {k p₁ : ℕ} (hp₁ : p₁ ≤ k) (g : Fin k → V)
    (hzero : ∀ r : Fin k, p₁ ≤ (r : ℕ) → g r = 0) :
    ∑ r : Fin k, g r = ∑ i : Fin p₁, g (Fin.castLE hp₁ i) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hp₁)))]
  · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hp₁ hab]
  · intro r _ hr; apply hzero r; by_contra hlt
    exact hr (Finset.mem_image.mpr ⟨⟨r.val, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)

/-- **Locked-block exact Arnoldi identity**: under a three-block upper-triangular unitary
transformation `R = Qᴴ * H * Q`, every locked compressed basis vector `G (castAdd q j)` satisfies
`B (G (castAdd q j)) = ∑ i : Fin p₁, R₁₁ i j • G (castAdd q i) + a₁ j • f`. -/
theorem locked_arnoldi_eq {k p₁ q : ℕ} (hpq : p₁ + q ≤ k) {B : V →ₗ[𝕜] V} {F : Fin k → V} {f : V}
    {H : Matrix (Fin k) (Fin k) 𝕜} {lastRow : Fin k → 𝕜}
    (hArn : ∀ j : Fin k, B (F j) = ∑ i : Fin k, H i j • F i + lastRow j • f)
    {Q : Matrix (Fin k) (Fin k) 𝕜} (hQ : Q ∈ unitaryGroup (Fin k) 𝕜)
    (hR₂₁ : ∀ (r : Fin k) (j : Fin p₁), p₁ ≤ (r : ℕ) →
      (Qᴴ * H * Q) r (Fin.castLE hpq (Fin.castAdd q j)) = 0)
    (P₂ : Matrix (Fin q) (Fin q) 𝕜) (j : Fin p₁) :
    let R₁₁ := (Qᴴ * H * Q).submatrix (Fin.castLE hpq ∘ Fin.castAdd q)
      (Fin.castLE hpq ∘ Fin.castAdd q)
    let a₁ : Fin p₁ → 𝕜 := fun i ↦ (lastRow ᵥ* Q) (Fin.castLE hpq (Fin.castAdd q i))
    let G := arnoldiCompressedBasis hpq F Q P₂
    B (G (Fin.castAdd q j)) = ∑ i : Fin p₁, R₁₁ i j • G (Fin.castAdd q i) + a₁ j • f := by
  dsimp only; rw [arnoldiCompressedBasis_castAdd, arnoldi_transformed_basis_eq hArn hQ]; congr 1
  rw [sum_fin_split_prefix (show p₁ ≤ k by omega)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hidx : Fin.castLE (show p₁ ≤ k by omega) i = Fin.castLE hpq (Fin.castAdd q i) :=
      Fin.ext rfl
    rw [hidx, arnoldiCompressedBasis_castAdd]; rfl
  · intro r hr; rw [hR₂₁ r j hr, zero_smul]

/-- **Exact invariant-pair limit**: when the locked residual row `a₁` vanishes, the locked block
spans an exact `B`-invariant subspace represented by `R₁₁`. -/
theorem locked_arnoldi_invariant_of_eq_zero {k p₁ q : ℕ} (hpq : p₁ + q ≤ k) {B : V →ₗ[𝕜] V}
    {F : Fin k → V} {f : V} {H : Matrix (Fin k) (Fin k) 𝕜} {lastRow : Fin k → 𝕜}
    (hArn : ∀ j : Fin k, B (F j) = ∑ i : Fin k, H i j • F i + lastRow j • f)
    {Q : Matrix (Fin k) (Fin k) 𝕜} (hQ : Q ∈ unitaryGroup (Fin k) 𝕜)
    (hR₂₁ : ∀ (r : Fin k) (j : Fin p₁), p₁ ≤ (r : ℕ) →
      (Qᴴ * H * Q) r (Fin.castLE hpq (Fin.castAdd q j)) = 0)
    (ha₁ : ∀ i : Fin p₁, (lastRow ᵥ* Q) (Fin.castLE hpq (Fin.castAdd q i)) = 0)
    (P₂ : Matrix (Fin q) (Fin q) 𝕜) (j : Fin p₁) :
    let R₁₁ := (Qᴴ * H * Q).submatrix (Fin.castLE hpq ∘ Fin.castAdd q)
      (Fin.castLE hpq ∘ Fin.castAdd q)
    let G := arnoldiCompressedBasis hpq F Q P₂
    B (G (Fin.castAdd q j)) = ∑ i : Fin p₁, R₁₁ i j • G (Fin.castAdd q i) := by
  dsimp only; have h := locked_arnoldi_eq hpq hArn hQ hR₂₁ P₂ j
  dsimp only at h; rw [h, ha₁ j, zero_smul, add_zero]

/-- **Active-block exact Arnoldi identity**: for every active index `j : Fin q` and every unitary
`P₂ ∈ unitaryGroup (Fin q) 𝕜`, the compressed active basis vector `G (natAdd p₁ j)` satisfies the
exact locked-active Hessenberg relation. -/
theorem active_arnoldi_eq {k p₁ q : ℕ} (hpq : p₁ + q ≤ k) {B : V →ₗ[𝕜] V} {F : Fin k → V} {f : V}
    {H : Matrix (Fin k) (Fin k) 𝕜} {lastRow : Fin k → 𝕜}
    (hArn : ∀ j : Fin k, B (F j) = ∑ i : Fin k, H i j • F i + lastRow j • f)
    {Q : Matrix (Fin k) (Fin k) 𝕜} (hQ : Q ∈ unitaryGroup (Fin k) 𝕜)
    (hR₃₂ : ∀ (r : Fin k) (s : Fin q), p₁ + q ≤ (r : ℕ) →
      (Qᴴ * H * Q) r (Fin.castLE hpq (Fin.natAdd p₁ s)) = 0)
    {P₂ : Matrix (Fin q) (Fin q) 𝕜} (hP₂ : P₂ ∈ unitaryGroup (Fin q) 𝕜) (j : Fin q) :
    let R₁₂ := (Qᴴ * H * Q).submatrix (Fin.castLE hpq ∘ Fin.castAdd q)
      (Fin.castLE hpq ∘ Fin.natAdd p₁)
    let R₂₂ := (Qᴴ * H * Q).submatrix (Fin.castLE hpq ∘ Fin.natAdd p₁)
      (Fin.castLE hpq ∘ Fin.natAdd p₁)
    let a₂ : Fin q → 𝕜 := fun s ↦ (lastRow ᵥ* Q) (Fin.castLE hpq (Fin.natAdd p₁ s))
    let G := arnoldiCompressedBasis hpq F Q P₂
    B (G (Fin.natAdd p₁ j)) =
      ∑ i : Fin p₁, (R₁₂ * P₂) i j • G (Fin.castAdd q i) +
      ∑ i : Fin q, (P₂ᴴ * R₂₂ * P₂) i j • G (Fin.natAdd p₁ i) +
      (a₂ ᵥ* P₂) j • f := by
  dsimp only
  set R₁₂ := (Qᴴ * H * Q).submatrix (Fin.castLE hpq ∘ Fin.castAdd q)
    (Fin.castLE hpq ∘ Fin.natAdd p₁)
  set R₂₂ := (Qᴴ * H * Q).submatrix (Fin.castLE hpq ∘ Fin.natAdd p₁)
    (Fin.castLE hpq ∘ Fin.natAdd p₁)
  set a₂ : Fin q → 𝕜 := fun s ↦ (lastRow ᵥ* Q) (Fin.castLE hpq (Fin.natAdd p₁ s))
  have hB_F' : ∀ s : Fin q, B (∑ l : Fin k, Q l (Fin.castLE hpq (Fin.natAdd p₁ s)) • F l) =
      ∑ i : Fin p₁, R₁₂ i s • arnoldiCompressedBasis hpq F Q P₂ (Fin.castAdd q i) +
      ∑ t : Fin q, R₂₂ t s • (∑ l : Fin k, Q l (Fin.castLE hpq (Fin.natAdd p₁ t)) • F l) +
      a₂ s • f := fun s ↦ by
    rw [arnoldi_transformed_basis_eq hArn hQ (Fin.castLE hpq (Fin.natAdd p₁ s))]; congr 1
    rw [sum_fin_split_prefix hpq _ (fun r hr ↦ by rw [hR₃₂ r s hr, zero_smul]), Fin.sum_univ_add]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [arnoldiCompressedBasis_castAdd]; rfl
  have hlhs : B (arnoldiCompressedBasis hpq F Q P₂ (Fin.natAdd p₁ j)) =
      (∑ s : Fin q, ∑ i : Fin p₁, (P₂ s j * R₁₂ i s) •
        arnoldiCompressedBasis hpq F Q P₂ (Fin.castAdd q i) +
       ∑ s : Fin q, ∑ t : Fin q, (P₂ s j * R₂₂ t s) •
        (∑ l : Fin k, Q l (Fin.castLE hpq (Fin.natAdd p₁ t)) • F l)) +
      ∑ s : Fin q, (P₂ s j * a₂ s) • f := by
    rw [arnoldiCompressedBasis_natAdd, map_sum]
    simp_rw [map_smul, hB_F', smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul,
      mul_assoc]
  rw [hlhs]; congr 1
  · congr 1
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_smul]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [mul_comm]
    · have hR₂₂P₂ : R₂₂ * P₂ = P₂ * (P₂ᴴ * R₂₂ * P₂) := by
        have hPP : P₂ * P₂ᴴ = 1 := by
          simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hP₂
        calc R₂₂ * P₂ = (P₂ * P₂ᴴ) * (R₂₂ * P₂) := by rw [hPP, Matrix.one_mul]
          _ = P₂ * (P₂ᴴ * R₂₂ * P₂) := by simp only [Matrix.mul_assoc]
      calc ∑ s : Fin q, ∑ t : Fin q, (P₂ s j * R₂₂ t s) •
            (∑ l : Fin k, Q l (Fin.castLE hpq (Fin.natAdd p₁ t)) • F l)
          = ∑ t : Fin q, (P₂ * (P₂ᴴ * R₂₂ * P₂)) t j •
              (∑ l : Fin k, Q l (Fin.castLE hpq (Fin.natAdd p₁ t)) • F l) := by
            rw [← hR₂₂P₂, Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Matrix.mul_apply, Finset.sum_smul]
            exact Finset.sum_congr rfl fun s _ ↦ by rw [mul_comm]
        _ = ∑ t : Fin q, ∑ i : Fin q, (P₂ t i * (P₂ᴴ * R₂₂ * P₂) i j) •
              (∑ l : Fin k, Q l (Fin.castLE hpq (Fin.natAdd p₁ t)) • F l) :=
            Finset.sum_congr rfl fun t _ ↦ by rw [Matrix.mul_apply, Finset.sum_smul]
        _ = ∑ i : Fin q, (P₂ᴴ * R₂₂ * P₂) i j •
              arnoldiCompressedBasis hpq F Q P₂ (Fin.natAdd p₁ i) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [arnoldiCompressedBasis_natAdd, Finset.smul_sum]
            exact Finset.sum_congr rfl fun t _ ↦ by rw [smul_smul, mul_comm]
  · rw [vecMul, dotProduct, Finset.sum_smul]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [mul_comm]

end LockedArnoldiAlgebraic

section LockedArnoldiNormed

variable {𝕜 V : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- **Exact locked-column residual norm**: the invariant-subspace residual on locked column `j`
has norm `‖a₁ j‖ * ‖f‖`. -/
theorem norm_locked_arnoldi_residual_eq {k p₁ q : ℕ} (hpq : p₁ + q ≤ k) {B : V →ₗ[𝕜] V}
    {F : Fin k → V} {f : V} {H : Matrix (Fin k) (Fin k) 𝕜} {lastRow : Fin k → 𝕜}
    (hArn : ∀ j : Fin k, B (F j) = ∑ i : Fin k, H i j • F i + lastRow j • f)
    {Q : Matrix (Fin k) (Fin k) 𝕜} (hQ : Q ∈ unitaryGroup (Fin k) 𝕜)
    (hR₂₁ : ∀ (r : Fin k) (j : Fin p₁), p₁ ≤ (r : ℕ) →
      (Qᴴ * H * Q) r (Fin.castLE hpq (Fin.castAdd q j)) = 0)
    (P₂ : Matrix (Fin q) (Fin q) 𝕜) (j : Fin p₁) :
    let R₁₁ := (Qᴴ * H * Q).submatrix (Fin.castLE hpq ∘ Fin.castAdd q)
      (Fin.castLE hpq ∘ Fin.castAdd q)
    let a₁ : Fin p₁ → 𝕜 := fun i ↦ (lastRow ᵥ* Q) (Fin.castLE hpq (Fin.castAdd q i))
    let G := arnoldiCompressedBasis hpq F Q P₂
    ‖B (G (Fin.castAdd q j)) - ∑ i : Fin p₁, R₁₁ i j • G (Fin.castAdd q i)‖ = ‖a₁ j‖ * ‖f‖ := by
  dsimp only; rw [locked_arnoldi_eq hpq hArn hQ hR₂₁ P₂ j, add_sub_cancel_left, norm_smul]

/-- **Locked-column Euclidean residual norm bound**: the locked-column residual norm is bounded by
`‖WithLp.toLp 2 a₁‖ * ‖f‖`. -/
theorem norm_locked_arnoldi_residual_le {k p₁ q : ℕ} (hpq : p₁ + q ≤ k) {B : V →ₗ[𝕜] V}
    {F : Fin k → V} {f : V} {H : Matrix (Fin k) (Fin k) 𝕜} {lastRow : Fin k → 𝕜}
    (hArn : ∀ j : Fin k, B (F j) = ∑ i : Fin k, H i j • F i + lastRow j • f)
    {Q : Matrix (Fin k) (Fin k) 𝕜} (hQ : Q ∈ unitaryGroup (Fin k) 𝕜)
    (hR₂₁ : ∀ (r : Fin k) (j : Fin p₁), p₁ ≤ (r : ℕ) →
      (Qᴴ * H * Q) r (Fin.castLE hpq (Fin.castAdd q j)) = 0)
    (P₂ : Matrix (Fin q) (Fin q) 𝕜) (j : Fin p₁) :
    let R₁₁ := (Qᴴ * H * Q).submatrix (Fin.castLE hpq ∘ Fin.castAdd q)
      (Fin.castLE hpq ∘ Fin.castAdd q)
    let a₁ : Fin p₁ → 𝕜 := fun i ↦ (lastRow ᵥ* Q) (Fin.castLE hpq (Fin.castAdd q i))
    let G := arnoldiCompressedBasis hpq F Q P₂
    ‖B (G (Fin.castAdd q j)) - ∑ i : Fin p₁, R₁₁ i j • G (Fin.castAdd q i)‖ ≤
      ‖WithLp.toLp 2 a₁‖ * ‖f‖ := by
  dsimp only; rw [norm_locked_arnoldi_residual_eq hpq hArn hQ hR₂₁ P₂ j]
  exact mul_le_mul_of_nonneg_right
    (PiLp.norm_apply_le (WithLp.toLp 2 fun i ↦ (lastRow ᵥ* Q) (Fin.castLE hpq (Fin.castAdd q i))) j)
    (norm_nonneg f)

/-- **Zero active-column compression residual**: the active Hessenberg columns satisfy the
compressed Arnoldi relation with zero residual norm. -/
theorem active_arnoldi_residual_eq_zero {k p₁ q : ℕ} (hpq : p₁ + q ≤ k) {B : V →ₗ[𝕜] V}
    {F : Fin k → V} {f : V} {H : Matrix (Fin k) (Fin k) 𝕜} {lastRow : Fin k → 𝕜}
    (hArn : ∀ j : Fin k, B (F j) = ∑ i : Fin k, H i j • F i + lastRow j • f)
    {Q : Matrix (Fin k) (Fin k) 𝕜} (hQ : Q ∈ unitaryGroup (Fin k) 𝕜)
    (hR₃₂ : ∀ (r : Fin k) (s : Fin q), p₁ + q ≤ (r : ℕ) →
      (Qᴴ * H * Q) r (Fin.castLE hpq (Fin.natAdd p₁ s)) = 0)
    {P₂ : Matrix (Fin q) (Fin q) 𝕜} (hP₂ : P₂ ∈ unitaryGroup (Fin q) 𝕜) (j : Fin q) :
    let R₁₂ := (Qᴴ * H * Q).submatrix (Fin.castLE hpq ∘ Fin.castAdd q)
      (Fin.castLE hpq ∘ Fin.natAdd p₁)
    let R₂₂ := (Qᴴ * H * Q).submatrix (Fin.castLE hpq ∘ Fin.natAdd p₁)
      (Fin.castLE hpq ∘ Fin.natAdd p₁)
    let a₂ : Fin q → 𝕜 := fun s ↦ (lastRow ᵥ* Q) (Fin.castLE hpq (Fin.natAdd p₁ s))
    let G := arnoldiCompressedBasis hpq F Q P₂
    ‖B (G (Fin.natAdd p₁ j)) -
      (∑ i : Fin p₁, (R₁₂ * P₂) i j • G (Fin.castAdd q i) +
       ∑ i : Fin q, (P₂ᴴ * R₂₂ * P₂) i j • G (Fin.natAdd p₁ i) +
       (a₂ ᵥ* P₂) j • f)‖ = 0 := by
  dsimp only; rw [active_arnoldi_eq hpq hArn hQ hR₃₂ hP₂ j, sub_self, norm_zero]

end LockedArnoldiNormed

section LockedArnoldiInnerProduct

variable {𝕜 V : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [InnerProductSpace 𝕜 V]

private lemma inner_sum_smul_orthonormal {k : ℕ} {F : Fin k → V} (hF : Orthonormal 𝕜 F)
    (c d : Fin k → 𝕜) :
    ⟪∑ l : Fin k, c l • F l, ∑ l : Fin k, d l • F l⟫_𝕜 = ∑ l : Fin k, star (c l) * d l := by
  rw [sum_inner]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [inner_sum]; simp_rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp hF]
  simp [RCLike.star_def]

/-- **Orthonormality preservation for the compressed basis**: if `F` is orthonormal, `Q` and `P₂`
are unitary, then `G = arnoldiCompressedBasis hpq F Q P₂` is orthonormal. -/
theorem orthonormal_arnoldiCompressedBasis {k p₁ q : ℕ} (hpq : p₁ + q ≤ k)
    {F : Fin k → V} (hF : Orthonormal 𝕜 F)
    {Q : Matrix (Fin k) (Fin k) 𝕜} (hQ : Q ∈ unitaryGroup (Fin k) 𝕜)
    {P₂ : Matrix (Fin q) (Fin q) 𝕜} (hP₂ : P₂ ∈ unitaryGroup (Fin q) 𝕜) :
    Orthonormal 𝕜 (arnoldiCompressedBasis hpq F Q P₂) := by
  have hQQ : Qᴴ * Q = 1 := by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQ
  have hPP : P₂ᴴ * P₂ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hP₂
  have hQ_col : ∀ a b : Fin k, ∑ l : Fin k, star (Q l a) * Q l b = if a = b then 1 else 0 :=
    fun a b ↦ by
      simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using
        congr_fun (congr_fun hQQ a) b
  have hdisj : ∀ (a : Fin p₁) (b : Fin q), Fin.castAdd q a ≠ Fin.natAdd p₁ b := fun a b h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  rw [orthonormal_iff_ite]; intro i j
  induction i using Fin.addCases with
  | left i₁ =>
    induction j using Fin.addCases with
    | left j₁ =>
      rw [arnoldiCompressedBasis_castAdd, arnoldiCompressedBasis_castAdd,
        inner_sum_smul_orthonormal hF, hQ_col]; simp [Fin.castLE_inj, Fin.castAdd_inj]
    | right j₂ =>
      rw [arnoldiCompressedBasis_castAdd, arnoldiCompressedBasis_natAdd, inner_sum,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc (hdisj i₁ j₂)]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [inner_smul_right, inner_sum_smul_orthonormal hF, hQ_col]
      simp [Fin.castLE_inj, hdisj i₁ s]
  | right i₂ =>
    induction j using Fin.addCases with
    | left j₁ =>
      rw [arnoldiCompressedBasis_natAdd, arnoldiCompressedBasis_castAdd, sum_inner,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc.symm (hdisj j₁ i₂)]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [inner_smul_left, inner_sum_smul_orthonormal hF, hQ_col]
      simp [Fin.castLE_inj, (hdisj j₁ s).symm]
    | right j₂ =>
      rw [arnoldiCompressedBasis_natAdd, arnoldiCompressedBasis_natAdd, sum_inner]
      have hstep : ∑ s : Fin q,
          ⟪P₂ s i₂ • ∑ l : Fin k, Q l (Fin.castLE hpq (Fin.natAdd p₁ s)) • F l,
           ∑ t : Fin q, P₂ t j₂ • ∑ l : Fin k, Q l (Fin.castLE hpq (Fin.natAdd p₁ t)) • F l⟫_𝕜 =
          ∑ s : Fin q, star (P₂ s i₂) * P₂ s j₂ := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [inner_sum]; simp_rw [inner_smul_left, inner_smul_right, inner_sum_smul_orthonormal hF,
          hQ_col, Fin.castLE_inj, Fin.natAdd_inj]; simp [RCLike.star_def]
      have hPij : ∑ s : Fin q, star (P₂ s i₂) * P₂ s j₂ = if i₂ = j₂ then 1 else 0 := by
        simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using
          congr_fun (congr_fun hPP i₂) j₂
      rw [hstep, hPij]; simp [Fin.natAdd_inj]

/-- **Augmented `(G, f)` orthonormality preservation**: if `F` is orthonormal and `f` is a unit
vector orthogonal to `F`, then the augmented family `Fin.lastCases f G` is orthonormal. -/
theorem orthonormal_lastCases_arnoldiCompressedBasis {k p₁ q : ℕ} (hpq : p₁ + q ≤ k)
    {F : Fin k → V} (hF : Orthonormal 𝕜 F) {f : V} (hf_norm : ‖f‖ = 1)
    (hf_orth : ∀ i : Fin k, ⟪F i, f⟫_𝕜 = 0)
    {Q : Matrix (Fin k) (Fin k) 𝕜} (hQ : Q ∈ unitaryGroup (Fin k) 𝕜)
    {P₂ : Matrix (Fin q) (Fin q) 𝕜} (hP₂ : P₂ ∈ unitaryGroup (Fin q) 𝕜) :
    Orthonormal 𝕜 (Fin.lastCases f (arnoldiCompressedBasis hpq F Q P₂)) := by
  have hG := orthonormal_arnoldiCompressedBasis hpq hF hQ hP₂
  have hGf : ∀ j : Fin (p₁ + q), ⟪arnoldiCompressedBasis hpq F Q P₂ j, f⟫_𝕜 = 0 := fun j ↦ by
    induction j using Fin.addCases with
    | left j₁ =>
      rw [arnoldiCompressedBasis_castAdd, sum_inner]
      exact Finset.sum_eq_zero fun l _ ↦ by rw [inner_smul_left, hf_orth l, mul_zero]
    | right j₂ =>
      rw [arnoldiCompressedBasis_natAdd, sum_inner]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [inner_smul_left, sum_inner,
        Finset.sum_eq_zero fun l _ ↦ by rw [inner_smul_left, hf_orth l, mul_zero], mul_zero]
  rw [orthonormal_iff_ite]; intro i j
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => simp [inner_self_eq_norm_sq_to_K, hf_norm]
    | cast j' =>
      rw [Fin.lastCases_last, Fin.lastCases_castSucc,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc (Fin.ne_of_gt j'.castSucc_lt_last),
        ← inner_conj_symm, hGf j', map_zero]
  | cast i' =>
    cases j using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_castSucc, Fin.lastCases_last,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc (Fin.ne_of_lt i'.castSucc_lt_last), hGf i']
    | cast j' => simpa [Fin.castSucc_inj] using orthonormal_iff_ite.mp hG i' j'

end LockedArnoldiInnerProduct

section ExistentialCompression

variable {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- **Abstract locked-Hessenberg Arnoldi compression theorem**: given an Arnoldi relation
`B (F j) = ∑ i, H i j • F i + lastRow j • f` and a unitary transformation `Q` putting
`R = Qᴴ * H * Q` into upper-triangular form with `p₁` locked and `q` active columns (`p₁ + q ≤ k`),
there exist `P₂ ∈ unitaryGroup (Fin q) 𝕜` and `β : 𝕜` such that
`G = arnoldiCompressedBasis hpq F Q P₂` satisfies the locked-block and active-Hessenberg exact
Arnoldi identities, `P₂ᴴ * R₂₂ * P₂` is upper Hessenberg, `stackRow (P₂ᴴ * R₂₂ * P₂) (a₂ ᵥ* P₂)`
is rectangular upper Hessenberg, and `a₂ ᵥ* P₂` is concentrated on its last entry `β` with
`‖β‖ = ‖WithLp.toLp 2 a₂‖`. -/
theorem exists_locked_hessenberg_arnoldi_compression {k p₁ q : ℕ} (hpq : p₁ + q ≤ k)
    {B : V →ₗ[𝕜] V} {F : Fin k → V} {f : V}
    {H : Matrix (Fin k) (Fin k) 𝕜} {lastRow : Fin k → 𝕜}
    (hArn : ∀ j : Fin k, B (F j) = ∑ i : Fin k, H i j • F i + lastRow j • f)
    {Q : Matrix (Fin k) (Fin k) 𝕜} (hQ : Q ∈ unitaryGroup (Fin k) 𝕜)
    (hR_tri : (Qᴴ * H * Q).IsUpperTriangular) :
    let R₁₁ := (Qᴴ * H * Q).submatrix (Fin.castLE hpq ∘ Fin.castAdd q)
      (Fin.castLE hpq ∘ Fin.castAdd q)
    let R₁₂ := (Qᴴ * H * Q).submatrix (Fin.castLE hpq ∘ Fin.castAdd q)
      (Fin.castLE hpq ∘ Fin.natAdd p₁)
    let R₂₂ := (Qᴴ * H * Q).submatrix (Fin.castLE hpq ∘ Fin.natAdd p₁)
      (Fin.castLE hpq ∘ Fin.natAdd p₁)
    let a₁ : Fin p₁ → 𝕜 := fun i ↦ (lastRow ᵥ* Q) (Fin.castLE hpq (Fin.castAdd q i))
    let a₂ : Fin q → 𝕜 := fun s ↦ (lastRow ᵥ* Q) (Fin.castLE hpq (Fin.natAdd p₁ s))
    ∃ P₂ ∈ unitaryGroup (Fin q) 𝕜, ∃ β : 𝕜,
      let G := arnoldiCompressedBasis hpq F Q P₂
      let Hhat := P₂ᴴ * R₂₂ * P₂
      (∀ j : Fin p₁, B (G (Fin.castAdd q j)) =
        ∑ i : Fin p₁, R₁₁ i j • G (Fin.castAdd q i) + a₁ j • f) ∧
      (∀ j : Fin q, B (G (Fin.natAdd p₁ j)) =
        ∑ i : Fin p₁, (R₁₂ * P₂) i j • G (Fin.castAdd q i) +
        ∑ i : Fin q, Hhat i j • G (Fin.natAdd p₁ i) + (a₂ ᵥ* P₂) j • f) ∧
      Hhat.IsUpperHessenberg ∧
      (stackRow Hhat (a₂ ᵥ* P₂)).IsRectUpperHessenberg ∧
      (∀ j : Fin q, (j : ℕ) + 1 < q → (a₂ ᵥ* P₂) j = 0) ∧
      (∀ h : 0 < q, (a₂ ᵥ* P₂) ⟨q - 1, Nat.sub_lt h Nat.one_pos⟩ = β) ∧
      ‖β‖ = ‖WithLp.toLp 2 a₂‖ := by
  dsimp only
  set R₂₂ := (Qᴴ * H * Q).submatrix (Fin.castLE hpq ∘ Fin.natAdd p₁)
    (Fin.castLE hpq ∘ Fin.natAdd p₁)
  set a₂ : Fin q → 𝕜 := fun s ↦ (lastRow ᵥ* Q) (Fin.castLE hpq (Fin.natAdd p₁ s))
  obtain ⟨P₂, hP₂, β, hHess, hzero, hlast, hnorm, hRect⟩ :=
    exists_unitary_conj_isUpperHessenberg_and_row_eq_single_last R₂₂ a₂
  have hR₂₁ : ∀ (r : Fin k) (j : Fin p₁), p₁ ≤ (r : ℕ) →
      (Qᴴ * H * Q) r (Fin.castLE hpq (Fin.castAdd q j)) = 0 := fun r j hr ↦
    hR_tri (show Fin.castLE hpq (Fin.castAdd q j) < r by rw [Fin.lt_def]; simp; omega)
  have hR₃₂ : ∀ (r : Fin k) (s : Fin q), p₁ + q ≤ (r : ℕ) →
      (Qᴴ * H * Q) r (Fin.castLE hpq (Fin.natAdd p₁ s)) = 0 := fun r s hr ↦
    hR_tri (show Fin.castLE hpq (Fin.natAdd p₁ s) < r by rw [Fin.lt_def]; simp; omega)
  exact ⟨P₂, hP₂, β, fun j ↦ locked_arnoldi_eq hpq hArn hQ hR₂₁ P₂ j,
    fun j ↦ active_arnoldi_eq hpq hArn hQ hR₃₂ hP₂ j, hHess, hRect, hzero, hlast, hnorm⟩

end ExistentialCompression

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete positive and negative witnesses for `Matrix.stackRow` and
`Matrix.IsRectUpperHessenberg` on `Fin 2`. -/
theorem exists_stackRow_isRectUpperHessenberg_and_not_fin_two :
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (r : Fin 2 → ℝ),
      (stackRow A r).IsRectUpperHessenberg ∧ stackRow A r ≠ 0) ∧
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (r : Fin 2 → ℝ),
      ¬ (stackRow A r).IsRectUpperHessenberg := by
  refine ⟨⟨1, ![0, 1], ?_, fun h0 ↦ ?_⟩, ⟨1, ![1, 0], fun h ↦ ?_⟩⟩
  · rw [isRectUpperHessenberg_stackRow_iff]
    refine ⟨by rw [isUpperHessenberg_fin_iff]; intro i j hij; omega, fun j hj ↦ ?_⟩
    fin_cases j <;> simp_all
  · have h21 := congr_fun (congr_fun h0 (Fin.last 2)) 1
    rw [stackRow_apply_last] at h21; simp at h21
  · have h0 := ((isRectUpperHessenberg_stackRow_iff _ _).mp h).2 0 (by decide); simp at h0

/-- Concrete `Fin 2` witness for `exists_unitary_conj_isUpperHessenberg_and_row_eq_single_last`
with a nonzero row vector `a = ![3, 4]` compressed to `‖β‖ = 5`. -/
theorem exists_hessenberg_compression_witness_fin_two :
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 2
    let a : Fin 2 → ℝ := ![3, 4]
    ∃ P ∈ unitaryGroup (Fin 2) ℝ, ∃ β : ℝ,
      (Pᴴ * R * P).IsUpperHessenberg ∧ (a ᵥ* P) 0 = 0 ∧ (a ᵥ* P) 1 = β ∧ ‖β‖ = 5 := by
  dsimp only
  obtain ⟨P, hP, β, hHess, hzero, hlast, hnorm, -⟩ :=
    exists_unitary_conj_isUpperHessenberg_and_row_eq_single_last
      (Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else 2) ![3, 4]
  have ha_norm : ‖WithLp.toLp 2 (![(3 : ℝ), 4])‖ = 5 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; norm_num
  exact ⟨P, hP, β, hHess, hzero 0 (by decide), hlast (by decide), hnorm.trans ha_norm⟩

/-- Concrete `Fin 3` witness for locked-Hessenberg Arnoldi compression (`k = 3`, `p₁ = 1`, `q = 1`)
on `EuclideanSpace ℂ (Fin 3)` with an orthonormal basis and a nonzero diagonal operator. -/
theorem exists_locked_arnoldi_compression_witness_fin_three :
    let B : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) :=
      (diagonal (![(2 : ℂ), 3, 5])).toEuclideanLin
    let F : Fin 3 → EuclideanSpace ℂ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℂ
    ∃ P₂ ∈ unitaryGroup (Fin 1) ℂ,
      let G := arnoldiCompressedBasis (p₁ := 1) (q := 1) (by decide : 1 + 1 ≤ 3) F 1 P₂
      Orthonormal ℂ G ∧
      B (G (Fin.castAdd 1 0)) = (2 : ℂ) • G (Fin.castAdd 1 0) ∧
      B (G (Fin.natAdd 1 0)) = (3 : ℂ) • G (Fin.natAdd 1 0) := by
  dsimp only
  let H : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![2, 3, 5]
  have hArn : ∀ j : Fin 3, H.toEuclideanLin (EuclideanSpace.basisFun (Fin 3) ℂ j) =
      ∑ i : Fin 3, H i j • EuclideanSpace.basisFun (Fin 3) ℂ i + (0 : Fin 3 → ℂ) j • 0 := fun j ↦ by
    ext r; simp only [H, toLpLin_apply, mulVec_diagonal, Pi.zero_apply, zero_smul, add_zero,
      EuclideanSpace.basisFun_apply, WithLp.ofLp_toLp, PiLp.ofLp_single, Pi.single_apply,
      WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      diagonal_apply]
    rw [Finset.sum_eq_single j]
    · by_cases hrj : r = j <;> simp [hrj]
    · intro i _ hij; simp [hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hQ : (1 : Matrix (Fin 3) (Fin 3) ℂ) ∈ unitaryGroup (Fin 3) ℂ := Submonoid.one_mem _
  have hR_tri : ((1 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ * H * 1).IsUpperTriangular := by
    simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, H]
    intro i j hji; exact isDiag_diagonal _ (ne_of_gt hji)
  obtain ⟨P₂, hP₂, -, hlock, hact, -, -, -, -, -⟩ :=
    exists_locked_hessenberg_arnoldi_compression (p₁ := 1) (q := 1) (by decide : 1 + 1 ≤ 3)
      hArn hQ hR_tri
  refine ⟨P₂, hP₂,
    orthonormal_arnoldiCompressedBasis _ (EuclideanSpace.basisFun (Fin 3) ℂ).orthonormal hQ hP₂,
    ?_, ?_⟩
  · have hl := hlock 0
    simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, vecMul_one, Pi.zero_apply,
      zero_smul, add_zero, Fin.sum_univ_one] at hl
    have h00 : (H.submatrix (Fin.castLE (by decide : 1 + 1 ≤ 3) ∘ Fin.castAdd 1)
        (Fin.castLE (by decide : 1 + 1 ≤ 3) ∘ Fin.castAdd 1)) 0 0 = 2 := by simp [H]
    rwa [h00] at hl
  · have hP₂_sq : P₂ᴴ * diagonal (![(3 : ℂ)]) * P₂ = diagonal ![(3 : ℂ)] := by
      have hPP : P₂ᴴ * P₂ = 1 := by
        simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hP₂
      have hdiag : diagonal (![(3 : ℂ)]) = (3 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        ext i j; fin_cases i; fin_cases j; simp
      rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPP]
    have hact0 := hact 0
    simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, vecMul_one,
      Fin.sum_univ_one] at hact0
    have hR12 : (H.submatrix (Fin.castLE (by decide : 1 + 1 ≤ 3) ∘ Fin.castAdd 1)
        (Fin.castLE (by decide : 1 + 1 ≤ 3) ∘ Fin.natAdd 1) * P₂) 0 0 = 0 := by
      simp [H, Matrix.mul_apply]
    have hR22 : H.submatrix (Fin.castLE (by decide : 1 + 1 ≤ 3) ∘ Fin.natAdd 1)
        (Fin.castLE (by decide : 1 + 1 ≤ 3) ∘ Fin.natAdd 1) = diagonal ![(3 : ℂ)] := by
      ext i j; fin_cases i; fin_cases j; simp [H]
    rw [hR12, zero_smul, zero_add, hR22, hP₂_sq] at hact0
    simpa [vecMul, dotProduct] using hact0
end Witnesses
end Matrix
