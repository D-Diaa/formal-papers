module

public import PaperLib.Combinatorics.HadamardMatrix.Equivalence
public import PaperLib.Combinatorics.HadamardMatrix.PlugIn
public import PaperLib.Combinatorics.HadamardMatrix.WeighingMatrix
public import PaperLib.Combinatorics.StructuralDecomposition.ThickTeInterlace
public import PaperLib.LinearAlgebra.TubalTensor.Algebra

/-!
# Skew Hadamard Equivalence and Integer Signed Permutation Matrices

Foundational algebra and equivalence theory (under standard Lean axioms) extending
`Matrix.IsSkewHadamard`, `Matrix.IsHadamardEquiv`, and `Matrix.IsPermMatrix`: structural and
quadratic identities for skew Hadamard matrices, complex Hermitian companions $\mathrm{i}(I - H)$,
signed permutation matrices (the integer orthogonal group $O_n(\mathbb{Z})$), skew-Hadamard
($\mathsf{SH}$-) equivalence, and explicit small-order witnesses separating $\mathsf{H}$- and
$\mathsf{SH}$-equivalence at order $2$.

## Main declarations

* `Matrix.IsSkewHadamard.mul_transpose`, `Matrix.IsSkewHadamard.transpose_mul`,
  `Matrix.IsSkewHadamard.isPmOne`, `Matrix.IsSkewHadamard.apply_eq_one_or_neg_one`,
  `Matrix.IsSkewHadamard.isPMOneMatrix`, `Matrix.IsSkewHadamard.transpose_eq_two_smul_sub`,
  `Matrix.IsSkewHadamard.one_sub_sq`, `Matrix.IsSkewHadamard.card_eq_one_or_two_or_four_dvd`,
  `Matrix.IsSkewHadamard.transpose`, `Matrix.isSkewHadamard_transpose_iff`,
  `Matrix.IsSkewHadamard.submatrix_equiv`, `Matrix.isSkewHadamard_submatrix_equiv_self_iff`:
  algebraic identities, order obstruction, and closure properties extending `Matrix.IsSkewHadamard`.
* `Matrix.skewHermitianCompanion`, `Matrix.isHermitian_skewHermitianCompanion`,
  `Matrix.skewHermitianCompanion_sq`: complex Hermitian companion $\mathrm{i}(I - H)$ and its
  quadratic identity $A^2 = (n - 1)I$.
* `Matrix.IsPermMatrix.mul_transpose`, `Matrix.IsPermMatrix.transpose_mul`,
  `Matrix.isPermMatrix_iff_unique_nonzero`: orthogonality and unique-nonzero characterization for
  `Matrix.IsPermMatrix`.
* `Matrix.IsSignedPermMatrix`, `Matrix.IsPermMatrix.isSignedPermMatrix`,
  `Matrix.isSignedPermMatrix_iff_exists_diagonal_mul_permMatrix`,
  `Matrix.isSignedPermMatrix_iff_mul_transpose_eq_one`,
  `Matrix.isSignedPermMatrix_iff_mem_orthogonalGroup`, `Matrix.finite_setOf_isSignedPermMatrix`:
  signed permutation matrices, identification with $O_n(\mathbb{Z})$ and
  $\mathrm{diag}(\varepsilon) P_\sigma$, group closure, and finiteness.
* `Matrix.isHadamardEquiv_int_iff_exists_signedPermMatrix`,
  `Matrix.isHadamardEquiv_int_iff_isSignedPermEquiv`, `Matrix.IsHadamardEquiv.isPMOneMatrix_iff`,
  `Matrix.IsSHEquiv`, `Matrix.equivalence_isSHEquiv`, `Matrix.IsSHEquiv.isHadamardEquiv`,
  `Matrix.isSHEquiv_iff_exists_perm_sign`, `Matrix.IsSHEquiv.transpose`,
  `Matrix.isSHEquiv_transpose_iff`, `Matrix.IsSHEquiv.isSkewHadamard_iff`: integer signed
  permutation characterizations of `Matrix.IsHadamardEquiv`, skew-Hadamard equivalence
  `Matrix.IsSHEquiv`, and invariance of `Matrix.IsSkewHadamard`.
* `Matrix.skewHadamardOne`, `Matrix.skewHadamardTwo`, `Matrix.isSkewHadamard_skewHadamardOne`,
  `Matrix.isSkewHadamard_skewHadamardTwo`, `Matrix.not_isSkewHadamard_sylvesterTwoInt`,
  `Matrix.isHadamardEquiv_sylvesterTwoInt_skewHadamardTwo`,
  `Matrix.not_isSHEquiv_sylvesterTwoInt_skewHadamardTwo`: explicit witnesses of orders $1, 2$
  and strict separation of `Matrix.IsSHEquiv` from `Matrix.IsHadamardEquiv` on
  `Matrix.sylvesterTwoInt`.
-/

public section

namespace Matrix

/-! ### Algebraic identities and closure for `Matrix.IsSkewHadamard` -/

section SkewHadamardExt

section RingProps

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]

/-- Transpose identity `Hᵀ = (2 : R) • 1 - H` for a skew-Hadamard matrix. -/
theorem IsSkewHadamard.transpose_eq_two_smul_sub {H : Matrix n n R} (hH : H.IsSkewHadamard) :
    Hᵀ = (2 : R) • (1 : Matrix n n R) - H :=
  eq_sub_of_add_eq' hH.skew_sum

/-- Row-orthogonality identity `H * Hᵀ = |n| • 1` for a skew-Hadamard matrix with trivial star. -/
theorem IsSkewHadamard.mul_transpose [TrivialStar R] {H : Matrix n n R} (hH : H.IsSkewHadamard) :
    H * Hᵀ = (Fintype.card n : R) • (1 : Matrix n n R) := by
  simpa [conjTranspose_eq_transpose_of_trivial] using hH.isHadamard.mul_conjTranspose

/-- Column-orthogonality identity `Hᵀ * H = |n| • 1` for a skew-Hadamard matrix with trivial
star. -/
theorem IsSkewHadamard.transpose_mul [TrivialStar R] {H : Matrix n n R} (hH : H.IsSkewHadamard) :
    Hᵀ * H = (Fintype.card n : R) • (1 : Matrix n n R) := by
  simpa [conjTranspose_eq_transpose_of_trivial] using hH.isHadamard.conjTranspose_mul

/-- Every entry of a skew-Hadamard matrix over a trivial-star integral domain equals `1` or `-1`.
-/
theorem IsSkewHadamard.apply_eq_one_or_neg_one [TrivialStar R] [IsDomain R] {H : Matrix n n R}
    (hH : H.IsSkewHadamard) (i j : n) : H i j = 1 ∨ H i j = -1 :=
  Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.isHadamard.apply_mem i j)

/-- Every skew-Hadamard matrix over a trivial-star integral domain is a `±1`-matrix
(`Matrix.IsPmOne`). -/
theorem IsSkewHadamard.isPmOne [TrivialStar R] [IsDomain R] {H : Matrix n n R}
    (hH : H.IsSkewHadamard) : H.IsPmOne :=
  (isPmOne_iff.mpr hH.apply_eq_one_or_neg_one)

/-- Quadratic polynomial identity `(1 - H) ^ 2 = -((|n| - 1) • 1)` for a skew-Hadamard matrix with
trivial star. -/
theorem IsSkewHadamard.one_sub_sq [TrivialStar R] {H : Matrix n n R} (hH : H.IsSkewHadamard) :
    (1 - H) ^ 2 = -(((Fintype.card n : R) - 1) • (1 : Matrix n n R)) := by
  calc (1 - H) ^ 2
      = 1 - ((2 : R) • H - H * H) := by
          rw [sq, sub_mul, one_mul, mul_sub, mul_one, two_smul]
          abel
    _ = 1 - H * ((2 : R) • (1 : Matrix n n R) - H) := by
          rw [mul_sub, mul_smul_comm, mul_one]
    _ = 1 - (Fintype.card n : R) • (1 : Matrix n n R) := by
          rw [← hH.transpose_eq_two_smul_sub, hH.mul_transpose]
    _ = -(((Fintype.card n : R) - 1) • (1 : Matrix n n R)) := by
          rw [sub_smul, one_smul]
          abel

/-- The transpose of a skew-Hadamard matrix is skew-Hadamard. -/
theorem IsSkewHadamard.transpose {H : Matrix n n R} (hH : H.IsSkewHadamard) :
    Hᵀ.IsSkewHadamard := by
  refine ⟨?_, by rw [transpose_transpose, add_comm, hH.skew_sum]⟩
  have hmul := hH.isHadamard.mul_conjTranspose
  have htmul := hH.isHadamard.conjTranspose_mul
  refine ⟨fun i j ↦ hH.isHadamard.apply_mem j i, ?_, ?_⟩
  · ext i j
    have hij := congr($htmul j i)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      mul_comm, Matrix.one_apply, eq_comm] using hij
  · ext i j
    have hij := congr($hmul j i)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      mul_comm, Matrix.one_apply, eq_comm] using hij

/-- A square matrix has skew-Hadamard transpose if and only if it is skew-Hadamard. -/
theorem isSkewHadamard_transpose_iff {H : Matrix n n R} :
    Hᵀ.IsSkewHadamard ↔ H.IsSkewHadamard :=
  ⟨fun h ↦ by simpa using h.transpose, IsSkewHadamard.transpose⟩

/-- Symmetric reindexing along a bijection preserves `Matrix.IsSkewHadamard`. -/
theorem IsSkewHadamard.submatrix_equiv {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix n n R} (hH : H.IsSkewHadamard) (e : m ≃ n) :
    (H.submatrix e e).IsSkewHadamard := by
  refine ⟨(isHadamard_submatrix_equiv_iff e e).mpr hH.isHadamard, ?_⟩
  ext i j
  have h := congr($hH.skew_sum (e i) (e j))
  simpa [Matrix.one_apply, e.injective.eq_iff] using h

/-- Symmetric reindexing along a bijection preserves and reflects `Matrix.IsSkewHadamard`. -/
theorem isSkewHadamard_submatrix_equiv_self_iff {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix n n R} (e : m ≃ n) :
    (H.submatrix e e).IsSkewHadamard ↔ H.IsSkewHadamard :=
  ⟨fun h ↦ by simpa using h.submatrix_equiv e.symm, fun h ↦ h.submatrix_equiv e⟩

end RingProps

section IntProps

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every integer skew-Hadamard matrix has entries in `{-1, 1}` (`Matrix.IsPMOneMatrix`). -/
theorem IsSkewHadamard.isPMOneMatrix {H : Matrix n n ℤ} (hH : H.IsSkewHadamard) :
    H.IsPMOneMatrix :=
  (isPMOneMatrix_iff H).mpr hH.apply_eq_one_or_neg_one

/-- Order obstruction for integer skew-Hadamard matrices: `|n| = 1`, `|n| = 2`, or `4 ∣ |n|`. -/
theorem IsSkewHadamard.card_eq_one_or_two_or_four_dvd {H : Matrix n n ℤ}
    (hH : H.IsSkewHadamard) :
    Fintype.card n = 1 ∨ Fintype.card n = 2 ∨ 4 ∣ Fintype.card n :=
  hH.isHadamard.card_eq_one_or_two_or_four_dvd_of_int

end IntProps

end SkewHadamardExt

/-! ### Complex Hermitian companions of skew Hadamard matrices -/

section Companion

/-- The complex Hermitian companion `A(H) = i • (1 - H_ℂ)` of an integer square matrix `H`. -/
@[expose] noncomputable def skewHermitianCompanion {n : Type*} [DecidableEq n]
    (H : Matrix n n ℤ) : Matrix n n ℂ :=
  Complex.I • (1 - H.map (Int.cast : ℤ → ℂ))

/-- Definitional unfolding of `Matrix.skewHermitianCompanion`. -/
lemma skewHermitianCompanion_def {n : Type*} [DecidableEq n] (H : Matrix n n ℤ) :
    H.skewHermitianCompanion = Complex.I • (1 - H.map (Int.cast : ℤ → ℂ)) := rfl

@[simp, grind =]
lemma skewHermitianCompanion_apply {n : Type*} [DecidableEq n] (H : Matrix n n ℤ) (i j : n) :
    H.skewHermitianCompanion i j =
      Complex.I * ((1 : Matrix n n ℂ) i j - (H i j : ℂ)) := by
  simp [skewHermitianCompanion_def]

/-- The complex companion `H.skewHermitianCompanion` of a skew-Hadamard matrix `H` is
Hermitian. -/
theorem isHermitian_skewHermitianCompanion {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℤ} (hH : H.IsSkewHadamard) :
    H.skewHermitianCompanion.IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [hH.diag_eq_one i]
  · simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij), hH.offDiag_skew hij]

/-- The complex companion `A = H.skewHermitianCompanion` of a skew-Hadamard matrix `H` of order
`n` satisfies `A ^ 2 = (n - 1) • 1`. -/
theorem skewHermitianCompanion_sq {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℤ} (hH : H.IsSkewHadamard) :
    H.skewHermitianCompanion ^ 2 = ((Fintype.card n : ℂ) - 1) • (1 : Matrix n n ℂ) := by
  let φ := (Int.castRingHom ℂ).mapMatrix (m := n)
  have h1 : φ ((1 - H) ^ 2) = (1 - H.map (Int.cast : ℤ → ℂ)) ^ 2 := by
    rw [map_pow, map_sub, map_one]; rfl
  have h2 : φ (-(((Fintype.card n : ℤ) - 1) • (1 : Matrix n n ℤ))) =
      -(((Fintype.card n : ℂ) - 1) • (1 : Matrix n n ℂ)) := by
    ext i j
    simp only [φ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij]
  have hsq : (1 - H.map (Int.cast : ℤ → ℂ)) ^ 2 =
      -(((Fintype.card n : ℂ) - 1) • (1 : Matrix n n ℂ)) :=
    h1.symm.trans ((congr_arg φ hH.one_sub_sq).trans h2)
  rw [skewHermitianCompanion_def, smul_pow, hsq, Complex.I_sq, smul_neg, neg_one_smul, neg_neg]

end Companion

/-! ### Orthogonality and characterizations for `Matrix.IsPermMatrix` and signed permutations -/

section PermMatrixExt

private lemma permMatrix_entry_apply {n R : Type*} [DecidableEq n] [Zero R] [One R]
    (σ : Equiv.Perm n) (i j : n) : σ.permMatrix R i j = if σ i = j then 1 else 0 := by
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq, eq_comm]

private lemma exists_perm_of_unique_row_col {n R : Type*} [Zero R] {P : Matrix n n R}
    (hrow : ∀ i, ∃! j, P i j ≠ 0) (hcol : ∀ j, ∃! i, P i j ≠ 0) :
    ∃ σ : Equiv.Perm n, ∀ i j, P i j ≠ 0 ↔ σ i = j := by
  classical
  choose f hf hf_uniq using fun i ↦ hrow i
  choose g hg hg_uniq using fun j ↦ hcol j
  let σ : Equiv.Perm n :=
    { toFun := f
      invFun := g
      left_inv := fun i ↦ (hg_uniq (f i) i (hf i)).symm
      right_inv := fun j ↦ (hf_uniq (g j) j (hg j)).symm }
  refine ⟨σ, fun i j ↦ ⟨fun hij ↦ (hf_uniq i j hij).symm, ?_⟩⟩
  rintro rfl
  exact hf i

/-- Every permutation matrix `P` over a commutative ring satisfies `P * Pᵀ = 1`. -/
theorem IsPermMatrix.mul_transpose {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {P : Matrix n n R} (hP : P.IsPermMatrix) : P * Pᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff n R).mp hP.mem_orthogonalGroup

/-- Every permutation matrix `P` over a commutative ring satisfies `Pᵀ * P = 1`. -/
theorem IsPermMatrix.transpose_mul {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {P : Matrix n n R} (hP : P.IsPermMatrix) : Pᵀ * P = 1 :=
  (Matrix.mem_orthogonalGroup_iff' n R).mp hP.mem_orthogonalGroup

/-- A square matrix `P` over a ring with `1 ≠ 0` is a permutation matrix if and only if every
entry lies in `{0, 1}` and every row and column contains a unique nonzero entry. -/
theorem isPermMatrix_iff_unique_nonzero {n R : Type*} [DecidableEq n] [Zero R] [One R]
    [NeZero (1 : R)] {P : Matrix n n R} :
    P.IsPermMatrix ↔
      (∀ i j, P i j = 0 ∨ P i j = 1) ∧ (∀ i, ∃! j, P i j ≠ 0) ∧ (∀ j, ∃! i, P i j ≠ 0) := by
  rw [isPermMatrix_iff]
  refine ⟨?_, fun ⟨h01, hrow, hcol⟩ ↦ ?_⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨fun i j ↦ ?_,
      fun i ↦ ⟨σ i, ?_, fun j hj ↦ ?_⟩,
      fun j ↦ ⟨σ.symm j, ?_, fun i hi ↦ ?_⟩⟩
    · rw [permMatrix_entry_apply]
      split_ifs <;> simp
    · dsimp only
      rw [permMatrix_entry_apply]
      simp
    · dsimp only at hj
      rw [permMatrix_entry_apply] at hj
      by_contra hne
      simp [Ne.symm hne] at hj
    · dsimp only
      rw [permMatrix_entry_apply]
      simp
    · dsimp only at hi
      rw [permMatrix_entry_apply] at hi
      by_contra hne
      have hne' : σ i ≠ j := fun h ↦ hne (σ.injective (by simp [h]))
      simp [hne'] at hi
  · obtain ⟨σ, hσ⟩ := exists_perm_of_unique_row_col hrow hcol
    refine ⟨σ, ext fun i j ↦ ?_⟩
    rw [permMatrix_entry_apply]
    split_ifs with hij
    · exact (h01 i j).resolve_left ((hσ i j).mpr hij)
    · exact not_ne_iff.mp fun hne ↦ hij ((hσ i j).mp hne)

end PermMatrixExt

section SignedPermMatrix

/-- An integer square matrix `P` is a *signed permutation matrix* if every entry lies in
`{-1, 0, 1}` and every row and every column contains a unique nonzero entry. -/
@[expose] def IsSignedPermMatrix {n : Type*} (P : Matrix n n ℤ) : Prop :=
  (∀ i j, P i j = -1 ∨ P i j = 0 ∨ P i j = 1) ∧
    (∀ i, ∃! j, P i j ≠ 0) ∧ (∀ j, ∃! i, P i j ≠ 0)

/-- Definitional unfolding of `Matrix.IsSignedPermMatrix`. -/
lemma isSignedPermMatrix_def {n : Type*} (P : Matrix n n ℤ) :
    P.IsSignedPermMatrix =
      ((∀ i j, P i j = -1 ∨ P i j = 0 ∨ P i j = 1) ∧
        (∀ i, ∃! j, P i j ≠ 0) ∧ (∀ j, ∃! i, P i j ≠ 0)) := rfl

@[simp, grind =]
lemma isSignedPermMatrix_iff {n : Type*} {P : Matrix n n ℤ} :
    P.IsSignedPermMatrix ↔
      (∀ i j, P i j = -1 ∨ P i j = 0 ∨ P i j = 1) ∧
        (∀ i, ∃! j, P i j ≠ 0) ∧ (∀ j, ∃! i, P i j ≠ 0) := Iff.rfl

/-- Every integer permutation matrix is a signed permutation matrix. -/
theorem IsPermMatrix.isSignedPermMatrix {n : Type*} [DecidableEq n] {P : Matrix n n ℤ}
    (hP : P.IsPermMatrix) : P.IsSignedPermMatrix := by
  have h := isPermMatrix_iff_unique_nonzero.mp hP
  exact ⟨fun i j ↦ (h.1 i j).elim (fun hx ↦ Or.inr (Or.inl hx)) (fun hx ↦ Or.inr (Or.inr hx)),
    h.2.1, h.2.2⟩

/-- The transpose of a signed permutation matrix is a signed permutation matrix. -/
theorem IsSignedPermMatrix.transpose {n : Type*} {P : Matrix n n ℤ}
    (hP : P.IsSignedPermMatrix) : Pᵀ.IsSignedPermMatrix :=
  ⟨fun i j ↦ hP.1 j i, hP.2.2, hP.2.1⟩

/-- A square integer matrix has signed-permutation transpose if and only if it is a signed
permutation matrix. -/
theorem isSignedPermMatrix_transpose_iff {n : Type*} {P : Matrix n n ℤ} :
    Pᵀ.IsSignedPermMatrix ↔ P.IsSignedPermMatrix :=
  ⟨fun h ↦ h.transpose, fun h ↦ h.transpose⟩

/-- The identity matrix is a signed permutation matrix. -/
theorem IsSignedPermMatrix.one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℤ).IsSignedPermMatrix :=
  (isPermMatrix_one (n := n) (R := ℤ)).isSignedPermMatrix

/-- A matrix `P` on a finite index type is a signed permutation matrix if and only if
`P = diagonal ε * σ.permMatrix ℤ` for some `±1`-valued sign vector `ε` and `σ : Equiv.Perm n`. -/
theorem isSignedPermMatrix_iff_exists_diagonal_mul_permMatrix {n : Type*} [Fintype n]
    [DecidableEq n] {P : Matrix n n ℤ} :
    P.IsSignedPermMatrix ↔
      ∃ (ε : n → ℤ) (σ : Equiv.Perm n),
        (∀ i, ε i = 1 ∨ ε i = -1) ∧ P = diagonal ε * σ.permMatrix ℤ := by
  refine ⟨fun ⟨htri, hrow, hcol⟩ ↦ ?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := exists_perm_of_unique_row_col hrow hcol
    refine ⟨fun i ↦ P i (σ i), σ, fun i ↦ ?_, ext fun i j ↦ ?_⟩
    · have hne : P i (σ i) ≠ 0 := (hσ i (σ i)).mpr rfl
      rcases htri i (σ i) with h | h | h
      · exact Or.inr h
      · exact (hne h).elim
      · exact Or.inl h
    · rw [diagonal_mul, permMatrix_entry_apply]
      split_ifs with hij
      · subst hij; simp
      · rw [mul_zero]
        exact not_ne_iff.mp fun hne ↦ hij ((hσ i j).mp hne)
  · rintro ⟨ε, σ, hε, rfl⟩
    let M : Matrix n n ℤ := diagonal ε * σ.permMatrix ℤ
    have hε_ne : ∀ i, ε i ≠ 0 := fun i ↦ by rcases hε i with h | h <;> simp [h]
    have hentry : ∀ i j, M i j = if σ i = j then ε i else 0 := fun i j ↦ by
      change (diagonal ε * σ.permMatrix ℤ) i j = _
      rw [diagonal_mul, permMatrix_entry_apply]
      split_ifs <;> simp
    refine ⟨fun i j ↦ ?_,
      fun i ↦ ⟨σ i, ?_, fun j (hj : M i j ≠ 0) ↦ ?_⟩,
      fun j ↦ ⟨σ.symm j, ?_, fun i (hi : M i j ≠ 0) ↦ ?_⟩⟩
    · change M i j = -1 ∨ M i j = 0 ∨ M i j = 1
      rw [hentry]
      split_ifs
      · rcases hε i with h | h <;> [exact Or.inr (Or.inr h); exact Or.inl h]
      · exact Or.inr (Or.inl rfl)
    · change M i (σ i) ≠ 0
      simp [hentry, hε_ne i]
    · rw [hentry] at hj
      by_contra hne
      exact hj (by simp [Ne.symm hne])
    · change M (σ.symm j) j ≠ 0
      simp [hentry, hε_ne (σ.symm j)]
    · rw [hentry] at hi
      by_contra hne
      have hne' : σ i ≠ j := fun h ↦ hne (σ.injective (by simp [h]))
      exact hi (by simp [hne'])

/-- An integer matrix `P` on a finite index type is a signed permutation matrix if and only if
`P * Pᵀ = 1`. -/
theorem isSignedPermMatrix_iff_mul_transpose_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℤ} :
    P.IsSignedPermMatrix ↔ P * Pᵀ = 1 := by
  refine ⟨fun hP ↦ ?_, fun hPP ↦ ?_⟩
  · obtain ⟨ε, σ, hε, rfl⟩ := isSignedPermMatrix_iff_exists_diagonal_mul_permMatrix.mp hP
    have hdiag_sq : diagonal ε * diagonal ε = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        rcases hε i with h | h <;> simp [h]
      · simp [diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    have hperm : σ.permMatrix ℤ * (σ.permMatrix ℤ)ᵀ = 1 :=
      (isPermMatrix_permMatrix (R := ℤ) σ).mul_transpose
    calc (diagonal ε * σ.permMatrix ℤ) * (diagonal ε * σ.permMatrix ℤ)ᵀ
        = diagonal ε * (σ.permMatrix ℤ * (σ.permMatrix ℤ)ᵀ) * diagonal ε := by
            rw [transpose_mul, diagonal_transpose]
            simp only [mul_assoc]
      _ = 1 := by rw [hperm, mul_one, hdiag_sq]
  · have hrow_sum : ∀ i, ∑ j : n, P i j * P i j = 1 := fun i ↦ by
      simpa [Matrix.mul_apply] using congr($hPP i i)
    have hsq_nonneg : ∀ i j, 0 ≤ P i j * P i j := fun i j ↦ mul_self_nonneg (P i j)
    have hsq_le_one : ∀ i j, P i j * P i j ≤ 1 := fun i j ↦ by
      rw [← hrow_sum i]
      exact Finset.single_le_sum (fun k _ ↦ hsq_nonneg i k) (Finset.mem_univ j)
    have htri : ∀ i j, P i j = -1 ∨ P i j = 0 ∨ P i j = 1 := fun i j ↦ by
      have hle := hsq_le_one i j
      have hge : -1 ≤ P i j := by nlinarith
      have hle' : P i j ≤ 1 := by nlinarith
      omega
    have hrow : ∀ i, ∃! j, P i j ≠ 0 := fun i ↦ by
      obtain ⟨j₀, _, hj₀⟩ : ∃ j₀ ∈ Finset.univ, P i j₀ * P i j₀ ≠ 0 := by
        by_contra! hall
        have h0 : ∑ j : n, P i j * P i j = 0 := Finset.sum_eq_zero hall
        linarith [hrow_sum i]
      have hj₀_ne : P i j₀ ≠ 0 := fun h ↦ hj₀ (by simp [h])
      refine ⟨j₀, hj₀_ne, fun j hj ↦ ?_⟩
      by_contra hne
      have h1 : 1 ≤ P i j₀ * P i j₀ := by rcases htri i j₀ with h | h | h <;> simp_all
      have h2 : 1 ≤ P i j * P i j := by rcases htri i j with h | h | h <;> simp_all
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {j₀, j})
        (fun k _ _ ↦ hsq_nonneg i k)
      rw [Finset.sum_pair (Ne.symm hne)] at hsub
      linarith [hrow_sum i]
    choose f hf hf_uniq using fun i ↦ hrow i
    have hf_inj : Function.Injective f := fun i₁ i₂ hfeq ↦ by
      by_contra hne
      have horth : ∑ k : n, P i₁ k * P i₂ k = 0 := by
        simpa [Matrix.mul_apply, hne] using congr($hPP i₁ i₂)
      have hsingle : ∑ k : n, P i₁ k * P i₂ k = P i₁ (f i₁) * P i₂ (f i₁) :=
        Finset.sum_eq_single (f i₁)
          (fun k _ hk ↦ by
            have hk0 : P i₁ k = 0 := not_ne_iff.mp fun h ↦ hk (hf_uniq i₁ k h)
            simp [hk0])
          (fun h ↦ (h (Finset.mem_univ _)).elim)
      rw [hsingle] at horth
      have hf₂ : P i₂ (f i₁) ≠ 0 := hfeq ▸ hf i₂
      exact mul_ne_zero (hf i₁) hf₂ horth
    have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
    refine ⟨htri, hrow, fun j ↦ ?_⟩
    obtain ⟨i₀, rfl⟩ := hf_bij.surjective j
    exact ⟨i₀, hf i₀, fun i hi ↦ hf_inj (hf_uniq i (f i₀) hi).symm⟩

/-- An integer matrix `P` on a finite index type is a signed permutation matrix if and only if it
belongs to `Matrix.orthogonalGroup n ℤ`. -/
theorem isSignedPermMatrix_iff_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℤ} :
    P.IsSignedPermMatrix ↔ P ∈ Matrix.orthogonalGroup n ℤ :=
  isSignedPermMatrix_iff_mul_transpose_eq_one.trans (Matrix.mem_orthogonalGroup_iff n ℤ).symm

/-- Every signed permutation matrix on a finite index type belongs to `Matrix.orthogonalGroup n ℤ`.
-/
theorem IsSignedPermMatrix.mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℤ} (hP : P.IsSignedPermMatrix) : P ∈ Matrix.orthogonalGroup n ℤ :=
  isSignedPermMatrix_iff_mem_orthogonalGroup.mp hP

/-- Every signed permutation matrix `P` on a finite index type satisfies `P * Pᵀ = 1`. -/
theorem IsSignedPermMatrix.mul_transpose_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℤ} (hP : P.IsSignedPermMatrix) : P * Pᵀ = 1 :=
  isSignedPermMatrix_iff_mul_transpose_eq_one.mp hP

/-- Every signed permutation matrix `P` on a finite index type satisfies `Pᵀ * P = 1`. -/
theorem IsSignedPermMatrix.transpose_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℤ} (hP : P.IsSignedPermMatrix) : Pᵀ * P = 1 := by
  simpa using hP.transpose.mul_transpose_eq_one

/-- The product of two signed permutation matrices on a finite index type is a signed permutation
matrix. -/
theorem IsSignedPermMatrix.mul {n : Type*} [Fintype n] {P Q : Matrix n n ℤ}
    (hP : P.IsSignedPermMatrix) (hQ : Q.IsSignedPermMatrix) : (P * Q).IsSignedPermMatrix := by
  classical
  rw [isSignedPermMatrix_iff_mul_transpose_eq_one, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Q, hQ.mul_transpose_eq_one, one_mul, hP.mul_transpose_eq_one]

/-- The set of signed permutation matrices on a finite index type is finite. -/
theorem finite_setOf_isSignedPermMatrix {n : Type*} [Finite n] :
    {P : Matrix n n ℤ | P.IsSignedPermMatrix}.Finite := by
  let S : Set ℤ := {-1, 0, 1}
  have hS : S.Finite := Set.toFinite S
  have hpi : (Set.pi Set.univ fun _ : n ↦ Set.pi Set.univ fun _ : n ↦ S).Finite :=
    Set.Finite.pi fun _ ↦ Set.Finite.pi fun _ ↦ hS
  exact hpi.subset fun P hP i _ j _ ↦ by
    rcases hP.1 i j with h | h | h <;> simp [S, h]

end SignedPermMatrix

/-! ### Integer Hadamard equivalence bridges and skew-Hadamard equivalence (`IsSHEquiv`) -/

section Equivalences

private lemma diag_perm_mul_transpose_apply {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℤ) (σ₁ σ₂ : Equiv.Perm n) (ε₁ ε₂ : n → ℤ) (i j : n) :
    ((diagonal ε₁ * σ₁.permMatrix ℤ) * X * (diagonal ε₂ * σ₂.permMatrix ℤ)ᵀ) i j =
      ε₁ i * X (σ₁ i) (σ₂ j) * ε₂ j := by
  rw [transpose_mul, diagonal_transpose, transpose_permMatrix, Matrix.mul_assoc (diagonal ε₁),
    Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, ← Matrix.mul_assoc _ _ (diagonal ε₂),
    mul_diagonal, Matrix.mul_assoc, Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv]
  simp [Equiv.Perm.inv_def]

variable {n : Type*} [Fintype n]

/-- Two square integer matrices are Hadamard equivalent (`Matrix.IsHadamardEquiv`) if and only if
`Y = P * X * Q` for signed permutation matrices `P` and `Q`. -/
theorem isHadamardEquiv_int_iff_exists_signedPermMatrix {X Y : Matrix n n ℤ} :
    X.IsHadamardEquiv Y ↔
      ∃ P Q : Matrix n n ℤ, P.IsSignedPermMatrix ∧ Q.IsSignedPermMatrix ∧ Y = P * X * Q := by
  classical
  rw [isHadamardEquiv_int_iff]
  refine ⟨fun ⟨σ₁, σ₂, ε₁, ε₂, hε₁, hε₂, hX⟩ ↦ ?_, fun ⟨P, Q, hP, hQ, hY⟩ ↦ ?_⟩
  · have hε₁' : ∀ i, ε₁ (σ₁.symm i) = 1 ∨ ε₁ (σ₁.symm i) = -1 := fun i ↦ hε₁ (σ₁.symm i)
    have hε₂' : ∀ j, ε₂ (σ₂.symm j) = 1 ∨ ε₂ (σ₂.symm j) = -1 := fun j ↦ hε₂ (σ₂.symm j)
    let p₁ : Equiv.Perm n := σ₁.symm
    let p₂ : Equiv.Perm n := σ₂.symm
    refine ⟨diagonal (fun i ↦ ε₁ (p₁ i)) * p₁.permMatrix ℤ,
      (diagonal (fun j ↦ ε₂ (p₂ j)) * p₂.permMatrix ℤ)ᵀ,
      isSignedPermMatrix_iff_exists_diagonal_mul_permMatrix.mpr ⟨_, _, hε₁', rfl⟩,
      (isSignedPermMatrix_iff_exists_diagonal_mul_permMatrix.mpr ⟨_, _, hε₂', rfl⟩).transpose,
      ext fun i j ↦ ?_⟩
    rw [diag_perm_mul_transpose_apply]
    have hxy : X (p₁ i) (p₂ j) = ε₁ (p₁ i) * Y i j * ε₂ (p₂ j) := by
      simpa [p₁, p₂, Equiv.apply_symm_apply] using hX (p₁ i) (p₂ j)
    have h1 := hε₁ (p₁ i)
    have h2 := hε₂ (p₂ j)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [hxy, h1, h2]
  · obtain ⟨ε₁, σ₁, hε₁, rfl⟩ := isSignedPermMatrix_iff_exists_diagonal_mul_permMatrix.mp hP
    obtain ⟨ε₂, σ₂, hε₂, hQt⟩ :=
      isSignedPermMatrix_iff_exists_diagonal_mul_permMatrix.mp hQ.transpose
    have hQeq : Q = (diagonal ε₂ * σ₂.permMatrix ℤ)ᵀ := by rw [← hQt, transpose_transpose]
    subst hQeq
    refine ⟨σ₁.symm, σ₂.symm, fun i ↦ ε₁ (σ₁.symm i), fun j ↦ ε₂ (σ₂.symm j),
      fun i ↦ hε₁ _, fun j ↦ hε₂ _, fun i j ↦ ?_⟩
    have hy := congr($hY (σ₁.symm i) (σ₂.symm j))
    rw [diag_perm_mul_transpose_apply] at hy
    simp only [Equiv.apply_symm_apply] at hy
    have h1 := hε₁ (σ₁.symm i)
    have h2 := hε₂ (σ₂.symm j)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [hy, h1, h2]

omit [Fintype n] in
/-- `Matrix.IsHadamardEquiv` agrees with `Matrix.IsSignedPermEquiv` on square integer matrices. -/
theorem isHadamardEquiv_int_iff_isSignedPermEquiv {X Y : Matrix n n ℤ} :
    X.IsHadamardEquiv Y ↔ X.IsSignedPermEquiv Y := by
  rw [isHadamardEquiv_int_iff]
  exact ⟨fun ⟨σ₁, σ₂, ε₁, ε₂, hε₁, hε₂, hX⟩ ↦
      (isSignedPermEquiv_iff X Y).mpr ⟨σ₁, σ₂, ε₁, ε₂, hε₁, hε₂, hX⟩,
    fun hXY ↦ (isSignedPermEquiv_iff X Y).mp hXY⟩

omit [Fintype n] in
/-- `Matrix.IsHadamardEquiv` preserves `{-1, 1}`-entries (`Matrix.IsPMOneMatrix`). -/
theorem IsHadamardEquiv.isPMOneMatrix_iff {X Y : Matrix n n ℤ} (h : X.IsHadamardEquiv Y) :
    X.IsPMOneMatrix ↔ Y.IsPMOneMatrix := by
  have hmem := h.apply_mem_unitary_iff
  simp only [Unitary.mem_iff_eq_one_or_eq_neg_one] at hmem
  simpa [Matrix.isPMOneMatrix_iff] using hmem

/-- Two integer square matrices `X` and `Y` are *skew-Hadamard equivalent* (`SH`-equivalent) if
`Y = Pᵀ * X * P` for some signed permutation matrix `P`. -/
@[expose] def IsSHEquiv (X Y : Matrix n n ℤ) : Prop :=
  ∃ P : Matrix n n ℤ, P.IsSignedPermMatrix ∧ Y = Pᵀ * X * P

/-- Definitional unfolding of `Matrix.IsSHEquiv`. -/
lemma isSHEquiv_def (X Y : Matrix n n ℤ) :
    X.IsSHEquiv Y = (∃ P : Matrix n n ℤ, P.IsSignedPermMatrix ∧ Y = Pᵀ * X * P) := rfl

@[simp, grind =]
lemma isSHEquiv_iff {X Y : Matrix n n ℤ} :
    X.IsSHEquiv Y ↔ ∃ P : Matrix n n ℤ, P.IsSignedPermMatrix ∧ Y = Pᵀ * X * P := Iff.rfl

/-- Reflexivity of `Matrix.IsSHEquiv`. -/
theorem IsSHEquiv.refl (X : Matrix n n ℤ) : X.IsSHEquiv X := by
  classical
  exact ⟨1, IsSignedPermMatrix.one, by simp⟩

/-- Symmetry of `Matrix.IsSHEquiv`. -/
theorem IsSHEquiv.symm {X Y : Matrix n n ℤ} (h : X.IsSHEquiv Y) : Y.IsSHEquiv X := by
  classical
  obtain ⟨P, hP, rfl⟩ := h
  refine ⟨Pᵀ, hP.transpose, ?_⟩
  rw [transpose_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP.mul_transpose_eq_one,
    one_mul, Matrix.mul_assoc, hP.mul_transpose_eq_one, mul_one]

/-- Transitivity of `Matrix.IsSHEquiv`. -/
theorem IsSHEquiv.trans {X Y Z : Matrix n n ℤ} (hXY : X.IsSHEquiv Y) (hYZ : Y.IsSHEquiv Z) :
    X.IsSHEquiv Z := by
  obtain ⟨P₁, hP₁, rfl⟩ := hXY
  obtain ⟨P₂, hP₂, rfl⟩ := hYZ
  refine ⟨P₁ * P₂, hP₁.mul hP₂, ?_⟩
  simp only [transpose_mul, Matrix.mul_assoc]

/-- `Matrix.IsSHEquiv` is an equivalence relation on `Matrix n n ℤ`. -/
theorem equivalence_isSHEquiv : Equivalence (IsSHEquiv (n := n)) :=
  ⟨IsSHEquiv.refl, IsSHEquiv.symm, IsSHEquiv.trans⟩

/-- Skew-Hadamard equivalence implies Hadamard equivalence (`Matrix.IsHadamardEquiv`). -/
theorem IsSHEquiv.isHadamardEquiv {X Y : Matrix n n ℤ} (h : X.IsSHEquiv Y) :
    X.IsHadamardEquiv Y := by
  obtain ⟨P, hP, rfl⟩ := h
  exact isHadamardEquiv_int_iff_exists_signedPermMatrix.mpr ⟨Pᵀ, P, hP.transpose, hP, rfl⟩

/-- Coordinatewise characterization of `Matrix.IsSHEquiv` by a simultaneous row/column permutation
and `±1` scaling. -/
theorem isSHEquiv_iff_exists_perm_sign {X Y : Matrix n n ℤ} :
    X.IsSHEquiv Y ↔
      ∃ (σ : Equiv.Perm n) (ε : n → ℤ),
        (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i j, Y i j = ε i * X (σ i) (σ j) * ε j := by
  classical
  refine ⟨fun ⟨P, hP, hY⟩ ↦ ?_, fun ⟨σ, ε, hε, hY⟩ ↦ ?_⟩
  · obtain ⟨ε, σ, hε, hPt⟩ :=
      isSignedPermMatrix_iff_exists_diagonal_mul_permMatrix.mp hP.transpose
    have hPeq : P = (diagonal ε * σ.permMatrix ℤ)ᵀ := by rw [← hPt, transpose_transpose]
    exact ⟨σ, ε, hε, fun i j ↦ by
      rw [hY, hPt, hPeq, diag_perm_mul_transpose_apply]⟩
  · refine ⟨(diagonal ε * σ.permMatrix ℤ)ᵀ,
      (isSignedPermMatrix_iff_exists_diagonal_mul_permMatrix.mpr ⟨ε, σ, hε, rfl⟩).transpose,
      ext fun i j ↦ ?_⟩
    rw [transpose_transpose, hY i j, diag_perm_mul_transpose_apply]

/-- `Matrix.IsSHEquiv` is preserved under matrix transposition. -/
theorem IsSHEquiv.transpose {X Y : Matrix n n ℤ} (h : X.IsSHEquiv Y) : Xᵀ.IsSHEquiv Yᵀ := by
  obtain ⟨P, hP, rfl⟩ := h
  exact ⟨P, hP, by simp [Matrix.mul_assoc]⟩

/-- Two square integer matrices are `SH`-equivalent if and only if their transposes are
`SH`-equivalent. -/
theorem isSHEquiv_transpose_iff {X Y : Matrix n n ℤ} :
    Xᵀ.IsSHEquiv Yᵀ ↔ X.IsSHEquiv Y :=
  ⟨fun h ↦ by simpa using h.transpose, IsSHEquiv.transpose⟩

/-- `Matrix.IsSHEquiv` preserves `Matrix.IsSkewHadamard`. -/
theorem IsSHEquiv.isSkewHadamard_iff [DecidableEq n] {X Y : Matrix n n ℤ}
    (h : X.IsSHEquiv Y) : X.IsSkewHadamard ↔ Y.IsSkewHadamard := by
  suffices ∀ {A B : Matrix n n ℤ},
      A.IsSHEquiv B → A.IsSkewHadamard → B.IsSkewHadamard from
    ⟨this h, this h.symm⟩
  intro A B hAB hA
  refine ⟨hAB.isHadamardEquiv.symm.isHadamard hA.isHadamard, ?_⟩
  obtain ⟨P, hP, rfl⟩ := hAB
  calc Pᵀ * A * P + (Pᵀ * A * P)ᵀ
      = Pᵀ * (A + Aᵀ) * P := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← mul_add, ← add_mul]
    _ = (2 : ℤ) • (1 : Matrix n n ℤ) := by
          rw [hA.skew_sum, mul_smul_comm, smul_mul_assoc, mul_one, hP.transpose_mul_eq_one]

end Equivalences

/-! ### Explicit small-order skew witnesses and `H`- vs `SH`-equivalence separation -/

section Witnesses

/-- The order-`1` skew-Hadamard matrix `[1]`. -/
@[expose] def skewHadamardOne : Matrix (Fin 1) (Fin 1) ℤ :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `Matrix.skewHadamardOne`. -/
lemma skewHadamardOne_def : skewHadamardOne = Matrix.of fun _ _ ↦ (1 : ℤ) := rfl

@[simp, grind =]
lemma skewHadamardOne_apply (i j : Fin 1) : skewHadamardOne i j = 1 := rfl

/-- The order-`2` skew-Hadamard matrix with rows `(1, 1)` and `(-1, 1)`. -/
@[expose] def skewHadamardTwo : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then -1 else 1

/-- Definitional unfolding of `Matrix.skewHadamardTwo`. -/
lemma skewHadamardTwo_def :
    skewHadamardTwo = Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then (-1 : ℤ) else 1 := rfl

@[simp, grind =]
lemma skewHadamardTwo_apply (i j : Fin 2) :
    skewHadamardTwo i j = if i = 1 ∧ j = 0 then -1 else 1 := rfl

/-- `Matrix.skewHadamardOne` is a skew-Hadamard matrix of order `1`. -/
theorem isSkewHadamard_skewHadamardOne : skewHadamardOne.IsSkewHadamard := by
  refine ⟨⟨fun i j ↦ Unitary.mem_iff_eq_one_or_eq_neg_one.mpr (Or.inl rfl), ?_, ?_⟩, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> decide

/-- `Matrix.skewHadamardTwo` is a skew-Hadamard matrix of order `2`. -/
theorem isSkewHadamard_skewHadamardTwo : skewHadamardTwo.IsSkewHadamard := by
  refine ⟨⟨fun i j ↦ Unitary.mem_iff_eq_one_or_eq_neg_one.mpr
    (by fin_cases i <;> fin_cases j <;> decide), ?_, ?_⟩, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> decide

/-- `Matrix.sylvesterTwoInt` is not a skew-Hadamard matrix. -/
theorem not_isSkewHadamard_sylvesterTwoInt : ¬ sylvesterTwoInt.IsSkewHadamard := fun h ↦ by
  have h11 := h.diag_eq_one 1
  simp at h11

/-- `Matrix.sylvesterTwoInt` is Hadamard-equivalent to `Matrix.skewHadamardTwo`. -/
theorem isHadamardEquiv_sylvesterTwoInt_skewHadamardTwo :
    sylvesterTwoInt.IsHadamardEquiv skewHadamardTwo :=
  isHadamardEquiv_ite_one_zero_sylvesterTwoInt.symm

/-- `Matrix.sylvesterTwoInt` is not skew-Hadamard-equivalent to `Matrix.skewHadamardTwo`. -/
theorem not_isSHEquiv_sylvesterTwoInt_skewHadamardTwo :
    ¬ sylvesterTwoInt.IsSHEquiv skewHadamardTwo :=
  fun h ↦ not_isSkewHadamard_sylvesterTwoInt
    (h.isSkewHadamard_iff.mpr isSkewHadamard_skewHadamardTwo)

end Witnesses

end Matrix
