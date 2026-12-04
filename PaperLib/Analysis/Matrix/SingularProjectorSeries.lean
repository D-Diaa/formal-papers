module

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.JordanWielandtSpectrum
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.SpectralProjectorSeries

/-!
# Perturbation Series for Rectangular Singular Subspace Projectors

Xia's (2021, *Electronic Journal of Statistics* 15(1), 3798–3851, Theorem 1) resolvent perturbation
series and quantitative remainder bounds for left singular subspace projectors of rectangular real
matrices inside `namespace Matrix`, derived from `Matrix.SpectralProjectorSeries` via the
Hermitian Jordan–Wielandt block dilation `Matrix.blockDilation`:
1. `Matrix.blockDilationPow` and `Matrix.jordanWielandtBasis`: Jordan–Wielandt negative-power block
   sequence and orthonormal `2r`-column eigenbasis connecting `blockDilation M₀` to
   `Matrix.spectralProjectorPow`.
2. `Matrix.leftSingularSeriesTerm`: upper-left `m × m` block of the Jordan–Wielandt perturbation
   series `spectralSeriesTerm (blockDilationPow U₀ V₀ s₀) (blockDilation E) k`, with symmetry,
   scalar homogeneity, recursive composition formula, and explicit algebraic expansions at orders
   `k = 0, 1, 2, 3, 4`.
3. `Matrix.spectralNorm_leftSingularSeriesTerm_le` and
   `Matrix.spectralNorm_leftSingularProjector_sub_sum_le`: sharp degree-`k` norm bound
   `(2 * spectralNorm E / Δ) ^ k` and `K₀`-th remainder bound
   `2 * (2 * spectralNorm E / Δ) ^ (K₀ + 1)` for any top-`r` left singular basis
   `IsTopLeftSingularBasis (M₀ + E) r Uhat` (plus singular-vector and `CompactSVD` forms and
   `K₀ = 1, 2` specializations).
4. Concrete `2 × 1` and `2 × 2` rectangular non-vacuity and small-perturbation sharpness witnesses.
-/

public section
namespace Matrix
open scoped BigOperators InnerProductSpace Matrix

/-! ### Section 1: Jordan–Wielandt Negative-Power Blocks and Eigenbasis -/

section BlockDilationPow
variable {m n κ : Type*}

private lemma fromBlocks_sub_eq {α : Type*} [AddGroup α] (A₁ A₂ : Matrix m m α)
    (B₁ B₂ : Matrix m n α) (C₁ C₂ : Matrix n m α) (D₁ D₂ : Matrix n n α) :
    fromBlocks A₁ B₁ C₁ D₁ - fromBlocks A₂ B₂ C₂ D₂ =
      fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext (i | i) (j | j) <;> simp

/-- Negative-power block sequence on `(m ⊕ n) × (m ⊕ n)` associated with rectangular factors
`U₀ : Matrix m κ ℝ`, `V₀ : Matrix n κ ℝ` and singular values `s₀ : κ → ℝ`:
at `s = 0` it is the orthogonal complement block diagonal `diag(I - U₀ U₀ᵀ, I - V₀ V₀ᵀ)`, at even
positive `s + 1` it is `diag(U₀ diag(s₀⁻¹^(s+1)) U₀ᵀ, V₀ diag(s₀⁻¹^(s+1)) V₀ᵀ)`, and at odd `s + 1`
it is `blockDilation (U₀ * diag(s₀⁻¹^(s+1)) * V₀ᵀ)`. -/
noncomputable def blockDilationPow [DecidableEq m] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (U₀ : Matrix m κ ℝ) (V₀ : Matrix n κ ℝ) (s₀ : κ → ℝ) : ℕ → Matrix (m ⊕ n) (m ⊕ n) ℝ
  | 0 => fromBlocks (1 - U₀ * U₀ᵀ) 0 0 (1 - V₀ * V₀ᵀ)
  | s + 1 =>
      if Even (s + 1) then
        fromBlocks (U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ (s + 1)) * U₀ᵀ) 0 0
          (V₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ (s + 1)) * V₀ᵀ)
      else
        blockDilation (U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ (s + 1)) * V₀ᵀ)

/-- Definitional expansion of `Matrix.blockDilationPow`. -/
theorem blockDilationPow_def [DecidableEq m] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (U₀ : Matrix m κ ℝ) (V₀ : Matrix n κ ℝ) (s₀ : κ → ℝ) (s : ℕ) :
    blockDilationPow U₀ V₀ s₀ s = match s with
      | 0 => fromBlocks (1 - U₀ * U₀ᵀ) 0 0 (1 - V₀ * V₀ᵀ)
      | k + 1 =>
          if Even (k + 1) then
            fromBlocks (U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ (k + 1)) * U₀ᵀ) 0 0
              (V₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ (k + 1)) * V₀ᵀ)
          else
            blockDilation (U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ (k + 1)) * V₀ᵀ) := by rfl

@[simp, grind =]
theorem blockDilationPow_zero [DecidableEq m] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (U₀ : Matrix m κ ℝ) (V₀ : Matrix n κ ℝ) (s₀ : κ → ℝ) :
    blockDilationPow U₀ V₀ s₀ 0 = fromBlocks (1 - U₀ * U₀ᵀ) 0 0 (1 - V₀ * V₀ᵀ) := by rfl

private lemma blockDilationPow_succ [DecidableEq m] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (U₀ : Matrix m κ ℝ) (V₀ : Matrix n κ ℝ) (s₀ : κ → ℝ) (k : ℕ) :
    blockDilationPow U₀ V₀ s₀ (k + 1) =
      if Even (k + 1) then
        fromBlocks (U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ (k + 1)) * U₀ᵀ) 0 0
          (V₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ (k + 1)) * V₀ᵀ)
      else
        blockDilation (U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ (k + 1)) * V₀ᵀ) := rfl

/-- Even positive index formula for `Matrix.blockDilationPow`. -/
theorem blockDilationPow_two_mul_add_two [DecidableEq m] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (U₀ : Matrix m κ ℝ) (V₀ : Matrix n κ ℝ) (s₀ : κ → ℝ) (p : ℕ) :
    blockDilationPow U₀ V₀ s₀ (2 * p + 2) =
      fromBlocks (U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ (2 * p + 2)) * U₀ᵀ) 0 0
        (V₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ (2 * p + 2)) * V₀ᵀ) := by
  have he : Even (2 * p + 2) := ⟨p + 1, by ring⟩
  change blockDilationPow U₀ V₀ s₀ ((2 * p + 1) + 1) = _
  rw [blockDilationPow_succ]
  simp [show (2 * p + 1) + 1 = 2 * p + 2 by ring, he]

/-- Odd index formula for `Matrix.blockDilationPow`. -/
theorem blockDilationPow_two_mul_add_one [DecidableEq m] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (U₀ : Matrix m κ ℝ) (V₀ : Matrix n κ ℝ) (s₀ : κ → ℝ) (p : ℕ) :
    blockDilationPow U₀ V₀ s₀ (2 * p + 1) =
      blockDilation (U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ (2 * p + 1)) * V₀ᵀ) := by
  have ho : ¬ Even (2 * p + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨p, rfl⟩
  rw [blockDilationPow_succ]
  simp [ho]

@[simp]
theorem transpose_blockDilationPow [DecidableEq m] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (U₀ : Matrix m κ ℝ) (V₀ : Matrix n κ ℝ) (s₀ : κ → ℝ) (s : ℕ) :
    (blockDilationPow U₀ V₀ s₀ s)ᵀ = blockDilationPow U₀ V₀ s₀ s := by
  cases s with
  | zero => simp [fromBlocks_transpose, transpose_sub, transpose_mul]
  | succ k =>
    rw [blockDilationPow_succ]
    split_ifs
    · simp [fromBlocks_transpose, transpose_mul, Matrix.mul_assoc]
    · simp [blockDilation_def, fromBlocks_transpose, conjTranspose_eq_transpose_of_trivial]

/-- Every `blockDilationPow U₀ V₀ s₀ s` is Hermitian. -/
theorem isHermitian_blockDilationPow [DecidableEq m] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (U₀ : Matrix m κ ℝ) (V₀ : Matrix n κ ℝ) (s₀ : κ → ℝ) (s : ℕ) :
    (blockDilationPow U₀ V₀ s₀ s).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_blockDilationPow]

/-- Normalized Jordan–Wielandt eigenvector matrix
`W₀ = 2⁻¹/² • [[U₀, U₀], [V₀, -V₀]] : Matrix (m ⊕ n) (κ ⊕ κ) ℝ`. -/
noncomputable def jordanWielandtBasis (U₀ : Matrix m κ ℝ) (V₀ : Matrix n κ ℝ) :
    Matrix (m ⊕ n) (κ ⊕ κ) ℝ :=
  (Real.sqrt 2)⁻¹ • fromBlocks U₀ U₀ V₀ (-V₀)

/-- Definitional expansion of `Matrix.jordanWielandtBasis`. -/
theorem jordanWielandtBasis_def (U₀ : Matrix m κ ℝ) (V₀ : Matrix n κ ℝ) :
    jordanWielandtBasis U₀ V₀ = (Real.sqrt 2)⁻¹ • fromBlocks U₀ U₀ V₀ (-V₀) := by rfl

private lemma inv_sqrt_two_sq : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]

/-- If `U₀` and `V₀` have orthonormal columns, then `jordanWielandtBasis U₀ V₀` has orthonormal
columns. -/
theorem jordanWielandtBasis_transpose_mul_self [Fintype m] [Fintype n] [DecidableEq κ]
    {U₀ : Matrix m κ ℝ} {V₀ : Matrix n κ ℝ} (hU₀ : U₀ᵀ * U₀ = 1) (hV₀ : V₀ᵀ * V₀ = 1) :
    (jordanWielandtBasis U₀ V₀)ᵀ * jordanWielandtBasis U₀ V₀ = 1 := by
  rw [jordanWielandtBasis_def, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_sqrt_two_sq, fromBlocks_transpose, fromBlocks_multiply]
  simp only [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hU₀, hV₀, add_neg_cancel]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply] <;> split_ifs <;> norm_num

/-- Outer-product projector of `jordanWielandtBasis U₀ V₀` equals `diag(U₀ U₀ᵀ, V₀ V₀ᵀ)`. -/
theorem jordanWielandtBasis_mul_transpose_self [Fintype κ]
    (U₀ : Matrix m κ ℝ) (V₀ : Matrix n κ ℝ) :
    jordanWielandtBasis U₀ V₀ * (jordanWielandtBasis U₀ V₀)ᵀ =
      fromBlocks (U₀ * U₀ᵀ) 0 0 (V₀ * V₀ᵀ) := by
  rw [jordanWielandtBasis_def, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_sqrt_two_sq, fromBlocks_transpose, fromBlocks_multiply]
  simp only [transpose_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg, add_neg_cancel]
  ext (i | i) (j | j) <;> simp <;> ring

private lemma jordanWielandtBasis_weighted_prod [Fintype κ] [DecidableEq κ]
    (U₀ : Matrix m κ ℝ) (V₀ : Matrix n κ ℝ) (d₁ d₂ : κ → ℝ) :
    jordanWielandtBasis U₀ V₀ * Matrix.diagonal (Sum.elim d₁ d₂) * (jordanWielandtBasis U₀ V₀)ᵀ =
      (2 : ℝ)⁻¹ • fromBlocks (U₀ * Matrix.diagonal (d₁ + d₂) * U₀ᵀ)
        (U₀ * Matrix.diagonal (d₁ - d₂) * V₀ᵀ)
        (V₀ * Matrix.diagonal (d₁ - d₂) * U₀ᵀ)
        (V₀ * Matrix.diagonal (d₁ + d₂) * V₀ᵀ) := by
  have hdiag : Matrix.diagonal (Sum.elim d₁ d₂) =
      fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂) := by
    ext (i | i) (j | j) <;> simp [Matrix.diagonal_apply]
  have hd_add : Matrix.diagonal d₁ + Matrix.diagonal d₂ = Matrix.diagonal (d₁ + d₂) := by
    ext i j; by_cases h : i = j <;> simp [h]
  have hd_sub : Matrix.diagonal d₁ - Matrix.diagonal d₂ = Matrix.diagonal (d₁ - d₂) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [jordanWielandtBasis_def, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, inv_sqrt_two_sq, hdiag, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  congr 1
  simp only [Matrix.mul_zero, add_zero, zero_add, transpose_neg, Matrix.mul_neg,
    Matrix.neg_mul, zero_sub, sub_neg_eq_add, ← sub_eq_add_neg, ← Matrix.add_mul,
    ← Matrix.mul_add, ← Matrix.sub_mul, ← Matrix.mul_sub, hd_add, hd_sub]

/-- Spectral synthesis of `blockDilation (U₀ * diagonal s₀ * V₀ᵀ)` in the Jordan–Wielandt basis. -/
theorem jordanWielandtBasis_mul_diagonal_mul_transpose [Fintype κ] [DecidableEq κ]
    (U₀ : Matrix m κ ℝ) (V₀ : Matrix n κ ℝ) (s₀ : κ → ℝ) :
    jordanWielandtBasis U₀ V₀ * Matrix.diagonal (Sum.elim s₀ (-s₀)) *
        (jordanWielandtBasis U₀ V₀)ᵀ =
      blockDilation (U₀ * Matrix.diagonal s₀ * V₀ᵀ) := by
  have hd0 : Matrix.diagonal (0 : κ → ℝ) = 0 := by ext i j; simp [Matrix.diagonal_apply]
  rw [jordanWielandtBasis_weighted_prod, show s₀ + -s₀ = 0 by abel,
    show s₀ - -s₀ = (2 : ℝ) • s₀ by ext i; simp [sub_neg_eq_add, two_mul], hd0,
    Matrix.mul_zero, Matrix.zero_mul,
    show Matrix.diagonal ((2 : ℝ) • s₀) = (2 : ℝ) • Matrix.diagonal s₀ by
      ext i j; by_cases h : i = j <;> simp [h],
    Matrix.mul_smul, Matrix.smul_mul, blockDilation_def, conjTranspose_eq_transpose_of_trivial]
  ext (i | i) (j | j) <;> simp [transpose_mul, Matrix.mul_assoc]

/-- Eigenvector action of `blockDilation M` on `jordanWielandtBasis U V` for any singular pair
`M * V = U * diagonal s` and `Mᵀ * U = V * diagonal s`. -/
theorem blockDilation_mul_jordanWielandtBasis [Fintype m] [Fintype n] [Fintype κ] [DecidableEq κ]
    {M : Matrix m n ℝ} {U : Matrix m κ ℝ} {V : Matrix n κ ℝ} {s : κ → ℝ}
    (hMV : M * V = U * Matrix.diagonal s) (hMtU : Mᵀ * U = V * Matrix.diagonal s) :
    blockDilation M * jordanWielandtBasis U V =
      jordanWielandtBasis U V * Matrix.diagonal (Sum.elim s (-s)) := by
  have hdiag : Matrix.diagonal (Sum.elim s (-s)) =
      fromBlocks (Matrix.diagonal s) 0 0 (Matrix.diagonal (-s)) := by
    ext (i | i) (j | j) <;> simp [Matrix.diagonal_apply]
  have hdneg : Matrix.diagonal (-s) = -Matrix.diagonal s := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [jordanWielandtBasis_def, Matrix.mul_smul, Matrix.smul_mul, blockDilation_def,
    conjTranspose_eq_transpose_of_trivial, hdiag, fromBlocks_multiply, fromBlocks_multiply]
  congr 1
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_neg,
    Matrix.neg_mul, neg_zero, neg_neg, hdneg, hMV, hMtU]

/-- Exact identification between `spectralProjectorPow` of the Jordan–Wielandt basis and
`blockDilationPow`. -/
theorem spectralProjectorPow_jordanWielandtBasis [DecidableEq m] [DecidableEq n]
    [Fintype κ] [DecidableEq κ] (U₀ : Matrix m κ ℝ) (V₀ : Matrix n κ ℝ)
    (s₀ : κ → ℝ) (s : ℕ) :
    spectralProjectorPow (jordanWielandtBasis U₀ V₀) (Sum.elim s₀ (-s₀)) s =
      blockDilationPow U₀ V₀ s₀ s := by
  cases s with
  | zero =>
    rw [spectralProjectorPow_zero, jordanWielandtBasis_mul_transpose_self, blockDilationPow_zero,
      ← fromBlocks_one, fromBlocks_sub_eq]
    simp only [sub_zero]
  | succ k =>
    rw [spectralProjectorPow_succ, blockDilationPow_succ]
    have hsum_elim : (fun j : κ ⊕ κ ↦ (Sum.elim s₀ (-s₀) j)⁻¹ ^ (k + 1)) =
        Sum.elim (fun i ↦ (s₀ i)⁻¹ ^ (k + 1)) (fun i ↦ (-(s₀ i))⁻¹ ^ (k + 1)) := by
      funext j; cases j <;> rfl
    have hd0 : Matrix.diagonal (0 : κ → ℝ) = 0 := by ext i j; simp [Matrix.diagonal_apply]
    rw [hsum_elim, jordanWielandtBasis_weighted_prod]
    split_ifs with he
    · obtain ⟨p, hp⟩ := he
      have hneg : (fun i : κ ↦ (-(s₀ i))⁻¹ ^ (k + 1)) = fun i ↦ (s₀ i)⁻¹ ^ (k + 1) := by
        funext i; rw [inv_neg, hp, ← two_mul, Even.neg_pow ⟨p, two_mul p⟩]
      rw [hneg, show (fun i ↦ (s₀ i)⁻¹ ^ (k + 1)) + (fun i ↦ (s₀ i)⁻¹ ^ (k + 1)) =
            (2 : ℝ) • (fun i ↦ (s₀ i)⁻¹ ^ (k + 1)) by ext i; simp [two_mul],
        sub_self, hd0, Matrix.mul_zero, Matrix.zero_mul,
        show Matrix.diagonal ((2 : ℝ) • (fun i ↦ (s₀ i)⁻¹ ^ (k + 1))) =
            (2 : ℝ) • Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ (k + 1)) by
          ext i j; by_cases h : i = j <;> simp [h],
        Matrix.mul_smul, Matrix.smul_mul]
      ext (i | i) (j | j) <;> simp
    · obtain ⟨p, hp⟩ := Nat.not_even_iff_odd.mp he
      have hneg : (fun i : κ ↦ (-(s₀ i))⁻¹ ^ (k + 1)) = -fun i ↦ (s₀ i)⁻¹ ^ (k + 1) := by
        funext i; rw [inv_neg, hp, Odd.neg_pow ⟨p, rfl⟩]; rfl
      rw [hneg, add_neg_cancel, hd0, Matrix.mul_zero, Matrix.zero_mul,
        show ((fun i ↦ (s₀ i)⁻¹ ^ (k + 1)) - -(fun i ↦ (s₀ i)⁻¹ ^ (k + 1))) =
            (2 : ℝ) • (fun i ↦ (s₀ i)⁻¹ ^ (k + 1)) by ext i; simp [sub_neg_eq_add, two_mul],
        show Matrix.diagonal ((2 : ℝ) • (fun i ↦ (s₀ i)⁻¹ ^ (k + 1))) =
            (2 : ℝ) • Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ (k + 1)) by
          ext i j; by_cases h : i = j <;> simp [h],
        Matrix.mul_smul, Matrix.smul_mul, blockDilation_def,
        conjTranspose_eq_transpose_of_trivial]
      ext (i | i) (j | j) <;> simp [transpose_mul, Matrix.mul_assoc]

end BlockDilationPow

/-! ### Section 2: Rectangular Left Singular Perturbation Series Terms -/

section LeftSingularSeriesTerm

section RecursiveSeriesHelper
variable {ι : Type*} [Fintype ι]

private def seriesRec (P_neg : ℕ → Matrix ι ι ℝ) (E : Matrix ι ι ℝ) : ℕ → ℕ → Matrix ι ι ℝ
  | 0, 0 => -P_neg 0
  | 0, r + 1 => P_neg (r + 1)
  | m + 1, s =>
      seriesRec P_neg E m s * E * P_neg 0 -
        ∑ r ∈ Finset.Icc 1 s, seriesRec P_neg E m (s - r) * E * P_neg r

private lemma spectralSeriesTerm_eq_seriesRec_aux (P_neg : ℕ → Matrix ι ι ℝ) (E : Matrix ι ι ℝ)
    {k : ℕ} : ∀ (m s : ℕ), s ≤ k →
      (∑ α ∈ Finset.univ.filter (fun α : Fin (m + 1) → Fin (k + 1) ↦ ∑ j, (α j : ℕ) = s),
        (-1 : ℝ) ^ ((Finset.univ.filter fun j ↦ (α j : ℕ) ≠ 0).card + 1) •
          Fin.foldl m (fun acc j ↦ acc * E * P_neg (α j.succ)) (P_neg (α 0))) =
      seriesRec P_neg E m s
  | 0, 0, _ => by
    rw [seriesRec, Finset.sum_eq_single (fun _ : Fin 1 ↦ (0 : Fin (k + 1)))]
    · simp
    · intro α hmem hne; exfalso; apply hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have h0 : (α 0 : ℕ) = 0 := by simpa [Fin.sum_univ_one] using hmem
      funext j; fin_cases j; exact Fin.ext h0
    · intro hnot; exfalso; exact hnot (by simp)
  | 0, r + 1, hs => by
    let α₀ : Fin 1 → Fin (k + 1) := fun _ ↦ ⟨r + 1, Nat.lt_succ_of_le hs⟩
    rw [seriesRec, Finset.sum_eq_single α₀]
    · have hcard : (Finset.univ.filter fun j : Fin 1 ↦ (α₀ j : ℕ) ≠ 0).card = 1 := rfl
      rw [hcard]; simp [α₀]
    · intro α hmem hne; exfalso; apply hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have h0 : (α 0 : ℕ) = r + 1 := by simpa [Fin.sum_univ_one] using hmem
      funext j; fin_cases j; exact Fin.ext h0
    · intro hnot; exfalso; exact hnot (by simp [α₀])
  | m + 1, s, hs => by
    let snocFn (β : Fin (m + 1) → Fin (k + 1)) (x : Fin (k + 1)) : Fin (m + 2) → Fin (k + 1) :=
      @Fin.snoc (m + 1) (fun _ ↦ Fin (k + 1)) β x
    let e : (Fin (m + 2) → Fin (k + 1)) ≃ (Fin (m + 1) → Fin (k + 1)) × Fin (k + 1) :=
      { toFun := fun α ↦ (Fin.init α, α (Fin.last (m + 1)))
        invFun := fun p ↦ snocFn p.1 p.2
        left_inv := fun α ↦ Fin.snoc_init_self α
        right_inv := fun ⟨β, x⟩ ↦ Prod.ext
          (@Fin.init_snoc (m + 1) (fun _ ↦ Fin (k + 1)) x β)
          (@Fin.snoc_last (m + 1) (fun _ ↦ Fin (k + 1)) x β) }
    rw [Finset.sum_filter, Fintype.sum_equiv e _
      (fun p ↦ if (∑ j : Fin (m + 2), (snocFn p.1 p.2 j : ℕ)) = s then
        (-1 : ℝ) ^
          ((Finset.univ.filter fun j : Fin (m + 2) ↦ (snocFn p.1 p.2 j : ℕ) ≠ 0).card + 1) •
          Fin.foldl (m + 1) (fun acc j ↦ acc * E * P_neg (snocFn p.1 p.2 j.succ : ℕ))
            (P_neg (snocFn p.1 p.2 0 : ℕ)) else 0)
      (fun α ↦ by
        have hsnoc : snocFn (e α).1 (e α).2 = α := Fin.snoc_init_self α
        simp_rw [hsnoc]), Fintype.sum_prod_type_right]
    have hfold : ∀ (β : Fin (m + 1) → Fin (k + 1)) (last : Fin (k + 1)),
        Fin.foldl (m + 1) (fun acc j ↦ acc * E * P_neg (snocFn β last j.succ : ℕ))
          (P_neg (snocFn β last 0 : ℕ)) =
        Fin.foldl m (fun acc j ↦ acc * E * P_neg (β j.succ : ℕ)) (P_neg (β 0 : ℕ)) * E *
          P_neg (last : ℕ) := by
      intro β last
      rw [Fin.foldl_succ_last]
      have h0 : snocFn β last 0 = β 0 := by
        change @Fin.snoc (m + 1) (fun _ ↦ Fin (k + 1)) β last (0 : Fin (m + 1)).castSucc = β 0
        exact @Fin.snoc_castSucc (m + 1) (fun _ ↦ Fin (k + 1)) last β 0
      have hlast : snocFn β last (Fin.last (m + 1)) = last :=
        @Fin.snoc_last (m + 1) (fun _ ↦ Fin (k + 1)) last β
      have hstep : ∀ j : Fin m, snocFn β last j.castSucc.succ = β j.succ := fun j ↦ by
        change @Fin.snoc (m + 1) (fun _ ↦ Fin (k + 1)) β last j.succ.castSucc = β j.succ
        exact @Fin.snoc_castSucc (m + 1) (fun _ ↦ Fin (k + 1)) last β j.succ
      simp_rw [h0, hstep, Fin.succ_last, hlast]
    have hsum_snoc : ∀ (β : Fin (m + 1) → Fin (k + 1)) (last : Fin (k + 1)),
        (∑ j : Fin (m + 2), (snocFn β last j : ℕ)) = (∑ j : Fin (m + 1), (β j : ℕ)) + last := by
      intro β last; rw [Fin.sum_univ_castSucc]
      simp [snocFn, Fin.snoc_castSucc, Fin.snoc_last]
    have hcard_snoc : ∀ (β : Fin (m + 1) → Fin (k + 1)) (last : Fin (k + 1)),
        (Finset.univ.filter fun j : Fin (m + 2) ↦ (snocFn β last j : ℕ) ≠ 0).card =
          (Finset.univ.filter fun j : Fin (m + 1) ↦ (β j : ℕ) ≠ 0).card +
            if (last : ℕ) = 0 then 0 else 1 := by
      intro β last
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_castSucc]
      simp only [snocFn, Fin.snoc_castSucc, Fin.snoc_last, ← Finset.sum_filter,
        ← Finset.card_eq_sum_ones]
      by_cases h0 : (last : ℕ) = 0 <;> simp [h0]
    simp_rw [hsum_snoc, hcard_snoc, hfold]
    let emb : {r // r ∈ Finset.Icc 1 s} ↪ Fin (k + 1) :=
      ⟨fun r ↦ ⟨r.1, Nat.lt_succ_of_le ((Finset.mem_Icc.mp r.2).2.trans hs)⟩,
        fun a b h ↦ Subtype.ext (Fin.mk.inj_iff.mp h)⟩
    have hsplit : (Finset.univ : Finset (Fin (k + 1))) =
        insert 0 ((Finset.Icc 1 s).attach.map emb) ∪
          Finset.univ.filter (fun last : Fin (k + 1) ↦ s < (last : ℕ)) := by
      ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_map,
        Finset.mem_attach, true_and, Finset.mem_filter, true_iff, emb]
      rcases eq_or_ne (x : ℕ) 0 with hx0 | hx0
      · left; left; exact Fin.ext hx0
      · rcases le_or_gt (x : ℕ) s with hxs | hxs
        · left; right; exact ⟨⟨x, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hx0, hxs⟩⟩, Fin.ext rfl⟩
        · right; exact hxs
    have hdisj1 : Disjoint (insert (0 : Fin (k + 1)) ((Finset.Icc 1 s).attach.map emb))
        (Finset.univ.filter (fun last : Fin (k + 1) ↦ s < (last : ℕ))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_attach, true_and, emb] at hx1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx2
      rcases hx1 with rfl | ⟨⟨r, hr⟩, rfl⟩
      · exact (Nat.not_lt_zero s) hx2
      · exact (Finset.mem_Icc.mp hr).2.not_gt hx2
    have hnotmem0 : (0 : Fin (k + 1)) ∉ (Finset.Icc 1 s).attach.map emb := by
      simp only [Finset.mem_map, Finset.mem_attach, true_and, not_exists, emb]
      rintro ⟨r, hr⟩ h0
      have hr1 := (Finset.mem_Icc.mp hr).1
      have hr0 : r = 0 := Fin.mk.inj_iff.mp h0
      omega
    conv_lhs => arg 1; rw [hsplit]
    rw [Finset.sum_union hdisj1,
      show (∑ x ∈ Finset.univ.filter (fun last : Fin (k + 1) ↦ s < (last : ℕ)),
          ∑ β : Fin (m + 1) → Fin (k + 1),
            if (∑ j, (β j : ℕ)) + (x : ℕ) = s then
              (-1 : ℝ) ^ ((Finset.univ.filter fun j ↦ (β j : ℕ) ≠ 0).card +
                (if (x : ℕ) = 0 then 0 else 1) + 1) •
                (Fin.foldl m (fun acc j ↦ acc * E * P_neg (β j.succ)) (P_neg (β 0)) * E *
                  P_neg (x : ℕ))
            else 0) = 0 from
        Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun β _ ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hne : (∑ j, (β j : ℕ)) + (x : ℕ) ≠ s := by omega
          simp [hne],
      add_zero, Finset.sum_insert hnotmem0]
    have hterm0 : (∑ β : Fin (m + 1) → Fin (k + 1),
        if (∑ j, (β j : ℕ)) + ((0 : Fin (k + 1)) : ℕ) = s then
          (-1 : ℝ) ^ ((Finset.univ.filter fun j ↦ (β j : ℕ) ≠ 0).card +
            (if ((0 : Fin (k + 1)) : ℕ) = 0 then 0 else 1) + 1) •
            (Fin.foldl m (fun acc j ↦ acc * E * P_neg (β j.succ)) (P_neg (β 0)) * E *
              P_neg ((0 : Fin (k + 1)) : ℕ))
        else 0) = seriesRec P_neg E m s * E * P_neg 0 := by
      simp only [Fin.val_zero, add_zero, ↓reduceIte]
      rw [← spectralSeriesTerm_eq_seriesRec_aux P_neg E (k := k) m s hs, Finset.sum_filter,
        Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      split_ifs <;> simp [Matrix.smul_mul]
    have hterm_pos : (∑ x ∈ (Finset.Icc 1 s).attach.map emb,
        ∑ β : Fin (m + 1) → Fin (k + 1),
          if (∑ j, (β j : ℕ)) + (x : ℕ) = s then
            (-1 : ℝ) ^ ((Finset.univ.filter fun j ↦ (β j : ℕ) ≠ 0).card +
              (if (x : ℕ) = 0 then 0 else 1) + 1) •
              (Fin.foldl m (fun acc j ↦ acc * E * P_neg (β j.succ)) (P_neg (β 0)) * E *
                P_neg (x : ℕ))
          else 0) = -∑ r ∈ Finset.Icc 1 s, seriesRec P_neg E m (s - r) * E * P_neg r := by
      rw [Finset.sum_map, ← Finset.sum_neg_distrib, ← Finset.sum_attach (Finset.Icc 1 s)]
      refine Finset.sum_congr rfl fun ⟨r, hr⟩ _ ↦ ?_
      obtain ⟨hr1, _⟩ := Finset.mem_Icc.mp hr
      have hr_ne : r ≠ 0 := by omega
      have hx_val : ((emb ⟨r, hr⟩ : Fin (k + 1)) : ℕ) = r := rfl
      simp_rw [hx_val, show (if r = 0 then 0 else 1) = 1 by simp [hr_ne]]
      rw [← spectralSeriesTerm_eq_seriesRec_aux P_neg E (k := k) m (s - r)
          ((Nat.sub_le s r).trans hs),
        Finset.sum_filter, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      have heq : ((∑ j, (β j : ℕ)) + r = s) ↔ (∑ j, (β j : ℕ)) = s - r := by omega
      simp only [heq]
      split_ifs
      · rw [show (-1 : ℝ) ^ ((Finset.univ.filter fun j ↦ (β j : ℕ) ≠ 0).card + 1 + 1) =
            -((-1 : ℝ) ^ ((Finset.univ.filter fun j ↦ (β j : ℕ) ≠ 0).card + 1)) by
          rw [pow_succ, mul_neg_one], neg_smul, Matrix.smul_mul, Matrix.smul_mul]
      · simp
    rw [hterm0, hterm_pos, seriesRec, sub_eq_add_neg]

private lemma spectralSeriesTerm_eq_seriesRec (P_neg : ℕ → Matrix ι ι ℝ) (E : Matrix ι ι ℝ)
    (k : ℕ) : spectralSeriesTerm P_neg E k = seriesRec P_neg E k k := by
  rw [spectralSeriesTerm_def]
  exact spectralSeriesTerm_eq_seriesRec_aux P_neg E k k le_rfl

end RecursiveSeriesHelper

section RectangularTerms
variable {m n κ : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype κ] [DecidableEq κ]

/-- Homogeneous degree-`k` Xia perturbation series term for the left singular projector of
`M₀ = U₀ * diagonal s₀ * V₀ᵀ` under rectangular perturbation `E : Matrix m n ℝ`, defined as the
upper-left `m × m` block of the Jordan–Wielandt spectral series term. -/
noncomputable def leftSingularSeriesTerm (U₀ : Matrix m κ ℝ) (V₀ : Matrix n κ ℝ) (s₀ : κ → ℝ)
    (E : Matrix m n ℝ) (k : ℕ) : Matrix m m ℝ :=
  (spectralSeriesTerm (blockDilationPow U₀ V₀ s₀) (blockDilation E) k).toBlocks₁₁

/-- Definitional expansion of `Matrix.leftSingularSeriesTerm`. -/
theorem leftSingularSeriesTerm_def (U₀ : Matrix m κ ℝ) (V₀ : Matrix n κ ℝ) (s₀ : κ → ℝ)
    (E : Matrix m n ℝ) (k : ℕ) :
    leftSingularSeriesTerm U₀ V₀ s₀ E k =
      (spectralSeriesTerm (blockDilationPow U₀ V₀ s₀) (blockDilation E) k).toBlocks₁₁ := by rfl

@[simp]
theorem leftSingularSeriesTerm_zero (U₀ : Matrix m κ ℝ) (V₀ : Matrix n κ ℝ) (s₀ : κ → ℝ)
    (E : Matrix m n ℝ) :
    leftSingularSeriesTerm U₀ V₀ s₀ E 0 = -(1 - U₀ * U₀ᵀ) := by
  rw [leftSingularSeriesTerm_def, spectralSeriesTerm_zero, blockDilationPow_zero, fromBlocks_neg,
    toBlocks_fromBlocks₁₁]

/-- Every `leftSingularSeriesTerm U₀ V₀ s₀ E k` is real symmetric. -/
@[simp]
theorem transpose_leftSingularSeriesTerm (U₀ : Matrix m κ ℝ) (V₀ : Matrix n κ ℝ) (s₀ : κ → ℝ)
    (E : Matrix m n ℝ) (k : ℕ) :
    (leftSingularSeriesTerm U₀ V₀ s₀ E k)ᵀ = leftSingularSeriesTerm U₀ V₀ s₀ E k := by
  have hsymm : (spectralSeriesTerm (blockDilationPow U₀ V₀ s₀) (blockDilation E) k)ᵀ =
      spectralSeriesTerm (blockDilationPow U₀ V₀ s₀) (blockDilation E) k :=
    transpose_spectralSeriesTerm (transpose_blockDilationPow U₀ V₀ s₀)
      (by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using
        isHermitian_blockDilation E) k
  ext i j
  exact congrFun (congrFun hsymm (Sum.inl i)) (Sum.inl j)

/-- Degree-`k` scalar homogeneity of `Matrix.leftSingularSeriesTerm`. -/
theorem leftSingularSeriesTerm_smul (U₀ : Matrix m κ ℝ) (V₀ : Matrix n κ ℝ) (s₀ : κ → ℝ)
    (c : ℝ) (E : Matrix m n ℝ) (k : ℕ) :
    leftSingularSeriesTerm U₀ V₀ s₀ (c • E) k = c ^ k • leftSingularSeriesTerm U₀ V₀ s₀ E k := by
  rw [leftSingularSeriesTerm_def, blockDilation_smul, spectralSeriesTerm_smul]
  rfl

/-- Negation scaling of `Matrix.leftSingularSeriesTerm`. -/
theorem leftSingularSeriesTerm_neg (U₀ : Matrix m κ ℝ) (V₀ : Matrix n κ ℝ) (s₀ : κ → ℝ)
    (E : Matrix m n ℝ) (k : ℕ) :
    leftSingularSeriesTerm U₀ V₀ s₀ (-E) k =
      (-1 : ℝ) ^ k • leftSingularSeriesTerm U₀ V₀ s₀ E k := by
  rw [show -E = (-1 : ℝ) • E by simp, leftSingularSeriesTerm_smul]

/-- Explicit first-order (`k = 1`) formula for `Matrix.leftSingularSeriesTerm`:
`S₁(E) = (1 - U₀ U₀ᵀ) E M₀⁺ + ((1 - U₀ U₀ᵀ) E M₀⁺)ᵀ` where `M₀⁺ = V₀ diag(s₀⁻¹) U₀ᵀ`. -/
theorem leftSingularSeriesTerm_one (U₀ : Matrix m κ ℝ) (V₀ : Matrix n κ ℝ) (s₀ : κ → ℝ)
    (E : Matrix m n ℝ) :
    leftSingularSeriesTerm U₀ V₀ s₀ E 1 =
      (1 - U₀ * U₀ᵀ) * E * (V₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹) * U₀ᵀ) +
        ((1 - U₀ * U₀ᵀ) * E * (V₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹) * U₀ᵀ))ᵀ := by
  have hp1 := blockDilationPow_two_mul_add_one U₀ V₀ s₀ 0
  simp only [Nat.mul_zero, zero_add, pow_one] at hp1
  rw [leftSingularSeriesTerm_def, spectralSeriesTerm_one, blockDilationPow_zero, hp1,
    blockDilation_def, blockDilation_def, conjTranspose_eq_transpose_of_trivial,
    conjTranspose_eq_transpose_of_trivial]
  simp only [fromBlocks_multiply, fromBlocks_add, toBlocks_fromBlocks₁₁, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add]
  have h1 : (U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹) * V₀ᵀ) * Eᵀ * (1 - U₀ * U₀ᵀ) =
      ((1 - U₀ * U₀ᵀ) * E * (V₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹) * U₀ᵀ))ᵀ := by
    simp [transpose_mul, transpose_sub, Matrix.mul_assoc]
  have h2 : (1 - U₀ * U₀ᵀ) * E * (U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹) * V₀ᵀ)ᵀ =
      (1 - U₀ * U₀ᵀ) * E * (V₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹) * U₀ᵀ) := by
    simp [transpose_mul, Matrix.mul_assoc]
  rw [h1, h2, add_comm]

/-- Explicit second-order (`k = 2`) 6-term rectangular formula for
`Matrix.leftSingularSeriesTerm`. -/
theorem leftSingularSeriesTerm_two (U₀ : Matrix m κ ℝ) (V₀ : Matrix n κ ℝ) (s₀ : κ → ℝ)
    (E : Matrix m n ℝ) :
    let P_U := 1 - U₀ * U₀ᵀ
    let P_V := 1 - V₀ * V₀ᵀ
    let A₁ := U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹) * V₀ᵀ
    let D_U₂ := U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ 2) * U₀ᵀ
    let D_V₂ := V₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ 2) * V₀ᵀ
    leftSingularSeriesTerm U₀ V₀ s₀ E 2 =
      D_U₂ * E * P_V * Eᵀ * P_U + P_U * E * D_V₂ * Eᵀ * P_U + P_U * E * P_V * Eᵀ * D_U₂ -
        A₁ * Eᵀ * A₁ * Eᵀ * P_U - A₁ * Eᵀ * P_U * E * A₁ᵀ - P_U * E * A₁ᵀ * E * A₁ᵀ := by
  intro P_U P_V A₁ D_U₂ D_V₂
  have hp1 : blockDilationPow U₀ V₀ s₀ 1 = fromBlocks 0 A₁ A₁ᵀ 0 := by
    simpa [blockDilation_def, conjTranspose_eq_transpose_of_trivial, A₁] using
      blockDilationPow_two_mul_add_one U₀ V₀ s₀ 0
  have hp2 : blockDilationPow U₀ V₀ s₀ 2 = fromBlocks D_U₂ 0 0 D_V₂ := by
    simpa [D_U₂, D_V₂] using blockDilationPow_two_mul_add_two U₀ V₀ s₀ 0
  have hp0 : blockDilationPow U₀ V₀ s₀ 0 = fromBlocks P_U 0 0 P_V := rfl
  have hE : blockDilation E = fromBlocks 0 E Eᵀ 0 := by
    rw [blockDilation_def, conjTranspose_eq_transpose_of_trivial]
  rw [leftSingularSeriesTerm_def, spectralSeriesTerm_two, hp0, hp1, hp2, hE]
  simp only [fromBlocks_multiply, fromBlocks_add, fromBlocks_sub_eq, toBlocks_fromBlocks₁₁,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_assoc]

/-- Explicit third-order (`k = 3`) 10-term symmetrized rectangular formula for
`Matrix.leftSingularSeriesTerm`. -/
theorem leftSingularSeriesTerm_three (U₀ : Matrix m κ ℝ) (V₀ : Matrix n κ ℝ) (s₀ : κ → ℝ)
    (E : Matrix m n ℝ) :
    let P_U := 1 - U₀ * U₀ᵀ
    let P_V := 1 - V₀ * V₀ᵀ
    let A₁ := U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹) * V₀ᵀ
    let A₃ := U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ 3) * V₀ᵀ
    let D_U₂ := U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ 2) * U₀ᵀ
    let D_V₂ := V₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ 2) * V₀ᵀ
    let G :=
      A₃ * Eᵀ * P_U * E * P_V * Eᵀ * P_U + P_U * E * A₃ᵀ * E * P_V * Eᵀ * P_U -
        D_U₂ * E * A₁ᵀ * E * P_V * Eᵀ * P_U - D_U₂ * E * P_V * Eᵀ * A₁ * Eᵀ * P_U -
        D_U₂ * E * P_V * Eᵀ * P_U * E * A₁ᵀ - A₁ * Eᵀ * D_U₂ * E * P_V * Eᵀ * P_U -
        A₁ * Eᵀ * P_U * E * D_V₂ * Eᵀ * P_U - P_U * E * D_V₂ * Eᵀ * A₁ * Eᵀ * P_U +
        A₁ * Eᵀ * A₁ * Eᵀ * A₁ * Eᵀ * P_U + A₁ * Eᵀ * A₁ * Eᵀ * P_U * E * A₁ᵀ
    leftSingularSeriesTerm U₀ V₀ s₀ E 3 = G + Gᵀ := by
  intro P_U P_V A₁ A₃ D_U₂ D_V₂ G
  have hp0 : blockDilationPow U₀ V₀ s₀ 0 = fromBlocks P_U 0 0 P_V := rfl
  have hp1 : blockDilationPow U₀ V₀ s₀ 1 = fromBlocks 0 A₁ A₁ᵀ 0 := by
    simpa [blockDilation_def, conjTranspose_eq_transpose_of_trivial, A₁] using
      blockDilationPow_two_mul_add_one U₀ V₀ s₀ 0
  have hp2 : blockDilationPow U₀ V₀ s₀ 2 = fromBlocks D_U₂ 0 0 D_V₂ := by
    simpa [D_U₂, D_V₂] using blockDilationPow_two_mul_add_two U₀ V₀ s₀ 0
  have hp3 : blockDilationPow U₀ V₀ s₀ 3 = fromBlocks 0 A₃ A₃ᵀ 0 := by
    simpa [blockDilation_def, conjTranspose_eq_transpose_of_trivial, A₃] using
      blockDilationPow_two_mul_add_one U₀ V₀ s₀ 1
  have hE : blockDilation E = fromBlocks 0 E Eᵀ 0 := by
    rw [blockDilation_def, conjTranspose_eq_transpose_of_trivial]
  have hI1 : Finset.Icc (1 : ℕ) 1 = {1} := by decide
  have hI2 : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  have hI3 : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
  have hPU_symm : P_Uᵀ = P_U := by simp [P_U, transpose_sub, transpose_mul]
  have hPV_symm : P_Vᵀ = P_V := by simp [P_V, transpose_sub, transpose_mul]
  have hDU2_symm : D_U₂ᵀ = D_U₂ := by simp [D_U₂, transpose_mul, Matrix.mul_assoc]
  have hDV2_symm : D_V₂ᵀ = D_V₂ := by simp [D_V₂, transpose_mul, Matrix.mul_assoc]
  rw [leftSingularSeriesTerm_def, spectralSeriesTerm_eq_seriesRec]
  simp only [seriesRec, hI3, hI2, hI1, Finset.Icc_eq_empty_of_lt (Nat.zero_lt_one),
    Finset.sum_empty, Finset.sum_singleton,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Nat.reduceSub, hp0, hp1, hp2, hp3,
    hE]
  simp only [fromBlocks_neg, fromBlocks_multiply, fromBlocks_add, fromBlocks_sub_eq,
    toBlocks_fromBlocks₁₁, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul,
    sub_zero]
  dsimp only [G]
  simp only [transpose_add, transpose_sub, transpose_mul, transpose_transpose, hPU_symm, hPV_symm,
    hDU2_symm, hDV2_symm, Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc]
  abel

/-- Explicit fourth-order (`k = 4`) rectangular formula for `Matrix.leftSingularSeriesTerm`. -/
theorem leftSingularSeriesTerm_four (U₀ : Matrix m κ ℝ) (V₀ : Matrix n κ ℝ) (s₀ : κ → ℝ)
    (E : Matrix m n ℝ) :
    let P_U := 1 - U₀ * U₀ᵀ
    let P_V := 1 - V₀ * V₀ᵀ
    let A₁ := U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹) * V₀ᵀ
    let A₃ := U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ 3) * V₀ᵀ
    let D_U₂ := U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ 2) * U₀ᵀ
    let D_V₂ := V₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ 2) * V₀ᵀ
    let D_U₄ := U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ 4) * U₀ᵀ
    let D_V₄ := V₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ 4) * V₀ᵀ
    let H :=
      D_U₄ * E * P_V * Eᵀ * P_U * E * P_V * Eᵀ * P_U +
        P_U * E * D_V₄ * Eᵀ * P_U * E * P_V * Eᵀ * P_U -
        A₃ * Eᵀ * A₁ * Eᵀ * P_U * E * P_V * Eᵀ * P_U -
        A₃ * Eᵀ * P_U * E * A₁ᵀ * E * P_V * Eᵀ * P_U -
        A₃ * Eᵀ * P_U * E * P_V * Eᵀ * A₁ * Eᵀ * P_U -
        A₃ * Eᵀ * P_U * E * P_V * Eᵀ * P_U * E * A₁ᵀ -
        A₁ * Eᵀ * A₃ * Eᵀ * P_U * E * P_V * Eᵀ * P_U -
        A₁ * Eᵀ * P_U * E * A₃ᵀ * E * P_V * Eᵀ * P_U -
        P_U * E * A₃ᵀ * E * A₁ᵀ * E * P_V * Eᵀ * P_U -
        P_U * E * A₃ᵀ * E * P_V * Eᵀ * A₁ * Eᵀ * P_U -
        P_U * E * A₃ᵀ * E * P_V * Eᵀ * P_U * E * A₁ᵀ -
        P_U * E * A₁ᵀ * E * A₃ᵀ * E * P_V * Eᵀ * P_U -
        D_U₂ * E * D_V₂ * Eᵀ * P_U * E * P_V * Eᵀ * P_U -
        D_U₂ * E * P_V * Eᵀ * D_U₂ * E * P_V * Eᵀ * P_U -
        D_U₂ * E * P_V * Eᵀ * P_U * E * D_V₂ * Eᵀ * P_U -
        P_U * E * D_V₂ * Eᵀ * D_U₂ * E * P_V * Eᵀ * P_U +
        D_U₂ * E * A₁ᵀ * E * A₁ᵀ * E * P_V * Eᵀ * P_U +
        D_U₂ * E * A₁ᵀ * E * P_V * Eᵀ * A₁ * Eᵀ * P_U +
        D_U₂ * E * A₁ᵀ * E * P_V * Eᵀ * P_U * E * A₁ᵀ +
        D_U₂ * E * P_V * Eᵀ * A₁ * Eᵀ * A₁ * Eᵀ * P_U +
        D_U₂ * E * P_V * Eᵀ * A₁ * Eᵀ * P_U * E * A₁ᵀ +
        D_U₂ * E * P_V * Eᵀ * P_U * E * A₁ᵀ * E * A₁ᵀ +
        A₁ * Eᵀ * D_U₂ * E * A₁ᵀ * E * P_V * Eᵀ * P_U +
        A₁ * Eᵀ * D_U₂ * E * P_V * Eᵀ * A₁ * Eᵀ * P_U +
        A₁ * Eᵀ * D_U₂ * E * P_V * Eᵀ * P_U * E * A₁ᵀ +
        A₁ * Eᵀ * A₁ * Eᵀ * D_U₂ * E * P_V * Eᵀ * P_U +
        A₁ * Eᵀ * A₁ * Eᵀ * P_U * E * D_V₂ * Eᵀ * P_U +
        A₁ * Eᵀ * P_U * E * D_V₂ * Eᵀ * A₁ * Eᵀ * P_U +
        A₁ * Eᵀ * P_U * E * A₁ᵀ * E * D_V₂ * Eᵀ * P_U +
        P_U * E * D_V₂ * Eᵀ * A₁ * Eᵀ * A₁ * Eᵀ * P_U -
        A₁ * Eᵀ * A₁ * Eᵀ * A₁ * Eᵀ * A₁ * Eᵀ * P_U -
        A₁ * Eᵀ * A₁ * Eᵀ * A₁ * Eᵀ * P_U * E * A₁ᵀ
    let M_sym :=
      P_U * E * P_V * Eᵀ * D_U₄ * E * P_V * Eᵀ * P_U -
        D_U₂ * E * P_V * Eᵀ * P_U * E * P_V * Eᵀ * D_U₂ -
        P_U * E * D_V₂ * Eᵀ * P_U * E * D_V₂ * Eᵀ * P_U +
        A₁ * Eᵀ * P_U * E * D_V₂ * Eᵀ * P_U * E * A₁ᵀ +
        P_U * E * A₁ᵀ * E * D_V₂ * Eᵀ * A₁ * Eᵀ * P_U -
        A₁ * Eᵀ * A₁ * Eᵀ * P_U * E * A₁ᵀ * E * A₁ᵀ
    leftSingularSeriesTerm U₀ V₀ s₀ E 4 = H + Hᵀ + M_sym := by
  intro P_U P_V A₁ A₃ D_U₂ D_V₂ D_U₄ D_V₄ H M_sym
  let B := blockDilationPow U₀ V₀ s₀
  let BE := blockDilation E
  have hp0 : B 0 = fromBlocks P_U 0 0 P_V := rfl
  have hp1 : B 1 = fromBlocks 0 A₁ A₁ᵀ 0 := by
    simpa [B, blockDilation_def, conjTranspose_eq_transpose_of_trivial, A₁] using
      blockDilationPow_two_mul_add_one U₀ V₀ s₀ 0
  have hp2 : B 2 = fromBlocks D_U₂ 0 0 D_V₂ := by
    simpa [B, D_U₂, D_V₂] using blockDilationPow_two_mul_add_two U₀ V₀ s₀ 0
  have hp3 : B 3 = fromBlocks 0 A₃ A₃ᵀ 0 := by
    simpa [B, blockDilation_def, conjTranspose_eq_transpose_of_trivial, A₃] using
      blockDilationPow_two_mul_add_one U₀ V₀ s₀ 1
  have hp4 : B 4 = fromBlocks D_U₄ 0 0 D_V₄ := by
    simpa [B, D_U₄, D_V₄] using blockDilationPow_two_mul_add_two U₀ V₀ s₀ 1
  have hE : BE = fromBlocks 0 E Eᵀ 0 := by
    dsimp [BE]; rw [blockDilation_def, conjTranspose_eq_transpose_of_trivial]
  have hI1 : Finset.Icc (1 : ℕ) 1 = {1} := by decide
  have hI2 : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  have hI3 : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
  have hI4 : Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} := by decide
  have hPU_symm : P_Uᵀ = P_U := by simp [P_U, transpose_sub, transpose_mul]
  have hPV_symm : P_Vᵀ = P_V := by simp [P_V, transpose_sub, transpose_mul]
  have hDU2_symm : D_U₂ᵀ = D_U₂ := by simp [D_U₂, transpose_mul, Matrix.mul_assoc]
  have hDV2_symm : D_V₂ᵀ = D_V₂ := by simp [D_V₂, transpose_mul, Matrix.mul_assoc]
  have hDU4_symm : D_U₄ᵀ = D_U₄ := by simp [D_U₄, transpose_mul, Matrix.mul_assoc]
  have hDV4_symm : D_V₄ᵀ = D_V₄ := by simp [D_V₄, transpose_mul, Matrix.mul_assoc]
  rw [leftSingularSeriesTerm_def, show blockDilationPow U₀ V₀ s₀ = B from rfl,
    show blockDilation E = BE from rfl, spectralSeriesTerm_eq_seriesRec, seriesRec]
  simp only [hI4, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), Finset.sum_singleton, Nat.reduceSub]
  simp only [seriesRec, hI4, hI3, hI2, hI1, Finset.Icc_eq_empty_of_lt (Nat.zero_lt_one),
    Finset.sum_empty, Finset.sum_singleton,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), Nat.reduceSub]
  simp only [Nat.reduceAdd, hp0, hp1, hp2, hp3, hp4, hE, fromBlocks_neg, fromBlocks_multiply,
    fromBlocks_add, fromBlocks_sub_eq, toBlocks_fromBlocks₁₁, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add, sub_zero, neg_zero]
  dsimp only [H, M_sym]
  simp only [transpose_add, transpose_sub, transpose_mul, transpose_transpose, hPU_symm, hPV_symm,
    hDU2_symm, hDV2_symm, hDU4_symm, hDV4_symm, Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul,
    Matrix.mul_assoc]
  abel

end RectangularTerms
end LeftSingularSeriesTerm

/-! ### Section 3: Xia (2021) Theorem 1 for Rectangular Singular Subspaces -/

section RectangularXiaTheorem

private lemma toBlocks₁₁_sum {m n α : Type*} (s : Finset α)
    (f : α → Matrix (m ⊕ n) (m ⊕ n) ℝ) :
    (∑ a ∈ s, f a).toBlocks₁₁ = ∑ a ∈ s, (f a).toBlocks₁₁ := by
  ext i j; simp [toBlocks₁₁, Matrix.sum_apply]

private lemma toEuclideanLin_mul_apply_aux {a b c : Type*} [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] (A : Matrix a b ℝ) (B : Matrix b c ℝ) (v : EuclideanSpace ℝ c) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i; simp [toLpLin_apply, Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_transpose_aux {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (A : Matrix a b ℝ) (u : EuclideanSpace ℝ a)
    (v : EuclideanSpace ℝ b) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪Aᵀ.toEuclideanLin u, v⟫_ℝ := by
  have hA : Aᵀ = Aᴴ := by ext i j; simp [conjTranspose_apply]
  rw [hA, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

variable {m n κ : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype κ] [DecidableEq κ]

private lemma spectralNorm_blockDilation_eq (X : Matrix m n ℝ) :
    spectralNorm (blockDilation X) = spectralNorm X := by
  open scoped Matrix.Norms.L2Operator in
  rw [spectralNorm_eq_l2OpNorm, spectralNorm_eq_l2OpNorm, l2_opNorm_blockDilation]

private lemma spectralNorm_toBlocks₁₁_le (M : Matrix (m ⊕ n) (m ⊕ n) ℝ) :
    spectralNorm M.toBlocks₁₁ ≤ spectralNorm M := by
  refine (spectralNorm_le_iff (spectralNorm_nonneg M)).mpr fun x ↦ ?_
  let z : EuclideanSpace ℝ (m ⊕ n) := WithLp.toLp 2 (Sum.elim x.ofLp 0)
  have hz : ‖z‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp [z, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  have hle : ‖M.toBlocks₁₁.toEuclideanLin x‖ ≤ ‖M.toEuclideanLin z‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      have h1 : ∑ i : m, ‖(M.toBlocks₁₁.toEuclideanLin x).ofLp i‖ ^ 2 =
          ∑ i : m, ‖(M.toEuclideanLin z).ofLp (Sum.inl i)‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ congrArg (‖·‖ ^ 2) <| by
          simp [z, toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, toBlocks₁₁]
      rw [h1]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact hle.trans ((norm_toEuclideanLin_le_spectralNorm M z).trans_eq (by rw [hz]))

/-- Degree-`k` spectral-norm bound for `Matrix.leftSingularSeriesTerm`: when `U₀` and `V₀` have
orthonormal columns and `∀ i, Δ ≤ |s₀ i|` (`0 < Δ`),
`spectralNorm (leftSingularSeriesTerm U₀ V₀ s₀ E k) ≤ (2 * spectralNorm E / Δ) ^ k`. -/
theorem spectralNorm_leftSingularSeriesTerm_le {U₀ : Matrix m κ ℝ} {V₀ : Matrix n κ ℝ}
    (hU₀ : U₀ᵀ * U₀ = 1) (hV₀ : V₀ᵀ * V₀ = 1) {s₀ : κ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hs₀ : ∀ i, Δ ≤ |s₀ i|) (E : Matrix m n ℝ) (k : ℕ) :
    spectralNorm (leftSingularSeriesTerm U₀ V₀ s₀ E k) ≤ (2 * spectralNorm E / Δ) ^ k := by
  have hd : ∀ j : κ ⊕ κ, Δ ≤ |Sum.elim s₀ (-s₀) j| := by
    rintro (i | i) <;> simpa using hs₀ i
  have h1 := spectralNorm_spectralSeriesTerm_le
    (jordanWielandtBasis_transpose_mul_self hU₀ hV₀) hΔ hd (blockDilation E) k
  rw [funext (spectralProjectorPow_jordanWielandtBasis U₀ V₀ s₀),
    spectralNorm_blockDilation_eq] at h1
  exact (spectralNorm_toBlocks₁₁_le _).trans h1

/-- Perturbation series remainder bound for orthonormal singular-vector pairs `(Uhat, Vhat)` of
`M₀ + E` with singular values `∀ i, Δ / 2 ≤ |shat i|`. -/
theorem spectralNorm_leftSingularProjector_sub_sum_le_of_singular_vectors
    {U₀ : Matrix m κ ℝ} {V₀ : Matrix n κ ℝ} (hU₀ : U₀ᵀ * U₀ = 1) (hV₀ : V₀ᵀ * V₀ = 1)
    {s₀ : κ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ) (hs₀ : ∀ i, Δ ≤ |s₀ i|) {E : Matrix m n ℝ}
    (hE_norm : spectralNorm E ≤ Δ / 4) {Uhat : Matrix m κ ℝ} {Vhat : Matrix n κ ℝ}
    (hUhat : Uhatᵀ * Uhat = 1) (hVhat : Vhatᵀ * Vhat = 1) {shat : κ → ℝ}
    (hMV : (U₀ * Matrix.diagonal s₀ * V₀ᵀ + E) * Vhat = Uhat * Matrix.diagonal shat)
    (hMtU : (U₀ * Matrix.diagonal s₀ * V₀ᵀ + E)ᵀ * Uhat = Vhat * Matrix.diagonal shat)
    (hshat : ∀ i, Δ / 2 ≤ |shat i|) (K₀ : ℕ) :
    spectralNorm (Uhat * Uhatᵀ -
        (U₀ * U₀ᵀ + ∑ k ∈ Finset.Icc 1 K₀, leftSingularSeriesTerm U₀ V₀ s₀ E k)) ≤
      2 * (2 * spectralNorm E / Δ) ^ (K₀ + 1) := by
  let W₀ := jordanWielandtBasis U₀ V₀
  let What := jordanWielandtBasis Uhat Vhat
  have hW₀ : W₀ᵀ * W₀ = 1 := jordanWielandtBasis_transpose_mul_self hU₀ hV₀
  have hWhat : Whatᵀ * What = 1 := jordanWielandtBasis_transpose_mul_self hUhat hVhat
  have hd : ∀ j : κ ⊕ κ, Δ ≤ |Sum.elim s₀ (-s₀) j| := by rintro (i | i) <;> simpa using hs₀ i
  have hdhat : ∀ j : κ ⊕ κ, Δ / 2 ≤ |Sum.elim shat (-shat) j| := by
    rintro (i | i) <;> simpa using hshat i
  have hBE_symm : (blockDilation E)ᵀ = blockDilation E := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using isHermitian_blockDilation E
  have hBE_norm : spectralNorm (blockDilation E) ≤ Δ / 4 := by
    rwa [spectralNorm_blockDilation_eq]
  have heig : (W₀ * Matrix.diagonal (Sum.elim s₀ (-s₀)) * W₀ᵀ + blockDilation E) * What =
      What * Matrix.diagonal (Sum.elim shat (-shat)) := by
    rw [jordanWielandtBasis_mul_diagonal_mul_transpose, ← blockDilation_add]
    exact blockDilation_mul_jordanWielandtBasis hMV hMtU
  have hmain := spectralNorm_spectralProjector_sub_sum_le_of_top_eigenvectors hW₀ hΔ hd hBE_symm
    hBE_norm hWhat heig hdhat K₀
  rw [funext (spectralProjectorPow_jordanWielandtBasis U₀ V₀ s₀),
    spectralNorm_blockDilation_eq] at hmain
  have hblk : (What * Whatᵀ - (W₀ * W₀ᵀ + ∑ k ∈ Finset.Icc 1 K₀,
        spectralSeriesTerm (blockDilationPow U₀ V₀ s₀) (blockDilation E) k)).toBlocks₁₁ =
      Uhat * Uhatᵀ - (U₀ * U₀ᵀ + ∑ k ∈ Finset.Icc 1 K₀, leftSingularSeriesTerm U₀ V₀ s₀ E k) := by
    rw [show ∀ A B : Matrix (m ⊕ n) (m ⊕ n) ℝ, (A - B).toBlocks₁₁ = A.toBlocks₁₁ - B.toBlocks₁₁ from
        fun _ _ ↦ rfl,
      show ∀ A B : Matrix (m ⊕ n) (m ⊕ n) ℝ, (A + B).toBlocks₁₁ = A.toBlocks₁₁ + B.toBlocks₁₁ from
        fun _ _ ↦ rfl,
      jordanWielandtBasis_mul_transpose_self, jordanWielandtBasis_mul_transpose_self,
      toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₁, toBlocks₁₁_sum]
    rfl
  exact (hblk ▸ spectralNorm_toBlocks₁₁_le _).trans hmain

private lemma singularValue_diagonal_ge {r : ℕ} (hr : 1 ≤ r) {s₀ : Fin r → ℝ} {Δ : ℝ}
    (hΔ : 0 < Δ) (hs₀ : ∀ i, Δ ≤ |s₀ i|) :
    Δ ≤ (Matrix.diagonal s₀).singularValue (r - 1) := by
  let T := (Matrix.diagonal s₀).toEuclideanLin
  let b := T.rightSingularBasis
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin r))) :=
    ⟨r - 1, by rw [finrank_euclideanSpace]; simp; omega⟩
  let u : EuclideanSpace ℝ (Fin r) := b idx
  have hu_norm : ‖u‖ = 1 := b.orthonormal.1 idx
  have hTu_norm : ‖T u‖ = (Matrix.diagonal s₀).singularValue (r - 1) := by
    have hadj := T.adjoint_comp_self_rightSingularBasis idx
    have h1 : ‖T u‖ ^ 2 = ((Matrix.diagonal s₀).singularValue (r - 1)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right]
      change ⟪u, (T.adjoint ∘ₗ T) u⟫_ℝ = _
      rw [hadj, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
      rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (singularValue_nonneg _ _)).mp h1
  rw [← hTu_norm]
  refine (sq_le_sq₀ hΔ.le (norm_nonneg _)).mp ?_
  rw [show Δ ^ 2 = (Δ * ‖u‖) ^ 2 by rw [hu_norm, mul_one], mul_pow, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [show (T u).ofLp i = s₀ i * u.ofLp i by simp [T, toLpLin_apply, Matrix.mulVec_diagonal],
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, ← sq_abs (s₀ i)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hΔ.le (hs₀ i) 2) (sq_nonneg _)

/-- **Xia (2021), Theorem 1 for rectangular left singular subspaces**: if `U₀ : Matrix m (Fin r) ℝ`
and `V₀ : Matrix n (Fin r) ℝ` have orthonormal columns, `0 < Δ`, `∀ i, Δ ≤ |s₀ i|`,
`spectralNorm E ≤ Δ / 4`, and `Uhat : Matrix m (Fin r) ℝ` is any top-`r` left singular basis of
`U₀ * diagonal s₀ * V₀ᵀ + E` (`IsTopLeftSingularBasis`), then for every truncation order `K₀ : ℕ`,
`spectralNorm (Uhat * Uhatᵀ - (U₀ * U₀ᵀ + ∑_{k=1}^{K₀} S_k(E))) ≤
  2 * (2 * spectralNorm E / Δ) ^ (K₀ + 1)`. -/
theorem spectralNorm_leftSingularProjector_sub_sum_le {r : ℕ}
    {U₀ : Matrix m (Fin r) ℝ} {V₀ : Matrix n (Fin r) ℝ} (hU₀ : U₀ᵀ * U₀ = 1) (hV₀ : V₀ᵀ * V₀ = 1)
    {s₀ : Fin r → ℝ} {Δ : ℝ} (hΔ : 0 < Δ) (hs₀ : ∀ i, Δ ≤ |s₀ i|) {E : Matrix m n ℝ}
    (hE_norm : spectralNorm E ≤ Δ / 4) {Uhat : Matrix m (Fin r) ℝ}
    (hUhat : IsTopLeftSingularBasis (U₀ * Matrix.diagonal s₀ * V₀ᵀ + E) r Uhat) (K₀ : ℕ) :
    spectralNorm (Uhat * Uhatᵀ -
        (U₀ * U₀ᵀ + ∑ k ∈ Finset.Icc 1 K₀, leftSingularSeriesTerm U₀ V₀ s₀ E k)) ≤
      2 * (2 * spectralNorm E / Δ) ^ (K₀ + 1) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hUh0 : Uhat * Uhatᵀ = 0 := by ext i j; simp [Matrix.mul_apply]
    have hU00 : U₀ * U₀ᵀ = 0 := by ext i j; simp [Matrix.mul_apply]
    have hPpos : ∀ t : ℕ, blockDilationPow U₀ V₀ s₀ (t + 1) = 0 := fun t ↦ by
      rw [blockDilationPow_succ]
      have hUdiag : U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ (t + 1)) * U₀ᵀ = 0 := by
        ext i j; simp [Matrix.mul_apply]
      have hVdiag : V₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ (t + 1)) * V₀ᵀ = 0 := by
        ext i j; simp [Matrix.mul_apply]
      have hUVdiag : U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ (t + 1)) * V₀ᵀ = 0 := by
        ext i j; simp [Matrix.mul_apply]
      split_ifs
      · rw [hUdiag, hVdiag, fromBlocks_zero]
      · rw [hUVdiag, blockDilation_zero]
    have hfold_zero : ∀ (m' : ℕ) (f : Fin (m' + 1) → Matrix (m ⊕ n) (m ⊕ n) ℝ)
        (j₀ : Fin (m' + 1)), f j₀ = 0 →
        Fin.foldl m' (fun acc j ↦ acc * blockDilation E * f j.succ) (f 0) = 0 := by
      intro m'
      induction m' with
      | zero =>
        intro f j₀ hj₀
        have hj0 : j₀ = 0 := Fin.ext (by omega)
        subst hj0; simpa using hj₀
      | succ p ih =>
        intro f j₀ hj₀
        rw [Fin.foldl_succ_last]
        refine Fin.lastCases (motive := fun j ↦ f j = 0 → _)
          (fun hlast ↦ ?_) (fun j₀' hj₀' ↦ ?_) j₀ hj₀
        · rw [Fin.succ_last, hlast, Matrix.mul_zero]
        · have hrec := ih (fun i ↦ f i.castSucc) j₀' hj₀'
          simp only [Fin.castSucc_zero, Fin.castSucc_succ] at hrec
          change (Fin.foldl p (fun acc j ↦ acc * blockDilation E * f j.castSucc.succ) (f 0)) *
            blockDilation E * f (Fin.last p).succ = 0
          rw [hrec, Matrix.zero_mul, Matrix.zero_mul]
    have hterm0 : ∀ k ∈ Finset.Icc 1 K₀, leftSingularSeriesTerm U₀ V₀ s₀ E k = 0 := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [leftSingularSeriesTerm_def, spectralSeriesTerm_def]
      have hsum0 : ∑ α ∈ Finset.univ.filter
          (fun α : Fin (k + 1) → Fin (k + 1) ↦ ∑ j, (α j : ℕ) = k),
          (-1 : ℝ) ^ ((Finset.univ.filter fun j ↦ (α j : ℕ) ≠ 0).card + 1) •
            Fin.foldl k (fun acc j ↦ acc * blockDilation E * blockDilationPow U₀ V₀ s₀ (α j.succ))
              (blockDilationPow U₀ V₀ s₀ (α 0)) = 0 :=
        Finset.sum_eq_zero fun α hα ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
          have hex : ∃ j : Fin (k + 1), (α j : ℕ) ≠ 0 := by
            by_contra hall
            have hall' : ∀ j : Fin (k + 1), (α j : ℕ) = 0 := fun j ↦
              Classical.not_not.mp fun hne ↦ hall ⟨j, hne⟩
            have h0 : ∑ j : Fin (k + 1), (α j : ℕ) = 0 := Finset.sum_eq_zero fun j _ ↦ hall' j
            omega
          obtain ⟨j₀, hj₀⟩ := hex
          obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hj₀
          rw [hfold_zero k (fun j ↦ blockDilationPow U₀ V₀ s₀ (α j)) j₀ (by rw [ht, hPpos]),
            smul_zero]
      rw [hsum0]; rfl
    rw [hUh0, hU00, Finset.sum_eq_zero hterm0, add_zero, sub_zero, spectralNorm_zero]
    exact mul_nonneg zero_le_two (pow_nonneg (div_nonneg (mul_nonneg zero_le_two
      (spectralNorm_nonneg E)) hΔ.le) _)
  · set M₀ := U₀ * Matrix.diagonal s₀ * V₀ᵀ
    set M := M₀ + E
    have hU₀_orth : U₀.IsOrthonormalCols := isOrthonormalCols_iff.mpr hU₀
    have hV₀_orth : V₀.IsOrthonormalCols := isOrthonormalCols_iff.mpr hV₀
    have hσ_M₀ : Δ ≤ M₀.singularValue (r - 1) := by
      dsimp only [M₀]
      rw [hV₀_orth.singularValue_mul_transpose_right, hU₀_orth.singularValue_mul_left]
      exact singularValue_diagonal_ge hr_pos hΔ hs₀
    have hσ_M : Δ / 2 ≤ M.singularValue (r - 1) := by
      have hw := (abs_sub_le_iff.mp (abs_singularValue_sub_le M M₀ (r - 1))).2
      rw [show M - M₀ = E from add_sub_cancel_left M₀ E] at hw
      linarith
    have hr0 : r ≠ 0 := by omega
    set S : Matrix (Fin r) (Fin r) ℝ := Uhatᵀ * M * Mᵀ * Uhat
    have hS_Herm : S.IsHermitian := by
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      simp [S, transpose_mul, Matrix.mul_assoc]
    have hS_quad : ∀ x : EuclideanSpace ℝ (Fin r),
        (Δ / 2) ^ 2 * ‖x‖ ^ 2 ≤ ⟪x, S.toEuclideanLin x⟫_ℝ := fun x ↦ by
      have hS_app : S.toEuclideanLin x =
          Uhatᵀ.toEuclideanLin (M.toEuclideanLin (Mᵀ.toEuclideanLin (Uhat.toEuclideanLin x))) := by
        dsimp only [S]
        rw [Matrix.mul_assoc, Matrix.mul_assoc, toEuclideanLin_mul_apply_aux,
          toEuclideanLin_mul_apply_aux, toEuclideanLin_mul_apply_aux]
      have hinner :
          ⟪x, S.toEuclideanLin x⟫_ℝ = ‖Mᵀ.toEuclideanLin (Uhat.toEuclideanLin x)‖ ^ 2 := by
        rw [hS_app, inner_toEuclideanLin_transpose_aux Uhatᵀ, transpose_transpose,
          inner_toEuclideanLin_transpose_aux M, real_inner_self_eq_norm_sq]
      rw [hinner, ← hUhat.1.norm_toEuclideanLin x]
      have hlow := hUhat.2.2.1 (Uhat.toEuclideanLin x) ⟨x, rfl⟩
      simp only [hr0, ↓reduceIte] at hlow
      exact (mul_pow _ _ _).symm.trans_le <|
        pow_le_pow_left₀ (by positivity)
          ((mul_le_mul_of_nonneg_right hσ_M (norm_nonneg _)).trans hlow) 2
    let Q : Matrix (Fin r) (Fin r) ℝ := ↑hS_Herm.eigenvectorUnitary
    let d : Fin r → ℝ := hS_Herm.eigenvalues
    have hQl : Qᵀ * Q = 1 := by
      simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        mem_unitaryGroup_iff'.mp hS_Herm.eigenvectorUnitary.property
    have hQr : Q * Qᵀ = 1 := by
      simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        mem_unitaryGroup_iff.mp hS_Herm.eigenvectorUnitary.property
    have hS_eq : S = Q * Matrix.diagonal d * Qᵀ := by
      simpa only [Q, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp,
        Matrix.mul_assoc] using hS_Herm.spectral_theorem
    have hQorth : Q.IsOrthonormalCols := isOrthonormalCols_iff.mpr hQl
    have hd_ge : ∀ i, (Δ / 2) ^ 2 ≤ d i := fun i ↦ by
      let e := Q.toEuclideanLin (EuclideanSpace.single i 1)
      have he_norm : ‖e‖ = 1 := by rw [hQorth.norm_toEuclideanLin]; simp
      have hSe : S.toEuclideanLin e = d i • e := by
        dsimp only [e]
        rw [hS_eq, toEuclideanLin_mul_apply_aux, toEuclideanLin_mul_apply_aux,
          ← toEuclideanLin_mul_apply_aux Qᵀ Q, hQl,
          show (1 : Matrix (Fin r) (Fin r) ℝ).toEuclideanLin (EuclideanSpace.single i 1) =
            EuclideanSpace.single i 1 by ext j; simp,
          show (Matrix.diagonal d).toEuclideanLin (EuclideanSpace.single i 1) =
            d i • EuclideanSpace.single i 1 by
            ext j; by_cases hji : j = i <;> simp [hji, toLpLin_apply],
          map_smul]
      have hq := hS_quad e
      rwa [hSe, inner_smul_right, real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one,
        mul_one] at hq
    have hd_pos : ∀ i, 0 < d i := fun i ↦ lt_of_lt_of_le (sq_pos_of_pos (half_pos hΔ)) (hd_ge i)
    let shat : Fin r → ℝ := fun i ↦ Real.sqrt (d i)
    have hshat_ge : ∀ i, Δ / 2 ≤ shat i := fun i ↦ by
      rw [← Real.sqrt_sq (half_pos hΔ).le]; exact Real.sqrt_le_sqrt (hd_ge i)
    have hshat_ne : ∀ i, shat i ≠ 0 := fun i ↦ (lt_of_lt_of_le (half_pos hΔ) (hshat_ge i)).ne'
    let Utilde : Matrix m (Fin r) ℝ := Uhat * Q
    let Vtilde : Matrix n (Fin r) ℝ := Mᵀ * Utilde * Matrix.diagonal (fun i ↦ (shat i)⁻¹)
    have hUt_orth : Utildeᵀ * Utilde = 1 := by
      rw [show Utildeᵀ * Utilde = Qᵀ * (Uhatᵀ * Uhat) * Q by
        simp [Utilde, transpose_mul, Matrix.mul_assoc],
        isOrthonormalCols_iff.mp hUhat.1, Matrix.mul_one, hQl]
    have hUt_proj : Utilde * Utildeᵀ = Uhat * Uhatᵀ := by
      rw [show Utilde * Utildeᵀ = Uhat * (Q * Qᵀ) * Uhatᵀ by
        simp [Utilde, transpose_mul, Matrix.mul_assoc], hQr, Matrix.mul_one]
    have hSQ : S * Q = Q * Matrix.diagonal d := by
      rw [hS_eq, Matrix.mul_assoc, hQl, Matrix.mul_one]
    have hVt_orth : Vtildeᵀ * Vtilde = 1 := by
      have h1 : Vtildeᵀ * Vtilde = Matrix.diagonal (fun i ↦ (shat i)⁻¹) * (Qᵀ * S * Q) *
          Matrix.diagonal (fun i ↦ (shat i)⁻¹) := by
        simp only [Vtilde, Utilde, S, transpose_mul, transpose_transpose, diagonal_transpose,
          Matrix.mul_assoc]
      rw [h1, Matrix.mul_assoc Qᵀ, hSQ, ← Matrix.mul_assoc Qᵀ, hQl, Matrix.one_mul,
        diagonal_mul_diagonal, diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, shat]
        have hsq := Real.sq_sqrt (hd_pos i).le
        have hne := hshat_ne i
        dsimp only [shat] at hne
        field_simp; linarith
      · simp [hij]
    have hUU_MM : Uhat * Uhatᵀ * (M * Mᵀ * Uhat) = M * Mᵀ * Uhat := by
      refine Matrix.toEuclideanLin.injective (LinearMap.ext fun x ↦ ?_)
      have hmem : (M * Mᵀ * Uhat).toEuclideanLin x ∈ LinearMap.range Uhat.toEuclideanLin := by
        rw [toEuclideanLin_mul_apply_aux (M * Mᵀ) Uhat x]
        exact hUhat.2.1 (Uhat.toEuclideanLin x) ⟨x, rfl⟩
      rw [toEuclideanLin_mul_apply_aux (Uhat * Uhatᵀ) (M * Mᵀ * Uhat) x]
      exact (ContinuousLinearMap.ext_iff.mp hUhat.1.toEuclideanLin_mul_transpose_eq_starProjection
        _).trans (Submodule.starProjection_eq_self_iff.mpr hmem)
    have hMVt : M * Vtilde = Utilde * Matrix.diagonal shat := by
      calc M * Vtilde
          = (M * Mᵀ * Uhat) * Q * Matrix.diagonal (fun i ↦ (shat i)⁻¹) := by
              simp only [Vtilde, Utilde, Matrix.mul_assoc]
        _ = Uhat * Uhatᵀ * (M * Mᵀ * Uhat) * Q * Matrix.diagonal (fun i ↦ (shat i)⁻¹) := by
              rw [hUU_MM]
        _ = Uhat * (S * Q) * Matrix.diagonal (fun i ↦ (shat i)⁻¹) := by
              simp only [S, Matrix.mul_assoc]
        _ = Utilde * (Matrix.diagonal d * Matrix.diagonal (fun i ↦ (shat i)⁻¹)) := by
              rw [hSQ]; simp only [Utilde, Matrix.mul_assoc]
        _ = Utilde * Matrix.diagonal shat := by
              rw [diagonal_mul_diagonal]
              congr 1; ext i j
              by_cases hij : i = j
              · subst hij
                simp only [Matrix.diagonal_apply_eq, shat]
                have hne := hshat_ne i; dsimp only [shat] at hne
                field_simp; exact (Real.sq_sqrt (hd_pos i).le).symm
              · simp [hij]
    have hMtUt : Mᵀ * Utilde = Vtilde * Matrix.diagonal shat := by
      dsimp only [Vtilde]
      rw [Matrix.mul_assoc, diagonal_mul_diagonal,
        show (fun i ↦ (shat i)⁻¹ * shat i) = fun _ ↦ 1 by
          funext i; exact inv_mul_cancel₀ (hshat_ne i),
        Matrix.diagonal_one, Matrix.mul_one]
    rw [← hUt_proj]
    exact spectralNorm_leftSingularProjector_sub_sum_le_of_singular_vectors hU₀ hV₀ hΔ hs₀
      hE_norm hUt_orth hVt_orth hMVt hMtUt
      (fun i ↦ (hshat_ge i).trans (le_abs_self _)) K₀

/-- First-order (`K₀ = 1`) specialization of
`Matrix.spectralNorm_leftSingularProjector_sub_sum_le`. -/
theorem spectralNorm_leftSingularProjector_sub_firstOrder_le {r : ℕ}
    {U₀ : Matrix m (Fin r) ℝ} {V₀ : Matrix n (Fin r) ℝ} (hU₀ : U₀ᵀ * U₀ = 1) (hV₀ : V₀ᵀ * V₀ = 1)
    {s₀ : Fin r → ℝ} {Δ : ℝ} (hΔ : 0 < Δ) (hs₀ : ∀ i, Δ ≤ |s₀ i|) {E : Matrix m n ℝ}
    (hE_norm : spectralNorm E ≤ Δ / 4) {Uhat : Matrix m (Fin r) ℝ}
    (hUhat : IsTopLeftSingularBasis (U₀ * Matrix.diagonal s₀ * V₀ᵀ + E) r Uhat) :
    spectralNorm (Uhat * Uhatᵀ - (U₀ * U₀ᵀ + leftSingularSeriesTerm U₀ V₀ s₀ E 1)) ≤
      2 * (2 * spectralNorm E / Δ) ^ 2 := by
  simpa using spectralNorm_leftSingularProjector_sub_sum_le hU₀ hV₀ hΔ hs₀ hE_norm hUhat 1

/-- Second-order (`K₀ = 2`) specialization of
`Matrix.spectralNorm_leftSingularProjector_sub_sum_le`. -/
theorem spectralNorm_leftSingularProjector_sub_secondOrder_le {r : ℕ}
    {U₀ : Matrix m (Fin r) ℝ} {V₀ : Matrix n (Fin r) ℝ} (hU₀ : U₀ᵀ * U₀ = 1) (hV₀ : V₀ᵀ * V₀ = 1)
    {s₀ : Fin r → ℝ} {Δ : ℝ} (hΔ : 0 < Δ) (hs₀ : ∀ i, Δ ≤ |s₀ i|) {E : Matrix m n ℝ}
    (hE_norm : spectralNorm E ≤ Δ / 4) {Uhat : Matrix m (Fin r) ℝ}
    (hUhat : IsTopLeftSingularBasis (U₀ * Matrix.diagonal s₀ * V₀ᵀ + E) r Uhat) :
    spectralNorm (Uhat * Uhatᵀ -
        (U₀ * U₀ᵀ + leftSingularSeriesTerm U₀ V₀ s₀ E 1 + leftSingularSeriesTerm U₀ V₀ s₀ E 2)) ≤
      2 * (2 * spectralNorm E / Δ) ^ 3 := by
  have h := spectralNorm_leftSingularProjector_sub_sum_le hU₀ hV₀ hΔ hs₀ hE_norm hUhat 2
  rwa [show (∑ k ∈ Finset.Icc 1 2, leftSingularSeriesTerm U₀ V₀ s₀ E k) =
      leftSingularSeriesTerm U₀ V₀ s₀ E 1 + leftSingularSeriesTerm U₀ V₀ s₀ E 2 by
    rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by decide)], ← add_assoc]
    at h

/-- `Matrix.CompactSVD` specialization of `Matrix.spectralNorm_leftSingularProjector_sub_sum_le`. -/
theorem spectralNorm_leftSingularProjector_sub_sum_le_of_compactSVD {p q r : ℕ}
    {D₀ : CompactSVD p q r} {M₀ : Matrix (Fin p) (Fin q) ℝ} (hD₀ : D₀.IsCompactSVD M₀)
    {Δ : ℝ} (hΔ : 0 < Δ) (hs₀ : ∀ i, Δ ≤ D₀.s i) {E : Matrix (Fin p) (Fin q) ℝ}
    (hE_norm : spectralNorm E ≤ Δ / 4) {Uhat : Matrix (Fin p) (Fin r) ℝ}
    (hUhat : IsTopLeftSingularBasis (M₀ + E) r Uhat) (K₀ : ℕ) :
    spectralNorm (Uhat * Uhatᵀ -
        (D₀.U * D₀.Uᵀ + ∑ k ∈ Finset.Icc 1 K₀, leftSingularSeriesTerm D₀.U D₀.V D₀.s E k)) ≤
      2 * (2 * spectralNorm E / Δ) ^ (K₀ + 1) := by
  obtain ⟨hU, hV, _, rfl⟩ := (CompactSVD.isCompactSVD_iff D₀ M₀).mp hD₀
  exact spectralNorm_leftSingularProjector_sub_sum_le hU hV hΔ
    (fun i ↦ (hs₀ i).trans (le_abs_self _)) hE_norm hUhat K₀

end RectangularXiaTheorem

/-! ### Section 4: Concrete Rectangular Non-Vacuity and Sharpness Witnesses -/

section RectangularWitnesses

private lemma spectralNorm_col_fin2 (a b : ℝ) :
    spectralNorm (Matrix.of ![![a], ![b]] : Matrix (Fin 2) (Fin 1) ℝ) =
      Real.sqrt (a ^ 2 + b ^ 2) := by
  let M : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![a], ![b]]
  have h1 : spectralNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    refine le_antisymm ((spectralNorm_le_iff zero_le_one).mpr fun x ↦ by
      have hx : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x = x := by ext i; simp
      rw [hx, one_mul]) ?_
    have hx := norm_toEuclideanLin_le_spectralNorm (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (PiLp.single 2 (0 : Fin 1) (1 : ℝ))
    have hx1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (PiLp.single 2 (0 : Fin 1) (1 : ℝ)) =
        PiLp.single 2 (0 : Fin 1) (1 : ℝ) := by ext i; simp
    simpa [hx1, PiLp.norm_single] using hx
  have hMtM : Mᵀ * M = (a ^ 2 + b ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, mul_one, ↓reduceIte]; ring
  have hsq : spectralNorm M ^ 2 = Real.sqrt (a ^ 2 + b ^ 2) ^ 2 := by
    rw [← spectralNorm_transpose_mul_self, hMtM, spectralNorm_smul, h1, mul_one,
      abs_of_nonneg (by positivity), Real.sq_sqrt (by positivity)]
  exact (sq_eq_sq₀ (spectralNorm_nonneg M) (Real.sqrt_nonneg _)).mp hsq

/-- Concrete `2 × 1` rectangular Pythagorean witness (`63^2 + 16^2 = 65^2`) with non-zero first-
and second-order left singular perturbation series terms and certified remainder bounds. -/
theorem xia_singular_rect_positive_witness :
    let U₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let V₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let s₀ : Fin 1 → ℝ := ![65]
    let Uhat : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![63 / 65], ![16 / 65]]
    let E : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![-2], ![16]]
    U₀ᵀ * U₀ = 1 ∧ V₀ᵀ * V₀ = 1 ∧ Uhatᵀ * Uhat = 1 ∧
      spectralNorm E = Real.sqrt 260 ∧ spectralNorm E ≤ 65 / 4 ∧
      leftSingularSeriesTerm U₀ V₀ s₀ E 1 ≠ 0 ∧
      leftSingularSeriesTerm U₀ V₀ s₀ E 2 ≠ 0 ∧
      spectralNorm (Uhat * Uhatᵀ - (U₀ * U₀ᵀ + leftSingularSeriesTerm U₀ V₀ s₀ E 1)) ≤
        2 * (2 * Real.sqrt 260 / 65) ^ 2 ∧
      spectralNorm (Uhat * Uhatᵀ -
          (U₀ * U₀ᵀ + leftSingularSeriesTerm U₀ V₀ s₀ E 1 +
            leftSingularSeriesTerm U₀ V₀ s₀ E 2)) ≤
        2 * (2 * Real.sqrt 260 / 65) ^ 3 := by
  intro U₀ V₀ s₀ Uhat E
  have hU₀ : U₀ᵀ * U₀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [U₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hV₀ : V₀ᵀ * V₀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [V₀, Matrix.mul_apply]
  have hUhat : Uhatᵀ * Uhat = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [Uhat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte]; norm_num
  have hEnorm : spectralNorm E = Real.sqrt 260 := by
    simpa [E] using (spectralNorm_col_fin2 (-2) 16).trans (by norm_num)
  have hEle : spectralNorm E ≤ 65 / 4 := by
    rw [hEnorm, show (65 / 4 : ℝ) = Real.sqrt ((65 / 4) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hPU : 1 - U₀ * U₀ᵀ = Matrix.of ![![0, 0], ![0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U₀, vecHead, Function.swap]
  have hPV : 1 - V₀ * V₀ᵀ = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [V₀, vecHead, Function.swap]
  have hA1 : U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹) * V₀ᵀ = Matrix.of ![![65⁻¹], ![0]] := by
    ext i j; fin_cases j; fin_cases i <;> simp [U₀, V₀, s₀, vecHead, Function.swap]
  have hA1t : V₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹) * U₀ᵀ = Matrix.of ![![65⁻¹, 0]] := by
    ext i j; fin_cases i; fin_cases j <;> simp [U₀, V₀, s₀, vecHead, Function.swap]
  have hDU2 : U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ 2) * U₀ᵀ =
      Matrix.of ![![65⁻¹ ^ 2, 0], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U₀, s₀, vecHead, Function.swap]
  have hDV2 : V₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ 2) * V₀ᵀ = Matrix.of ![![65⁻¹ ^ 2]] := by
    ext i j; fin_cases i; fin_cases j; simp [V₀, s₀, vecHead, Function.swap]
  have hMsum : U₀ * Matrix.diagonal s₀ * V₀ᵀ + E = Uhat * Matrix.diagonal s₀ * V₀ᵀ := by
    ext i j; fin_cases j; fin_cases i
    · simp [U₀, V₀, s₀, Uhat, E, Matrix.vecMul, dotProduct, Function.swap]; norm_num
    · simp [U₀, V₀, s₀, Uhat, E, Matrix.vecMul, dotProduct, Function.swap]
  have hMV : (U₀ * Matrix.diagonal s₀ * V₀ᵀ + E) * V₀ = Uhat * Matrix.diagonal s₀ := by
    rw [hMsum, Matrix.mul_assoc, hV₀, Matrix.mul_one]
  have hMtU : (U₀ * Matrix.diagonal s₀ * V₀ᵀ + E)ᵀ * Uhat = V₀ * Matrix.diagonal s₀ := by
    rw [hMsum, show (Uhat * Matrix.diagonal s₀ * V₀ᵀ)ᵀ * Uhat =
        V₀ * Matrix.diagonal s₀ * (Uhatᵀ * Uhat) by simp [transpose_mul, Matrix.mul_assoc],
      hUhat, Matrix.mul_one]
  have hb1 := spectralNorm_leftSingularProjector_sub_sum_le_of_singular_vectors hU₀ hV₀
    (by norm_num : (0 : ℝ) < 65) (fun i ↦ by fin_cases i; simp [s₀]) hEle hUhat hV₀ hMV hMtU
    (fun i ↦ by fin_cases i; simp [s₀]) 1
  have hb2 := spectralNorm_leftSingularProjector_sub_sum_le_of_singular_vectors hU₀ hV₀
    (by norm_num : (0 : ℝ) < 65) (fun i ↦ by fin_cases i; simp [s₀]) hEle hUhat hV₀ hMV hMtU
    (fun i ↦ by fin_cases i; simp [s₀]) 2
  rw [Finset.Icc_self, Finset.sum_singleton, hEnorm] at hb1
  rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by decide), ← add_assoc,
    hEnorm] at hb2
  refine ⟨hU₀, hV₀, hUhat, hEnorm, hEle, fun h0 ↦ ?_, fun h0 ↦ ?_, hb1, hb2⟩
  · have h := congrFun (congrFun h0 1) 0
    rw [leftSingularSeriesTerm_one, hPU, hA1t] at h
    simp [E] at h
  · have h := congrFun (congrFun (h0.symm.trans
        (leftSingularSeriesTerm_two U₀ V₀ s₀ E)) 0) 0
    rw [hPU, hPV, hA1, hDU2, hDV2] at h
    simp only [E, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.zero_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h
    norm_num at h

/-- Sharpness witness on `2 × 2` matrices: when `E = diag(-1, 1)` violates `spectralNorm E ≤ Δ / 4`
for `Δ = 1`, both `S₁(E)` and `S₂(E)` vanish while `spectralNorm (Uhat * Uhatᵀ - U₀ * U₀ᵀ) = 1`. -/
theorem xia_singular_rect_sharpness_witness :
    let U₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let V₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let s₀ : Fin 1 → ℝ := ![1]
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 0], ![0, 1]]
    let Uhat : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    U₀ᵀ * U₀ = 1 ∧ V₀ᵀ * V₀ = 1 ∧ Uhatᵀ * Uhat = 1 ∧ spectralNorm E = 1 ∧
      IsTopLeftSingularBasis (U₀ * Matrix.diagonal s₀ * V₀ᵀ + E) 1 Uhat ∧
      leftSingularSeriesTerm U₀ V₀ s₀ E 1 = 0 ∧
      leftSingularSeriesTerm U₀ V₀ s₀ E 2 = 0 ∧
      spectralNorm (Uhat * Uhatᵀ -
          (U₀ * U₀ᵀ + leftSingularSeriesTerm U₀ V₀ s₀ E 1 +
            leftSingularSeriesTerm U₀ V₀ s₀ E 2)) = 1 := by
  intro U₀ V₀ s₀ E Uhat
  have hU₀ : U₀ᵀ * U₀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [U₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hUhat : Uhatᵀ * Uhat = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Uhat, Matrix.mul_apply, Fin.sum_univ_two]
  have hEnorm : spectralNorm E = 1 := by
    have h1 : spectralNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      refine le_antisymm ((spectralNorm_le_iff zero_le_one).mpr fun x ↦ by
        have hx : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x = x := by ext i; simp
        rw [hx, one_mul]) ?_
      have hx := norm_toEuclideanLin_le_spectralNorm (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (PiLp.single 2 (0 : Fin 2) (1 : ℝ))
      have hx1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin
          (PiLp.single 2 (0 : Fin 2) (1 : ℝ)) = PiLp.single 2 (0 : Fin 2) (1 : ℝ) := by
        ext i; simp
      simpa [hx1, PiLp.norm_single] using hx
    have hsq : Eᵀ * E = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply, Fin.sum_univ_two]
    have h2 : spectralNorm E ^ 2 = 1 ^ 2 := by
      rw [← spectralNorm_transpose_mul_self, hsq, h1]; ring
    exact (sq_eq_sq₀ (spectralNorm_nonneg E) zero_le_one).mp h2
  have hPU : 1 - U₀ * U₀ᵀ = Matrix.of ![![0, 0], ![0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U₀, vecHead, Function.swap]
  have hA1 : U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹) * U₀ᵀ = Matrix.of ![![1, 0], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U₀, s₀, vecHead, Function.swap]
  have hDU2 : U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ 2) * U₀ᵀ =
      Matrix.of ![![1, 0], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U₀, s₀, vecHead, Function.swap]
  have hM : U₀ * Matrix.diagonal s₀ * V₀ᵀ + E = Uhat * Uhatᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U₀, V₀, s₀, E, Uhat, Matrix.vecMul, dotProduct, vecHead, Function.swap]
  have hUhat_orth : Uhat.IsOrthonormalCols := isOrthonormalCols_iff.mpr hUhat
  have hMrank : (U₀ * Matrix.diagonal s₀ * V₀ᵀ + E).rank = 1 := by
    rw [hM, hUhat_orth.rank_mul_left, Matrix.rank_transpose, hUhat_orth.rank_eq_card,
      Fintype.card_fin]
  have htop : IsTopLeftSingularBasis (U₀ * Matrix.diagonal s₀ * V₀ᵀ + E) 1 Uhat := by
    rw [isTopLeftSingularBasis_iff_of_rank_eq hMrank]
    refine ⟨hUhat_orth, ?_⟩
    rw [hM, Matrix.mul_assoc, ← Matrix.mul_assoc Uhatᵀ, hUhat, Matrix.one_mul]
  have hS1 : leftSingularSeriesTerm U₀ V₀ s₀ E 1 = 0 := by
    rw [leftSingularSeriesTerm_one]
    change (1 - U₀ * U₀ᵀ) * E * (U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹) * U₀ᵀ) +
      ((1 - U₀ * U₀ᵀ) * E * (U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹) * U₀ᵀ))ᵀ = 0
    rw [hPU, hA1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [E]
  have hS2 : leftSingularSeriesTerm U₀ V₀ s₀ E 2 = 0 := by
    rw [leftSingularSeriesTerm_two]
    change (U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ 2) * U₀ᵀ) * E * (1 - U₀ * U₀ᵀ) * Eᵀ *
          (1 - U₀ * U₀ᵀ) +
        (1 - U₀ * U₀ᵀ) * E * (U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ 2) * U₀ᵀ) * Eᵀ *
          (1 - U₀ * U₀ᵀ) +
        (1 - U₀ * U₀ᵀ) * E * (1 - U₀ * U₀ᵀ) * Eᵀ *
          (U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹ ^ 2) * U₀ᵀ) -
        (U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹) * U₀ᵀ) * Eᵀ *
          (U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹) * U₀ᵀ) * Eᵀ * (1 - U₀ * U₀ᵀ) -
        (U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹) * U₀ᵀ) * Eᵀ * (1 - U₀ * U₀ᵀ) * E *
          (U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹) * U₀ᵀ)ᵀ -
        (1 - U₀ * U₀ᵀ) * E * (U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹) * U₀ᵀ)ᵀ * E *
          (U₀ * Matrix.diagonal (fun i ↦ (s₀ i)⁻¹) * U₀ᵀ)ᵀ = 0
    rw [hPU, hA1, hDU2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [E, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.zero_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> norm_num
  refine ⟨hU₀, hU₀, hUhat, hEnorm, htop, hS1, hS2, ?_⟩
  rw [hS1, hS2, add_zero, add_zero, show Uhat * Uhatᵀ - U₀ * U₀ᵀ = E by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U₀, Uhat, E, vecHead, Function.swap]]
  exact hEnorm

end RectangularWitnesses
end Matrix
