module

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.CompressedSparseRow
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Van Loan–Pitsianis Rearrangement and Nearest Kronecker Product Approximation

This module develops the Frobenius-norm nearest Kronecker product approximation framework of Van
Loan and Pitsianis (1993):

1. **Rearrangement equivalence (`Matrix.rearrangeEquiv`, `Matrix.rearrange`)**:
   the linear isomorphism sending `M : Matrix (n₁ × m₁) (n₂ × m₂) R` to
   `Matrix (n₂ × n₁) (m₂ × m₁) R` via `(j, i), (l, k) ↦ M (i, k) (j, l)`, mapping
   `Y ⊗ₖ Z` to the rank-one outer product `vecMulVec Y.vec Z.vec` and preserving the Frobenius
   inner product and Frobenius norm.
2. **Kronecker SVD approximation and Eckart–Young optimality**:
   via the ordered thin SVD of the rearranged matrix, `Matrix` admits an orthogonal Frobenius
   Kronecker expansion `M = ∑ k, σ k • (U k ⊗ₖ V k)` whose rank-`q` truncation achieves squared
   Frobenius error `∑_{k ≥ q} σ k ^ 2` and globally minimizes `‖M - ∑ s, Y s ⊗ₖ Z s‖_F` over
   all Kronecker rank-`≤ q` sums.
3. **Van Loan–Pitsianis structure preservation (Theorems 5.1, 5.3, and 5.8)**:
   block-bandedness (`Matrix.IsBlockBanded`) and blockwise bandedness
   (`Matrix.IsBlockwiseBanded`), together with constructive proofs that any entrywise nonnegative
   matrix admits an entrywise nonnegative nearest Kronecker product `(Y, Z)`, any entrywise
   nonnegative SPD matrix admits an entrywise nonnegative SPD nearest Kronecker product, and
   block-bandedness (with banded blocks) passes directly to `Y` (and `Z`), with a concrete
   `Fin 2 × Fin 3` witness showing block-bandedness alone does not bound the bandwidth of `Z`.

## Main declarations

- `Matrix.rearrangeEquiv`, `Matrix.rearrange`, `Matrix.rearrange_kronecker`,
  `Matrix.rearrange_sum_kronecker`, `Matrix.frobenius_inner_rearrange`,
  `Matrix.frobenius_norm_rearrange`.
- `Matrix.exists_kroneckerSVD_approx`.
- `Matrix.IsBlockBanded`, `Matrix.IsBlockwiseBanded`,
  `Matrix.kronecker_isBlockBanded_of_hasRectBandwidth`,
  `Matrix.kronecker_isBlockwiseBanded_of_hasRectBandwidth`.
- `Matrix.exists_nonneg_nearestKronecker`,
  `Matrix.exists_nonneg_posDef_blockBanded_nearestKronecker`,
  `Matrix.exists_posDef_nearestKronecker`, `Matrix.exists_nonneg_posDef_banded_nearestKronecker`,
  `Matrix.exists_blockBanded_posDef_dense_nearestKronecker_fin_two_three`.
-/

public section

open scoped InnerProductSpace Kronecker Matrix

namespace Matrix

/-! ### 1. Van Loan–Pitsianis Rearrangement Equivalence -/

section Rearrange

variable {R n₁ n₂ m₁ m₂ : Type*}

/-- The Van Loan–Pitsianis rearrangement `R`-linear equivalence sending a block matrix
`M : Matrix (n₁ × m₁) (n₂ × m₂) R` to `Matrix (n₂ × n₁) (m₂ × m₁) R` via
`(j, i), (l, k) ↦ M (i, k) (j, l)`, flattening the `(i, j)`-th `m₁ × m₂` block into the `(j, i)`-th
row in column-major vectorization order. -/
@[expose] def rearrangeEquiv (R n₁ n₂ m₁ m₂ : Type*) [Semiring R] :
    Matrix (n₁ × m₁) (n₂ × m₂) R ≃ₗ[R] Matrix (n₂ × n₁) (m₂ × m₁) R where
  toFun M := Matrix.of fun ji lk ↦ M (ji.2, lk.2) (ji.1, lk.1)
  invFun A := Matrix.of fun ik jl ↦ A (jl.1, ik.1) (jl.2, ik.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Unfolded definition of `Matrix.rearrangeEquiv`. -/
theorem rearrangeEquiv_def [Semiring R] (M : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    rearrangeEquiv R n₁ n₂ m₁ m₂ M = Matrix.of fun ji lk ↦ M (ji.2, lk.2) (ji.1, lk.1) := rfl

@[simp, grind =]
theorem rearrangeEquiv_apply [Semiring R] (M : Matrix (n₁ × m₁) (n₂ × m₂) R)
    (ji : n₂ × n₁) (lk : m₂ × m₁) :
    rearrangeEquiv R n₁ n₂ m₁ m₂ M ji lk = M (ji.2, lk.2) (ji.1, lk.1) := rfl

@[simp, grind =]
theorem rearrangeEquiv_symm_apply [Semiring R] (A : Matrix (n₂ × n₁) (m₂ × m₁) R)
    (ik : n₁ × m₁) (jl : n₂ × m₂) :
    (rearrangeEquiv R n₁ n₂ m₁ m₂).symm A ik jl = A (jl.1, ik.1) (jl.2, ik.2) := rfl

/-- The Van Loan–Pitsianis rearrangement map `M ↦ rearrangeEquiv R n₁ n₂ m₁ m₂ M`. -/
@[expose] def rearrange [Semiring R] (M : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    Matrix (n₂ × n₁) (m₂ × m₁) R :=
  rearrangeEquiv R n₁ n₂ m₁ m₂ M

/-- Definitional expansion of `Matrix.rearrange`. -/
theorem rearrange_def [Semiring R] (M : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    rearrange M = Matrix.of fun ji lk ↦ M (ji.2, lk.2) (ji.1, lk.1) := rfl

@[simp, grind =]
theorem rearrange_apply [Semiring R] (M : Matrix (n₁ × m₁) (n₂ × m₂) R)
    (ji : n₂ × n₁) (lk : m₂ × m₁) :
    rearrange M ji lk = M (ji.2, lk.2) (ji.1, lk.1) := rfl

@[simp, grind =]
theorem rearrange_zero [Semiring R] :
    rearrange (0 : Matrix (n₁ × m₁) (n₂ × m₂) R) = 0 := rfl

@[simp, grind =]
theorem rearrange_add [Semiring R] (M N : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    rearrange (M + N) = rearrange M + rearrange N := rfl

@[simp, grind =]
theorem rearrange_sub {G : Type*} [Ring G] (M N : Matrix (n₁ × m₁) (n₂ × m₂) G) :
    rearrange (M - N) = rearrange M - rearrange N := by
  ext ji lk; simp [rearrange_apply]

@[simp, grind =]
theorem rearrange_smul [Semiring R] (c : R) (M : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    rearrange (c • M) = c • rearrange M := rfl

/-- Fundamental Van Loan–Pitsianis rearrangement identity: `rearrange (Y ⊗ₖ Z) = Y.vec *ᵥ Z.vecᵀ`
(`vecMulVec Y.vec Z.vec`). -/
@[simp, grind =]
theorem rearrange_kronecker [Semiring R] (Y : Matrix n₁ n₂ R) (Z : Matrix m₁ m₂ R) :
    rearrange (Y ⊗ₖ Z) = vecMulVec Y.vec Z.vec := by
  ext ⟨j, i⟩ ⟨l, k⟩
  rfl

/-- Rearrangement maps a finite sum of Kronecker products `∑ s, Y s ⊗ₖ Z s` to the sum of rank-one
outer products `∑ s, vecMulVec (Y s).vec (Z s).vec`. -/
theorem rearrange_sum_kronecker {ι : Type*} [Semiring R] (s : Finset ι)
    (Y : ι → Matrix n₁ n₂ R) (Z : ι → Matrix m₁ m₂ R) :
    rearrange (∑ k ∈ s, Y k ⊗ₖ Z k) = ∑ k ∈ s, vecMulVec (Y k).vec (Z k).vec := by
  change rearrangeEquiv R n₁ n₂ m₁ m₂ (∑ k ∈ s, Y k ⊗ₖ Z k) =
    ∑ k ∈ s, vecMulVec (Y k).vec (Z k).vec
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ rearrange_kronecker (Y k) (Z k)

/-- Factor-matrix outer product form of `rearrange (∑ k, Y k ⊗ₖ Z k) = V_Y * V_Zᵀ` over a
commutative semiring. -/
theorem rearrange_sum_kronecker_eq_mul_transpose {ι : Type*} [Fintype ι] [CommSemiring R]
    (Y : ι → Matrix n₁ n₂ R) (Z : ι → Matrix m₁ m₂ R) :
    rearrange (∑ k, Y k ⊗ₖ Z k) =
      (Matrix.of fun p k ↦ (Y k).vec p) * (Matrix.of fun q k ↦ (Z k).vec q)ᵀ := by
  rw [rearrange_sum_kronecker]
  ext p q
  simp [Matrix.sum_apply, Matrix.mul_apply, vecMulVec_apply]

end Rearrange

section RearrangeFrobenius

open scoped Matrix.Norms.Frobenius

variable {𝕜 n₁ n₂ m₁ m₂ : Type*} [RCLike 𝕜]
  [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂]

private def rearrangeIndexEquiv (n₁ n₂ m₁ m₂ : Type*) :
    (n₂ × n₁) × (m₂ × m₁) ≃ (n₁ × m₁) × (n₂ × m₂) where
  toFun p := ((p.1.2, p.2.2), (p.1.1, p.2.1))
  invFun q := ((q.2.1, q.1.1), (q.2.2, q.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Rearrangement is an exact Frobenius inner-product isometry over `ℝ` or `ℂ`. -/
theorem frobenius_inner_rearrange (M N : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) :
    ⟪rearrange M, rearrange N⟫_𝕜 = ⟪M, N⟫_𝕜 := by
  rw [frobenius_inner_eq_sum_conj_mul, frobenius_inner_eq_sum_conj_mul]
  simp only [← RCLike.star_def]
  let e := rearrangeIndexEquiv n₁ n₂ m₁ m₂
  have h1 : (∑ i : n₂ × n₁, ∑ j : m₂ × m₁, star (rearrange M i j) * rearrange N i j) =
      ∑ p : (n₂ × n₁) × (m₂ × m₁), star (M (e p).1 (e p).2) * N (e p).1 (e p).2 :=
    (Fintype.sum_prod_type
      (fun p : (n₂ × n₁) × (m₂ × m₁) ↦ star (M (e p).1 (e p).2) * N (e p).1 (e p).2)).symm
  have h2 : (∑ i : n₁ × m₁, ∑ j : n₂ × m₂, star (M i j) * N i j) =
      ∑ q : (n₁ × m₁) × (n₂ × m₂), star (M q.1 q.2) * N q.1 q.2 :=
    (Fintype.sum_prod_type (fun q : (n₁ × m₁) × (n₂ × m₂) ↦ star (M q.1 q.2) * N q.1 q.2)).symm
  rw [h1, h2]
  exact e.sum_comp fun q ↦ star (M q.1 q.2) * N q.1 q.2

/-- Rearrangement preserves the Frobenius norm over `ℝ` or `ℂ`. -/
@[simp, grind =]
theorem frobenius_norm_rearrange (M : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) :
    ‖rearrange M‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), norm_sq_eq_re_inner (𝕜 := 𝕜), frobenius_inner_rearrange]

/-- Equivalence `‖M - ∑ k, Y k ⊗ₖ Z k‖_F = ‖rearrange M - ∑ k, vecMulVec (Y k).vec (Z k).vec‖_F`.
-/
theorem frobenius_norm_sub_sum_kronecker {ι : Type*} (s : Finset ι)
    (M : Matrix (n₁ × m₁) (n₂ × m₂) 𝕜) (Y : ι → Matrix n₁ n₂ 𝕜) (Z : ι → Matrix m₁ m₂ 𝕜) :
    ‖M - ∑ k ∈ s, Y k ⊗ₖ Z k‖ =
      ‖rearrange M - ∑ k ∈ s, vecMulVec (Y k).vec (Z k).vec‖ := by
  rw [← frobenius_norm_rearrange (M - ∑ k ∈ s, Y k ⊗ₖ Z k), rearrange_sub,
    rearrange_sum_kronecker]

end RearrangeFrobenius

/-! ### 2. Kronecker SVD Expansion, Truncation Error, and Eckart–Young Optimality -/

section KroneckerSVD

open scoped Matrix.Norms.Frobenius

private lemma frobenius_inner_eq_dotProduct_vec {m n : Type*} [Fintype m] [Fintype n]
    (X Y : Matrix m n ℝ) : ⟪X, Y⟫_ℝ = X.vec ⬝ᵥ Y.vec := by
  rw [frobenius_real_inner_eq_sum_mul, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]; rfl

private lemma frobenius_inner_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (X Y : Matrix m n ℝ) : ⟪X, c • Y⟫_ℝ = c * ⟪X, Y⟫_ℝ := by
  rw [real_inner_comm, frobenius_inner_smul_left, conj_trivial, real_inner_comm]

private noncomputable def reindexPairEquiv (α β : Type*) [Fintype α] [Fintype β] :
    α × β ≃ Fin (Fintype.card α * Fintype.card β) :=
  ((Fintype.equivFin α).prodCongr (Fintype.equivFin β)).trans finProdFinEquiv

private lemma frobenius_inner_submatrix_equiv {α₁ β₁ α₂ β₂ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    (e₁ : α₁ ≃ α₂) (e₂ : β₁ ≃ β₂) (A B : Matrix α₂ β₂ 𝕜) :
    ⟪A.submatrix e₁ e₂, B.submatrix e₁ e₂⟫_𝕜 = ⟪A, B⟫_𝕜 := by
  rw [frobenius_inner_eq_sum_conj_mul, frobenius_inner_eq_sum_conj_mul]
  simp only [submatrix_apply]
  refine Fintype.sum_equiv e₁ _ _ fun i ↦ ?_
  exact Fintype.sum_equiv e₂ _ _ fun j ↦ rfl

private lemma frobenius_norm_submatrix_equiv {α₁ β₁ α₂ β₂ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    (e₁ : α₁ ≃ α₂) (e₂ : β₁ ≃ β₂) (A : Matrix α₂ β₂ 𝕜) :
    ‖A.submatrix e₁ e₂‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), norm_sq_eq_re_inner (𝕜 := 𝕜), frobenius_inner_submatrix_equiv]

private lemma rank_sum_vecMulVec_le {ι α β : Type*} [Fintype β]
    (s : Finset ι) (u : ι → α → ℝ) (v : ι → β → ℝ) :
    (∑ k ∈ s, vecMulVec (u k) (v k)).rank ≤ s.card := by
  classical
  have hle : LinearMap.range (∑ k ∈ s, vecMulVec (u k) (v k)).mulVecLin ≤
      Submodule.span ℝ (↑(s.image u) : Set (α → ℝ)) := by
    rintro _ ⟨w, rfl⟩
    rw [coe_mulVecLin, sum_mulVec]
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    have hmul : vecMulVec (u k) (v k) *ᵥ w = (v k ⬝ᵥ w) • u k := by
      ext i
      simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem u hk))
  rw [Matrix.rank]
  calc Module.finrank ℝ (LinearMap.range (∑ k ∈ s, vecMulVec (u k) (v k)).mulVecLin)
      ≤ Module.finrank ℝ (Submodule.span ℝ (↑(s.image u) : Set (α → ℝ))) :=
          Submodule.finrank_mono hle
    _ ≤ (s.image u).card := finrank_span_finset_le_card (s.image u)
    _ ≤ s.card := Finset.card_image_le

/-- **Kronecker SVD decomposition and Eckart–Young optimality**: every real block matrix
`M : Matrix (n₁ × m₁) (n₂ × m₂) ℝ` admits an orthogonal Kronecker rank decomposition
`M = ∑ k, σ k • (U k ⊗ₖ V k)` with `σ` antitone nonnegative, `⟪U i, U j⟫_ℝ = δ_{ij}`,
`⟪V i, V j⟫_ℝ = δ_{ij}`, and `⟪M, U i ⊗ₖ V i⟫_ℝ = σ i`, whose rank-`q` truncation
`P_q = ∑ k with k.1 < q, σ k • (U k ⊗ₖ V k)` satisfies `‖M - P_q‖_F ^ 2 = ∑_{k ≥ q} σ_k ^ 2`
and minimizes `‖M - ∑ s, Y s ⊗ₖ Z s‖_F` over all Kronecker sums of at most `q` terms. -/
theorem exists_kroneckerSVD_approx {n₁ n₂ m₁ m₂ : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂]
    (M : Matrix (n₁ × m₁) (n₂ × m₂) ℝ) :
    let r := min (Fintype.card n₂ * Fintype.card n₁) (Fintype.card m₂ * Fintype.card m₁)
    ∃ (σ : Fin r → ℝ) (U : Fin r → Matrix n₁ n₂ ℝ) (V : Fin r → Matrix m₁ m₂ ℝ),
      (∀ k, 0 ≤ σ k) ∧ Antitone σ ∧
      (∀ i j, ⟪U i, U j⟫_ℝ = if i = j then 1 else 0) ∧
      (∀ i j, ⟪V i, V j⟫_ℝ = if i = j then 1 else 0) ∧
      (∀ k, ⟪M, U k ⊗ₖ V k⟫_ℝ = σ k) ∧
      M = ∑ k, σ k • (U k ⊗ₖ V k) ∧
      ∀ (q : ℕ),
        let P := ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ (k : ℕ) < q), σ k • (U k ⊗ₖ V k)
        ‖M - P‖ ^ 2 = ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ q ≤ (k : ℕ)), σ k ^ 2 ∧
        ∀ (ι : Type*) (s : Finset ι), s.card ≤ q →
          ∀ (Y : ι → Matrix n₁ n₂ ℝ) (Z : ι → Matrix m₁ m₂ ℝ),
            ‖M - P‖ ≤ ‖M - ∑ t ∈ s, Y t ⊗ₖ Z t‖ := by
  classical
  intro r
  let e₁ : Fin (Fintype.card n₂ * Fintype.card n₁) ≃ n₂ × n₁ :=
    (reindexPairEquiv n₂ n₁).symm
  let e₂ : Fin (Fintype.card m₂ * Fintype.card m₁) ≃ m₂ × m₁ :=
    (reindexPairEquiv m₂ m₁).symm
  let R : Matrix (Fin (Fintype.card n₂ * Fintype.card n₁))
      (Fin (Fintype.card m₂ * Fintype.card m₁)) ℝ :=
    (rearrange M).submatrix e₁ e₂
  let D := R.canonicalThinSVD
  have hD := R.isOrderedThinSVD_canonicalThinSVD
  let unvecY : (Fin (Fintype.card n₂ * Fintype.card n₁) → ℝ) → Matrix n₁ n₂ ℝ :=
    fun u ↦ (vecLinearEquiv ℝ n₁ n₂).symm (u ∘ e₁.symm)
  let unvecZ : (Fin (Fintype.card m₂ * Fintype.card m₁) → ℝ) → Matrix m₁ m₂ ℝ :=
    fun v ↦ (vecLinearEquiv ℝ m₁ m₂).symm (v ∘ e₂.symm)
  let U : Fin r → Matrix n₁ n₂ ℝ := fun k ↦ unvecY fun a ↦ D.U a k
  let V : Fin r → Matrix m₁ m₂ ℝ := fun k ↦ unvecZ fun b ↦ D.V b k
  have hUvec : ∀ k, (U k).vec = (fun a ↦ D.U a k) ∘ e₁.symm := fun k ↦ by
    dsimp only [U, unvecY]
    rw [← coe_vecLinearEquiv]
    exact (vecLinearEquiv ℝ n₁ n₂).apply_symm_apply _
  have hVvec : ∀ k, (V k).vec = (fun b ↦ D.V b k) ∘ e₂.symm := fun k ↦ by
    dsimp only [V, unvecZ]
    rw [← coe_vecLinearEquiv]
    exact (vecLinearEquiv ℝ m₁ m₂).apply_symm_apply _
  have hU_ortho : ∀ i j, ⟪U i, U j⟫_ℝ = if i = j then 1 else 0 := fun i j ↦ by
    rw [frobenius_inner_eq_dotProduct_vec, hUvec i, hUvec j]
    have hsum : (fun a ↦ D.U a i) ∘ e₁.symm ⬝ᵥ (fun a ↦ D.U a j) ∘ e₁.symm =
        (fun a ↦ D.U a i) ⬝ᵥ (fun a ↦ D.U a j) := by
      rw [dotProduct, dotProduct]
      exact Equiv.sum_comp e₁.symm fun a ↦ D.U a i * D.U a j
    rw [hsum, hD.1.dotProduct_col_U i j]
  have hV_ortho : ∀ i j, ⟪V i, V j⟫_ℝ = if i = j then 1 else 0 := fun i j ↦ by
    rw [frobenius_inner_eq_dotProduct_vec, hVvec i, hVvec j]
    have hsum : (fun b ↦ D.V b i) ∘ e₂.symm ⬝ᵥ (fun b ↦ D.V b j) ∘ e₂.symm =
        (fun b ↦ D.V b i) ⬝ᵥ (fun b ↦ D.V b j) := by
      rw [dotProduct, dotProduct]
      exact Equiv.sum_comp e₂.symm fun b ↦ D.V b i * D.V b j
    rw [hsum, hD.1.dotProduct_col_V i j]
  have hre_UV : ∀ k : Fin r, (rearrange (U k ⊗ₖ V k)).submatrix e₁ e₂ =
      vecMulVec (fun a ↦ D.U a k) (fun b ↦ D.V b k) := fun k ↦ by
    ext a b
    simp only [submatrix_apply, rearrange_kronecker, vecMulVec_apply, hUvec, hVvec,
      Function.comp_apply, Equiv.symm_apply_apply]
  have hM_sum : M = ∑ k, D.s k • (U k ⊗ₖ V k) := by
    suffices hsub : R = (rearrange (∑ k : Fin r, D.s k • (U k ⊗ₖ V k))).submatrix e₁ e₂ by
      refine (rearrangeEquiv ℝ n₁ n₂ m₁ m₂).injective ?_
      change M.rearrange = rearrange (∑ k : Fin r, D.s k • (U k ⊗ₖ V k))
      ext p q
      have hpq := congr_fun₂ hsub (e₁.symm p) (e₂.symm q)
      simpa only [R, submatrix_apply, Equiv.apply_symm_apply] using hpq
    rw [hD.1.eq_sum_smul_vecMulVec]
    ext a b
    simp only [submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    change ∑ k : Fin r, D.s k * vecMulVec (fun x ↦ D.U x k) (fun y ↦ D.V y k) a b =
      rearrange (∑ k : Fin r, D.s k • (U k ⊗ₖ V k)) (e₁ a) (e₂ b)
    have hre : rearrange (∑ k : Fin r, D.s k • (U k ⊗ₖ V k)) =
        ∑ k : Fin r, D.s k • rearrange (U k ⊗ₖ V k) := by
      change rearrangeEquiv ℝ n₁ n₂ m₁ m₂ (∑ k : Fin r, D.s k • (U k ⊗ₖ V k)) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hre, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, ← submatrix_apply (rearrange (U k ⊗ₖ V k)) e₁ e₂ a b,
      hre_UV k]
  have hinner_M : ∀ k, ⟪M, U k ⊗ₖ V k⟫_ℝ = D.s k := fun k ↦ by
    conv_lhs => rw [hM_sum, sum_inner]
    have hterm : ∀ i : Fin r, ⟪D.s i • (U i ⊗ₖ V i), U k ⊗ₖ V k⟫_ℝ =
        if i = k then D.s k else 0 := fun i ↦ by
      rw [← frobenius_inner_rearrange (D.s i • (U i ⊗ₖ V i)) (U k ⊗ₖ V k), rearrange_smul,
        frobenius_inner_smul_left, conj_trivial, rearrange_kronecker, rearrange_kronecker]
      have hdot : ⟪vecMulVec (U i).vec (V i).vec, vecMulVec (U k).vec (V k).vec⟫_ℝ =
          ⟪U i, U k⟫_ℝ * ⟪V i, V k⟫_ℝ := by
        rw [frobenius_real_inner_eq_sum_mul, frobenius_inner_eq_dotProduct_vec,
          frobenius_inner_eq_dotProduct_vec, dotProduct, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [vecMulVec_apply]; ring
      rw [hdot, hU_ortho i k, hV_ortho i k]
      split_ifs with h
      · subst h; simp
      · simp
    simp [hterm, Finset.sum_ite_eq']
  refine ⟨D.s, U, V, hD.1.2.2.1, hD.2, hU_ortho, hV_ortho, hinner_M, hM_sum, fun q ↦ ?_⟩
  intro P
  have hR_sub : (rearrange (M - P)).submatrix e₁ e₂ =
      ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ q ≤ (k : ℕ)),
        D.s k • vecMulVec (fun a ↦ D.U a k) (fun b ↦ D.V b k) := by
    have hMP : M - P = ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ q ≤ (k : ℕ)),
        D.s k • (U k ⊗ₖ V k) := by
      conv_lhs => rw [hM_sum]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin r ↦ (k : ℕ) < q)
        (fun k ↦ D.s k • (U k ⊗ₖ V k))]
      have hnot : Finset.univ.filter (fun k : Fin r ↦ ¬ ((k : ℕ) < q)) =
          Finset.univ.filter (fun k : Fin r ↦ q ≤ (k : ℕ)) := by
        ext k; simp
      have hP_def : ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ (k : ℕ) < q),
          D.s k • (U k ⊗ₖ V k) = P := rfl
      rw [hnot, hP_def]
      exact add_sub_cancel_left P _
    rw [hMP]
    ext a b
    have hre : rearrange (∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ q ≤ (k : ℕ)),
        D.s k • (U k ⊗ₖ V k)) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ q ≤ (k : ℕ)),
          D.s k • rearrange (U k ⊗ₖ V k) := by
      change rearrangeEquiv ℝ n₁ n₂ m₁ m₂ _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    simp only [submatrix_apply, hre, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← submatrix_apply (rearrange (U k ⊗ₖ V k)) e₁ e₂ a b, hre_UV k]
  have hnorm_P : ‖M - P‖ ^ 2 =
      ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ q ≤ (k : ℕ)), D.s k ^ 2 := by
    rw [← frobenius_norm_rearrange (M - P),
      ← frobenius_norm_submatrix_equiv e₁ e₂ (rearrange (M - P)), hR_sub]
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, sum_inner]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [inner_sum]
    have hterm : ∀ j ∈ Finset.univ.filter (fun k : Fin r ↦ q ≤ (k : ℕ)),
        ⟪D.s k • vecMulVec (fun a ↦ D.U a k) (fun b ↦ D.V b k),
          D.s j • vecMulVec (fun a ↦ D.U a j) (fun b ↦ D.V b j)⟫_ℝ =
          if j = k then D.s k ^ 2 else 0 := fun j _ ↦ by
      rw [frobenius_inner_smul_left, frobenius_inner_smul_right, conj_trivial]
      have hdot : ⟪vecMulVec (fun a ↦ D.U a k) (fun b ↦ D.V b k),
          vecMulVec (fun a ↦ D.U a j) (fun b ↦ D.V b j)⟫_ℝ =
          ((fun a ↦ D.U a k) ⬝ᵥ (fun a ↦ D.U a j)) *
            ((fun b ↦ D.V b k) ⬝ᵥ (fun b ↦ D.V b j)) := by
        rw [frobenius_real_inner_eq_sum_mul, dotProduct, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [vecMulVec_apply]; ring
      rw [hdot, hD.1.dotProduct_col_U k j, hD.1.dotProduct_col_V k j]
      by_cases hjk : j = k
      · subst hjk; simp [sq]
      · simp [hjk, Ne.symm hjk]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hk]
  refine ⟨hnorm_P, fun ι s hs Y Z ↦ ?_⟩
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [hnorm_P, frobenius_norm_sub_sum_kronecker,
    ← frobenius_norm_submatrix_equiv e₁ e₂ (rearrange M - ∑ t ∈ s, vecMulVec (Y t).vec (Z t).vec)]
  let B : Matrix (Fin (Fintype.card n₂ * Fintype.card n₁))
      (Fin (Fintype.card m₂ * Fintype.card m₁)) ℝ :=
    (∑ t ∈ s, vecMulVec (Y t).vec (Z t).vec).submatrix e₁ e₂
  have hB_eq : B = ∑ t ∈ s, vecMulVec ((Y t).vec ∘ e₁) ((Z t).vec ∘ e₂) := by
    ext a b
    simp [B, Matrix.sum_apply, vecMulVec_apply]
  have hB_rank : B.rank ≤ q := by
    rw [hB_eq]
    exact (rank_sum_vecMulVec_le s _ _).trans hs
  have hsub_eq : (rearrange M - ∑ t ∈ s, vecMulVec (Y t).vec (Z t).vec).submatrix e₁ e₂ = R - B :=
    rfl
  rw [hsub_eq]
  have hsing := sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le R hB_rank
  have hidx : (∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ q ≤ (k : ℕ)), D.s k ^ 2) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min (Fintype.card (Fin (Fintype.card m₂ *
        Fintype.card m₁))) (Fintype.card (Fin (Fintype.card n₂ * Fintype.card n₁)))) ↦
          q ≤ (j : ℕ)), (R.toEuclideanLin.singularValues j) ^ 2 := by
    let e_idx : Fin r ≃ Fin (min (Fintype.card (Fin (Fintype.card m₂ * Fintype.card m₁)))
        (Fintype.card (Fin (Fintype.card n₂ * Fintype.card n₁)))) :=
      finCongr (by simp only [r, Fintype.card_fin, min_comm])
    refine Finset.sum_bij (fun k _ ↦ e_idx k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, e_idx, finCongr_apply,
        Fin.val_cast] at hk ⊢
      exact hk
    · intro k₁ _ k₂ _ h
      exact e_idx.injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨e_idx.symm j, by simpa [e_idx] using hj, by simp⟩
    · intro k _
      have hs_eq : D.s k = (toEuclideanLin R).singularValues (k : ℕ) := hD.singularValues_eq k
      simpa only [e_idx, finCongr_apply, Fin.val_cast] using congrArg (· ^ 2) hs_eq
  exact hidx ▸ hsing

end KroneckerSVD

/-! ### 3. Block-Bandedness and Van Loan–Pitsianis Structure Preservation -/

section BlockBanded

variable {R : Type*} {n m : ℕ}

/-- Block-bandedness predicate on `Matrix (Fin n × Fin m) (Fin n × Fin m) R`: the `(i, j)`-th
`m × m` block vanishes whenever `p < |j - i|`. -/
@[expose] def IsBlockBanded [Zero R] (M : Matrix (Fin n × Fin m) (Fin n × Fin m) R) (p : ℕ) :
    Prop :=
  ∀ (i j : Fin n), p < Int.natAbs ((j : ℤ) - (i : ℤ)) → ∀ (k l : Fin m), M (i, k) (j, l) = 0

/-- Definitional unfolding of `Matrix.IsBlockBanded`. -/
theorem isBlockBanded_def [Zero R] (M : Matrix (Fin n × Fin m) (Fin n × Fin m) R) (p : ℕ) :
    M.IsBlockBanded p ↔
      ∀ (i j : Fin n), p < Int.natAbs ((j : ℤ) - (i : ℤ)) →
        ∀ (k l : Fin m), M (i, k) (j, l) = 0 := Iff.rfl

@[simp, grind =]
theorem isBlockBanded_iff [Zero R] (M : Matrix (Fin n × Fin m) (Fin n × Fin m) R) (p : ℕ) :
    M.IsBlockBanded p ↔
      ∀ (i j : Fin n), p < Int.natAbs ((j : ℤ) - (i : ℤ)) →
        ∀ (k l : Fin m), M (i, k) (j, l) = 0 := Iff.rfl

/-- Blockwise bandedness predicate on `Matrix (Fin n × Fin m) (Fin n × Fin m) R`: every `m × m`
block `fun k l ↦ M (i, k) (j, l)` has symmetric bandwidth at most `q`. -/
@[expose] def IsBlockwiseBanded [Zero R] (M : Matrix (Fin n × Fin m) (Fin n × Fin m) R)
    (q : ℕ) : Prop :=
  ∀ (i j : Fin n), HasRectBandwidth (Matrix.of fun k l ↦ M (i, k) (j, l)) q

/-- Definitional unfolding of `Matrix.IsBlockwiseBanded`. -/
theorem isBlockwiseBanded_def [Zero R] (M : Matrix (Fin n × Fin m) (Fin n × Fin m) R) (q : ℕ) :
    M.IsBlockwiseBanded q ↔
      ∀ (i j : Fin n) (k l : Fin m), q < Int.natAbs ((l : ℤ) - (k : ℤ)) → M (i, k) (j, l) = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isBlockwiseBanded_iff [Zero R] (M : Matrix (Fin n × Fin m) (Fin n × Fin m) R) (q : ℕ) :
    M.IsBlockwiseBanded q ↔
      ∀ (i j : Fin n) (k l : Fin m), q < Int.natAbs ((l : ℤ) - (k : ℤ)) → M (i, k) (j, l) = 0 :=
  Iff.rfl

theorem isBlockwiseBanded_iff_rectBandwidth [Zero R]
    (M : Matrix (Fin n × Fin m) (Fin n × Fin m) R) (q : ℕ) :
    M.IsBlockwiseBanded q ↔
      ∀ (i j : Fin n), (Matrix.of fun k l ↦ M (i, k) (j, l)).rectBandwidth ≤ q := by
  simp only [isBlockwiseBanded_def, hasRectBandwidth_def, Matrix.of_apply,
    ← hasRectBandwidth_iff_rectBandwidth_le]

theorem isBlockBanded_zero [Zero R] (n m p : ℕ) :
    (0 : Matrix (Fin n × Fin m) (Fin n × Fin m) R).IsBlockBanded p := fun _ _ _ _ _ ↦ rfl

theorem isBlockwiseBanded_zero [Zero R] (n m q : ℕ) :
    (0 : Matrix (Fin n × Fin m) (Fin n × Fin m) R).IsBlockwiseBanded q := fun _ _ _ _ _ ↦ rfl

theorem IsBlockBanded.mono [Zero R] {M : Matrix (Fin n × Fin m) (Fin n × Fin m) R} {p₁ p₂ : ℕ}
    (hM : M.IsBlockBanded p₁) (hp : p₁ ≤ p₂) : M.IsBlockBanded p₂ :=
  fun i j hij k l ↦ hM i j (lt_of_le_of_lt hp hij) k l

theorem IsBlockwiseBanded.mono [Zero R] {M : Matrix (Fin n × Fin m) (Fin n × Fin m) R} {q₁ q₂ : ℕ}
    (hM : M.IsBlockwiseBanded q₁) (hq : q₁ ≤ q₂) : M.IsBlockwiseBanded q₂ :=
  fun i j k l hkl ↦ hM i j k l (lt_of_le_of_lt hq hkl)

theorem kronecker_isBlockBanded_of_hasRectBandwidth [Semiring R] {Y : Matrix (Fin n) (Fin n) R}
    {Z : Matrix (Fin m) (Fin m) R} {p : ℕ} (hY : Y.HasRectBandwidth p) :
    (Y ⊗ₖ Z).IsBlockBanded p := fun i j hij k l ↦ by
  simp only [kroneckerMap_apply, hY i j hij, zero_mul]

theorem kronecker_isBlockwiseBanded_of_hasRectBandwidth [Semiring R]
    {Y : Matrix (Fin n) (Fin n) R} {Z : Matrix (Fin m) (Fin m) R} {q : ℕ}
    (hZ : Z.HasRectBandwidth q) :
    (Y ⊗ₖ Z).IsBlockwiseBanded q := fun i j k l hkl ↦ by
  simp only [Matrix.of_apply, kroneckerMap_apply, hZ k l hkl, mul_zero]

end BlockBanded

section VanLoanPitsianis

open scoped Matrix.Norms.Frobenius

private lemma frobenius_inner_vecMulVec_eq_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (u₁ u₂ : α → ℝ) (v₁ v₂ : β → ℝ) :
    ⟪vecMulVec u₁ v₁, vecMulVec u₂ v₂⟫_ℝ = (u₁ ⬝ᵥ u₂) * (v₁ ⬝ᵥ v₂) := by
  rw [frobenius_real_inner_eq_sum_mul, dotProduct, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [vecMulVec_apply]; ring

private lemma frobenius_norm_sq_sub_rankOne {n₁ n₂ m₁ m₂ : ℕ}
    (M : Matrix (Fin n₁ × Fin m₁) (Fin n₂ × Fin m₂) ℝ)
    (Y : Matrix (Fin n₁) (Fin n₂) ℝ) (Z : Matrix (Fin m₁) (Fin m₂) ℝ) :
    ‖M - Y ⊗ₖ Z‖ ^ 2 = ‖M‖ ^ 2 - 2 * ⟪M, Y ⊗ₖ Z⟫_ℝ + ‖Y‖ ^ 2 * ‖Z‖ ^ 2 := by
  have hnorm : ‖Y ⊗ₖ Z‖ ^ 2 = ‖Y‖ ^ 2 * ‖Z‖ ^ 2 := by
    rw [← frobenius_norm_rearrange (Y ⊗ₖ Z), rearrange_kronecker, ← real_inner_self_eq_norm_sq,
      frobenius_inner_vecMulVec_eq_dotProduct, ← frobenius_inner_eq_dotProduct_vec,
      ← frobenius_inner_eq_dotProduct_vec, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  rw [norm_sub_sq_real, hnorm]

private lemma exists_nonneg_unit_maximizer {n₁ n₂ m₁ m₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (M : Matrix (Fin n₁ × Fin m₁) (Fin n₂ × Fin m₂) ℝ)
    (hnn : ∀ a b, 0 ≤ M a b) :
    ∃ (σ₁ : ℝ) (Y₀ : Matrix (Fin n₁) (Fin n₂) ℝ) (Z₀ : Matrix (Fin m₁) (Fin m₂) ℝ),
      0 ≤ σ₁ ∧ ‖Y₀‖ = 1 ∧ ‖Z₀‖ = 1 ∧ (∀ i j, 0 ≤ Y₀ i j) ∧ (∀ k l, 0 ≤ Z₀ k l) ∧
      ⟪M, Y₀ ⊗ₖ Z₀⟫_ℝ = σ₁ ∧
      (∀ (Y : Matrix (Fin n₁) (Fin n₂) ℝ) (Z : Matrix (Fin m₁) (Fin m₂) ℝ),
        ‖Y‖ = 1 → ‖Z‖ = 1 → ⟪M, Y ⊗ₖ Z⟫_ℝ ≤ σ₁) ∧
      (∀ (Y' : Matrix (Fin n₁) (Fin n₂) ℝ) (Z' : Matrix (Fin m₁) (Fin m₂) ℝ),
        ‖M‖ ^ 2 - σ₁ ^ 2 ≤ ‖M - Y' ⊗ₖ Z'‖ ^ 2) := by
  obtain ⟨σ, U, V, hσ_nn, hσ_anti, hU_orth, hV_orth, hinner, _, htrunc⟩ :=
    exists_kroneckerSVD_approx M
  let r := min (Fintype.card (Fin n₂) * Fintype.card (Fin n₁))
      (Fintype.card (Fin m₂) * Fintype.card (Fin m₁))
  have hr : 0 < r := by
    simp only [r, Fintype.card_fin]
    exact lt_min (mul_pos hn₂ hn₁) (mul_pos hm₂ hm₁)
  let i0 : Fin r := ⟨0, hr⟩
  let σ₁ := σ i0
  let Y₀ : Matrix (Fin n₁) (Fin n₂) ℝ := Matrix.of fun i j ↦ |U i0 i j|
  let Z₀ : Matrix (Fin m₁) (Fin m₂) ℝ := Matrix.of fun k l ↦ |V i0 k l|
  have hY₀_norm : ‖Y₀‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, frobenius_real_inner_eq_sum_mul]
    have hU_sq : ⟪U i0, U i0⟫_ℝ = 1 := by simpa using hU_orth i0 i0
    rw [frobenius_real_inner_eq_sum_mul] at hU_sq
    rw [← hU_sq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Y₀, abs_mul_abs_self]
  have hZ₀_norm : ‖Z₀‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, frobenius_real_inner_eq_sum_mul]
    have hV_sq : ⟪V i0, V i0⟫_ℝ = 1 := by simpa using hV_orth i0 i0
    rw [frobenius_real_inner_eq_sum_mul] at hV_sq
    rw [← hV_sq]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    simp [Z₀, abs_mul_abs_self]
  have hM_sq : ‖M‖ ^ 2 = ∑ k : Fin r, σ k ^ 2 := by
    have h0 := (htrunc 0).1
    simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, sub_zero, Nat.zero_le,
      Finset.filter_true] at h0
    exact h0
  have hlow : ∀ (Y' : Matrix (Fin n₁) (Fin n₂) ℝ) (Z' : Matrix (Fin m₁) (Fin m₂) ℝ),
      ‖M‖ ^ 2 - σ₁ ^ 2 ≤ ‖M - Y' ⊗ₖ Z'‖ ^ 2 := fun Y' Z' ↦ by
    have h1 := htrunc 1
    have hsplit : ∑ k : Fin r, σ k ^ 2 =
        σ i0 ^ 2 + ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ 1 ≤ (k : ℕ)), σ k ^ 2 := by
      have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : Fin r ↦ (k : ℕ) < 1) (fun k ↦ σ k ^ 2)).symm
      have hflt0 : Finset.univ.filter (fun k : Fin r ↦ (k : ℕ) < 1) = {i0} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, i0]
        constructor
        · intro hk; exact Fin.ext (Nat.lt_one_iff.mp hk)
        · intro hk; subst hk; exact Nat.zero_lt_one
      have hflt1 : Finset.univ.filter (fun k : Fin r ↦ ¬ ((k : ℕ) < 1)) =
          Finset.univ.filter (fun k : Fin r ↦ 1 ≤ (k : ℕ)) := by
        ext k; simp; omega
      rw [hflt0, hflt1, Finset.sum_singleton] at hpart
      exact hpart
    have hopt := h1.2 (Fin 1) {0} (by decide) (fun _ ↦ Y') (fun _ ↦ Z')
    simp only [Finset.sum_singleton] at hopt
    have hopt_sq := pow_le_pow_left₀ (norm_nonneg _) hopt 2
    rw [h1.1] at hopt_sq
    linarith
  have hupper : ∀ (Y : Matrix (Fin n₁) (Fin n₂) ℝ) (Z : Matrix (Fin m₁) (Fin m₂) ℝ),
      ‖Y‖ = 1 → ‖Z‖ = 1 → ⟪M, Y ⊗ₖ Z⟫_ℝ ≤ σ₁ := fun Y Z hY hZ ↦ by
    have hl := hlow (⟪M, Y ⊗ₖ Z⟫_ℝ • Y) Z
    rw [frobenius_norm_sq_sub_rankOne, hZ, one_pow, mul_one,
      norm_smul, Real.norm_eq_abs, hY, mul_one, sq_abs, smul_kronecker,
      frobenius_inner_smul_right] at hl
    have hsq : ⟪M, Y ⊗ₖ Z⟫_ℝ ^ 2 ≤ σ₁ ^ 2 := by linarith
    by_contra hlt
    push Not at hlt
    have hpos : 0 < ⟪M, Y ⊗ₖ Z⟫_ℝ := lt_of_le_of_lt (hσ_nn i0) hlt
    nlinarith [hσ_nn i0]
  have hge : σ₁ ≤ ⟪M, Y₀ ⊗ₖ Z₀⟫_ℝ := by
    calc σ₁ = ⟪M, U i0 ⊗ₖ V i0⟫_ℝ := (hinner i0).symm
      _ = ∑ ik : Fin n₁ × Fin m₁, ∑ jl : Fin n₂ × Fin m₂,
            M ik jl * (U i0 ik.1 jl.1 * V i0 ik.2 jl.2) := by
          rw [frobenius_real_inner_eq_sum_mul]
          refine Finset.sum_congr rfl fun ik _ ↦ Finset.sum_congr rfl fun jl _ ↦ ?_
          simp only [kroneckerMap_apply]
      _ ≤ ∑ ik : Fin n₁ × Fin m₁, ∑ jl : Fin n₂ × Fin m₂,
            M ik jl * (Y₀ ik.1 jl.1 * Z₀ ik.2 jl.2) := by
          refine Finset.sum_le_sum fun ik _ ↦ Finset.sum_le_sum fun jl _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (hnn ik jl)
          calc U i0 ik.1 jl.1 * V i0 ik.2 jl.2
              ≤ |U i0 ik.1 jl.1 * V i0 ik.2 jl.2| := le_abs_self _
            _ = Y₀ ik.1 jl.1 * Z₀ ik.2 jl.2 := by simp [Y₀, Z₀, abs_mul]
      _ = ⟪M, Y₀ ⊗ₖ Z₀⟫_ℝ := by
          rw [frobenius_real_inner_eq_sum_mul]
          refine Finset.sum_congr rfl fun ik _ ↦ Finset.sum_congr rfl fun jl _ ↦ ?_
          simp only [kroneckerMap_apply]
  have hEq : ⟪M, Y₀ ⊗ₖ Z₀⟫_ℝ = σ₁ :=
    le_antisymm (hupper Y₀ Z₀ hY₀_norm hZ₀_norm) hge
  exact ⟨σ₁, Y₀, Z₀, hσ_nn i0, hY₀_norm, hZ₀_norm, fun i j ↦ abs_nonneg _,
    fun k l ↦ abs_nonneg _, hEq, hupper, hlow⟩

/-- **Van Loan–Pitsianis Theorem 5.1 (Nonnegative Nearest Kronecker Product)**: every entrywise
nonnegative real block matrix `M : Matrix (n × m) (n × m) ℝ` admits an entrywise nonnegative pair
`(Y, Z)` minimizing the Frobenius norm `‖M - Y ⊗ₖ Z‖_F`. -/
theorem exists_nonneg_nearestKronecker {n m : Type*} [Fintype n] [Fintype m]
    {M : Matrix (n × m) (n × m) ℝ} (hnn : ∀ a b, 0 ≤ M a b) :
    ∃ (Y : Matrix n n ℝ) (Z : Matrix m m ℝ),
      (∀ i j, 0 ≤ Y i j) ∧ (∀ k l, 0 ≤ Z k l) ∧
      ∀ (Y' : Matrix n n ℝ) (Z' : Matrix m m ℝ), ‖M - Y ⊗ₖ Z‖ ≤ ‖M - Y' ⊗ₖ Z'‖ := by
  classical
  let eₙ := Fintype.equivFin n
  let eₘ := Fintype.equivFin m
  let e : Fin (Fintype.card n) × Fin (Fintype.card m) ≃ n × m := eₙ.symm.prodCongr eₘ.symm
  let M' : Matrix (Fin (Fintype.card n) × Fin (Fintype.card m))
      (Fin (Fintype.card n) × Fin (Fintype.card m)) ℝ := M.submatrix e e
  rcases Nat.eq_zero_or_pos (Fintype.card n) with hn0 | hn
  · have : IsEmpty n := Fintype.card_eq_zero_iff.mp hn0
    refine ⟨0, 0, fun i ↦ isEmptyElim i, fun k l ↦ le_rfl, fun Y' Z' ↦ ?_⟩
    have hM0 : M = 0 := by ext ⟨i, _⟩; exact isEmptyElim i
    simp [hM0]
  · rcases Nat.eq_zero_or_pos (Fintype.card m) with hm0 | hm
    · have : IsEmpty m := Fintype.card_eq_zero_iff.mp hm0
      refine ⟨0, 0, fun _ _ ↦ le_rfl, fun k ↦ isEmptyElim k, fun Y' Z' ↦ ?_⟩
      have hM0 : M = 0 := by ext ⟨_, k⟩; exact isEmptyElim k
      simp [hM0]
    · obtain ⟨σ₁, Y₀, Z₀, hσ_nn, hY₀_norm, hZ₀_norm, hY₀_nn, hZ₀_nn, hinner, _, hlow⟩ :=
        exists_nonneg_unit_maximizer hn hn hm hm M' fun a b ↦ hnn (e a) (e b)
      let c := Real.sqrt σ₁
      let Y : Matrix n n ℝ := (c • Y₀).submatrix eₙ eₙ
      let Z : Matrix m m ℝ := (c • Z₀).submatrix eₘ eₘ
      have hY_nn : ∀ i j, 0 ≤ Y i j := fun i j ↦ mul_nonneg (Real.sqrt_nonneg _) (hY₀_nn _ _)
      have hZ_nn : ∀ k l, 0 ≤ Z k l := fun k l ↦ mul_nonneg (Real.sqrt_nonneg _) (hZ₀_nn _ _)
      refine ⟨Y, Z, hY_nn, hZ_nn, fun Y' Z' ↦ ?_⟩
      have hsub : ∀ A : Matrix (n × m) (n × m) ℝ, ‖A‖ = ‖A.submatrix e e‖ := fun A ↦
        (frobenius_norm_submatrix_equiv e e A).symm
      rw [hsub (M - Y ⊗ₖ Z), hsub (M - Y' ⊗ₖ Z')]
      have hsub_kr : ∀ (A : Matrix n n ℝ) (B : Matrix m m ℝ),
          (A ⊗ₖ B).submatrix e e = A.submatrix eₙ.symm eₙ.symm ⊗ₖ B.submatrix eₘ.symm eₘ.symm :=
        fun _ _ ↦ rfl
      have hY_sub : Y.submatrix eₙ.symm eₙ.symm = c • Y₀ := by
        ext i j; simp [Y]
      have hZ_sub : Z.submatrix eₘ.symm eₘ.symm = c • Z₀ := by
        ext k l; simp [Z]
      change ‖M' - (Y ⊗ₖ Z).submatrix e e‖ ≤ ‖M' - (Y' ⊗ₖ Z').submatrix e e‖
      rw [hsub_kr Y Z, hsub_kr Y' Z', hY_sub, hZ_sub]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [frobenius_norm_sq_sub_rankOne, frobenius_norm_sq_sub_rankOne]
      have hinner_smul : ⟪M', (c • Y₀) ⊗ₖ (c • Z₀)⟫_ℝ = σ₁ ^ 2 := by
        rw [smul_kronecker, kronecker_smul, smul_smul, Real.mul_self_sqrt hσ_nn,
          frobenius_inner_smul_right, hinner]
        ring
      have hnorm_Y0Z0 : ‖c • Y₀‖ ^ 2 * ‖c • Z₀‖ ^ 2 = σ₁ ^ 2 := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          hY₀_norm, hZ₀_norm, mul_one, Real.sq_sqrt hσ_nn]
        ring
      rw [hinner_smul, hnorm_Y0Z0]
      have hsub_le := hlow (Y'.submatrix eₙ.symm eₙ.symm) (Z'.submatrix eₘ.symm eₘ.symm)
      rw [frobenius_norm_sq_sub_rankOne] at hsub_le
      linarith

private lemma vecMulVec_kron_inner {n m : ℕ} (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ)
    {r₁ r₂ : ℕ} (α : Fin r₁ → ℝ) (u₁ u₂ : Fin r₁ → Fin n → ℝ)
    (β : Fin r₂ → ℝ) (v₁ v₂ : Fin r₂ → Fin m → ℝ) :
    ⟪M, (∑ a, α a • vecMulVec (u₁ a) (u₂ a)) ⊗ₖ (∑ b, β b • vecMulVec (v₁ b) (v₂ b))⟫_ℝ =
      ∑ a : Fin r₁, ∑ b : Fin r₂, (α a * β b) *
        ((fun ik : Fin n × Fin m ↦ u₁ a ik.1 * v₁ b ik.2) ⬝ᵥ
          (M *ᵥ fun jl : Fin n × Fin m ↦ u₂ a jl.1 * v₂ b jl.2)) := by
  symm
  calc ∑ a : Fin r₁, ∑ b : Fin r₂, (α a * β b) *
          ((fun ik : Fin n × Fin m ↦ u₁ a ik.1 * v₁ b ik.2) ⬝ᵥ
            (M *ᵥ fun jl : Fin n × Fin m ↦ u₂ a jl.1 * v₂ b jl.2))
      = ∑ a : Fin r₁, ∑ b : Fin r₂, ∑ ik : Fin n × Fin m, ∑ jl : Fin n × Fin m,
          M ik jl * ((α a * (u₁ a ik.1 * u₂ a jl.1)) * (β b * (v₁ b ik.2 * v₂ b jl.2))) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ik _ ↦ ?_
        refine Finset.sum_congr rfl fun jl _ ↦ ?_
        ring
    _ = ∑ a : Fin r₁, ∑ ik : Fin n × Fin m, ∑ b : Fin r₂, ∑ jl : Fin n × Fin m,
          M ik jl * ((α a * (u₁ a ik.1 * u₂ a jl.1)) * (β b * (v₁ b ik.2 * v₂ b jl.2))) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a : Fin r₁, ∑ ik : Fin n × Fin m, ∑ jl : Fin n × Fin m, ∑ b : Fin r₂,
          M ik jl * ((α a * (u₁ a ik.1 * u₂ a jl.1)) * (β b * (v₁ b ik.2 * v₂ b jl.2))) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ ik : Fin n × Fin m, ∑ a : Fin r₁, ∑ jl : Fin n × Fin m, ∑ b : Fin r₂,
          M ik jl * ((α a * (u₁ a ik.1 * u₂ a jl.1)) * (β b * (v₁ b ik.2 * v₂ b jl.2))) :=
        Finset.sum_comm
    _ = ∑ ik : Fin n × Fin m, ∑ jl : Fin n × Fin m, ∑ a : Fin r₁, ∑ b : Fin r₂,
          M ik jl * ((α a * (u₁ a ik.1 * u₂ a jl.1)) * (β b * (v₁ b ik.2 * v₂ b jl.2))) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ⟪M, (∑ a, α a • vecMulVec (u₁ a) (u₂ a)) ⊗ₖ
          (∑ b, β b • vecMulVec (v₁ b) (v₂ b))⟫_ℝ := by
        rw [frobenius_real_inner_eq_sum_mul]
        refine Finset.sum_congr rfl fun ik _ ↦ ?_
        refine Finset.sum_congr rfl fun jl _ ↦ ?_
        rw [Finset.sum_comm]
        simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
          smul_eq_mul, Finset.mul_sum, Finset.sum_mul]

/-- **Master Van Loan–Pitsianis structure-preservation theorem (Theorems 5.1, 5.3, and 5.8)**:
for any entrywise nonnegative symmetric positive definite block matrix
`M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ`, there exist entrywise nonnegative symmetric
positive definite factors `Y : Matrix (Fin n) (Fin n) ℝ` and `Z : Matrix (Fin m) (Fin m) ℝ`
minimizing `‖M - Y ⊗ₖ Z‖_F` over all pairs `(Y', Z')`, such that `Y.rectBandwidth ≤ p` whenever
`M.IsBlockBanded p` and `Z.rectBandwidth ≤ q` whenever `M.IsBlockwiseBanded q`. -/
theorem exists_nonneg_posDef_blockBanded_nearestKronecker {n m : ℕ}
    {M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hnn : ∀ a b, 0 ≤ M a b) (hM : M.PosDef) :
    ∃ (Y : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin m) (Fin m) ℝ),
      (∀ i j, 0 ≤ Y i j) ∧ (∀ k l, 0 ≤ Z k l) ∧ Y.PosDef ∧ Z.PosDef ∧
      (∀ p, M.IsBlockBanded p → Y.rectBandwidth ≤ p) ∧
      (∀ q, M.IsBlockwiseBanded q → Z.rectBandwidth ≤ q) ∧
      ∀ (Y' : Matrix (Fin n) (Fin n) ℝ) (Z' : Matrix (Fin m) (Fin m) ℝ),
        ‖M - Y ⊗ₖ Z‖ ≤ ‖M - Y' ⊗ₖ Z'‖ := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, 1, fun i ↦ Fin.elim0 i, fun k l ↦ by rw [Matrix.one_apply]; split_ifs <;> norm_num,
      PosDef.one, PosDef.one, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun Y' Z' ↦ ?_⟩
    have hM0 : M = 0 := by ext ⟨i, _⟩; exact Fin.elim0 i
    have hYZ : (1 : Matrix (Fin 0) (Fin 0) ℝ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ) = 0 := by
      ext ⟨i, _⟩; exact Fin.elim0 i
    rw [hM0, hYZ, sub_zero, norm_zero]
    exact norm_nonneg _
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨1, 1, fun i j ↦ by rw [Matrix.one_apply]; split_ifs <;> norm_num, fun k ↦ Fin.elim0 k,
      PosDef.one, PosDef.one, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun Y' Z' ↦ ?_⟩
    have hM0 : M = 0 := by ext ⟨_, k⟩; exact Fin.elim0 k
    have hYZ : (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (1 : Matrix (Fin 0) (Fin 0) ℝ) = 0 := by
      ext ⟨_, k⟩; exact Fin.elim0 k
    rw [hM0, hYZ, sub_zero, norm_zero]
    exact norm_nonneg _
  obtain ⟨σ₁, Y₀, Z₀, hσ_nn, hY₀_norm, hZ₀_norm, hY₀_nn, hZ₀_nn, hinner, hupper, hlow⟩ :=
    exists_nonneg_unit_maximizer hn hn hm hm M hnn
  have hσ_pos : 0 < σ₁ := by
    have hdiag_pos : 0 < M ((⟨0, hn⟩, ⟨0, hm⟩) : Fin n × Fin m) (⟨0, hn⟩, ⟨0, hm⟩) := by
      have hvec : (Pi.single ((⟨0, hn⟩, ⟨0, hm⟩) : Fin n × Fin m) (1 : ℝ) :
          Fin n × Fin m → ℝ) ≠ 0 := by
        intro h0
        have := congrFun h0 (⟨0, hn⟩, ⟨0, hm⟩)
        simp at this
      have hp := hM.dotProduct_mulVec_pos hvec
      simpa [star_trivial, dotProduct_single, mulVec_single] using hp
    let E₀₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ 1
    let F₀₀ : Matrix (Fin m) (Fin m) ℝ := Matrix.single ⟨0, hm⟩ ⟨0, hm⟩ 1
    have hE_norm : ‖E₀₀‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real,
        frobenius_real_inner_eq_sum_mul]
      simp [E₀₀, Matrix.single_apply, ite_and]
    have hF_norm : ‖F₀₀‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real,
        frobenius_real_inner_eq_sum_mul]
      simp [F₀₀, Matrix.single_apply, ite_and]
    have hEF : ⟪M, E₀₀ ⊗ₖ F₀₀⟫_ℝ = M (⟨0, hn⟩, ⟨0, hm⟩) (⟨0, hn⟩, ⟨0, hm⟩) := by
      rw [frobenius_real_inner_eq_sum_mul]
      rw [Fintype.sum_eq_single (⟨0, hn⟩, ⟨0, hm⟩)]
      · rw [Fintype.sum_eq_single (⟨0, hn⟩, ⟨0, hm⟩)]
        · simp [E₀₀, F₀₀, kroneckerMap_apply]
        · intro jl hjl
          have h0 : (E₀₀ ⊗ₖ F₀₀) (⟨0, hn⟩, ⟨0, hm⟩) jl = 0 := by
            simp only [E₀₀, F₀₀, kroneckerMap_apply, Matrix.single_apply]
            split_ifs <;> simp_all [Prod.ext_iff]
          rw [h0, mul_zero]
      · intro ik hik
        refine Finset.sum_eq_zero fun jl _ ↦ ?_
        have h0 : (E₀₀ ⊗ₖ F₀₀) ik jl = 0 := by
          simp only [E₀₀, F₀₀, kroneckerMap_apply, Matrix.single_apply]
          split_ifs <;> simp_all [Prod.ext_iff]
        rw [h0, mul_zero]
    exact hdiag_pos.trans_le (hEF ▸ hupper E₀₀ F₀₀ hE_norm hF_norm)
  -- Step A: Optimality relations `σ₁ • Y₀ = A₁` and `σ₁ • Z₀ = B₁`
  let A₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ∑ k, ∑ l, M (i, k) (j, l) * Z₀ k l
  let B₁ : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k l ↦ ∑ i, ∑ j, M (i, k) (j, l) * Y₀ i j
  have hA₁_inner : ∀ Y : Matrix (Fin n) (Fin n) ℝ, ⟪M, Y ⊗ₖ Z₀⟫_ℝ = ⟪A₁, Y⟫_ℝ := fun Y ↦ by
    rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [A₁, Matrix.of_apply, kroneckerMap_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hB₁_inner : ∀ Z : Matrix (Fin m) (Fin m) ℝ, ⟪M, Y₀ ⊗ₖ Z⟫_ℝ = ⟪B₁, Z⟫_ℝ := fun Z ↦ by
    rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    conv_lhs =>
      enter [2, i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [B₁, Matrix.of_apply, kroneckerMap_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hA₁_eq : A₁ = σ₁ • Y₀ := by
    have hA₁_norm_le : ‖A₁‖ ≤ σ₁ := by
      by_cases hA0 : A₁ = 0
      · rw [hA0, norm_zero]; exact hσ_pos.le
      · have hA_pos : 0 < ‖A₁‖ := norm_pos_iff.mpr hA0
        have hunit : ‖‖A₁‖⁻¹ • A₁‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hA_pos),
            inv_mul_cancel₀ hA_pos.ne']
        have hle := hupper (‖A₁‖⁻¹ • A₁) Z₀ hunit hZ₀_norm
        rw [hA₁_inner, frobenius_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div,
          sq, mul_div_cancel_right₀ _ hA_pos.ne'] at hle
        exact hle
    have hsq0 : ‖A₁ - σ₁ • Y₀‖ ^ 2 ≤ 0 := by
      have h1 : ⟪A₁, Y₀⟫_ℝ = σ₁ := (hA₁_inner Y₀).symm.trans hinner
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hσ_pos, hY₀_norm, mul_one,
        frobenius_inner_smul_right, h1]
      nlinarith [sq_le_sq₀ (norm_nonneg A₁) hσ_pos.le |>.mpr hA₁_norm_le]
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      ((sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))) ▸ le_rfl) (norm_nonneg _)))
  have hB₁_eq : B₁ = σ₁ • Z₀ := by
    have hB₁_norm_le : ‖B₁‖ ≤ σ₁ := by
      by_cases hB0 : B₁ = 0
      · rw [hB0, norm_zero]; exact hσ_pos.le
      · have hB_pos : 0 < ‖B₁‖ := norm_pos_iff.mpr hB0
        have hunit : ‖‖B₁‖⁻¹ • B₁‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB_pos),
            inv_mul_cancel₀ hB_pos.ne']
        have hle := hupper Y₀ (‖B₁‖⁻¹ • B₁) hY₀_norm hunit
        rw [hB₁_inner, frobenius_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div,
          sq, mul_div_cancel_right₀ _ hB_pos.ne'] at hle
        exact hle
    have hsq0 : ‖B₁ - σ₁ • Z₀‖ ^ 2 ≤ 0 := by
      have h1 : ⟪B₁, Z₀⟫_ℝ = σ₁ := (hB₁_inner Z₀).symm.trans hinner
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hσ_pos, hZ₀_norm, mul_one,
        frobenius_inner_smul_right, h1]
      nlinarith [sq_le_sq₀ (norm_nonneg B₁) hσ_pos.le |>.mpr hB₁_norm_le]
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      ((sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))) ▸ le_rfl) (norm_nonneg _)))
  -- Step B: Compact SVD of Y₀ and Z₀ forces symmetry and positive semidefiniteness
  let DY := Y₀.canonicalThinSVD
  let DZ := Z₀.canonicalThinSVD
  have hDY := Y₀.isOrderedThinSVD_canonicalThinSVD
  have hDZ := Z₀.isOrderedThinSVD_canonicalThinSVD
  let α : Fin (min n n) → ℝ := DY.s
  let u : Fin (min n n) → Fin n → ℝ := fun a i ↦ DY.U i a
  let ut : Fin (min n n) → Fin n → ℝ := fun a j ↦ DY.V j a
  let β : Fin (min m m) → ℝ := DZ.s
  let v : Fin (min m m) → Fin m → ℝ := fun b k ↦ DZ.U k b
  let vt : Fin (min m m) → Fin m → ℝ := fun b l ↦ DZ.V l b
  let Yp : Matrix (Fin n) (Fin n) ℝ := ∑ a, α a • vecMulVec (u a) (u a)
  let Ypt : Matrix (Fin n) (Fin n) ℝ := ∑ a, α a • vecMulVec (ut a) (ut a)
  let Zp : Matrix (Fin m) (Fin m) ℝ := ∑ b, β b • vecMulVec (v b) (v b)
  let Zpt : Matrix (Fin m) (Fin m) ℝ := ∑ b, β b • vecMulVec (vt b) (vt b)
  have hα_sq : ∑ a, α a ^ 2 = 1 := by
    rw [hDY.1.sum_sq_eq_sum_sq_entries]
    have hY0sq := hY₀_norm
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_eq_re_inner (𝕜 := ℝ),
      RCLike.re_to_real, frobenius_real_inner_eq_sum_mul] at hY0sq
    simpa [sq] using hY0sq
  have hβ_sq : ∑ b, β b ^ 2 = 1 := by
    rw [hDZ.1.sum_sq_eq_sum_sq_entries]
    have hZ0sq := hZ₀_norm
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_eq_re_inner (𝕜 := ℝ),
      RCLike.re_to_real, frobenius_real_inner_eq_sum_mul] at hZ0sq
    simpa [sq] using hZ0sq
  have hnorm_sum_ortho : ∀ {d r' : ℕ} (γ : Fin r' → ℝ) (w : Fin r' → Fin d → ℝ),
      (∀ a₁ a₂, w a₁ ⬝ᵥ w a₂ = if a₁ = a₂ then 1 else 0) →
      ∑ a, γ a ^ 2 = 1 → ‖∑ a, γ a • vecMulVec (w a) (w a)‖ = 1 := fun {d r'} γ w hw hγsq ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, sum_inner]
    calc ∑ a : Fin r', ⟪γ a • vecMulVec (w a) (w a), ∑ b, γ b • vecMulVec (w b) (w b)⟫_ℝ
        = ∑ a : Fin r', ∑ b : Fin r', (γ a * γ b) * ((w a ⬝ᵥ w b) * (w a ⬝ᵥ w b)) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [frobenius_inner_smul_left, frobenius_inner_smul_right, conj_trivial,
            frobenius_inner_vecMulVec_eq_dotProduct]
          ring
      _ = ∑ a : Fin r', γ a ^ 2 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hterm : ∀ b : Fin r',
              (γ a * γ b) * ((w a ⬝ᵥ w b) * (w a ⬝ᵥ w b)) = if b = a then γ a ^ 2 else 0 :=
            fun b ↦ by
              rw [hw a b]
              by_cases hba : b = a
              · subst hba; simp [sq]
              · simp [hba, Ne.symm hba]
          simp [hterm, Finset.sum_ite_eq']
      _ = 1 := hγsq
  have hYp_norm : ‖Yp‖ = 1 := hnorm_sum_ortho α u hDY.1.dotProduct_col_U hα_sq
  have hYpt_norm : ‖Ypt‖ = 1 := hnorm_sum_ortho α ut hDY.1.dotProduct_col_V hα_sq
  have hZp_norm : ‖Zp‖ = 1 := hnorm_sum_ortho β v hDZ.1.dotProduct_col_U hβ_sq
  have hZpt_norm : ‖Zpt‖ = 1 := hnorm_sum_ortho β vt hDZ.1.dotProduct_col_V hβ_sq
  let x : Fin (min n n) → Fin (min m m) → Fin n × Fin m → ℝ := fun a b ik ↦ u a ik.1 * v b ik.2
  let xt : Fin (min n n) → Fin (min m m) → Fin n × Fin m → ℝ :=
    fun a b jl ↦ ut a jl.1 * vt b jl.2
  have hY₀_eq : Y₀ = ∑ a, α a • vecMulVec (u a) (ut a) := hDY.1.eq_sum_smul_vecMulVec
  have hZ₀_eq : Z₀ = ∑ b, β b • vecMulVec (v b) (vt b) := hDZ.1.eq_sum_smul_vecMulVec
  have hM_symm : Mᵀ = M := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hM.isHermitian.eq
  have hquad_nonneg : ∀ a b, 0 ≤ (x a b - xt a b) ⬝ᵥ (M *ᵥ (x a b - xt a b)) := fun a b ↦ by
    simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg (x a b - xt a b)
  have hsum_quad :
      ∑ a, ∑ b, (α a * β b) * ((x a b - xt a b) ⬝ᵥ (M *ᵥ (x a b - xt a b))) ≤ 0 := by
    have hsplit : ∀ a b, (x a b - xt a b) ⬝ᵥ (M *ᵥ (x a b - xt a b)) =
        x a b ⬝ᵥ (M *ᵥ x a b) - 2 * (x a b ⬝ᵥ (M *ᵥ xt a b)) + xt a b ⬝ᵥ (M *ᵥ xt a b) :=
      fun a b ↦ by
        have hcross : xt a b ⬝ᵥ (M *ᵥ x a b) = x a b ⬝ᵥ (M *ᵥ xt a b) := by
          rw [dotProduct_mulVec, ← vecMul_transpose, hM_symm, dotProduct_comm]
        rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hcross]
        ring
    have hexp :
        ∑ a, ∑ b, (α a * β b) * ((x a b - xt a b) ⬝ᵥ (M *ᵥ (x a b - xt a b))) =
          ⟪M, Yp ⊗ₖ Zp⟫_ℝ - 2 * ⟪M, Y₀ ⊗ₖ Z₀⟫_ℝ + ⟪M, Ypt ⊗ₖ Zpt⟫_ℝ := by
      have hYp_in : ⟪M, Yp ⊗ₖ Zp⟫_ℝ = ∑ a, ∑ b, (α a * β b) * (x a b ⬝ᵥ (M *ᵥ x a b)) :=
        vecMulVec_kron_inner M α u u β v v
      have hYpt_in : ⟪M, Ypt ⊗ₖ Zpt⟫_ℝ = ∑ a, ∑ b, (α a * β b) * (xt a b ⬝ᵥ (M *ᵥ xt a b)) :=
        vecMulVec_kron_inner M α ut ut β vt vt
      have hY₀_in : ⟪M, Y₀ ⊗ₖ Z₀⟫_ℝ = ∑ a, ∑ b, (α a * β b) * (x a b ⬝ᵥ (M *ᵥ xt a b)) := by
        conv_lhs => rw [hY₀_eq, hZ₀_eq]
        exact vecMulVec_kron_inner M α u ut β v vt
      rw [hYp_in, hYpt_in, hY₀_in]
      simp_rw [hsplit, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h2eq : (∑ a : Fin (min n n), ∑ b : Fin (min m m),
            (α a * β b) * (2 * (x a b ⬝ᵥ (M *ᵥ xt a b)))) =
          2 * ∑ a : Fin (min n n), ∑ b : Fin (min m m),
            (α a * β b) * (x a b ⬝ᵥ (M *ᵥ xt a b)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
      rw [h2eq]
    rw [hexp, hinner]
    linarith [hupper Yp Zp hYp_norm hZp_norm, hupper Ypt Zpt hYpt_norm hZpt_norm]
  have hx_eq : ∀ a b, 0 < α a → 0 < β b → x a b = xt a b := fun a b ha hb ↦ by
    have hle0 : (α a * β b) * ((x a b - xt a b) ⬝ᵥ (M *ᵥ (x a b - xt a b))) ≤ 0 := by
      have hsub : (α a * β b) * ((x a b - xt a b) ⬝ᵥ (M *ᵥ (x a b - xt a b))) ≤
          ∑ a', ∑ b', (α a' * β b') * ((x a' b' - xt a' b') ⬝ᵥ (M *ᵥ (x a' b' - xt a' b'))) := by
        refine Finset.single_le_sum (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦
          mul_nonneg (mul_nonneg (hDY.1.2.2.1 a') (hDZ.1.2.2.1 b')) (hquad_nonneg a' b'))
          (Finset.mem_univ a) |>.trans' ?_
        exact Finset.single_le_sum (fun b' _ ↦
          mul_nonneg (mul_nonneg (hDY.1.2.2.1 a) (hDZ.1.2.2.1 b')) (hquad_nonneg a b'))
          (Finset.mem_univ b)
      exact hsub.trans hsum_quad
    have hq0 : (x a b - xt a b) ⬝ᵥ (M *ᵥ (x a b - xt a b)) = 0 := by
      have hnn_q := hquad_nonneg a b
      have hmul_nn : 0 ≤ (α a * β b) * ((x a b - xt a b) ⬝ᵥ (M *ᵥ (x a b - xt a b))) :=
        mul_nonneg (mul_pos ha hb).le hnn_q
      exact (mul_eq_zero.mp (le_antisymm hle0 hmul_nn)).resolve_left (mul_pos ha hb).ne'
    by_contra hne
    have hpos := hM.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    simp only [star_trivial] at hpos
    exact hpos.ne' hq0
  obtain ⟨a₀, -, ha₀⟩ : ∃ a ∈ (Finset.univ : Finset (Fin (min n n))), 0 < α a := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑ a : Fin (min n n), α a ^ 2 = 0 := Finset.sum_eq_zero fun a ha ↦ by
      have := le_antisymm (hnone a ha) (hDY.1.2.2.1 a)
      simp [this]
    linarith [hα_sq]
  obtain ⟨b₀, -, hb₀⟩ : ∃ b ∈ (Finset.univ : Finset (Fin (min m m))), 0 < β b := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑ b : Fin (min m m), β b ^ 2 = 0 := Finset.sum_eq_zero fun b hb ↦ by
      have := le_antisymm (hnone b hb) (hDZ.1.2.2.1 b)
      simp [this]
    linarith [hβ_sq]
  let ε : ℝ := v b₀ ⬝ᵥ vt b₀
  have hu_eq : ∀ a, 0 < α a → u a = ε • ut a := fun a ha ↦ by
    ext i
    have hx := hx_eq a b₀ ha hb₀
    have hsum : (∑ k : Fin m, (u a i * v b₀ k) * v b₀ k) =
        ∑ k : Fin m, (ut a i * vt b₀ k) * v b₀ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hik := congrFun hx (i, k)
      dsimp only [x, xt] at hik
      rw [hik]
    have hl : (∑ k : Fin m, (u a i * v b₀ k) * v b₀ k) = u a i := by
      have hdot : v b₀ ⬝ᵥ v b₀ = 1 := by simpa using hDZ.1.dotProduct_col_U b₀ b₀
      calc (∑ k : Fin m, (u a i * v b₀ k) * v b₀ k)
          = u a i * (v b₀ ⬝ᵥ v b₀) := by
            rw [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = u a i := by rw [hdot, mul_one]
    have hr : (∑ k : Fin m, (ut a i * vt b₀ k) * v b₀ k) = ε * ut a i := by
      dsimp only [ε]
      rw [dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hl, hr] at hsum
    exact hsum
  have hε_sq : ε ^ 2 = 1 := by
    have h1 := hu_eq a₀ ha₀
    have hdot_u : u a₀ ⬝ᵥ u a₀ = 1 := by simpa using hDY.1.dotProduct_col_U a₀ a₀
    have hdot_ut : ut a₀ ⬝ᵥ ut a₀ = 1 := by simpa using hDY.1.dotProduct_col_V a₀ a₀
    rw [h1, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hdot_ut, mul_one,
      ← sq] at hdot_u
    exact hdot_u
  have hut_eq : ∀ a, 0 < α a → ut a = ε • u a := fun a ha ↦ by
    rw [hu_eq a ha, smul_smul, ← sq, hε_sq, one_smul]
  have hv_eq : ∀ b, 0 < β b → v b = ε • vt b := fun b hb ↦ by
    ext k
    have hx := hx_eq a₀ b ha₀ hb
    have hsum : (∑ i : Fin n, (u a₀ i * v b k) * u a₀ i) =
        ∑ i : Fin n, (ut a₀ i * vt b k) * u a₀ i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hik := congrFun hx (i, k)
      dsimp only [x, xt] at hik
      rw [hik]
    have hl : (∑ i : Fin n, (u a₀ i * v b k) * u a₀ i) = v b k := by
      have hdot : u a₀ ⬝ᵥ u a₀ = 1 := by simpa using hDY.1.dotProduct_col_U a₀ a₀
      calc (∑ i : Fin n, (u a₀ i * v b k) * u a₀ i)
          = v b k * (u a₀ ⬝ᵥ u a₀) := by
            rw [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = v b k := by rw [hdot, mul_one]
    have hdot_u_ut : u a₀ ⬝ᵥ ut a₀ = ε := by
      rw [hu_eq a₀ ha₀, smul_dotProduct, smul_eq_mul,
        show ut a₀ ⬝ᵥ ut a₀ = 1 by simpa using hDY.1.dotProduct_col_V a₀ a₀, mul_one]
    have hr : (∑ i : Fin n, (ut a₀ i * vt b k) * u a₀ i) = ε * vt b k := by
      calc (∑ i : Fin n, (ut a₀ i * vt b k) * u a₀ i)
          = (u a₀ ⬝ᵥ ut a₀) * vt b k := by
            rw [dotProduct, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ε * vt b k := by rw [hdot_u_ut]
    rw [hl, hr] at hsum
    exact hsum
  have hvt_eq : ∀ b, 0 < β b → vt b = ε • v b := fun b hb ↦ by
    rw [hv_eq b hb, smul_smul, ← sq, hε_sq, one_smul]
  have hY₀_Yp : Y₀ = ε • Yp := by
    rw [hY₀_eq]
    simp only [Yp, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rcases eq_or_lt_of_le (hDY.1.2.2.1 a) with h0 | ha
    · rw [show α a = 0 from h0.symm, zero_smul, mul_zero, zero_smul]
    · rw [hut_eq a ha, vecMulVec_smul]
      ext i j; simp [mul_comm, mul_left_comm]
  have hZ₀_Zp : Z₀ = ε • Zp := by
    rw [hZ₀_eq]
    simp only [Zp, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rcases eq_or_lt_of_le (hDZ.1.2.2.1 b) with h0 | hb
    · rw [show β b = 0 from h0.symm, zero_smul, mul_zero, zero_smul]
    · rw [hvt_eq b hb, vecMulVec_smul]
      ext k l; simp [mul_comm, mul_left_comm]
  have hYp_tr : 0 < Yp.trace := by
    have hsum : Yp.trace = ∑ a, α a := by
      simp only [Yp, trace_sum, trace_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hdot : u a ⬝ᵥ u a = 1 := by simpa using hDY.1.dotProduct_col_U a a
      have htr : (vecMulVec (u a) (u a)).trace = u a ⬝ᵥ u a := by
        simp [Matrix.trace, vecMulVec_apply, dotProduct]
      rw [htr, hdot, mul_one]
    rw [hsum]
    exact Finset.sum_pos' (fun a _ ↦ hDY.1.2.2.1 a) ⟨a₀, Finset.mem_univ a₀, ha₀⟩
  have hε_eq_one : ε = 1 := by
    rcases sq_eq_one_iff.mp hε_sq with h1 | hm1
    · exact h1
    · exfalso
      have htr_nn : 0 ≤ Y₀.trace := Finset.sum_nonneg fun i _ ↦ hY₀_nn i i
      rw [hY₀_Yp, hm1, trace_smul, smul_eq_mul] at htr_nn
      linarith
  have hY₀_eq_Yp : Y₀ = Yp := by rw [hY₀_Yp, hε_eq_one, one_smul]
  have hZ₀_eq_Zp : Z₀ = Zp := by rw [hZ₀_Zp, hε_eq_one, one_smul]
  -- Step C: Strict positive definiteness of Y₀ and Z₀
  have hY₀_pd : Y₀.PosDef := by
    have hY₀_herm : Y₀.IsHermitian := by
      rw [hY₀_eq_Yp, isHermitian_iff_isSymm, IsSymm, transpose_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ext i j; simp [vecMulVec_apply, mul_comm]
    refine PosDef.of_dotProduct_mulVec_pos hY₀_herm fun w hw ↦ ?_
    have hquad : σ₁ * (w ⬝ᵥ (Y₀ *ᵥ w)) =
        ∑ b : Fin (min m m), β b *
          ((fun ik : Fin n × Fin m ↦ w ik.1 * v b ik.2) ⬝ᵥ
            (M *ᵥ fun jl : Fin n × Fin m ↦ w jl.1 * v b jl.2)) := by
      have hwY : σ₁ * (w ⬝ᵥ (Y₀ *ᵥ w)) = w ⬝ᵥ (A₁ *ᵥ w) := by
        rw [hA₁_eq, smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hZ0 : ∀ k l : Fin m, Z₀ k l = ∑ b : Fin (min m m), β b * (v b k * v b l) := fun k l ↦ by
        rw [hZ₀_eq_Zp]
        simp [Zp, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply]
      rw [hwY]
      symm
      calc ∑ b : Fin (min m m), β b *
              ((fun ik : Fin n × Fin m ↦ w ik.1 * v b ik.2) ⬝ᵥ
                (M *ᵥ fun jl : Fin n × Fin m ↦ w jl.1 * v b jl.2))
          = ∑ b : Fin (min m m), ∑ ik : Fin n × Fin m, ∑ jl : Fin n × Fin m,
              w ik.1 * w jl.1 * M ik jl * (β b * (v b ik.2 * v b jl.2)) := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ik _ ↦ ?_
            refine Finset.sum_congr rfl fun jl _ ↦ ?_
            ring
        _ = ∑ ik : Fin n × Fin m, ∑ jl : Fin n × Fin m,
              w ik.1 * w jl.1 * M ik jl * Z₀ ik.2 jl.2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ik _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun jl _ ↦ ?_
            rw [← Finset.mul_sum, hZ0 ik.2 jl.2]
        _ = w ⬝ᵥ (A₁ *ᵥ w) := by
            rw [Fintype.sum_prod_type]
            simp_rw [Fintype.sum_prod_type]
            simp only [dotProduct, Matrix.mulVec, A₁, Matrix.of_apply, Finset.mul_sum,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            ring
    have hterm_pos : 0 < β b₀ *
        ((fun ik : Fin n × Fin m ↦ w ik.1 * v b₀ ik.2) ⬝ᵥ
          (M *ᵥ fun jl : Fin n × Fin m ↦ w jl.1 * v b₀ jl.2)) := by
      have hv0 : v b₀ ≠ 0 := fun h0 ↦ by
        have hd := hDZ.1.dotProduct_col_U b₀ b₀
        rw [show (fun k ↦ DZ.U k b₀) = v b₀ from rfl, h0, zero_dotProduct] at hd
        simp at hd
      obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hw
      obtain ⟨k₁, hk₁⟩ := Function.ne_iff.mp hv0
      have hkron_ne : (fun ik : Fin n × Fin m ↦ w ik.1 * v b₀ ik.2) ≠ 0 := fun h0 ↦
        mul_ne_zero hi₁ hk₁ (congrFun h0 (i₁, k₁))
      have hM_pos := hM.dotProduct_mulVec_pos hkron_ne
      simp only [star_trivial] at hM_pos
      exact mul_pos hb₀ hM_pos
    have hsum_pos : 0 < σ₁ * (w ⬝ᵥ (Y₀ *ᵥ w)) := by
      rw [hquad]
      exact Finset.sum_pos' (fun b _ ↦ mul_nonneg (hDZ.1.2.2.1 b) (by
        simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg _))
        ⟨b₀, Finset.mem_univ b₀, hterm_pos⟩
    have hdot_pos : 0 < w ⬝ᵥ (Y₀ *ᵥ w) := pos_of_mul_pos_right hsum_pos hσ_pos.le
    simpa only [star_trivial] using hdot_pos
  have hZ₀_pd : Z₀.PosDef := by
    have hZ₀_herm : Z₀.IsHermitian := by
      rw [hZ₀_eq_Zp, isHermitian_iff_isSymm, IsSymm, transpose_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ext k l; simp [vecMulVec_apply, mul_comm]
    refine PosDef.of_dotProduct_mulVec_pos hZ₀_herm fun w hw ↦ ?_
    have hquad : σ₁ * (w ⬝ᵥ (Z₀ *ᵥ w)) =
        ∑ a : Fin (min n n), α a *
          ((fun ik : Fin n × Fin m ↦ u a ik.1 * w ik.2) ⬝ᵥ
            (M *ᵥ fun jl : Fin n × Fin m ↦ u a jl.1 * w jl.2)) := by
      have hwZ : σ₁ * (w ⬝ᵥ (Z₀ *ᵥ w)) = w ⬝ᵥ (B₁ *ᵥ w) := by
        rw [hB₁_eq, smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hY0 : ∀ i j : Fin n, Y₀ i j = ∑ a : Fin (min n n), α a * (u a i * u a j) := fun i j ↦ by
        rw [hY₀_eq_Yp]
        simp [Yp, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply]
      rw [hwZ]
      symm
      calc ∑ a : Fin (min n n), α a *
              ((fun ik : Fin n × Fin m ↦ u a ik.1 * w ik.2) ⬝ᵥ
                (M *ᵥ fun jl : Fin n × Fin m ↦ u a jl.1 * w jl.2))
          = ∑ a : Fin (min n n), ∑ ik : Fin n × Fin m, ∑ jl : Fin n × Fin m,
              w ik.2 * w jl.2 * M ik jl * (α a * (u a ik.1 * u a jl.1)) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ik _ ↦ ?_
            refine Finset.sum_congr rfl fun jl _ ↦ ?_
            ring
        _ = ∑ ik : Fin n × Fin m, ∑ jl : Fin n × Fin m,
              w ik.2 * w jl.2 * M ik jl * Y₀ ik.1 jl.1 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ik _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun jl _ ↦ ?_
            rw [← Finset.mul_sum, hY0 ik.1 jl.1]
        _ = w ⬝ᵥ (B₁ *ᵥ w) := by
            rw [Fintype.sum_prod_type]
            simp_rw [Fintype.sum_prod_type]
            rw [Finset.sum_comm]
            conv_lhs =>
              enter [2, k, 2, i]; rw [Finset.sum_comm]
            conv_lhs =>
              enter [2, k]; rw [Finset.sum_comm]
            simp only [dotProduct, Matrix.mulVec, B₁, Matrix.of_apply, Finset.mul_sum,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
    have hterm_pos : 0 < α a₀ *
        ((fun ik : Fin n × Fin m ↦ u a₀ ik.1 * w ik.2) ⬝ᵥ
          (M *ᵥ fun jl : Fin n × Fin m ↦ u a₀ jl.1 * w jl.2)) := by
      have hu0 : u a₀ ≠ 0 := fun h0 ↦ by
        have hd := hDY.1.dotProduct_col_U a₀ a₀
        rw [show (fun i ↦ DY.U i a₀) = u a₀ from rfl, h0, zero_dotProduct] at hd
        simp at hd
      obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hu0
      obtain ⟨k₁, hk₁⟩ := Function.ne_iff.mp hw
      have hkron_ne : (fun ik : Fin n × Fin m ↦ u a₀ ik.1 * w ik.2) ≠ 0 := fun h0 ↦
        mul_ne_zero hi₁ hk₁ (congrFun h0 (i₁, k₁))
      have hM_pos := hM.dotProduct_mulVec_pos hkron_ne
      simp only [star_trivial] at hM_pos
      exact mul_pos ha₀ hM_pos
    have hsum_pos : 0 < σ₁ * (w ⬝ᵥ (Z₀ *ᵥ w)) := by
      rw [hquad]
      exact Finset.sum_pos' (fun a _ ↦ mul_nonneg (hDY.1.2.2.1 a) (by
        simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg _))
        ⟨a₀, Finset.mem_univ a₀, hterm_pos⟩
    have hdot_pos : 0 < w ⬝ᵥ (Z₀ *ᵥ w) := pos_of_mul_pos_right hsum_pos hσ_pos.le
    simpa only [star_trivial] using hdot_pos
  -- Step D: Scaling and bandedness inheritance
  let c := Real.sqrt σ₁
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hσ_pos
  let Y : Matrix (Fin n) (Fin n) ℝ := c • Y₀
  let Z : Matrix (Fin m) (Fin m) ℝ := c • Z₀
  refine ⟨Y, Z, fun i j ↦ mul_nonneg hc_pos.le (hY₀_nn i j),
    fun k l ↦ mul_nonneg hc_pos.le (hZ₀_nn k l), hY₀_pd.smul hc_pos, hZ₀_pd.smul hc_pos,
    fun p hbp ↦ ?_, fun q hbq ↦ ?_, fun Y' Z' ↦ ?_⟩
  · refine (hasRectBandwidth_iff_rectBandwidth_le Y p).mp fun i j hij ↦ ?_
    have hAij : A₁ i j = 0 := by
      simp only [A₁, Matrix.of_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [hbp i j hij k l, zero_mul]
    have hY0ij : σ₁ * Y₀ i j = 0 := by
      have hA_entry := congr_fun₂ hA₁_eq i j
      simp only [Matrix.smul_apply, smul_eq_mul] at hA_entry
      exact hA_entry.symm.trans hAij
    have hY00 : Y₀ i j = 0 := (mul_eq_zero.mp hY0ij).resolve_left hσ_pos.ne'
    simp [Y, hY00]
  · refine (hasRectBandwidth_iff_rectBandwidth_le Z q).mp fun k l hkl ↦ ?_
    have hBkl : B₁ k l = 0 := by
      simp only [B₁, Matrix.of_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hM0 : M (i, k) (j, l) = 0 := hbq i j k l hkl
      rw [hM0, zero_mul]
    have hZ0kl : σ₁ * Z₀ k l = 0 := by
      have hB_entry := congr_fun₂ hB₁_eq k l
      simp only [Matrix.smul_apply, smul_eq_mul] at hB_entry
      exact hB_entry.symm.trans hBkl
    have hZ00 : Z₀ k l = 0 := (mul_eq_zero.mp hZ0kl).resolve_left hσ_pos.ne'
    simp [Z, hZ00]
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [frobenius_norm_sq_sub_rankOne, frobenius_norm_sq_sub_rankOne]
    have hinner_smul : ⟪M, Y ⊗ₖ Z⟫_ℝ = σ₁ ^ 2 := by
      rw [show Y = c • Y₀ from rfl, show Z = c • Z₀ from rfl, smul_kronecker, kronecker_smul,
        smul_smul, Real.mul_self_sqrt hσ_nn, frobenius_inner_smul_right, hinner]
      ring
    have hnorm_YZ : ‖Y‖ ^ 2 * ‖Z‖ ^ 2 = σ₁ ^ 2 := by
      rw [show Y = c • Y₀ from rfl, show Z = c • Z₀ from rfl, norm_smul, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hY₀_norm, hZ₀_norm, mul_one,
        Real.sq_sqrt hσ_nn]
      ring
    rw [hinner_smul, hnorm_YZ]
    have hlow' := hlow Y' Z'
    rw [frobenius_norm_sq_sub_rankOne] at hlow'
    linarith

/-- **Van Loan–Pitsianis Theorem 5.3 (Positive-Definite Nearest Kronecker Product)**: every
entrywise nonnegative symmetric positive definite block matrix `M : Matrix (n × m) (n × m) ℝ`
admits entrywise nonnegative symmetric positive definite factors `Y` and `Z` minimizing
`‖M - Y ⊗ₖ Z‖_F`. -/
theorem exists_posDef_nearestKronecker {n m : Type*} [Fintype n] [Fintype m]
    {M : Matrix (n × m) (n × m) ℝ} (hnn : ∀ a b, 0 ≤ M a b) (hM : M.PosDef) :
    ∃ (Y : Matrix n n ℝ) (Z : Matrix m m ℝ),
      (∀ i j, 0 ≤ Y i j) ∧ (∀ k l, 0 ≤ Z k l) ∧ Y.PosDef ∧ Z.PosDef ∧
      ∀ (Y' : Matrix n n ℝ) (Z' : Matrix m m ℝ), ‖M - Y ⊗ₖ Z‖ ≤ ‖M - Y' ⊗ₖ Z'‖ := by
  classical
  let eₙ := Fintype.equivFin n
  let eₘ := Fintype.equivFin m
  let e : Fin (Fintype.card n) × Fin (Fintype.card m) ≃ n × m := eₙ.symm.prodCongr eₘ.symm
  let M' : Matrix (Fin (Fintype.card n) × Fin (Fintype.card m))
      (Fin (Fintype.card n) × Fin (Fintype.card m)) ℝ := M.submatrix e e
  have hM' : M'.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [isHermitian_iff_isSymm, IsSymm]
      ext a b
      have hsymm := hM.isHermitian.isSymm
      simpa [M'] using congr_fun₂ hsymm.eq (e a) (e b)
    · let y : n × m → ℝ := x ∘ e.symm
      have hy : y ≠ 0 := fun h0 ↦ hx (funext fun a ↦ by simpa [y] using congrFun h0 (e a))
      have hpos := hM.dotProduct_mulVec_pos hy
      simp only [star_trivial] at hpos ⊢
      have heq : x ⬝ᵥ (M' *ᵥ x) = y ⬝ᵥ (M *ᵥ y) := by
        simp only [dotProduct, Matrix.mulVec, M', submatrix_apply]
        rw [Fintype.sum_equiv e _ (fun a ↦ y a * ∑ b, M a (e b) * x b) fun _ ↦ by
          simp [y, Equiv.symm_apply_apply]]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        congr 1
        exact Fintype.sum_equiv e _ (fun b ↦ M p b * y b) fun _ ↦ by
          simp [y, Equiv.symm_apply_apply]
      rwa [heq]
  obtain ⟨Y₀, Z₀, hY_nn, hZ_nn, hY_pd, hZ_pd, _, _, hmin⟩ :=
    exists_nonneg_posDef_blockBanded_nearestKronecker (fun a b ↦ hnn (e a) (e b)) hM'
  let Y : Matrix n n ℝ := Y₀.submatrix eₙ eₙ
  let Z : Matrix m m ℝ := Z₀.submatrix eₘ eₘ
  have hY_pd' : Y.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [isHermitian_iff_isSymm, IsSymm]
      ext i j; simpa [Y] using congr_fun₂ hY_pd.isHermitian.isSymm.eq (eₙ i) (eₙ j)
    · let y := x ∘ eₙ.symm
      have hy : y ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by simpa [y] using congrFun h0 (eₙ i))
      have hpos := hY_pd.dotProduct_mulVec_pos hy
      simp only [star_trivial] at hpos ⊢
      have heq : x ⬝ᵥ (Y *ᵥ x) = y ⬝ᵥ (Y₀ *ᵥ y) := by
        simp only [dotProduct, Matrix.mulVec, Y, submatrix_apply]
        rw [Fintype.sum_equiv eₙ _ (fun i ↦ y i * ∑ j, Y₀ i (eₙ j) * x j) fun _ ↦ by simp [y]]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        congr 1
        exact Fintype.sum_equiv eₙ _ (fun j ↦ Y₀ p j * y j) fun _ ↦ by simp [y]
      rwa [heq]
  have hZ_pd' : Z.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [isHermitian_iff_isSymm, IsSymm]
      ext k l; simpa [Z] using congr_fun₂ hZ_pd.isHermitian.isSymm.eq (eₘ k) (eₘ l)
    · let y := x ∘ eₘ.symm
      have hy : y ≠ 0 := fun h0 ↦ hx (funext fun k ↦ by simpa [y] using congrFun h0 (eₘ k))
      have hpos := hZ_pd.dotProduct_mulVec_pos hy
      simp only [star_trivial] at hpos ⊢
      have heq : x ⬝ᵥ (Z *ᵥ x) = y ⬝ᵥ (Z₀ *ᵥ y) := by
        simp only [dotProduct, Matrix.mulVec, Z, submatrix_apply]
        rw [Fintype.sum_equiv eₘ _ (fun k ↦ y k * ∑ l, Z₀ k (eₘ l) * x l) fun _ ↦ by simp [y]]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        congr 1
        exact Fintype.sum_equiv eₘ _ (fun l ↦ Z₀ p l * y l) fun _ ↦ by simp [y]
      rwa [heq]
  refine ⟨Y, Z, fun i j ↦ hY_nn _ _, fun k l ↦ hZ_nn _ _, hY_pd', hZ_pd', fun Y' Z' ↦ ?_⟩
  rw [← frobenius_norm_submatrix_equiv e e (M - Y ⊗ₖ Z),
    ← frobenius_norm_submatrix_equiv e e (M - Y' ⊗ₖ Z')]
  change ‖M' - (Y ⊗ₖ Z).submatrix e e‖ ≤ ‖M' - (Y' ⊗ₖ Z').submatrix e e‖
  have hsub_kr : ∀ (A : Matrix n n ℝ) (B : Matrix m m ℝ),
      (A ⊗ₖ B).submatrix e e = A.submatrix eₙ.symm eₙ.symm ⊗ₖ B.submatrix eₘ.symm eₘ.symm :=
    fun _ _ ↦ rfl
  have hY_sub : Y.submatrix eₙ.symm eₙ.symm = Y₀ := by ext i j; simp [Y]
  have hZ_sub : Z.submatrix eₘ.symm eₘ.symm = Z₀ := by ext k l; simp [Z]
  rw [hsub_kr Y Z, hsub_kr Y' Z', hY_sub, hZ_sub]
  exact hmin _ _

/-- **Van Loan–Pitsianis Theorem 5.8 (Banded Nonnegative SPD Nearest Kronecker Product)**: if
`M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ` is entrywise nonnegative, symmetric positive
definite, block-banded with block bandwidth `p`, and has `q`-banded blocks, then there exist
entrywise nonnegative, symmetric positive definite factors `Y` (`p`-banded) and `Z` (`q`-banded)
minimizing `‖M - Y ⊗ₖ Z‖_F`. -/
theorem exists_nonneg_posDef_banded_nearestKronecker {n m : ℕ}
    {M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ} {p q : ℕ}
    (hnn : ∀ a b, 0 ≤ M a b) (hM : M.PosDef) (hbp : M.IsBlockBanded p)
    (hbq : M.IsBlockwiseBanded q) :
    ∃ (Y : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin m) (Fin m) ℝ),
      (∀ i j, 0 ≤ Y i j) ∧ (∀ k l, 0 ≤ Z k l) ∧ Y.PosDef ∧ Z.PosDef ∧
      Y.rectBandwidth ≤ p ∧ Z.rectBandwidth ≤ q ∧
      ∀ (Y' : Matrix (Fin n) (Fin n) ℝ) (Z' : Matrix (Fin m) (Fin m) ℝ),
        ‖M - Y ⊗ₖ Z‖ ≤ ‖M - Y' ⊗ₖ Z'‖ := by
  obtain ⟨Y, Z, hY_nn, hZ_nn, hY_pd, hZ_pd, hYp, hZq, hmin⟩ :=
    exists_nonneg_posDef_blockBanded_nearestKronecker hnn hM
  exact ⟨Y, Z, hY_nn, hZ_nn, hY_pd, hZ_pd, hYp p hbp, hZq q hbq, hmin⟩

/-- **Sharpness witness on `Fin 2 × Fin 3`**: `M = I₂ ⊗ (I₃ + 11ᵀ)` is entrywise nonnegative,
symmetric positive definite, and block-diagonal (`IsBlockBanded 0`), yet every nearest Kronecker
product minimizer `(Y, Z)` satisfies `Y.rectBandwidth = 0` while `Z` is completely dense
(`∀ k l, Z k l ≠ 0` and `Z.rectBandwidth = 2`), demonstrating that block-bandedness alone does not
imply bandedness of `Z` without blockwise bandedness. -/
theorem exists_blockBanded_posDef_dense_nearestKronecker_fin_two_three :
    ∃ (M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ),
      (∀ a b, 0 ≤ M a b) ∧ M.PosDef ∧ M.IsBlockBanded 0 ∧
      ∀ (Y : Matrix (Fin 2) (Fin 2) ℝ) (Z : Matrix (Fin 3) (Fin 3) ℝ),
        (∀ Y' Z', ‖M - Y ⊗ₖ Z‖ ≤ ‖M - Y' ⊗ₖ Z'‖) →
        (∀ k l : Fin 3, Z k l ≠ 0) ∧ Z.rectBandwidth = 2 := by
  let B : Matrix (Fin 3) (Fin 3) ℝ := 1 + Matrix.of fun _ _ ↦ 1
  let M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ B
  have hB_pd : B.PosDef := by
    have h1 : (Matrix.of fun _ _ : Fin 3 ↦ (1 : ℝ)).PosSemidef := by
      have heq : (Matrix.of fun _ _ : Fin 3 ↦ (1 : ℝ)) = vecMulVec (fun _ ↦ 1) (fun _ ↦ 1) := by
        ext k l; simp [vecMulVec_apply]
      rw [heq]
      simpa only [star_trivial] using posSemidef_vecMulVec_self_star (fun _ : Fin 3 ↦ (1 : ℝ))
    exact PosDef.one.add_posSemidef h1
  have hM_nn : ∀ a b, 0 ≤ M a b := fun ⟨i, k⟩ ⟨j, l⟩ ↦ by
    simp only [M, kroneckerMap_apply, B, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
    by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl]
  have hM_bp : M.IsBlockBanded 0 :=
    kronecker_isBlockBanded_of_hasRectBandwidth (hasRectBandwidth_iff_rectBandwidth_le _ 0 |>.mpr
      (rectBandwidth_one 2).le)
  refine ⟨M, hM_nn, PosDef.one.kronecker hB_pd, hM_bp, fun Y Z hmin ↦ ?_⟩
  have hle0 : ‖M - Y ⊗ₖ Z‖ ≤ ‖M - (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ B‖ := hmin 1 B
  have heq : M = Y ⊗ₖ Z := by
    have h0 : ‖M - Y ⊗ₖ Z‖ ≤ 0 := by simpa [M] using hle0
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))
  have h00_ne : Y 0 0 ≠ 0 := fun h0 ↦ by
    have hentry := congr_fun₂ heq (0, 0) (0, 0)
    simp [M, B, kroneckerMap_apply, h0] at hentry
  have hZ_ne : ∀ k l : Fin 3, Z k l ≠ 0 := fun k l hZ0 ↦ by
    have hentry := congr_fun₂ heq (0, k) (0, l)
    have hB_pos : 0 < B k l := by
      simp only [B, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
      split_ifs <;> norm_num
    have hB_zero : B k l = 0 := by
      simpa [M, kroneckerMap_apply, hZ0] using hentry
    linarith
  refine ⟨hZ_ne, le_antisymm (by simpa using Z.rectBandwidth_le_max_pred) ?_⟩
  simpa using natAbs_sub_le_rectBandwidth_of_ne_zero (hZ_ne 0 2)

end VanLoanPitsianis

end Matrix
