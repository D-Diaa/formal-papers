module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Chebyshev

/-!
# Mutual Coherence and Two-Basis Uncertainty Principles

Finite-dimensional two-basis mutual coherence, unitary transition matrices between orthonormal
bases, expansion support cardinality, and the Elad–Bruckstein / Donoho–Huo multiplicative and
additive support uncertainty principles over `𝕜` (`[RCLike 𝕜]`), together with concrete sharpness
and non-vacuity witnesses on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

* `OrthonormalBasis.transitionMatrix`: transition matrix `Matrix.of fun i j ↦ ⟪b₁ i, b₂ j⟫_𝕜`
  between two finite orthonormal bases `b₁` and `b₂`, with `transitionMatrix_def`,
  `transitionMatrix_apply`, `transitionMatrix_apply_eq_repr`, `transitionMatrix_conjTranspose`,
  `transitionMatrix_self`, `transitionMatrix_mul`, `transitionMatrix_conjTranspose_mul`,
  `transitionMatrix_mul_conjTranspose`, `transitionMatrix_mem_unitaryGroup`,
  `sum_norm_sq_transitionMatrix_col`, `sum_norm_sq_transitionMatrix_row`,
  `sum_sum_norm_sq_transitionMatrix`, and `sum_sum_norm_sq_transitionMatrix_eq_card_right`.
* `OrthonormalBasis.mutualCoherence`: mutual coherence
  `max_{i, j} ‖⟪b₁ i, b₂ j⟫_𝕜‖` for nonempty finite index types, with `mutualCoherence_def`,
  `norm_inner_le_mutualCoherence`, `mutualCoherence_le_iff`,
  `exists_norm_inner_eq_mutualCoherence`, `mutualCoherence_nonneg`, `mutualCoherence_symm`,
  `mutualCoherence_self`, `mutualCoherence_le_one`, `one_div_sqrt_card_le_mutualCoherence`,
  `one_div_sqrt_card_right_le_mutualCoherence`, `one_div_sqrt_finrank_le_mutualCoherence`, and
  `mutualCoherence_pos`.
* `OrthonormalBasis.supportCard`: cardinality of the support of `b.repr f`, with `supportCard_def`,
  `supportCard_eq_ncard_support`, `supportCard_zero`, `supportCard_eq_zero_iff`,
  `supportCard_pos_iff`, `supportCard_pos_of_ne_zero`, `supportCard_le_card`,
  `supportCard_basis_self`, `supportCard_neg`, `supportCard_smul`, `supportCard_add_le`, and the
  $\ell^1$–$\ell^2$ Cauchy–Schwarz bound `sum_norm_repr_le_norm_mul_sqrt_supportCard`.
* Elad–Bruckstein / Donoho–Huo uncertainty bounds:
  `OrthonormalBasis.norm_sq_le_sum_norm_repr_mul_sum_norm_repr`,
  `OrthonormalBasis.norm_sq_le_mul_sum_norm_repr`,
  `OrthonormalBasis.norm_sq_le_mutualCoherence_mul_sum_norm_repr`,
  `OrthonormalBasis.one_div_le_sqrt_supportCard_mul_sqrt_supportCard`,
  `OrthonormalBasis.one_div_mutualCoherence_le_sqrt_supportCard_mul_sqrt_supportCard`,
  `OrthonormalBasis.one_div_sq_le_supportCard_mul_supportCard`,
  `OrthonormalBasis.one_div_mutualCoherence_sq_le_supportCard_mul_supportCard`,
  `OrthonormalBasis.two_div_le_supportCard_add_supportCard`,
  `OrthonormalBasis.two_div_mutualCoherence_le_supportCard_add_supportCard`,
  `OrthonormalBasis.two_le_supportCard_mul_supportCard`,
  `OrthonormalBasis.three_le_supportCard_add_supportCard`,
  `OrthonormalBasis.max_two_le_supportCard_mul_supportCard`,
  `OrthonormalBasis.max_three_le_supportCard_add_supportCard`,
  `OrthonormalBasis.two_le_supportCard_mul_supportCard_of_lt_one`,
  `OrthonormalBasis.three_le_supportCard_add_supportCard_of_lt_one`,
  `OrthonormalBasis.max_two_le_supportCard_mul_supportCard_of_lt_one`, and
  `OrthonormalBasis.max_three_le_supportCard_add_supportCard_of_lt_one`.
* Sharpness and non-vacuity witnesses on `EuclideanSpace ℂ (Fin 2)`:
  `OrthonormalBasis.hadamardBasisTwo`, `OrthonormalBasis.hadamardBasisTwo_apply_zero`,
  `OrthonormalBasis.hadamardBasisTwo_apply_one`,
  `OrthonormalBasis.hadamardBasisTwo_repr_apply_zero`,
  `OrthonormalBasis.hadamardBasisTwo_repr_apply_one`,
  `OrthonormalBasis.mutualCoherence_basisFun_self`,
  `OrthonormalBasis.supportCard_basisFun_zero_mul_self`,
  `OrthonormalBasis.supportCard_basisFun_zero_add_self`,
  `OrthonormalBasis.mutualCoherence_basisFun_hadamardBasisTwo`,
  `OrthonormalBasis.mutualCoherence_basisFun_hadamardBasisTwo_lt_one`,
  `OrthonormalBasis.two_le_supportCard_mul_supportCard_hadamardBasisTwo`,
  `OrthonormalBasis.three_le_supportCard_add_supportCard_hadamardBasisTwo`,
  `OrthonormalBasis.supportCard_hadamardBasisTwo_basisFun_zero`,
  `OrthonormalBasis.supportCard_basisFun_zero_mul_hadamardBasisTwo`, and
  `OrthonormalBasis.supportCard_basisFun_zero_add_hadamardBasisTwo`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix ComplexConjugate

namespace OrthonormalBasis

section TransitionMatrix

variable {𝕜 E ι₁ ι₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [Fintype ι₁] [Fintype ι₂]

/-- The unitary transition matrix between two finite orthonormal bases `b₁` and `b₂`, whose
`(i, j)`-entry is `⟪b₁ i, b₂ j⟫_𝕜`. -/
noncomputable def transitionMatrix (b₁ : OrthonormalBasis ι₁ 𝕜 E)
    (b₂ : OrthonormalBasis ι₂ 𝕜 E) : Matrix ι₁ ι₂ 𝕜 :=
  Matrix.of fun i j ↦ ⟪b₁ i, b₂ j⟫_𝕜

/-- Definitional formula for `OrthonormalBasis.transitionMatrix`. -/
theorem transitionMatrix_def (b₁ : OrthonormalBasis ι₁ 𝕜 E) (b₂ : OrthonormalBasis ι₂ 𝕜 E) :
    b₁.transitionMatrix b₂ = Matrix.of fun i j ↦ ⟪b₁ i, b₂ j⟫_𝕜 :=
  rfl

/-- Entrywise evaluation of `OrthonormalBasis.transitionMatrix`. -/
@[simp, grind =]
theorem transitionMatrix_apply (b₁ : OrthonormalBasis ι₁ 𝕜 E) (b₂ : OrthonormalBasis ι₂ 𝕜 E)
    (i : ι₁) (j : ι₂) : b₁.transitionMatrix b₂ i j = ⟪b₁ i, b₂ j⟫_𝕜 :=
  rfl

/-- Each column of `b₁.transitionMatrix b₂` records the coordinates of `b₂ j` in `b₁`. -/
theorem transitionMatrix_apply_eq_repr (b₁ : OrthonormalBasis ι₁ 𝕜 E)
    (b₂ : OrthonormalBasis ι₂ 𝕜 E) (i : ι₁) (j : ι₂) :
    b₁.transitionMatrix b₂ i j = b₁.repr (b₂ j) i := by
  rw [transitionMatrix_apply, b₁.repr_apply_apply]

/-- Reversing the order of bases takes the conjugate transpose of the transition matrix. -/
theorem transitionMatrix_conjTranspose (b₁ : OrthonormalBasis ι₁ 𝕜 E)
    (b₂ : OrthonormalBasis ι₂ 𝕜 E) :
    (b₁.transitionMatrix b₂)ᴴ = b₂.transitionMatrix b₁ := by
  ext j i
  simp [Matrix.conjTranspose_apply, inner_conj_symm]

/-- The transition matrix from an orthonormal basis to itself is the identity matrix. -/
theorem transitionMatrix_self [DecidableEq ι₁] (b₁ : OrthonormalBasis ι₁ 𝕜 E) :
    b₁.transitionMatrix b₁ = 1 := by
  ext i j
  simp [b₁.inner_eq_ite, Matrix.one_apply]

/-- Composing transition matrices across three orthonormal bases multiplies them. -/
theorem transitionMatrix_mul {ι₃ : Type*} [Fintype ι₃] (b₁ : OrthonormalBasis ι₁ 𝕜 E)
    (b₂ : OrthonormalBasis ι₂ 𝕜 E) (b₃ : OrthonormalBasis ι₃ 𝕜 E) :
    b₁.transitionMatrix b₂ * b₂.transitionMatrix b₃ = b₁.transitionMatrix b₃ := by
  ext i k
  simp [Matrix.mul_apply, b₂.sum_inner_mul_inner]

/-- Left multiplication of `b₁.transitionMatrix b₂` by its conjugate transpose equals `1`. -/
theorem transitionMatrix_conjTranspose_mul [DecidableEq ι₂] (b₁ : OrthonormalBasis ι₁ 𝕜 E)
    (b₂ : OrthonormalBasis ι₂ 𝕜 E) :
    (b₁.transitionMatrix b₂)ᴴ * b₁.transitionMatrix b₂ = 1 := by
  rw [transitionMatrix_conjTranspose, transitionMatrix_mul, transitionMatrix_self]

/-- Right multiplication of `b₁.transitionMatrix b₂` by its conjugate transpose equals `1`. -/
theorem transitionMatrix_mul_conjTranspose [DecidableEq ι₁] (b₁ : OrthonormalBasis ι₁ 𝕜 E)
    (b₂ : OrthonormalBasis ι₂ 𝕜 E) :
    b₁.transitionMatrix b₂ * (b₁.transitionMatrix b₂)ᴴ = 1 := by
  rw [transitionMatrix_conjTranspose, transitionMatrix_mul, transitionMatrix_self]

/-- For bases with the same index type, `transitionMatrix` lies in `Matrix.unitaryGroup`. -/
theorem transitionMatrix_mem_unitaryGroup [DecidableEq ι₁] (b₁ b₂ : OrthonormalBasis ι₁ 𝕜 E) :
    b₁.transitionMatrix b₂ ∈ Matrix.unitaryGroup ι₁ 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff']
  exact transitionMatrix_conjTranspose_mul b₁ b₂

/-- Each column of `b₁.transitionMatrix b₂` is a unit vector in `ℓ²(ι₁)`. -/
theorem sum_norm_sq_transitionMatrix_col (b₁ : OrthonormalBasis ι₁ 𝕜 E)
    (b₂ : OrthonormalBasis ι₂ 𝕜 E) (j : ι₂) :
    ∑ i : ι₁, ‖b₁.transitionMatrix b₂ i j‖ ^ 2 = 1 := by
  simp_rw [transitionMatrix_apply, b₁.sum_sq_norm_inner_right, b₂.norm_eq_one, one_pow]

/-- Each row of `b₁.transitionMatrix b₂` is a unit vector in `ℓ²(ι₂)`. -/
theorem sum_norm_sq_transitionMatrix_row (b₁ : OrthonormalBasis ι₁ 𝕜 E)
    (b₂ : OrthonormalBasis ι₂ 𝕜 E) (i : ι₁) :
    ∑ j : ι₂, ‖b₁.transitionMatrix b₂ i j‖ ^ 2 = 1 := by
  simp_rw [transitionMatrix_apply, b₂.sum_sq_norm_inner_left, b₁.norm_eq_one, one_pow]

/-- The squared Frobenius norm of `b₁.transitionMatrix b₂` equals `Fintype.card ι₁`. -/
theorem sum_sum_norm_sq_transitionMatrix (b₁ : OrthonormalBasis ι₁ 𝕜 E)
    (b₂ : OrthonormalBasis ι₂ 𝕜 E) :
    ∑ i : ι₁, ∑ j : ι₂, ‖b₁.transitionMatrix b₂ i j‖ ^ 2 = Fintype.card ι₁ := by
  simp_rw [sum_norm_sq_transitionMatrix_row]
  simp

/-- The squared Frobenius norm of `b₁.transitionMatrix b₂` equals `Fintype.card ι₂`. -/
theorem sum_sum_norm_sq_transitionMatrix_eq_card_right (b₁ : OrthonormalBasis ι₁ 𝕜 E)
    (b₂ : OrthonormalBasis ι₂ 𝕜 E) :
    ∑ i : ι₁, ∑ j : ι₂, ‖b₁.transitionMatrix b₂ i j‖ ^ 2 = Fintype.card ι₂ := by
  rw [Finset.sum_comm]
  simp_rw [sum_norm_sq_transitionMatrix_col]
  simp

end TransitionMatrix

section MutualCoherence

variable {𝕜 E ι₁ ι₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [Fintype ι₁] [Fintype ι₂] [Nonempty ι₁] [Nonempty ι₂]

/-- The mutual coherence of two finite orthonormal bases `b₁` and `b₂` with nonempty index types,
defined as the maximum modulus `max_{i, j} ‖⟪b₁ i, b₂ j⟫_𝕜‖`. -/
noncomputable def mutualCoherence (b₁ : OrthonormalBasis ι₁ 𝕜 E)
    (b₂ : OrthonormalBasis ι₂ 𝕜 E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : ι₁ × ι₂ ↦ ‖⟪b₁ p.1, b₂ p.2⟫_𝕜‖

/-- Definitional formula for `OrthonormalBasis.mutualCoherence`. -/
theorem mutualCoherence_def (b₁ : OrthonormalBasis ι₁ 𝕜 E) (b₂ : OrthonormalBasis ι₂ 𝕜 E) :
    b₁.mutualCoherence b₂ =
      Finset.univ.sup' Finset.univ_nonempty fun p : ι₁ × ι₂ ↦ ‖⟪b₁ p.1, b₂ p.2⟫_𝕜‖ :=
  rfl

/-- Every cross-basis inner product is bounded in norm by `b₁.mutualCoherence b₂`. -/
theorem norm_inner_le_mutualCoherence (b₁ : OrthonormalBasis ι₁ 𝕜 E)
    (b₂ : OrthonormalBasis ι₂ 𝕜 E) (i : ι₁) (j : ι₂) :
    ‖⟪b₁ i, b₂ j⟫_𝕜‖ ≤ b₁.mutualCoherence b₂ :=
  Finset.le_sup' (fun p : ι₁ × ι₂ ↦ ‖⟪b₁ p.1, b₂ p.2⟫_𝕜‖) (Finset.mem_univ (i, j))

/-- Characterization of upper bounds on `b₁.mutualCoherence b₂` as uniform pairwise bounds. -/
theorem mutualCoherence_le_iff (b₁ : OrthonormalBasis ι₁ 𝕜 E) (b₂ : OrthonormalBasis ι₂ 𝕜 E)
    {C : ℝ} : b₁.mutualCoherence b₂ ≤ C ↔ ∀ i j, ‖⟪b₁ i, b₂ j⟫_𝕜‖ ≤ C := by
  simp only [mutualCoherence_def, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left,
    Prod.forall]

/-- Mutual coherence is attained at some pair of basis vectors `(i, j)`. -/
theorem exists_norm_inner_eq_mutualCoherence (b₁ : OrthonormalBasis ι₁ 𝕜 E)
    (b₂ : OrthonormalBasis ι₂ 𝕜 E) :
    ∃ i j, ‖⟪b₁ i, b₂ j⟫_𝕜‖ = b₁.mutualCoherence b₂ := by
  obtain ⟨⟨i, j⟩, -, hij⟩ :=
    Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (ι₁ × ι₂)))
      Finset.univ_nonempty (fun p : ι₁ × ι₂ ↦ ‖⟪b₁ p.1, b₂ p.2⟫_𝕜‖)
  exact ⟨i, j, hij.symm⟩

/-- Mutual coherence is nonnegative. -/
theorem mutualCoherence_nonneg (b₁ : OrthonormalBasis ι₁ 𝕜 E) (b₂ : OrthonormalBasis ι₂ 𝕜 E) :
    0 ≤ b₁.mutualCoherence b₂ := by
  obtain ⟨i⟩ := ‹Nonempty ι₁›
  obtain ⟨j⟩ := ‹Nonempty ι₂›
  exact (norm_nonneg _).trans (b₁.norm_inner_le_mutualCoherence b₂ i j)

/-- Mutual coherence is symmetric in its two basis arguments. -/
theorem mutualCoherence_symm (b₁ : OrthonormalBasis ι₁ 𝕜 E) (b₂ : OrthonormalBasis ι₂ 𝕜 E) :
    b₁.mutualCoherence b₂ = b₂.mutualCoherence b₁ := by
  refine le_antisymm ?_ ?_ <;> rw [mutualCoherence_le_iff] <;> intro i j
  · rw [← inner_conj_symm, RCLike.norm_conj]
    exact b₂.norm_inner_le_mutualCoherence b₁ j i
  · rw [← inner_conj_symm, RCLike.norm_conj]
    exact b₁.norm_inner_le_mutualCoherence b₂ j i

/-- The mutual coherence of an orthonormal basis with itself is `1`. -/
theorem mutualCoherence_self (b₁ : OrthonormalBasis ι₁ 𝕜 E) :
    b₁.mutualCoherence b₁ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [mutualCoherence_le_iff]
    intro i j
    exact (norm_inner_le_norm _ _).trans_eq (by simp)
  · obtain ⟨i⟩ := ‹Nonempty ι₁›
    calc
      (1 : ℝ) = ‖⟪b₁ i, b₁ i⟫_𝕜‖ := by simp
      _ ≤ b₁.mutualCoherence b₁ := b₁.norm_inner_le_mutualCoherence b₁ i i

/-- Universal upper bound `b₁.mutualCoherence b₂ ≤ 1`. -/
theorem mutualCoherence_le_one (b₁ : OrthonormalBasis ι₁ 𝕜 E) (b₂ : OrthonormalBasis ι₂ 𝕜 E) :
    b₁.mutualCoherence b₂ ≤ 1 :=
  (b₁.mutualCoherence_le_iff b₂).mpr fun i j ↦ (norm_inner_le_norm _ _).trans_eq (by simp)

/-- Universal lower bound `1 / √(card ι₁) ≤ b₁.mutualCoherence b₂`. -/
theorem one_div_sqrt_card_le_mutualCoherence (b₁ : OrthonormalBasis ι₁ 𝕜 E)
    (b₂ : OrthonormalBasis ι₂ 𝕜 E) :
    1 / Real.sqrt (Fintype.card ι₁) ≤ b₁.mutualCoherence b₂ := by
  obtain ⟨j⟩ := ‹Nonempty ι₂›
  have hcol : ∑ i : ι₁, ‖⟪b₁ i, b₂ j⟫_𝕜‖ ^ 2 = 1 := by
    rw [b₁.sum_sq_norm_inner_right, b₂.norm_eq_one, one_pow]
  have hle : (1 : ℝ) ≤ (Fintype.card ι₁ : ℝ) * b₁.mutualCoherence b₂ ^ 2 := by
    calc
      (1 : ℝ) = ∑ i : ι₁, ‖⟪b₁ i, b₂ j⟫_𝕜‖ ^ 2 := hcol.symm
      _ ≤ ∑ _i : ι₁, b₁.mutualCoherence b₂ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact sq_le_sq' (by linarith [norm_nonneg ⟪b₁ i, b₂ j⟫_𝕜, b₁.mutualCoherence_nonneg b₂])
          (b₁.norm_inner_le_mutualCoherence b₂ i j)
      _ = (Fintype.card ι₁ : ℝ) * b₁.mutualCoherence b₂ ^ 2 := by simp
  have hcard_pos : (0 : ℝ) < Fintype.card ι₁ := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : (1 / Real.sqrt (Fintype.card ι₁)) ^ 2 ≤ b₁.mutualCoherence b₂ ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt hcard_pos.le, div_le_iff₀ hcard_pos]
    linarith
  exact (sq_le_sq₀ (by positivity) (b₁.mutualCoherence_nonneg b₂)).mp hsq

/-- Universal lower bound `1 / √(card ι₂) ≤ b₁.mutualCoherence b₂`. -/
theorem one_div_sqrt_card_right_le_mutualCoherence (b₁ : OrthonormalBasis ι₁ 𝕜 E)
    (b₂ : OrthonormalBasis ι₂ 𝕜 E) :
    1 / Real.sqrt (Fintype.card ι₂) ≤ b₁.mutualCoherence b₂ := by
  rw [mutualCoherence_symm]
  exact b₂.one_div_sqrt_card_le_mutualCoherence b₁

/-- Universal dimension lower bound `1 / √(finrank 𝕜 E) ≤ b₁.mutualCoherence b₂`. -/
theorem one_div_sqrt_finrank_le_mutualCoherence (b₁ : OrthonormalBasis ι₁ 𝕜 E)
    (b₂ : OrthonormalBasis ι₂ 𝕜 E) :
    1 / Real.sqrt (Module.finrank 𝕜 E) ≤ b₁.mutualCoherence b₂ := by
  rw [Module.finrank_eq_card_basis b₁.toBasis]
  exact b₁.one_div_sqrt_card_le_mutualCoherence b₂

/-- Mutual coherence of two nonempty finite orthonormal bases is strictly positive. -/
theorem mutualCoherence_pos (b₁ : OrthonormalBasis ι₁ 𝕜 E) (b₂ : OrthonormalBasis ι₂ 𝕜 E) :
    0 < b₁.mutualCoherence b₂ := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι₁ := Nat.cast_pos.mpr Fintype.card_pos
  exact lt_of_lt_of_le (by positivity) (b₁.one_div_sqrt_card_le_mutualCoherence b₂)

end MutualCoherence

section SupportCard

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- The expansion support cardinality of `f : E` with respect to an orthonormal basis `b`,
counting the indices `i : ι` where `b.repr f i ≠ 0`. -/
noncomputable def supportCard (b : OrthonormalBasis ι 𝕜 E) (f : E) : ℕ := by
  classical exact (Finset.univ.filter fun i ↦ b.repr f i ≠ 0).card

/-- Definitional formula for `OrthonormalBasis.supportCard`. -/
theorem supportCard_def (b : OrthonormalBasis ι 𝕜 E) (f : E) :
    b.supportCard f = by classical exact (Finset.univ.filter fun i ↦ b.repr f i ≠ 0).card :=
  rfl

/-- `b.supportCard f` equals the cardinality of `Function.support (b.repr f)`. -/
theorem supportCard_eq_ncard_support (b : OrthonormalBasis ι 𝕜 E) (f : E) :
    b.supportCard f = (Function.support (b.repr f)).ncard := by
  classical
  rw [supportCard_def]
  have hcoe :
      ((Finset.univ.filter fun i ↦ b.repr f i ≠ 0 : Finset ι) : Set ι) =
        Function.support (b.repr f) := by
    ext i
    simp
  rw [← hcoe, Set.ncard_coe_finset]

@[simp]
theorem supportCard_zero (b : OrthonormalBasis ι 𝕜 E) : b.supportCard 0 = 0 := by
  classical
  simp [supportCard_def]

/-- `b.supportCard f = 0` if and only if `f = 0`. -/
theorem supportCard_eq_zero_iff (b : OrthonormalBasis ι 𝕜 E) (f : E) :
    b.supportCard f = 0 ↔ f = 0 := by
  classical
  rw [supportCard_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    apply b.repr.injective
    ext i
    simpa using h (Finset.mem_univ i)
  · rintro rfl i -
    simp

/-- `0 < b.supportCard f` if and only if `f ≠ 0`. -/
theorem supportCard_pos_iff (b : OrthonormalBasis ι 𝕜 E) (f : E) :
    0 < b.supportCard f ↔ f ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, b.supportCard_eq_zero_iff]

/-- Every nonzero vector has strictly positive expansion support cardinality. -/
theorem supportCard_pos_of_ne_zero (b : OrthonormalBasis ι 𝕜 E) {f : E} (hf : f ≠ 0) :
    0 < b.supportCard f :=
  (b.supportCard_pos_iff f).mpr hf

/-- Expansion support cardinality is bounded above by `Fintype.card ι`. -/
theorem supportCard_le_card (b : OrthonormalBasis ι 𝕜 E) (f : E) :
    b.supportCard f ≤ Fintype.card ι := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- A basis vector `b i` has expansion support cardinality `1` in `b`. -/
@[simp]
theorem supportCard_basis_self (b : OrthonormalBasis ι 𝕜 E) (i : ι) :
    b.supportCard (b i) = 1 := by
  classical
  have hfilt : (Finset.univ.filter fun j ↦ b.repr (b i) j ≠ 0) = {i} := by
    ext j
    simp [eq_comm]
  rw [supportCard_def, hfilt, Finset.card_singleton]

@[simp]
theorem supportCard_neg (b : OrthonormalBasis ι 𝕜 E) (f : E) :
    b.supportCard (-f) = b.supportCard f := by
  classical
  simp [supportCard_def]

/-- Scaling by a nonzero scalar preserves expansion support cardinality. -/
theorem supportCard_smul (b : OrthonormalBasis ι 𝕜 E) {c : 𝕜} (hc : c ≠ 0) (f : E) :
    b.supportCard (c • f) = b.supportCard f := by
  classical
  simp [supportCard_def, hc]

/-- Subadditivity of expansion support cardinality under vector addition. -/
theorem supportCard_add_le (b : OrthonormalBasis ι 𝕜 E) (f g : E) :
    b.supportCard (f + g) ≤ b.supportCard f + b.supportCard g := by
  classical
  have hsub :
      Finset.univ.filter (fun i ↦ b.repr (f + g) i ≠ 0) ⊆
        Finset.univ.filter (fun i ↦ b.repr f i ≠ 0) ∪
          Finset.univ.filter (fun i ↦ b.repr g i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      map_add, PiLp.add_apply] at hi ⊢
    by_contra! h
    exact hi (by simp [h.1, h.2])
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- $\ell^1$–$\ell^2$ Cauchy–Schwarz bound for orthonormal expansion coefficients:
`∑ i, ‖b.repr f i‖ ≤ ‖f‖ * √(b.supportCard f)`. -/
theorem sum_norm_repr_le_norm_mul_sqrt_supportCard (b : OrthonormalBasis ι 𝕜 E) (f : E) :
    ∑ i : ι, ‖b.repr f i‖ ≤ ‖f‖ * Real.sqrt (b.supportCard f) := by
  classical
  set S : Finset ι := Finset.univ.filter fun i ↦ b.repr f i ≠ 0
  have hS_card : S.card = b.supportCard f := rfl
  have hsum_S : ∑ i : ι, ‖b.repr f i‖ = ∑ i ∈ S, ‖b.repr f i‖ := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]
  have hcs : (∑ i ∈ S, ‖b.repr f i‖) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖b.repr f i‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hsum_sq : ∑ i ∈ S, ‖b.repr f i‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    have hparseval : ∑ i : ι, ‖b.repr f i‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [← EuclideanSpace.norm_sq_eq (b.repr f), b.repr.norm_map]
    calc
      ∑ i ∈ S, ‖b.repr f i‖ ^ 2 ≤ ∑ i : ι, ‖b.repr f i‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg _
      _ = ‖f‖ ^ 2 := hparseval
  have hsq :
      (∑ i : ι, ‖b.repr f i‖) ^ 2 ≤ (‖f‖ * Real.sqrt (b.supportCard f)) ^ 2 := by
    rw [hsum_S, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← hS_card, mul_comm (‖f‖ ^ 2)]
    exact hcs.trans (mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg _))
  exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)).mp hsq

end SupportCard

section UncertaintyPrinciples

variable {𝕜 E ι₁ ι₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [Fintype ι₁] [Fintype ι₂]

/-- Cross-basis expansion bound for `‖f‖ ^ 2` in terms of `b₁` and `b₂` coefficients and the
cross-basis inner products `⟪b₁ i, b₂ j⟫_𝕜`. -/
theorem norm_sq_le_sum_norm_repr_mul_sum_norm_repr (b₁ : OrthonormalBasis ι₁ 𝕜 E)
    (b₂ : OrthonormalBasis ι₂ 𝕜 E) (f : E) :
    ‖f‖ ^ 2 ≤ ∑ i : ι₁, ∑ j : ι₂, ‖b₁.repr f i‖ * ‖b₂.repr f j‖ * ‖⟪b₁ i, b₂ j⟫_𝕜‖ := by
  have hinner :
      ⟪f, f⟫_𝕜 =
        ∑ i : ι₁, ∑ j : ι₂, starRingEnd 𝕜 (b₁.repr f i) * b₂.repr f j * ⟪b₁ i, b₂ j⟫_𝕜 := by
    calc
      ⟪f, f⟫_𝕜 = ⟪∑ i : ι₁, b₁.repr f i • b₁ i, ∑ j : ι₂, b₂.repr f j • b₂ j⟫_𝕜 := by
        rw [b₁.sum_repr, b₂.sum_repr]
      _ = ∑ i : ι₁, ∑ j : ι₂, starRingEnd 𝕜 (b₁.repr f i) * b₂.repr f j * ⟪b₁ i, b₂ j⟫_𝕜 := by
        simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, mul_assoc]
  calc
    ‖f‖ ^ 2 = RCLike.re ⟪f, f⟫_𝕜 := (inner_self_eq_norm_sq (𝕜 := 𝕜) f).symm
    _ = ‖⟪f, f⟫_𝕜‖ := inner_self_re_eq_norm (𝕜 := 𝕜) f
    _ = ‖∑ i : ι₁, ∑ j : ι₂,
        starRingEnd 𝕜 (b₁.repr f i) * b₂.repr f j * ⟪b₁ i, b₂ j⟫_𝕜‖ := by
      rw [hinner]
    _ ≤ ∑ i : ι₁, ‖∑ j : ι₂,
        starRingEnd 𝕜 (b₁.repr f i) * b₂.repr f j * ⟪b₁ i, b₂ j⟫_𝕜‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i : ι₁, ∑ j : ι₂,
        ‖starRingEnd 𝕜 (b₁.repr f i) * b₂.repr f j * ⟪b₁ i, b₂ j⟫_𝕜‖ :=
      Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
    _ = ∑ i : ι₁, ∑ j : ι₂, ‖b₁.repr f i‖ * ‖b₂.repr f j‖ * ‖⟪b₁ i, b₂ j⟫_𝕜‖ := by
      simp_rw [norm_mul, RCLike.norm_conj]

variable [Nonempty ι₁] [Nonempty ι₂]

/-- Cross-basis $\ell^1$–$\ell^2$ bound: `‖f‖ ^ 2 ≤ C * (∑ i, ‖b₁.repr f i‖) * (∑ j, ‖b₂.repr f j‖)`
for any coherence upper bound `C ≥ b₁.mutualCoherence b₂`. -/
theorem norm_sq_le_mul_sum_norm_repr {b₁ : OrthonormalBasis ι₁ 𝕜 E}
    {b₂ : OrthonormalBasis ι₂ 𝕜 E} {C : ℝ} (hC : b₁.mutualCoherence b₂ ≤ C) (f : E) :
    ‖f‖ ^ 2 ≤ C * (∑ i : ι₁, ‖b₁.repr f i‖) * (∑ j : ι₂, ‖b₂.repr f j‖) := by
  have h1 := b₁.norm_sq_le_sum_norm_repr_mul_sum_norm_repr b₂ f
  have h2 :
      ∑ i : ι₁, ∑ j : ι₂, ‖b₁.repr f i‖ * ‖b₂.repr f j‖ * ‖⟪b₁ i, b₂ j⟫_𝕜‖ ≤
        ∑ i : ι₁, ∑ j : ι₂, ‖b₁.repr f i‖ * ‖b₂.repr f j‖ * C := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_left ((b₁.norm_inner_le_mutualCoherence b₂ i j).trans hC)
      (by positivity)
  refine h1.trans (h2.trans_eq ?_)
  calc
    ∑ i : ι₁, ∑ j : ι₂, ‖b₁.repr f i‖ * ‖b₂.repr f j‖ * C
      = ∑ i : ι₁, (C * ‖b₁.repr f i‖) * ∑ j : ι₂, ‖b₂.repr f j‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    _ = C * (∑ i : ι₁, ‖b₁.repr f i‖) * (∑ j : ι₂, ‖b₂.repr f j‖) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Specialization of `norm_sq_le_mul_sum_norm_repr` at `C = b₁.mutualCoherence b₂`. -/
theorem norm_sq_le_mutualCoherence_mul_sum_norm_repr (b₁ : OrthonormalBasis ι₁ 𝕜 E)
    (b₂ : OrthonormalBasis ι₂ 𝕜 E) (f : E) :
    ‖f‖ ^ 2 ≤
      b₁.mutualCoherence b₂ * (∑ i : ι₁, ‖b₁.repr f i‖) * (∑ j : ι₂, ‖b₂.repr f j‖) :=
  norm_sq_le_mul_sum_norm_repr le_rfl f

/-- Geometric-mean Elad–Bruckstein / Donoho–Huo uncertainty inequality: for any `f ≠ 0` and any
`C ≥ b₁.mutualCoherence b₂`, `1 / C ≤ √(b₁.supportCard f) * √(b₂.supportCard f)`. -/
theorem one_div_le_sqrt_supportCard_mul_sqrt_supportCard {b₁ : OrthonormalBasis ι₁ 𝕜 E}
    {b₂ : OrthonormalBasis ι₂ 𝕜 E} {C : ℝ} (hC : b₁.mutualCoherence b₂ ≤ C)
    {f : E} (hf : f ≠ 0) :
    1 / C ≤ Real.sqrt (b₁.supportCard f) * Real.sqrt (b₂.supportCard f) := by
  have hC_pos : 0 < C := (b₁.mutualCoherence_pos b₂).trans_le hC
  have hnorm_pos : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
  have hmul :
      ‖f‖ ^ 2 ≤
        C * (Real.sqrt (b₁.supportCard f) * Real.sqrt (b₂.supportCard f)) * ‖f‖ ^ 2 := by
    calc
      ‖f‖ ^ 2 ≤ C * (∑ i : ι₁, ‖b₁.repr f i‖) * (∑ j : ι₂, ‖b₂.repr f j‖) :=
        norm_sq_le_mul_sum_norm_repr hC f
      _ ≤ C * (‖f‖ * Real.sqrt (b₁.supportCard f)) * (‖f‖ * Real.sqrt (b₂.supportCard f)) := by
        gcongr
        · exact b₁.sum_norm_repr_le_norm_mul_sqrt_supportCard f
        · exact b₂.sum_norm_repr_le_norm_mul_sqrt_supportCard f
      _ = C * (Real.sqrt (b₁.supportCard f) * Real.sqrt (b₂.supportCard f)) * ‖f‖ ^ 2 := by
        ring
  have hcancel : 1 ≤ C * (Real.sqrt (b₁.supportCard f) * Real.sqrt (b₂.supportCard f)) := by
    have hmul' : 1 * ‖f‖ ^ 2 ≤
        C * (Real.sqrt (b₁.supportCard f) * Real.sqrt (b₂.supportCard f)) * ‖f‖ ^ 2 := by
      simpa using hmul
    exact le_of_mul_le_mul_right hmul' hnorm_pos
  rwa [div_le_iff₀' hC_pos]

/-- Specialization of `one_div_le_sqrt_supportCard_mul_sqrt_supportCard` at
`C = b₁.mutualCoherence b₂`. -/
theorem one_div_mutualCoherence_le_sqrt_supportCard_mul_sqrt_supportCard
    (b₁ : OrthonormalBasis ι₁ 𝕜 E) (b₂ : OrthonormalBasis ι₂ 𝕜 E) {f : E} (hf : f ≠ 0) :
    1 / b₁.mutualCoherence b₂ ≤
      Real.sqrt (b₁.supportCard f) * Real.sqrt (b₂.supportCard f) :=
  one_div_le_sqrt_supportCard_mul_sqrt_supportCard le_rfl hf

/-- Multiplicative Elad–Bruckstein / Donoho–Huo uncertainty inequality: for any `f ≠ 0` and any
`C ≥ b₁.mutualCoherence b₂`, `1 / C ^ 2 ≤ b₁.supportCard f * b₂.supportCard f`. -/
theorem one_div_sq_le_supportCard_mul_supportCard {b₁ : OrthonormalBasis ι₁ 𝕜 E}
    {b₂ : OrthonormalBasis ι₂ 𝕜 E} {C : ℝ} (hC : b₁.mutualCoherence b₂ ≤ C)
    {f : E} (hf : f ≠ 0) :
    1 / C ^ 2 ≤ (b₁.supportCard f : ℝ) * (b₂.supportCard f : ℝ) := by
  have hC_pos : 0 < C := (b₁.mutualCoherence_pos b₂).trans_le hC
  have hsqrt := one_div_le_sqrt_supportCard_mul_sqrt_supportCard hC hf
  have hsq :
      (1 / C) ^ 2 ≤ (Real.sqrt (b₁.supportCard f) * Real.sqrt (b₂.supportCard f)) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).mpr hsqrt
  rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  exact hsq

/-- Specialization of `one_div_sq_le_supportCard_mul_supportCard` at `C = b₁.mutualCoherence b₂`. -/
theorem one_div_mutualCoherence_sq_le_supportCard_mul_supportCard
    (b₁ : OrthonormalBasis ι₁ 𝕜 E) (b₂ : OrthonormalBasis ι₂ 𝕜 E) {f : E} (hf : f ≠ 0) :
    1 / b₁.mutualCoherence b₂ ^ 2 ≤ (b₁.supportCard f : ℝ) * (b₂.supportCard f : ℝ) :=
  one_div_sq_le_supportCard_mul_supportCard le_rfl hf

/-- Additive Elad–Bruckstein / Donoho–Huo uncertainty inequality: for any `f ≠ 0` and any
`C ≥ b₁.mutualCoherence b₂`, `2 / C ≤ b₁.supportCard f + b₂.supportCard f`. -/
theorem two_div_le_supportCard_add_supportCard {b₁ : OrthonormalBasis ι₁ 𝕜 E}
    {b₂ : OrthonormalBasis ι₂ 𝕜 E} {C : ℝ} (hC : b₁.mutualCoherence b₂ ≤ C)
    {f : E} (hf : f ≠ 0) :
    2 / C ≤ (b₁.supportCard f : ℝ) + (b₂.supportCard f : ℝ) := by
  have hsqrt := one_div_le_sqrt_supportCard_mul_sqrt_supportCard hC hf
  have hamgm :
      2 * (Real.sqrt (b₁.supportCard f) * Real.sqrt (b₂.supportCard f)) ≤
        (b₁.supportCard f : ℝ) + (b₂.supportCard f : ℝ) := by
    have hsq := two_mul_le_add_sq (Real.sqrt (b₁.supportCard f)) (Real.sqrt (b₂.supportCard f))
    rwa [mul_assoc, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  calc
    2 / C = 2 * (1 / C) := by ring
    _ ≤ 2 * (Real.sqrt (b₁.supportCard f) * Real.sqrt (b₂.supportCard f)) := by linarith
    _ ≤ (b₁.supportCard f : ℝ) + (b₂.supportCard f : ℝ) := hamgm

/-- Specialization of `two_div_le_supportCard_add_supportCard` at `C = b₁.mutualCoherence b₂`. -/
theorem two_div_mutualCoherence_le_supportCard_add_supportCard
    (b₁ : OrthonormalBasis ι₁ 𝕜 E) (b₂ : OrthonormalBasis ι₂ 𝕜 E) {f : E} (hf : f ≠ 0) :
    2 / b₁.mutualCoherence b₂ ≤ (b₁.supportCard f : ℝ) + (b₂.supportCard f : ℝ) :=
  two_div_le_supportCard_add_supportCard le_rfl hf

/-- Integer multiplicative sharpening under `C < 1`: `2 ≤ b₁.supportCard f * b₂.supportCard f` for
every `f ≠ 0`. -/
theorem two_le_supportCard_mul_supportCard {b₁ : OrthonormalBasis ι₁ 𝕜 E}
    {b₂ : OrthonormalBasis ι₂ 𝕜 E} {C : ℝ} (hC : b₁.mutualCoherence b₂ ≤ C)
    (hC1 : C < 1) {f : E} (hf : f ≠ 0) :
    2 ≤ b₁.supportCard f * b₂.supportCard f := by
  have hC_pos : 0 < C := (b₁.mutualCoherence_pos b₂).trans_le hC
  have hCsq_lt : C ^ 2 < 1 := by nlinarith
  have hgt : (1 : ℝ) < (b₁.supportCard f * b₂.supportCard f : ℕ) := by
    push_cast
    have hdiv : 1 < 1 / C ^ 2 := one_lt_one_div (sq_pos_of_pos hC_pos) hCsq_lt
    exact hdiv.trans_le (one_div_sq_le_supportCard_mul_supportCard hC hf)
  exact_mod_cast hgt

/-- Integer additive sharpening under `C < 1`: `3 ≤ b₁.supportCard f + b₂.supportCard f` for
every `f ≠ 0`. -/
theorem three_le_supportCard_add_supportCard {b₁ : OrthonormalBasis ι₁ 𝕜 E}
    {b₂ : OrthonormalBasis ι₂ 𝕜 E} {C : ℝ} (hC : b₁.mutualCoherence b₂ ≤ C)
    (hC1 : C < 1) {f : E} (hf : f ≠ 0) :
    3 ≤ b₁.supportCard f + b₂.supportCard f := by
  have hC_pos : 0 < C := (b₁.mutualCoherence_pos b₂).trans_le hC
  have hgt : (2 : ℝ) < (b₁.supportCard f + b₂.supportCard f : ℕ) := by
    push_cast
    have hdiv : 2 < 2 / C := (lt_div_iff₀ hC_pos).mpr (by linarith)
    exact hdiv.trans_le (two_div_le_supportCard_add_supportCard hC hf)
  exact_mod_cast hgt

/-- Combined real and integer multiplicative uncertainty bound under `C < 1`. -/
theorem max_two_le_supportCard_mul_supportCard {b₁ : OrthonormalBasis ι₁ 𝕜 E}
    {b₂ : OrthonormalBasis ι₂ 𝕜 E} {C : ℝ} (hC : b₁.mutualCoherence b₂ ≤ C)
    (hC1 : C < 1) {f : E} (hf : f ≠ 0) :
    max 2 (1 / C ^ 2) ≤ (b₁.supportCard f : ℝ) * (b₂.supportCard f : ℝ) := by
  refine max_le ?_ (one_div_sq_le_supportCard_mul_supportCard hC hf)
  exact_mod_cast two_le_supportCard_mul_supportCard hC hC1 hf

/-- Combined real and integer additive uncertainty bound when `b₁.mutualCoherence b₂ ≤ C < 1`. -/
theorem max_three_le_supportCard_add_supportCard {b₁ : OrthonormalBasis ι₁ 𝕜 E}
    {b₂ : OrthonormalBasis ι₂ 𝕜 E} {C : ℝ} (hC : b₁.mutualCoherence b₂ ≤ C)
    (hC1 : C < 1) {f : E} (hf : f ≠ 0) :
    max 3 (2 / C) ≤ (b₁.supportCard f : ℝ) + (b₂.supportCard f : ℝ) := by
  refine max_le ?_ (two_div_le_supportCard_add_supportCard hC hf)
  exact_mod_cast three_le_supportCard_add_supportCard hC hC1 hf

/-- Specialization of `two_le_supportCard_mul_supportCard` at `C = b₁.mutualCoherence b₂`. -/
theorem two_le_supportCard_mul_supportCard_of_lt_one {b₁ : OrthonormalBasis ι₁ 𝕜 E}
    {b₂ : OrthonormalBasis ι₂ 𝕜 E} (hμ : b₁.mutualCoherence b₂ < 1) {f : E} (hf : f ≠ 0) :
    2 ≤ b₁.supportCard f * b₂.supportCard f :=
  two_le_supportCard_mul_supportCard le_rfl hμ hf

/-- Specialization of `three_le_supportCard_add_supportCard` at `C = b₁.mutualCoherence b₂`. -/
theorem three_le_supportCard_add_supportCard_of_lt_one {b₁ : OrthonormalBasis ι₁ 𝕜 E}
    {b₂ : OrthonormalBasis ι₂ 𝕜 E} (hμ : b₁.mutualCoherence b₂ < 1) {f : E} (hf : f ≠ 0) :
    3 ≤ b₁.supportCard f + b₂.supportCard f :=
  three_le_supportCard_add_supportCard le_rfl hμ hf

/-- Specialization of `max_two_le_supportCard_mul_supportCard` at `C = b₁.mutualCoherence b₂`. -/
theorem max_two_le_supportCard_mul_supportCard_of_lt_one {b₁ : OrthonormalBasis ι₁ 𝕜 E}
    {b₂ : OrthonormalBasis ι₂ 𝕜 E} (hμ : b₁.mutualCoherence b₂ < 1) {f : E} (hf : f ≠ 0) :
    max 2 (1 / b₁.mutualCoherence b₂ ^ 2) ≤ (b₁.supportCard f : ℝ) * (b₂.supportCard f : ℝ) :=
  max_two_le_supportCard_mul_supportCard le_rfl hμ hf

/-- Specialization of `max_three_le_supportCard_add_supportCard` at `C = b₁.mutualCoherence b₂`. -/
theorem max_three_le_supportCard_add_supportCard_of_lt_one {b₁ : OrthonormalBasis ι₁ 𝕜 E}
    {b₂ : OrthonormalBasis ι₂ 𝕜 E} (hμ : b₁.mutualCoherence b₂ < 1) {f : E} (hf : f ≠ 0) :
    max 3 (2 / b₁.mutualCoherence b₂) ≤ (b₁.supportCard f : ℝ) + (b₂.supportCard f : ℝ) :=
  max_three_le_supportCard_add_supportCard le_rfl hμ hf

end UncertaintyPrinciples

section Witnesses

/-- The `2`-dimensional Hadamard orthonormal basis `{(1, 1)/√2, (1, -1)/√2}` on
`EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def hadamardBasisTwo : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
  let v : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun i ↦
    WithLp.toLp 2 fun j : Fin 2 ↦
      if i = 1 ∧ j = 1 then -((Real.sqrt 2 : ℂ)⁻¹) else ((Real.sqrt 2 : ℂ)⁻¹)
  have hv : Orthonormal ℂ v := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hsq : ‖v i‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        fin_cases i <;>
          simp [v, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] <;>
          norm_num
      nlinarith [norm_nonneg (v i)]
    · fin_cases i <;> fin_cases j <;>
        simp_all [v, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, Complex.conj_ofReal]
  (basisOfOrthonormalOfCardEqFinrank hv (by simp)).toOrthonormalBasis (by simpa using hv)

/-- First vector of `hadamardBasisTwo`: `(1 / √2, 1 / √2)`. -/
@[simp]
theorem hadamardBasisTwo_apply_zero :
    hadamardBasisTwo 0 =
      WithLp.toLp 2 ![((Real.sqrt 2 : ℂ)⁻¹), ((Real.sqrt 2 : ℂ)⁻¹)] := by
  ext j
  fin_cases j <;> simp [hadamardBasisTwo]

/-- Second vector of `hadamardBasisTwo`: `(1 / √2, -1 / √2)`. -/
@[simp]
theorem hadamardBasisTwo_apply_one :
    hadamardBasisTwo 1 =
      WithLp.toLp 2 ![((Real.sqrt 2 : ℂ)⁻¹), -((Real.sqrt 2 : ℂ)⁻¹)] := by
  ext j
  fin_cases j <;> simp [hadamardBasisTwo]

/-- First coordinate of `f` in `hadamardBasisTwo`: `(f 0 + f 1) / √2`. -/
@[simp]
theorem hadamardBasisTwo_repr_apply_zero (f : EuclideanSpace ℂ (Fin 2)) :
    hadamardBasisTwo.repr f 0 = (Real.sqrt 2 : ℂ)⁻¹ * (f 0 + f 1) := by
  rw [hadamardBasisTwo.repr_apply_apply, hadamardBasisTwo_apply_zero, PiLp.inner_apply,
    Fin.sum_univ_two]
  simp only [RCLike.inner_apply, Complex.conj_ofReal, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_inv₀]
  ring

/-- Second coordinate of `f` in `hadamardBasisTwo`: `(f 0 - f 1) / √2`. -/
@[simp]
theorem hadamardBasisTwo_repr_apply_one (f : EuclideanSpace ℂ (Fin 2)) :
    hadamardBasisTwo.repr f 1 = (Real.sqrt 2 : ℂ)⁻¹ * (f 0 - f 1) := by
  rw [hadamardBasisTwo.repr_apply_apply, hadamardBasisTwo_apply_one, PiLp.inner_apply,
    Fin.sum_univ_two]
  simp only [RCLike.inner_apply, Complex.conj_ofReal, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_neg, map_inv₀]
  ring

/-- The standard basis on `EuclideanSpace ℂ (Fin 2)` has mutual coherence `1` with itself. -/
theorem mutualCoherence_basisFun_self :
    (EuclideanSpace.basisFun (Fin 2) ℂ).mutualCoherence (EuclideanSpace.basisFun (Fin 2) ℂ) = 1 :=
  mutualCoherence_self _

/-- For `e₀` in the standard basis compared against itself, `S₁ * S₂ = 1 < 2`, demonstrating
sharpness of the hypothesis `C < 1` in `two_le_supportCard_mul_supportCard`. -/
theorem supportCard_basisFun_zero_mul_self :
    (EuclideanSpace.basisFun (Fin 2) ℂ).supportCard
        (EuclideanSpace.basisFun (Fin 2) ℂ 0) *
      (EuclideanSpace.basisFun (Fin 2) ℂ).supportCard
        (EuclideanSpace.basisFun (Fin 2) ℂ 0) = 1 := by
  rw [supportCard_basis_self, one_mul]

/-- For `e₀` in the standard basis compared against itself, `S₁ + S₂ = 2 < 3`, demonstrating
sharpness of the hypothesis `C < 1` in `three_le_supportCard_add_supportCard`. -/
theorem supportCard_basisFun_zero_add_self :
    (EuclideanSpace.basisFun (Fin 2) ℂ).supportCard
        (EuclideanSpace.basisFun (Fin 2) ℂ 0) +
      (EuclideanSpace.basisFun (Fin 2) ℂ).supportCard
        (EuclideanSpace.basisFun (Fin 2) ℂ 0) = 2 := by
  rw [supportCard_basis_self]

/-- The standard basis and `hadamardBasisTwo` on `EuclideanSpace ℂ (Fin 2)` have mutual coherence
`1 / √2`, saturating the universal lower bound `one_div_sqrt_card_le_mutualCoherence`. -/
theorem mutualCoherence_basisFun_hadamardBasisTwo :
    (EuclideanSpace.basisFun (Fin 2) ℂ).mutualCoherence hadamardBasisTwo = 1 / Real.sqrt 2 := by
  have hinner (i j : Fin 2) :
      ‖⟪EuclideanSpace.basisFun (Fin 2) ℂ i, hadamardBasisTwo j⟫_ℂ‖ = 1 / Real.sqrt 2 := by
    rw [EuclideanSpace.basisFun_inner]
    fin_cases i <;> fin_cases j <;> simp [one_div]
  refine le_antisymm ?_ ?_
  · rw [mutualCoherence_le_iff]
    intro i j
    exact (hinner i j).le
  · exact (hinner 0 0).symm.trans_le
      ((EuclideanSpace.basisFun (Fin 2) ℂ).norm_inner_le_mutualCoherence hadamardBasisTwo 0 0)

/-- The standard basis and `hadamardBasisTwo` satisfy `mutualCoherence < 1`. -/
theorem mutualCoherence_basisFun_hadamardBasisTwo_lt_one :
    (EuclideanSpace.basisFun (Fin 2) ℂ).mutualCoherence hadamardBasisTwo < 1 := by
  rw [mutualCoherence_basisFun_hadamardBasisTwo, div_lt_one (by positivity)]
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Every nonzero vector in `EuclideanSpace ℂ (Fin 2)` satisfies `2 ≤ S₁ * S₂` with respect to
the standard basis and `hadamardBasisTwo`. -/
theorem two_le_supportCard_mul_supportCard_hadamardBasisTwo
    {f : EuclideanSpace ℂ (Fin 2)} (hf : f ≠ 0) :
    2 ≤ (EuclideanSpace.basisFun (Fin 2) ℂ).supportCard f * hadamardBasisTwo.supportCard f :=
  two_le_supportCard_mul_supportCard_of_lt_one mutualCoherence_basisFun_hadamardBasisTwo_lt_one hf

/-- Every nonzero vector in `EuclideanSpace ℂ (Fin 2)` satisfies `3 ≤ S₁ + S₂` with respect to
the standard basis and `hadamardBasisTwo`. -/
theorem three_le_supportCard_add_supportCard_hadamardBasisTwo
    {f : EuclideanSpace ℂ (Fin 2)} (hf : f ≠ 0) :
    3 ≤ (EuclideanSpace.basisFun (Fin 2) ℂ).supportCard f + hadamardBasisTwo.supportCard f :=
  three_le_supportCard_add_supportCard_of_lt_one mutualCoherence_basisFun_hadamardBasisTwo_lt_one hf

/-- The first standard basis vector `e₀` has full support cardinality `2` in `hadamardBasisTwo`. -/
theorem supportCard_hadamardBasisTwo_basisFun_zero :
    hadamardBasisTwo.supportCard (EuclideanSpace.basisFun (Fin 2) ℂ 0) = 2 := by
  classical
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hfilt :
      (Finset.univ.filter fun i : Fin 2 ↦
        hadamardBasisTwo.repr (EuclideanSpace.basisFun (Fin 2) ℂ 0) i ≠ 0) = Finset.univ := by
    ext i
    fin_cases i <;> simp [hsqrt_ne]
  rw [supportCard_def, hfilt, Finset.card_univ, Fintype.card_fin]

/-- `e₀` saturates the multiplicative uncertainty bound `2 ≤ S₁ * S₂` for
`(EuclideanSpace.basisFun (Fin 2) ℂ, hadamardBasisTwo)`. -/
theorem supportCard_basisFun_zero_mul_hadamardBasisTwo :
    (EuclideanSpace.basisFun (Fin 2) ℂ).supportCard (EuclideanSpace.basisFun (Fin 2) ℂ 0) *
      hadamardBasisTwo.supportCard (EuclideanSpace.basisFun (Fin 2) ℂ 0) = 2 := by
  rw [supportCard_basis_self, supportCard_hadamardBasisTwo_basisFun_zero, one_mul]

/-- `e₀` saturates the additive uncertainty bound `3 ≤ S₁ + S₂` for
`(EuclideanSpace.basisFun (Fin 2) ℂ, hadamardBasisTwo)`. -/
theorem supportCard_basisFun_zero_add_hadamardBasisTwo :
    (EuclideanSpace.basisFun (Fin 2) ℂ).supportCard (EuclideanSpace.basisFun (Fin 2) ℂ 0) +
      hadamardBasisTwo.supportCard (EuclideanSpace.basisFun (Fin 2) ℂ 0) = 3 := by
  rw [supportCard_basis_self, supportCard_hadamardBasisTwo_basisFun_zero]

end Witnesses

end OrthonormalBasis
