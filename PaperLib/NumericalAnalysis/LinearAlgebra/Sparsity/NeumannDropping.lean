module

public import Mathlib.Analysis.CStarAlgebra.Matrix

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Truncated Neumann Series and Numerical Vector Dropping

This module develops two self-contained building blocks for sparse approximate-inverse
factorizations in numerical linear algebra inside `namespace Matrix`:

1. **Truncated Neumann series (`Matrix.neumannTruncated`)**: finite partial sums
   $\sum_{l=0}^k S^l$ over arbitrary semirings, telescoping identities
   $(1 - S) \sum_{l=0}^k S^l = (\sum_{l=0}^k S^l)(1 - S) = 1 - S^{k+1}$ over rings, exact
   algebraic inversion for nilpotent matrices ($S^{k+1} = 0$), and Banach Neumann-series
   summability, invertibility, remainder error bound
   `‖(1 - S)⁻¹ - S.neumannTruncated k‖ ≤ ‖S‖ ^ (k + 1) / (1 - ‖S‖)`, and convergence in
   `Matrix.Norms.L2Operator` over `[RCLike 𝕜]`, accompanied by nilpotent and contraction
   witnesses on `Fin 2`.
2. **Numerical vector dropping by relative tolerance and count (`Matrix.dropVecByTolerance`,
   `Matrix.dropCountRank`, `Matrix.dropVecByCount`, `Matrix.dropVec`)**: entrywise
   relative-magnitude thresholding (`τ ≠ 0 ∧ ‖v.ofLp i‖ < τ * ‖v‖`) with $L^2$ truncation error
   bound `‖v - dropVecByTolerance τ v‖ ≤ √(|n|) * τ * ‖v‖`, deterministic descending-norm ranking
   via an index equivalence `e : n ≃ Fin (Fintype.card n)`, cardinality-bounded count dropping
   preserving the `p` largest entries, and their composition `Matrix.dropVec` over
   `[SeminormedAddCommGroup 𝕜]` (in particular `[RCLike 𝕜]`), together with concrete `Fin 2`
   witnesses over `[RCLike 𝕜]`.

## Main declarations

- `Matrix.neumannTruncated`, `Matrix.neumannTruncated_def`, `Matrix.neumannTruncated_zero`,
  `Matrix.neumannTruncated_succ`, `Matrix.neumannTruncated_zero_matrix`.
- `Matrix.one_sub_mul_neumannTruncated`, `Matrix.neumannTruncated_mul_one_sub`,
  `Matrix.isUnit_one_sub_of_pow_eq_zero`, `Matrix.inv_one_sub_eq_neumannTruncated_of_pow_eq_zero`.
- `Matrix.summable_pow_of_l2_opNorm_lt_one`, `Matrix.isUnit_one_sub_of_l2_opNorm_lt_one`,
  `Matrix.inv_one_sub_eq_tsum_pow_of_l2_opNorm_lt_one`,
  `Matrix.l2_opNorm_inv_one_sub_sub_neumannTruncated_le`,
  `Matrix.tendsto_neumannTruncated_inv_one_sub`, `Matrix.neumannTruncated_witness_fin_two`.
- `Matrix.dropVecByTolerance`, `Matrix.dropVecByTolerance_def`, `Matrix.dropVecByTolerance_apply`,
  `Matrix.dropVecByTolerance_zero_tol`, `Matrix.dropVecByTolerance_of_nonpos`,
  `Matrix.dropVecByTolerance_zero_vec`, `Matrix.dropVecByTolerance_eq_zero_of_lt`,
  `Matrix.dropVecByTolerance_eq_self_of_le`, `Matrix.le_norm_of_dropVecByTolerance_ne_zero`,
  `Matrix.support_dropVecByTolerance_subset`, `Matrix.norm_dropVecByTolerance_le`,
  `Matrix.norm_sub_dropVecByTolerance_le`.
- `Matrix.dropCountRank`, `Matrix.dropCountRank_def`, `Matrix.dropCountRank_injective`,
  `Matrix.dropCountRank_lt_card`, `Matrix.dropCountRank_lt_of_norm_gt`.
- `Matrix.dropVecByCount`, `Matrix.dropVecByCount_def`, `Matrix.dropVecByCount_apply`,
  `Matrix.dropVecByCount_zero`, `Matrix.dropVecByCount_zero_vec`,
  `Matrix.dropVecByCount_of_card_le`, `Matrix.support_dropVecByCount_subset`,
  `Matrix.card_support_dropVecByCount_le`, `Matrix.norm_dropVecByCount_le`,
  `Matrix.norm_apply_le_of_dropVecByCount_ne_zero`.
- `Matrix.dropVec`, `Matrix.dropVec_def`, `Matrix.dropVec_zero_count`, `Matrix.dropVec_zero_vec`,
  `Matrix.dropVec_zero_tol_card_le`, `Matrix.support_dropVec_subset`,
  `Matrix.card_support_dropVec_le`, `Matrix.le_norm_of_dropVec_ne_zero`,
  `Matrix.norm_dropVec_le`, `Matrix.dropVec_witness_fin_two`.
-/

@[expose] public section

namespace Matrix

/-! ### Truncated Neumann series and Banach perturbation bounds -/

section NeumannSemiring
variable {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]

/-- The degree-`k` truncated Neumann series $\sum_{l=0}^k S^l$ of a square matrix
`S : Matrix n n R`. -/
def neumannTruncated (S : Matrix n n R) (k : ℕ) : Matrix n n R :=
  ∑ l ∈ Finset.range (k + 1), S ^ l

/-- Definitional expansion of `Matrix.neumannTruncated`. -/
theorem neumannTruncated_def (S : Matrix n n R) (k : ℕ) :
    S.neumannTruncated k = ∑ l ∈ Finset.range (k + 1), S ^ l := by rfl

/-- The degree-`0` truncated Neumann series is the identity matrix `1`. -/
@[simp, grind =] theorem neumannTruncated_zero (S : Matrix n n R) :
    S.neumannTruncated 0 = 1 := by
  simp [neumannTruncated_def]

/-- Recurrence step for `Matrix.neumannTruncated`: adding the `(k + 1)`-th matrix power. -/
theorem neumannTruncated_succ (S : Matrix n n R) (k : ℕ) :
    S.neumannTruncated (k + 1) = S.neumannTruncated k + S ^ (k + 1) := by
  rw [neumannTruncated_def, neumannTruncated_def, Finset.sum_range_succ]

/-- Every truncated Neumann series of the zero matrix equals `1`. -/
@[simp, grind =] theorem neumannTruncated_zero_matrix (k : ℕ) :
    (0 : Matrix n n R).neumannTruncated k = 1 := by
  simp [neumannTruncated_def]

end NeumannSemiring

section NeumannRing
variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]

/-- Left telescoping identity for the truncated Neumann series:
`(1 - S) * S.neumannTruncated k = 1 - S ^ (k + 1)`. -/
theorem one_sub_mul_neumannTruncated (S : Matrix n n R) (k : ℕ) :
    (1 - S) * S.neumannTruncated k = 1 - S ^ (k + 1) := by
  rw [neumannTruncated_def]
  exact mul_neg_geom_sum S (k + 1)

/-- Right telescoping identity for the truncated Neumann series:
`S.neumannTruncated k * (1 - S) = 1 - S ^ (k + 1)`. -/
theorem neumannTruncated_mul_one_sub (S : Matrix n n R) (k : ℕ) :
    S.neumannTruncated k * (1 - S) = 1 - S ^ (k + 1) := by
  rw [neumannTruncated_def]
  exact geom_sum_mul_neg S (k + 1)

/-- If `S ^ (k + 1) = 0` in `Matrix n n R`, then `1 - S` is a unit with inverse
`S.neumannTruncated k`. -/
theorem isUnit_one_sub_of_pow_eq_zero {S : Matrix n n R} {k : ℕ} (hS : S ^ (k + 1) = 0) :
    IsUnit (1 - S) :=
  ⟨⟨1 - S, S.neumannTruncated k,
    by rw [one_sub_mul_neumannTruncated, hS, sub_zero],
    by rw [neumannTruncated_mul_one_sub, hS, sub_zero]⟩, rfl⟩

end NeumannRing

section NeumannCommRing
variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Over a commutative ring, if `S ^ (k + 1) = 0`, then `(1 - S)⁻¹ = S.neumannTruncated k`. -/
theorem inv_one_sub_eq_neumannTruncated_of_pow_eq_zero {S : Matrix n n R} {k : ℕ}
    (hS : S ^ (k + 1) = 0) : (1 - S)⁻¹ = S.neumannTruncated k :=
  Matrix.inv_eq_right_inv (by rw [one_sub_mul_neumannTruncated, hS, sub_zero])

end NeumannCommRing

section NeumannBanach
open scoped Matrix.Norms.L2Operator
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma hasSum_pow_inv_one_sub {S : Matrix n n 𝕜} (hS : ‖S‖ < 1) :
    HasSum (fun l : ℕ ↦ S ^ l) (1 - S)⁻¹ := by
  rw [Matrix.nonsing_inv_eq_ringInverse]
  exact hasSum_geom_series_inverse S hS

/-- If `‖S‖ < 1` in the `L2Operator` norm, then the Neumann series `∑ l, S ^ l` is summable. -/
theorem summable_pow_of_l2_opNorm_lt_one {S : Matrix n n 𝕜} (hS : ‖S‖ < 1) :
    Summable fun l : ℕ ↦ S ^ l :=
  summable_geometric_of_norm_lt_one hS

/-- If `‖S‖ < 1` in the `L2Operator` norm, then `1 - S` is a unit in `Matrix n n 𝕜`. -/
theorem isUnit_one_sub_of_l2_opNorm_lt_one {S : Matrix n n 𝕜} (hS : ‖S‖ < 1) :
    IsUnit (1 - S) :=
  isUnit_one_sub_of_norm_lt_one hS

/-- If `‖S‖ < 1` in the `L2Operator` norm, then `(1 - S)⁻¹ = ∑' l : ℕ, S ^ l`. -/
theorem inv_one_sub_eq_tsum_pow_of_l2_opNorm_lt_one {S : Matrix n n 𝕜} (hS : ‖S‖ < 1) :
    (1 - S)⁻¹ = ∑' l : ℕ, S ^ l := by
  rw [Matrix.nonsing_inv_eq_ringInverse]
  exact (geom_series_eq_inverse S hS).symm

/-- **Truncated Neumann-series remainder bound**: if `‖S‖ < 1` in the `L2Operator` norm, then
`‖(1 - S)⁻¹ - S.neumannTruncated k‖ ≤ ‖S‖ ^ (k + 1) / (1 - ‖S‖)`. -/
theorem l2_opNorm_inv_one_sub_sub_neumannTruncated_le {S : Matrix n n 𝕜} (hS : ‖S‖ < 1)
    (k : ℕ) :
    ‖(1 - S)⁻¹ - S.neumannTruncated k‖ ≤ ‖S‖ ^ (k + 1) / (1 - ‖S‖) := by
  have hpow : ∀ l : ℕ, ‖S ^ l‖ ≤ 1 * ‖S‖ ^ l := fun l ↦ by
    cases l with
    | zero => simpa using Matrix.l2_opNorm_one_le (n := n) (𝕜 := 𝕜)
    | succ m => simpa using norm_pow_le' S (Nat.succ_pos m)
  rw [norm_sub_rev, neumannTruncated_def]
  simpa using norm_sub_le_of_geometric_bound_of_hasSum hS hpow (hasSum_pow_inv_one_sub hS) (k + 1)

/-- If `‖S‖ < 1` in the `L2Operator` norm, then the truncated Neumann series `S.neumannTruncated k`
converges to `(1 - S)⁻¹` as `k → ∞`. -/
theorem tendsto_neumannTruncated_inv_one_sub {S : Matrix n n 𝕜} (hS : ‖S‖ < 1) :
    Filter.Tendsto (neumannTruncated S) Filter.atTop (nhds (1 - S)⁻¹) :=
  ((hasSum_pow_inv_one_sub hS).tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)

end NeumannBanach

section NeumannWitnesses
open scoped Matrix.Norms.L2Operator

/-- **Non-vacuity witnesses on `Fin 2` for `Matrix.neumannTruncated`**:
1. The nonzero nilpotent matrix `S₁ = single 0 1 (1 : ℝ)` satisfies `S₁ ^ 2 = 0`, `IsUnit (1 - S₁)`,
   and `(1 - S₁)⁻¹ = S₁.neumannTruncated 1`.
2. The nonzero contraction `S₂ = (1 / 2 : ℝ) • 1` satisfies `‖S₂‖ = 1 / 2 < 1`,
   `IsUnit (1 - S₂)`, and `(1 - S₂)⁻¹ = (2 : ℝ) • 1`. -/
theorem neumannTruncated_witness_fin_two :
    let S₁ : Matrix (Fin 2) (Fin 2) ℝ := single 0 1 1
    let S₂ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (S₁ ≠ 0 ∧ S₁ ^ 2 = 0 ∧ IsUnit (1 - S₁) ∧ (1 - S₁)⁻¹ = S₁.neumannTruncated 1) ∧
      (S₂ ≠ 0 ∧ ‖S₂‖ = 1 / 2 ∧ ‖S₂‖ < 1 ∧ IsUnit (1 - S₂) ∧ (1 - S₂)⁻¹ = (2 : ℝ) • 1) := by
  dsimp only
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ := single 0 1 1
  let S₂ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hS₁_ne : S₁ ≠ 0 := fun h0 ↦ by
    have h01 := congr_fun (congr_fun h0 0) 1
    simp [S₁] at h01
  have hS₁_sq : S₁ ^ 2 = 0 := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hS₂_ne : S₂ ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0
    norm_num [S₂] at h00
  have hS₂_norm : ‖S₂‖ = 1 / 2 := by
    rw [show S₂ = diagonal (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S₂], l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by norm_num) ?_
    simp
  have hS₂_lt : ‖S₂‖ < 1 := by rw [hS₂_norm]; norm_num
  have hS₂_inv : (1 - S₂)⁻¹ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [S₂, Matrix.sub_mul, Matrix.smul_mul]
  exact ⟨⟨hS₁_ne, hS₁_sq, isUnit_one_sub_of_pow_eq_zero hS₁_sq,
      inv_one_sub_eq_neumannTruncated_of_pow_eq_zero hS₁_sq⟩,
    ⟨hS₂_ne, hS₂_norm, hS₂_lt, isUnit_one_sub_of_l2_opNorm_lt_one hS₂_lt, hS₂_inv⟩⟩

end NeumannWitnesses

/-! ### Numerical vector dropping by relative tolerance and by count -/

section VectorDropping
attribute [local instance 10] Classical.propDecidable
variable {n 𝕜 : Type*} [Fintype n] [SeminormedAddCommGroup 𝕜]

/-- Drops coordinates `i` of `v : EuclideanSpace 𝕜 n` whose magnitude falls strictly below the
relative threshold `τ * ‖v‖` when `τ ≠ 0`, setting them to `0` and leaving all other coordinates
unchanged. -/
noncomputable def dropVecByTolerance (τ : ℝ) (v : EuclideanSpace 𝕜 n) : EuclideanSpace 𝕜 n :=
  WithLp.toLp 2 fun i ↦ if τ ≠ 0 ∧ ‖v.ofLp i‖ < τ * ‖v‖ then 0 else v.ofLp i

/-- Definitional expansion of `Matrix.dropVecByTolerance`. -/
theorem dropVecByTolerance_def (τ : ℝ) (v : EuclideanSpace 𝕜 n) :
    dropVecByTolerance τ v =
      WithLp.toLp 2 fun i ↦ if τ ≠ 0 ∧ ‖v.ofLp i‖ < τ * ‖v‖ then 0 else v.ofLp i := by rfl

/-- Coordinatewise formula for `Matrix.dropVecByTolerance`. -/
@[simp, grind =] theorem dropVecByTolerance_apply (τ : ℝ) (v : EuclideanSpace 𝕜 n) (i : n) :
    (dropVecByTolerance τ v).ofLp i =
      if τ ≠ 0 ∧ ‖v.ofLp i‖ < τ * ‖v‖ then 0 else v.ofLp i := by rfl

/-- Zero tolerance `τ = 0` disables tolerance dropping and leaves `v` unchanged. -/
@[simp, grind =] theorem dropVecByTolerance_zero_tol (v : EuclideanSpace 𝕜 n) :
    dropVecByTolerance 0 v = v := by
  ext i
  simp

/-- Any nonpositive tolerance `τ ≤ 0` leaves `v` unchanged. -/
theorem dropVecByTolerance_of_nonpos {τ : ℝ} (hτ : τ ≤ 0) (v : EuclideanSpace 𝕜 n) :
    dropVecByTolerance τ v = v := by
  ext i
  rw [dropVecByTolerance_apply, ite_eq_right]
  rintro ⟨-, hlt⟩
  exact hlt.not_ge ((mul_nonpos_of_nonpos_of_nonneg hτ (norm_nonneg v)).trans (norm_nonneg _))

/-- Tolerance dropping applied to the zero vector returns `0`. -/
@[simp, grind =] theorem dropVecByTolerance_zero_vec (τ : ℝ) :
    dropVecByTolerance τ (0 : EuclideanSpace 𝕜 n) = 0 := by
  ext i
  simp

/-- Any coordinate strictly below `τ * ‖v‖` is dropped to `0` by `Matrix.dropVecByTolerance`. -/
theorem dropVecByTolerance_eq_zero_of_lt {τ : ℝ} {v : EuclideanSpace 𝕜 n} {i : n}
    (hi : ‖v.ofLp i‖ < τ * ‖v‖) : (dropVecByTolerance τ v).ofLp i = 0 := by
  have hτ : τ ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hi
    exact hi.not_ge (norm_nonneg _)
  rw [dropVecByTolerance_apply, ite_eq_left ⟨hτ, hi⟩]

/-- Any coordinate with `τ * ‖v‖ ≤ ‖v.ofLp i‖` is preserved by `Matrix.dropVecByTolerance`. -/
theorem dropVecByTolerance_eq_self_of_le {τ : ℝ} {v : EuclideanSpace 𝕜 n} {i : n}
    (hi : τ * ‖v‖ ≤ ‖v.ofLp i‖) : (dropVecByTolerance τ v).ofLp i = v.ofLp i := by
  rw [dropVecByTolerance_apply, ite_eq_right]
  rintro ⟨-, hlt⟩
  exact hlt.not_ge hi

/-- Every surviving nonzero coordinate of `dropVecByTolerance τ v` satisfies
`τ * ‖v‖ ≤ ‖v.ofLp i‖`. -/
theorem le_norm_of_dropVecByTolerance_ne_zero {τ : ℝ} {v : EuclideanSpace 𝕜 n} {i : n}
    (hi : (dropVecByTolerance τ v).ofLp i ≠ 0) : τ * ‖v‖ ≤ ‖v.ofLp i‖ := by
  by_cases hτ : τ = 0
  · subst hτ
    simp
  · by_contra! hlt
    exact hi (dropVecByTolerance_eq_zero_of_lt hlt)

/-- Tolerance dropping does not enlarge coordinate support. -/
theorem support_dropVecByTolerance_subset (τ : ℝ) (v : EuclideanSpace 𝕜 n) :
    Function.support (dropVecByTolerance τ v).ofLp ⊆ Function.support v.ofLp := by
  intro i hi
  rw [Function.mem_support, dropVecByTolerance_apply] at hi
  split_ifs at hi
  · exact False.elim (hi rfl)
  · exact hi

/-- Tolerance dropping cannot increase the Euclidean norm: `‖dropVecByTolerance τ v‖ ≤ ‖v‖`. -/
theorem norm_dropVecByTolerance_le (τ : ℝ) (v : EuclideanSpace 𝕜 n) :
    ‖dropVecByTolerance τ v‖ ≤ ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp_rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [dropVecByTolerance_apply]
  split_ifs
  · simp
  · exact le_rfl

/-- **Euclidean truncation error bound for relative tolerance dropping**: for `0 ≤ τ`,
`‖v - dropVecByTolerance τ v‖ ≤ Real.sqrt (Fintype.card n : ℝ) * τ * ‖v‖`. -/
theorem norm_sub_dropVecByTolerance_le {τ : ℝ} (hτ : 0 ≤ τ) (v : EuclideanSpace 𝕜 n) :
    ‖v - dropVecByTolerance τ v‖ ≤ Real.sqrt (Fintype.card n : ℝ) * τ * ‖v‖ := by
  have hrhs_nonneg : 0 ≤ Real.sqrt (Fintype.card n : ℝ) * τ * ‖v‖ := by positivity
  refine (sq_le_sq₀ (norm_nonneg _) hrhs_nonneg).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_assoc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    ∑ i : n, ‖(v - dropVecByTolerance τ v).ofLp i‖ ^ 2
      ≤ ∑ _i : n, (τ * ‖v‖) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [PiLp.sub_apply, dropVecByTolerance_apply]
        split_ifs with h
        · rw [sub_zero]
          exact pow_le_pow_left₀ (norm_nonneg _) h.2.le 2
        · rw [sub_self, norm_zero, zero_pow two_ne_zero]
          exact sq_nonneg _
    _ = (Fintype.card n : ℝ) * (τ * ‖v‖) ^ 2 := by simp

/-- Strict descending-magnitude rank of index `i : n` in `v : EuclideanSpace 𝕜 n`, with
deterministic tie-breaking via `e : n ≃ Fin (Fintype.card n)` (indices with larger magnitude, or
equal magnitude and smaller `e`-index, precede `i`). -/
noncomputable def dropCountRank (e : n ≃ Fin (Fintype.card n)) (v : EuclideanSpace 𝕜 n)
    (i : n) : ℕ :=
  ((Finset.univ : Finset n).filter fun j ↦
    ‖v.ofLp i‖ < ‖v.ofLp j‖ ∨ (‖v.ofLp i‖ = ‖v.ofLp j‖ ∧ e j < e i)).card

/-- Definitional expansion of `Matrix.dropCountRank`. -/
theorem dropCountRank_def (e : n ≃ Fin (Fintype.card n)) (v : EuclideanSpace 𝕜 n) (i : n) :
    dropCountRank e v i = ((Finset.univ : Finset n).filter fun j ↦
      ‖v.ofLp i‖ < ‖v.ofLp j‖ ∨ (‖v.ofLp i‖ = ‖v.ofLp j‖ ∧ e j < e i)).card := by rfl

private lemma dropCountRank_lt_of_rel (e : n ≃ Fin (Fintype.card n)) (v : EuclideanSpace 𝕜 n)
    {i j : n} (hij : ‖v.ofLp j‖ < ‖v.ofLp i‖ ∨ (‖v.ofLp j‖ = ‖v.ofLp i‖ ∧ e i < e j)) :
    dropCountRank e v i < dropCountRank e v j := by
  rw [dropCountRank_def, dropCountRank_def]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rcases hk with hki | ⟨hki, heki⟩ <;> rcases hij with hij | ⟨hij, heij⟩
    · exact Or.inl (hij.trans hki)
    · exact Or.inl (hij.symm ▸ hki)
    · exact Or.inl (hki ▸ hij)
    · exact Or.inr ⟨hij.trans hki, heki.trans heij⟩
  · intro heq
    have hi_mem : i ∈ (Finset.univ : Finset n).filter fun k ↦
        ‖v.ofLp j‖ < ‖v.ofLp k‖ ∨ (‖v.ofLp j‖ = ‖v.ofLp k‖ ∧ e k < e j) := by
      simp [hij]
    rw [← heq] at hi_mem
    simp at hi_mem

/-- The descending-magnitude ranking `dropCountRank e v` is injective on `n`. -/
theorem dropCountRank_injective (e : n ≃ Fin (Fintype.card n)) (v : EuclideanSpace 𝕜 n) :
    Function.Injective (dropCountRank e v) := by
  intro i j hij
  by_contra hne
  rcases lt_trichotomy ‖v.ofLp i‖ ‖v.ofLp j‖ with hlt | heq | hgt
  · exact (dropCountRank_lt_of_rel e v (Or.inl hlt)).ne' hij
  · rcases lt_trichotomy (e i) (e j) with hei | hee | hej
    · exact (dropCountRank_lt_of_rel e v (Or.inr ⟨heq.symm, hei⟩)).ne hij
    · exact hne (e.injective hee)
    · exact (dropCountRank_lt_of_rel e v (Or.inr ⟨heq, hej⟩)).ne' hij
  · exact (dropCountRank_lt_of_rel e v (Or.inl hgt)).ne hij

/-- Every index `i : n` has `dropCountRank e v i < Fintype.card n`. -/
theorem dropCountRank_lt_card (e : n ≃ Fin (Fintype.card n)) (v : EuclideanSpace 𝕜 n) (i : n) :
    dropCountRank e v i < Fintype.card n := by
  rw [dropCountRank_def]
  calc
    ((Finset.univ : Finset n).filter fun j ↦
        ‖v.ofLp i‖ < ‖v.ofLp j‖ ∨ (‖v.ofLp i‖ = ‖v.ofLp j‖ ∧ e j < e i)).card
      < (Finset.univ : Finset n).card := by
        refine Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
        intro heq
        have hi : i ∈ (Finset.univ : Finset n).filter fun j ↦
            ‖v.ofLp i‖ < ‖v.ofLp j‖ ∨ (‖v.ofLp i‖ = ‖v.ofLp j‖ ∧ e j < e i) := by
          rw [heq]
          exact Finset.mem_univ i
        simp at hi
    _ = Fintype.card n := Finset.card_univ

/-- Strictly larger coordinate magnitude implies strictly smaller rank: if
`‖v.ofLp j‖ < ‖v.ofLp i‖`, then `dropCountRank e v i < dropCountRank e v j`. -/
theorem dropCountRank_lt_of_norm_gt (e : n ≃ Fin (Fintype.card n)) {v : EuclideanSpace 𝕜 n}
    {i j : n} (h : ‖v.ofLp j‖ < ‖v.ofLp i‖) : dropCountRank e v i < dropCountRank e v j :=
  dropCountRank_lt_of_rel e v (Or.inl h)

/-- Keeps only coordinates `i` of `v : EuclideanSpace 𝕜 n` with `dropCountRank e v i < p`
(retaining at most `p` largest-magnitude entries, breaking ties via `e`), setting all others to
`0`. -/
noncomputable def dropVecByCount (e : n ≃ Fin (Fintype.card n)) (p : ℕ)
    (v : EuclideanSpace 𝕜 n) : EuclideanSpace 𝕜 n :=
  WithLp.toLp 2 fun i ↦ if dropCountRank e v i < p then v.ofLp i else 0

/-- Definitional expansion of `Matrix.dropVecByCount`. -/
theorem dropVecByCount_def (e : n ≃ Fin (Fintype.card n)) (p : ℕ) (v : EuclideanSpace 𝕜 n) :
    dropVecByCount e p v =
      WithLp.toLp 2 fun i ↦ if dropCountRank e v i < p then v.ofLp i else 0 := by rfl

/-- Coordinatewise formula for `Matrix.dropVecByCount`. -/
@[simp, grind =] theorem dropVecByCount_apply (e : n ≃ Fin (Fintype.card n)) (p : ℕ)
    (v : EuclideanSpace 𝕜 n) (i : n) :
    (dropVecByCount e p v).ofLp i = if dropCountRank e v i < p then v.ofLp i else 0 := by rfl

/-- Count dropping with `p = 0` drops every coordinate and returns `0`. -/
@[simp, grind =] theorem dropVecByCount_zero (e : n ≃ Fin (Fintype.card n))
    (v : EuclideanSpace 𝕜 n) : dropVecByCount e 0 v = 0 := by
  ext i
  simp

/-- Count dropping applied to the zero vector returns `0`. -/
@[simp, grind =] theorem dropVecByCount_zero_vec (e : n ≃ Fin (Fintype.card n)) (p : ℕ) :
    dropVecByCount e p (0 : EuclideanSpace 𝕜 n) = 0 := by
  ext i
  simp

/-- When `Fintype.card n ≤ p`, count dropping leaves `v` unchanged. -/
theorem dropVecByCount_of_card_le (e : n ≃ Fin (Fintype.card n)) {p : ℕ}
    (hp : Fintype.card n ≤ p) (v : EuclideanSpace 𝕜 n) : dropVecByCount e p v = v := by
  ext i
  rw [dropVecByCount_apply, ite_eq_left ((dropCountRank_lt_card e v i).trans_le hp)]

/-- Count dropping does not enlarge coordinate support. -/
theorem support_dropVecByCount_subset (e : n ≃ Fin (Fintype.card n)) (p : ℕ)
    (v : EuclideanSpace 𝕜 n) :
    Function.support (dropVecByCount e p v).ofLp ⊆ Function.support v.ofLp := by
  intro i hi
  rw [Function.mem_support, dropVecByCount_apply] at hi
  split_ifs at hi
  · exact hi
  · exact False.elim (hi rfl)

/-- **Cardinality bound for count dropping**:
`(Function.support (dropVecByCount e p v).ofLp).ncard ≤ p`. -/
theorem card_support_dropVecByCount_le (e : n ≃ Fin (Fintype.card n)) (p : ℕ)
    (v : EuclideanSpace 𝕜 n) : (Function.support (dropVecByCount e p v).ofLp).ncard ≤ p := by
  let kept : Finset n := Finset.univ.filter fun i ↦ dropCountRank e v i < p
  have hsub : Function.support (dropVecByCount e p v).ofLp ⊆ (kept : Set n) := by
    intro i hi
    rw [Function.mem_support, dropVecByCount_apply] at hi
    simp only [kept, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    by_contra hlt
    exact hi (ite_eq_right hlt)
  have hcard : kept.card ≤ p := by
    calc
      kept.card = (kept.image (dropCountRank e v)).card :=
        (Finset.card_image_of_injective kept (dropCountRank_injective e v)).symm
      _ ≤ (Finset.range p).card := by
        refine Finset.card_le_card fun r hr ↦ ?_
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      _ = p := Finset.card_range p
  exact (Set.ncard_le_ncard hsub).trans (by simpa using hcard)

/-- Count dropping cannot increase the Euclidean norm: `‖dropVecByCount e p v‖ ≤ ‖v‖`. -/
theorem norm_dropVecByCount_le (e : n ≃ Fin (Fintype.card n)) (p : ℕ)
    (v : EuclideanSpace 𝕜 n) : ‖dropVecByCount e p v‖ ≤ ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp_rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [dropVecByCount_apply]
  split_ifs
  · exact le_rfl
  · simp

/-- Every dropped (or zeroed) entry of `dropVecByCount e p v` has norm at most every surviving
nonzero entry: if `(dropVecByCount e p v).ofLp i ≠ 0` and `(dropVecByCount e p v).ofLp j = 0`, then
`‖v.ofLp j‖ ≤ ‖v.ofLp i‖`. -/
theorem norm_apply_le_of_dropVecByCount_ne_zero {e : n ≃ Fin (Fintype.card n)} {p : ℕ}
    {v : EuclideanSpace 𝕜 n} {i j : n}
    (hi : (dropVecByCount e p v).ofLp i ≠ 0) (hj : (dropVecByCount e p v).ofLp j = 0) :
    ‖v.ofLp j‖ ≤ ‖v.ofLp i‖ := by
  have hri : dropCountRank e v i < p := by
    by_contra hge
    exact hi (by rw [dropVecByCount_apply, ite_eq_right hge])
  by_cases hrj : dropCountRank e v j < p
  · have hvj0 : v.ofLp j = 0 := by rwa [dropVecByCount_apply, ite_eq_left hrj] at hj
    rw [hvj0, norm_zero]
    exact norm_nonneg _
  · have hlt_rank : dropCountRank e v i < dropCountRank e v j := hri.trans_le (not_lt.mp hrj)
    by_contra! hgt
    exact hlt_rank.not_gt (dropCountRank_lt_of_norm_gt e hgt)

/-- Combined numerical vector dropping: first applies relative-tolerance dropping (`τ`), then
count dropping (`p`) with deterministic tie-breaking `e : n ≃ Fin (Fintype.card n)`. -/
noncomputable def dropVec (e : n ≃ Fin (Fintype.card n)) (τ : ℝ) (p : ℕ)
    (v : EuclideanSpace 𝕜 n) : EuclideanSpace 𝕜 n :=
  dropVecByCount e p (dropVecByTolerance τ v)

/-- Definitional expansion of `Matrix.dropVec`. -/
theorem dropVec_def (e : n ≃ Fin (Fintype.card n)) (τ : ℝ) (p : ℕ) (v : EuclideanSpace 𝕜 n) :
    dropVec e τ p v = dropVecByCount e p (dropVecByTolerance τ v) := by rfl

/-- When `p = 0`, `Matrix.dropVec` returns `0`. -/
@[simp, grind =] theorem dropVec_zero_count (e : n ≃ Fin (Fintype.card n)) (τ : ℝ)
    (v : EuclideanSpace 𝕜 n) : dropVec e τ 0 v = 0 := by
  simp [dropVec_def]

/-- `Matrix.dropVec` applied to `0` returns `0`. -/
@[simp, grind =] theorem dropVec_zero_vec (e : n ≃ Fin (Fintype.card n)) (τ : ℝ) (p : ℕ) :
    dropVec e τ p (0 : EuclideanSpace 𝕜 n) = 0 := by
  simp [dropVec_def]

/-- Setting `τ = 0` and `Fintype.card n ≤ p` disables both dropping rules and preserves `v`. -/
theorem dropVec_zero_tol_card_le (e : n ≃ Fin (Fintype.card n)) {p : ℕ}
    (hp : Fintype.card n ≤ p) (v : EuclideanSpace 𝕜 n) : dropVec e 0 p v = v := by
  rw [dropVec_def, dropVecByTolerance_zero_tol, dropVecByCount_of_card_le e hp]

/-- Combined dropping does not enlarge coordinate support. -/
theorem support_dropVec_subset (e : n ≃ Fin (Fintype.card n)) (τ : ℝ) (p : ℕ)
    (v : EuclideanSpace 𝕜 n) :
    Function.support (dropVec e τ p v).ofLp ⊆ Function.support v.ofLp :=
  (support_dropVecByCount_subset e p _).trans (support_dropVecByTolerance_subset τ v)

/-- Combined dropping retains at most `p` nonzero entries:
`(Function.support (dropVec e τ p v).ofLp).ncard ≤ p`. -/
theorem card_support_dropVec_le (e : n ≃ Fin (Fintype.card n)) (τ : ℝ) (p : ℕ)
    (v : EuclideanSpace 𝕜 n) : (Function.support (dropVec e τ p v).ofLp).ncard ≤ p :=
  card_support_dropVecByCount_le e p _

/-- Every surviving nonzero coordinate of `dropVec e τ p v` satisfies `τ * ‖v‖ ≤ ‖v.ofLp i‖`. -/
theorem le_norm_of_dropVec_ne_zero {e : n ≃ Fin (Fintype.card n)} {τ : ℝ} {p : ℕ}
    {v : EuclideanSpace 𝕜 n} {i : n} (hi : (dropVec e τ p v).ofLp i ≠ 0) :
    τ * ‖v‖ ≤ ‖v.ofLp i‖ :=
  le_norm_of_dropVecByTolerance_ne_zero (support_dropVecByCount_subset e p _ hi)

/-- Combined dropping cannot increase the Euclidean norm: `‖dropVec e τ p v‖ ≤ ‖v‖`. -/
theorem norm_dropVec_le (e : n ≃ Fin (Fintype.card n)) (τ : ℝ) (p : ℕ)
    (v : EuclideanSpace 𝕜 n) : ‖dropVec e τ p v‖ ≤ ‖v‖ :=
  (norm_dropVecByCount_le e p _).trans (norm_dropVecByTolerance_le τ v)

end VectorDropping

section DroppingWitnesses

/-- **Non-vacuity and separation witnesses on `EuclideanSpace 𝕜 (Fin 2)` for numerical dropping**:
on `v = WithLp.toLp 2 ![(3 : 𝕜), 4]` (`‖v‖ = 5`) and `w = WithLp.toLp 2 ![(1 : 𝕜), 1]`, with
`e = Equiv.refl (Fin 2)`:
1. Tolerance `τ = 7 / 10` (`7 / 10 * 5 = 7 / 2`) drops coordinate `0` and keeps coordinate `1`;
2. Tolerance `τ = 1 / 2` keeps both coordinates of `v`, while combined dropping with `p = 1`
   additionally drops coordinate `0` by count and leaves support cardinality `1`;
3. On equal-magnitude entries `w`, count dropping `p = 1` breaks ties deterministically via `e`,
   retaining coordinate `0` and dropping coordinate `1`. -/
theorem dropVec_witness_fin_two {𝕜 : Type*} [RCLike 𝕜] :
    let e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) := Equiv.refl (Fin 2)
    let v : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![(3 : 𝕜), 4]
    let w : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![(1 : 𝕜), 1]
    dropVecByTolerance (7 / 10) v = WithLp.toLp 2 ![0, (4 : 𝕜)] ∧
      dropVecByTolerance (7 / 10) v ≠ 0 ∧ dropVecByTolerance (7 / 10) v ≠ v ∧
      dropVecByTolerance (1 / 2) v = v ∧
      dropVec e (1 / 2) 1 v = WithLp.toLp 2 ![0, (4 : 𝕜)] ∧
      (Function.support (dropVec e (1 / 2) 1 v).ofLp).ncard = 1 ∧
      dropVecByCount e 1 w = WithLp.toLp 2 ![(1 : 𝕜), 0] := by
  dsimp only
  let e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) := Equiv.refl (Fin 2)
  let v : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![(3 : 𝕜), 4]
  let w : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![(1 : 𝕜), 1]
  have hv0 : ‖v.ofLp 0‖ = 3 := by simp [v]
  have hv1 : ‖v.ofLp 1‖ = 4 := by simp [v]
  have hv_norm : ‖v‖ = 5 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hv0, hv1,
      show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have htol7 : dropVecByTolerance (7 / 10) v = WithLp.toLp 2 ![0, (4 : 𝕜)] := by
    ext i
    fin_cases i
    · change (dropVecByTolerance (7 / 10) v).ofLp 0 = 0
      refine dropVecByTolerance_eq_zero_of_lt ?_
      rw [hv_norm, hv0]
      norm_num
    · change (dropVecByTolerance (7 / 10) v).ofLp 1 = 4
      have hself : (dropVecByTolerance (7 / 10) v).ofLp 1 = v.ofLp 1 := by
        refine dropVecByTolerance_eq_self_of_le ?_
        rw [hv_norm, hv1]
        norm_num
      simpa [v] using hself
  have htol5 : dropVecByTolerance (1 / 2) v = v := by
    ext i
    refine dropVecByTolerance_eq_self_of_le ?_
    rw [hv_norm]
    fin_cases i
    · change (1 / 2 : ℝ) * 5 ≤ ‖v.ofLp 0‖
      rw [hv0]
      norm_num
    · change (1 / 2 : ℝ) * 5 ≤ ‖v.ofLp 1‖
      rw [hv1]
      norm_num
  have hrank_v1 : dropCountRank e v 1 = 0 := by
    rw [dropCountRank_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _
    fin_cases j
    · change ¬(‖v.ofLp 1‖ < ‖v.ofLp 0‖ ∨ ‖v.ofLp 1‖ = ‖v.ofLp 0‖ ∧ e 0 < e 1)
      rw [hv0, hv1]
      norm_num
    · change ¬(‖v.ofLp 1‖ < ‖v.ofLp 1‖ ∨ ‖v.ofLp 1‖ = ‖v.ofLp 1‖ ∧ e 1 < e 1)
      simp
  have hrank_v0 : dropCountRank e v 0 = 1 := by
    have hgt : ‖v.ofLp 0‖ < ‖v.ofLp 1‖ := by rw [hv0, hv1]; norm_num
    have hlt := dropCountRank_lt_of_norm_gt e hgt
    have hcard := dropCountRank_lt_card e v 0
    simp only [Fintype.card_fin] at hcard
    omega
  have hcount_v : dropVec e (1 / 2) 1 v = WithLp.toLp 2 ![0, (4 : 𝕜)] := by
    rw [dropVec_def, htol5]
    ext i
    fin_cases i
    · change (dropVecByCount e 1 v).ofLp 0 = 0
      rw [dropVecByCount_apply, hrank_v0]
      simp
    · change (dropVecByCount e 1 v).ofLp 1 = 4
      rw [dropVecByCount_apply, hrank_v1]
      simp [v]
  have hsupp_v : (Function.support (dropVec e (1 / 2) 1 v).ofLp).ncard = 1 := by
    rw [hcount_v]
    have hsupp : Function.support (WithLp.toLp 2 ![0, (4 : 𝕜)] : EuclideanSpace 𝕜 (Fin 2)).ofLp =
        {(1 : Fin 2)} := by
      ext i
      fin_cases i <;> simp
    rw [hsupp, Set.ncard_singleton]
  have htol7_ne0 : dropVecByTolerance (7 / 10) v ≠ 0 := fun h0 ↦ by
    have h1 := congr_fun (congr_arg (WithLp.ofLp (p := 2)) (htol7.symm.trans h0)) 1
    simp at h1
  have htol7_nev : dropVecByTolerance (7 / 10) v ≠ v := fun hv ↦ by
    have h0 := congr_fun (congr_arg (WithLp.ofLp (p := 2)) (htol7.symm.trans hv)) 0
    simp [v] at h0
  have hw0 : ‖w.ofLp 0‖ = 1 := by simp [w]
  have hw1 : ‖w.ofLp 1‖ = 1 := by simp [w]
  have hrank_w0 : dropCountRank e w 0 = 0 := by
    rw [dropCountRank_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _
    fin_cases j
    · change ¬(‖w.ofLp 0‖ < ‖w.ofLp 0‖ ∨ ‖w.ofLp 0‖ = ‖w.ofLp 0‖ ∧ e 0 < e 0)
      simp
    · change ¬(‖w.ofLp 0‖ < ‖w.ofLp 1‖ ∨ ‖w.ofLp 0‖ = ‖w.ofLp 1‖ ∧ e 1 < e 0)
      rw [hw0, hw1]
      simp only [lt_self_iff_false, true_and, false_or]
      exact not_lt_of_ge (Fin.zero_le (1 : Fin 2))
  have hrank_w1 : dropCountRank e w 1 = 1 := by
    have h01 : dropCountRank e w 0 < dropCountRank e w 1 :=
      dropCountRank_lt_of_rel e w (Or.inr ⟨by rw [hw0, hw1], Fin.zero_lt_one⟩)
    have hcard := dropCountRank_lt_card e w 1
    simp only [Fintype.card_fin] at hcard
    omega
  have hcount_w : dropVecByCount e 1 w = WithLp.toLp 2 ![(1 : 𝕜), 0] := by
    ext i
    fin_cases i
    · change (dropVecByCount e 1 w).ofLp 0 = 1
      rw [dropVecByCount_apply, hrank_w0]
      simp [w]
    · change (dropVecByCount e 1 w).ofLp 1 = 0
      rw [dropVecByCount_apply, hrank_w1]
      simp
  exact ⟨htol7, htol7_ne0, htol7_nev, htol5, hcount_v, hsupp_v, hcount_w⟩

end DroppingWitnesses

end Matrix
