module

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability
public import PaperLib.NumericalAnalysis.TimeIntegration.GaussCollocation
public import PaperLib.NumericalAnalysis.TimeIntegration.SymplecticCollocation
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.LinearAlgebra.SymplecticGroup

import PaperLib.Analysis.Matrix.HadamardProduct
import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.Matrix.SubmatrixNorms
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Gauss–Legendre Runge–Kutta Stability, Linear Propagators, and Symplectic Structure

Algebraic stability of Gauss–Legendre collocation Runge–Kutta tableaus, two-trajectory bilinear
invariant conservation for symplectic Runge–Kutta methods, Euclidean spectral norm and condition
number bounds for the coupled linear stage system `𝒢_h = I - A ⊗ (h H)` and one-step propagator
`Φ = I + (bᵀ ⊗ I) 𝒢_h⁻¹ (1_s ⊗ h H)`, stage-equation realization, symplectic-group membership
on Hamiltonian matrices, and non-vacuity and sharpness witnesses, under standard Lean axioms.

## Main declarations

* `ButcherTableau.gaussCollocation_isAlgebraicallyStable`,
  `ButcherTableau.IsSymplecticTableau.bilinear_stageOut_eq`: algebraic stability and bilinear
  conservation (building on `gaussCollocation_isSymplecticTableau` from `SymplecticCollocation`).
* `Matrix.l2_opNorm_replicateRow`, `Matrix.l2_opNorm_replicateRow_fin_one`,
  `Matrix.l2_opNorm_replicateCol`, `Matrix.l2_opNorm_replicateCol_fin_one`,
  `Matrix.l2_opNorm_replicateCol_const_one`: exact `ℓ²` operator norms of replicated rows/cols.
* `ButcherTableau.linearStageMatrix`, `ButcherTableau.linearPropagator`,
  `ButcherTableau.linearStages`: linear stage system, propagator, conditioning, and symplecticity.
* `ButcherTableau.gaussCollocation_zero_linearPropagator_J_witness`,
  `ButcherTableau.not_forwardEulerTableau_isSymplecticTableau`,
  `ButcherTableau.forwardEulerTableau_linearPropagator_not_mem_symplecticGroup`: witnesses.
-/

public section

open scoped Kronecker Matrix

/-! ### 1. Gauss–Legendre Algebraic Stability and Bilinear Conservation -/

namespace ButcherTableau

/-- Every `(M + 1)`-stage Gauss–Legendre collocation Runge–Kutta tableau is algebraically
stable (`b_r ≥ 0` and `burrageButcherMatrix.PosSemidef`). -/
theorem gaussCollocation_isAlgebraicallyStable (M : ℕ) :
    (gaussCollocation M).IsAlgebraicallyStable :=
  (gaussCollocation_isSymplecticTableau M).isAlgebraicallyStable
    fun r ↦ (gaussCollocation_weights_pos M r).le

/-- **Two-Trajectory Bilinear Invariant Conservation**: if `T` is a symplectic Butcher tableau,
`B` is any bilinear form on a real module `E`, and `B (f y) z + B y (f z) = 0` for all `y, z`,
then any two stage solutions `(y₀, Y)` and `(z₀, Z)` satisfy
`B (T.stageOut f h y₀ Y) (T.stageOut f h z₀ Z) = B y₀ z₀`. -/
theorem IsSymplecticTableau.bilinear_stageOut_eq {s : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] {T : ButcherTableau s} (hT : T.IsSymplecticTableau)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {f : E → E} (hfB : ∀ y z : E, B (f y) z + B y (f z) = 0)
    {h : ℝ} {y₀ z₀ : E} {Y Z : Fin s → E}
    (hY : T.IsStageSolution f h y₀ Y) (hZ : T.IsStageSolution f h z₀ Z) :
    B (T.stageOut f h y₀ Y) (T.stageOut f h z₀ Z) = B y₀ z₀ := by
  let F : Fin s → E := fun i ↦ f (Y i)
  let G : Fin s → E := fun j ↦ f (Z j)
  have hy0 (j : Fin s) : y₀ = Y j - h • ∑ i : Fin s, T.matrix j i • F i := by
    have hj := isStageSolution_iff_forall.mp hY j; dsimp only [F]; rw [← hj]; abel
  have hz0 (i : Fin s) : z₀ = Z i - h • ∑ j : Fin s, T.matrix i j • G j := by
    have hi := isStageSolution_iff_forall.mp hZ i; dsimp only [G]; rw [← hi]; abel
  have hexp : B (T.stageOut f h y₀ Y) (T.stageOut f h z₀ Z) =
      B y₀ z₀ + h * (∑ i : Fin s, T.weights i * B (F i) z₀) +
        h * (∑ j : Fin s, T.weights j * B y₀ (G j)) +
        h ^ 2 * ∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.weights j) * B (F i) (G j) := by
    rw [stageOut_apply, stageOut_apply]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_sum,
      LinearMap.sum_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have hswap : (∑ j : Fin s, T.weights j * (h * ∑ i : Fin s, T.weights i * B (F i) (G j))) =
        h * ∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.weights j) * B (F i) (G j) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [F, G]; ring
    rw [hswap]; ring
  have hcross1 : h * (∑ i : Fin s, T.weights i * B (F i) z₀) =
      h * (∑ i : Fin s, T.weights i * B (F i) (Z i)) -
        h ^ 2 * ∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.matrix i j) * B (F i) (G j) := by
    have ht (i : Fin s) : T.weights i * B (F i) z₀ = T.weights i * B (F i) (Z i) -
        h * ∑ j : Fin s, T.weights i * T.matrix i j * B (F i) (G j) := by
      nth_rw 1 [hz0 i]
      simp only [map_sub, map_smul, map_sum, smul_eq_mul, mul_sub, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hcross2 : h * (∑ j : Fin s, T.weights j * B y₀ (G j)) =
      h * (∑ i : Fin s, T.weights i * B (Y i) (G i)) -
        h ^ 2 * ∑ i : Fin s, ∑ j : Fin s, (T.weights j * T.matrix j i) * B (F i) (G j) := by
    have ht (j : Fin s) : T.weights j * B y₀ (G j) = T.weights j * B (Y j) (G j) -
        h * ∑ i : Fin s, T.weights j * T.matrix j i * B (F i) (G j) := by
      nth_rw 1 [hy0 j]
      simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, map_sum,
        LinearMap.sum_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]; rw [Finset.sum_comm]; ring
  have hlin : (∑ i : Fin s, T.weights i * B (F i) (Z i)) +
        (∑ i : Fin s, T.weights i * B (Y i) (G i)) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [← mul_add, hfB (Y i) (Z i), mul_zero]
  have hm0 := isSymplecticTableau_iff_forall.mp hT
  have hquad : (∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.weights j) * B (F i) (G j)) -
        (∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.matrix i j) * B (F i) (G j)) -
        (∑ i : Fin s, ∑ j : Fin s, (T.weights j * T.matrix j i) * B (F i) (G j)) = 0 := by
    have hzero : ∑ i : Fin s, ∑ j : Fin s,
        (T.weights i * T.matrix i j + T.weights j * T.matrix j i - T.weights i * T.weights j) *
          B (F i) (G j) = 0 := by simp [hm0]
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hzero
    linarith
  rw [hexp, hcross1, hcross2]; linear_combination h * hlin + h ^ 2 * hquad

end ButcherTableau

/-! ### 2. Euclidean Operator Norms of Replicated Row and Column Matrices -/

namespace Matrix

section ReplicateNorms

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_le_of_forall {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n 𝕜} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : EuclideanSpace 𝕜 n, ‖A.toEuclideanLin x‖ ≤ c * ‖x‖) : ‖A‖ ≤ c :=
  l2_opNorm_def A ▸ ContinuousLinearMap.opNorm_le_bound _ hc h

/-- Exact `ℓ²` operator norm of a replicated row matrix `Matrix.replicateRow ι v`:
`‖Matrix.replicateRow ι v‖ = Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 v‖`. -/
theorem l2_opNorm_replicateRow {𝕜 ι n : Type*} [RCLike 𝕜] [Fintype ι] [Fintype n] [DecidableEq n]
    (v : n → 𝕜) :
    ‖Matrix.replicateRow ι v‖ = Real.sqrt (Fintype.card ι : ℝ) * ‖WithLp.toLp 2 v‖ := by
  let A : Matrix ι n 𝕜 := Matrix.replicateRow ι v
  let nv : ℝ := ‖WithLp.toLp 2 v‖
  have hnv_eq : nv = Real.sqrt (∑ j : n, ‖v j‖ ^ 2) := by
    simpa [nv] using PiLp.norm_eq_of_L2 (WithLp.toLp 2 v)
  have hupper : ‖A‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * nv := by
    refine l2_opNorm_le_of_forall (by positivity) fun x ↦ ?_
    have hdot : ‖∑ j : n, v j * x.ofLp j‖ ≤ nv * ‖x‖ := by
      have h1 : ‖∑ j : n, v j * x.ofLp j‖ ≤ ∑ j : n, ‖v j‖ * ‖x.ofLp j‖ := by
        simpa [norm_mul] using norm_sum_le (Finset.univ : Finset n) fun j ↦ v j * x.ofLp j
      have h2 : ∑ j : n, ‖v j‖ * ‖x.ofLp j‖ ≤ nv * ‖x‖ := by
        refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).mp ?_
        calc
          (∑ j : n, ‖v j‖ * ‖x.ofLp j‖) ^ 2
              ≤ (∑ j : n, ‖v j‖ ^ 2) * ∑ j : n, ‖x.ofLp j‖ ^ 2 :=
                Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖v j‖) (fun j ↦ ‖x.ofLp j‖)
          _ = (nv * ‖x‖) ^ 2 := by
                rw [mul_pow, hnv_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
                  EuclideanSpace.norm_sq_eq]
      exact h1.trans h2
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : ι, ‖(A.toEuclideanLin x).ofLp i‖ ^ 2
          = ∑ _i : ι, ‖∑ j : n, v j * x.ofLp j‖ ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ by simp [A, toLpLin_apply, Matrix.mulVec, dotProduct]
      _ ≤ ∑ _i : ι, (nv * ‖x‖) ^ 2 :=
              Finset.sum_le_sum fun _ _ ↦ pow_le_pow_left₀ (norm_nonneg _) hdot 2
      _ = (Real.sqrt (Fintype.card ι : ℝ) * nv * ‖x‖) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow]
              conv_lhs => rw [← Real.sq_sqrt (Nat.cast_nonneg (Fintype.card ι))]
              ring
  refine le_antisymm hupper ?_
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp [norm_nonneg]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · let x : EuclideanSpace 𝕜 n := WithLp.toLp 2 fun j ↦ star (v j)
    have hx_norm : ‖x‖ = nv := by rw [PiLp.norm_eq_of_L2, hnv_eq]; simp [x]
    have hx_pos : 0 < ‖x‖ := hx_norm ▸ norm_pos_iff.mpr fun h0 ↦ hv (funext fun j ↦ by
      simpa using congrArg (fun u : EuclideanSpace 𝕜 n ↦ u.ofLp j) h0)
    have hact_entry (i : ι) : (A.toEuclideanLin x).ofLp i = ((nv ^ 2 : ℝ) : 𝕜) := by
      simp only [toLpLin_apply, Matrix.mulVec, dotProduct, A, Matrix.replicateRow_apply, x,
        WithLp.ofLp_toLp]
      simp_rw [RCLike.star_def, RCLike.mul_conj]
      norm_cast
      rw [hnv_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hact : ‖A.toEuclideanLin x‖ = Real.sqrt (Fintype.card ι : ℝ) * nv * ‖x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [hact_entry, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg nv)]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hx_norm, mul_pow, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    exact le_of_mul_le_mul_right (hact ▸ A.l2_opNorm_mulVec x) hx_pos

/-- Exact `ℓ²` operator norm of a single-row matrix `Matrix.replicateRow (Fin 1) v`. -/
@[simp]
theorem l2_opNorm_replicateRow_fin_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (v : n → 𝕜) : ‖Matrix.replicateRow (Fin 1) v‖ = ‖WithLp.toLp 2 v‖ := by
  rw [l2_opNorm_replicateRow, Fintype.card_fin, Nat.cast_one, Real.sqrt_one, one_mul]

/-- Exact `ℓ²` operator norm of a replicated column matrix `Matrix.replicateCol ι w`:
`‖Matrix.replicateCol ι w‖ = Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 w‖`. -/
theorem l2_opNorm_replicateCol {𝕜 m ι : Type*} [RCLike 𝕜] [Fintype m] [Fintype ι] [DecidableEq ι]
    (w : m → 𝕜) :
    ‖Matrix.replicateCol ι w‖ = Real.sqrt (Fintype.card ι : ℝ) * ‖WithLp.toLp 2 w‖ := by
  classical
  have hconj : Matrix.replicateCol ι w = (Matrix.replicateRow ι fun i ↦ star (w i))ᴴ := by
    ext i j; simp [Matrix.conjTranspose_apply]
  have hnorm : ‖WithLp.toLp 2 (fun i : m ↦ star (w i))‖ = ‖WithLp.toLp 2 w‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]; simp
  rw [hconj, l2_opNorm_conjTranspose, l2_opNorm_replicateRow, hnorm]

/-- Exact `ℓ²` operator norm of a single-column matrix `Matrix.replicateCol (Fin 1) w`. -/
@[simp]
theorem l2_opNorm_replicateCol_fin_one {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] (w : m → 𝕜) :
    ‖Matrix.replicateCol (Fin 1) w‖ = ‖WithLp.toLp 2 w‖ := by
  rw [l2_opNorm_replicateCol, Fintype.card_fin, Nat.cast_one, Real.sqrt_one, one_mul]

/-- The single all-ones column `Matrix.replicateCol (Fin 1) (fun _ : m ↦ (1 : 𝕜))` has `ℓ²`
operator norm `Real.sqrt (Fintype.card m)`. -/
theorem l2_opNorm_replicateCol_const_one (𝕜 m : Type*) [RCLike 𝕜] [Fintype m] :
    ‖Matrix.replicateCol (Fin 1) (fun _ : m ↦ (1 : 𝕜))‖ = Real.sqrt (Fintype.card m : ℝ) := by
  rw [l2_opNorm_replicateCol_fin_one, PiLp.norm_eq_of_L2]; simp

end ReplicateNorms

end Matrix

/-! ### 3. Linear Runge–Kutta Stage System and One-Step Propagator -/

namespace ButcherTableau

section LinearSystemDefs

/-- The coupled linear Runge–Kutta stage matrix `𝒢_h = I_{s × α} - A ⊗ (h • H)` for a Butcher
tableau `T`, step size `h : R`, and matrix `H : Matrix α α R`. -/
def linearStageMatrix {s : ℕ} {α R : Type*} [Ring R] [Algebra ℝ R] [DecidableEq α]
    (T : ButcherTableau s) (h : R) (H : Matrix α α R) :
    Matrix (Fin s × α) (Fin s × α) R :=
  1 - T.matrix.map (algebraMap ℝ R) ⊗ₖ (h • H)

/-- Definitional expansion of `ButcherTableau.linearStageMatrix`. -/
theorem linearStageMatrix_def {s : ℕ} {α R : Type*} [Ring R] [Algebra ℝ R] [DecidableEq α]
    (T : ButcherTableau s) (h : R) (H : Matrix α α R) :
    T.linearStageMatrix h H = 1 - T.matrix.map (algebraMap ℝ R) ⊗ₖ (h • H) := by rfl

/-- Over `ℝ`, `T.linearStageMatrix h H` simplifies to `1 - T.matrix ⊗ₖ (h • H)`. -/
theorem linearStageMatrix_real {s : ℕ} {α : Type*} [DecidableEq α]
    (T : ButcherTableau s) (h : ℝ) (H : Matrix α α ℝ) :
    T.linearStageMatrix h H = 1 - T.matrix ⊗ₖ (h • H) := by rfl

/-- Entrywise evaluation of `ButcherTableau.linearStageMatrix`. -/
@[simp, grind =]
theorem linearStageMatrix_apply {s : ℕ} {α R : Type*} [Ring R] [Algebra ℝ R] [DecidableEq α]
    (T : ButcherTableau s) (h : R) (H : Matrix α α R) (p q : Fin s × α) :
    T.linearStageMatrix h H p q =
      (1 : Matrix (Fin s × α) (Fin s × α) R) p q -
        algebraMap ℝ R (T.matrix p.1 q.1) * (h * H p.2 q.2) := by
  rw [linearStageMatrix_def]
  simp [Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply]

/-- At step size `h = 0`, the linear stage matrix reduces to the identity. -/
@[simp, grind =]
theorem linearStageMatrix_zero {s : ℕ} {α R : Type*} [Ring R] [Algebra ℝ R] [DecidableEq α]
    (T : ButcherTableau s) (H : Matrix α α R) :
    T.linearStageMatrix 0 H = 1 := by
  rw [linearStageMatrix_def, zero_smul, Matrix.kronecker_zero, sub_zero]

/-- Complement identity `1 - T.linearStageMatrix h H = A ⊗ₖ (h • H)`. -/
theorem one_sub_linearStageMatrix {s : ℕ} {α R : Type*} [Ring R] [Algebra ℝ R] [DecidableEq α]
    (T : ButcherTableau s) (h : R) (H : Matrix α α R) :
    1 - T.linearStageMatrix h H = T.matrix.map (algebraMap ℝ R) ⊗ₖ (h • H) := by
  rw [linearStageMatrix_def, sub_sub_cancel]

/-- Difference identity for `ButcherTableau.linearStageMatrix`. -/
theorem linearStageMatrix_sub {s : ℕ} {α R : Type*} [Ring R] [Algebra ℝ R] [DecidableEq α]
    (T : ButcherTableau s) (h₁ : R) (H₁ : Matrix α α R) (h₂ : R) (H₂ : Matrix α α R) :
    T.linearStageMatrix h₁ H₁ - T.linearStageMatrix h₂ H₂ =
      T.matrix.map (algebraMap ℝ R) ⊗ₖ (h₂ • H₂ - h₁ • H₁) := by
  ext p q
  simp only [Matrix.sub_apply, linearStageMatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  noncomm_ring

/-- The Runge–Kutta one-step linear propagator
`Φ(h, H) = I + (bᵀ ⊗ I) 𝒢_h⁻¹ (1_s ⊗ (h • H))` extracted from `Fin 1 × α` blocks. -/
noncomputable def linearPropagator {s : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (T : ButcherTableau s) (h : ℝ) (H : Matrix α α ℝ) : Matrix α α ℝ :=
  1 + (((Matrix.replicateRow (Fin 1) T.weights ⊗ₖ (1 : Matrix α α ℝ)) *
      (T.linearStageMatrix h H)⁻¹ *
      (Matrix.replicateCol (Fin 1) (fun _ : Fin s ↦ (1 : ℝ)) ⊗ₖ (h • H))).submatrix
    (fun a ↦ ((0 : Fin 1), a)) (fun b ↦ ((0 : Fin 1), b)))

/-- Definitional expansion of `ButcherTableau.linearPropagator`. -/
theorem linearPropagator_def {s : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (T : ButcherTableau s) (h : ℝ) (H : Matrix α α ℝ) :
    T.linearPropagator h H =
      1 + (((Matrix.replicateRow (Fin 1) T.weights ⊗ₖ (1 : Matrix α α ℝ)) *
          (T.linearStageMatrix h H)⁻¹ *
          (Matrix.replicateCol (Fin 1) (fun _ : Fin s ↦ (1 : ℝ)) ⊗ₖ (h • H))).submatrix
        (fun a ↦ ((0 : Fin 1), a)) (fun b ↦ ((0 : Fin 1), b))) := by rfl

/-- Entrywise evaluation of `ButcherTableau.linearPropagator`. -/
@[simp, grind =]
theorem linearPropagator_apply {s : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (T : ButcherTableau s) (h : ℝ) (H : Matrix α α ℝ) (a b : α) :
    T.linearPropagator h H a b =
      (1 : Matrix α α ℝ) a b +
        ((Matrix.replicateRow (Fin 1) T.weights ⊗ₖ (1 : Matrix α α ℝ)) *
          (T.linearStageMatrix h H)⁻¹ *
          (Matrix.replicateCol (Fin 1) (fun _ : Fin s ↦ (1 : ℝ)) ⊗ₖ (h • H))) (0, a) (0, b) := by
  rfl

/-- At step size `h = 0`, the linear propagator reduces to the identity matrix. -/
@[simp, grind =]
theorem linearPropagator_zero {s : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (T : ButcherTableau s) (H : Matrix α α ℝ) :
    T.linearPropagator 0 H = 1 := by
  simp [linearPropagator_def]

/-- Reindexed Kronecker block identity lifting `T.linearPropagator h H` to `Fin 1 × α`:
`Φ.submatrix Prod.snd Prod.snd = I + (bᵀ ⊗ I) 𝒢_h⁻¹ (1_s ⊗ hH)`. -/
theorem linearPropagator_submatrix_eq {s : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (T : ButcherTableau s) (h : ℝ) (H : Matrix α α ℝ) :
    (T.linearPropagator h H).submatrix Prod.snd Prod.snd =
      1 + (Matrix.replicateRow (Fin 1) T.weights ⊗ₖ (1 : Matrix α α ℝ)) *
        (T.linearStageMatrix h H)⁻¹ *
        (Matrix.replicateCol (Fin 1) (fun _ : Fin s ↦ (1 : ℝ)) ⊗ₖ (h • H)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Fin.eq_zero i, Fin.eq_zero j]
  simp only [Matrix.submatrix_apply, linearPropagator_apply, Matrix.add_apply]
  congr 1
  by_cases hab : a = b
  · subst hab; simp
  · have hne : ((0 : Fin 1), a) ≠ (0, b) := fun h0 ↦ hab (congrArg Prod.snd h0)
    rw [Matrix.one_apply_ne hab, Matrix.one_apply_ne hne]

/-- Explicit block-sum expansion of the `(a, b)` entry of `T.linearPropagator h H`. -/
theorem linearPropagator_apply_eq_sum {s : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (T : ButcherTableau s) (h : ℝ) (H : Matrix α α ℝ) (a b : α) :
    T.linearPropagator h H a b =
      (1 : Matrix α α ℝ) a b +
        h * ∑ i : Fin s, ∑ j : Fin s, ∑ c : α,
          T.weights i * (T.linearStageMatrix h H)⁻¹ (i, a) (j, c) * H c b := by
  rw [linearPropagator_apply]
  congr 1
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hmid (j : Fin s) (c : α) :
      ((Matrix.replicateRow (Fin 1) T.weights ⊗ₖ (1 : Matrix α α ℝ)) *
        (T.linearStageMatrix h H)⁻¹) (0, a) (j, c) =
      ∑ i : Fin s, T.weights i * (T.linearStageMatrix h H)⁻¹ (i, a) (j, c) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro d _ hda; simp [Matrix.one_apply_ne hda.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  simp_rw [hmid, Matrix.kroneckerMap_apply, Matrix.replicateCol_apply, Matrix.smul_apply,
    smul_eq_mul, one_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun c _ ↦ by ring

/-- Canonical explicit linear stage vector `Y : Fin s → (α → ℝ)` obtained by solving
`𝒢_h Y_vec = 1_s ⊗ y₀`. -/
noncomputable def linearStages {s : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (T : ButcherTableau s) (h : ℝ) (H : Matrix α α ℝ) (y₀ : α → ℝ) : Fin s → (α → ℝ) :=
  fun i a ↦ ((T.linearStageMatrix h H)⁻¹ *ᵥ fun p : Fin s × α ↦ y₀ p.2) (i, a)

/-- Definitional expansion of `ButcherTableau.linearStages`. -/
theorem linearStages_def {s : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (T : ButcherTableau s) (h : ℝ) (H : Matrix α α ℝ) (y₀ : α → ℝ) :
    T.linearStages h H y₀ =
      fun i a ↦ ((T.linearStageMatrix h H)⁻¹ *ᵥ fun p : Fin s × α ↦ y₀ p.2) (i, a) := by rfl

/-- Componentwise evaluation of `ButcherTableau.linearStages`. -/
@[simp, grind =]
theorem linearStages_apply {s : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (T : ButcherTableau s) (h : ℝ) (H : Matrix α α ℝ) (y₀ : α → ℝ) (i : Fin s) (a : α) :
    T.linearStages h H y₀ i a =
      ((T.linearStageMatrix h H)⁻¹ *ᵥ fun p : Fin s × α ↦ y₀ p.2) (i, a) := by rfl

end LinearSystemDefs

/-! ### 4. Conditioning, Invertibility, and Spectral Norm Estimates -/

section LinearConditioning

open scoped Matrix.Norms.L2Operator

/-- Exact `ℓ²` operator norm of `1 - T.linearStageMatrix h H`:
`‖1 - T.linearStageMatrix h H‖ = ‖T.matrix‖ * (|h| * ‖H‖)`. -/
theorem l2_opNorm_linearStageMatrix_sub_one {s : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (T : ButcherTableau s) (h : ℝ) (H : Matrix α α ℝ) :
    ‖1 - T.linearStageMatrix h H‖ = ‖T.matrix‖ * (|h| * ‖H‖) := by
  rw [one_sub_linearStageMatrix]
  change ‖T.matrix ⊗ₖ (h • H)‖ = _
  rw [Matrix.l2_opNorm_kronecker, norm_smul, Real.norm_eq_abs]

/-- **Neumann-Series Invertibility**: if `‖T.matrix‖ * |h| * ‖H‖ < 1`, then
`T.linearStageMatrix h H` is invertible (`IsUnit`). -/
theorem isUnit_linearStageMatrix_of_norm_lt {s : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (T : ButcherTableau s) {h : ℝ} {H : Matrix α α ℝ} (hη : ‖T.matrix‖ * |h| * ‖H‖ < 1) :
    IsUnit (T.linearStageMatrix h H) := by
  refine Matrix.isUnit_of_l2_opNorm_sub_one_lt_one ?_
  rw [norm_sub_rev, l2_opNorm_linearStageMatrix_sub_one, ← mul_assoc]
  exact hη

/-- Upper `ℓ²` operator norm bound on the linear stage matrix:
`‖T.linearStageMatrix h H‖ ≤ 1 + ‖T.matrix‖ * |h| * ‖H‖`. -/
theorem l2_opNorm_linearStageMatrix_le {s : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (T : ButcherTableau s) (h : ℝ) (H : Matrix α α ℝ) :
    ‖T.linearStageMatrix h H‖ ≤ 1 + ‖T.matrix‖ * |h| * ‖H‖ := by
  have h1 := norm_sub_le (1 : Matrix (Fin s × α) (Fin s × α) ℝ) (1 - T.linearStageMatrix h H)
  rw [sub_sub_cancel, l2_opNorm_linearStageMatrix_sub_one, ← mul_assoc] at h1
  exact h1.trans (add_le_add Matrix.l2_opNorm_one_le le_rfl)

/-- Lower `ℓ²` operator norm bound on the linear stage matrix when `α` is nonempty and `1 ≤ s`:
`1 - ‖T.matrix‖ * |h| * ‖H‖ ≤ ‖T.linearStageMatrix h H‖`. -/
theorem sub_le_l2_opNorm_linearStageMatrix {s : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (hs : 1 ≤ s) (T : ButcherTableau s) (h : ℝ) (H : Matrix α α ℝ) :
    1 - ‖T.matrix‖ * |h| * ‖H‖ ≤ ‖T.linearStageMatrix h H‖ := by
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  have htri := norm_add_le (T.linearStageMatrix h H) (1 - T.linearStageMatrix h H)
  rw [add_sub_cancel, Matrix.l2_opNorm_one, l2_opNorm_linearStageMatrix_sub_one,
    ← mul_assoc] at htri
  linarith

/-- Upper `ℓ²` operator norm bound on `(T.linearStageMatrix h H)⁻¹` under
`‖T.matrix‖ * |h| * ‖H‖ < 1`: `‖(T.linearStageMatrix h H)⁻¹‖ ≤ (1 - ‖T.matrix‖ * |h| * ‖H‖)⁻¹`. -/
theorem l2_opNorm_inv_linearStageMatrix_le_of_norm_lt {s : ℕ} {α : Type*} [Fintype α]
    [DecidableEq α] (T : ButcherTableau s) {h : ℝ} {H : Matrix α α ℝ}
    (hη : ‖T.matrix‖ * |h| * ‖H‖ < 1) :
    ‖(T.linearStageMatrix h H)⁻¹‖ ≤ (1 - ‖T.matrix‖ * |h| * ‖H‖)⁻¹ := by
  refine Matrix.l2_opNorm_inv_le_of_l2_opNorm_sub_one_lt ?_ hη
  rw [l2_opNorm_linearStageMatrix_sub_one, mul_assoc]

/-- Lower `ℓ²` operator norm bound on `(T.linearStageMatrix h H)⁻¹` when `α` is nonempty and
`1 ≤ s` under `‖T.matrix‖ * |h| * ‖H‖ < 1`:
`(1 + ‖T.matrix‖ * |h| * ‖H‖)⁻¹ ≤ ‖(T.linearStageMatrix h H)⁻¹‖`. -/
theorem inv_le_l2_opNorm_inv_linearStageMatrix_of_norm_lt {s : ℕ} {α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] (hs : 1 ≤ s) (T : ButcherTableau s) {h : ℝ}
    {H : Matrix α α ℝ} (hη : ‖T.matrix‖ * |h| * ‖H‖ < 1) :
    (1 + ‖T.matrix‖ * |h| * ‖H‖)⁻¹ ≤ ‖(T.linearStageMatrix h H)⁻¹‖ := by
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  have hdet := (T.linearStageMatrix h H).isUnit_iff_isUnit_det.mp
    (T.isUnit_linearStageMatrix_of_norm_lt hη)
  have hmul : 1 ≤ ‖T.linearStageMatrix h H‖ * ‖(T.linearStageMatrix h H)⁻¹‖ := by
    rw [← Matrix.l2_opNorm_one (𝕜 := ℝ) (n := Fin s × α), ← Matrix.mul_nonsing_inv _ hdet]
    exact norm_mul_le _ _
  have hpos : 0 < 1 + ‖T.matrix‖ * |h| * ‖H‖ := by positivity
  rw [inv_le_iff_one_le_mul₀' hpos]
  exact hmul.trans (mul_le_mul_of_nonneg_right (T.l2_opNorm_linearStageMatrix_le h H)
    (norm_nonneg _))

/-- Condition number bound for the linear stage matrix under `η := ‖T.matrix‖ * |h| * ‖H‖ < 1`:
`(T.linearStageMatrix h H).l2CondNumber ≤ (1 + η) / (1 - η)`. -/
theorem l2CondNumber_linearStageMatrix_le_of_norm_lt {s : ℕ} {α : Type*} [Fintype α]
    [DecidableEq α] (T : ButcherTableau s) {h : ℝ} {H : Matrix α α ℝ}
    (hη : ‖T.matrix‖ * |h| * ‖H‖ < 1) :
    (T.linearStageMatrix h H).l2CondNumber ≤
      (1 + ‖T.matrix‖ * |h| * ‖H‖) / (1 - ‖T.matrix‖ * |h| * ‖H‖) := by
  rw [Matrix.l2CondNumber_def, div_eq_mul_inv]
  exact mul_le_mul (T.l2_opNorm_linearStageMatrix_le h H)
    (T.l2_opNorm_inv_linearStageMatrix_le_of_norm_lt hη) (norm_nonneg _) (by positivity)

/-- Spectral `ℓ²` operator norm bound on the linear propagator `T.linearPropagator h H`:
`‖T.linearPropagator h H‖ ≤`
`1 + ‖WithLp.toLp 2 T.weights‖ * Real.sqrt s * ‖𝒢_h⁻¹‖ * (|h| * ‖H‖)`. -/
theorem l2_opNorm_linearPropagator_le {s : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (T : ButcherTableau s) (h : ℝ) (H : Matrix α α ℝ) :
    ‖T.linearPropagator h H‖ ≤
      1 + ‖WithLp.toLp 2 T.weights‖ * Real.sqrt s *
        ‖(T.linearStageMatrix h H)⁻¹‖ * (|h| * ‖H‖) := by
  let e : α ≃ Fin 1 × α :=
    ⟨fun a ↦ ((0 : Fin 1), a), Prod.snd, fun _ ↦ rfl, fun ⟨i, _⟩ ↦ by rw [Fin.eq_zero i]⟩
  let Rmat : Matrix (Fin 1 × α) (Fin s × α) ℝ :=
    Matrix.replicateRow (Fin 1) T.weights ⊗ₖ (1 : Matrix α α ℝ)
  let Ginv : Matrix (Fin s × α) (Fin s × α) ℝ := (T.linearStageMatrix h H)⁻¹
  let Cmat : Matrix (Fin s × α) (Fin 1 × α) ℝ :=
    Matrix.replicateCol (Fin 1) (fun _ : Fin s ↦ (1 : ℝ)) ⊗ₖ (h • H)
  have hsub : ‖(Rmat * Ginv * Cmat).submatrix (fun a ↦ ((0 : Fin 1), a))
      (fun b ↦ ((0 : Fin 1), b))‖ = ‖Rmat * Ginv * Cmat‖ :=
    Matrix.l2_opNorm_submatrix_equiv (Rmat * Ginv * Cmat) e e
  have hR : ‖Rmat‖ ≤ ‖WithLp.toLp 2 T.weights‖ := by
    rw [show Rmat = Matrix.replicateRow (Fin 1) T.weights ⊗ₖ (1 : Matrix α α ℝ) from rfl,
      Matrix.l2_opNorm_kronecker, Matrix.l2_opNorm_replicateRow_fin_one]
    exact mul_le_of_le_one_right (norm_nonneg _) Matrix.l2_opNorm_one_le
  have hC : ‖Cmat‖ = Real.sqrt s * (|h| * ‖H‖) := by
    rw [show Cmat = Matrix.replicateCol (Fin 1) (fun _ : Fin s ↦ (1 : ℝ)) ⊗ₖ (h • H) from rfl,
      Matrix.l2_opNorm_kronecker, Matrix.l2_opNorm_replicateCol_const_one, Fintype.card_fin,
      norm_smul, Real.norm_eq_abs]
  calc
    ‖T.linearPropagator h H‖
        ≤ ‖(1 : Matrix α α ℝ)‖ + ‖(Rmat * Ginv * Cmat).submatrix (fun a ↦ ((0 : Fin 1), a))
            (fun b ↦ ((0 : Fin 1), b))‖ := by rw [linearPropagator_def]; exact norm_add_le _ _
    _ ≤ 1 + ‖Rmat * Ginv * Cmat‖ := add_le_add Matrix.l2_opNorm_one_le hsub.le
    _ ≤ 1 + ‖Rmat‖ * ‖Ginv‖ * ‖Cmat‖ := by
          gcongr
          exact (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 + ‖WithLp.toLp 2 T.weights‖ * ‖Ginv‖ * ‖Cmat‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hR (norm_nonneg Ginv)) (norm_nonneg Cmat))
    _ = 1 + ‖WithLp.toLp 2 T.weights‖ * Real.sqrt s * ‖Ginv‖ * (|h| * ‖H‖) := by rw [hC]; ring

/-- Explicit Neumann-series spectral bound on `T.linearPropagator h H` when
`‖T.matrix‖ * |h| * ‖H‖ < 1`. -/
theorem l2_opNorm_linearPropagator_le_of_norm_lt {s : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (T : ButcherTableau s) {h : ℝ} {H : Matrix α α ℝ} (hη : ‖T.matrix‖ * |h| * ‖H‖ < 1) :
    ‖T.linearPropagator h H‖ ≤
      1 + ‖WithLp.toLp 2 T.weights‖ * Real.sqrt s * (|h| * ‖H‖) /
        (1 - ‖T.matrix‖ * |h| * ‖H‖) := by
  have hinv := T.l2_opNorm_inv_linearStageMatrix_le_of_norm_lt hη
  have hle : 1 + ‖WithLp.toLp 2 T.weights‖ * Real.sqrt s *
      ‖(T.linearStageMatrix h H)⁻¹‖ * (|h| * ‖H‖) ≤
      1 + ‖WithLp.toLp 2 T.weights‖ * Real.sqrt s * (|h| * ‖H‖) /
        (1 - ‖T.matrix‖ * |h| * ‖H‖) := by
    rw [div_eq_mul_inv, mul_right_comm _ (|h| * ‖H‖)]; gcongr
  exact (T.l2_opNorm_linearPropagator_le h H).trans hle

end LinearConditioning

/-! ### 5. Stage Realization and Symplectic Preservation on Linear Hamiltonian Systems -/

section StageRealizationAndSymplectic

private lemma linearStageMatrix_mulVec_apply {s : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (T : ButcherTableau s) (h : ℝ) (H : Matrix α α ℝ) (Y : Fin s → (α → ℝ))
    (i : Fin s) (a : α) :
    (T.linearStageMatrix h H *ᵥ fun p : Fin s × α ↦ Y p.1 p.2) (i, a) =
      Y i a - h * ∑ j : Fin s, T.matrix i j * (H *ᵥ Y j) a := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [linearStageMatrix_apply, Algebra.algebraMap_self, RingHom.id_apply, sub_mul,
    Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        rw [Matrix.one_apply_ne (fun h0 ↦ hba (congrArg Prod.snd h0).symm), zero_mul]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro j _ hji
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [Matrix.one_apply_ne (fun h0 ↦ hji (congrArg Prod.fst h0).symm), zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma linearStageMatrix_mulVec_eq_iff {s : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (T : ButcherTableau s) (h : ℝ) (H : Matrix α α ℝ) (y₀ : α → ℝ) (Y : Fin s → (α → ℝ)) :
    T.IsStageSolution (fun x ↦ H *ᵥ x) h y₀ Y ↔
      T.linearStageMatrix h H *ᵥ (fun p : Fin s × α ↦ Y p.1 p.2) =
        fun p : Fin s × α ↦ y₀ p.2 := by
  rw [isStageSolution_iff_forall]
  constructor
  · intro hY; ext ⟨i, a⟩
    rw [linearStageMatrix_mulVec_apply]
    have hi := congrFun (hY i) a
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hi
    linarith
  · intro hG i; ext a
    have hia := congrFun hG (i, a)
    rw [linearStageMatrix_mulVec_apply] at hia
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    linarith

/-- When `T.linearStageMatrix h H` is invertible (`IsUnit`), `T.linearStages h H y₀` solves
`T.IsStageSolution (fun x ↦ H *ᵥ x) h y₀`. -/
theorem isStageSolution_linearStages {s : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (T : ButcherTableau s) {h : ℝ} {H : Matrix α α ℝ}
    (hG : IsUnit (T.linearStageMatrix h H)) (y₀ : α → ℝ) :
    T.IsStageSolution (fun x ↦ H *ᵥ x) h y₀ (T.linearStages h H y₀) := by
  rw [linearStageMatrix_mulVec_eq_iff]
  have hdet := (T.linearStageMatrix h H).isUnit_iff_isUnit_det.mp hG
  have heq : (fun p : Fin s × α ↦ T.linearStages h H y₀ p.1 p.2) =
      (T.linearStageMatrix h H)⁻¹ *ᵥ fun p : Fin s × α ↦ y₀ p.2 := by
    ext p; simp [linearStages_apply]
  rw [heq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Uniqueness of linear stage solutions whenever `T.linearStageMatrix h H` is invertible. -/
theorem eq_linearStages_of_isStageSolution {s : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (T : ButcherTableau s) {h : ℝ} {H : Matrix α α ℝ}
    (hG : IsUnit (T.linearStageMatrix h H)) {y₀ : α → ℝ} {Y : Fin s → (α → ℝ)}
    (hY : T.IsStageSolution (fun x ↦ H *ᵥ x) h y₀ Y) :
    Y = T.linearStages h H y₀ := by
  rw [linearStageMatrix_mulVec_eq_iff] at hY
  have hdet := (T.linearStageMatrix h H).isUnit_iff_isUnit_det.mp hG
  have hsolve := congrArg ((T.linearStageMatrix h H)⁻¹ *ᵥ ·) hY
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hsolve
  ext i a; exact congrFun hsolve (i, a)

private lemma inv_linearStageMatrix_comm_one_kronecker {s : ℕ} {α : Type*} [Fintype α]
    [DecidableEq α] (T : ButcherTableau s) {h : ℝ} {H : Matrix α α ℝ}
    (hG : IsUnit (T.linearStageMatrix h H)) :
    (T.linearStageMatrix h H)⁻¹ * ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ (h • H)) =
      ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ (h • H)) * (T.linearStageMatrix h H)⁻¹ := by
  have hdet := (T.linearStageMatrix h H).isUnit_iff_isUnit_det.mp hG
  let G := T.linearStageMatrix h H
  let D := (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ (h • H)
  have hcomm : G * D = D * G := by
    simp only [G, D, linearStageMatrix_real, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
      ← Matrix.mul_kronecker_mul]
  calc G⁻¹ * D = G⁻¹ * (D * G) * G⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv G hdet, Matrix.mul_one]
    _ = G⁻¹ * (G * D) * G⁻¹ := by rw [← hcomm]
    _ = D * G⁻¹ := by
          rw [← Matrix.mul_assoc G⁻¹ G D, Matrix.nonsing_inv_mul G hdet, Matrix.one_mul]

/-- When `T.linearStageMatrix h H` is invertible, multiplying `T.linearPropagator h H` by `y₀`
coincides with `T.stageOut (fun x ↦ H *ᵥ x) h y₀ (T.linearStages h H y₀)`. -/
theorem linearPropagator_mulVec_eq_stageOut {s : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (T : ButcherTableau s) {h : ℝ} {H : Matrix α α ℝ}
    (hG : IsUnit (T.linearStageMatrix h H)) (y₀ : α → ℝ) :
    T.linearPropagator h H *ᵥ y₀ =
      T.stageOut (fun x ↦ H *ᵥ x) h y₀ (T.linearStages h H y₀) := by
  let Rmat := Matrix.replicateRow (Fin 1) T.weights ⊗ₖ (1 : Matrix α α ℝ)
  let R_H := Matrix.replicateRow (Fin 1) T.weights ⊗ₖ (h • H)
  let Ginv := (T.linearStageMatrix h H)⁻¹
  let C_H := Matrix.replicateCol (Fin 1) (fun _ : Fin s ↦ (1 : ℝ)) ⊗ₖ (h • H)
  let C_1 := Matrix.replicateCol (Fin 1) (fun _ : Fin s ↦ (1 : ℝ)) ⊗ₖ (1 : Matrix α α ℝ)
  let D_H := (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ (h • H)
  have hprod : Rmat * Ginv * C_H = R_H * Ginv * C_1 := by
    have hC : C_H = D_H * C_1 := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have hR : Rmat * D_H = R_H := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    calc Rmat * Ginv * C_H = Rmat * (Ginv * D_H) * C_1 := by
          rw [hC, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = Rmat * (D_H * Ginv) * C_1 := by rw [T.inv_linearStageMatrix_comm_one_kronecker hG]
      _ = R_H * Ginv * C_1 := by rw [← Matrix.mul_assoc Rmat D_H, hR]
  let y_lift : Fin 1 × α → ℝ := fun p ↦ y₀ p.2
  have hC1_mul : C_1 *ᵥ y_lift = fun p : Fin s × α ↦ y₀ p.2 := by
    ext ⟨j, d⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one,
      Finset.sum_eq_single d]
    · simp [C_1, y_lift]
    · intro b _ hbd; simp [C_1, Matrix.one_apply_ne hbd.symm]
    · intro hd; exact absurd (Finset.mem_univ d) hd
  ext a
  rw [Matrix.mulVec, dotProduct]
  simp_rw [linearPropagator_apply, add_mul, Finset.sum_add_distrib]
  have h1 : (∑ b : α, (1 : Matrix α α ℝ) a b * y₀ b) = y₀ a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Matrix.one_apply_ne hba.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have h2 : (∑ b : α, (Rmat * Ginv * C_H) (0, a) (0, b) * y₀ b) =
      ((R_H * Ginv * C_1) *ᵥ y_lift) (0, a) := by
    rw [hprod, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one]
  have h3 : ((R_H * Ginv * C_1) *ᵥ y_lift) (0, a) =
      h * ∑ i : Fin s, T.weights i * (H *ᵥ T.linearStages h H y₀ i) a := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hC1_mul]
    have hG_vec : Ginv *ᵥ (fun p : Fin s × α ↦ y₀ p.2) =
        fun p : Fin s × α ↦ T.linearStages h H y₀ p.1 p.2 := by ext p; rfl
    rw [hG_vec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [R_H, Matrix.smul_apply, smul_eq_mul]; ring
  rw [h1, h2, h3, stageOut_apply]; simp [smul_eq_mul]

/-- **Linear Runge–Kutta Stage Solution & Readout Identity**: when
`IsUnit (T.linearStageMatrix h H)`, `Y := T.linearStages h H y₀` satisfies
`T.IsStageSolution (H *ᵥ ·) h y₀ Y` and
`T.linearPropagator h H *ᵥ y₀ = T.stageOut (H *ᵥ ·) h y₀ Y`. -/
theorem isStageSolution_linear {s : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (T : ButcherTableau s) {h : ℝ} {H : Matrix α α ℝ}
    (hG : IsUnit (T.linearStageMatrix h H)) (y₀ : α → ℝ) :
    let Y : Fin s → (α → ℝ) := T.linearStages h H y₀
    T.IsStageSolution (fun x ↦ H *ᵥ x) h y₀ Y ∧
      T.linearPropagator h H *ᵥ y₀ = T.stageOut (fun x ↦ H *ᵥ x) h y₀ Y :=
  ⟨T.isStageSolution_linearStages hG y₀, T.linearPropagator_mulVec_eq_stageOut hG y₀⟩

/-- **Symplectic Matrix Identity for Linear Propagators**: if `T` is a symplectic Butcher tableau,
`T.linearStageMatrix h H` is invertible, and `H` is infinitesimally symplectic
(`Hᵀ * J + J * H = 0`), then `(T.linearPropagator h H)ᵀ * J * (T.linearPropagator h H) = J`. -/
theorem IsSymplecticTableau.transpose_linearPropagator_mul_J_mul {s : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] {T : ButcherTableau s} (hT : T.IsSymplecticTableau)
    {h : ℝ} {H : Matrix (α ⊕ α) (α ⊕ α) ℝ}
    (hG : IsUnit (T.linearStageMatrix h H))
    (hHJ : Hᵀ * Matrix.J α ℝ + Matrix.J α ℝ * H = 0) :
    (T.linearPropagator h H)ᵀ * Matrix.J α ℝ * (T.linearPropagator h H) = Matrix.J α ℝ := by
  let B : ((α ⊕ α) → ℝ) →ₗ[ℝ] ((α ⊕ α) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ dotProduct u (Matrix.J α ℝ *ᵥ v)
          map_add' := fun v w ↦ by rw [Matrix.mulVec_add, dotProduct_add]
          map_smul' := fun r v ↦ by rw [Matrix.mulVec_smul, dotProduct_smul]; rfl }
      map_add' := fun u₁ u₂ ↦ by ext v; simp [add_dotProduct]
      map_smul' := fun r u ↦ by ext v; simp [smul_dotProduct] }
  have hfB : ∀ y z : (α ⊕ α) → ℝ, B (H *ᵥ y) z + B y (H *ᵥ z) = 0 := fun y z ↦ by
    change dotProduct (H *ᵥ y) (Matrix.J α ℝ *ᵥ z) + dotProduct y (Matrix.J α ℝ *ᵥ (H *ᵥ z)) = 0
    rw [← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec, ← dotProduct_add,
      ← Matrix.add_mulVec, hHJ, Matrix.zero_mulVec, dotProduct_zero]
  ext i j
  have hcons := hT.bilinear_stageOut_eq B hfB
    (T.isStageSolution_linearStages hG (Pi.single i 1))
    (T.isStageSolution_linearStages hG (Pi.single j 1))
  rw [← T.linearPropagator_mulVec_eq_stageOut hG,
    ← T.linearPropagator_mulVec_eq_stageOut hG] at hcons
  change dotProduct (T.linearPropagator h H *ᵥ Pi.single i 1)
      (Matrix.J α ℝ *ᵥ (T.linearPropagator h H *ᵥ Pi.single j 1)) =
    dotProduct (Pi.single i 1) (Matrix.J α ℝ *ᵥ Pi.single j 1) at hcons
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec] at hcons
  simpa [Matrix.mulVec_single, single_dotProduct] using hcons

/-- **Symplectic-Group Preservation**: under `T.IsSymplecticTableau`,
`IsUnit (T.linearStageMatrix h H)`, and `Hᵀ * Matrix.J α ℝ + Matrix.J α ℝ * H = 0`, the linear
propagator lies in `Matrix.symplecticGroup α ℝ`. -/
theorem IsSymplecticTableau.linearPropagator_mem_symplecticGroup {s : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] {T : ButcherTableau s} (hT : T.IsSymplecticTableau)
    {h : ℝ} {H : Matrix (α ⊕ α) (α ⊕ α) ℝ}
    (hG : IsUnit (T.linearStageMatrix h H))
    (hHJ : Hᵀ * Matrix.J α ℝ + Matrix.J α ℝ * H = 0) :
    T.linearPropagator h H ∈ Matrix.symplecticGroup α ℝ :=
  _root_.SymplecticGroup.mem_iff'.mpr (hT.transpose_linearPropagator_mul_J_mul hG hHJ)

/-- Specialization to `(M + 1)`-stage Gauss–Legendre collocation: whenever the linear stage
matrix is invertible and `Hᵀ * Matrix.J α ℝ + Matrix.J α ℝ * H = 0`,
`(gaussCollocation M).linearPropagator h H ∈ Matrix.symplecticGroup α ℝ`. -/
theorem gaussCollocation_linearPropagator_mem_symplecticGroup (M : ℕ) {α : Type*}
    [Fintype α] [DecidableEq α] {h : ℝ} {H : Matrix (α ⊕ α) (α ⊕ α) ℝ}
    (hG : IsUnit ((gaussCollocation M).linearStageMatrix h H))
    (hHJ : Hᵀ * Matrix.J α ℝ + Matrix.J α ℝ * H = 0) :
    (gaussCollocation M).linearPropagator h H ∈ Matrix.symplecticGroup α ℝ :=
  (gaussCollocation_isSymplecticTableau M).linearPropagator_mem_symplecticGroup hG hHJ

section NormLtSymplectic
open scoped Matrix.Norms.L2Operator

/-- Neumann-series specialization for Gauss–Legendre collocation: whenever
`‖(gaussCollocation M).matrix‖ * |h| * ‖H‖ < 1` and `Hᵀ * Matrix.J α ℝ + Matrix.J α ℝ * H = 0`,
`(gaussCollocation M).linearPropagator h H ∈ Matrix.symplecticGroup α ℝ`. -/
theorem gaussCollocation_linearPropagator_mem_symplecticGroup_of_norm_lt (M : ℕ) {α : Type*}
    [Fintype α] [DecidableEq α] {h : ℝ} {H : Matrix (α ⊕ α) (α ⊕ α) ℝ}
    (hη : ‖(gaussCollocation M).matrix‖ * |h| * ‖H‖ < 1)
    (hHJ : Hᵀ * Matrix.J α ℝ + Matrix.J α ℝ * H = 0) :
    (gaussCollocation M).linearPropagator h H ∈ Matrix.symplecticGroup α ℝ :=
  gaussCollocation_linearPropagator_mem_symplecticGroup M
    ((gaussCollocation M).isUnit_linearStageMatrix_of_norm_lt hη) hHJ

end NormLtSymplectic

end StageRealizationAndSymplectic

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

open scoped Matrix.Norms.L2Operator

private lemma j_ham_fin_one :
    (Matrix.J (Fin 1) ℝ)ᵀ * Matrix.J (Fin 1) ℝ + Matrix.J (Fin 1) ℝ * Matrix.J (Fin 1) ℝ = 0 := by
  rw [Matrix.J_transpose, Matrix.neg_mul, neg_add_cancel]

private lemma l2_opNorm_j_fin_one : ‖Matrix.J (Fin 1) ℝ‖ = 1 := by
  have hsq : ‖Matrix.J (Fin 1) ℝ‖ * ‖Matrix.J (Fin 1) ℝ‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.J_transpose, Matrix.neg_mul, Matrix.J_squared, neg_neg, Matrix.l2_opNorm_one]
  nlinarith [norm_nonneg (Matrix.J (Fin 1) ℝ)]

private lemma j_sub_mul_add_inv (h : ℝ) :
    (1 - (h / 2) • Matrix.J (Fin 1) ℝ) *
      ((1 + h ^ 2 / 4)⁻¹ • (1 + (h / 2) • Matrix.J (Fin 1) ℝ)) = 1 ∧
    ((1 + h ^ 2 / 4)⁻¹ • (1 + (h / 2) • Matrix.J (Fin 1) ℝ)) *
      (1 - (h / 2) • Matrix.J (Fin 1) ℝ) = 1 := by
  have hden : (1 : ℝ) + h ^ 2 / 4 ≠ 0 := by positivity
  have h1 : (1 - (h / 2) • Matrix.J (Fin 1) ℝ) * (1 + (h / 2) • Matrix.J (Fin 1) ℝ) =
      (1 + h ^ 2 / 4) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
    simp only [sub_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.J_squared, smul_neg]
    ext i j; simp [smul_eq_mul]; ring
  have h2 : (1 + (h / 2) • Matrix.J (Fin 1) ℝ) * (1 - (h / 2) • Matrix.J (Fin 1) ℝ) =
      (1 + h ^ 2 / 4) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
    simp only [add_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.J_squared, smul_neg]
    ext i j; simp [smul_eq_mul]; ring
  exact ⟨by rw [Matrix.mul_smul, h1, smul_smul, inv_mul_cancel₀ hden, one_smul],
    by rw [Matrix.smul_mul, h2, smul_smul, inv_mul_cancel₀ hden, one_smul]⟩

/-- Stage matrix reduction for `gaussCollocation 0` on `H = Matrix.J (Fin 1) ℝ`. -/
theorem gaussCollocation_zero_linearStageMatrix_J (h : ℝ) :
    ((gaussCollocation 0).linearStageMatrix h (Matrix.J (Fin 1) ℝ)).submatrix
        (fun a ↦ ((0 : Fin 1), a)) (fun b ↦ ((0 : Fin 1), b)) =
      1 - (h / 2) • Matrix.J (Fin 1) ℝ := by
  ext a b
  rw [Matrix.submatrix_apply, linearStageMatrix_apply, Algebra.algebraMap_self, RingHom.id_apply,
    gaussCollocation_zero_eq_implicitMidpoint, implicitMidpointTableau_matrix_apply]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab; simp [Matrix.one_apply_eq]; ring
  · rw [Matrix.one_apply_ne (fun h0 : ((0 : Fin 1), a) = (0, b) ↦ hab (congrArg Prod.snd h0)),
      Matrix.one_apply_ne hab]; ring

/-- The stage matrix `(gaussCollocation 0).linearStageMatrix h (Matrix.J (Fin 1) ℝ)` is a unit
for every `h : ℝ`. -/
theorem gaussCollocation_zero_isUnit_linearStageMatrix_J (h : ℝ) :
    IsUnit ((gaussCollocation 0).linearStageMatrix h (Matrix.J (Fin 1) ℝ)) := by
  let e : Fin 1 × (Fin 1 ⊕ Fin 1) ≃ Fin 1 ⊕ Fin 1 :=
    ⟨Prod.snd, fun a ↦ ((0 : Fin 1), a), fun ⟨i, _⟩ ↦ by rw [Fin.eq_zero i], fun _ ↦ rfl⟩
  let A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1 - (h / 2) • Matrix.J (Fin 1) ℝ
  let B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    (1 + h ^ 2 / 4)⁻¹ • (1 + (h / 2) • Matrix.J (Fin 1) ℝ)
  obtain ⟨hAB, hBA⟩ := j_sub_mul_add_inv h
  have hG_eq : (gaussCollocation 0).linearStageMatrix h (Matrix.J (Fin 1) ℝ) =
      A.submatrix e.toFun e.toFun := by
    ext ⟨i, a⟩ ⟨j, b⟩
    have hi : i = 0 := Fin.eq_zero i; have hj : j = 0 := Fin.eq_zero j
    subst hi; subst hj
    have h0 := congrFun (congrFun (gaussCollocation_zero_linearStageMatrix_J h) a) b
    rw [Matrix.submatrix_apply] at h0
    exact h0
  rw [hG_eq]
  exact (Matrix.isUnit_submatrix_equiv e e).2 ⟨⟨A, B, hAB, hBA⟩, rfl⟩

/-- Explicit Cayley formula for `(gaussCollocation 0).linearPropagator h (Matrix.J (Fin 1) ℝ)`. -/
theorem gaussCollocation_zero_linearPropagator_J (h : ℝ) :
    (gaussCollocation 0).linearPropagator h (Matrix.J (Fin 1) ℝ) =
      (1 + h ^ 2 / 4)⁻¹ •
        ((1 - h ^ 2 / 4) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) +
          h • Matrix.J (Fin 1) ℝ) := by
  let J := Matrix.J (Fin 1) ℝ
  let G := (gaussCollocation 0).linearStageMatrix h J
  let B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := (1 + h ^ 2 / 4)⁻¹ • (1 + (h / 2) • J)
  let Ginv : Matrix (Fin 1 × (Fin 1 ⊕ Fin 1)) (Fin 1 × (Fin 1 ⊕ Fin 1)) ℝ :=
    B.submatrix Prod.snd Prod.snd
  have hGGinv : G * Ginv = 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    have hi : i = 0 := Fin.eq_zero i; have hj : j = 0 := Fin.eq_zero j
    subst hi; subst hj
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one]
    have hentry := congrFun (congrFun (j_sub_mul_add_inv h).1 a) b
    rw [Matrix.mul_apply] at hentry
    have hG_entry (c : Fin 1 ⊕ Fin 1) : G (0, a) (0, c) = (1 - (h / 2) • J) a c :=
      congrFun (congrFun (gaussCollocation_zero_linearStageMatrix_J h) a) c
    simp_rw [hG_entry, Ginv, Matrix.submatrix_apply]
    rw [hentry]
    by_cases hab : a = b
    · subst hab; simp
    · rw [Matrix.one_apply_ne hab,
        Matrix.one_apply_ne (fun h0 : ((0 : Fin 1), a) = (0, b) ↦ hab (congrArg Prod.snd h0))]
  rw [linearPropagator_def, show (gaussCollocation 0).linearStageMatrix h J = G from rfl,
    Matrix.inv_eq_right_inv hGGinv]
  have hweights : (gaussCollocation 0).weights = fun _ : Fin 1 ↦ (1 : ℝ) := by
    ext i; rw [Fin.eq_zero i, gaussCollocation_zero_eq_implicitMidpoint,
      implicitMidpointTableau_weights_apply]
  have hmid :
      ((Matrix.replicateRow (Fin 1) (fun _ : Fin 1 ↦ (1 : ℝ)) ⊗ₖ
          (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) * Ginv *
        (Matrix.replicateCol (Fin 1) (fun _ : Fin 1 ↦ (1 : ℝ)) ⊗ₖ (h • J))).submatrix
          (fun a ↦ ((0 : Fin 1), a)) (fun b ↦ ((0 : Fin 1), b)) = B * (h • J) := by
    ext a b
    rw [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one,
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Finset.sum_eq_single a]
    · simp [Ginv]
    · intro d _ hda; simp [Matrix.one_apply_ne hda.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [hweights, hmid, show B = (1 + h ^ 2 / 4)⁻¹ • (1 + (h / 2) • J) from rfl, Matrix.smul_mul,
    Matrix.mul_smul, add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.J_squared, smul_neg]
  have hden : (1 : ℝ) + h ^ 2 / 4 ≠ 0 := by positivity
  ext i j; simp [smul_eq_mul]; field_simp [hden]; ring

/-- **Concrete `M = 0` (`gaussCollocation 0`) Non-Vacuity Witness** at `h = 1` and
`H = Matrix.J (Fin 1) ℝ`: stage invertibility, explicit `3-4-5` symplectic rotation propagator
`(3/5) • 1 + (4/5) • J`, symplectic-group membership, stage condition number bound `≤ 3`, and
propagator norm bound `≤ 3`. -/
theorem gaussCollocation_zero_linearPropagator_J_witness :
    let T := gaussCollocation 0
    let H := Matrix.J (Fin 1) ℝ
    IsUnit (T.linearStageMatrix 1 H) ∧
      T.linearPropagator 1 H = (3 / 5 : ℝ) • 1 + (4 / 5 : ℝ) • H ∧
      T.linearPropagator 1 H ∈ Matrix.symplecticGroup (Fin 1) ℝ ∧
      (T.linearStageMatrix 1 H).l2CondNumber ≤ 3 ∧
      ‖T.linearPropagator 1 H‖ ≤ 3 := by
  dsimp only
  let T := gaussCollocation 0
  let H := Matrix.J (Fin 1) ℝ
  have hTmat : ‖T.matrix‖ = 1 / 2 := by
    have hm : T.matrix = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
      simp [T, gaussCollocation_zero_eq_implicitMidpoint]
    rw [hm, Matrix.l2_opNorm_smul_one, Real.norm_of_nonneg (by norm_num)]
  have hη : ‖T.matrix‖ * |(1 : ℝ)| * ‖H‖ < 1 := by
    rw [hTmat, l2_opNorm_j_fin_one, abs_one]; norm_num
  have hunit : IsUnit (T.linearStageMatrix 1 H) := T.isUnit_linearStageMatrix_of_norm_lt hη
  have hprop : T.linearPropagator 1 H = (3 / 5 : ℝ) • 1 + (4 / 5 : ℝ) • H := by
    change (gaussCollocation 0).linearPropagator 1 (Matrix.J (Fin 1) ℝ) =
      (3 / 5 : ℝ) • 1 + (4 / 5 : ℝ) • Matrix.J (Fin 1) ℝ
    rw [gaussCollocation_zero_linearPropagator_J 1, smul_add, smul_smul, smul_smul]; norm_num
  have hsymp : T.linearPropagator 1 H ∈ Matrix.symplecticGroup (Fin 1) ℝ :=
    gaussCollocation_linearPropagator_mem_symplecticGroup 0 hunit j_ham_fin_one
  have hcond : (T.linearStageMatrix 1 H).l2CondNumber ≤ 3 := by
    have hc := T.l2CondNumber_linearStageMatrix_le_of_norm_lt hη
    rw [hTmat, l2_opNorm_j_fin_one, abs_one] at hc; linarith
  have hnorm : ‖T.linearPropagator 1 H‖ ≤ 3 := by
    have hp := T.l2_opNorm_linearPropagator_le_of_norm_lt hη
    have hw : ‖WithLp.toLp 2 T.weights‖ = 1 := by
      rw [PiLp.norm_eq_of_L2]; simp [T, gaussCollocation_zero_eq_implicitMidpoint]
    rw [hw, hTmat, l2_opNorm_j_fin_one, abs_one] at hp
    norm_num at hp; exact hp
  exact ⟨hunit, hprop, hsymp, hcond, hnorm⟩

/-- Sharpness witness: Forward Euler is not a symplectic Butcher tableau (`m_{00} = -1 ≠ 0`). -/
theorem not_forwardEulerTableau_isSymplecticTableau :
    ¬ forwardEulerTableau.IsSymplecticTableau := by
  rw [isSymplecticTableau_iff_forall]
  intro h; have h00 := h 0 0; simp at h00

/-- For every `h : ℝ` and `H : Matrix α α ℝ`, `forwardEulerTableau.linearStageMatrix h H = 1`. -/
theorem forwardEulerTableau_linearStageMatrix {α : Type*} [DecidableEq α]
    (h : ℝ) (H : Matrix α α ℝ) :
    forwardEulerTableau.linearStageMatrix h H = 1 := by
  rw [linearStageMatrix_real]
  have hzero : forwardEulerTableau.matrix = 0 := by ext i j; simp
  rw [hzero, Matrix.zero_kronecker, sub_zero]

/-- For every `h : ℝ` and `H : Matrix α α ℝ`,
`forwardEulerTableau.linearPropagator h H = 1 + h • H`. -/
theorem forwardEulerTableau_linearPropagator {α : Type*} [Fintype α] [DecidableEq α]
    (h : ℝ) (H : Matrix α α ℝ) :
    forwardEulerTableau.linearPropagator h H = 1 + h • H := by
  rw [linearPropagator_def, forwardEulerTableau_linearStageMatrix, inv_one, Matrix.mul_one]
  congr 1; ext a b
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one,
    Finset.sum_eq_single a]
  · simp [Matrix.smul_apply, smul_eq_mul]
  · intro c _ hca; simp [Matrix.one_apply_ne hca.symm]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- **Sharpness Counterexample**: for every nonzero step size `h ≠ 0`, Forward Euler's linear
propagator `1 + h • Matrix.J (Fin 1) ℝ` fails symplectic preservation (`∉ symplecticGroup`). -/
theorem forwardEulerTableau_linearPropagator_not_mem_symplecticGroup {h : ℝ} (hh : h ≠ 0) :
    forwardEulerTableau.linearPropagator h (Matrix.J (Fin 1) ℝ) ∉
      Matrix.symplecticGroup (Fin 1) ℝ := by
  rw [forwardEulerTableau_linearPropagator, _root_.SymplecticGroup.mem_iff']
  intro hmem
  have hcalc : (1 + h • Matrix.J (Fin 1) ℝ)ᵀ * Matrix.J (Fin 1) ℝ *
      (1 + h • Matrix.J (Fin 1) ℝ) = (1 + h ^ 2) • Matrix.J (Fin 1) ℝ := by
    simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.J_transpose, smul_neg, ← neg_smul, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.J_squared, smul_neg]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    ring
  rw [hcalc] at hmem
  have h01 := congrFun (congrFun hmem (Sum.inl 0)) (Sum.inr 0)
  simp only [Matrix.smul_apply, Matrix.J, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply,
    Matrix.one_apply_eq, smul_eq_mul] at h01
  have hsq : h ^ 2 = 0 := by linarith
  exact hh (sq_eq_zero_iff.mp hsq)

end Witnesses

end ButcherTableau
