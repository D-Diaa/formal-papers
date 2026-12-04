module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Projection

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Well-Rounded Positive-Definite Forms and the Soulé–Voronoi Step

This module formalizes integer quadratic evaluation, minimal nonzero integer vectors, the
arithmetic minimum, and the minimal-vector real span of positive-definite `n × n` real matrices,
together with `Q`-orthogonal projections and the canonical 1-parameter determinant-preserving
Soulé–Voronoi rank-increasing scaling step (`souleScaleFlow`, `souleCriticalTime`,
`souleCriticalStep`). Iterating `souleCriticalStep` `n` times maps every positive-definite matrix
equivariantly under `SL(n, ℤ)` to a well-rounded positive-definite matrix of the same determinant.

## Main declarations

* `Algebra.ArithmeticGroups.VoronoiRetract.spineQuadVal`,
  `Algebra.ArithmeticGroups.VoronoiRetract.spineMinVectors`,
  `Algebra.ArithmeticGroups.VoronoiRetract.spineArithMin`,
  `Algebra.ArithmeticGroups.VoronoiRetract.minimalVectorSpan`,
  `Algebra.ArithmeticGroups.VoronoiRetract.IsWellRoundedForm`: integer quadratic evaluation,
  minimal integer vectors, arithmetic minimum, minimal-vector subspace, and well-roundedness.
* `Algebra.ArithmeticGroups.VoronoiRetract.nonempty_spineMinVectors_of_posDef`,
  `Algebra.ArithmeticGroups.VoronoiRetract.spineMinVectors_eq_setOf_eq_spineArithMin`,
  `Algebra.ArithmeticGroups.VoronoiRetract.isWellRoundedForm_conj_sl_iff`,
  `Algebra.ArithmeticGroups.VoronoiRetract.isWellRoundedForm_one`: existence of minimal vectors,
  agreement with `spineArithMin`, `SL(n, ℤ)`-invariance, and well-roundedness of `1`.
* `Algebra.ArithmeticGroups.VoronoiRetract.qOrthCompl`,
  `Algebra.ArithmeticGroups.VoronoiRetract.qOrthProj`,
  `Algebra.ArithmeticGroups.VoronoiRetract.souleScaleLin`,
  `Algebra.ArithmeticGroups.VoronoiRetract.souleScaleFlow`: `Q`-orthogonal complement and
  projection, unit-determinant scaling endomorphism, and determinant-preserving flow.
* `Algebra.ArithmeticGroups.VoronoiRetract.souleCriticalTime`,
  `Algebra.ArithmeticGroups.VoronoiRetract.souleCriticalStep`,
  `Algebra.ArithmeticGroups.VoronoiRetract.lt_finrank_minimalVectorSpan_souleCriticalStep`,
  `Algebra.ArithmeticGroups.VoronoiRetract.souleCriticalStep_conj_sl`,
  `Algebra.ArithmeticGroups.VoronoiRetract.isWellRoundedForm_iterate_souleCriticalStep`: critical
  time, rank increase, strict `SL(n, ℤ)`-equivariance, and `n`-step termination.
-/

@[expose] public section

open scoped BigOperators Matrix MatrixGroups

namespace Algebra.ArithmeticGroups.VoronoiRetract

/-! ### 1. Well-rounded positive-definite forms and `SL(n, ℤ)`-invariance -/

/-- Evaluation `(v_ℝ)ᵀ Q v_ℝ` of a real `n × n` matrix `Q` on an integer vector `v : Fin n → ℤ`. -/
def spineQuadVal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℤ) : ℝ :=
  dotProduct (Int.cast ∘ v) (Q.mulVec (Int.cast ∘ v))

/-- Nonzero integer vectors minimizing `spineQuadVal Q` among all nonzero vectors in `ℤ^n`. -/
def spineMinVectors {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n → ℤ) :=
  {v : Fin n → ℤ | v ≠ 0 ∧ ∀ w : Fin n → ℤ, w ≠ 0 → spineQuadVal Q v ≤ spineQuadVal Q w}

/-- The arithmetic minimum `inf_{v ∈ ℤ^n \ {0}} vᵀ Q v` of a real `n × n` matrix `Q`. -/
noncomputable def spineArithMin {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf (spineQuadVal Q '' {v : Fin n → ℤ | v ≠ 0})

/-- The `ℝ`-subspace of `ℝ^n` spanned by the real casts of minimal integer vectors of `Q`. -/
def minimalVectorSpan {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ ((fun (v : Fin n → ℤ) (i : Fin n) ↦ (v i : ℝ)) '' spineMinVectors Q)

/-- A real `n × n` matrix `Q` is **well-rounded** if `Q.PosDef` and `minimalVectorSpan Q = ⊤`. -/
def IsWellRoundedForm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Q.PosDef ∧ minimalVectorSpan Q = ⊤

theorem spineQuadVal_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℤ) :
    spineQuadVal Q v = dotProduct (Int.cast ∘ v) (Q.mulVec (Int.cast ∘ v)) :=
  rfl

theorem minimalVectorSpan_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    minimalVectorSpan Q =
      Submodule.span ℝ ((fun (v : Fin n → ℤ) (i : Fin n) ↦ (v i : ℝ)) '' spineMinVectors Q) :=
  rfl

theorem isWellRoundedForm_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    IsWellRoundedForm Q ↔ Q.PosDef ∧ minimalVectorSpan Q = ⊤ :=
  Iff.rfl

@[scoped simp]
theorem spineQuadVal_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    spineQuadVal Q 0 = 0 := by
  have hcast : (Int.cast ∘ (0 : Fin n → ℤ) : Fin n → ℝ) = 0 := funext fun _ ↦ Int.cast_zero
  simp [spineQuadVal, hcast]

@[scoped simp]
theorem spineQuadVal_neg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℤ) :
    spineQuadVal Q (-v) = spineQuadVal Q v := by
  have hcast : (Int.cast ∘ (-v) : Fin n → ℝ) = -(Int.cast ∘ v) := funext fun _ ↦ by simp
  rw [spineQuadVal, spineQuadVal, hcast, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

@[scoped simp]
theorem zero_notMem_spineMinVectors {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    (0 : Fin n → ℤ) ∉ spineMinVectors Q :=
  fun h ↦ h.1 rfl

@[scoped simp]
theorem neg_mem_spineMinVectors_iff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℤ) :
    -v ∈ spineMinVectors Q ↔ v ∈ spineMinVectors Q := by
  simp [spineMinVectors]

private lemma intCast_comp_eq_zero_iff {n : ℕ} {v : Fin n → ℤ} :
    (Int.cast ∘ v : Fin n → ℝ) = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ ?_⟩
  · simpa using congrFun h i
  · subst h
    exact funext fun _ ↦ Int.cast_zero

/-- On positive-definite `Q`, `spineQuadVal Q v > 0` for every nonzero integer vector `v`. -/
theorem spineQuadVal_pos_of_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    {v : Fin n → ℤ} (hv : v ≠ 0) :
    0 < spineQuadVal Q v := by
  simpa [spineQuadVal] using hQ.dotProduct_mulVec_pos (intCast_comp_eq_zero_iff.not.mpr hv)

theorem spineQuadVal_single_one {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    spineQuadVal Q (Pi.single i 1) = Q i i := by
  have hcast : (Int.cast ∘ Pi.single i (1 : ℤ) : Fin n → ℝ) = Pi.single i (1 : ℝ) := by
    ext j
    rcases eq_or_ne j i with rfl | hji
    · simp
    · simp [hji]
  simp [spineQuadVal, hcast]

private lemma dotProduct_mulVec_symm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hsym : Qᵀ = Q)
    (x y : Fin n → ℝ) :
    dotProduct x (Q.mulVec y) = dotProduct y (Q.mulVec x) := by
  have hv : x ᵥ* Q = Q.mulVec x := by
    nth_rw 1 [← hsym]
    exact Matrix.vecMul_transpose Q x
  rw [Matrix.dotProduct_mulVec, hv, dotProduct_comm]

/-- Spectral orthogonal diagonalization of a positive-definite real symmetric matrix. -/
theorem spectral_decomp_of_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    let U : Matrix (Fin n) (Fin n) ℝ := (hQ.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    Q = U * Matrix.diagonal hQ.1.eigenvalues * Uᵀ ∧ U * Uᵀ = 1 := by
  intro U
  have hU_star : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨?_, ?_⟩
  · have hs0 := hQ.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs0
    simpa [U, hU_star, Function.comp_def] using hs0
  · have hu : U * star U = 1 := Unitary.coe_mul_star_self hQ.1.eigenvectorUnitary
    rwa [hU_star] at hu

/-- Uniform Euclidean coercivity bound for a positive-definite real `n × n` matrix (`n ≥ 1`). -/
theorem exists_coercive_of_posDef {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) :
    ∃ c : ℝ, 0 < c ∧
      ∀ x : Fin n → ℝ, c * (∑ i : Fin n, (x i) ^ 2) ≤ dotProduct x (Q.mulVec x) := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hQ.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  obtain ⟨hspec, hU_orth⟩ := spectral_decomp_of_posDef hQ
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty hQ.1.eigenvalues
  refine ⟨c, (Finset.lt_inf'_iff _).mpr fun i _ ↦ hQ.eigenvalues_pos i, fun x ↦ ?_⟩
  let y : Fin n → ℝ := Uᵀ.mulVec x
  have hy_norm : ∑ i : Fin n, (x i) ^ 2 = ∑ i : Fin n, (y i) ^ 2 := by
    have hdot : dotProduct y y = dotProduct x x := by
      change dotProduct (Uᵀ.mulVec x) (Uᵀ.mulVec x) = dotProduct x x
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hU_orth,
        Matrix.one_mulVec]
    simpa [dotProduct, sq] using hdot.symm
  have hy_quad : dotProduct x (Q.mulVec x) = ∑ i : Fin n, hQ.1.eigenvalues i * (y i) ^ 2 := by
    conv_lhs => rw [hspec]
    have hstep : dotProduct x ((U * Matrix.diagonal hQ.1.eigenvalues * Uᵀ).mulVec x) =
        dotProduct y ((Matrix.diagonal hQ.1.eigenvalues).mulVec y) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hstep]
    simp [dotProduct, Matrix.mulVec_diagonal, mul_left_comm, sq]
  rw [hy_norm, hy_quad, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)

/-- Every Euclidean ball of integer vectors in `ℤ^n` is finite. -/
theorem finite_setOf_sum_sq_le {n : ℕ} (R : ℝ) :
    {v : Fin n → ℤ | ∑ i : Fin n, (v i : ℝ) ^ 2 ≤ R}.Finite := by
  let M : ℤ := ⌈max 0 R⌉
  refine (Set.Finite.pi fun _ : Fin n ↦ Set.finite_Icc (-M) M).subset fun v hv i _ ↦ ?_
  have hsq : |(v i : ℝ)| ≤ (v i : ℝ) ^ 2 := by
    rcases eq_or_ne (v i) 0 with hz | hz
    · simp [hz]
    · have h1R : (1 : ℝ) ≤ |(v i : ℝ)| := by exact_mod_cast Int.one_le_abs hz
      nlinarith [sq_abs (v i : ℝ)]
  have hvi_sq : (v i : ℝ) ^ 2 ≤ R :=
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j : ℝ)) (Finset.mem_univ i)).trans hv
  have habs : |(v i : ℝ)| ≤ (M : ℝ) :=
    hsq.trans (hvi_sq.trans ((le_max_right 0 R).trans (Int.le_ceil _)))
  exact abs_le.mp (by exact_mod_cast habs)

/-- Every integer sublevel set `{v : Fin n → ℤ | spineQuadVal Q v ≤ B}` of `Q.PosDef` is finite. -/
theorem finite_setOf_spineQuadVal_le {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (B : ℝ) :
    {v : Fin n → ℤ | spineQuadVal Q v ≤ B}.Finite := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Set.toFinite _
  · have _hne : NeZero n := ⟨hn.ne'⟩
    obtain ⟨c, hc_pos, hcoerc⟩ := exists_coercive_of_posDef hQ
    refine (finite_setOf_sum_sq_le (B / c)).subset fun v hv ↦ ?_
    change ∑ i : Fin n, (v i : ℝ) ^ 2 ≤ B / c
    rw [le_div_iff₀ hc_pos, mul_comm]
    exact (hcoerc (Int.cast ∘ v)).trans hv

/-- Every positive-definite real `n × n` matrix (`n ≥ 1`) possesses a minimal nonzero integer
vector. -/
theorem nonempty_spineMinVectors_of_posDef {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) :
    (spineMinVectors Q).Nonempty := by
  let e₀ : Fin n → ℤ := Pi.single 0 1
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simpa [e₀] using congrFun h0 0
  let S : Set (Fin n → ℤ) := {v : Fin n → ℤ | v ≠ 0 ∧ spineQuadVal Q v ≤ spineQuadVal Q e₀}
  have hS_fin : S.Finite :=
    (finite_setOf_spineQuadVal_le hQ (spineQuadVal Q e₀)).subset fun _ hv ↦ hv.2
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := Finset.exists_min_image hS_fin.toFinset (spineQuadVal Q)
    ((Set.Finite.toFinset_nonempty hS_fin).mpr ⟨e₀, he₀_ne, le_rfl⟩)
  have hv₀_S : v₀ ∈ S := (Set.Finite.mem_toFinset hS_fin).mp hv₀_mem
  refine ⟨v₀, hv₀_S.1, fun w hw ↦ ?_⟩
  by_cases hw_le : spineQuadVal Q w ≤ spineQuadVal Q e₀
  · exact hv₀_min w ((Set.Finite.mem_toFinset hS_fin).mpr ⟨hw, hw_le⟩)
  · push Not at hw_le
    exact hv₀_S.2.trans hw_le.le

/-- If `v ∈ spineMinVectors Q`, then `spineQuadVal Q v = spineArithMin Q`. -/
theorem spineQuadVal_eq_spineArithMin_of_mem {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {v : Fin n → ℤ} (hv : v ∈ spineMinVectors Q) :
    spineQuadVal Q v = spineArithMin Q := by
  symm
  refine IsLeast.csInf_eq ⟨⟨v, hv.1, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact hv.2 w hw

/-- For positive-definite `Q` in dimension `n ≥ 1`, `spineArithMin Q > 0`. -/
theorem spineArithMin_pos_of_posDef {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) :
    0 < spineArithMin Q := by
  obtain ⟨v, hv⟩ := nonempty_spineMinVectors_of_posDef hQ
  rw [← spineQuadVal_eq_spineArithMin_of_mem hv]
  exact spineQuadVal_pos_of_posDef hQ hv.1

/-- For positive-definite `Q` (`n ≥ 1`), `spineArithMin Q ≤ spineQuadVal Q w` for `w ≠ 0`. -/
theorem spineArithMin_le_spineQuadVal {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) {w : Fin n → ℤ} (hw : w ≠ 0) :
    spineArithMin Q ≤ spineQuadVal Q w := by
  obtain ⟨v, hv⟩ := nonempty_spineMinVectors_of_posDef hQ
  rw [← spineQuadVal_eq_spineArithMin_of_mem hv]
  exact hv.2 w hw

/-- For positive-definite `Q` (`n ≥ 1`), `spineMinVectors Q` equals the set of nonzero integer
vectors attaining `spineArithMin Q`. -/
theorem spineMinVectors_eq_setOf_eq_spineArithMin {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) :
    spineMinVectors Q = {v : Fin n → ℤ | v ≠ 0 ∧ spineQuadVal Q v = spineArithMin Q} := by
  ext v
  refine ⟨fun hv ↦ ⟨hv.1, spineQuadVal_eq_spineArithMin_of_mem hv⟩, fun ⟨hv_ne, hv_eq⟩ ↦ ?_⟩
  refine ⟨hv_ne, fun w hw ↦ ?_⟩
  rw [hv_eq]
  exact spineArithMin_le_spineQuadVal hQ hw

/-- For positive-definite `Q` (`n ≥ 1`), `minimalVectorSpan Q` has `ℝ`-dimension at least `1`. -/
theorem one_le_finrank_minimalVectorSpan_of_posDef {n : ℕ} [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    1 ≤ Module.finrank ℝ (minimalVectorSpan Q) := by
  obtain ⟨v, hv⟩ := nonempty_spineMinVectors_of_posDef hQ
  have hvR_mem : (fun i : Fin n ↦ (v i : ℝ)) ∈ minimalVectorSpan Q :=
    Submodule.subset_span ⟨v, hv, rfl⟩
  refine Submodule.one_le_finrank_iff.mpr fun hbot ↦ intCast_comp_eq_zero_iff.not.mpr hv.1 ?_
  rwa [hbot, Submodule.mem_bot] at hvR_mem

private abbrev slRealMat {n : ℕ} (γ : SL(n, ℤ)) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1

private lemma slRealMat_mulVec_intCast {n : ℕ} (γ : SL(n, ℤ)) (v : Fin n → ℤ) :
    (slRealMat γ).mulVec (Int.cast ∘ v) = Int.cast ∘ (γ.1.mulVec v) := by
  ext i
  simp [slRealMat, Matrix.mulVec, dotProduct]

private lemma sl_mulVec_inv_cancel {n : ℕ} (γ : SL(n, ℤ)) (v : Fin n → ℤ) :
    (γ⁻¹).1.mulVec (γ.1.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]

private lemma sl_mulVec_cancel_inv {n : ℕ} (γ : SL(n, ℤ)) (v : Fin n → ℤ) :
    γ.1.mulVec ((γ⁻¹).1.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]

private lemma sl_mulVec_eq_zero_iff {n : ℕ} (γ : SL(n, ℤ)) (v : Fin n → ℤ) :
    γ.1.mulVec v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.mulVec_zero]⟩
  rw [← sl_mulVec_inv_cancel γ v, h, Matrix.mulVec_zero]

/-- Conjugating `Q` by `γ ∈ SL(n, ℤ)` acts on `spineQuadVal` by `v ↦ γ.1.mulVec v`. -/
theorem spineQuadVal_conj_sl {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (γ : SL(n, ℤ))
    (v : Fin n → ℤ) :
    spineQuadVal
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1ᵀ * Q *
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1) v =
      spineQuadVal Q (γ.1.mulVec v) := by
  change dotProduct (Int.cast ∘ v) (((slRealMat γ)ᵀ * Q * slRealMat γ).mulVec (Int.cast ∘ v)) =
    dotProduct (Int.cast ∘ (γ.1.mulVec v)) (Q.mulVec (Int.cast ∘ (γ.1.mulVec v)))
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    ← Matrix.mulVec_mulVec, slRealMat_mulVec_intCast]

/-- Membership in `spineMinVectors` transforms contravariantly under `SL(n, ℤ)`-conjugation. -/
theorem mem_spineMinVectors_conj_sl_iff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (γ : SL(n, ℤ))
    (v : Fin n → ℤ) :
    v ∈ spineMinVectors
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1ᵀ * Q *
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1) ↔
      γ.1.mulVec v ∈ spineMinVectors Q := by
  constructor
  · intro hv
    refine ⟨(sl_mulVec_eq_zero_iff γ v).not.mpr hv.1, fun u hu ↦ ?_⟩
    have hle := hv.2 ((γ⁻¹).1.mulVec u) ((sl_mulVec_eq_zero_iff γ⁻¹ u).not.mpr hu)
    rwa [spineQuadVal_conj_sl, spineQuadVal_conj_sl, sl_mulVec_cancel_inv] at hle
  · intro hv
    refine ⟨(sl_mulVec_eq_zero_iff γ v).not.mp hv.1, fun w hw ↦ ?_⟩
    rw [spineQuadVal_conj_sl, spineQuadVal_conj_sl]
    exact hv.2 (γ.1.mulVec w) ((sl_mulVec_eq_zero_iff γ w).not.mpr hw)

/-- `spineArithMin` is invariant under `SL(n, ℤ)`-conjugation. -/
theorem spineArithMin_conj_sl {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (γ : SL(n, ℤ)) :
    spineArithMin
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1ᵀ * Q *
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1) =
      spineArithMin Q := by
  have himg :
      spineQuadVal
        ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1ᵀ * Q *
          (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1) '' {v : Fin n → ℤ | v ≠ 0} =
      spineQuadVal Q '' {v : Fin n → ℤ | v ≠ 0} := by
    ext r
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [spineQuadVal_conj_sl]
      exact ⟨γ.1.mulVec v, (sl_mulVec_eq_zero_iff γ v).not.mpr hv, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨(γ⁻¹).1.mulVec u, (sl_mulVec_eq_zero_iff γ⁻¹ u).not.mpr hu, ?_⟩
      rw [spineQuadVal_conj_sl, sl_mulVec_cancel_inv]
  rw [spineArithMin, spineArithMin, himg]

/-- Applying `γ_ℝ` maps `minimalVectorSpan (γ_ℝᵀ * Q * γ_ℝ)` onto `minimalVectorSpan Q`. -/
theorem minimalVectorSpan_map_sl {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (γ : SL(n, ℤ)) :
    (minimalVectorSpan
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1ᵀ * Q *
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1)).map
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).toLin'.toLinearMap =
      minimalVectorSpan Q := by
  unfold minimalVectorSpan
  rw [Submodule.map_span, ← Set.image_comp]
  congr 1
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨γ.1.mulVec v, (mem_spineMinVectors_conj_sl_iff Q γ v).mp hv,
      (slRealMat_mulVec_intCast γ v).symm⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨(γ⁻¹).1.mulVec u, ?_, ?_⟩
    · rwa [mem_spineMinVectors_conj_sl_iff, sl_mulVec_cancel_inv]
    · have hmul := slRealMat_mulVec_intCast γ ((γ⁻¹).1.mulVec u)
      rwa [sl_mulVec_cancel_inv] at hmul

/-- `Module.finrank ℝ (minimalVectorSpan Q)` is invariant under `SL(n, ℤ)`-conjugation. -/
theorem finrank_minimalVectorSpan_conj_sl {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (γ : SL(n, ℤ)) :
    Module.finrank ℝ (minimalVectorSpan
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1ᵀ * Q *
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1)) =
      Module.finrank ℝ (minimalVectorSpan Q) := by
  rw [← ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).toLin').finrank_map_eq,
    minimalVectorSpan_map_sl]

/-- Positive-definiteness is preserved under `SL(n, ℤ)`-conjugation. -/
theorem posDef_conj_sl_iff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (γ : SL(n, ℤ)) :
    ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1ᵀ * Q *
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1).PosDef ↔ Q.PosDef := by
  let g : Matrix (Fin n) (Fin n) ℝ := slRealMat γ
  have hg_unit : IsUnit g := (Matrix.isUnit_iff_isUnit_det g).mpr
    ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).2.symm ▸ isUnit_one)
  have hstar : star g = gᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  change (gᵀ * Q * g).PosDef ↔ Q.PosDef
  rw [← hstar]
  exact Matrix.IsUnit.posDef_star_left_conjugate_iff hg_unit

/-- `IsWellRoundedForm` is invariant under `SL(n, ℤ)`-conjugation. -/
theorem isWellRoundedForm_conj_sl_iff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (γ : SL(n, ℤ)) :
    IsWellRoundedForm
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1ᵀ * Q *
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1) ↔
      IsWellRoundedForm Q := by
  let e := (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).toLin'
  refine (posDef_conj_sl_iff Q γ).and
    ⟨fun htop ↦ ?_, fun htop ↦ Submodule.eq_top_iff'.mpr fun x ↦ ?_⟩
  · rw [← minimalVectorSpan_map_sl Q γ, htop, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective
  · obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp
      ((minimalVectorSpan_map_sl Q γ).symm ▸ htop.symm ▸ Submodule.mem_top : e x ∈ _)
    rwa [← e.injective hyx]

private lemma single_mem_spineMinVectors_one {n : ℕ} (i : Fin n) :
    Pi.single i (1 : ℤ) ∈ spineMinVectors (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine ⟨fun h0 ↦ by simpa using congrFun h0 i, fun w hw ↦ ?_⟩
  rw [spineQuadVal_single_one, Matrix.one_apply_eq]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  have hj1 : (1 : ℤ) ≤ (w j) ^ 2 := by nlinarith [Int.one_le_abs hj, sq_abs (w j)]
  have hjR : (1 : ℝ) ≤ (w j : ℝ) ^ 2 := by exact_mod_cast hj1
  have hsum : spineQuadVal (1 : Matrix (Fin n) (Fin n) ℝ) w = ∑ k : Fin n, (w k : ℝ) ^ 2 := by
    simp [spineQuadVal, dotProduct, sq]
  exact hsum ▸ hjR.trans (Finset.single_le_sum (fun k _ ↦ sq_nonneg (w k : ℝ)) (Finset.mem_univ j))

/-- For every `n : ℕ`, the minimal vectors of `1 : Matrix (Fin n) (Fin n) ℝ` span `ℝ^n`. -/
@[scoped simp]
theorem minimalVectorSpan_one (n : ℕ) :
    minimalVectorSpan (1 : Matrix (Fin n) (Fin n) ℝ) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
  rw [← (Pi.basisFun ℝ (Fin n)).sum_repr x]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  refine Submodule.subset_span ⟨Pi.single i 1, single_mem_spineMinVectors_one i, funext fun j ↦ ?_⟩
  rcases eq_or_ne j i with rfl | hji
  · simp
  · simp [hji]

/-- The identity matrix is well-rounded in every dimension `n : ℕ`. -/
@[scoped simp]
theorem isWellRoundedForm_one (n : ℕ) :
    IsWellRoundedForm (1 : Matrix (Fin n) (Fin n) ℝ) :=
  ⟨Matrix.PosDef.one, minimalVectorSpan_one n⟩

/-- Twice the identity matrix `(2 : ℝ) • 1` is well-rounded in every dimension `n : ℕ`. -/
theorem isWellRoundedForm_two_smul_one (n : ℕ) :
    IsWellRoundedForm ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hdiag : ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) = Matrix.diagonal fun _ ↦ (2 : ℝ) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  have hpos : ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
    rw [hdiag]
    exact Matrix.PosDef.diagonal fun _ ↦ two_pos
  have hval : ∀ v : Fin n → ℤ,
      spineQuadVal ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) v =
        2 * spineQuadVal (1 : Matrix (Fin n) (Fin n) ℝ) v := fun v ↦ by
    simp [spineQuadVal, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hmin : spineMinVectors ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      spineMinVectors (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext v
    simp [spineMinVectors, hval]
  refine ⟨hpos, ?_⟩
  rw [minimalVectorSpan_def, hmin, ← minimalVectorSpan_def, minimalVectorSpan_one]

/-- In dimension `n ≥ 1`, the identity matrix has arithmetic minimum `1`. -/
@[scoped simp]
theorem spineArithMin_one (n : ℕ) [NeZero n] :
    spineArithMin (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  have he₀ := single_mem_spineMinVectors_one (0 : Fin n)
  rw [← spineQuadVal_eq_spineArithMin_of_mem he₀, spineQuadVal_single_one, Matrix.one_apply_eq]

/-! ### 2. `Q`-orthogonal projections and the Soulé–Voronoi rank-increasing step -/

/-- The right `Q`-orthogonal complement `{y : Fin n → ℝ | ∀ x ∈ V, dotProduct x (Q.mulVec y) = 0}`
of a subspace `V ≤ ℝ^n` with respect to a matrix `Q`. -/
def qOrthCompl {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (V : Submodule ℝ (Fin n → ℝ)) : Submodule ℝ (Fin n → ℝ) where
  carrier := {y : Fin n → ℝ | ∀ x ∈ V, dotProduct x (Q.mulVec y) = 0}
  add_mem' {a b} ha hb x hx := by
    rw [Matrix.mulVec_add, dotProduct_add, ha x hx, hb x hx, add_zero]
  zero_mem' _ _ := by simp
  smul_mem' c {a} ha x hx := by
    rw [Matrix.mulVec_smul, dotProduct_smul, ha x hx, smul_eq_mul, mul_zero]

@[scoped simp]
theorem mem_qOrthCompl_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {V : Submodule ℝ (Fin n → ℝ)} {y : Fin n → ℝ} :
    y ∈ qOrthCompl Q V ↔ ∀ x ∈ V, dotProduct x (Q.mulVec y) = 0 :=
  Iff.rfl

/-- For positive-definite `Q`, every subspace `V ≤ ℝ^n` is complementary to `qOrthCompl Q V`. -/
theorem isCompl_qOrthCompl {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (V : Submodule ℝ (Fin n → ℝ)) :
    IsCompl V (qOrthCompl Q V) := by
  let dualMap : (Fin n → ℝ) →ₗ[ℝ] (V →ₗ[ℝ] ℝ) :=
    { toFun := fun y ↦
        { toFun := fun x ↦ dotProduct x.1 (Q.mulVec y)
          map_add' := fun _ _ ↦ by simp [add_dotProduct]
          map_smul' := fun _ _ ↦ by simp [smul_dotProduct] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [Matrix.mulVec_add, dotProduct_add]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [Matrix.mulVec_smul, dotProduct_smul] }
  have hker : LinearMap.ker dualMap = qOrthCompl Q V := by
    ext y
    simp [dualMap, LinearMap.ext_iff]
  have hdual_dim : Module.finrank ℝ (V →ₗ[ℝ] ℝ) = Module.finrank ℝ V := by
    let bV := Module.finBasis ℝ V
    have heq := (bV.constr ℝ : (Fin (Module.finrank ℝ V) → ℝ) ≃ₗ[ℝ] (V →ₗ[ℝ] ℝ)).finrank_eq
    rw [Module.finrank_fin_fun] at heq
    exact heq.symm
  have hdim : Module.finrank ℝ (Fin n → ℝ) ≤
      Module.finrank ℝ V + Module.finrank ℝ (qOrthCompl Q V) := by
    rw [← hker, ← LinearMap.finrank_range_add_finrank_ker dualMap]
    exact Nat.add_le_add_right (hdual_dim ▸ Submodule.finrank_le _) _
  rw [Submodule.isCompl_iff_disjoint V (qOrthCompl Q V) hdim, disjoint_iff_inf_le]
  intro y hy
  by_contra hy0
  have hpos := hQ.dotProduct_mulVec_pos hy0
  rw [star_trivial, mem_qOrthCompl_iff.mp hy.2 y hy.1] at hpos
  exact lt_irrefl 0 hpos

/-- The canonical `Q`-orthogonal linear projection onto `minimalVectorSpan Q`. -/
noncomputable def qOrthProj {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  (minimalVectorSpan Q).projection (qOrthCompl Q (minimalVectorSpan Q))
    (isCompl_qOrthCompl hQ (minimalVectorSpan Q))

theorem qOrthProj_mem {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (x : Fin n → ℝ) :
    qOrthProj Q hQ x ∈ minimalVectorSpan Q :=
  Submodule.projection_apply_mem _ x

theorem sub_qOrthProj_mem {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (x : Fin n → ℝ) :
    x - qOrthProj Q hQ x ∈ qOrthCompl Q (minimalVectorSpan Q) := by
  let hc := isCompl_qOrthCompl hQ (minimalVectorSpan Q)
  have hsum := Submodule.projection_add_projection_eq_self hc x
  have hsub : x - qOrthProj Q hQ x = (qOrthCompl Q (minimalVectorSpan Q)).projection
      (minimalVectorSpan Q) hc.symm x := (eq_sub_iff_add_eq'.mpr hsum).symm
  rw [hsub]
  exact Submodule.projection_apply_mem _ x

theorem qOrthProj_eq_self_of_mem {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    {x : Fin n → ℝ} (hx : x ∈ minimalVectorSpan Q) :
    qOrthProj Q hQ x = x :=
  Submodule.projection_apply_of_mem_left _ hx

theorem qOrthProj_unique {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    {f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)}
    (hf_mem : ∀ x, f x ∈ minimalVectorSpan Q)
    (hf_orth : ∀ x, x - f x ∈ qOrthCompl Q (minimalVectorSpan Q)) :
    f = qOrthProj Q hQ := by
  refine LinearMap.ext fun x ↦ ?_
  let d : Fin n → ℝ := f x - qOrthProj Q hQ x
  have hd_mem : d ∈ minimalVectorSpan Q := Submodule.sub_mem _ (hf_mem x) (qOrthProj_mem hQ x)
  have hd_orth : d ∈ qOrthCompl Q (minimalVectorSpan Q) := by
    have heq : d = (x - qOrthProj Q hQ x) - (x - f x) := by
      dsimp only [d]
      abel
    rw [heq]
    exact Submodule.sub_mem _ (sub_qOrthProj_mem hQ x) (hf_orth x)
  have hdisj := (isCompl_qOrthCompl hQ (minimalVectorSpan Q)).disjoint
  have hd0 : d = 0 := (Submodule.mem_bot ℝ).mp (disjoint_iff_inf_le.mp hdisj ⟨hd_mem, hd_orth⟩)
  exact sub_eq_zero.mp hd0

/-- The unit-determinant Soulé–Voronoi linear scaling endomorphism on `ℝ^n`, scaling
`V = minimalVectorSpan Q` (`k = dim V`) by `exp ((n - k) s / 2)` and `qOrthCompl Q V` by
`exp (-k s / 2)`. -/
noncomputable def souleScaleLin {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef)
    (s : ℝ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  let k : ℕ := Module.finrank ℝ (minimalVectorSpan Q)
  Real.exp (((n - k : ℕ) : ℝ) * (s / 2)) • qOrthProj Q hQ +
    Real.exp (-(k : ℝ) * (s / 2)) • (LinearMap.id - qOrthProj Q hQ)

theorem souleScaleLin_apply {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (s : ℝ) (x : Fin n → ℝ) :
    souleScaleLin Q hQ s x =
      Real.exp (((n - Module.finrank ℝ (minimalVectorSpan Q) : ℕ) : ℝ) * (s / 2)) •
        qOrthProj Q hQ x +
      Real.exp (-((Module.finrank ℝ (minimalVectorSpan Q) : ℝ)) * (s / 2)) •
        (x - qOrthProj Q hQ x) :=
  rfl

@[scoped simp]
theorem souleScaleLin_zero {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    souleScaleLin Q hQ 0 = LinearMap.id :=
  LinearMap.ext fun x ↦ by simp [souleScaleLin]

/-- `souleScaleLin Q hQ s` has determinant `1` for every `s : ℝ`. -/
theorem det_souleScaleLin {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (s : ℝ) :
    LinearMap.det (souleScaleLin Q hQ s) = 1 := by
  let V := minimalVectorSpan Q
  let W := qOrthCompl Q V
  let hc := isCompl_qOrthCompl hQ V
  let k := Module.finrank ℝ V
  let m := Module.finrank ℝ W
  have hkm : k + m = n := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hc
    rwa [Module.finrank_fin_fun] at hsum
  let a : ℝ := Real.exp (((n - k : ℕ) : ℝ) * (s / 2))
  let b : ℝ := Real.exp (-(k : ℝ) * (s / 2))
  let e : (V × W) ≃ₗ[ℝ] (Fin n → ℝ) := Submodule.prodEquivOfIsCompl V W hc
  let f : (V × W) →ₗ[ℝ] (V × W) :=
    e.symm.toLinearMap ∘ₗ souleScaleLin Q hQ s ∘ₗ e.toLinearMap
  have hdet_eq : LinearMap.det (souleScaleLin Q hQ s) = LinearMap.det f := by
    simpa [f, LinearMap.comp_assoc] using (LinearMap.det_conj (souleScaleLin Q hQ s) e.symm).symm
  have hf_apply : ∀ (v : V) (w : W), f (v, w) = (a • v, b • w) := by
    intro v w
    apply e.injective
    have he_f : e (f (v, w)) = souleScaleLin Q hQ s (v.1 + w.1) := by
      dsimp only [f]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply]
      rfl
    have hpv : qOrthProj Q hQ v.1 = v.1 := Submodule.projection_apply_of_mem_left hc v.2
    have hpw : qOrthProj Q hQ w.1 = 0 := Submodule.projection_apply_of_mem_right hc w.2
    have hlin : souleScaleLin Q hQ s (v.1 + w.1) = a • v.1 + b • w.1 := by
      simp only [souleScaleLin, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
        LinearMap.id_apply, map_add, hpv, hpw, sub_self, sub_zero, smul_zero, add_zero, zero_add]
      rfl
    rw [he_f, hlin]
    rfl
  let b₁ := Module.finBasis ℝ V
  let b₂ := Module.finBasis ℝ W
  let bp : Module.Basis (Fin k ⊕ Fin m) ℝ (V × W) := b₁.prod b₂
  have hmat : LinearMap.toMatrix bp bp f =
      Matrix.diagonal (Sum.elim (fun _ : Fin k ↦ a) (fun _ : Fin m ↦ b)) := by
    ext r c
    rcases c with c | c
    · have hfc : f (bp (Sum.inl c)) = a • bp (Sum.inl c) := by
        simpa [bp, Module.Basis.prod_apply] using hf_apply (b₁ c) 0
      rw [LinearMap.toMatrix_apply, hfc, map_smul, bp.repr_self]
      rcases eq_or_ne r (Sum.inl c) with rfl | hne
      · simp
      · simp [hne]
    · have hfc : f (bp (Sum.inr c)) = b • bp (Sum.inr c) := by
        simpa [bp, Module.Basis.prod_apply] using hf_apply 0 (b₂ c)
      rw [LinearMap.toMatrix_apply, hfc, map_smul, bp.repr_self]
      rcases eq_or_ne r (Sum.inr c) with rfl | hne
      · simp
      · simp [hne]
  rw [hdet_eq, ← LinearMap.det_toMatrix bp f, hmat, Matrix.det_diagonal, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  have hmn : m = n - k := by omega
  have hexp0 : (k : ℝ) * (((n - k : ℕ) : ℝ) * (s / 2)) + (m : ℝ) * (-(k : ℝ) * (s / 2)) = 0 := by
    rw [hmn]
    ring
  rw [hexp0, Real.exp_zero]

/-- The canonical 1-parameter determinant-preserving Soulé–Voronoi flow `souleScaleFlow Q s`,
scaling `V = minimalVectorSpan Q` (`k = dim V`) by `exp ((n - k) s)` and `qOrthCompl Q V` by
`exp (-k s)` when `Q.PosDef`, and fixing `Q` otherwise. -/
noncomputable def souleScaleFlow {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact if hQ : Q.PosDef then
    let T : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' (souleScaleLin Q hQ s)
    Tᵀ * Q * T
  else Q

theorem souleScaleFlow_of_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (s : ℝ) :
    souleScaleFlow Q s =
      (LinearMap.toMatrix' (souleScaleLin Q hQ s))ᵀ * Q *
        LinearMap.toMatrix' (souleScaleLin Q hQ s) := by
  classical
  simp only [souleScaleFlow, hQ, ↓reduceDIte]

@[scoped simp]
theorem souleScaleFlow_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    souleScaleFlow Q 0 = Q := by
  classical
  by_cases hQ : Q.PosDef
  · simp [souleScaleFlow, hQ]
  · simp [souleScaleFlow, hQ]

/-- `souleScaleFlow Q s` preserves positive-definiteness for all `s : ℝ`. -/
theorem posDef_souleScaleFlow {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (s : ℝ) :
    (souleScaleFlow Q s).PosDef := by
  let T : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' (souleScaleLin Q hQ s)
  have hT_det : T.det = 1 := (LinearMap.det_toMatrix' _).trans (det_souleScaleLin hQ s)
  have hT_unit : IsUnit T := (Matrix.isUnit_iff_isUnit_det T).mpr (hT_det.symm ▸ isUnit_one)
  have hstar : star T = Tᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [souleScaleFlow_of_posDef hQ s]
  change (Tᵀ * Q * T).PosDef
  rw [← hstar]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hT_unit).mpr hQ

/-- `souleScaleFlow Q s` preserves the determinant of any positive-definite `Q` for all `s : ℝ`. -/
theorem det_souleScaleFlow {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (s : ℝ) :
    (souleScaleFlow Q s).det = Q.det := by
  let T : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' (souleScaleLin Q hQ s)
  have hT_det : T.det = 1 := (LinearMap.det_toMatrix' _).trans (det_souleScaleLin hQ s)
  rw [souleScaleFlow_of_posDef hQ s, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hT_det,
    one_mul, mul_one]

private lemma quad_souleScaleFlow {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (s : ℝ) (x : Fin n → ℝ) :
    let k : ℕ := Module.finrank ℝ (minimalVectorSpan Q)
    let p : Fin n → ℝ := qOrthProj Q hQ x
    dotProduct x ((souleScaleFlow Q s).mulVec x) =
      Real.exp (((n - k : ℕ) : ℝ) * s) * dotProduct p (Q.mulVec p) +
        Real.exp (-(k : ℝ) * s) * dotProduct (x - p) (Q.mulVec (x - p)) := by
  intro k p
  let a : ℝ := Real.exp (((n - k : ℕ) : ℝ) * (s / 2))
  let b : ℝ := Real.exp (-(k : ℝ) * (s / 2))
  let T : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' (souleScaleLin Q hQ s)
  have hTx : T.mulVec x = a • p + b • (x - p) := by
    change LinearMap.toMatrix' (souleScaleLin Q hQ s) *ᵥ x = _
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    rfl
  have horth1 : dotProduct p (Q.mulVec (x - p)) = 0 :=
    mem_qOrthCompl_iff.mp (sub_qOrthProj_mem hQ x) p (qOrthProj_mem hQ x)
  have hsym : Qᵀ = Q := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hQ.1
  have horth2 : dotProduct (x - p) (Q.mulVec p) = 0 :=
    (dotProduct_mulVec_symm hsym _ _).trans horth1
  rw [souleScaleFlow_of_posDef hQ s]
  change dotProduct x ((Tᵀ * Q * T).mulVec x) = _
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.transpose_transpose, hTx]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, horth1, horth2, mul_zero, add_zero, zero_add]
  have ha2 : a * a = Real.exp (((n - k : ℕ) : ℝ) * s) := by
    simp only [a, ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  have hb2 : b * b = Real.exp (-(k : ℝ) * s) := by
    simp only [b, ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  rw [← mul_assoc, ha2, ← mul_assoc, hb2]

theorem qOrthProj_conj_sl {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (γ : SL(n, ℤ)) :
    let e := (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).toLin'
    qOrthProj
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1ᵀ * Q *
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1)
      ((posDef_conj_sl_iff Q γ).mpr hQ) =
      e.symm.toLinearMap ∘ₗ qOrthProj Q hQ ∘ₗ e.toLinearMap := by
  intro e
  symm
  apply qOrthProj_unique ((posDef_conj_sl_iff Q γ).mpr hQ)
  · intro x
    have hmem : qOrthProj Q hQ (e x) ∈ minimalVectorSpan Q := qOrthProj_mem hQ (e x)
    rw [← minimalVectorSpan_map_sl Q γ] at hmem
    obtain ⟨y, hy, hy_eq⟩ := Submodule.mem_map.mp hmem
    have hy' : e.symm (qOrthProj Q hQ (e x)) = y := e.symm_apply_eq.mpr hy_eq.symm
    simpa [hy'] using hy
  · intro x
    rw [mem_qOrthCompl_iff]
    intro z hz
    have hez : e z ∈ minimalVectorSpan Q := by
      rw [← minimalVectorSpan_map_sl Q γ]
      exact Submodule.mem_map_of_mem hz
    have horth := mem_qOrthCompl_iff.mp (sub_qOrthProj_mem hQ (e x)) (e z) hez
    have hex_diff : e (x - e.symm (qOrthProj Q hQ (e x))) = e x - qOrthProj Q hQ (e x) := by
      simp
    have he_mul : ∀ u : Fin n → ℝ, e u = (slRealMat γ).mulVec u := fun _ ↦ rfl
    rw [← hex_diff, he_mul z, he_mul] at horth
    simpa [slRealMat, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose] using horth

/-- `souleScaleFlow` is strictly `SL(n, ℤ)`-equivariant for every `s : ℝ`. -/
theorem souleScaleFlow_conj_sl {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (γ : SL(n, ℤ)) (s : ℝ) :
    souleScaleFlow
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1ᵀ * Q *
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1) s =
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1ᵀ * souleScaleFlow Q s *
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1 := by
  classical
  let g := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ
  by_cases hQ : Q.PosDef
  · have hQ' : (g.1ᵀ * Q * g.1).PosDef := (posDef_conj_sl_iff Q γ).mpr hQ
    let e := g.toLin'
    have hlin : souleScaleLin (g.1ᵀ * Q * g.1) hQ' s =
        e.symm.toLinearMap ∘ₗ souleScaleLin Q hQ s ∘ₗ e.toLinearMap := by
      refine LinearMap.ext fun x ↦ ?_
      have hk : Module.finrank ℝ (minimalVectorSpan (g.1ᵀ * Q * g.1)) =
          Module.finrank ℝ (minimalVectorSpan Q) := finrank_minimalVectorSpan_conj_sl Q γ
      have hp : qOrthProj (g.1ᵀ * Q * g.1) hQ' x = e.symm (qOrthProj Q hQ (e x)) :=
        LinearMap.congr_fun (qOrthProj_conj_sl hQ γ) x
      simp only [souleScaleLin, hk, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_add, map_smul,
        map_sub, LinearEquiv.coe_coe, e.symm_apply_apply, hp]
    let T : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' (souleScaleLin Q hQ s)
    let T' : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' (souleScaleLin (g.1ᵀ * Q * g.1) hQ' s)
    have hg_mul' : g.1 * (g⁻¹).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hT' : T' = (g⁻¹).1 * T * g.1 := by
      have he_mat : LinearMap.toMatrix' e.toLinearMap = g.1 := by
        simp [e, Matrix.SpecialLinearGroup.toLin'_to_linearMap]
      have he_inv : LinearMap.toMatrix' e.symm.toLinearMap = (g⁻¹).1 := by
        simp [e, Matrix.SpecialLinearGroup.toLin'_symm_to_linearMap]
      dsimp only [T', T]
      rw [hlin, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, he_inv, he_mat,
        Matrix.mul_assoc]
    rw [souleScaleFlow_of_posDef hQ' s, souleScaleFlow_of_posDef hQ s]
    change T'ᵀ * (g.1ᵀ * Q * g.1) * T' = g.1ᵀ * (Tᵀ * Q * T) * g.1
    rw [hT']
    have ht : (g⁻¹).1ᵀ * g.1ᵀ = (g.1 * (g⁻¹).1)ᵀ := (Matrix.transpose_mul _ _).symm
    calc
      ((g⁻¹).1 * T * g.1)ᵀ * (g.1ᵀ * Q * g.1) * ((g⁻¹).1 * T * g.1) =
          g.1ᵀ * Tᵀ * ((g⁻¹).1ᵀ * g.1ᵀ) * Q * (g.1 * (g⁻¹).1) * T * g.1 := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = g.1ᵀ * (Tᵀ * Q * T) * g.1 := by
        rw [ht, hg_mul', Matrix.transpose_one]
        simp [Matrix.mul_assoc]
  · have hQ' : ¬ (g.1ᵀ * Q * g.1).PosDef := (posDef_conj_sl_iff Q γ).not.mpr hQ
    have hs1 : souleScaleFlow (g.1ᵀ * Q * g.1) s = g.1ᵀ * Q * g.1 := by
      simp only [souleScaleFlow, hQ', ↓reduceDIte]
    have hs2 : souleScaleFlow Q s = Q := by
      simp only [souleScaleFlow, hQ, ↓reduceDIte]
    rw [hs1, hs2]

private noncomputable def souleProjVal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef)
    (w : Fin n → ℤ) : ℝ :=
  dotProduct (qOrthProj Q hQ (Int.cast ∘ w)) (Q.mulVec (qOrthProj Q hQ (Int.cast ∘ w)))

private noncomputable def soulePerpVal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef)
    (w : Fin n → ℤ) : ℝ :=
  dotProduct ((Int.cast ∘ w) - qOrthProj Q hQ (Int.cast ∘ w))
    (Q.mulVec ((Int.cast ∘ w) - qOrthProj Q hQ (Int.cast ∘ w)))

private lemma souleProjVal_add_perpVal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (w : Fin n → ℤ) :
    souleProjVal Q hQ w + soulePerpVal Q hQ w = spineQuadVal Q w := by
  have h0 := quad_souleScaleFlow hQ 0 (Int.cast ∘ w)
  simpa [souleProjVal, soulePerpVal, spineQuadVal] using h0.symm

private def souleCandidates {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) :
    Set (Fin n → ℤ) :=
  {w : Fin n → ℤ | (Int.cast ∘ w : Fin n → ℝ) ∉ minimalVectorSpan Q ∧
    souleProjVal Q hQ w < spineArithMin Q}

private noncomputable def souleRatio {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef)
    (w : Fin n → ℤ) : ℝ :=
  soulePerpVal Q hQ w / (spineArithMin Q - souleProjVal Q hQ w)

private lemma nonempty_souleCandidates {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (hnot : ¬ IsWellRoundedForm Q) :
    (souleCandidates Q hQ).Nonempty := by
  let V := minimalVectorSpan Q
  have hV_ne : V ≠ ⊤ := fun htop ↦ hnot ⟨hQ, htop⟩
  let k := Module.finrank ℝ V
  let SV : Set V := {x : V | ∃ w ∈ spineMinVectors Q, (Int.cast ∘ w : Fin n → ℝ) = x.1}
  have htop_V : ⊤ ≤ Submodule.span ℝ SV := by
    intro x _
    have hx_mem : x.1 ∈ V := x.2
    refine Submodule.span_induction (p := fun y hy ↦ (⟨y, hy⟩ : V) ∈ Submodule.span ℝ SV)
      ?_ ?_ ?_ ?_ hx_mem
    · rintro _ ⟨w, hw, rfl⟩
      exact Submodule.subset_span ⟨w, hw, rfl⟩
    · exact Submodule.zero_mem _
    · intro _ _ _ _ ih₁ ih₂
      exact Submodule.add_mem _ ih₁ ih₂
    · intro c _ _ ih
      exact Submodule.smul_mem _ c ih
  let Idx := (linearIndepOn_empty ℝ _root_.id).extend (Set.empty_subset SV)
  let b₀ : Module.Basis Idx ℝ V := Module.Basis.ofSpan htop_V
  have hb₀_sub : Set.range b₀ ⊆ SV := Module.Basis.ofSpan_subset htop_V
  have _hfin : Finite Idx := b₀.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 ℝ V)
  let _instFin : Fintype Idx := Fintype.ofFinite Idx
  have hcard : Fintype.card Idx = k := (Module.finrank_eq_card_basis b₀).symm
  let bV : Module.Basis (Fin k) ℝ V := b₀.reindex (Fintype.equivFinOfCardEq hcard)
  have hbV_mem : ∀ a : Fin k, ∃ w ∈ spineMinVectors Q, (Int.cast ∘ w : Fin n → ℝ) = (bV a).1 :=
    fun a ↦ hb₀_sub ⟨(Fintype.equivFinOfCardEq hcard).symm a, by simp [bV]⟩
  choose v hv_min hv_eq using hbV_mem
  have hex_j : ∃ j : Fin n, Pi.single j (1 : ℝ) ∉ V := by
    by_contra hall
    push Not at hall
    refine hV_ne (Submodule.eq_top_iff'.mpr fun x ↦ ?_)
    rw [← (Pi.basisFun ℝ (Fin n)).sum_repr x]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (by simpa [Pi.basisFun_apply] using hall j)
  obtain ⟨j, hj_not⟩ := hex_j
  let pv : V := ⟨qOrthProj Q hQ (Pi.single j 1), qOrthProj_mem hQ _⟩
  let θ : Fin k → ℝ := bV.repr pv
  have hp_sum : qOrthProj Q hQ (Pi.single j 1) = ∑ a : Fin k, θ a • (Int.cast ∘ v a) := by
    have hrepr := congrArg V.subtype (bV.sum_repr pv)
    rw [map_sum] at hrepr
    simpa [pv, θ, hv_eq] using hrepr.symm
  let box : Fin ((k + 1) ^ k + 1) → Fin k → Fin (k + 1) := fun r a ↦
    ⟨⌊((k + 1 : ℕ) : ℝ) * Int.fract ((r.1 : ℝ) * θ a)⌋₊, by
      rw [Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))]
      simpa using mul_lt_of_lt_one_right (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))
        (Int.fract_lt_one _)⟩
  have hlt_card : Fintype.card (Fin k → Fin (k + 1)) < Fintype.card (Fin ((k + 1) ^ k + 1)) := by
    simp
  obtain ⟨r₁, r₂, hr_ne, hbox_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt box hlt_card
  obtain ⟨u₁, u₂, hu_lt, hu_box⟩ :
      ∃ u₁ u₂ : Fin ((k + 1) ^ k + 1), u₁ < u₂ ∧ box u₁ = box u₂ := by
    rcases lt_or_gt_of_ne hr_ne with hlt | hgt
    · exact ⟨r₁, r₂, hlt, hbox_eq⟩
    · exact ⟨r₂, r₁, hgt, hbox_eq.symm⟩
  let r : ℕ := u₂.1 - u₁.1
  have hr_pos : 0 < r := Nat.sub_pos_of_lt hu_lt
  let z : Fin k → ℤ := fun a ↦ ⌊(u₂.1 : ℝ) * θ a⌋ - ⌊(u₁.1 : ℝ) * θ a⌋
  let ejZ : Fin n → ℤ := Pi.single j 1
  let w : Fin n → ℤ := fun i ↦ (r : ℤ) * ejZ i - ∑ a : Fin k, z a * v a i
  have hcast_w : (Int.cast ∘ w : Fin n → ℝ) =
      (r : ℝ) • Pi.single j 1 - ∑ a : Fin k, (z a : ℝ) • (Int.cast ∘ v a) := by
    ext i
    have hsingle : (ejZ i : ℝ) = (Pi.single j (1 : ℝ) : Fin n → ℝ) i := by
      rcases eq_or_ne i j with rfl | hij
      · simp [ejZ]
      · simp [ejZ, hij]
    simp [w, Finset.sum_apply, hsingle]
  refine ⟨w, ?_, ?_⟩
  · intro hw_V
    have hsum_V : (∑ a : Fin k, (z a : ℝ) • (Int.cast ∘ v a)) ∈ V :=
      Submodule.sum_mem V fun a _ ↦ Submodule.smul_mem V _ (hv_eq a ▸ (bV a).2)
    have hr_mem : (r : ℝ) • Pi.single j (1 : ℝ) ∈ V := by
      have hadd := Submodule.add_mem V hw_V hsum_V
      rwa [hcast_w, sub_add_cancel] at hadd
    have hr_ne0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
    exact hj_not ((Submodule.smul_mem_iff V hr_ne0).mp hr_mem)
  · let c : Fin k → ℝ := fun a ↦ (r : ℝ) * θ a - (z a : ℝ)
    have hc_abs : ∀ a : Fin k, |c a| ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := by
      intro a
      let N : ℝ := ((k + 1 : ℕ) : ℝ)
      have hN_pos : 0 < N := by positivity
      have hfr : c a = Int.fract ((u₂.1 : ℝ) * θ a) - Int.fract ((u₁.1 : ℝ) * θ a) := by
        have hr_cast : (r : ℝ) = (u₂.1 : ℝ) - (u₁.1 : ℝ) := Nat.cast_sub hu_lt.le
        simp only [c, z, hr_cast, Int.fract, Int.cast_sub]
        ring
      have hfl_eq :
          ⌊N * Int.fract ((u₁.1 : ℝ) * θ a)⌋₊ = ⌊N * Int.fract ((u₂.1 : ℝ) * θ a)⌋₊ :=
        congrArg Fin.val (congrFun hu_box a)
      let f₁ := Int.fract ((u₁.1 : ℝ) * θ a)
      let f₂ := Int.fract ((u₂.1 : ℝ) * θ a)
      have h1_lo := Nat.floor_le (mul_nonneg hN_pos.le (Int.fract_nonneg ((u₁.1 : ℝ) * θ a)))
      have h1_hi := Nat.lt_floor_add_one (N * f₁)
      have h2_lo := Nat.floor_le (mul_nonneg hN_pos.le (Int.fract_nonneg ((u₂.1 : ℝ) * θ a)))
      have h2_hi := Nat.lt_floor_add_one (N * f₂)
      rw [hfl_eq] at h1_lo h1_hi
      have habs_N : N * |c a| ≤ 1 := by
        rw [← abs_of_pos hN_pos, ← abs_mul, hfr, mul_sub, abs_le]
        exact ⟨by linarith, by linarith⟩
      calc
        |c a| = N⁻¹ * (N * |c a|) := by rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
        _ ≤ N⁻¹ * 1 := mul_le_mul_of_nonneg_left habs_N (inv_nonneg.mpr hN_pos.le)
        _ = N⁻¹ := mul_one _
    have hp_w : qOrthProj Q hQ (Int.cast ∘ w) = ∑ a : Fin k, c a • (Int.cast ∘ v a) := by
      have hp_va : ∀ a : Fin k, qOrthProj Q hQ (Int.cast ∘ v a) = Int.cast ∘ v a := fun a ↦
        Submodule.projection_apply_of_mem_left _ (hv_eq a ▸ (bV a).2)
      rw [hcast_w, map_sub, map_smul, hp_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_smul, hp_va a, smul_smul, ← sub_smul]
    have hcs : ∀ a b : Fin k,
        |dotProduct (Int.cast ∘ v a) (Q.mulVec (Int.cast ∘ v b))| ≤ spineArithMin Q := by
      intro a b
      let ua : Fin n → ℝ := Int.cast ∘ v a
      let ub : Fin n → ℝ := Int.cast ∘ v b
      have ha_eq : dotProduct ua (Q.mulVec ua) = spineArithMin Q :=
        spineQuadVal_eq_spineArithMin_of_mem (hv_min a)
      have hb_eq : dotProduct ub (Q.mulVec ub) = spineArithMin Q :=
        spineQuadVal_eq_spineArithMin_of_mem (hv_min b)
      have hsym : Qᵀ = Q := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact hQ.1
      have hcomm : dotProduct ub (Q.mulVec ua) = dotProduct ua (Q.mulVec ub) :=
        dotProduct_mulVec_symm hsym ub ua
      have hnonneg1 : 0 ≤ dotProduct (ua - ub) (Q.mulVec (ua - ub)) := by
        simpa using hQ.posSemidef.dotProduct_mulVec_nonneg (ua - ub)
      have hnonneg2 : 0 ≤ dotProduct (ua + ub) (Q.mulVec (ua + ub)) := by
        simpa using hQ.posSemidef.dotProduct_mulVec_nonneg (ua + ub)
      simp only [Matrix.mulVec_sub, Matrix.mulVec_add, sub_dotProduct, add_dotProduct,
        dotProduct_sub, dotProduct_add, ha_eq, hb_eq, hcomm] at hnonneg1 hnonneg2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hm_pos : 0 < spineArithMin Q := spineArithMin_pos_of_posDef hQ
    have hproj_le : souleProjVal Q hQ w ≤
        ((k : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹) ^ 2 * spineArithMin Q := by
      have hquad : souleProjVal Q hQ w =
          ∑ a : Fin k, ∑ b : Fin k,
            c a * c b * dotProduct (Int.cast ∘ v a) (Q.mulVec (Int.cast ∘ v b)) := by
        dsimp only [souleProjVal]
        rw [hp_w, Matrix.mulVec_sum, sum_dotProduct]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [dotProduct_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring
      have hterm : ∀ a b : Fin k,
          c a * c b * dotProduct (Int.cast ∘ v a) (Q.mulVec (Int.cast ∘ v b)) ≤
            ((k + 1 : ℕ) : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ)⁻¹ * spineArithMin Q := fun a b ↦ by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hc_abs a) (hc_abs b) (abs_nonneg _) (by positivity))
          (hcs a b) (abs_nonneg _) (by positivity)
      rw [hquad]
      refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hterm a b).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hlt1 : (k : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹ < 1 := by
      rw [mul_inv_lt_iff₀ (by positivity)]
      push_cast
      linarith
    exact hproj_le.trans_lt (by nlinarith [pow_lt_one₀ (by positivity) hlt1 two_ne_zero])

private lemma exists_min_souleRatio {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (hnot : ¬ IsWellRoundedForm Q) :
    ∃ w₀ ∈ souleCandidates Q hQ,
      1 < souleRatio Q hQ w₀ ∧
        ∀ w ∈ souleCandidates Q hQ, souleRatio Q hQ w₀ ≤ souleRatio Q hQ w := by
  obtain ⟨w₁, hw₁⟩ := nonempty_souleCandidates hQ hnot
  let R₁ : ℝ := souleRatio Q hQ w₁
  let S : Set (Fin n → ℤ) := {w ∈ souleCandidates Q hQ | souleRatio Q hQ w ≤ R₁}
  have hproj_nonneg : ∀ u : Fin n → ℤ, 0 ≤ souleProjVal Q hQ u := fun u ↦ by
    have h := hQ.posSemidef.dotProduct_mulVec_nonneg (qOrthProj Q hQ (Int.cast ∘ u))
    rwa [star_trivial] at h
  have hS_fin : S.Finite := by
    refine (finite_setOf_spineQuadVal_le hQ ((1 + max 0 R₁) * spineArithMin Q)).subset fun w hw ↦ ?_
    have hden_pos : 0 < spineArithMin Q - souleProjVal Q hQ w := sub_pos.mpr hw.1.2
    have h1 := (div_le_iff₀ hden_pos).mp hw.2
    have h2 : R₁ * (spineArithMin Q - souleProjVal Q hQ w) ≤ max 0 R₁ * spineArithMin Q :=
      mul_le_mul (le_max_right 0 R₁) (sub_le_self _ (hproj_nonneg w)) hden_pos.le
        (le_max_left 0 R₁)
    change spineQuadVal Q w ≤ (1 + max 0 R₁) * spineArithMin Q
    linarith [souleProjVal_add_perpVal hQ w, hw.1.2, h1.trans h2]
  obtain ⟨w₀, hw₀_tf, hw₀_min⟩ := Finset.exists_min_image hS_fin.toFinset (souleRatio Q hQ)
    ((Set.Finite.toFinset_nonempty hS_fin).mpr ⟨w₁, hw₁, le_rfl⟩)
  have hw₀_S : w₀ ∈ S := (Set.Finite.mem_toFinset hS_fin).mp hw₀_tf
  refine ⟨w₀, hw₀_S.1, ?_, fun w hw ↦ ?_⟩
  · have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hw₀_S.1.1 (by simp [h0])
    have hw₀_not_min : w₀ ∉ spineMinVectors Q := fun hmin ↦
      hw₀_S.1.1 (Submodule.subset_span ⟨w₀, hmin, rfl⟩)
    have hgt : spineArithMin Q < spineQuadVal Q w₀ := by
      by_contra hle
      push Not at hle
      have heq := le_antisymm hle (spineArithMin_le_spineQuadVal hQ hw₀_ne)
      rw [spineMinVectors_eq_setOf_eq_spineArithMin hQ] at hw₀_not_min
      exact hw₀_not_min ⟨hw₀_ne, heq⟩
    have hsum := souleProjVal_add_perpVal hQ w₀
    have hden_pos : 0 < spineArithMin Q - souleProjVal Q hQ w₀ := sub_pos.mpr hw₀_S.1.2
    rw [souleRatio, one_lt_div hden_pos]
    linarith
  · by_cases hle : souleRatio Q hQ w ≤ R₁
    · exact hw₀_min w ((Set.Finite.mem_toFinset hS_fin).mpr ⟨hw, hle⟩)
    · push Not at hle
      exact hw₀_S.2.trans hle.le

/-- The canonical first critical scaling time `s*(Q)` along `souleScaleFlow Q` at which an integer
vector outside `minimalVectorSpan Q` attains the scaled arithmetic minimum. -/
noncomputable def souleCriticalTime {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) : ℝ :=
  let p := fun w : Fin n → ℤ ↦ qOrthProj Q hQ (Int.cast ∘ w)
  let pVal := fun w : Fin n → ℤ ↦ dotProduct (p w) (Q.mulVec (p w))
  let qVal := fun w : Fin n → ℤ ↦
    dotProduct ((Int.cast ∘ w) - p w) (Q.mulVec ((Int.cast ∘ w) - p w))
  let cand : Set (Fin n → ℤ) :=
    {w | (Int.cast ∘ w : Fin n → ℝ) ∉ minimalVectorSpan Q ∧ pVal w < spineArithMin Q}
  ((n : ℝ))⁻¹ * Real.log (sInf ((fun w ↦ qVal w / (spineArithMin Q - pVal w)) '' cand))

/-- When `Q.PosDef` is not well-rounded (`n ≥ 1`), `0 < souleCriticalTime Q hQ`. -/
theorem souleCriticalTime_pos {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (hnot : ¬ IsWellRoundedForm Q) :
    0 < souleCriticalTime Q hQ := by
  obtain ⟨w₀, hw₀_cand, hw₀_gt1, hw₀_min⟩ := exists_min_souleRatio hQ hnot
  have hinf_eq : sInf (souleRatio Q hQ '' souleCandidates Q hQ) = souleRatio Q hQ w₀ := by
    refine IsLeast.csInf_eq ⟨⟨w₀, hw₀_cand, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hw₀_min w hw
  change 0 < ((n : ℝ))⁻¹ * Real.log (sInf (souleRatio Q hQ '' souleCandidates Q hQ))
  rw [hinf_eq]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  exact mul_pos (inv_pos.mpr hn_pos) (Real.log_pos hw₀_gt1)

/-- `souleCriticalTime` is invariant under `SL(n, ℤ)`-conjugation. -/
theorem souleCriticalTime_conj_sl {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (γ : SL(n, ℤ)) :
    souleCriticalTime
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1ᵀ * Q *
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1)
      ((posDef_conj_sl_iff Q γ).mpr hQ) = souleCriticalTime Q hQ := by
  let g := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ
  let hQ' : (g.1ᵀ * Q * g.1).PosDef := (posDef_conj_sl_iff Q γ).mpr hQ
  have hmin_eq : spineArithMin (g.1ᵀ * Q * g.1) = spineArithMin Q := spineArithMin_conj_sl Q γ
  have hproj_conj : ∀ w : Fin n → ℤ,
      souleProjVal (g.1ᵀ * Q * g.1) hQ' w = souleProjVal Q hQ (γ.1.mulVec w) := by
    intro w
    let e := g.toLin'
    let p' : Fin n → ℝ := qOrthProj (g.1ᵀ * Q * g.1) hQ' (Int.cast ∘ w)
    have he_cast : e (Int.cast ∘ w) = Int.cast ∘ (γ.1.mulVec w) := slRealMat_mulVec_intCast γ w
    have hp_mul : g.1.mulVec p' = qOrthProj Q hQ (Int.cast ∘ (γ.1.mulVec w)) := by
      have hp := LinearMap.congr_fun (qOrthProj_conj_sl hQ γ) (Int.cast ∘ w)
      have he_hp : e p' = qOrthProj Q hQ (Int.cast ∘ (γ.1.mulVec w)) := by
        simpa [e, g, p', he_cast] using congrArg e hp
      exact he_hp
    change dotProduct p' ((g.1ᵀ * Q * g.1).mulVec p') =
      dotProduct (qOrthProj Q hQ (Int.cast ∘ (γ.1.mulVec w)))
        (Q.mulVec (qOrthProj Q hQ (Int.cast ∘ (γ.1.mulVec w))))
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, hp_mul]
  have hperp_conj : ∀ w : Fin n → ℤ,
      soulePerpVal (g.1ᵀ * Q * g.1) hQ' w = soulePerpVal Q hQ (γ.1.mulVec w) := fun w ↦ by
    linarith [souleProjVal_add_perpVal hQ' w, souleProjVal_add_perpVal hQ (γ.1.mulVec w),
      spineQuadVal_conj_sl Q γ w, hproj_conj w]
  have hcand_iff : ∀ w : Fin n → ℤ,
      w ∈ souleCandidates (g.1ᵀ * Q * g.1) hQ' ↔ γ.1.mulVec w ∈ souleCandidates Q hQ := by
    intro w
    let e := g.toLin'
    have hmem_iff : (Int.cast ∘ w : Fin n → ℝ) ∈ minimalVectorSpan (g.1ᵀ * Q * g.1) ↔
        (Int.cast ∘ (γ.1.mulVec w) : Fin n → ℝ) ∈ minimalVectorSpan Q := by
      rw [← minimalVectorSpan_map_sl Q γ]
      constructor
      · exact fun hm ↦ ⟨Int.cast ∘ w, hm, slRealMat_mulVec_intCast γ w⟩
      · rintro ⟨y, hy, hy_eq⟩
        have hyw : y = Int.cast ∘ w :=
          e.injective (hy_eq.trans (slRealMat_mulVec_intCast γ w).symm)
        rwa [← hyw]
    change ((Int.cast ∘ w : Fin n → ℝ) ∉ minimalVectorSpan (g.1ᵀ * Q * g.1) ∧
        souleProjVal (g.1ᵀ * Q * g.1) hQ' w < spineArithMin (g.1ᵀ * Q * g.1)) ↔
      ((Int.cast ∘ (γ.1.mulVec w) : Fin n → ℝ) ∉ minimalVectorSpan Q ∧
        souleProjVal Q hQ (γ.1.mulVec w) < spineArithMin Q)
    rw [hmem_iff, hproj_conj w, hmin_eq]
  have himg : souleRatio (g.1ᵀ * Q * g.1) hQ' '' souleCandidates (g.1ᵀ * Q * g.1) hQ' =
      souleRatio Q hQ '' souleCandidates Q hQ := by
    ext r
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨γ.1.mulVec w, (hcand_iff w).mp hw, ?_⟩
      rw [souleRatio, souleRatio, hperp_conj w, hproj_conj w, hmin_eq]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨(γ⁻¹).1.mulVec u, ?_, ?_⟩
      · rw [hcand_iff, sl_mulVec_cancel_inv]
        exact hu
      · rw [souleRatio, souleRatio, hperp_conj, hproj_conj, hmin_eq, sl_mulVec_cancel_inv]
  change ((n : ℝ))⁻¹ * Real.log (sInf (souleRatio (g.1ᵀ * Q * g.1) hQ' ''
      souleCandidates (g.1ᵀ * Q * g.1) hQ')) =
    ((n : ℝ))⁻¹ * Real.log (sInf (souleRatio Q hQ '' souleCandidates Q hQ))
  rw [himg]

/-- The canonical Soulé–Voronoi rank-increasing step `souleCriticalStep Q`, fixing `Q` if `Q` is
already well-rounded (or not positive-definite) and otherwise advancing `souleScaleFlow Q` to
`souleCriticalTime Q hQ`. -/
noncomputable def souleCriticalStep {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact if hQ : Q.PosDef then
    if IsWellRoundedForm Q then Q else souleScaleFlow Q (souleCriticalTime Q hQ)
  else Q

@[scoped simp]
theorem souleCriticalStep_of_isWellRoundedForm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsWellRoundedForm Q) :
    souleCriticalStep Q = Q := by
  classical
  simp [souleCriticalStep, hQ.1, hQ]

theorem souleCriticalStep_of_not_isWellRoundedForm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (hnot : ¬ IsWellRoundedForm Q) :
    souleCriticalStep Q = souleScaleFlow Q (souleCriticalTime Q hQ) := by
  classical
  simp only [souleCriticalStep, hQ, hnot, ↓reduceDIte, ↓reduceIte]

/-- `souleCriticalStep` preserves positive-definiteness. -/
theorem posDef_souleCriticalStep {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    (souleCriticalStep Q).PosDef := by
  by_cases hwr : IsWellRoundedForm Q
  · rwa [souleCriticalStep_of_isWellRoundedForm hwr]
  · rw [souleCriticalStep_of_not_isWellRoundedForm hQ hwr]
    exact posDef_souleScaleFlow hQ _

/-- `souleCriticalStep` preserves determinant for any positive-definite `Q`. -/
theorem det_souleCriticalStep {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    (souleCriticalStep Q).det = Q.det := by
  by_cases hwr : IsWellRoundedForm Q
  · rw [souleCriticalStep_of_isWellRoundedForm hwr]
  · rw [souleCriticalStep_of_not_isWellRoundedForm hQ hwr]
    exact det_souleScaleFlow hQ _

/-- Whenever `Q` is positive-definite and not well-rounded, `souleCriticalStep Q` strictly
increases `Module.finrank ℝ (minimalVectorSpan Q)`. -/
theorem lt_finrank_minimalVectorSpan_souleCriticalStep {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (hnot : ¬ IsWellRoundedForm Q) :
    Module.finrank ℝ (minimalVectorSpan Q) <
      Module.finrank ℝ (minimalVectorSpan (souleCriticalStep Q)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    refine hnot ⟨hQ, Submodule.eq_top_iff'.mpr fun x ↦ ?_⟩
    rw [Subsingleton.elim x 0]
    exact Submodule.zero_mem _
  · have _hne : NeZero n := ⟨hn.ne'⟩
    obtain ⟨w₀, hw₀_cand, hw₀_gt1, hw₀_min⟩ := exists_min_souleRatio hQ hnot
    have hinf_eq : sInf (souleRatio Q hQ '' souleCandidates Q hQ) = souleRatio Q hQ w₀ := by
      refine IsLeast.csInf_eq ⟨⟨w₀, hw₀_cand, rfl⟩, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact hw₀_min w hw
    let s₀ : ℝ := souleCriticalTime Q hQ
    have hexp_ns : Real.exp ((n : ℝ) * s₀) = souleRatio Q hQ w₀ := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hs₀_def : s₀ = ((n : ℝ))⁻¹ * Real.log (sInf (souleRatio Q hQ '' souleCandidates Q hQ)) :=
        rfl
      rw [hs₀_def, hinf_eq, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul,
        Real.exp_log (zero_lt_one.trans hw₀_gt1)]
    let k := Module.finrank ℝ (minimalVectorSpan Q)
    have hk_le : k ≤ n := by
      have hle := Submodule.finrank_le (minimalVectorSpan Q)
      rwa [Module.finrank_fin_fun] at hle
    let Q' := souleScaleFlow Q s₀
    have hstep_eq : souleCriticalStep Q = Q' := by
      simp [souleCriticalStep, hQ, hnot, Q', s₀]
    rw [hstep_eq]
    let m' : ℝ := Real.exp (((n - k : ℕ) : ℝ) * s₀) * spineArithMin Q
    have hexp_split : Real.exp (((n - k : ℕ) : ℝ) * s₀) =
        Real.exp ((n : ℝ) * s₀) * Real.exp (-(k : ℝ) * s₀) := by
      rw [← Real.exp_add, Nat.cast_sub hk_le]
      congr 1
      ring
    have hquad_ge : ∀ u : Fin n → ℤ, u ≠ 0 → m' ≤ spineQuadVal Q' u := by
      intro u hu
      have hqu := quad_souleScaleFlow hQ s₀ (Int.cast ∘ u)
      change dotProduct (Int.cast ∘ u) (Q'.mulVec (Int.cast ∘ u)) =
        Real.exp (((n - k : ℕ) : ℝ) * s₀) * souleProjVal Q hQ u +
          Real.exp (-(k : ℝ) * s₀) * soulePerpVal Q hQ u at hqu
      change m' ≤ dotProduct (Int.cast ∘ u) (Q'.mulVec (Int.cast ∘ u))
      rw [hqu]
      have hperp_nonneg : 0 ≤ soulePerpVal Q hQ u := by
        have h := hQ.posSemidef.dotProduct_mulVec_nonneg
          ((Int.cast ∘ u) - qOrthProj Q hQ (Int.cast ∘ u))
        rwa [star_trivial] at h
      by_cases hu_V : (Int.cast ∘ u : Fin n → ℝ) ∈ minimalVectorSpan Q
      · have hp_u : qOrthProj Q hQ (Int.cast ∘ u) = Int.cast ∘ u := qOrthProj_eq_self_of_mem hQ hu_V
        have hproj_u : souleProjVal Q hQ u = spineQuadVal Q u := by
          simp [souleProjVal, hp_u, spineQuadVal]
        have hmin_u : spineArithMin Q ≤ spineQuadVal Q u := spineArithMin_le_spineQuadVal hQ hu
        have h1 : m' ≤ Real.exp (((n - k : ℕ) : ℝ) * s₀) * souleProjVal Q hQ u := by
          rw [hproj_u]
          exact mul_le_mul_of_nonneg_left hmin_u (Real.exp_pos _).le
        linarith [mul_nonneg (Real.exp_pos (-(k : ℝ) * s₀)).le hperp_nonneg]
      · by_cases hproj_lt : souleProjVal Q hQ u < spineArithMin Q
        · have hu_cand : u ∈ souleCandidates Q hQ := ⟨hu_V, hproj_lt⟩
          have hrat := hw₀_min u hu_cand
          have hden_pos : 0 < spineArithMin Q - souleProjVal Q hQ u := sub_pos.mpr hproj_lt
          rw [← hexp_ns, souleRatio, le_div_iff₀ hden_pos] at hrat
          have hmul_exp := mul_le_mul_of_nonneg_left hrat (Real.exp_pos (-(k : ℝ) * s₀)).le
          have hexp_prod : Real.exp (-(k : ℝ) * s₀) *
              (Real.exp ((n : ℝ) * s₀) * (spineArithMin Q - souleProjVal Q hQ u)) =
              Real.exp (((n - k : ℕ) : ℝ) * s₀) * (spineArithMin Q - souleProjVal Q hQ u) := by
            rw [hexp_split]
            ring
          rw [hexp_prod] at hmul_exp
          simp only [m']
          linarith
        · push Not at hproj_lt
          have h1 : m' ≤ Real.exp (((n - k : ℕ) : ℝ) * s₀) * souleProjVal Q hQ u :=
            mul_le_mul_of_nonneg_left hproj_lt (Real.exp_pos _).le
          linarith [mul_nonneg (Real.exp_pos (-(k : ℝ) * s₀)).le hperp_nonneg]
    have hmin_sub : spineMinVectors Q ⊆ spineMinVectors Q' := by
      intro v hv
      refine ⟨hv.1, fun u hu ↦ ?_⟩
      have hv_V : (Int.cast ∘ v : Fin n → ℝ) ∈ minimalVectorSpan Q :=
        Submodule.subset_span ⟨v, hv, rfl⟩
      have hp_v : qOrthProj Q hQ (Int.cast ∘ v) = Int.cast ∘ v := qOrthProj_eq_self_of_mem hQ hv_V
      have hqv := quad_souleScaleFlow hQ s₀ (Int.cast ∘ v)
      have hv_val_eq : dotProduct (Int.cast ∘ v) (Q.mulVec (Int.cast ∘ v)) = spineArithMin Q :=
        spineQuadVal_eq_spineArithMin_of_mem hv
      have hv_eq : spineQuadVal Q' v = m' := by
        dsimp only [spineQuadVal, Q', m', k]
        rw [hqv]
        simp [hp_v, hv_val_eq]
      rw [hv_eq]
      exact hquad_ge u hu
    have hw₀_min' : w₀ ∈ spineMinVectors Q' := by
      have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hw₀_cand.1 (by simp [h0])
      refine ⟨hw₀_ne, fun u hu ↦ ?_⟩
      have hqw := quad_souleScaleFlow hQ s₀ (Int.cast ∘ w₀)
      have hden_ne : (spineArithMin Q - souleProjVal Q hQ w₀) ≠ 0 :=
        (sub_pos.mpr hw₀_cand.2).ne'
      have hperp_eq : Real.exp (-(k : ℝ) * s₀) * soulePerpVal Q hQ w₀ =
          Real.exp (((n - k : ℕ) : ℝ) * s₀) * (spineArithMin Q - souleProjVal Q hQ w₀) := by
        have hrat_eq : soulePerpVal Q hQ w₀ =
            Real.exp ((n : ℝ) * s₀) * (spineArithMin Q - souleProjVal Q hQ w₀) := by
          rw [hexp_ns, souleRatio, div_mul_cancel₀ _ hden_ne]
        rw [hrat_eq, hexp_split]
        ring
      have hw₀_eq : spineQuadVal Q' w₀ = m' := by
        change dotProduct (Int.cast ∘ w₀) (Q'.mulVec (Int.cast ∘ w₀)) = m'
        rw [hqw]
        change Real.exp (((n - k : ℕ) : ℝ) * s₀) * souleProjVal Q hQ w₀ +
          Real.exp (-(k : ℝ) * s₀) * soulePerpVal Q hQ w₀ = m'
        rw [hperp_eq]
        simp only [m']
        ring
      rw [hw₀_eq]
      exact hquad_ge u hu
    have hsup_le : minimalVectorSpan Q ⊔ Submodule.span ℝ {Int.cast ∘ w₀} ≤
        minimalVectorSpan Q' :=
      sup_le (Submodule.span_mono (Set.image_mono hmin_sub))
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (Submodule.subset_span ⟨w₀, hw₀_min', rfl⟩)))
    have hsup_dim := Submodule.finrank_sup_span_singleton hw₀_cand.1
    have hle_dim := Submodule.finrank_mono hsup_le
    omega

/-- `souleCriticalStep` is strictly `SL(n, ℤ)`-equivariant. -/
theorem souleCriticalStep_conj_sl {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (γ : SL(n, ℤ)) :
    souleCriticalStep
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1ᵀ * Q *
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1) =
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1ᵀ * souleCriticalStep Q *
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1 := by
  classical
  let g := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ
  by_cases hQ : Q.PosDef
  · have hQ' : (g.1ᵀ * Q * g.1).PosDef := (posDef_conj_sl_iff Q γ).mpr hQ
    by_cases hwr : IsWellRoundedForm Q
    · rw [souleCriticalStep_of_isWellRoundedForm ((isWellRoundedForm_conj_sl_iff Q γ).mpr hwr),
        souleCriticalStep_of_isWellRoundedForm hwr]
    · rw [souleCriticalStep_of_not_isWellRoundedForm hQ'
        ((isWellRoundedForm_conj_sl_iff Q γ).not.mpr hwr),
        souleCriticalStep_of_not_isWellRoundedForm hQ hwr, souleCriticalTime_conj_sl hQ γ]
      exact souleScaleFlow_conj_sl Q γ (souleCriticalTime Q hQ)
  · have hQ' : ¬ (g.1ᵀ * Q * g.1).PosDef := (posDef_conj_sl_iff Q γ).not.mpr hQ
    have hs1 : souleCriticalStep (g.1ᵀ * Q * g.1) = g.1ᵀ * Q * g.1 := by
      simp only [souleCriticalStep, hQ', ↓reduceDIte]
    have hs2 : souleCriticalStep Q = Q := by
      simp only [souleCriticalStep, hQ, ↓reduceDIte]
    rw [hs1, hs2]

/-- Iterating `souleCriticalStep` `n` times on any positive-definite `n × n` matrix yields a
well-rounded form with the same determinant. -/
theorem isWellRoundedForm_iterate_souleCriticalStep {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) :
    IsWellRoundedForm (souleCriticalStep^[n] Q) ∧ (souleCriticalStep^[n] Q).det = Q.det := by
  have hpos_det :
      ∀ t : ℕ, (souleCriticalStep^[t] Q).PosDef ∧ (souleCriticalStep^[t] Q).det = Q.det := by
    intro t
    induction t with
    | zero => exact ⟨hQ, rfl⟩
    | succ t iht =>
      rw [Function.iterate_succ_apply']
      exact ⟨posDef_souleCriticalStep iht.1, (det_souleCriticalStep iht.1).trans iht.2⟩
  refine ⟨?_, (hpos_det n).2⟩
  by_contra hnot_n
  have hnot_le : ∀ t : ℕ, t ≤ n → ¬ IsWellRoundedForm (souleCriticalStep^[t] Q) := by
    intro t htn hwr_t
    have hfix : ∀ d : ℕ, souleCriticalStep^[t + d] Q = souleCriticalStep^[t] Q := by
      intro d
      induction d with
      | zero => rfl
      | succ d ihd =>
        rw [Nat.add_succ, Function.iterate_succ_apply', ihd,
          souleCriticalStep_of_isWellRoundedForm hwr_t]
    have hn_eq : souleCriticalStep^[n] Q = souleCriticalStep^[t] Q := by
      have h := hfix (n - t)
      rwa [Nat.add_sub_of_le htn] at h
    rw [hn_eq] at hnot_n
    exact hnot_n hwr_t
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine hnot_n ⟨hQ, Submodule.eq_top_iff'.mpr fun x ↦ ?_⟩
    rw [Subsingleton.elim x 0]
    exact Submodule.zero_mem _
  · have _hne : NeZero n := ⟨hn.ne'⟩
    have hdim_ge : ∀ t : ℕ, t ≤ n →
        t + 1 ≤ Module.finrank ℝ (minimalVectorSpan (souleCriticalStep^[t] Q)) := by
      intro t
      induction t with
      | zero =>
        intro _
        exact one_le_finrank_minimalVectorSpan_of_posDef hQ
      | succ t iht =>
        intro htn
        rw [Function.iterate_succ_apply']
        have hlt := lt_finrank_minimalVectorSpan_souleCriticalStep (hpos_det t).1
          (hnot_le t (Nat.le_of_succ_le htn))
        have hi := iht (Nat.le_of_succ_le htn)
        omega
    have htop_le : Module.finrank ℝ (minimalVectorSpan (souleCriticalStep^[n] Q)) ≤ n := by
      have hle := Submodule.finrank_le (minimalVectorSpan (souleCriticalStep^[n] Q))
      rwa [Module.finrank_fin_fun] at hle
    have hgt := hdim_ge n le_rfl
    omega

end Algebra.ArithmeticGroups.VoronoiRetract
