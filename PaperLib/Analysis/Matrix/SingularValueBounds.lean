module

public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Extreme Singular Values, Euclidean Norm Sandwiches, and Ball-Exterior Infima

For real rectangular matrices `M : Matrix κ ι ℝ` over finite index types `κ` and `ι` of
cardinalities `m = Fintype.card κ` and `n = Fintype.card ι`, this module connects the canonical
extreme singular values `PaperLib.Matrix.maxSingularValue` (`MatrixSpectral`) and
`Matrix.minSingularValue` (`RandomizedSketching`) together with `(toEuclideanLin M).singularValues`
to the sorted eigenvalues of the source Gram matrix `Mᵀ * M`
(`(Matrix.posSemidef_transpose_mul_self M).isHermitian` from
`PaperLib.Analysis.Matrix.RayleighBound`), two-sided Euclidean norm sandwiches, unit-sphere
right singular vector attainment, exact infima over open and closed Euclidean ball exteriors,
wide-matrix vanishing, full-column-rank / positive-definiteness equivalences, and explicit
low-dimensional witnesses.

## Main declarations

- **Gram eigenvalue identification and extreme-singular-value order**:
  `Matrix.minSingularValue_le_maxSingularValue`,
  `Matrix.sq_singularValues_eq_eigenvalues₀`,
  `Matrix.singularValues_eq_sqrt_eigenvalues₀`,
  `Matrix.maxSingularValue_eq_sqrt_eigenvalues₀_zero`,
  `Matrix.sqrt_eigenvalues₀_zero_transpose_mul_self_eq_l2_opNorm`,
  `Matrix.minSingularValue_eq_sqrt_eigenvalues₀_last`.
- **Two-sided Euclidean norm sandwiches and unit-sphere attainment**:
  `Matrix.norm_toEuclideanLin_sandwich_singularValues`,
  `Matrix.mul_minSingularValue_le_norm_toEuclideanLin_of_le`,
  `Matrix.exists_unit_rightSingularVector`,
  `Matrix.exists_unit_extreme_rightSingularVectors`.
- **Ball-exterior image norm sets and exact infima**:
  `Matrix.ballExteriorNormSetGt`, `Matrix.ballExteriorNormSetGe`,
  `Matrix.ballExteriorNormSetGt_def`, `Matrix.ballExteriorNormSetGe_def`,
  `Matrix.mem_ballExteriorNormSetGt`, `Matrix.mem_ballExteriorNormSetGe`,
  `Matrix.ballExteriorNormSetGt_zero`, `Matrix.ballExteriorNormSetGe_zero`,
  `Matrix.bddBelow_ballExteriorNormSetGt`, `Matrix.bddBelow_ballExteriorNormSetGe`,
  `Matrix.nonempty_ballExteriorNormSetGt`, `Matrix.nonempty_ballExteriorNormSetGe`,
  `Matrix.mul_minSingularValue_le_sInf_ballExteriorNormSetGt`,
  `Matrix.mul_minSingularValue_le_sInf_ballExteriorNormSetGe`,
  `Matrix.sInf_ballExteriorNormSetGe_eq_mul_minSingularValue`,
  `Matrix.sInf_ballExteriorNormSetGt_eq_mul_minSingularValue`,
  `Matrix.sInf_ballExteriorNormSetGt_zero_eq`, `Matrix.sInf_ballExteriorNormSetGe_zero_eq`.
- **Wide-matrix vanishing and rank/injectivity/Gram-PD characterizations**:
  `Matrix.minSingularValue_eq_zero_of_card_lt`,
  `Matrix.sInf_ballExteriorNormSetGt_eq_zero_of_card_lt`,
  `Matrix.minSingularValue_pos_tfae`,
  `Matrix.minSingularValue_eq_zero_iff_rank_lt`.
- **Concrete rectangular and sharpness witnesses**:
  `Matrix.singularValueBounds_diag_two_five_witness`,
  `Matrix.singularValueBounds_tall_three_two_witness`,
  `Matrix.singularValueBounds_wide_two_three_witness`.
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Gram Eigenvalue Identification and Extreme Singular Values -/

section GramAndOpNorm

private lemma adjoint_comp_toEuclideanLin_eq {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (M : Matrix κ ι ℝ) :
    LinearMap.adjoint (toEuclideanLin M) ∘ₗ toEuclideanLin M = (Mᵀ * M).toEuclideanLin := by
  classical
  rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
  exact (toLpLin_mul_same 2 Mᵀ M).symm

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-- For every real matrix `M`, the domain-minimum singular value `M.minSingularValue` does not
exceed the largest singular value `maxSingularValue M`. -/
theorem minSingularValue_le_maxSingularValue (M : Matrix κ ι ℝ) :
    M.minSingularValue ≤ maxSingularValue M := by
  rw [maxSingularValue_eq_l2OpNorm]
  exact M.minSingularValue_le_opNorm

/-- For every `k < Fintype.card ι`, the `k`-th squared singular value of `M.toEuclideanLin` equals
the `k`-th decreasingly sorted eigenvalue of `Mᵀ * M`. -/
theorem sq_singularValues_eq_eigenvalues₀ (M : Matrix κ ι ℝ) {k : ℕ} (hk : k < Fintype.card ι) :
    (toEuclideanLin M).singularValues k ^ 2 =
      (posSemidef_transpose_mul_self M).isHermitian.eigenvalues₀ ⟨k, hk⟩ := by
  rw [LinearMap.sq_singularValues_of_lt (toEuclideanLin M) finrank_euclideanSpace hk]
  exact congrFun (LinearMap.IsSymmetric.eigenvalues_congr (adjoint_comp_toEuclideanLin_eq M)
    (LinearMap.isSymmetric_adjoint_comp_self _)
    (isSymmetric_toEuclideanLin_iff.mpr (posSemidef_transpose_mul_self M).isHermitian)
    finrank_euclideanSpace) ⟨k, hk⟩

/-- For every `k < Fintype.card ι`, the `k`-th singular value of `M.toEuclideanLin` equals
`√((posSemidef_transpose_mul_self M).isHermitian.eigenvalues₀ ⟨k, hk⟩)`. -/
theorem singularValues_eq_sqrt_eigenvalues₀ (M : Matrix κ ι ℝ) {k : ℕ} (hk : k < Fintype.card ι) :
    (toEuclideanLin M).singularValues k =
      Real.sqrt ((posSemidef_transpose_mul_self M).isHermitian.eigenvalues₀ ⟨k, hk⟩) := by
  rw [← sq_singularValues_eq_eigenvalues₀ M hk,
    Real.sqrt_sq ((toEuclideanLin M).singularValues_nonneg k)]

section NonemptySource

variable [Nonempty ι]

/-- When `ι` is nonempty, the largest singular value `maxSingularValue M` equals
`√(λ₀(Mᵀ * M))`. -/
theorem maxSingularValue_eq_sqrt_eigenvalues₀_zero (M : Matrix κ ι ℝ) :
    maxSingularValue M =
      Real.sqrt ((posSemidef_transpose_mul_self M).isHermitian.eigenvalues₀
        ⟨0, Fintype.card_pos⟩) := by
  rw [maxSingularValue_def]
  exact singularValues_eq_sqrt_eigenvalues₀ M Fintype.card_pos

/-- When `ι` is nonempty, `√(λ₀(Mᵀ * M))` equals the Euclidean operator norm `‖M‖`. -/
theorem sqrt_eigenvalues₀_zero_transpose_mul_self_eq_l2_opNorm (M : Matrix κ ι ℝ) :
    Real.sqrt ((posSemidef_transpose_mul_self M).isHermitian.eigenvalues₀
      ⟨0, Fintype.card_pos⟩) = ‖M‖ := by
  rw [← maxSingularValue_eq_sqrt_eigenvalues₀_zero M, maxSingularValue_eq_l2OpNorm M]

/-- When `ι` is nonempty, the domain-minimum singular value `M.minSingularValue` equals
`√(λ_{n-1}(Mᵀ * M))`. -/
theorem minSingularValue_eq_sqrt_eigenvalues₀_last (M : Matrix κ ι ℝ) :
    M.minSingularValue =
      Real.sqrt ((posSemidef_transpose_mul_self M).isHermitian.eigenvalues₀
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  rw [minSingularValue_def]
  exact singularValues_eq_sqrt_eigenvalues₀ M (Nat.sub_lt Fintype.card_pos Nat.one_pos)

end NonemptySource

end GramAndOpNorm

/-! ### 2. Two-Sided Euclidean Norm Sandwiches and Unit-Sphere Attainment -/

section NormSandwich

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-- **Two-sided Euclidean norm sandwich**: for every real matrix `M` and every
`x : EuclideanSpace ℝ ι`, `M.minSingularValue * ‖x‖ ≤ ‖M.toEuclideanLin x‖ ≤
maxSingularValue M * ‖x‖`. -/
theorem norm_toEuclideanLin_sandwich_singularValues (M : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    M.minSingularValue * ‖x‖ ≤ ‖M.toEuclideanLin x‖ ∧
      ‖M.toEuclideanLin x‖ ≤ maxSingularValue M * ‖x‖ :=
  ⟨M.minSingularValue_mul_norm_le x, norm_toEuclideanLin_le_maxSingularValue M x⟩

/-- Coercive lower bound from a radius hypothesis: for any `ε : ℝ` (including negative `ε`) and any
`x : EuclideanSpace ℝ ι` with `ε ≤ ‖x‖`, `ε * M.minSingularValue ≤ ‖M.toEuclideanLin x‖`. -/
theorem mul_minSingularValue_le_norm_toEuclideanLin_of_le (M : Matrix κ ι ℝ) {ε : ℝ}
    {x : EuclideanSpace ℝ ι} (hx : ε ≤ ‖x‖) :
    ε * M.minSingularValue ≤ ‖M.toEuclideanLin x‖ :=
  calc
    ε * M.minSingularValue
      ≤ ‖x‖ * M.minSingularValue := mul_le_mul_of_nonneg_right hx M.minSingularValue_nonneg
    _ = M.minSingularValue * ‖x‖ := mul_comm _ _
    _ ≤ ‖M.toEuclideanLin x‖ := M.minSingularValue_mul_norm_le x

/-- **Unit-sphere right singular vector attainment**: for every `k < Fintype.card ι`, there exists
a unit vector `u : EuclideanSpace ℝ ι` with `‖u‖ = 1`, `(Mᵀ * M) u = σ_k(M)² u`, and
`‖M u‖ = σ_k(M)`. -/
theorem exists_unit_rightSingularVector (M : Matrix κ ι ℝ) {k : ℕ} (hk : k < Fintype.card ι) :
    ∃ u : EuclideanSpace ℝ ι,
      ‖u‖ = 1 ∧
      (Mᵀ * M).toEuclideanLin u = ((toEuclideanLin M).singularValues k ^ 2) • u ∧
      ‖M.toEuclideanLin u‖ = (toEuclideanLin M).singularValues k := by
  let T := toEuclideanLin (𝕜 := ℝ) (m := κ) (n := ι) M
  have hlt : k < Module.finrank ℝ (EuclideanSpace ℝ ι) := by
    simpa only [finrank_euclideanSpace] using hk
  let i : Fin (Module.finrank ℝ (EuclideanSpace ℝ ι)) := ⟨k, hlt⟩
  refine ⟨T.rightSingularBasis i, T.rightSingularBasis.orthonormal.1 i, ?_, ?_⟩
  · have hgram := T.adjoint_comp_self_rightSingularBasis i
    rw [LinearMap.comp_apply, ← LinearMap.comp_apply (LinearMap.adjoint T) T,
      adjoint_comp_toEuclideanLin_eq M] at hgram
    simpa only [T, i, RCLike.ofReal_real_eq_id, id_eq] using hgram
  · exact T.norm_apply_rightSingularBasis i

section NonemptySource

variable [Nonempty ι]

/-- Existence of unit vectors `uMin` and `uMax` attaining `M.minSingularValue` and
`maxSingularValue M` on the Euclidean unit sphere. -/
theorem exists_unit_extreme_rightSingularVectors (M : Matrix κ ι ℝ) :
    ∃ uMin uMax : EuclideanSpace ℝ ι,
      ‖uMin‖ = 1 ∧ ‖uMax‖ = 1 ∧
      ‖M.toEuclideanLin uMin‖ = M.minSingularValue ∧
      ‖M.toEuclideanLin uMax‖ = maxSingularValue M := by
  obtain ⟨uMin, huMin_norm, -, huMin_eval⟩ :=
    exists_unit_rightSingularVector M (Nat.sub_lt Fintype.card_pos Nat.one_pos)
  obtain ⟨uMax, huMax_norm, -, huMax_eval⟩ :=
    exists_unit_rightSingularVector M Fintype.card_pos
  exact ⟨uMin, uMax, huMin_norm, huMax_norm,
    huMin_eval.trans M.minSingularValue_def.symm,
    huMax_eval.trans (maxSingularValue_def M).symm⟩

end NonemptySource

end NormSandwich

/-! ### 3. Exact Infimum Bounds on Open and Closed Ball Exteriors -/

section ExteriorInfimum

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-- Set of norms `‖M.toEuclideanLin (x - x₀)‖` over the strict exterior `ε < ‖x - x₀‖` of the
closed Euclidean ball of radius `ε` centered at `x₀`. -/
def ballExteriorNormSetGt (M : Matrix κ ι ℝ) (x₀ : EuclideanSpace ℝ ι) (ε : ℝ) : Set ℝ :=
  {r : ℝ | ∃ x : EuclideanSpace ℝ ι, ε < ‖x - x₀‖ ∧ r = ‖M.toEuclideanLin (x - x₀)‖}

/-- Set of norms `‖M.toEuclideanLin (x - x₀)‖` over the weak exterior `ε ≤ ‖x - x₀‖` of the
open Euclidean ball of radius `ε` centered at `x₀`. -/
def ballExteriorNormSetGe (M : Matrix κ ι ℝ) (x₀ : EuclideanSpace ℝ ι) (ε : ℝ) : Set ℝ :=
  {r : ℝ | ∃ x : EuclideanSpace ℝ ι, ε ≤ ‖x - x₀‖ ∧ r = ‖M.toEuclideanLin (x - x₀)‖}

/-- Definitional expansion of `Matrix.ballExteriorNormSetGt`. -/
theorem ballExteriorNormSetGt_def (M : Matrix κ ι ℝ) (x₀ : EuclideanSpace ℝ ι) (ε : ℝ) :
    ballExteriorNormSetGt M x₀ ε =
      {r : ℝ | ∃ x : EuclideanSpace ℝ ι, ε < ‖x - x₀‖ ∧ r = ‖M.toEuclideanLin (x - x₀)‖} := by
  rfl

/-- Definitional expansion of `Matrix.ballExteriorNormSetGe`. -/
theorem ballExteriorNormSetGe_def (M : Matrix κ ι ℝ) (x₀ : EuclideanSpace ℝ ι) (ε : ℝ) :
    ballExteriorNormSetGe M x₀ ε =
      {r : ℝ | ∃ x : EuclideanSpace ℝ ι, ε ≤ ‖x - x₀‖ ∧ r = ‖M.toEuclideanLin (x - x₀)‖} := by
  rfl

@[simp, grind =]
theorem mem_ballExteriorNormSetGt {M : Matrix κ ι ℝ} {x₀ : EuclideanSpace ℝ ι} {ε r : ℝ} :
    r ∈ ballExteriorNormSetGt M x₀ ε ↔
      ∃ x : EuclideanSpace ℝ ι, ε < ‖x - x₀‖ ∧ r = ‖M.toEuclideanLin (x - x₀)‖ :=
  Iff.rfl

@[simp, grind =]
theorem mem_ballExteriorNormSetGe {M : Matrix κ ι ℝ} {x₀ : EuclideanSpace ℝ ι} {ε r : ℝ} :
    r ∈ ballExteriorNormSetGe M x₀ ε ↔
      ∃ x : EuclideanSpace ℝ ι, ε ≤ ‖x - x₀‖ ∧ r = ‖M.toEuclideanLin (x - x₀)‖ :=
  Iff.rfl

@[simp, grind =]
theorem ballExteriorNormSetGt_zero (M : Matrix κ ι ℝ) (ε : ℝ) :
    ballExteriorNormSetGt M 0 ε =
      {r : ℝ | ∃ v : EuclideanSpace ℝ ι, ε < ‖v‖ ∧ r = ‖M.toEuclideanLin v‖} := by
  simp [ballExteriorNormSetGt_def]

@[simp, grind =]
theorem ballExteriorNormSetGe_zero (M : Matrix κ ι ℝ) (ε : ℝ) :
    ballExteriorNormSetGe M 0 ε =
      {r : ℝ | ∃ v : EuclideanSpace ℝ ι, ε ≤ ‖v‖ ∧ r = ‖M.toEuclideanLin v‖} := by
  simp [ballExteriorNormSetGe_def]

/-- The strict exterior norm set is contained in the weak exterior norm set. -/
theorem ballExteriorNormSetGt_subset_ge (M : Matrix κ ι ℝ) (x₀ : EuclideanSpace ℝ ι) (ε : ℝ) :
    ballExteriorNormSetGt M x₀ ε ⊆ ballExteriorNormSetGe M x₀ ε :=
  fun _ ⟨x, hx, hr⟩ ↦ ⟨x, hx.le, hr⟩

/-- `ballExteriorNormSetGt M x₀ ε` is bounded below by `0`. -/
theorem bddBelow_ballExteriorNormSetGt (M : Matrix κ ι ℝ) (x₀ : EuclideanSpace ℝ ι) (ε : ℝ) :
    BddBelow (ballExteriorNormSetGt M x₀ ε) :=
  ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩

/-- `ballExteriorNormSetGe M x₀ ε` is bounded below by `0`. -/
theorem bddBelow_ballExteriorNormSetGe (M : Matrix κ ι ℝ) (x₀ : EuclideanSpace ℝ ι) (ε : ℝ) :
    BddBelow (ballExteriorNormSetGe M x₀ ε) :=
  ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩

section NonemptySource

variable [Nonempty ι]

/-- When `ι` is nonempty, `ballExteriorNormSetGt M x₀ ε` is nonempty for every `ε : ℝ`. -/
theorem nonempty_ballExteriorNormSetGt (M : Matrix κ ι ℝ) (x₀ : EuclideanSpace ℝ ι) (ε : ℝ) :
    (ballExteriorNormSetGt M x₀ ε).Nonempty := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ 1
  have he : ‖e‖ = 1 := by simp [e]
  refine ⟨‖M.toEuclideanLin ((|ε| + 1) • e)‖, x₀ + (|ε| + 1) • e, ?_, by simp⟩
  rw [add_sub_cancel_left, norm_smul, he, mul_one,
    Real.norm_of_nonneg (by positivity)]
  linarith [le_abs_self ε]

/-- When `ι` is nonempty, `ballExteriorNormSetGe M x₀ ε` is nonempty for every `ε : ℝ`. -/
theorem nonempty_ballExteriorNormSetGe (M : Matrix κ ι ℝ) (x₀ : EuclideanSpace ℝ ι) (ε : ℝ) :
    (ballExteriorNormSetGe M x₀ ε).Nonempty :=
  (nonempty_ballExteriorNormSetGt M x₀ ε).mono (ballExteriorNormSetGt_subset_ge M x₀ ε)

/-- For every `ε : ℝ` (including negative `ε`),
`ε * M.minSingularValue ≤ sInf (ballExteriorNormSetGe M x₀ ε)`. -/
theorem mul_minSingularValue_le_sInf_ballExteriorNormSetGe
    (M : Matrix κ ι ℝ) (x₀ : EuclideanSpace ℝ ι) (ε : ℝ) :
    ε * M.minSingularValue ≤ sInf (ballExteriorNormSetGe M x₀ ε) := by
  refine le_csInf (nonempty_ballExteriorNormSetGe M x₀ ε) ?_
  rintro r ⟨x, hx, rfl⟩
  exact mul_minSingularValue_le_norm_toEuclideanLin_of_le M hx

/-- For every `ε : ℝ` (including negative `ε`),
`ε * M.minSingularValue ≤ sInf (ballExteriorNormSetGt M x₀ ε)`. -/
theorem mul_minSingularValue_le_sInf_ballExteriorNormSetGt
    (M : Matrix κ ι ℝ) (x₀ : EuclideanSpace ℝ ι) (ε : ℝ) :
    ε * M.minSingularValue ≤ sInf (ballExteriorNormSetGt M x₀ ε) :=
  (mul_minSingularValue_le_sInf_ballExteriorNormSetGe M x₀ ε).trans
    (csInf_le_csInf (bddBelow_ballExteriorNormSetGe M x₀ ε)
      (nonempty_ballExteriorNormSetGt M x₀ ε) (ballExteriorNormSetGt_subset_ge M x₀ ε))

/-- For `0 ≤ ε`, the weak ball-exterior infimum equals `ε * M.minSingularValue`. -/
theorem sInf_ballExteriorNormSetGe_eq_mul_minSingularValue
    (M : Matrix κ ι ℝ) (x₀ : EuclideanSpace ℝ ι) {ε : ℝ} (hε : 0 ≤ ε) :
    sInf (ballExteriorNormSetGe M x₀ ε) = ε * M.minSingularValue := by
  refine le_antisymm ?_ (mul_minSingularValue_le_sInf_ballExteriorNormSetGe M x₀ ε)
  obtain ⟨u, _, hu_norm, _, hu_eval, _⟩ := exists_unit_extreme_rightSingularVectors M
  refine csInf_le (bddBelow_ballExteriorNormSetGe M x₀ ε) ⟨x₀ + ε • u, ?_, ?_⟩
  · rw [add_sub_cancel_left, norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hε]
  · rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_of_nonneg hε, hu_eval]

/-- For `0 ≤ ε`, the strict ball-exterior infimum equals `ε * M.minSingularValue`. -/
theorem sInf_ballExteriorNormSetGt_eq_mul_minSingularValue
    (M : Matrix κ ι ℝ) (x₀ : EuclideanSpace ℝ ι) {ε : ℝ} (hε : 0 ≤ ε) :
    sInf (ballExteriorNormSetGt M x₀ ε) = ε * M.minSingularValue := by
  refine le_antisymm ?_ (mul_minSingularValue_le_sInf_ballExteriorNormSetGt M x₀ ε)
  set σ := M.minSingularValue
  obtain ⟨u, _, hu_norm, _, hu_eval, _⟩ := exists_unit_extreme_rightSingularVectors M
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  rcases eq_or_lt_of_le M.minSingularValue_nonneg with hσ0 | hσpos
  · have hmem : (0 : ℝ) ∈ ballExteriorNormSetGt M x₀ ε := by
      refine ⟨x₀ + (ε + 1) • u, ?_, ?_⟩
      · rw [add_sub_cancel_left, norm_smul, hu_norm, mul_one,
          Real.norm_of_nonneg (by linarith)]
        linarith
      · rw [add_sub_cancel_left, map_smul, norm_smul, hu_eval, ← hσ0, mul_zero]
    exact (csInf_le (bddBelow_ballExteriorNormSetGt M x₀ ε) hmem).trans
      (by linarith [mul_nonneg hε M.minSingularValue_nonneg])
  · set t : ℝ := ε + δ / σ
    have ht_gt : ε < t := by linarith [div_pos hδ hσpos]
    have ht_pos : 0 < t := lt_of_le_of_lt hε ht_gt
    have hmem : ε * σ + δ ∈ ballExteriorNormSetGt M x₀ ε := by
      refine ⟨x₀ + t • u, ?_, ?_⟩
      · rwa [add_sub_cancel_left, norm_smul, hu_norm, mul_one, Real.norm_of_nonneg ht_pos.le]
      · rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_of_nonneg ht_pos.le, hu_eval]
        dsimp only [t, σ]
        field_simp [hσpos.ne']
    exact csInf_le (bddBelow_ballExteriorNormSetGt M x₀ ε) hmem

/-- Specialization of `sInf_ballExteriorNormSetGt_eq_mul_minSingularValue` to `x₀ = 0`. -/
theorem sInf_ballExteriorNormSetGt_zero_eq (M : Matrix κ ι ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    sInf {r : ℝ | ∃ v : EuclideanSpace ℝ ι, ε < ‖v‖ ∧ r = ‖M.toEuclideanLin v‖} =
      ε * M.minSingularValue := by
  simpa only [ballExteriorNormSetGt_zero] using
    sInf_ballExteriorNormSetGt_eq_mul_minSingularValue M 0 hε

/-- Specialization of `sInf_ballExteriorNormSetGe_eq_mul_minSingularValue` to `x₀ = 0`. -/
theorem sInf_ballExteriorNormSetGe_zero_eq (M : Matrix κ ι ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    sInf {r : ℝ | ∃ v : EuclideanSpace ℝ ι, ε ≤ ‖v‖ ∧ r = ‖M.toEuclideanLin v‖} =
      ε * M.minSingularValue := by
  simpa only [ballExteriorNormSetGe_zero] using
    sInf_ballExteriorNormSetGe_eq_mul_minSingularValue M 0 hε

end NonemptySource

end ExteriorInfimum

/-! ### 4. Wide-Matrix Vanishing, Full Column Rank, and Gram Positive Definiteness -/

section WideAndRank

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-- **Wide-matrix vanishing**: if `M : Matrix κ ι ℝ` has strictly fewer rows than columns
(`Fintype.card κ < Fintype.card ι`), then its domain-minimum singular value `M.minSingularValue`
vanishes. -/
theorem minSingularValue_eq_zero_of_card_lt (M : Matrix κ ι ℝ)
    (hcard : Fintype.card κ < Fintype.card ι) :
    M.minSingularValue = 0 := by
  rw [minSingularValue_def]
  exact LinearMap.singularValues_of_finrank_le_right (toEuclideanLin M)
    (by rw [finrank_euclideanSpace]; omega)

/-- For a wide matrix (`Fintype.card κ < Fintype.card ι`), the strict ball-exterior infimum
vanishes for every center `x₀` and every `ε ≥ 0`. -/
theorem sInf_ballExteriorNormSetGt_eq_zero_of_card_lt (M : Matrix κ ι ℝ)
    (hcard : Fintype.card κ < Fintype.card ι) (x₀ : EuclideanSpace ℝ ι) {ε : ℝ} (hε : 0 ≤ ε) :
    sInf (ballExteriorNormSetGt M x₀ ε) = 0 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [sInf_ballExteriorNormSetGt_eq_mul_minSingularValue M x₀ hε,
    minSingularValue_eq_zero_of_card_lt M hcard, mul_zero]

section NonemptySource

variable [Nonempty ι]

/-- **Four-way characterization of positive minimum singular value**: for `M : Matrix κ ι ℝ`
with nonempty source index type `ι`, positivity of `M.minSingularValue` is equivalent to full
column rank `M.rank = Fintype.card ι`, injectivity of `M.toEuclideanLin`, and positive
definiteness of the Gram matrix `Mᵀ * M`. -/
theorem minSingularValue_pos_tfae (M : Matrix κ ι ℝ) :
    List.TFAE [
      0 < M.minSingularValue,
      M.rank = Fintype.card ι,
      Function.Injective M.toEuclideanLin,
      (Mᵀ * M).PosDef
    ] := by
  tfae_have 1 ↔ 3 := by
    rw [M.minSingularValue_pos_iff]
    exact ⟨And.right, fun hinj ↦ ⟨‹Nonempty ι›, hinj⟩⟩
  tfae_have 2 ↔ 3 := by
    rw [M.rank_eq_card_iff_mulVec_injective]
    exact ⟨fun h x y hxy ↦ WithLp.ofLp_injective 2 (h (congrArg WithLp.ofLp hxy)),
      fun h x y hxy ↦ by
        have := h (congrArg (WithLp.toLp 2) hxy)
        exact congrArg WithLp.ofLp this⟩
  tfae_have 1 ↔ 4 := by
    constructor
    · intro hpos
      refine (posSemidef_transpose_mul_self M).posDef_of_eigenvalues₀_last_pos ?_
      rw [← sq_singularValues_eq_eigenvalues₀ M (Nat.sub_lt Fintype.card_pos Nat.one_pos),
        ← minSingularValue_def]
      exact sq_pos_of_pos hpos
    · intro hpd
      rw [minSingularValue_eq_sqrt_eigenvalues₀_last M, Real.sqrt_pos,
        ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq
          (posSemidef_transpose_mul_self M).isHermitian]
      exact hpd.eigenvalues_pos _
  tfae_finish

/-- Equivalently, `M.minSingularValue = 0` if and only if `M.rank < Fintype.card ι`. -/
theorem minSingularValue_eq_zero_iff_rank_lt (M : Matrix κ ι ℝ) :
    M.minSingularValue = 0 ↔ M.rank < Fintype.card ι := by
  have hiff := (minSingularValue_pos_tfae M).out 1 2
  have hnn : 0 ≤ M.minSingularValue := M.minSingularValue_nonneg
  have hle : M.rank ≤ Fintype.card ι := M.rank_le_card_width
  constructor
  · intro h0
    by_contra! hge
    have heq : M.rank = Fintype.card ι := le_antisymm hle hge
    have hpos := hiff.mpr heq
    linarith
  · intro hlt
    by_contra hne
    have hpos : 0 < M.minSingularValue := lt_of_le_of_ne hnn (Ne.symm hne)
    exact hlt.ne (hiff.mp hpos)

end NonemptySource

end WideAndRank

/-! ### 5. Explicit Low-Dimensional Rectangular and Indefinite-Radius Witnesses -/

section Witnesses

private lemma eigenvalues₀_diagonal_fin_two {a b : ℝ} (hab : a ≤ b) :
    (isHermitian_diagonal ![a, b]).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = b ∧
      (isHermitian_diagonal ![a, b]).eigenvalues₀
        ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = a := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr (isHermitian_diagonal ![a, b])
  let e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).reindex (Equiv.swap 0 1)
  have heig : ∀ k : Fin 2, (diagonal ![a, b]).toEuclideanLin (e k) = (![b, a] k : ℝ) • e k := by
    intro k
    ext j
    fin_cases k <;> fin_cases j <;>
      simp [e, toEuclideanLin, toLpLin_apply]
  have hanti : Antitone ![b, a] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have h := hT.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace e hanti heig
  exact ⟨congrFun h ⟨0, Fintype.card_pos⟩,
    congrFun h ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩⟩

/-- **Diagonal `2 × 2` attainment and negative-radius sharpness witness**:
`A = diagonal ![2, 5]` has `maxSingularValue A = ‖A‖ = 5`, `A.minSingularValue = 2`,
`sInf (ballExteriorNormSetGt A 0 3) = 6`, and
`sInf (ballExteriorNormSetGt A 0 (-1)) = 0 ≠ (-1) * A.minSingularValue = -2`, showing that
`0 ≤ ε` cannot be omitted in `sInf_ballExteriorNormSetGt_eq_mul_minSingularValue`. -/
theorem singularValueBounds_diag_two_five_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(2 : ℝ), 5]
    maxSingularValue A = 5 ∧
      ‖A‖ = 5 ∧
      A.minSingularValue = 2 ∧
      sInf (ballExteriorNormSetGt A 0 3) = 6 ∧
      sInf (ballExteriorNormSetGt A 0 (-1)) = 0 ∧
      (-1 : ℝ) * A.minSingularValue = -2 ∧
      sInf (ballExteriorNormSetGt A 0 (-1)) ≠ (-1 : ℝ) * A.minSingularValue := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(2 : ℝ), 5]
  have hgram : Aᵀ * A = diagonal ![(4 : ℝ), 25] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply] <;> norm_num
  have hgram_eq : ∀ k : Fin (Fintype.card (Fin 2)),
      (posSemidef_transpose_mul_self A).isHermitian.eigenvalues₀ k =
        (isHermitian_diagonal ![(4 : ℝ), 25]).eigenvalues₀ k := fun k ↦ by
    simp only [Matrix.IsHermitian.eigenvalues₀]
    exact congrFun (LinearMap.IsSymmetric.eigenvalues_congr (congrArg toEuclideanLin hgram)
      (isSymmetric_toEuclideanLin_iff.mpr (posSemidef_transpose_mul_self A).isHermitian)
      (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_diagonal ![(4 : ℝ), 25]))
      finrank_euclideanSpace) k
  obtain ⟨hlam0, hlam1⟩ := eigenvalues₀_diagonal_fin_two (show (4 : ℝ) ≤ 25 by norm_num)
  have hσ0 : maxSingularValue A = 5 := by
    rw [maxSingularValue_eq_sqrt_eigenvalues₀_zero, hgram_eq, hlam0]
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hσ1 : A.minSingularValue = 2 := by
    rw [minSingularValue_eq_sqrt_eigenvalues₀_last, hgram_eq, hlam1]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnorm : ‖A‖ = 5 := by rw [← maxSingularValue_eq_l2OpNorm, hσ0]
  have hinf3 : sInf (ballExteriorNormSetGt A 0 3) = 6 := by
    rw [sInf_ballExteriorNormSetGt_eq_mul_minSingularValue A 0 (by norm_num), hσ1]
    norm_num
  have hinf_neg : sInf (ballExteriorNormSetGt A 0 (-1)) = 0 := by
    refine le_antisymm ?_ (le_csInf (nonempty_ballExteriorNormSetGt A 0 (-1)) ?_)
    · refine csInf_le (bddBelow_ballExteriorNormSetGt A 0 (-1)) ⟨0, ?_, by simp⟩
      norm_num
    · rintro r ⟨x, -, rfl⟩
      exact norm_nonneg _
  refine ⟨hσ0, hnorm, hσ1, hinf3, hinf_neg, by rw [hσ1]; norm_num, ?_⟩
  rw [hinf_neg, hσ1]
  norm_num

/-- **Tall `3 × 2` full-column-rank witness**:
`M = of ![![1, 4], ![2, -4], ![2, 2]]` satisfies `Mᵀ * M = diagonal ![9, 36]`, `(Mᵀ * M).PosDef`,
`M.rank = 2`, `Function.Injective M.toEuclideanLin`, `maxSingularValue M = ‖M‖ = 6`,
`M.minSingularValue = 3 > 0`, and `sInf (ballExteriorNormSetGt M x₀ ε) = 3 * ε` for every `x₀`
and `0 ≤ ε`. -/
theorem singularValueBounds_tall_three_two_witness :
    let M : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 4], ![2, -4], ![2, 2]]
    Mᵀ * M = diagonal ![(9 : ℝ), 36] ∧
      (Mᵀ * M).PosDef ∧
      M.rank = 2 ∧
      Function.Injective M.toEuclideanLin ∧
      maxSingularValue M = 6 ∧
      ‖M‖ = 6 ∧
      M.minSingularValue = 3 ∧
      0 < M.minSingularValue ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin 2)) {ε : ℝ}, 0 ≤ ε →
        sInf (ballExteriorNormSetGt M x₀ ε) = 3 * ε := by
  dsimp only
  set M : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 4], ![2, -4], ![2, 2]]
  have hgram : Mᵀ * M = diagonal ![(9 : ℝ), 36] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hgram_eq : ∀ k : Fin (Fintype.card (Fin 2)),
      (posSemidef_transpose_mul_self M).isHermitian.eigenvalues₀ k =
        (isHermitian_diagonal ![(9 : ℝ), 36]).eigenvalues₀ k := fun k ↦ by
    simp only [Matrix.IsHermitian.eigenvalues₀]
    exact congrFun (LinearMap.IsSymmetric.eigenvalues_congr (congrArg toEuclideanLin hgram)
      (isSymmetric_toEuclideanLin_iff.mpr (posSemidef_transpose_mul_self M).isHermitian)
      (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_diagonal ![(9 : ℝ), 36]))
      finrank_euclideanSpace) k
  obtain ⟨hlam0, hlam1⟩ := eigenvalues₀_diagonal_fin_two (show (9 : ℝ) ≤ 36 by norm_num)
  have hσ0 : maxSingularValue M = 6 := by
    rw [maxSingularValue_eq_sqrt_eigenvalues₀_zero, hgram_eq, hlam0]
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hσ1 : M.minSingularValue = 3 := by
    rw [minSingularValue_eq_sqrt_eigenvalues₀_last, hgram_eq, hlam1]
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hσ1_pos : 0 < M.minSingularValue := by rw [hσ1]; norm_num
  have hpd : (Mᵀ * M).PosDef := (minSingularValue_pos_tfae M).out 1 4 |>.mp hσ1_pos
  have hrank : M.rank = 2 := by
    simpa using (minSingularValue_pos_tfae M).out 1 2 |>.mp hσ1_pos
  have hinj : Function.Injective M.toEuclideanLin :=
    (minSingularValue_pos_tfae M).out 1 3 |>.mp hσ1_pos
  have hnorm : ‖M‖ = 6 := by rw [← maxSingularValue_eq_l2OpNorm, hσ0]
  refine ⟨hgram, hpd, hrank, hinj, hσ0, hnorm, hσ1, hσ1_pos, fun x₀ ε hε ↦ ?_⟩
  rw [sInf_ballExteriorNormSetGt_eq_mul_minSingularValue M x₀ hε, hσ1]
  ring

/-- **Wide `2 × 3` full-row-rank witness with vanishing smallest singular value**:
`N = of ![![1, 2, 2], ![4, -4, 2]]` satisfies `N.rank = 2`, `maxSingularValue N = ‖N‖ = 6`,
`(toEuclideanLin N).singularValues 1 = 3`, `N.minSingularValue = 0`, unit null vector
`v = (2/3, 1/3, -2/3)` (`‖v‖ = 1`, `N v = 0`, hence `¬ Function.Injective N.toEuclideanLin`), and
`sInf (ballExteriorNormSetGt N x₀ ε) = 0` for every `x₀` and `0 ≤ ε`. -/
theorem singularValueBounds_wide_two_three_witness :
    let N : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![(1 : ℝ), 2, 2], ![4, -4, 2]]
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(2 / 3 : ℝ), 1 / 3, -2 / 3]
    N.rank = 2 ∧
      maxSingularValue N = 6 ∧
      ‖N‖ = 6 ∧
      (toEuclideanLin N).singularValues 1 = 3 ∧
      N.minSingularValue = 0 ∧
      ‖v‖ = 1 ∧
      N.toEuclideanLin v = 0 ∧
      ¬ Function.Injective N.toEuclideanLin ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin 3)) {ε : ℝ}, 0 ≤ ε →
        sInf (ballExteriorNormSetGt N x₀ ε) = 0 := by
  dsimp only
  set N : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![(1 : ℝ), 2, 2], ![4, -4, 2]]
  set M : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 4], ![2, -4], ![2, 2]]
  set v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(2 / 3 : ℝ), 1 / 3, -2 / 3]
  have hNM : N = Mᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hsv_eq : (toEuclideanLin N).singularValues = (toEuclideanLin M).singularValues := by
    rw [hNM, ← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.singularValues_adjoint]
  obtain ⟨-, -, hMrank, -, hM0, -, hM1, -, -⟩ := singularValueBounds_tall_three_two_witness
  have hNrank : N.rank = 2 := by rw [hNM, rank_transpose]; exact hMrank
  have hN0 : maxSingularValue N = 6 := by rw [hNM, maxSingularValue_transpose]; exact hM0
  have hN1 : (toEuclideanLin N).singularValues 1 = 3 := by
    rw [hsv_eq]
    simpa only [minSingularValue_def, Fintype.card_fin] using hM1
  have hN2 : N.minSingularValue = 0 := minSingularValue_eq_zero_of_card_lt N (by simp)
  have hnorm : ‖N‖ = 6 := by rw [← maxSingularValue_eq_l2OpNorm, hN0]
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [v, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    norm_num
  have hv_norm : ‖v‖ = 1 := by nlinarith [norm_nonneg v]
  have hNv : N.toEuclideanLin v = 0 := by
    ext i
    fin_cases i <;>
      simp [N, v, toEuclideanLin, toLpLin_apply] <;>
      norm_num
  have hnot_inj : ¬ Function.Injective N.toEuclideanLin := fun hinj ↦ by
    have hv0 : v = 0 := hinj (hNv.trans (map_zero _).symm)
    rw [hv0, norm_zero] at hv_norm
    norm_num at hv_norm
  refine ⟨hNrank, hN0, hnorm, hN1, hN2, hv_norm, hNv, hnot_inj, fun x₀ ε hε ↦ ?_⟩
  exact sInf_ballExteriorNormSetGt_eq_zero_of_card_lt N (by simp) x₀ hε

end Witnesses

end Matrix
