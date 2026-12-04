module

public import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact

/-!
# Compactness of Operator Sandwiches on Hilbert Spaces

This module develops the two-sided continuous linear sandwich operator
`ContinuousLinearMap.sandwichCLM E₁ E₂` sending `T ↦ E₁ ∘L T ∘L E₂`, finite-rank orthogonal
projection approximations of compact Hilbert-space operators from the left and from the right,
and the characterization of compactness of `sandwichCLM E₁ E₂`.

## Main declarations

* `ContinuousLinearMap.sandwichCLM`, `ContinuousLinearMap.sandwichCLM_def`,
  `ContinuousLinearMap.sandwichCLM_apply`, `ContinuousLinearMap.sandwichCLM_apply_apply`,
  `ContinuousLinearMap.sandwichCLM_zero_left`, `ContinuousLinearMap.sandwichCLM_zero_right`,
  `ContinuousLinearMap.sandwichCLM_id`, `ContinuousLinearMap.sandwichCLM_add_left`,
  `ContinuousLinearMap.sandwichCLM_add_right`, `ContinuousLinearMap.sandwichCLM_sub_left`,
  `ContinuousLinearMap.sandwichCLM_sub_right`, `ContinuousLinearMap.sandwichCLM_neg_left`,
  `ContinuousLinearMap.sandwichCLM_neg_right`, `ContinuousLinearMap.sandwichCLM_smul_left`,
  `ContinuousLinearMap.sandwichCLM_smul_right`, `ContinuousLinearMap.sandwichCLM_comp_sandwichCLM`,
  `ContinuousLinearMap.norm_sandwichCLM_le`, `ContinuousLinearMap.norm_sandwichCLM_eq`: bounded
  two-sided composition operator `T ↦ E₁ ∘L T ∘L E₂`, algebraic identities, and its exact
  operator norm `‖E₁‖ * ‖E₂‖`.
* `IsCompactOperator.exists_finiteDimensional_starProjection_norm_sub_le`,
  `IsCompactOperator.exists_finiteDimensional_comp_starProjection_norm_sub_le`: norm
  approximation of compact operators into or out of Hilbert spaces by finite-rank orthogonal
  projections.
* `IsCompactOperator.sandwichCLM`: if `E₁` and `E₂` are compact operators, then `sandwichCLM E₁ E₂`
  is a compact operator on `H₂ →L[𝕜] H₃`.
* `ContinuousLinearMap.isCompactOperator_sandwichCLM_iff`,
  `ContinuousLinearMap.isCompactOperator_sandwichCLM_iff_of_ne_zero`,
  `ContinuousLinearMap.isCompactOperator_sandwichCLM_self_iff`,
  `ContinuousLinearMap.isCompactOperator_sandwichCLM_adjoint_iff`: necessary and sufficient
  compactness criteria for sandwich operators via rank-one testing.
* `ContinuousLinearMap.not_finiteDimensional_l2_nat`,
  `ContinuousLinearMap.invSuccDiagLp_ne_zero`,
  `ContinuousLinearMap.isCompactOperator_invSuccDiagLp`,
  `ContinuousLinearMap.isCompactOperator_sandwichCLM_invSuccDiagLp`,
  `ContinuousLinearMap.sandwichCLM_invSuccDiagLp_ne_zero`,
  `ContinuousLinearMap.not_isCompactOperator_sandwichCLM_id_invSuccDiagLp`,
  `ContinuousLinearMap.not_isCompactOperator_sandwichCLM_invSuccDiagLp_id`,
  `ContinuousLinearMap.not_isCompactOperator_sandwichCLM_id_id`,
  `ContinuousLinearMap.isCompactOperator_sandwichCLM_zero_id`: infinite-dimensional examples and
  counterexamples on `lp (fun _ : ℕ ↦ 𝕜) 2` using `ContinuousLinearMap.invSuccDiagLp`.
-/

public section

noncomputable section

open Filter Metric Topology
open scoped ENNReal InnerProduct InnerProductSpace NNReal

namespace ContinuousLinearMap

/-! ### Bounded two-sided sandwich operators -/

section SandwichCLM

variable {𝕜 H₁ H₂ H₃ H₄ : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
  [SeminormedAddCommGroup H₂] [NormedSpace 𝕜 H₂]
  [SeminormedAddCommGroup H₃] [NormedSpace 𝕜 H₃]
  [SeminormedAddCommGroup H₄] [NormedSpace 𝕜 H₄]

/-- The bounded two-sided composition (sandwich) operator `T ↦ E₁ ∘L T ∘L E₂` from
`H₂ →L[𝕜] H₃` to `H₁ →L[𝕜] H₄`. -/
@[expose] def sandwichCLM (E₁ : H₃ →L[𝕜] H₄) (E₂ : H₁ →L[𝕜] H₂) :
    (H₂ →L[𝕜] H₃) →L[𝕜] (H₁ →L[𝕜] H₄) :=
  (compL 𝕜 H₁ H₃ H₄ E₁).comp ((compL 𝕜 H₁ H₂ H₃).flip E₂)

/-- Definitional unfolding of `ContinuousLinearMap.sandwichCLM`. -/
theorem sandwichCLM_def (E₁ : H₃ →L[𝕜] H₄) (E₂ : H₁ →L[𝕜] H₂) :
    sandwichCLM E₁ E₂ = (compL 𝕜 H₁ H₃ H₄ E₁).comp ((compL 𝕜 H₁ H₂ H₃).flip E₂) :=
  rfl

/-- Applying `sandwichCLM E₁ E₂` to `T` yields `E₁ ∘L T ∘L E₂`. -/
@[simp, grind =]
theorem sandwichCLM_apply (E₁ : H₃ →L[𝕜] H₄) (E₂ : H₁ →L[𝕜] H₂) (T : H₂ →L[𝕜] H₃) :
    sandwichCLM E₁ E₂ T = E₁ ∘L T ∘L E₂ :=
  rfl

/-- Pointwise evaluation of `sandwichCLM E₁ E₂ T`. -/
theorem sandwichCLM_apply_apply (E₁ : H₃ →L[𝕜] H₄) (E₂ : H₁ →L[𝕜] H₂)
    (T : H₂ →L[𝕜] H₃) (x : H₁) :
    sandwichCLM E₁ E₂ T x = E₁ (T (E₂ x)) :=
  rfl

/-- Sandwiching with `0` on the left is the zero operator. -/
@[simp, grind =]
theorem sandwichCLM_zero_left (E₂ : H₁ →L[𝕜] H₂) :
    sandwichCLM (0 : H₃ →L[𝕜] H₄) E₂ = 0 := by
  ext T x; simp

/-- Sandwiching with `0` on the right is the zero operator. -/
@[simp, grind =]
theorem sandwichCLM_zero_right (E₁ : H₃ →L[𝕜] H₄) :
    sandwichCLM E₁ (0 : H₁ →L[𝕜] H₂) = 0 := by
  ext T x; simp

/-- Sandwiching with identity operators on both sides is the identity operator. -/
@[simp, grind =]
theorem sandwichCLM_id :
    sandwichCLM (ContinuousLinearMap.id 𝕜 H₃) (ContinuousLinearMap.id 𝕜 H₂) =
      ContinuousLinearMap.id 𝕜 (H₂ →L[𝕜] H₃) := by
  ext T x; simp

/-- Left additivity of `sandwichCLM`. -/
theorem sandwichCLM_add_left (E₁ E₁' : H₃ →L[𝕜] H₄) (E₂ : H₁ →L[𝕜] H₂) :
    sandwichCLM (E₁ + E₁') E₂ = sandwichCLM E₁ E₂ + sandwichCLM E₁' E₂ := by
  ext T x; simp

/-- Right additivity of `sandwichCLM`. -/
theorem sandwichCLM_add_right (E₁ : H₃ →L[𝕜] H₄) (E₂ E₂' : H₁ →L[𝕜] H₂) :
    sandwichCLM E₁ (E₂ + E₂') = sandwichCLM E₁ E₂ + sandwichCLM E₁ E₂' := by
  ext T x; simp

/-- Left subtraction for `sandwichCLM`. -/
theorem sandwichCLM_sub_left (E₁ E₁' : H₃ →L[𝕜] H₄) (E₂ : H₁ →L[𝕜] H₂) :
    sandwichCLM (E₁ - E₁') E₂ = sandwichCLM E₁ E₂ - sandwichCLM E₁' E₂ := by
  ext T x; simp

/-- Right subtraction for `sandwichCLM`. -/
theorem sandwichCLM_sub_right (E₁ : H₃ →L[𝕜] H₄) (E₂ E₂' : H₁ →L[𝕜] H₂) :
    sandwichCLM E₁ (E₂ - E₂') = sandwichCLM E₁ E₂ - sandwichCLM E₁ E₂' := by
  ext T x; simp

/-- Left negation for `sandwichCLM`. -/
theorem sandwichCLM_neg_left (E₁ : H₃ →L[𝕜] H₄) (E₂ : H₁ →L[𝕜] H₂) :
    sandwichCLM (-E₁) E₂ = -sandwichCLM E₁ E₂ := by
  ext T x; simp

/-- Right negation for `sandwichCLM`. -/
theorem sandwichCLM_neg_right (E₁ : H₃ →L[𝕜] H₄) (E₂ : H₁ →L[𝕜] H₂) :
    sandwichCLM E₁ (-E₂) = -sandwichCLM E₁ E₂ := by
  ext T x; simp

/-- Left scalar multiplication for `sandwichCLM`. -/
theorem sandwichCLM_smul_left (c : 𝕜) (E₁ : H₃ →L[𝕜] H₄) (E₂ : H₁ →L[𝕜] H₂) :
    sandwichCLM (c • E₁) E₂ = c • sandwichCLM E₁ E₂ := by
  ext T x; simp

/-- Right scalar multiplication for `sandwichCLM`. -/
theorem sandwichCLM_smul_right (E₁ : H₃ →L[𝕜] H₄) (c : 𝕜) (E₂ : H₁ →L[𝕜] H₂) :
    sandwichCLM E₁ (c • E₂) = c • sandwichCLM E₁ E₂ := by
  ext T x; simp

/-- Composition of two sandwich operators. -/
theorem sandwichCLM_comp_sandwichCLM {H₀ H₅ : Type*}
    [SeminormedAddCommGroup H₀] [NormedSpace 𝕜 H₀]
    [SeminormedAddCommGroup H₅] [NormedSpace 𝕜 H₅]
    (F₁ : H₄ →L[𝕜] H₅) (F₂ : H₀ →L[𝕜] H₁)
    (E₁ : H₃ →L[𝕜] H₄) (E₂ : H₁ →L[𝕜] H₂) :
    (sandwichCLM F₁ F₂).comp (sandwichCLM E₁ E₂) = sandwichCLM (F₁ ∘L E₁) (E₂ ∘L F₂) := by
  ext T x; simp

/-- Submultiplicative upper bound on the operator norm of `sandwichCLM E₁ E₂`. -/
theorem norm_sandwichCLM_le (E₁ : H₃ →L[𝕜] H₄) (E₂ : H₁ →L[𝕜] H₂) :
    ‖sandwichCLM E₁ E₂‖ ≤ ‖E₁‖ * ‖E₂‖ := by
  refine opNorm_le_bound _ (by positivity) fun T ↦ ?_
  calc ‖sandwichCLM E₁ E₂ T‖
      = ‖E₁ ∘L T ∘L E₂‖ := rfl
    _ ≤ ‖E₁‖ * ‖T ∘L E₂‖ := opNorm_comp_le E₁ (T ∘L E₂)
    _ ≤ ‖E₁‖ * (‖T‖ * ‖E₂‖) := mul_le_mul_of_nonneg_left (opNorm_comp_le T E₂) (norm_nonneg E₁)
    _ = ‖E₁‖ * ‖E₂‖ * ‖T‖ := by ring

end SandwichCLM

section SandwichNormEq

variable {𝕜 H₁ H₂ H₃ H₄ : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
  [SeminormedAddCommGroup H₂] [NormedSpace 𝕜 H₂]
  [SeminormedAddCommGroup H₃] [NormedSpace 𝕜 H₃]
  [SeminormedAddCommGroup H₄] [NormedSpace 𝕜 H₄]

/-- Over `ℝ` or `ℂ`, the operator norm of `sandwichCLM E₁ E₂` equals `‖E₁‖ * ‖E₂‖`. -/
theorem norm_sandwichCLM_eq (E₁ : H₃ →L[𝕜] H₄) (E₂ : H₁ →L[𝕜] H₂) :
    ‖sandwichCLM E₁ E₂‖ = ‖E₁‖ * ‖E₂‖ := by
  refine le_antisymm (norm_sandwichCLM_le E₁ E₂) ?_
  have hpoint (x : H₁) (y : H₃) : ‖E₁ y‖ * ‖E₂ x‖ ≤ ‖sandwichCLM E₁ E₂‖ * ‖y‖ * ‖x‖ := by
    obtain ⟨g, hg_norm, hg_apply⟩ := exists_dual_vector'' 𝕜 (E₂ x)
    let T : H₂ →L[𝕜] H₃ := g.smulRight y
    have hT_norm : ‖T‖ ≤ ‖y‖ := by
      rw [norm_smulRight_apply]
      exact mul_le_of_le_one_left (norm_nonneg y) hg_norm
    have hTx : (E₁ ∘L T ∘L E₂) x = ((‖E₂ x‖ : ℝ) : 𝕜) • E₁ y := by
      simp [T, hg_apply]
    calc ‖E₁ y‖ * ‖E₂ x‖
        = ‖((‖E₂ x‖ : ℝ) : 𝕜) • E₁ y‖ := by
            rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), mul_comm]
      _ = ‖(sandwichCLM E₁ E₂ T) x‖ := by rw [sandwichCLM_apply, hTx]
      _ ≤ ‖sandwichCLM E₁ E₂ T‖ * ‖x‖ := (sandwichCLM E₁ E₂ T).le_opNorm x
      _ ≤ ‖sandwichCLM E₁ E₂‖ * ‖T‖ * ‖x‖ :=
          mul_le_mul_of_nonneg_right ((sandwichCLM E₁ E₂).le_opNorm T) (norm_nonneg x)
      _ ≤ ‖sandwichCLM E₁ E₂‖ * ‖y‖ * ‖x‖ := by gcongr
  have hE₁_mul (x : H₁) : ‖E₁‖ * ‖E₂ x‖ ≤ ‖sandwichCLM E₁ E₂‖ * ‖x‖ := by
    rcases (norm_nonneg (E₂ x)).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; positivity
    · have hE₁ : ‖E₁‖ ≤ ‖sandwichCLM E₁ E₂‖ * ‖x‖ / ‖E₂ x‖ := by
        refine opNorm_le_bound _ (by positivity) fun y ↦ ?_
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
        simpa [mul_assoc, mul_comm, mul_left_comm] using hpoint x y
      exact (mul_le_mul_of_nonneg_right hE₁ hpos.le).trans_eq (div_mul_cancel₀ _ hpos.ne')
  rcases (norm_nonneg E₁).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]; exact norm_nonneg (sandwichCLM E₁ E₂)
  · have hE₂ : ‖E₂‖ ≤ ‖sandwichCLM E₁ E₂‖ / ‖E₁‖ := by
      refine opNorm_le_bound _ (by positivity) fun x ↦ ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
      simpa [mul_comm] using hE₁_mul x
    exact (mul_le_mul_of_nonneg_left hE₂ hpos.le).trans_eq (mul_div_cancel₀ _ hpos.ne')

end SandwichNormEq

end ContinuousLinearMap

/-! ### Finite-rank orthogonal-projection approximations of compact operators -/

namespace IsCompactOperator

section StarProjectionApprox

/-- Every compact operator into an inner product space is arbitrarily close in operator norm to
its left composition with the orthogonal projection onto a finite-dimensional subspace. -/
theorem exists_finiteDimensional_starProjection_norm_sub_le
    {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    {T : E →L[𝕜] F} (hT : IsCompactOperator T) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Submodule 𝕜 F, FiniteDimensional 𝕜 V ∧
      ∀ [V.HasOrthogonalProjection], ‖V.starProjection ∘L T - T‖ ≤ ε := by
  obtain ⟨R, hR, hRT⟩ :=
    ContinuousLinearMap.tendsto_singularValue_nhds_zero_iff.mp hT.tendsto_singularValue
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hRT ε hε
  set V : Submodule 𝕜 F := LinearMap.range (R N : E →ₗ[𝕜] F)
  have hV_fin : FiniteDimensional 𝕜 V :=
    Module.rank_lt_aleph0_iff.mp ((hR N).trans_lt Cardinal.natCast_lt_aleph0)
  refine ⟨V, hV_fin, fun {hVp} ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun x ↦ ?_
  have hproj : V.starProjection (R N x) = R N x :=
    Submodule.starProjection_eq_self_iff.mpr ⟨x, rfl⟩
  have heq : (V.starProjection ∘L T - T) x = -Vᗮ.starProjection (T x - R N x) := by
    rw [sub_apply, ContinuousLinearMap.comp_apply,
      Submodule.starProjection_orthogonal_val, map_sub, hproj]
    abel
  calc ‖(V.starProjection ∘L T - T) x‖
      = ‖Vᗮ.starProjection (T x - R N x)‖ := by rw [heq, norm_neg]
    _ ≤ ‖T x - R N x‖ := Vᗮ.norm_starProjection_apply_le _
    _ = ‖(R N - T) x‖ := by rw [sub_apply, norm_sub_rev]
    _ ≤ ‖R N - T‖ * ‖x‖ := (R N - T).le_opNorm x
    _ ≤ ε * ‖x‖ := by
        gcongr
        simpa [dist_eq_norm] using (hN N le_rfl).le

/-- Every compact operator between complete Hilbert spaces is arbitrarily close in operator norm
to its right composition with the orthogonal projection onto a finite-dimensional subspace. -/
theorem exists_finiteDimensional_comp_starProjection_norm_sub_le
    {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {T : E →L[𝕜] F} (hT : IsCompactOperator T) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Submodule 𝕜 E, FiniteDimensional 𝕜 W ∧
      ∀ [W.HasOrthogonalProjection], ‖T ∘L W.starProjection - T‖ ≤ ε := by
  obtain ⟨W, hW, hWnorm⟩ := hT.adjoint.exists_finiteDimensional_starProjection_norm_sub_le hε
  refine ⟨W, hW, ?_⟩
  intro
  have hadj : (W.starProjection ∘L T† - T†)† = T ∘L W.starProjection - T := by
    simp only [map_sub, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      (isSelfAdjoint_starProjection W).adjoint_eq]
  simpa only [← hadj, LinearIsometryEquiv.norm_map] using hWnorm

end StarProjectionApprox

/-! ### Compactness of sandwich operators with compact outer factors -/

section SandwichCompact

private theorem hasFiniteRange_sandwichCLM_starProjection
    {𝕜 H₁ H₂ H₃ H₄ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂]
    [SeminormedAddCommGroup H₃] [NormedSpace 𝕜 H₃]
    [NormedAddCommGroup H₄] [InnerProductSpace 𝕜 H₄]
    (V : Submodule 𝕜 H₄) [FiniteDimensional 𝕜 V]
    (W : Submodule 𝕜 H₁) [FiniteDimensional 𝕜 W]
    (E₁ : H₃ →L[𝕜] H₄) (E₂ : H₁ →L[𝕜] H₂) :
    (ContinuousLinearMap.sandwichCLM (V.starProjection ∘L E₁)
      (E₂ ∘L W.starProjection)).toLinearMap.HasFiniteRange := by
  let bV := stdOrthonormalBasis 𝕜 V
  let bW := stdOrthonormalBasis 𝕜 W
  let basisRankOne : Fin (Module.finrank 𝕜 V) × Fin (Module.finrank 𝕜 W) → (H₁ →L[𝕜] H₄) :=
    fun p ↦ InnerProductSpace.rankOne 𝕜 (bV p.1 : H₄) (bW p.2 : H₁)
  let R : Submodule 𝕜 (H₁ →L[𝕜] H₄) := Submodule.span 𝕜 (Set.range basisRankOne)
  have hR_fin : FiniteDimensional 𝕜 R :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range basisRankOne)
  have hrange : LinearMap.range
      (ContinuousLinearMap.sandwichCLM (V.starProjection ∘L E₁)
        (E₂ ∘L W.starProjection)).toLinearMap ≤ R := by
    rintro _ ⟨T, rfl⟩
    let S : H₁ →L[𝕜] H₄ := E₁ ∘L T ∘L E₂
    have hdecomp :
        ContinuousLinearMap.sandwichCLM (V.starProjection ∘L E₁) (E₂ ∘L W.starProjection) T =
          ∑ p : Fin (Module.finrank 𝕜 V) × Fin (Module.finrank 𝕜 W),
            ⟪(bV p.1 : H₄), S (bW p.2 : H₁)⟫_𝕜 • basisRankOne p := by
      ext x
      have hW_proj : W.starProjection x = ∑ j, ⟪(bW j : H₁), x⟫_𝕜 • (bW j : H₁) := by
        simpa [bW] using congrFun (congrArg DFunLike.coe bW.starProjection_eq_sum_rankOne) x
      have hV_proj (y : H₄) :
          V.starProjection y = ∑ i, ⟪(bV i : H₄), y⟫_𝕜 • (bV i : H₄) := by
        simpa [bV] using congrFun (congrArg DFunLike.coe bV.starProjection_eq_sum_rankOne) y
      calc
        ContinuousLinearMap.sandwichCLM (V.starProjection ∘L E₁) (E₂ ∘L W.starProjection) T x
            = V.starProjection (S (W.starProjection x)) := rfl
        _ = V.starProjection (S (∑ j, ⟪(bW j : H₁), x⟫_𝕜 • (bW j : H₁))) := by rw [hW_proj]
        _ = ∑ j, ⟪(bW j : H₁), x⟫_𝕜 • V.starProjection (S (bW j : H₁)) := by
            simp only [map_sum, map_smul]
        _ = ∑ j, ⟪(bW j : H₁), x⟫_𝕜 •
              (∑ i, ⟪(bV i : H₄), S (bW j : H₁)⟫_𝕜 • (bV i : H₄)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hV_proj]
        _ = ∑ j, ∑ i, ⟪(bV i : H₄), S (bW j : H₁)⟫_𝕜 •
              (⟪(bW j : H₁), x⟫_𝕜 • (bV i : H₄)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_comm]
        _ = ∑ p : Fin (Module.finrank 𝕜 V) × Fin (Module.finrank 𝕜 W),
              (⟪(bV p.1 : H₄), S (bW p.2 : H₁)⟫_𝕜 • basisRankOne p) x := by
            rw [Fintype.sum_prod_type_right]
            simp [basisRankOne]
        _ = (∑ p : Fin (Module.finrank 𝕜 V) × Fin (Module.finrank 𝕜 W),
              ⟪(bV p.1 : H₄), S (bW p.2 : H₁)⟫_𝕜 • basisRankOne p) x := by
            simp only [sum_apply]
    change ContinuousLinearMap.sandwichCLM (V.starProjection ∘L E₁)
      (E₂ ∘L W.starProjection) T ∈ R
    rw [hdecomp]
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  have : Module.Finite 𝕜 (LinearMap.range
      (ContinuousLinearMap.sandwichCLM (V.starProjection ∘L E₁)
        (E₂ ∘L W.starProjection)).toLinearMap) :=
    Submodule.finiteDimensional_of_le hrange
  exact Module.Finite.iff_fg.mp this

private theorem exists_compact_sandwichCLM_norm_sub_le
    {𝕜 H₁ H₂ H₃ H₄ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    [SeminormedAddCommGroup H₃] [NormedSpace 𝕜 H₃]
    [NormedAddCommGroup H₄] [InnerProductSpace 𝕜 H₄]
    {E₁ : H₃ →L[𝕜] H₄} {E₂ : H₁ →L[𝕜] H₂}
    (hE₁ : IsCompactOperator E₁) (hE₂ : IsCompactOperator E₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : (H₂ →L[𝕜] H₃) →L[𝕜] (H₁ →L[𝕜] H₄),
      IsCompactOperator F ∧ ‖F - ContinuousLinearMap.sandwichCLM E₁ E₂‖ ≤ ε := by
  let M : ℝ := ‖E₁‖ + ‖E₂‖ + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := ε / M
  have hδ : 0 < δ := div_pos hε hM
  obtain ⟨V, hV, hVnorm⟩ := hE₁.exists_finiteDimensional_starProjection_norm_sub_le hδ
  obtain ⟨W, hW, hWnorm⟩ := hE₂.exists_finiteDimensional_comp_starProjection_norm_sub_le hδ
  have : FiniteDimensional 𝕜 V := hV
  have : FiniteDimensional 𝕜 W := hW
  let F := ContinuousLinearMap.sandwichCLM (V.starProjection ∘L E₁) (E₂ ∘L W.starProjection)
  have hF_comp : IsCompactOperator F :=
    (hasFiniteRange_sandwichCLM_starProjection V W E₁ E₂).isCompactOperator
  have hdiff : F - ContinuousLinearMap.sandwichCLM E₁ E₂ =
      ContinuousLinearMap.sandwichCLM (V.starProjection ∘L E₁ - E₁) (E₂ ∘L W.starProjection) +
        ContinuousLinearMap.sandwichCLM E₁ (E₂ ∘L W.starProjection - E₂) := by
    rw [ContinuousLinearMap.sandwichCLM_sub_left, ContinuousLinearMap.sandwichCLM_sub_right]
    abel
  have hE₂W : ‖E₂ ∘L W.starProjection‖ ≤ ‖E₂‖ := by
    calc ‖E₂ ∘L W.starProjection‖
        ≤ ‖E₂‖ * ‖W.starProjection‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖E₂‖ * 1 := mul_le_mul_of_nonneg_left W.starProjection_norm_le (norm_nonneg _)
      _ = ‖E₂‖ := mul_one _
  have hF_norm : ‖F - ContinuousLinearMap.sandwichCLM E₁ E₂‖ ≤ ε := by
    calc ‖F - ContinuousLinearMap.sandwichCLM E₁ E₂‖
        = ‖ContinuousLinearMap.sandwichCLM (V.starProjection ∘L E₁ - E₁)
              (E₂ ∘L W.starProjection) +
            ContinuousLinearMap.sandwichCLM E₁ (E₂ ∘L W.starProjection - E₂)‖ :=
          congrArg norm hdiff
      _ ≤ ‖ContinuousLinearMap.sandwichCLM (V.starProjection ∘L E₁ - E₁)
              (E₂ ∘L W.starProjection)‖ +
            ‖ContinuousLinearMap.sandwichCLM E₁ (E₂ ∘L W.starProjection - E₂)‖ :=
          ContinuousLinearMap.opNorm_add_le _ _
      _ ≤ ‖V.starProjection ∘L E₁ - E₁‖ * ‖E₂ ∘L W.starProjection‖ +
            ‖E₁‖ * ‖E₂ ∘L W.starProjection - E₂‖ :=
          add_le_add (ContinuousLinearMap.norm_sandwichCLM_le _ _)
            (ContinuousLinearMap.norm_sandwichCLM_le _ _)
      _ ≤ δ * ‖E₂‖ + ‖E₁‖ * δ := by
          gcongr
          · exact hVnorm
          · exact hWnorm
      _ = ε * ((‖E₁‖ + ‖E₂‖) / M) := by dsimp [δ]; ring
      _ ≤ ε * 1 := by
          gcongr
          rw [div_le_one hM]
          dsimp [M]
          linarith
      _ = ε := mul_one ε
  exact ⟨F, hF_comp, hF_norm⟩

/-- If `E₁ : H₃ →L[𝕜] H₄` and `E₂ : H₁ →L[𝕜] H₂` are compact operators, then the two-sided
sandwich operator `T ↦ E₁ ∘L T ∘L E₂` from `H₂ →L[𝕜] H₃` to `H₁ →L[𝕜] H₄` is compact. -/
theorem sandwichCLM
    {𝕜 H₁ H₂ H₃ H₄ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    [SeminormedAddCommGroup H₃] [NormedSpace 𝕜 H₃]
    [NormedAddCommGroup H₄] [InnerProductSpace 𝕜 H₄] [CompleteSpace H₄]
    {E₁ : H₃ →L[𝕜] H₄} {E₂ : H₁ →L[𝕜] H₂}
    (hE₁ : IsCompactOperator E₁) (hE₂ : IsCompactOperator E₂) :
    IsCompactOperator (ContinuousLinearMap.sandwichCLM E₁ E₂) := by
  have hex : ∀ n : ℕ, ∃ F : (H₂ →L[𝕜] H₃) →L[𝕜] (H₁ →L[𝕜] H₄),
      IsCompactOperator F ∧ ‖F - ContinuousLinearMap.sandwichCLM E₁ E₂‖ ≤ ((n : ℝ) + 1)⁻¹ :=
    fun n ↦ exists_compact_sandwichCLM_norm_sub_le hE₁ hE₂ (by positivity)
  choose F hF_comp hF_norm using hex
  have hlim : Tendsto F atTop (𝓝 (ContinuousLinearMap.sandwichCLM E₁ E₂)) := by
    refine (tendsto_iff_norm_sub_tendsto_zero
      (E := (H₂ →L[𝕜] H₃) →L[𝕜] (H₁ →L[𝕜] H₄))).mpr ?_
    refine squeeze_zero
      (fun n ↦ ContinuousLinearMap.opNorm_nonneg (F n - ContinuousLinearMap.sandwichCLM E₁ E₂))
      hF_norm ?_
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact isCompactOperator_of_tendsto hlim (Eventually.of_forall hF_comp)

end SandwichCompact

end IsCompactOperator

/-! ### Necessary and sufficient compactness characterization via rank-one testing -/

namespace ContinuousLinearMap

section SandwichCompactIff

variable {𝕜 H₁ H₂ H₃ H₄ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
  [SeminormedAddCommGroup H₃] [NormedSpace 𝕜 H₃]
  [NormedAddCommGroup H₄] [InnerProductSpace 𝕜 H₄] [CompleteSpace H₄]

omit [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₄] in
private theorem isCompactOperator_left_of_sandwichCLM
    {E₁ : H₃ →L[𝕜] H₄} {E₂ : H₁ →L[𝕜] H₂}
    (hc : IsCompactOperator (sandwichCLM E₁ E₂)) (hE₂ : E₂ ≠ 0) :
    IsCompactOperator E₁ := by
  obtain ⟨x₀, hx₀⟩ := DFunLike.ne_iff.mp hE₂
  rw [zero_apply] at hx₀
  set y₀ : H₂ := E₂ x₀
  have hy₀_ne : ‖y₀‖ ≠ 0 := norm_ne_zero_iff.mpr hx₀
  let c₁ : 𝕜 := (‖y₀‖ : 𝕜) ^ 2
  have hc₁ : c₁ ≠ 0 := by simp [c₁, hy₀_ne]
  let ι₁ : H₃ →L[𝕜] (H₂ →L[𝕜] H₃) := smulRightL 𝕜 H₂ H₃ (innerSL 𝕜 y₀)
  let ev₁ : (H₁ →L[𝕜] H₄) →L[𝕜] H₄ := apply 𝕜 H₄ x₀
  have hcomp : IsCompactOperator (ev₁ ∘ (sandwichCLM E₁ E₂) ∘ ι₁) :=
    (hc.comp_clm ι₁).clm_comp ev₁
  have heq : (ev₁ ∘ (sandwichCLM E₁ E₂) ∘ ι₁) = c₁ • (E₁ : H₃ → H₄) := by
    ext v
    have h1 : ι₁ v = InnerProductSpace.rankOne 𝕜 v y₀ := rfl
    calc (ev₁ ∘ (sandwichCLM E₁ E₂) ∘ ι₁) v
        = (E₁ ∘L InnerProductSpace.rankOne 𝕜 v y₀ ∘L E₂) x₀ := by simp [ev₁, h1]
      _ = E₁ (⟪y₀, y₀⟫_𝕜 • v) := rfl
      _ = ⟪y₀, y₀⟫_𝕜 • E₁ v := map_smul E₁ _ v
      _ = c₁ • E₁ v := by rw [inner_self_eq_norm_sq_to_K]
  rw [heq] at hcomp
  exact (IsCompactOperator.smul_iff₀ hc₁).mp hcomp

omit [CompleteSpace H₄] in
private theorem isCompactOperator_right_of_sandwichCLM
    {E₁ : H₃ →L[𝕜] H₄} {E₂ : H₁ →L[𝕜] H₂}
    (hc : IsCompactOperator (sandwichCLM E₁ E₂)) (hE₁ : E₁ ≠ 0) :
    IsCompactOperator E₂ := by
  obtain ⟨z₀, hz₀⟩ := DFunLike.ne_iff.mp hE₁
  rw [zero_apply] at hz₀
  set w₀ : H₄ := E₁ z₀
  have hw₀_ne : ‖w₀‖ ≠ 0 := norm_ne_zero_iff.mpr hz₀
  let c₂ : 𝕜 := (‖w₀‖ : 𝕜) ^ 2
  have hc₂ : c₂ ≠ 0 := by simp [c₂, hw₀_ne]
  let ι₂ : H₂ →L⋆[𝕜] (H₂ →L[𝕜] H₃) := InnerProductSpace.rankOne 𝕜 z₀
  let ev₂ : (H₁ →L[𝕜] H₄) →L[𝕜] StrongDual 𝕜 H₁ := compL 𝕜 H₁ H₄ 𝕜 (innerSL 𝕜 w₀)
  let rieszInv : StrongDual 𝕜 H₁ →L⋆[𝕜] H₁ :=
    (InnerProductSpace.toDual 𝕜 H₁).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp : IsCompactOperator (rieszInv ∘ ev₂ ∘ (sandwichCLM E₁ E₂) ∘ ι₂) :=
    ((hc.comp_clm ι₂).clm_comp ev₂).clm_comp rieszInv
  have heq : (rieszInv ∘ ev₂ ∘ (sandwichCLM E₁ E₂) ∘ ι₂) = c₂ • (E₂† : H₂ → H₁) := by
    funext y
    refine ext_inner_right 𝕜 fun x ↦ ?_
    have hL : ⟪rieszInv (ev₂ (sandwichCLM E₁ E₂ (ι₂ y))), x⟫_𝕜 =
        (ev₂ (sandwichCLM E₁ E₂ (ι₂ y))) x :=
      InnerProductSpace.toDual_symm_apply
    have hE : (ev₂ (sandwichCLM E₁ E₂ (ι₂ y))) x = ⟪w₀, E₁ (⟪y, E₂ x⟫_𝕜 • z₀)⟫_𝕜 := rfl
    have hR : ⟪c₂ • (E₂†) y, x⟫_𝕜 = ⟪y, E₂ x⟫_𝕜 * c₂ := by
      rw [inner_smul_left, map_pow, RCLike.conj_ofReal, adjoint_inner_left, mul_comm]
    calc ⟪rieszInv (ev₂ (sandwichCLM E₁ E₂ (ι₂ y))), x⟫_𝕜
        = ⟪w₀, E₁ (⟪y, E₂ x⟫_𝕜 • z₀)⟫_𝕜 := hL.trans hE
      _ = ⟪w₀, ⟪y, E₂ x⟫_𝕜 • w₀⟫_𝕜 := by rw [map_smul]
      _ = ⟪y, E₂ x⟫_𝕜 * ⟪w₀, w₀⟫_𝕜 := inner_smul_right w₀ w₀ _
      _ = ⟪y, E₂ x⟫_𝕜 * c₂ := by rw [inner_self_eq_norm_sq_to_K]
      _ = ⟪c₂ • (E₂†) y, x⟫_𝕜 := hR.symm
  rw [heq] at hcomp
  exact isCompactOperator_adjoint_iff.mp ((IsCompactOperator.smul_iff₀ hc₂).mp hcomp)

/-- Complete characterization of compactness of the two-sided sandwich operator `sandwichCLM E₁ E₂`
between Hilbert spaces. -/
theorem isCompactOperator_sandwichCLM_iff (E₁ : H₃ →L[𝕜] H₄) (E₂ : H₁ →L[𝕜] H₂) :
    IsCompactOperator (sandwichCLM E₁ E₂) ↔
      E₁ = 0 ∨ E₂ = 0 ∨ (IsCompactOperator E₁ ∧ IsCompactOperator E₂) := by
  constructor
  · intro hc
    by_cases h₁ : E₁ = 0
    · exact Or.inl h₁
    by_cases h₂ : E₂ = 0
    · exact Or.inr (Or.inl h₂)
    exact Or.inr (Or.inr
      ⟨isCompactOperator_left_of_sandwichCLM hc h₂,
       isCompactOperator_right_of_sandwichCLM hc h₁⟩)
  · rintro (rfl | rfl | ⟨h₁, h₂⟩)
    · rw [sandwichCLM_zero_left]
      exact isCompactOperator_zero
    · rw [sandwichCLM_zero_right]
      exact isCompactOperator_zero
    · exact h₁.sandwichCLM h₂

/-- When both outer operators `E₁` and `E₂` are nonzero, `sandwichCLM E₁ E₂` is compact if and
only if both `E₁` and `E₂` are compact. -/
theorem isCompactOperator_sandwichCLM_iff_of_ne_zero {E₁ : H₃ →L[𝕜] H₄} {E₂ : H₁ →L[𝕜] H₂}
    (hE₁ : E₁ ≠ 0) (hE₂ : E₂ ≠ 0) :
    IsCompactOperator (sandwichCLM E₁ E₂) ↔ IsCompactOperator E₁ ∧ IsCompactOperator E₂ := by
  rw [isCompactOperator_sandwichCLM_iff]
  simp [hE₁, hE₂]

/-- For an endomorphism `E` of a Hilbert space `H`, `T ↦ E ∘L T ∘L E` is compact if and only if
`E` is compact. -/
theorem isCompactOperator_sandwichCLM_self_iff (E : H₁ →L[𝕜] H₁) :
    IsCompactOperator (sandwichCLM E E) ↔ IsCompactOperator E := by
  rw [isCompactOperator_sandwichCLM_iff]
  constructor
  · rintro (rfl | rfl | ⟨h, -⟩)
    · exact isCompactOperator_zero
    · exact isCompactOperator_zero
    · exact h
  · intro h
    exact Or.inr (Or.inr ⟨h, h⟩)

/-- For `E : H₁ →L[𝕜] H₂`, the sandwich operator `T ↦ E ∘L T ∘L E†` is compact if and only if `E`
is compact. -/
theorem isCompactOperator_sandwichCLM_adjoint_iff (E : H₁ →L[𝕜] H₂) :
    IsCompactOperator (sandwichCLM E (E†)) ↔ IsCompactOperator E := by
  rw [isCompactOperator_sandwichCLM_iff]
  constructor
  · rintro (rfl | h | ⟨h, -⟩)
    · exact isCompactOperator_zero
    · have : E = 0 := by simpa using congrArg adjoint h
      rw [this]
      exact isCompactOperator_zero
    · exact h
  · intro h
    exact Or.inr (Or.inr ⟨h, h.adjoint⟩)

end SandwichCompactIff

/-! ### Infinite-dimensional examples and counterexamples on `ℓ²(ℕ, 𝕜)` -/

section Examples

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The Hilbert sequence space `lp (fun _ : ℕ ↦ 𝕜) 2` is not finite-dimensional. -/
theorem not_finiteDimensional_l2_nat :
    ¬ FiniteDimensional 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := fun hfin ↦
  have : FiniteDimensional 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := hfin
  Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (p := 2) (𝕜 := 𝕜)).finite

/-- The diagonal multiplier `invSuccDiagLp (𝕜 := 𝕜)` is nonzero. -/
theorem invSuccDiagLp_ne_zero : (invSuccDiagLp (𝕜 := 𝕜)) ≠ 0 := fun h ↦ by
  have heval := congrArg (fun T : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 ↦
    T (lp.single 2 0 (1 : 𝕜)) 0) h
  simp [lp.single_apply] at heval

/-- The diagonal multiplier `invSuccDiagLp (𝕜 := 𝕜)` is compact on `lp (fun _ : ℕ ↦ 𝕜) 2`. -/
theorem isCompactOperator_invSuccDiagLp :
    IsCompactOperator (invSuccDiagLp (𝕜 := 𝕜)) := by
  have hanti : Antitone (fun n : ℕ ↦ ((n + 1 : ℝ≥0)⁻¹)) :=
    fun _ _ hmn ↦ inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have heq : (invSuccDiagLp (𝕜 := 𝕜)) = lp.diagonalCLM (p := 2) (lp.ofAntitone 𝕜 hanti) := by
    ext u n
    simp [lp.ofAntitone_apply]
  rw [heq]
  refine lp.isCompactOperator_diagonalCLM _ ?_
  rw [Nat.cofinite_eq_atTop]
  have hnorm : (fun n : ℕ ↦ ‖lp.ofAntitone 𝕜 hanti n‖) = fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ := by
    ext n
    rw [lp.norm_ofAntitone_apply]
    push_cast
    rfl
  rw [hnorm]
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- On the infinite-dimensional Hilbert space `lp (fun _ : ℕ ↦ 𝕜) 2`, sandwiching by
`invSuccDiagLp` on both sides yields a compact operator. -/
theorem isCompactOperator_sandwichCLM_invSuccDiagLp :
    IsCompactOperator
      (sandwichCLM (invSuccDiagLp (𝕜 := 𝕜)) (invSuccDiagLp (𝕜 := 𝕜))) :=
  (isCompactOperator_invSuccDiagLp 𝕜).sandwichCLM (isCompactOperator_invSuccDiagLp 𝕜)

/-- The compact sandwich operator `sandwichCLM invSuccDiagLp invSuccDiagLp` is nonzero. -/
theorem sandwichCLM_invSuccDiagLp_ne_zero :
    sandwichCLM (invSuccDiagLp (𝕜 := 𝕜)) (invSuccDiagLp (𝕜 := 𝕜)) ≠ 0 := fun h ↦ by
  have heval := congrArg
    (fun Φ : (lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) →L[𝕜]
        (lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) ↦
      Φ (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) (lp.single 2 0 (1 : 𝕜)) 0) h
  simp [lp.single_apply] at heval

/-- On `lp (fun _ : ℕ ↦ 𝕜) 2`, `sandwichCLM id invSuccDiagLp` is not compact because `id` is not
compact while `invSuccDiagLp ≠ 0`. -/
theorem not_isCompactOperator_sandwichCLM_id_invSuccDiagLp :
    ¬ IsCompactOperator
      (sandwichCLM (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2))
        (invSuccDiagLp (𝕜 := 𝕜))) := by
  intro hc
  have hid_ne : ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) ≠ 0 := by
    intro h
    have heval := congrArg (fun T : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 ↦
      T (lp.single 2 0 (1 : 𝕜)) 0) h
    simp [lp.single_apply] at heval
  have hid_comp : IsCompactOperator (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) :=
    ((isCompactOperator_sandwichCLM_iff_of_ne_zero hid_ne (invSuccDiagLp_ne_zero 𝕜)).mp hc).1
  exact not_finiteDimensional_l2_nat 𝕜
    (FiniteDimensional.of_isCompactOperator_id (𝕜 := 𝕜) hid_comp)

/-- On `lp (fun _ : ℕ ↦ 𝕜) 2`, `sandwichCLM invSuccDiagLp id` is not compact because `id` is not
compact while `invSuccDiagLp ≠ 0`. -/
theorem not_isCompactOperator_sandwichCLM_invSuccDiagLp_id :
    ¬ IsCompactOperator
      (sandwichCLM (invSuccDiagLp (𝕜 := 𝕜))
        (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2))) := by
  intro hc
  have hid_ne : ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) ≠ 0 := by
    intro h
    have heval := congrArg (fun T : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 ↦
      T (lp.single 2 0 (1 : 𝕜)) 0) h
    simp [lp.single_apply] at heval
  have hid_comp : IsCompactOperator (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) :=
    ((isCompactOperator_sandwichCLM_iff_of_ne_zero (invSuccDiagLp_ne_zero 𝕜) hid_ne).mp hc).2
  exact not_finiteDimensional_l2_nat 𝕜
    (FiniteDimensional.of_isCompactOperator_id (𝕜 := 𝕜) hid_comp)

/-- On `lp (fun _ : ℕ ↦ 𝕜) 2`, `sandwichCLM id id` is not compact. -/
theorem not_isCompactOperator_sandwichCLM_id_id :
    ¬ IsCompactOperator
      (sandwichCLM (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2))
        (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2))) := by
  intro hc
  have hid_comp : IsCompactOperator (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) :=
    (isCompactOperator_sandwichCLM_self_iff _).mp hc
  exact not_finiteDimensional_l2_nat 𝕜
    (FiniteDimensional.of_isCompactOperator_id (𝕜 := 𝕜) hid_comp)

/-- On `lp (fun _ : ℕ ↦ 𝕜) 2`, `sandwichCLM 0 id` is compact even though `id` is not compact. -/
theorem isCompactOperator_sandwichCLM_zero_id :
    IsCompactOperator
      (sandwichCLM (0 : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2)
        (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2))) := by
  rw [sandwichCLM_zero_left]
  exact isCompactOperator_zero

end Examples

end ContinuousLinearMap

end
