module

public import PaperLib.Analysis.MetricGraph.MorseHopf
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Variational Setting on Hilbert Constraint Manifolds

Domain-general analytical setting for constrained variational theory on Hilbert spheres
$S_\mu = \{u \in E \mid \|\iota u\|_H^2 = \mu\}$ induced by $\iota : E \to_L H$:

1. **Constraint manifold and tangent spaces**: $S_\mu$ (`constraintManifold`), closed orthogonal
   tangent subspace $T_u S_\mu = \{v \in E \mid \langle \iota u, \iota v \rangle_H = 0\}$
   (`tangentSubspace`), and restricted differential norm (`constrainedFDerivNorm`).
2. **Riemannian operator, projection, and gradients**: symmetric operator
   $G = \iota^\dagger \circ \iota$ (`riemannianOperator`) with lower bound
   $\|G u\|_E \ge \mu / \|u\|_E$, continuous orthogonal projection $\Pi_u$ (`tangentialProj`),
   constrained gradient $\nabla \phi(u)$ (`constrainedGrad`), Lagrange-multiplier residual
   (`freeGradientResidual`), and Berestycki--Lions equivalence
   (`tendsto_constrainedFDerivNorm_iff_tendsto_freeGradientResidual`).
3. **Hölder classes and covariant Hessian**: global, bounded-ball, and local $\alpha$-Hölder
   conditions (`IsHolderGradHessOn`, `IsHolderGradHessGlobal`, `IsHolderGradHessBounded`,
   `IsHolderGradHessLocally`), pulled-back inner product (`pulledBackInner`), symmetric covariant
   Hessian $D^2\phi(u)[v, w]$ (`covariantHessian`), and uniform bounds on $B(0, R) \cap S_\mu$.
4. **Morse indices, homotopy-stable families, and witness**: extended $\mathbb{N}_\infty$ indices
   (`approxMorseIndex`, `morseIndex`, `freeMorseIndex`), codimension-one comparison
   $m_f(u) \le m(u) + 1$, homotopy-stable families (`HomotopyStableFamily`), and a concrete
   `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `ConstrainedVariational.constraintManifold`, `ConstrainedVariational.tangentSubspace`,
  `ConstrainedVariational.constrainedFDerivNorm`.
- `ConstrainedVariational.riemannianOperator`,
  `ConstrainedVariational.div_le_norm_riemannianOperator`,
  `ConstrainedVariational.tangentialProj`, `ConstrainedVariational.continuousOn_tangentialProj`,
  `ConstrainedVariational.constrainedGrad`,
  `ConstrainedVariational.norm_constrainedGrad_eq_constrainedFDerivNorm`,
  `ConstrainedVariational.freeGradientResidual`,
  `ConstrainedVariational.tendsto_constrainedFDerivNorm_iff_tendsto_freeGradientResidual`.
- `ConstrainedVariational.IsHolderGradHessOn`, `ConstrainedVariational.IsHolderGradHessGlobal`,
  `ConstrainedVariational.IsHolderGradHessBounded`,
  `ConstrainedVariational.IsHolderGradHessLocally`, `ConstrainedVariational.pulledBackInner`,
  `ConstrainedVariational.covariantHessian`, `ConstrainedVariational.covariantHessian_symm`,
  `ConstrainedVariational.exists_bound_covariantHessian_fderiv_of_isHolderGradHessBounded`.
- `ConstrainedVariational.approxMorseIndex`, `ConstrainedVariational.morseIndex`,
  `ConstrainedVariational.freeMorseIndex`,
  `ConstrainedVariational.finrank_le_one_of_approxMorseIndex_le_one`,
  `ConstrainedVariational.freeMorseIndex_le_morseIndex_add_one`,
  `ConstrainedVariational.HomotopyStableFamily`,
  `ConstrainedVariational.exists_euclideanSpace_fin_two_covariantHessian_witness`.
-/

@[expose] public section

open scoped InnerProductSpace Topology

namespace ConstrainedVariational

/-! ### Constraint manifold, tangent subspace, and restricted differential norm -/

section ConstraintManifold

variable {E H : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- The constraint manifold $S_\mu = \{u \in E \mid \|\iota u\|_H^2 = \mu\}$ associated with a
continuous linear map $\iota : E \to_L H$ and parameter $\mu \in \mathbb{R}$. -/
def constraintManifold (ι : E →L[ℝ] H) (μ : ℝ) : Set E := {u | ‖ι u‖ ^ 2 = μ}

/-- Definitional equality expanding `ConstrainedVariational.constraintManifold ι μ`. -/
theorem constraintManifold_def (ι : E →L[ℝ] H) (μ : ℝ) :
    constraintManifold ι μ = {u | ‖ι u‖ ^ 2 = μ} := rfl

/-- Membership characterization for `ConstrainedVariational.constraintManifold`. -/
@[simp, grind =]
theorem mem_constraintManifold_iff (ι : E →L[ℝ] H) (μ : ℝ) (u : E) :
    u ∈ constraintManifold ι μ ↔ ‖ι u‖ ^ 2 = μ := Iff.rfl

/-- Every point $u \in S_\mu$ has $H$-norm equal to $\sqrt{\mu}$. -/
theorem norm_image_eq_sqrt_of_mem {ι : E →L[ℝ] H} {μ : ℝ} {u : E}
    (hu : u ∈ constraintManifold ι μ) : ‖ι u‖ = Real.sqrt μ := by
  rw [← Real.sqrt_sq (norm_nonneg (ι u)), (mem_constraintManifold_iff ι μ u).mp hu]

/-- Every point $u \in S_\mu$ with $\mu > 0$ is nonzero. -/
theorem ne_zero_of_mem_constraintManifold {ι : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ) {u : E}
    (hu : u ∈ constraintManifold ι μ) : u ≠ 0 := by
  intro h0
  rw [mem_constraintManifold_iff, h0, map_zero, norm_zero, zero_pow two_ne_zero] at hu
  linarith

/-- The constraint manifold $S_\mu$ is closed in $E$. -/
theorem isClosed_constraintManifold (ι : E →L[ℝ] H) (μ : ℝ) :
    IsClosed (constraintManifold ι μ) :=
  isClosed_eq (ι.continuous.norm.pow 2) continuous_const

/-- If $\|\iota\| \le 1$, every point $u \in S_\mu$ satisfies $\sqrt{\mu} \le \|u\|_E$. -/
theorem sqrt_le_norm_of_mem_constraintManifold {ι : E →L[ℝ] H} (hι_norm : ‖ι‖ ≤ 1)
    {μ : ℝ} {u : E} (hu : u ∈ constraintManifold ι μ) : Real.sqrt μ ≤ ‖u‖ := by
  rw [← norm_image_eq_sqrt_of_mem hu]
  calc ‖ι u‖ ≤ ‖ι‖ * ‖u‖ := ι.le_opNorm u
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hι_norm (norm_nonneg u)
    _ = ‖u‖ := one_mul _

end ConstraintManifold

section TangentSubspace

variable {E H : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The orthogonal tangent subspace $\{v \in E \mid \langle \iota u, \iota v \rangle_H = 0\}$
(representing $T_u S_\mu$ when $u \in S_\mu$) as the kernel of the bounded linear functional
$v \mapsto \langle \iota u, \iota v \rangle_H$. -/
noncomputable def tangentSubspace (ι : E →L[ℝ] H) (u : E) : Submodule ℝ E :=
  LinearMap.ker ((innerSL ℝ (ι u)).comp ι).toLinearMap

/-- Definitional equality expanding `ConstrainedVariational.tangentSubspace ι u`. -/
theorem tangentSubspace_def (ι : E →L[ℝ] H) (u : E) :
    tangentSubspace ι u = LinearMap.ker ((innerSL ℝ (ι u)).comp ι).toLinearMap := rfl

/-- Membership characterization for `ConstrainedVariational.tangentSubspace`. -/
@[simp, grind =]
theorem mem_tangentSubspace_iff (ι : E →L[ℝ] H) (u v : E) :
    v ∈ tangentSubspace ι u ↔ ⟪ι u, ι v⟫_ℝ = 0 := Iff.rfl

/-- `ConstrainedVariational.tangentSubspace ι u` equals the kernel of
$v \mapsto \langle \iota u, \iota v \rangle_H$. -/
theorem tangentSubspace_eq_ker (ι : E →L[ℝ] H) (u : E) :
    tangentSubspace ι u = LinearMap.ker ((innerSL ℝ (ι u)).comp ι).toLinearMap := rfl

/-- The tangent subspace `tangentSubspace ι u` is a closed linear subspace of $E$. -/
theorem isClosed_tangentSubspace (ι : E →L[ℝ] H) (u : E) :
    IsClosed (tangentSubspace ι u : Set E) :=
  isClosed_eq ((innerSL ℝ (ι u)).comp ι).continuous continuous_const

/-- The dual norm $\|\phi'|_{S_\mu}(u)\| = \|\phi'(u)|_{T_u S_\mu}\|$ of the restricted
differential on `tangentSubspace ι u` equipped with the norm induced from $E$. -/
noncomputable def constrainedFDerivNorm (ι : E →L[ℝ] H) (φ : E → ℝ) (u : E) : ℝ :=
  ‖(fderiv ℝ φ u).comp (tangentSubspace ι u).subtypeL‖

/-- Definitional equality expanding `ConstrainedVariational.constrainedFDerivNorm ι φ u`. -/
theorem constrainedFDerivNorm_def (ι : E →L[ℝ] H) (φ : E → ℝ) (u : E) :
    constrainedFDerivNorm ι φ u = ‖(fderiv ℝ φ u).comp (tangentSubspace ι u).subtypeL‖ := rfl

/-- Nonnegativity of `ConstrainedVariational.constrainedFDerivNorm`. -/
theorem constrainedFDerivNorm_nonneg (ι : E →L[ℝ] H) (φ : E → ℝ) (u : E) :
    0 ≤ constrainedFDerivNorm ι φ u := by
  rw [constrainedFDerivNorm_def]; exact norm_nonneg _

end TangentSubspace

/-! ### Riemannian operator, tangential projection, and gradient residuals -/

section RiemannianOperator

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The bounded linear operator $G = \iota^\dagger \circ \iota : E \to_L E$ representing the
$H$-inner product in $E$ via $\langle G u, h \rangle_E = \langle \iota u, \iota h \rangle_H$. -/
noncomputable def riemannianOperator (ι : E →L[ℝ] H) : E →L[ℝ] E :=
  (ContinuousLinearMap.adjoint ι).comp ι

/-- Definitional equality expanding `ConstrainedVariational.riemannianOperator ι`. -/
theorem riemannianOperator_def (ι : E →L[ℝ] H) :
    riemannianOperator ι = (ContinuousLinearMap.adjoint ι).comp ι := rfl

/-- Left inner-product characterization of `ConstrainedVariational.riemannianOperator`. -/
@[simp, grind =]
theorem inner_riemannianOperator_left (ι : E →L[ℝ] H) (u h : E) :
    ⟪riemannianOperator ι u, h⟫_ℝ = ⟪ι u, ι h⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left ι h (ι u)

/-- Right inner-product characterization of `ConstrainedVariational.riemannianOperator`. -/
@[simp, grind =]
theorem inner_riemannianOperator_right (ι : E →L[ℝ] H) (u h : E) :
    ⟪u, riemannianOperator ι h⟫_ℝ = ⟪ι u, ι h⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_right ι u (ι h)

/-- `ConstrainedVariational.riemannianOperator ι` is a symmetric linear operator on $E$. -/
theorem riemannianOperator_isSymmetric (ι : E →L[ℝ] H) :
    (riemannianOperator ι : E →ₗ[ℝ] E).IsSymmetric := by
  intro u h
  change ⟪riemannianOperator ι u, h⟫_ℝ = ⟪u, riemannianOperator ι h⟫_ℝ
  simp

/-- `ConstrainedVariational.riemannianOperator ι` is injective whenever $\iota$ is injective. -/
theorem riemannianOperator_injective {ι : E →L[ℝ] H} (hι_inj : Function.Injective ι) :
    Function.Injective (riemannianOperator ι) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hnorm : ‖ι u‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← inner_riemannianOperator_left, hu, inner_zero_left]
  exact hι_inj ((norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)).trans (map_zero ι).symm)

/-- If $\|\iota\| \le 1$, then $\|G\| \le 1$. -/
theorem norm_riemannianOperator_le_one {ι : E →L[ℝ] H} (hι_norm : ‖ι‖ ≤ 1) :
    ‖riemannianOperator ι‖ ≤ 1 := by
  calc ‖riemannianOperator ι‖
      ≤ ‖ContinuousLinearMap.adjoint ι‖ * ‖ι‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖ι‖ * ‖ι‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ 1 * 1 := mul_le_mul hι_norm hι_norm (norm_nonneg ι) zero_le_one
    _ = 1 := one_mul 1

/-- If $\|\iota\| \le 1$, then $\|G u\|_E \le \|\iota u\|_H$ for every $u \in E$. -/
theorem norm_riemannianOperator_apply_le_norm_image {ι : E →L[ℝ] H} (hι_norm : ‖ι‖ ≤ 1) (u : E) :
    ‖riemannianOperator ι u‖ ≤ ‖ι u‖ := by
  by_cases h0 : riemannianOperator ι u = 0
  · rw [h0, norm_zero]; exact norm_nonneg _
  · have hpos : 0 < ‖riemannianOperator ι u‖ := norm_pos_iff.mpr h0
    have hsq : ‖riemannianOperator ι u‖ ^ 2 ≤ ‖ι u‖ * ‖riemannianOperator ι u‖ := by
      calc ‖riemannianOperator ι u‖ ^ 2
          = ⟪riemannianOperator ι u, riemannianOperator ι u⟫_ℝ :=
            (real_inner_self_eq_norm_sq _).symm
        _ = ⟪ι u, ι (riemannianOperator ι u)⟫_ℝ := inner_riemannianOperator_left ι u _
        _ ≤ ‖ι u‖ * ‖ι (riemannianOperator ι u)‖ := real_inner_le_norm _ _
        _ ≤ ‖ι u‖ * (‖ι‖ * ‖riemannianOperator ι u‖) := by gcongr; exact ι.le_opNorm _
        _ ≤ ‖ι u‖ * (1 * ‖riemannianOperator ι u‖) := by gcongr
        _ = ‖ι u‖ * ‖riemannianOperator ι u‖ := by rw [one_mul]
    nlinarith

/-- If $\|\iota\| \le 1$, then $\|G u\|_E \le \|u\|_E$ for every $u \in E$. -/
theorem norm_riemannianOperator_apply_le {ι : E →L[ℝ] H} (hι_norm : ‖ι‖ ≤ 1) (u : E) :
    ‖riemannianOperator ι u‖ ≤ ‖u‖ :=
  (norm_riemannianOperator_apply_le_norm_image hι_norm u).trans <|
    (ι.le_opNorm u).trans (by nlinarith [norm_nonneg u])

/-- For $\mu > 0$ and $u \in S_\mu$, $G u \neq 0$. -/
theorem riemannianOperator_ne_zero_of_mem {ι : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ) {u : E}
    (hu : u ∈ constraintManifold ι μ) : riemannianOperator ι u ≠ 0 := by
  intro h0
  have hinner : ⟪riemannianOperator ι u, u⟫_ℝ = μ := by
    rw [inner_riemannianOperator_left, real_inner_self_eq_norm_sq,
      (mem_constraintManifold_iff ι μ u).mp hu]
  rw [h0, inner_zero_left] at hinner
  linarith

/-- Lower bound $\|G u\|_E \ge \mu / \|u\|_E$ for $u \in S_\mu$ with $\mu > 0$. -/
theorem div_le_norm_riemannianOperator {ι : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ) {u : E}
    (hu : u ∈ constraintManifold ι μ) : μ / ‖u‖ ≤ ‖riemannianOperator ι u‖ := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (ne_zero_of_mem_constraintManifold hμ hu)
  rw [div_le_iff₀ hu_pos]
  calc μ = ‖ι u‖ ^ 2 := ((mem_constraintManifold_iff ι μ u).mp hu).symm
    _ = ⟪ι u, ι u⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = ⟪riemannianOperator ι u, u⟫_ℝ := (inner_riemannianOperator_left ι u u).symm
    _ ≤ ‖riemannianOperator ι u‖ * ‖u‖ := real_inner_le_norm _ _

/-- Orthogonality characterization of $T_u S_\mu = (G u)^\perp$ in $E$. -/
theorem tangentSubspace_eq_orthogonal_riemannianOperator (ι : E →L[ℝ] H) (u v : E) :
    v ∈ tangentSubspace ι u ↔ ⟪riemannianOperator ι u, v⟫_ℝ = 0 := by
  simp [mem_tangentSubspace_iff]

/-- The orthogonal projection $\Pi_u : E \to_L E$ onto $T_u S_\mu = (G u)^\perp$, defined by
$\Pi_u(v) = v - \frac{\langle v, G u \rangle_E}{\|G u\|_E^2} G u$. -/
noncomputable def tangentialProj (ι : E →L[ℝ] H) (u : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E -
    (‖riemannianOperator ι u‖ ^ 2)⁻¹ •
      (innerSL ℝ (riemannianOperator ι u)).smulRight (riemannianOperator ι u)

/-- Definitional equality expanding `ConstrainedVariational.tangentialProj ι u`. -/
theorem tangentialProj_def (ι : E →L[ℝ] H) (u : E) :
    tangentialProj ι u = ContinuousLinearMap.id ℝ E -
      (‖riemannianOperator ι u‖ ^ 2)⁻¹ •
        (innerSL ℝ (riemannianOperator ι u)).smulRight (riemannianOperator ι u) := rfl

/-- Pointwise evaluation formula for `ConstrainedVariational.tangentialProj`. -/
@[simp, grind =]
theorem tangentialProj_apply (ι : E →L[ℝ] H) (u v : E) :
    tangentialProj ι u v =
      v - (⟪v, riemannianOperator ι u⟫_ℝ / ‖riemannianOperator ι u‖ ^ 2) •
        riemannianOperator ι u := by
  simp [tangentialProj_def, smul_smul, div_eq_inv_mul, real_inner_comm]

/-- Whenever $G u \neq 0$, `tangentialProj ι u v` lies in $T_u S_\mu$. -/
theorem tangentialProj_mem_tangentSubspace {ι : E →L[ℝ] H} {u : E}
    (hGu : riemannianOperator ι u ≠ 0) (v : E) :
    tangentialProj ι u v ∈ tangentSubspace ι u := by
  rw [tangentSubspace_eq_orthogonal_riemannianOperator, tangentialProj_apply, inner_sub_right,
    inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm (riemannianOperator ι u) v]
  have hsq : ‖riemannianOperator ι u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hGu)
  rw [div_mul_cancel₀ _ hsq, sub_self]

/-- `ConstrainedVariational.tangentialProj ι u` acts as the identity on $T_u S_\mu$. -/
theorem tangentialProj_of_mem_tangentSubspace {ι : E →L[ℝ] H} {u v : E}
    (hv : v ∈ tangentSubspace ι u) : tangentialProj ι u v = v := by
  have h0 : ⟪v, riemannianOperator ι u⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact (tangentSubspace_eq_orthogonal_riemannianOperator ι u v).mp hv
  simp [tangentialProj_apply, h0]

/-- `ConstrainedVariational.tangentialProj ι u` is idempotent whenever $G u \neq 0$. -/
theorem tangentialProj_idempotent {ι : E →L[ℝ] H} {u : E}
    (hGu : riemannianOperator ι u ≠ 0) (v : E) :
    tangentialProj ι u (tangentialProj ι u v) = tangentialProj ι u v :=
  tangentialProj_of_mem_tangentSubspace (tangentialProj_mem_tangentSubspace hGu v)

/-- `ConstrainedVariational.tangentialProj ι u` is self-adjoint (symmetric) in $E$. -/
theorem inner_tangentialProj_left (ι : E →L[ℝ] H) (u v w : E) :
    ⟪tangentialProj ι u v, w⟫_ℝ = ⟪v, tangentialProj ι u w⟫_ℝ := by
  simp only [tangentialProj_apply, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  rw [real_inner_comm (riemannianOperator ι u) w]; ring

/-- `ConstrainedVariational.tangentialProj ι u` is a contraction: $\|\Pi_u v\|_E \le \|v\|_E$. -/
theorem norm_tangentialProj_apply_le (ι : E →L[ℝ] H) (u v : E) :
    ‖tangentialProj ι u v‖ ≤ ‖v‖ := by
  by_cases hGu : riemannianOperator ι u = 0
  · simp [tangentialProj_apply, hGu]
  · have hsq_le : ‖tangentialProj ι u v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have horth : ⟪tangentialProj ι u v,
          (⟪v, riemannianOperator ι u⟫_ℝ / ‖riemannianOperator ι u‖ ^ 2) •
            riemannianOperator ι u⟫_ℝ = 0 := by
        rw [inner_smul_right, real_inner_comm (riemannianOperator ι u) (tangentialProj ι u v),
          (tangentSubspace_eq_orthogonal_riemannianOperator ι u _).mp
            (tangentialProj_mem_tangentSubspace hGu v), mul_zero]
      have hdecomp : v = tangentialProj ι u v +
          (⟪v, riemannianOperator ι u⟫_ℝ / ‖riemannianOperator ι u‖ ^ 2) •
            riemannianOperator ι u := by rw [tangentialProj_apply, sub_add_cancel]
      calc ‖tangentialProj ι u v‖ ^ 2
          ≤ ‖tangentialProj ι u v‖ ^ 2 +
              ‖(⟪v, riemannianOperator ι u⟫_ℝ / ‖riemannianOperator ι u‖ ^ 2) •
                riemannianOperator ι u‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
        _ = ‖tangentialProj ι u v +
              (⟪v, riemannianOperator ι u⟫_ℝ / ‖riemannianOperator ι u‖ ^ 2) •
                riemannianOperator ι u‖ ^ 2 := by
            rw [norm_add_sq_real, horth, mul_zero, add_zero]
        _ = ‖v‖ ^ 2 := by rw [← hdecomp]
    exact le_of_sq_le_sq hsq_le (norm_nonneg v)

/-- `ConstrainedVariational.tangentialProj ι` is continuous in operator norm on
$\{u \in E \mid G u \neq 0\}$. -/
theorem continuousOn_tangentialProj (ι : E →L[ℝ] H) :
    ContinuousOn (tangentialProj ι) {u | riemannianOperator ι u ≠ 0} := by
  have hG : Continuous (riemannianOperator ι) := (riemannianOperator ι).continuous
  have hinv : ContinuousOn (fun u : E ↦ (‖riemannianOperator ι u‖ ^ 2)⁻¹)
      {u | riemannianOperator ι u ≠ 0} :=
    (hG.norm.pow 2).continuousOn.inv₀ fun u hu ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hrank1 : Continuous (fun u : E ↦
      (innerSL ℝ (riemannianOperator ι u)).smulRight (riemannianOperator ι u)) := by
    have h1 : Continuous (fun u : E ↦
        ContinuousLinearMap.smulRightL ℝ E E (innerSL ℝ (riemannianOperator ι u))) :=
      (ContinuousLinearMap.smulRightL ℝ E E).continuous.comp ((innerSL ℝ).continuous.comp hG)
    exact h1.clm_apply hG
  exact continuousOn_const.sub (hinv.smul hrank1.continuousOn)

/-- The constrained gradient $\nabla \phi(u) = \Pi_u(\nabla^E \phi(u)) \in T_u S_\mu$ obtained by
orthogonally projecting the $E$-Riesz gradient of $\phi$ onto $T_u S_\mu$. -/
noncomputable def constrainedGrad (ι : E →L[ℝ] H) (φ : E → ℝ) (u : E) : E :=
  tangentialProj ι u ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ u))

/-- Definitional equality expanding `ConstrainedVariational.constrainedGrad ι φ u`. -/
theorem constrainedGrad_def (ι : E →L[ℝ] H) (φ : E → ℝ) (u : E) :
    constrainedGrad ι φ u =
      tangentialProj ι u ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ u)) := rfl

/-- For $u \in S_\mu$ with $\mu > 0$, `constrainedGrad ι φ u` belongs to $T_u S_\mu$. -/
theorem constrainedGrad_mem_tangentSubspace {ι : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ) (φ : E → ℝ)
    {u : E} (hu : u ∈ constraintManifold ι μ) :
    constrainedGrad ι φ u ∈ tangentSubspace ι u :=
  tangentialProj_mem_tangentSubspace (riemannianOperator_ne_zero_of_mem hμ hu) _

/-- The inner product of `constrainedGrad ι φ u` with any tangent vector $v \in T_u S_\mu$ equals
the directional derivative $\phi'(u)[v]$. -/
theorem inner_constrainedGrad_eq_fderiv (ι : E →L[ℝ] H) (φ : E → ℝ) {u v : E}
    (hv : v ∈ tangentSubspace ι u) : ⟪constrainedGrad ι φ u, v⟫_ℝ = fderiv ℝ φ u v := by
  rw [constrainedGrad_def, inner_tangentialProj_left, tangentialProj_of_mem_tangentSubspace hv]
  exact InnerProductSpace.toDual_symm_apply

/-- The norm of `constrainedGrad ι φ u` equals `constrainedFDerivNorm ι φ u` on $S_\mu$. -/
theorem norm_constrainedGrad_eq_constrainedFDerivNorm {ι : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ)
    (φ : E → ℝ) {u : E} (hu : u ∈ constraintManifold ι μ) :
    ‖constrainedGrad ι φ u‖ = constrainedFDerivNorm ι φ u := by
  let g := constrainedGrad ι φ u
  have hg_mem : g ∈ tangentSubspace ι u := constrainedGrad_mem_tangentSubspace hμ φ hu
  let L := (fderiv ℝ φ u).comp (tangentSubspace ι u).subtypeL
  apply le_antisymm
  · by_cases hg0 : g = 0
    · simp [constrainedFDerivNorm_def, g, hg0]
    · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
      have hsq : ‖g‖ ^ 2 ≤ ‖L‖ * ‖g‖ := by
        calc ‖g‖ ^ 2 = ⟪g, g⟫_ℝ := (real_inner_self_eq_norm_sq g).symm
          _ = L ⟨g, hg_mem⟩ := inner_constrainedGrad_eq_fderiv ι φ hg_mem
          _ ≤ ‖L ⟨g, hg_mem⟩‖ := le_abs_self _
          _ ≤ ‖L‖ * ‖(⟨g, hg_mem⟩ : tangentSubspace ι u)‖ := L.le_opNorm _
          _ = ‖L‖ * ‖g‖ := rfl
      rw [constrainedFDerivNorm_def]; change ‖g‖ ≤ ‖L‖; nlinarith
  · rw [constrainedFDerivNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun v ↦ ?_
    change ‖fderiv ℝ φ u (v : E)‖ ≤ ‖g‖ * ‖(v : E)‖
    rw [← inner_constrainedGrad_eq_fderiv ι φ v.2]
    exact abs_real_inner_le_norm g (v : E)

/-- The Lagrange-multiplier gradient residual
$\phi'(u) - \frac{\phi'(u) u}{\mu} \langle G u, \cdot \rangle_E \in E'$. -/
noncomputable def freeGradientResidual (ι : E →L[ℝ] H) (μ : ℝ) (φ : E → ℝ) (u : E) : E →L[ℝ] ℝ :=
  fderiv ℝ φ u - ((fderiv ℝ φ u u) / μ) • innerSL ℝ (riemannianOperator ι u)

/-- Definitional equality expanding `ConstrainedVariational.freeGradientResidual ι μ φ u`. -/
theorem freeGradientResidual_def (ι : E →L[ℝ] H) (μ : ℝ) (φ : E → ℝ) (u : E) :
    freeGradientResidual ι μ φ u =
      fderiv ℝ φ u - ((fderiv ℝ φ u u) / μ) • innerSL ℝ (riemannianOperator ι u) := rfl

/-- Pointwise evaluation formula for `ConstrainedVariational.freeGradientResidual`. -/
@[simp, grind =]
theorem freeGradientResidual_apply (ι : E →L[ℝ] H) (μ : ℝ) (φ : E → ℝ) (u h : E) :
    freeGradientResidual ι μ φ u h =
      fderiv ℝ φ u h - (fderiv ℝ φ u u / μ) * ⟪ι u, ι h⟫_ℝ := by
  simp [freeGradientResidual_def, smul_eq_mul]

/-- The constrained differential norm is bounded above by the norm of `freeGradientResidual`. -/
theorem constrainedFDerivNorm_le_norm_freeGradientResidual (ι : E →L[ℝ] H) (μ : ℝ) (φ : E → ℝ)
    (u : E) : constrainedFDerivNorm ι φ u ≤ ‖freeGradientResidual ι μ φ u‖ := by
  rw [constrainedFDerivNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have hval : ((fderiv ℝ φ u).comp (tangentSubspace ι u).subtypeL) v =
      freeGradientResidual ι μ φ u (v : E) := by
    change fderiv ℝ φ u (v : E) = _
    rw [freeGradientResidual_apply, (mem_tangentSubspace_iff ι u (v : E)).mp v.2,
      mul_zero, sub_zero]
  rw [hval]
  exact (freeGradientResidual ι μ φ u).le_opNorm (v : E)

/-- On $S_\mu$ ($\mu > 0$), the norm of `freeGradientResidual` is bounded by
$\|\phi'|_{S_\mu}(u)\| (1 + (\|\iota\| / \sqrt{\mu}) \|u\|_E)$. -/
theorem norm_freeGradientResidual_le {ι : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ) (φ : E → ℝ) {u : E}
    (hu : u ∈ constraintManifold ι μ) :
    ‖freeGradientResidual ι μ φ u‖ ≤
      constrainedFDerivNorm ι φ u * (1 + (‖ι‖ / Real.sqrt μ) * ‖u‖) := by
  have hsqrt_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hnonneg : 0 ≤ constrainedFDerivNorm ι φ u * (1 + (‖ι‖ / Real.sqrt μ) * ‖u‖) :=
    mul_nonneg (constrainedFDerivNorm_nonneg ι φ u) (by positivity)
  refine ContinuousLinearMap.opNorm_le_bound _ hnonneg fun h ↦ ?_
  let c : ℝ := ⟪ι u, ι h⟫_ℝ / μ
  let w : E := h - c • u
  have hw_mem : w ∈ tangentSubspace ι u := by
    rw [mem_tangentSubspace_iff, map_sub, map_smul, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, (mem_constraintManifold_iff ι μ u).mp hu]
    simp only [c]; rw [div_mul_cancel₀ _ hμ.ne', sub_self]
  have hres_eq : freeGradientResidual ι μ φ u h =
      ((fderiv ℝ φ u).comp (tangentSubspace ι u).subtypeL) ⟨w, hw_mem⟩ := by
    rw [freeGradientResidual_apply]
    change fderiv ℝ φ u h - (fderiv ℝ φ u u / μ) * ⟪ι u, ι h⟫_ℝ = fderiv ℝ φ u (h - c • u)
    rw [map_sub, map_smul, smul_eq_mul]; simp only [c]; ring
  have hc_bound : |c| ≤ (‖ι‖ / Real.sqrt μ) * ‖h‖ := by
    have h1 : |⟪ι u, ι h⟫_ℝ| ≤ Real.sqrt μ * (‖ι‖ * ‖h‖) := by
      calc |⟪ι u, ι h⟫_ℝ| ≤ ‖ι u‖ * ‖ι h‖ := abs_real_inner_le_norm _ _
        _ = Real.sqrt μ * ‖ι h‖ := by rw [norm_image_eq_sqrt_of_mem hu]
        _ ≤ Real.sqrt μ * (‖ι‖ * ‖h‖) := by gcongr; exact ι.le_opNorm h
    have hμ_eq : Real.sqrt μ / μ = (Real.sqrt μ)⁻¹ := by
      rw [div_eq_iff hμ.ne', inv_mul_eq_div, eq_div_iff hsqrt_pos.ne', Real.mul_self_sqrt hμ.le]
    calc |c| = |⟪ι u, ι h⟫_ℝ| / μ := by rw [abs_div, abs_of_pos hμ]
      _ ≤ (Real.sqrt μ * (‖ι‖ * ‖h‖)) / μ := by gcongr
      _ = (Real.sqrt μ / μ) * (‖ι‖ * ‖h‖) := by ring
      _ = (‖ι‖ / Real.sqrt μ) * ‖h‖ := by rw [hμ_eq]; ring
  have hw_norm : ‖w‖ ≤ (1 + (‖ι‖ / Real.sqrt μ) * ‖u‖) * ‖h‖ := by
    calc ‖w‖ ≤ ‖h‖ + ‖c • u‖ := norm_sub_le h (c • u)
      _ = ‖h‖ + |c| * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖h‖ + ((‖ι‖ / Real.sqrt μ) * ‖h‖) * ‖u‖ := by gcongr
      _ = (1 + (‖ι‖ / Real.sqrt μ) * ‖u‖) * ‖h‖ := by ring
  calc ‖freeGradientResidual ι μ φ u h‖
      = ‖((fderiv ℝ φ u).comp (tangentSubspace ι u).subtypeL) ⟨w, hw_mem⟩‖ := by rw [hres_eq]
    _ ≤ constrainedFDerivNorm ι φ u * ‖(⟨w, hw_mem⟩ : tangentSubspace ι u)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = constrainedFDerivNorm ι φ u * ‖w‖ := rfl
    _ ≤ constrainedFDerivNorm ι φ u * ((1 + (‖ι‖ / Real.sqrt μ) * ‖u‖) * ‖h‖) :=
        mul_le_mul_of_nonneg_left hw_norm (constrainedFDerivNorm_nonneg ι φ u)
    _ = constrainedFDerivNorm ι φ u * (1 + (‖ι‖ / Real.sqrt μ) * ‖u‖) * ‖h‖ := by ring

/-- Equivalence of constrained Palais--Smale gradient vanishing and vanishing of the
Lagrange-multiplier residual along any bounded sequence in $S_\mu$ (Berestycki--Lions lemma). -/
theorem tendsto_constrainedFDerivNorm_iff_tendsto_freeGradientResidual
    {ι : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ) (φ : E → ℝ) {v : ℕ → E}
    (hv_bdd : Bornology.IsBounded (Set.range v))
    (hv_mem : ∀ n, v n ∈ constraintManifold ι μ) :
    Filter.Tendsto (fun n ↦ constrainedFDerivNorm ι φ (v n)) Filter.atTop (𝓝 0) ↔
      Filter.Tendsto (fun n ↦ freeGradientResidual ι μ φ (v n)) Filter.atTop (𝓝 0) := by
  constructor
  · intro h
    rw [tendsto_zero_iff_norm_tendsto_zero]
    obtain ⟨C, hC⟩ := hv_bdd.subset_closedBall 0
    have hbound : ∀ n, ‖v n‖ ≤ max C 0 := fun n ↦ by
      have hmem : v n ∈ Metric.closedBall (0 : E) C := hC ⟨n, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hmem.trans (le_max_left C 0)
    have hupper : Filter.Tendsto
        (fun n ↦ constrainedFDerivNorm ι φ (v n) * (1 + (‖ι‖ / Real.sqrt μ) * max C 0))
        Filter.atTop (𝓝 0) := by
      simpa using h.mul_const (1 + (‖ι‖ / Real.sqrt μ) * max C 0)
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hupper
    refine (norm_freeGradientResidual_le hμ φ (hv_mem n)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left (hbound n) (by positivity)) 1)
      (constrainedFDerivNorm_nonneg ι φ (v n))
  · intro h
    rw [tendsto_zero_iff_norm_tendsto_zero] at h
    exact squeeze_zero (fun n ↦ constrainedFDerivNorm_nonneg ι φ (v n))
      (fun n ↦ constrainedFDerivNorm_le_norm_freeGradientResidual ι μ φ (v n)) h

end RiemannianOperator

/-! ### Hölder regularity classes and covariant Hessian -/

section HolderRegularity

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- $\alpha$-Hölder continuity of $\phi'$ and $\phi''$ on a subset $s \subseteq E$. -/
def IsHolderGradHessOn (φ : E → ℝ) (α : ℝ) (s : Set E) : Prop :=
  ∃ M > 0, ∀ u₁ ∈ s, ∀ u₂ ∈ s,
    ‖fderiv ℝ φ u₁ - fderiv ℝ φ u₂‖ ≤ M * ‖u₁ - u₂‖ ^ α ∧
    ‖fderiv ℝ (fderiv ℝ φ) u₁ - fderiv ℝ (fderiv ℝ φ) u₂‖ ≤ M * ‖u₁ - u₂‖ ^ α

/-- Definitional equality expanding `ConstrainedVariational.IsHolderGradHessOn`. -/
theorem isHolderGradHessOn_def (φ : E → ℝ) (α : ℝ) (s : Set E) :
    IsHolderGradHessOn φ α s =
      (∃ M > 0, ∀ u₁ ∈ s, ∀ u₂ ∈ s,
        ‖fderiv ℝ φ u₁ - fderiv ℝ φ u₂‖ ≤ M * ‖u₁ - u₂‖ ^ α ∧
        ‖fderiv ℝ (fderiv ℝ φ) u₁ - fderiv ℝ (fderiv ℝ φ) u₂‖ ≤ M * ‖u₁ - u₂‖ ^ α) := rfl

/-- Global $\alpha$-Hölder continuity of $\phi'$ and $\phi''$ on $E$. -/
def IsHolderGradHessGlobal (φ : E → ℝ) (α : ℝ) : Prop := IsHolderGradHessOn φ α Set.univ

/-- Definitional equality expanding `ConstrainedVariational.IsHolderGradHessGlobal`. -/
theorem isHolderGradHessGlobal_def (φ : E → ℝ) (α : ℝ) :
    IsHolderGradHessGlobal φ α = IsHolderGradHessOn φ α Set.univ := rfl

/-- $\alpha$-Hölder continuity of $\phi'$ and $\phi''$ on bounded balls $B(0, R)$. -/
def IsHolderGradHessBounded (φ : E → ℝ) (α : ℝ) : Prop :=
  ∀ R > 0, IsHolderGradHessOn φ α (Metric.ball 0 R)

/-- Definitional equality expanding `ConstrainedVariational.IsHolderGradHessBounded`. -/
theorem isHolderGradHessBounded_def (φ : E → ℝ) (α : ℝ) :
    IsHolderGradHessBounded φ α = ∀ R > 0, IsHolderGradHessOn φ α (Metric.ball 0 R) := rfl

/-- Local $\alpha$-Hölder continuity of $\phi'$ and $\phi''$ on $E$. -/
def IsHolderGradHessLocally (φ : E → ℝ) (α : ℝ) : Prop :=
  ∀ u : E, ∃ U : Set E, IsOpen U ∧ u ∈ U ∧ IsHolderGradHessOn φ α U

/-- Definitional equality expanding `ConstrainedVariational.IsHolderGradHessLocally`. -/
theorem isHolderGradHessLocally_def (φ : E → ℝ) (α : ℝ) :
    IsHolderGradHessLocally φ α =
      ∀ u : E, ∃ U : Set E, IsOpen U ∧ u ∈ U ∧ IsHolderGradHessOn φ α U := rfl

/-- Subset monotonicity for `ConstrainedVariational.IsHolderGradHessOn`. -/
theorem IsHolderGradHessOn.mono {φ : E → ℝ} {α : ℝ} {s₁ s₂ : Set E} (hsub : s₁ ⊆ s₂)
    (h : IsHolderGradHessOn φ α s₂) : IsHolderGradHessOn φ α s₁ := by
  obtain ⟨M, hM, hbound⟩ := h
  exact ⟨M, hM, fun u₁ hu₁ u₂ hu₂ ↦ hbound u₁ (hsub hu₁) u₂ (hsub hu₂)⟩

/-- Global $\alpha$-Hölder continuity implies $\alpha$-Hölder continuity on bounded balls. -/
theorem IsHolderGradHessGlobal.toBounded {φ : E → ℝ} {α : ℝ}
    (h : IsHolderGradHessGlobal φ α) : IsHolderGradHessBounded φ α :=
  fun _ _ ↦ h.mono (Set.subset_univ _)

/-- $\alpha$-Hölder continuity on bounded balls implies local $\alpha$-Hölder continuity. -/
theorem IsHolderGradHessBounded.toLocally {φ : E → ℝ} {α : ℝ}
    (h : IsHolderGradHessBounded φ α) : IsHolderGradHessLocally φ α := by
  intro u
  refine ⟨Metric.ball 0 (‖u‖ + 1), Metric.isOpen_ball, ?_, h (‖u‖ + 1) (by positivity)⟩
  simp [Metric.mem_ball]

end HolderRegularity

section CovariantHessian

variable {E H : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The pulled-back continuous bilinear form $(v, w) \mapsto \langle \iota v, \iota w \rangle_H$
on $E$. -/
noncomputable def pulledBackInner (ι : E →L[ℝ] H) : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun v ↦ ((innerSL ℝ (ι v)).comp ι).toLinearMap
      map_add' := fun v₁ v₂ ↦ by ext w; simp
      map_smul' := fun c v ↦ by ext w; simp }
    (‖ι‖ ^ 2)
    fun v w ↦ by
      change ‖⟪ι v, ι w⟫_ℝ‖ ≤ ‖ι‖ ^ 2 * ‖v‖ * ‖w‖
      calc ‖⟪ι v, ι w⟫_ℝ‖ ≤ ‖ι v‖ * ‖ι w‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖ι‖ * ‖v‖) * (‖ι‖ * ‖w‖) := mul_le_mul (ι.le_opNorm v) (ι.le_opNorm w)
            (norm_nonneg _) (by positivity)
        _ = ‖ι‖ ^ 2 * ‖v‖ * ‖w‖ := by ring

/-- Definitional equality expanding `ConstrainedVariational.pulledBackInner ι`. -/
theorem pulledBackInner_def (ι : E →L[ℝ] H) :
    pulledBackInner ι =
      LinearMap.mkContinuous₂
        { toFun := fun v ↦ ((innerSL ℝ (ι v)).comp ι).toLinearMap
          map_add' := fun v₁ v₂ ↦ by ext w; simp
          map_smul' := fun c v ↦ by ext w; simp }
        (‖ι‖ ^ 2)
        (fun v w ↦ by
          change ‖⟪ι v, ι w⟫_ℝ‖ ≤ ‖ι‖ ^ 2 * ‖v‖ * ‖w‖
          calc ‖⟪ι v, ι w⟫_ℝ‖ ≤ ‖ι v‖ * ‖ι w‖ := abs_real_inner_le_norm _ _
            _ ≤ (‖ι‖ * ‖v‖) * (‖ι‖ * ‖w‖) := mul_le_mul (ι.le_opNorm v) (ι.le_opNorm w)
                (norm_nonneg _) (by positivity)
            _ = ‖ι‖ ^ 2 * ‖v‖ * ‖w‖ := by ring) := rfl

/-- Pointwise evaluation formula for `ConstrainedVariational.pulledBackInner`. -/
@[simp, grind =]
theorem pulledBackInner_apply (ι : E →L[ℝ] H) (v w : E) :
    pulledBackInner ι v w = ⟪ι v, ι w⟫_ℝ := rfl

/-- Operator norm bound for `ConstrainedVariational.pulledBackInner`. -/
theorem norm_pulledBackInner_le (ι : E →L[ℝ] H) : ‖pulledBackInner ι‖ ≤ ‖ι‖ ^ 2 :=
  LinearMap.mkContinuous₂_norm_le _ (sq_nonneg _) _

/-- The continuous bilinear covariant Hessian
$D^2\phi(u)[v, w] = \phi''(u)[v, w] - \frac{\phi'(u) u}{\|\iota u\|_H^2}
\langle \iota v, \iota w \rangle_H$. -/
noncomputable def covariantHessian (ι : E →L[ℝ] H) (φ : E → ℝ) (u : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ φ) u - (fderiv ℝ φ u u / ‖ι u‖ ^ 2) • pulledBackInner ι

/-- Definitional equality expanding `ConstrainedVariational.covariantHessian ι φ u`. -/
theorem covariantHessian_def (ι : E →L[ℝ] H) (φ : E → ℝ) (u : E) :
    covariantHessian ι φ u =
      fderiv ℝ (fderiv ℝ φ) u - (fderiv ℝ φ u u / ‖ι u‖ ^ 2) • pulledBackInner ι := rfl

/-- Pointwise evaluation formula for `ConstrainedVariational.covariantHessian`. -/
@[simp, grind =]
theorem covariantHessian_apply (ι : E →L[ℝ] H) (φ : E → ℝ) (u v w : E) :
    covariantHessian ι φ u v w =
      fderiv ℝ (fderiv ℝ φ) u v w - (fderiv ℝ φ u u / ‖ι u‖ ^ 2) * ⟪ι v, ι w⟫_ℝ := by
  simp [covariantHessian_def, smul_eq_mul]

/-- Uniform bound $K \ge 1$ on $\|D^2\phi(u)\|$ and $\|\phi'(u)\|$ over $B(0, R) \cap S_\mu$
under bounded-ball $\alpha$-Hölder regularity (with $\alpha \ge 0$, $\mu > 0$, $R > 0$). -/
theorem exists_bound_covariantHessian_fderiv_of_isHolderGradHessBounded
    (ι : E →L[ℝ] H) {μ R α : ℝ} (hμ : 0 < μ) (hR : 0 < R) (hα : 0 ≤ α)
    {φ : E → ℝ} (hHol : IsHolderGradHessBounded φ α) :
    ∃ K ≥ 1, ∀ u ∈ Metric.ball 0 R ∩ constraintManifold ι μ,
      ‖covariantHessian ι φ u‖ ≤ K ∧ ‖fderiv ℝ φ u‖ ≤ K := by
  obtain ⟨M, hM, hbound⟩ := hHol R hR
  have h0_mem : (0 : E) ∈ Metric.ball (0 : E) R := Metric.mem_ball_self hR
  let K₁ : ℝ := ‖fderiv ℝ φ 0‖ + M * R ^ α
  let K₂ : ℝ := ‖fderiv ℝ (fderiv ℝ φ) 0‖ + M * R ^ α + (K₁ * R / μ) * ‖pulledBackInner ι‖
  refine ⟨max 1 (max K₁ K₂), le_max_left 1 _, fun u ⟨huR, huμ⟩ ↦ ?_⟩
  have hu_lt : ‖u‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using huR
  have hrpow : ‖u‖ ^ α ≤ R ^ α := Real.rpow_le_rpow (norm_nonneg u) hu_lt.le hα
  have hdiff := hbound u huR 0 h0_mem
  rw [sub_zero] at hdiff
  have hf1 : ‖fderiv ℝ φ u‖ ≤ K₁ := by
    calc ‖fderiv ℝ φ u‖ = ‖fderiv ℝ φ 0 + (fderiv ℝ φ u - fderiv ℝ φ 0)‖ := by rw [add_sub_cancel]
      _ ≤ ‖fderiv ℝ φ 0‖ + ‖fderiv ℝ φ u - fderiv ℝ φ 0‖ := norm_add_le _ _
      _ ≤ ‖fderiv ℝ φ 0‖ + M * ‖u‖ ^ α := by gcongr; exact hdiff.1
      _ ≤ ‖fderiv ℝ φ 0‖ + M * R ^ α := by gcongr
  have hf2 : ‖fderiv ℝ (fderiv ℝ φ) u‖ ≤ ‖fderiv ℝ (fderiv ℝ φ) 0‖ + M * R ^ α := by
    calc ‖fderiv ℝ (fderiv ℝ φ) u‖
        = ‖fderiv ℝ (fderiv ℝ φ) 0 + (fderiv ℝ (fderiv ℝ φ) u - fderiv ℝ (fderiv ℝ φ) 0)‖ := by
          rw [add_sub_cancel]
      _ ≤ ‖fderiv ℝ (fderiv ℝ φ) 0‖ + ‖fderiv ℝ (fderiv ℝ φ) u - fderiv ℝ (fderiv ℝ φ) 0‖ :=
          norm_add_le _ _
      _ ≤ ‖fderiv ℝ (fderiv ℝ φ) 0‖ + M * ‖u‖ ^ α := by gcongr; exact hdiff.2
      _ ≤ ‖fderiv ℝ (fderiv ℝ φ) 0‖ + M * R ^ α := by gcongr
  have hD2 : ‖covariantHessian ι φ u‖ ≤ K₂ := by
    rw [covariantHessian_def, (mem_constraintManifold_iff ι μ u).mp huμ]
    have hcoeff : |fderiv ℝ φ u u / μ| ≤ K₁ * R / μ := by
      rw [abs_div, abs_of_pos hμ]; gcongr
      calc |fderiv ℝ φ u u| = ‖fderiv ℝ φ u u‖ := rfl
        _ ≤ ‖fderiv ℝ φ u‖ * ‖u‖ := (fderiv ℝ φ u).le_opNorm u
        _ ≤ K₁ * R := mul_le_mul hf1 hu_lt.le (norm_nonneg u) (le_trans (norm_nonneg _) hf1)
    calc ‖fderiv ℝ (fderiv ℝ φ) u - (fderiv ℝ φ u u / μ) • pulledBackInner ι‖
        ≤ ‖fderiv ℝ (fderiv ℝ φ) u‖ + ‖(fderiv ℝ φ u u / μ) • pulledBackInner ι‖ :=
          norm_sub_le _ _
      _ = ‖fderiv ℝ (fderiv ℝ φ) u‖ + |fderiv ℝ φ u u / μ| * ‖pulledBackInner ι‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (‖fderiv ℝ (fderiv ℝ φ) 0‖ + M * R ^ α) + (K₁ * R / μ) * ‖pulledBackInner ι‖ := by
          gcongr
  exact ⟨hD2.trans ((le_max_right K₁ K₂).trans (le_max_right 1 _)),
    hf1.trans ((le_max_left K₁ K₂).trans (le_max_right 1 _))⟩

end CovariantHessian

section CovariantHessianSymm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Symmetry of `ConstrainedVariational.covariantHessian ι φ u` for any $C^2$ functional $\phi$. -/
theorem covariantHessian_symm (ι : E →L[ℝ] H) {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (u v w : E) :
    covariantHessian ι φ u v w = covariantHessian ι φ u w v := by
  simp only [covariantHessian_apply]
  have hsymm : fderiv ℝ (fderiv ℝ φ) u v w = fderiv ℝ (fderiv ℝ φ) u w v :=
    (hφ.contDiffAt.isSymmSndFDerivAt (by simp)) v w
  rw [hsymm, real_inner_comm]

end CovariantHessianSymm

/-! ### Extended approximate, constrained, and free Morse indices -/

section MorseIndices

variable {E H : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The approximate Morse index $\tilde{m}_\theta(u) \in \mathbb{N}_\infty$, defined as the
supremum of dimensions of subspaces $L \le T_u S_\mu$ on which
$D^2\phi(u)[v, v] < -\theta \|v\|_E^2$ for all nonzero $v \in L$. -/
noncomputable def approxMorseIndex (ι : E →L[ℝ] H) (φ : E → ℝ) (u : E) (θ : ℝ) : ℕ∞ :=
  Submodule.enatMorseIndex fun v : tangentSubspace ι u ↦
    covariantHessian ι φ u v v + θ * ‖(v : E)‖ ^ 2

/-- Definitional equality expanding `ConstrainedVariational.approxMorseIndex`. -/
theorem approxMorseIndex_def (ι : E →L[ℝ] H) (φ : E → ℝ) (u : E) (θ : ℝ) :
    approxMorseIndex ι φ u θ =
      Submodule.enatMorseIndex fun v : tangentSubspace ι u ↦
        covariantHessian ι φ u v v + θ * ‖(v : E)‖ ^ 2 := rfl

/-- The constrained Morse index $m(u) \in \mathbb{N}_\infty$ of $\phi|_{S_\mu}$ at $u$, defined as
the supremum of dimensions of subspaces $L \le T_u S_\mu$ on which $D^2\phi(u)$ is negative
definite. -/
noncomputable def morseIndex (ι : E →L[ℝ] H) (φ : E → ℝ) (u : E) : ℕ∞ :=
  Submodule.enatMorseIndex fun v : tangentSubspace ι u ↦ covariantHessian ι φ u v v

/-- Definitional equality expanding `ConstrainedVariational.morseIndex`. -/
theorem morseIndex_def (ι : E →L[ℝ] H) (φ : E → ℝ) (u : E) :
    morseIndex ι φ u =
      Submodule.enatMorseIndex fun v : tangentSubspace ι u ↦ covariantHessian ι φ u v v := rfl

/-- The free Morse index $m_f(u) \in \mathbb{N}_\infty$ at $u$, defined as the supremum of
dimensions of subspaces $L \le E$ on which $D^2\phi(u)$ is negative definite. -/
noncomputable def freeMorseIndex (ι : E →L[ℝ] H) (φ : E → ℝ) (u : E) : ℕ∞ :=
  Submodule.enatMorseIndex fun v : E ↦ covariantHessian ι φ u v v

/-- Definitional equality expanding `ConstrainedVariational.freeMorseIndex`. -/
theorem freeMorseIndex_def (ι : E →L[ℝ] H) (φ : E → ℝ) (u : E) :
    freeMorseIndex ι φ u = Submodule.enatMorseIndex fun v : E ↦ covariantHessian ι φ u v v := rfl

/-- At $\theta = 0$, `approxMorseIndex` coincides with `morseIndex`. -/
@[simp, grind =]
theorem approxMorseIndex_zero (ι : E →L[ℝ] H) (φ : E → ℝ) (u : E) :
    approxMorseIndex ι φ u 0 = morseIndex ι φ u := by
  simp [approxMorseIndex_def, morseIndex_def]

/-- Explicit upper-bound characterization of `approxMorseIndex` in terms of finite-dimensional
subspaces $W \le T_u S_\mu$. -/
theorem approxMorseIndex_le_iff (ι : E →L[ℝ] H) (φ : E → ℝ) (u : E) (θ : ℝ) (m : ℕ∞) :
    approxMorseIndex ι φ u θ ≤ m ↔
      ∀ (W : Submodule ℝ E) [FiniteDimensional ℝ W], W ≤ tangentSubspace ι u →
        (∀ w ∈ W, w ≠ 0 → covariantHessian ι φ u w w < -θ * ‖w‖ ^ 2) →
          (Module.finrank ℝ W : ℕ∞) ≤ m := by
  rw [approxMorseIndex_def, Submodule.enatMorseIndex_le_iff]
  constructor
  · intro h W _ hW_le hW_neg
    let W' : Submodule ℝ (tangentSubspace ι u) := W.comap (tangentSubspace ι u).subtype
    have hmap : W'.map (tangentSubspace ι u).subtype = W := by
      ext x
      simp only [W', Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hW_le hx⟩, hx, rfl⟩⟩
    have heq : W' ≃ₗ[ℝ] W :=
      (Submodule.equivMapOfInjective (tangentSubspace ι u).subtype Subtype.val_injective W').trans
        (LinearEquiv.ofEq _ _ hmap)
    have hW'_fd : FiniteDimensional ℝ W' := heq.symm.finiteDimensional
    have hW'_neg : W'.IsNegDefOn
        (fun v : tangentSubspace ι u ↦ covariantHessian ι φ u v v + θ * ‖(v : E)‖ ^ 2) := by
      intro v hv hv0
      have hvE : (v : E) ≠ 0 := fun h0 ↦ hv0 (Subtype.ext h0)
      linarith [hW_neg v hv hvE]
    rw [← heq.finrank_eq]; exact h W' hW'_neg
  · intro h Y _ hY_neg
    let W : Submodule ℝ E := Y.map (tangentSubspace ι u).subtype
    have hW_fd : FiniteDimensional ℝ W := Module.Finite.map Y (tangentSubspace ι u).subtype
    have hW_le : W ≤ tangentSubspace ι u := by rintro _ ⟨y, _, rfl⟩; exact y.2
    have hW_neg : ∀ w ∈ W, w ≠ 0 → covariantHessian ι φ u w w < -θ * ‖w‖ ^ 2 := by
      rintro _ ⟨y, hy, rfl⟩ hy0
      have hy' : y ≠ 0 := fun h0 ↦ hy0 (by simp [h0])
      have hlt := hY_neg y hy hy'
      simp only [Submodule.coe_subtype]; linarith
    have hrank : Module.finrank ℝ W = Module.finrank ℝ Y :=
      (Submodule.equivMapOfInjective
        (tangentSubspace ι u).subtype Subtype.val_injective Y).symm.finrank_eq
    rw [← hrank]; exact h W hW_le hW_neg

/-- Explicit upper-bound characterization of `morseIndex` in terms of finite-dimensional
subspaces $W \le T_u S_\mu$. -/
theorem morseIndex_le_iff (ι : E →L[ℝ] H) (φ : E → ℝ) (u : E) (m : ℕ∞) :
    morseIndex ι φ u ≤ m ↔
      ∀ (W : Submodule ℝ E) [FiniteDimensional ℝ W], W ≤ tangentSubspace ι u →
        (∀ w ∈ W, w ≠ 0 → covariantHessian ι φ u w w < 0) →
          (Module.finrank ℝ W : ℕ∞) ≤ m := by
  simpa using approxMorseIndex_le_iff ι φ u 0 m

/-- Explicit dimension consequence of `approxMorseIndex ι φ u θ ≤ 1`: any finite-dimensional
subspace $W \le T_u S_\mu$ on which $D^2\phi(u)[w, w] < -\theta \|w\|^2$ for all nonzero $w \in W$
has dimension at most $1$. -/
theorem finrank_le_one_of_approxMorseIndex_le_one {ι : E →L[ℝ] H} {φ : E → ℝ} {u : E} {θ : ℝ}
    (hm : approxMorseIndex ι φ u θ ≤ 1) {W : Submodule ℝ E} [FiniteDimensional ℝ W]
    (hW_le : W ≤ tangentSubspace ι u)
    (hW_neg : ∀ w ∈ W, w ≠ 0 → covariantHessian ι φ u w w < -θ * ‖w‖ ^ 2) :
    Module.finrank ℝ W ≤ 1 := by
  have hle := (approxMorseIndex_le_iff ι φ u θ 1).mp hm W hW_le hW_neg
  exact_mod_cast hle

/-- Antitonicity of `approxMorseIndex` in the threshold $\theta$: larger $\theta$ yields a smaller
approximate Morse index. -/
theorem approxMorseIndex_anti {ι : E →L[ℝ] H} {φ : E → ℝ} {u : E} {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) :
    approxMorseIndex ι φ u θ₂ ≤ approxMorseIndex ι φ u θ₁ := by
  rw [approxMorseIndex_le_iff]
  intro W _ hW_le hW_neg
  refine (approxMorseIndex_le_iff ι φ u θ₁ (approxMorseIndex ι φ u θ₁)).mp le_rfl W hW_le ?_
  intro w hw hw0
  have hlt := hW_neg w hw hw0
  have hle : -θ₂ * ‖w‖ ^ 2 ≤ -θ₁ * ‖w‖ ^ 2 := by
    have : 0 ≤ ‖w‖ ^ 2 := sq_nonneg ‖w‖
    nlinarith
  linarith

/-- For $\theta \ge 0$, the approximate Morse index is bounded above by the exact Morse index. -/
theorem approxMorseIndex_le_morseIndex {ι : E →L[ℝ] H} {φ : E → ℝ} {u : E} {θ : ℝ} (hθ : 0 ≤ θ) :
    approxMorseIndex ι φ u θ ≤ morseIndex ι φ u := by
  simpa using approxMorseIndex_anti (ι := ι) (φ := φ) (u := u) hθ

/-- Codimension-one comparison between the free and constrained Morse indices:
$m_f(u) \le m(u) + 1$. -/
theorem freeMorseIndex_le_morseIndex_add_one (ι : E →L[ℝ] H) (φ : E → ℝ) (u : E) :
    freeMorseIndex ι φ u ≤ morseIndex ι φ u + 1 :=
  Submodule.enatMorseIndex_le_ker_add_one
    (fun v : E ↦ covariantHessian ι φ u v v)
    ((innerSL ℝ (ι u)).comp ι).toLinearMap

end MorseIndices

/-! ### Homotopy-stable families -/

section HomotopyStable

variable {E H : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- A family $\mathcal{F}$ of subsets of $S_\mu$ is homotopy-stable of dimension $n$ with boundary
$B$ if there exist a compact $D \subseteq \mathbb{R}^n$, a closed subset $D_0 \subseteq D$, and a
continuous surjection $\eta_0 : D_0 \to B$ such that $\mathcal{F}$ consists of all images $f(D)$ of
continuous maps $f : D \to S_\mu$ agreeing with $\eta_0$ on $D_0$. -/
def HomotopyStableFamily (ι : E →L[ℝ] H) (μ : ℝ) (n : ℕ) (B : Set E) (F : Set (Set E)) : Prop :=
  ∃ (D D₀ : Set (EuclideanSpace ℝ (Fin n))) (η₀ : D₀ → E),
    IsCompact D ∧ IsClosed D₀ ∧ ∃ (hsub : D₀ ⊆ D), Continuous η₀ ∧ Set.range η₀ = B ∧
      F = {A : Set E | A ⊆ constraintManifold ι μ ∧
        ∃ f : D → E, Continuous f ∧ (∀ x : D, f x ∈ constraintManifold ι μ) ∧
          (∀ x : D₀, f ⟨x.1, hsub x.2⟩ = η₀ x) ∧ Set.range f = A}

/-- Definitional equality expanding `ConstrainedVariational.HomotopyStableFamily`. -/
theorem homotopyStableFamily_def (ι : E →L[ℝ] H) (μ : ℝ) (n : ℕ) (B : Set E) (F : Set (Set E)) :
    HomotopyStableFamily ι μ n B F =
      (∃ (D D₀ : Set (EuclideanSpace ℝ (Fin n))) (η₀ : D₀ → E),
        IsCompact D ∧ IsClosed D₀ ∧ ∃ (hsub : D₀ ⊆ D), Continuous η₀ ∧ Set.range η₀ = B ∧
          F = {A : Set E | A ⊆ constraintManifold ι μ ∧
            ∃ f : D → E, Continuous f ∧ (∀ x : D, f x ∈ constraintManifold ι μ) ∧
              (∀ x : D₀, f ⟨x.1, hsub x.2⟩ = η₀ x) ∧ Set.range f = A}) := rfl

/-- Every member $A \in \mathcal{F}$ of a homotopy-stable family is contained in $S_\mu$. -/
theorem HomotopyStableFamily.subset_constraintManifold {ι : E →L[ℝ] H} {μ : ℝ} {n : ℕ}
    {B : Set E} {F : Set (Set E)} (hF : HomotopyStableFamily ι μ n B F)
    {A : Set E} (hA : A ∈ F) : A ⊆ constraintManifold ι μ := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hF; exact hA.1

/-- Every member $A \in \mathcal{F}$ of a homotopy-stable family is compact in $E$. -/
theorem HomotopyStableFamily.isCompact_of_mem {ι : E →L[ℝ] H} {μ : ℝ} {n : ℕ}
    {B : Set E} {F : Set (Set E)} (hF : HomotopyStableFamily ι μ n B F)
    {A : Set E} (hA : A ∈ F) : IsCompact A := by
  obtain ⟨D, _, _, hD_comp, _, _, _, _, rfl⟩ := hF
  obtain ⟨_, f, hf_cont, _, _, rfl⟩ := hA
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD_comp
  exact isCompact_range hf_cont

/-- Every member $A \in \mathcal{F}$ of a homotopy-stable family contains the boundary $B$. -/
theorem HomotopyStableFamily.boundary_subset {ι : E →L[ℝ] H} {μ : ℝ} {n : ℕ}
    {B : Set E} {F : Set (Set E)} (hF : HomotopyStableFamily ι μ n B F)
    {A : Set E} (hA : A ∈ F) : B ⊆ A := by
  obtain ⟨D, D₀, η₀, _, _, hsub, _, rfl, rfl⟩ := hF
  obtain ⟨_, f, _, _, hbdry, rfl⟩ := hA
  rintro _ ⟨x, rfl⟩; exact ⟨⟨x.1, hsub x.2⟩, hbdry x⟩

end HomotopyStable

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section EuclideanWitness

/-- Concrete `[Nontrivial]` non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with $\iota =
\mathrm{id}$, unit sphere $S_1$, and $\phi(x) = x_0^2 - x_1^2$: verifies $C^2$ and global
$1$-Hölder regularity, membership of $e_0, e_1 \in S_1$, explicit covariant Hessians
$D^2\phi(e_0)[v, w] = -4 v_1 w_1$ and $D^2\phi(e_1)[v, w] = 4 v_0 w_0$, exact Morse indices
$m(e_0) = m_f(e_0) = \tilde{m}_1(e_0) = 1$ and $m(e_1) = m_f(e_1) = 0$, and the codimension-one
Morse index bounds. -/
theorem exists_euclideanSpace_fin_two_covariantHessian_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let ι : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    let φ : E → ℝ := fun x ↦ x 0 ^ 2 - x 1 ^ 2
    let e₀ : E := EuclideanSpace.single 0 1
    let e₁ : E := EuclideanSpace.single 1 1
    Nontrivial E ∧
    ContDiff ℝ 2 φ ∧
    IsHolderGradHessGlobal φ 1 ∧
    e₀ ∈ constraintManifold ι 1 ∧
    e₁ ∈ constraintManifold ι 1 ∧
    (∀ v w : E, covariantHessian ι φ e₀ v w = -4 * v 1 * w 1) ∧
    (∀ v w : E, covariantHessian ι φ e₁ v w = 4 * v 0 * w 0) ∧
    morseIndex ι φ e₀ = 1 ∧
    freeMorseIndex ι φ e₀ = 1 ∧
    approxMorseIndex ι φ e₀ 1 = 1 ∧
    morseIndex ι φ e₁ = 0 ∧
    freeMorseIndex ι φ e₁ = 0 ∧
    freeMorseIndex ι φ e₀ ≤ morseIndex ι φ e₀ + 1 ∧
    freeMorseIndex ι φ e₁ ≤ morseIndex ι φ e₁ + 1 := by
  intro E ι φ e₀ e₁
  let p₀ : E →L[ℝ] ℝ :=
    { toFun := fun x ↦ x 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0 }
  let p₁ : E →L[ℝ] ℝ :=
    { toFun := fun x ↦ x 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1 }
  let B : E →L[ℝ] E →L[ℝ] ℝ := (2 : ℝ) • p₀.smulRight p₀ - (2 : ℝ) • p₁.smulRight p₁
  have hB_apply : ∀ x v : E, B x v = 2 * x 0 * v 0 - 2 * x 1 * v 1 := fun x v ↦ by
    change 2 * (x 0 * v 0) - 2 * (x 1 * v 1) = _; ring
  have hsq_deriv : ∀ (p : E →L[ℝ] ℝ) (x : E),
      HasFDerivAt (fun y : E ↦ p y * p y) ((2 : ℝ) • p.smulRight p x) x := fun p x ↦ by
    have hmul : HasFDerivAt (fun y : E ↦ p y * p y) (p x • p + p x • p) x :=
      (p.hasFDerivAt (x := x)).mul (p.hasFDerivAt (x := x))
    have heq : p x • p + p x • p = (2 : ℝ) • p.smulRight p x := by
      ext v; simp [smul_eq_mul]; ring
    rwa [heq] at hmul
  have hfderiv : ∀ x : E, fderiv ℝ φ x = B x := fun x ↦ by
    have hφ_eq : φ = fun y : E ↦ p₀ y * p₀ y - p₁ y * p₁ y :=
      funext fun y ↦ by change y 0 ^ 2 - y 1 ^ 2 = y 0 * y 0 - y 1 * y 1; ring
    rw [hφ_eq]; exact ((hsq_deriv p₀ x).sub (hsq_deriv p₁ x)).fderiv
  have hfderiv2 : ∀ x : E, fderiv ℝ (fderiv ℝ φ) x = B := fun x ↦ by
    have hfn : fderiv ℝ φ = ⇑B := funext hfderiv; rw [hfn]; exact B.hasFDerivAt.fderiv
  have hφ_c2 : ContDiff ℝ 2 φ := (p₀.contDiff.pow 2).sub (p₁.contDiff.pow 2)
  have hφ_hol : IsHolderGradHessGlobal φ 1 := by
    refine ⟨‖B‖ + 1, by positivity, fun u₁ _ u₂ _ ↦ ⟨?_, ?_⟩⟩
    · rw [hfderiv, hfderiv, ← map_sub, Real.rpow_one]
      exact (B.le_opNorm (u₁ - u₂)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    · rw [hfderiv2, hfderiv2, sub_self, norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) 1)
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have he₀_1 : e₀ 1 = 0 := by simp [e₀]
  have he₁_0 : e₁ 0 = 0 := by simp [e₁]
  have he₁_1 : e₁ 1 = 1 := by simp [e₁]
  have he₀_norm_sq : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [he₀_0, he₀_1]
  have he₁_norm_sq : ‖e₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [he₁_0, he₁_1]
  have he₀_mem : e₀ ∈ constraintManifold ι 1 := by
    simpa [mem_constraintManifold_iff, ι] using he₀_norm_sq
  have he₁_mem : e₁ ∈ constraintManifold ι 1 := by
    simpa [mem_constraintManifold_iff, ι] using he₁_norm_sq
  have hinner_eval : ∀ v w : E, ⟪v, w⟫_ℝ = v 0 * w 0 + v 1 * w 1 := fun v w ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring
  have hD2_e₀ : ∀ v w : E, covariantHessian ι φ e₀ v w = -4 * v 1 * w 1 := fun v w ↦ by
    rw [covariantHessian_apply, hfderiv2, hfderiv, hB_apply, hB_apply]
    simp only [ι, ContinuousLinearMap.id_apply, he₀_norm_sq, div_one, hinner_eval]
    rw [he₀_0, he₀_1]; ring
  have hD2_e₁ : ∀ v w : E, covariantHessian ι φ e₁ v w = 4 * v 0 * w 0 := fun v w ↦ by
    rw [covariantHessian_apply, hfderiv2, hfderiv, hB_apply, hB_apply]
    simp only [ι, ContinuousLinearMap.id_apply, he₁_norm_sq, div_one, hinner_eval]
    rw [he₁_0, he₁_1]; ring
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by have h1 := he₁_1; rw [h0] at h1; simp at h1
  have he₁_tan : e₁ ∈ tangentSubspace ι e₀ := by
    rw [mem_tangentSubspace_iff]
    simp only [ι, ContinuousLinearMap.id_apply, hinner_eval, he₀_0, he₀_1, he₁_0, he₁_1]; ring
  let te₁ : tangentSubspace ι e₀ := ⟨e₁, he₁_tan⟩
  have hte₁_ne : te₁ ≠ 0 := fun h0 ↦ he₁_ne (congrArg Subtype.val h0)
  have hm_e₀_ge : 1 ≤ morseIndex ι φ e₀ := by
    rw [morseIndex_def]
    refine Submodule.one_le_enatMorseIndex_of_neg (u := te₁) (fun r _ ↦ ?_) hte₁_ne ?_
    · change covariantHessian ι φ e₀ (r • e₁) (r • e₁) =
        r ^ 2 * covariantHessian ι φ e₀ e₁ e₁
      rw [hD2_e₀, hD2_e₀]; have hs : (r • e₁) 1 = r * e₁ 1 := rfl; rw [hs, he₁_1]; ring
    · change covariantHessian ι φ e₀ e₁ e₁ < 0; rw [hD2_e₀, he₁_1]; norm_num
  have hm_e₀_le : morseIndex ι φ e₀ ≤ 1 := by
    rw [morseIndex_le_iff]
    intro W _ hW_le _
    have hinj : Function.Injective (p₁.toLinearMap.comp W.subtype) := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      have hw0 : (w : E) 0 = 0 := by
        have hmem := (mem_tangentSubspace_iff ι e₀ w).mp (hW_le w.2)
        simp only [ι, ContinuousLinearMap.id_apply, hinner_eval, he₀_0, he₀_1,
          one_mul, zero_mul, add_zero] at hmem
        exact hmem
      have hw1 : (w : E) 1 = 0 := hw
      apply Subtype.ext; ext i; fin_cases i <;> simp [hw0, hw1]
    have hfin := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_self] at hfin; exact_mod_cast hfin
  have hm_e₀ : morseIndex ι φ e₀ = 1 := le_antisymm hm_e₀_le hm_e₀_ge
  have hmf_e₀ : freeMorseIndex ι φ e₀ = 1 := by
    rw [freeMorseIndex_def]
    refine Submodule.enatMorseIndex_eq_one_of_neg_and_nonneg_on_ker (u := e₁) (fun r _ ↦ ?_)
      he₁_ne ?_ p₁.toLinearMap ?_
    · rw [hD2_e₀, hD2_e₀]; have hs : (r • e₁) 1 = r * e₁ 1 := rfl; rw [hs, he₁_1]; ring
    · rw [hD2_e₀, he₁_1]; norm_num
    · intro ψ hψ _; have hψ1 : ψ 1 = 0 := hψ; rw [hD2_e₀, hψ1]; norm_num
  have ha_e₀_ge : 1 ≤ approxMorseIndex ι φ e₀ 1 := by
    rw [approxMorseIndex_def]
    refine Submodule.one_le_enatMorseIndex_of_neg (u := te₁) (fun r _ ↦ ?_) hte₁_ne ?_
    · change covariantHessian ι φ e₀ (r • e₁) (r • e₁) + 1 * ‖r • e₁‖ ^ 2 =
        r ^ 2 * (covariantHessian ι φ e₀ e₁ e₁ + 1 * ‖e₁‖ ^ 2)
      rw [hD2_e₀, hD2_e₀, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he₁_norm_sq]
      have hs : (r • e₁) 1 = r * e₁ 1 := rfl; rw [hs, he₁_1]; ring
    · change covariantHessian ι φ e₀ e₁ e₁ + 1 * ‖e₁‖ ^ 2 < 0
      rw [hD2_e₀, he₁_1]; nlinarith [he₁_norm_sq]
  have ha_e₀ : approxMorseIndex ι φ e₀ 1 = 1 :=
    le_antisymm ((approxMorseIndex_le_morseIndex zero_le_one).trans_eq hm_e₀) ha_e₀_ge
  have hm_e₁ : morseIndex ι φ e₁ = 0 := by
    rw [morseIndex_def]
    exact Submodule.enatMorseIndex_eq_zero_of_nonneg fun v _ ↦ by
      rw [hD2_e₁]; nlinarith [sq_nonneg ((v : E) 0)]
  have hmf_e₁ : freeMorseIndex ι φ e₁ = 0 := by
    rw [freeMorseIndex_def]
    exact Submodule.enatMorseIndex_eq_zero_of_nonneg fun v _ ↦ by
      rw [hD2_e₁]; nlinarith [sq_nonneg (v 0)]
  exact ⟨inferInstance, hφ_c2, hφ_hol, he₀_mem, he₁_mem, hD2_e₀, hD2_e₁, hm_e₀, hmf_e₀,
    ha_e₀, hm_e₁, hmf_e₁, freeMorseIndex_le_morseIndex_add_one ι φ e₀,
    freeMorseIndex_le_morseIndex_add_one ι φ e₁⟩

end EuclideanWitness

end ConstrainedVariational
