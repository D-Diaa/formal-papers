module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Orthonormal.SpanProjection

/-!
# Spectral Shaping, Effective Condition Numbers, and Empirical Gram Alignment

This module develops the finite-dimensional real Hilbert-space theory of spectral functional
calculus for self-adjoint operators, trace-normalized power-weighted descent shaping, effective
nonzero-mode spectral condition numbers and their asymptotic shaping limits, and empirical Gram
covariance top-subspace alignment.

## Main definitions

- `PaperLib.Optimization.spectralMap`: basis-independent spectral functional calculus.
- `PaperLib.Optimization.powerShapingWeight`, `PaperLib.Optimization.powerShapingOp`:
  power-weighted descent shaping.
- `PaperLib.Optimization.activeModes`, `PaperLib.Optimization.effectiveCondNumber`: active
  spectral modes and effective condition number.
- `PaperLib.Optimization.powerRegShaper`, `PaperLib.Optimization.invSatShaper`: regularized
  power and inverse-saturation spectral shapers.
- `PaperLib.Optimization.empiricalGram`: empirical Gram covariance operator.

## Main results

- `PaperLib.Optimization.eq_spectralMap_iff`,
  `PaperLib.Optimization.spectralMap_eq_sum_of_orthonormalBasis`,
  `PaperLib.Optimization.isSelfAdjoint_spectralMap`,
  `PaperLib.Optimization.rayleigh_spectralMap_mem_Icc`,
  `PaperLib.Optimization.norm_spectralMap_le`, `PaperLib.Optimization.trace_spectralMap`,
  `PaperLib.Optimization.spectralMap_comp`: uniqueness, eigenbasis invariance, bounds, trace,
  and composition for `PaperLib.Optimization.spectralMap`.
- `PaperLib.Optimization.powerShapingWeight_le_one`,
  `PaperLib.Optimization.sum_powerShapingWeight`,
  `PaperLib.Optimization.isSelfAdjoint_powerShapingOp`,
  `PaperLib.Optimization.inner_powerShapingOp_nonneg`,
  `PaperLib.Optimization.inner_powerShapingOp_le_norm_sq`,
  `PaperLib.Optimization.trace_powerShapingOp`,
  `PaperLib.Optimization.hasGradientAt_half_inner_self`,
  `PaperLib.Optimization.inner_powerShaping_iter_eq_prod`: unit-trace PSD descent shaping and
  multi-step modal amplification product formula.
- `PaperLib.Optimization.one_le_effectiveCondNumber`,
  `PaperLib.Optimization.effectiveCondNumber_eq_one_iff`,
  `PaperLib.Optimization.effectiveCondNumber_shaped_le_div`,
  `PaperLib.Optimization.tendsto_effectiveCondNumber_powerRegShaper`,
  `PaperLib.Optimization.tendsto_effectiveCondNumber_powerRegShaper_one_iff`,
  `PaperLib.Optimization.not_tendsto_effectiveCondNumber_powerRegShaper_one`,
  `PaperLib.Optimization.invSatShaper_pos`, `PaperLib.Optimization.invSatShaper_mem_Ioc`,
  `PaperLib.Optimization.tendsto_effectiveCondNumber_invSatShaper`: effective condition number
  bounds and asymptotic shaping limits.
- `PaperLib.Optimization.inner_empiricalGram_eq_sum`,
  `PaperLib.Optimization.isSelfAdjoint_empiricalGram`,
  `PaperLib.Optimization.trace_empiricalGram`,
  `PaperLib.Optimization.norm_starProjection_orthogonal_empiricalGram_le`,
  `PaperLib.Optimization.sub_sum_le_norm_starProjection_empiricalGram`,
  `PaperLib.Optimization.norm_starProjection_empiricalGram_eq_of_activeModes_subset`,
  `PaperLib.Optimization.mem_span_empiricalGram_of_activeModes_subset`,
  `PaperLib.Optimization.eigenvalues_empiricalGram_eq_zero_of_card_le`,
  `PaperLib.Optimization.norm_starProjection_topModes_empiricalGram_eq_of_card_le`,
  `PaperLib.Optimization.mem_span_topModes_empiricalGram_of_card_le`: empirical Gram
  residual bounds and top-mode subspace alignment.

## References

- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  doi:10.1017/cbo9781139020411.
- Yu. Nesterov, *Introductory Lectures on Convex Optimization*, Applied Optimization 87, Springer,
  2004, doi:10.1007/978-1-4419-8853-9.
-/

public section

open scoped InnerProductSpace Topology

namespace PaperLib.Optimization

/-! ### Spectral functional calculus for self-adjoint operators -/

section SpectralMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Spectral functional calculus of a self-adjoint bounded linear operator `H : E →L[ℝ] E` on a
finite-dimensional real Hilbert space: `spectralMap H hH φ` acts on each `λ`-eigenspace by `φ λ`. -/
noncomputable def spectralMap (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (φ : ℝ → ℝ) : E →L[ℝ] E :=
  ∑ i, φ (hH.isSymmetric.eigenvalues rfl i) • InnerProductSpace.rankOne ℝ
    (hH.isSymmetric.eigenvectorBasis rfl i) (hH.isSymmetric.eigenvectorBasis rfl i)

/-- Definitional unfolding of `spectralMap` along `hH.isSymmetric.eigenvectorBasis rfl`. -/
theorem spectralMap_def (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (φ : ℝ → ℝ) :
    spectralMap H hH φ = ∑ i, φ (hH.isSymmetric.eigenvalues rfl i) • InnerProductSpace.rankOne ℝ
      (hH.isSymmetric.eigenvectorBasis rfl i) (hH.isSymmetric.eigenvectorBasis rfl i) := by rfl

/-- Pointwise expansion of `spectralMap H hH φ x` in the ordered eigenbasis of `H`. -/
theorem spectralMap_apply (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (φ : ℝ → ℝ) (x : E) :
    spectralMap H hH φ x = ∑ i, (φ (hH.isSymmetric.eigenvalues rfl i) *
      ⟪hH.isSymmetric.eigenvectorBasis rfl i, x⟫_ℝ) • hH.isSymmetric.eigenvectorBasis rfl i := by
  simp [spectralMap_def, smul_smul]

/-- Eigenvector action: if `H w = c • w`, then `spectralMap H hH φ w = φ c • w`. -/
theorem spectralMap_apply_of_eigenvalue (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (φ : ℝ → ℝ)
    {w : E} {c : ℝ} (hw : H w = c • w) : spectralMap H hH φ w = φ c • w := by
  rw [spectralMap_apply]; set b := hH.isSymmetric.eigenvectorBasis rfl
  set lam := hH.isSymmetric.eigenvalues rfl
  have hterm : ∀ k, (φ (lam k) * ⟪b k, w⟫_ℝ) • b k = φ c • (⟪b k, w⟫_ℝ • b k) := fun k ↦ by
    have hbk : H (b k) = lam k • b k := hH.isSymmetric.apply_eigenvectorBasis rfl k
    have hsym : ⟪H (b k), w⟫_ℝ = ⟪b k, H w⟫_ℝ := hH.isSymmetric (b k) w
    rw [hbk, hw, real_inner_smul_left, real_inner_smul_right] at hsym
    rcases mul_eq_zero.mp (by linarith : (lam k - c) * ⟪b k, w⟫_ℝ = 0) with hlam | horth
    · rw [sub_eq_zero.mp hlam, smul_smul]
    · rw [horth, mul_zero, zero_smul, smul_zero]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.smul_sum, b.sum_repr' w]

/-- Basis-independence of `spectralMap`: for any orthonormal eigenbasis `(v, μ)` of `H`,
`spectralMap H hH φ x = ∑ i, (φ (μ i) * ⟪v i, x⟫_ℝ) • v i`. -/
theorem spectralMap_apply_of_orthonormalBasis {ι : Type*} [Fintype ι]
    (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (φ : ℝ → ℝ)
    (v : OrthonormalBasis ι ℝ E) (μ : ι → ℝ) (hv : ∀ i, H (v i) = μ i • v i) (x : E) :
    spectralMap H hH φ x = ∑ i, (φ (μ i) * ⟪v i, x⟫_ℝ) • v i := by
  conv_lhs => rw [← v.sum_repr' x]
  rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, spectralMap_apply_of_eigenvalue H hH φ (hv i), smul_smul, mul_comm]

/-- Operator-level basis-independence of `spectralMap` over any orthonormal eigenbasis `(v, μ)`. -/
theorem spectralMap_eq_sum_of_orthonormalBasis {ι : Type*} [Fintype ι]
    (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (φ : ℝ → ℝ)
    (v : OrthonormalBasis ι ℝ E) (μ : ι → ℝ) (hv : ∀ i, H (v i) = μ i • v i) :
    spectralMap H hH φ = ∑ i, φ (μ i) • InnerProductSpace.rankOne ℝ (v i) (v i) := by
  ext x; rw [spectralMap_apply_of_orthonormalBasis H hH φ v μ hv x, sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_smul]

/-- Uniqueness of `spectralMap H hH φ` via its action on all eigenvectors of `H`. -/
theorem eq_spectralMap_iff (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (φ : ℝ → ℝ) {S : E →L[ℝ] E} :
    S = spectralMap H hH φ ↔ ∀ (c : ℝ) (w : E), H w = c • w → S w = φ c • w := by
  refine ⟨fun h c w hw ↦ h ▸ spectralMap_apply_of_eigenvalue H hH φ hw, fun h ↦ ?_⟩
  set b := hH.isSymmetric.eigenvectorBasis rfl; ext x
  conv_lhs => rw [← b.sum_repr' x]
  conv_rhs => rw [← b.sum_repr' x]
  simp only [map_sum, map_smul]; refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  have hbi := hH.isSymmetric.apply_eigenvectorBasis rfl i
  rw [h _ _ hbi, spectralMap_apply_of_eigenvalue H hH φ hbi]

/-- Applying `spectralMap` to `id` recovers `H`. -/
@[simp, grind =] theorem spectralMap_id (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) :
    spectralMap H hH id = H := ((eq_spectralMap_iff H hH id).mpr fun _ _ hw ↦ hw).symm

/-- Applying `spectralMap` to `fun _ ↦ c` yields `c • ContinuousLinearMap.id ℝ E`. -/
@[simp] theorem spectralMap_const (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (c : ℝ) :
    spectralMap H hH (fun _ ↦ c) = c • ContinuousLinearMap.id ℝ E :=
  ((eq_spectralMap_iff H hH (fun _ ↦ c)).mpr fun _ _ _ ↦ rfl).symm

/-- Applying `spectralMap` to `0` yields the zero operator. -/
@[simp, grind =] theorem spectralMap_zero (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) :
    spectralMap H hH 0 = 0 := ((eq_spectralMap_iff H hH 0).mpr fun _ _ _ ↦ by simp).symm

/-- Additivity of `spectralMap` in the scalar shaping function. -/
theorem spectralMap_add (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (φ ψ : ℝ → ℝ) :
    spectralMap H hH (fun t ↦ φ t + ψ t) = spectralMap H hH φ + spectralMap H hH ψ :=
  ((eq_spectralMap_iff H hH (fun t ↦ φ t + ψ t)).mpr fun _ _ hw ↦ by
    rw [add_apply, spectralMap_apply_of_eigenvalue H hH φ hw,
      spectralMap_apply_of_eigenvalue H hH ψ hw, add_smul]).symm

/-- Scalar homogeneity of `spectralMap` in the shaping function. -/
theorem spectralMap_smul (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (a : ℝ) (φ : ℝ → ℝ) :
    spectralMap H hH (fun t ↦ a * φ t) = a • spectralMap H hH φ :=
  ((eq_spectralMap_iff H hH (fun t ↦ a * φ t)).mpr fun _ _ hw ↦ by
    rw [smul_apply, spectralMap_apply_of_eigenvalue H hH φ hw, smul_smul]).symm

/-- Multiplicative composition law: `(spectralMap H hH φ).comp (spectralMap H hH ψ)` equals
`spectralMap H hH (fun t ↦ φ t * ψ t)`. -/
theorem spectralMap_comp (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (φ ψ : ℝ → ℝ) :
    (spectralMap H hH φ).comp (spectralMap H hH ψ) = spectralMap H hH (fun t ↦ φ t * ψ t) :=
  (eq_spectralMap_iff H hH (fun t ↦ φ t * ψ t)).mpr fun _ _ hw ↦ by
    rw [ContinuousLinearMap.comp_apply, spectralMap_apply_of_eigenvalue H hH ψ hw, map_smul,
      spectralMap_apply_of_eigenvalue H hH φ hw, smul_smul, mul_comm]

/-- Right composition of `spectralMap H hH φ` with `H` multiplies the shaping profile by `t`. -/
theorem spectralMap_comp_self (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (φ : ℝ → ℝ) :
    (spectralMap H hH φ).comp H = spectralMap H hH (fun t ↦ φ t * t) :=
  (eq_spectralMap_iff H hH (fun t ↦ φ t * t)).mpr fun _ _ hw ↦ by
    rw [ContinuousLinearMap.comp_apply, hw, map_smul, spectralMap_apply_of_eigenvalue H hH φ hw,
      smul_smul, mul_comm]

/-- Left composition of `H` with `spectralMap H hH φ` multiplies the shaping profile by `t`. -/
theorem self_comp_spectralMap (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (φ : ℝ → ℝ) :
    H.comp (spectralMap H hH φ) = spectralMap H hH (fun t ↦ t * φ t) :=
  (eq_spectralMap_iff H hH (fun t ↦ t * φ t)).mpr fun _ _ hw ↦ by
    rw [ContinuousLinearMap.comp_apply, spectralMap_apply_of_eigenvalue H hH φ hw, map_smul, hw,
      smul_smul, mul_comm]

/-- Every operator `spectralMap H hH φ` for `φ : ℝ → ℝ` is self-adjoint. -/
theorem isSelfAdjoint_spectralMap (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (φ : ℝ → ℝ) :
    IsSelfAdjoint (spectralMap H hH φ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
  simp only [ContinuousLinearMap.coe_coe, spectralMap_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [real_inner_comm x _]; ring

/-- Quadratic-form expansion of `spectralMap H hH φ` in any orthonormal eigenbasis `(v, μ)`. -/
theorem inner_spectralMap_eq_sum_of_orthonormalBasis {ι : Type*} [Fintype ι]
    (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (φ : ℝ → ℝ)
    (v : OrthonormalBasis ι ℝ E) (μ : ι → ℝ) (hv : ∀ i, H (v i) = μ i • v i) (x : E) :
    ⟪x, spectralMap H hH φ x⟫_ℝ = ∑ i, φ (μ i) * ⟪v i, x⟫_ℝ ^ 2 := by
  rw [spectralMap_apply_of_orthonormalBasis H hH φ v μ hv x, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [real_inner_smul_right, real_inner_comm]; ring

/-- Squared-norm expansion of `spectralMap H hH φ x` in any orthonormal eigenbasis `(v, μ)`. -/
theorem norm_spectralMap_apply_sq_eq_sum_of_orthonormalBasis {ι : Type*} [Fintype ι]
    (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (φ : ℝ → ℝ)
    (v : OrthonormalBasis ι ℝ E) (μ : ι → ℝ) (hv : ∀ i, H (v i) = μ i • v i) (x : E) :
    ‖spectralMap H hH φ x‖ ^ 2 = ∑ i, φ (μ i) ^ 2 * ⟪v i, x⟫_ℝ ^ 2 := by
  have hsym : ⟪spectralMap H hH φ x, spectralMap H hH φ x⟫_ℝ =
      ⟪x, spectralMap H hH φ (spectralMap H hH φ x)⟫_ℝ :=
    (isSelfAdjoint_spectralMap H hH φ).isSymmetric x (spectralMap H hH φ x)
  rw [← real_inner_self_eq_norm_sq, hsym, ← ContinuousLinearMap.comp_apply, spectralMap_comp,
    inner_spectralMap_eq_sum_of_orthonormalBasis H hH (fun t ↦ φ t * φ t) v μ hv x]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma norm_sq_eq_sum_eigenbasis (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (x : E) :
    ‖x‖ ^ 2 = ∑ i, ⟪hH.isSymmetric.eigenvectorBasis rfl i, x⟫_ℝ ^ 2 := by
  simpa [real_inner_self_eq_norm_sq] using inner_spectralMap_eq_sum_of_orthonormalBasis H hH
    (fun _ ↦ 1) (hH.isSymmetric.eigenvectorBasis rfl) (hH.isSymmetric.eigenvalues rfl)
    (hH.isSymmetric.apply_eigenvectorBasis rfl) x

/-- If `φ` is everywhere nonnegative, then `spectralMap H hH φ` is positive semidefinite. -/
theorem inner_spectralMap_nonneg (H : E →L[ℝ] E) (hH : IsSelfAdjoint H)
    {φ : ℝ → ℝ} (hφ : ∀ t, 0 ≤ φ t) (x : E) : 0 ≤ ⟪x, spectralMap H hH φ x⟫_ℝ := by
  rw [inner_spectralMap_eq_sum_of_orthonormalBasis H hH φ (hH.isSymmetric.eigenvectorBasis rfl)
    (hH.isSymmetric.eigenvalues rfl) (hH.isSymmetric.apply_eigenvectorBasis rfl) x]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hφ _) (sq_nonneg _)

/-- Rayleigh-quotient interval enclosure when `∀ t, φ t ∈ Set.Icc a b`. -/
theorem rayleigh_spectralMap_mem_Icc (H : E →L[ℝ] E) (hH : IsSelfAdjoint H)
    {φ : ℝ → ℝ} {a b : ℝ} (hφ : ∀ t, φ t ∈ Set.Icc a b) (x : E) :
    a * ‖x‖ ^ 2 ≤ ⟪x, spectralMap H hH φ x⟫_ℝ ∧ ⟪x, spectralMap H hH φ x⟫_ℝ ≤ b * ‖x‖ ^ 2 := by
  rw [norm_sq_eq_sum_eigenbasis H hH x, Finset.mul_sum, Finset.mul_sum,
    inner_spectralMap_eq_sum_of_orthonormalBasis H hH φ (hH.isSymmetric.eigenvectorBasis rfl)
      (hH.isSymmetric.eigenvalues rfl) (hH.isSymmetric.apply_eigenvectorBasis rfl) x]
  exact ⟨Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right (hφ _).1 (sq_nonneg _),
    Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right (hφ _).2 (sq_nonneg _)⟩

/-- Operator-norm bound: if `∀ t, |φ t| ≤ M` and `0 ≤ M`, then `‖spectralMap H hH φ‖ ≤ M`. -/
theorem norm_spectralMap_le (H : E →L[ℝ] E) (hH : IsSelfAdjoint H)
    {φ : ℝ → ℝ} {M : ℝ} (hφ : ∀ t, |φ t| ≤ M) (hM : 0 ≤ M) : ‖spectralMap H hH φ‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦
    (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg x)) two_ne_zero).mp ?_
  rw [norm_spectralMap_apply_sq_eq_sum_of_orthonormalBasis H hH φ
    (hH.isSymmetric.eigenvectorBasis rfl) (hH.isSymmetric.eigenvalues rfl)
    (hH.isSymmetric.apply_eigenvectorBasis rfl) x, mul_pow, norm_sq_eq_sum_eigenbasis H hH x]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hφ _) 2

/-- Trace formula: in any orthonormal eigenbasis `(v, μ)` of `H`,
`LinearMap.trace ℝ E (spectralMap H hH φ).toLinearMap = ∑ i, φ (μ i)`. -/
theorem trace_spectralMap {ι : Type*} [Fintype ι]
    (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (φ : ℝ → ℝ)
    (v : OrthonormalBasis ι ℝ E) (μ : ι → ℝ) (hv : ∀ i, H (v i) = μ i • v i) :
    LinearMap.trace ℝ E (spectralMap H hH φ).toLinearMap = ∑ i, φ (μ i) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ v.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    ContinuousLinearMap.coe_coe, spectralMap_apply_of_eigenvalue H hH φ (hv i),
    ← OrthonormalBasis.coe_toBasis, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
    smul_eq_mul, mul_one, Finsupp.single_eq_same]

end SpectralMap

/-! ### Power-weighted descent shaping -/

section PowerShapingWeights
variable {ι : Type*} [Fintype ι]

/-- Normalized `p`-power spectral weight `|μ i| ^ p / ∑ j, |μ j| ^ p` for mode `i`. -/
noncomputable def powerShapingWeight (p : ℝ) (μ : ι → ℝ) (i : ι) : ℝ := |μ i| ^ p / ∑ j, |μ j| ^ p

/-- Definitional unfolding of `powerShapingWeight`. -/
theorem powerShapingWeight_def (p : ℝ) (μ : ι → ℝ) (i : ι) :
    powerShapingWeight p μ i = |μ i| ^ p / ∑ j, |μ j| ^ p := by rfl

/-- Every power-shaping weight is nonnegative. -/
theorem powerShapingWeight_nonneg (p : ℝ) (μ : ι → ℝ) (i : ι) : 0 ≤ powerShapingWeight p μ i :=
  div_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)

/-- Every power-shaping weight is at most `1`. -/
theorem powerShapingWeight_le_one (p : ℝ) (μ : ι → ℝ) (i : ι) : powerShapingWeight p μ i ≤ 1 :=
  div_le_one_of_le₀
    (Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ i))
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)

/-- Whenever `μ` has at least one nonzero entry, `0 < ∑ j, |μ j| ^ p` for every `p : ℝ`. -/
theorem sum_abs_rpow_pos_of_exists_ne_zero (p : ℝ) {μ : ι → ℝ} (hμ : ∃ j, μ j ≠ 0) :
    0 < ∑ j, |μ j| ^ p := by
  obtain ⟨j₀, hj₀⟩ := hμ; exact lt_of_lt_of_le (Real.rpow_pos_of_pos (abs_pos.mpr hj₀) p)
    (Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ j₀))

/-- Simplex normalization: when `0 < ∑ j, |μ j| ^ p`, `∑ i, powerShapingWeight p μ i = 1`. -/
theorem sum_powerShapingWeight (p : ℝ) {μ : ι → ℝ} (hpos : 0 < ∑ j, |μ j| ^ p) :
    ∑ i, powerShapingWeight p μ i = 1 := by
  simp only [powerShapingWeight_def, ← Finset.sum_div]; exact div_self hpos.ne'

/-- Weak monotonicity of `powerShapingWeight` in `|μ|` when `0 ≤ p`. -/
theorem powerShapingWeight_le_powerShapingWeight {p : ℝ} (hp : 0 ≤ p) (μ : ι → ℝ) {i j : ι}
    (hle : |μ i| ≤ |μ j|) : powerShapingWeight p μ i ≤ powerShapingWeight p μ j :=
  div_le_div_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hle hp)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)

/-- Strict monotonicity of `powerShapingWeight` in `|μ|` when `0 < p`. -/
theorem powerShapingWeight_lt_powerShapingWeight {p : ℝ} (hp : 0 < p) (μ : ι → ℝ) {i j : ι}
    (hlt : |μ i| < |μ j|) : powerShapingWeight p μ i < powerShapingWeight p μ j := by
  have hμj : μ j ≠ 0 := fun h0 ↦ (not_lt_of_ge (abs_nonneg (μ i))) (by simpa [h0] using hlt)
  exact div_lt_div_of_pos_right (Real.rpow_lt_rpow (abs_nonneg _) hlt hp)
    (sum_abs_rpow_pos_of_exists_ne_zero p ⟨j, hμj⟩)

end PowerShapingWeights

section EigenvalueNeZero
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An operator diagonalized by a finite orthonormal basis `v` is nonzero iff `∃ i, μ i ≠ 0`. -/
theorem exists_eigenvalue_ne_zero_iff {ι : Type*} [Fintype ι]
    (H : E →L[ℝ] E) (v : OrthonormalBasis ι ℝ E) (μ : ι → ℝ) (hv : ∀ i, H (v i) = μ i • v i) :
    (∃ i, μ i ≠ 0) ↔ H ≠ 0 := by
  refine ⟨fun ⟨i, hi⟩ h0 ↦ ?_, fun hne ↦ ?_⟩
  · have hvi : H (v i) = 0 := by simp [h0]
    exact (smul_eq_zero.mp (hv i ▸ hvi)).elim hi (v.orthonormal.ne_zero i)
  · by_contra! hall; refine hne (ContinuousLinearMap.ext fun x ↦ ?_)
    conv_lhs => rw [← v.sum_repr' x]
    simp [map_sum, map_smul, hv, hall]

end EigenvalueNeZero

section PowerShapingOp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Trace-normalized `p`-power descent-shaping operator associated with self-adjoint `H`, acting
on each `λ`-eigenspace by `|λ| ^ p / ∑ j, |λ_j| ^ p`. -/
noncomputable def powerShapingOp (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (p : ℝ) : E →L[ℝ] E :=
  spectralMap H hH (fun t ↦ |t| ^ p / ∑ j, |hH.isSymmetric.eigenvalues rfl j| ^ p)

/-- Definitional unfolding of `powerShapingOp`. -/
theorem powerShapingOp_def (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (p : ℝ) :
    powerShapingOp H hH p =
      spectralMap H hH (fun t ↦ |t| ^ p / ∑ j, |hH.isSymmetric.eigenvalues rfl j| ^ p) := by rfl

/-- Basis-invariance of the `p`-power partition function `∑ i, |μ i| ^ p` across eigenbases. -/
theorem sum_abs_rpow_eq_of_orthonormalBasis {ι : Type*} [Fintype ι]
    (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (p : ℝ)
    (v : OrthonormalBasis ι ℝ E) (μ : ι → ℝ) (hv : ∀ i, H (v i) = μ i • v i) :
    ∑ i, |μ i| ^ p = ∑ j, |hH.isSymmetric.eigenvalues rfl j| ^ p :=
  (trace_spectralMap H hH (fun t ↦ |t| ^ p) v μ hv).symm.trans
    (trace_spectralMap H hH (fun t ↦ |t| ^ p) (hH.isSymmetric.eigenvectorBasis rfl)
      (hH.isSymmetric.eigenvalues rfl) (hH.isSymmetric.apply_eigenvectorBasis rfl))

/-- Action of `powerShapingOp` on an eigenbasis vector `v i` of `H`. -/
theorem powerShapingOp_apply_eigenvector {ι : Type*} [Fintype ι]
    (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (p : ℝ)
    (v : OrthonormalBasis ι ℝ E) (μ : ι → ℝ) (hv : ∀ i, H (v i) = μ i • v i) (i : ι) :
    powerShapingOp H hH p (v i) = powerShapingWeight p μ i • v i := by
  rw [powerShapingOp_def, spectralMap_apply_of_eigenvalue H hH _ (hv i),
    ← sum_abs_rpow_eq_of_orthonormalBasis H hH p v μ hv, powerShapingWeight_def]

/-- Operator-level expansion of `powerShapingOp H hH p` in any orthonormal eigenbasis `(v, μ)`. -/
theorem powerShapingOp_eq_sum_of_orthonormalBasis {ι : Type*} [Fintype ι]
    (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (p : ℝ)
    (v : OrthonormalBasis ι ℝ E) (μ : ι → ℝ) (hv : ∀ i, H (v i) = μ i • v i) :
    powerShapingOp H hH p =
      ∑ i, powerShapingWeight p μ i • InnerProductSpace.rankOne ℝ (v i) (v i) := by
  rw [powerShapingOp_def, spectralMap_eq_sum_of_orthonormalBasis H hH _ v μ hv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← sum_abs_rpow_eq_of_orthonormalBasis H hH p v μ hv, powerShapingWeight_def]

/-- Vector expansion of `powerShapingOp H hH p x` in any orthonormal eigenbasis `(v, μ)`. -/
theorem powerShapingOp_apply_of_orthonormalBasis {ι : Type*} [Fintype ι]
    (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (p : ℝ)
    (v : OrthonormalBasis ι ℝ E) (μ : ι → ℝ) (hv : ∀ i, H (v i) = μ i • v i) (x : E) :
    powerShapingOp H hH p x = ∑ i, (powerShapingWeight p μ i * ⟪v i, x⟫_ℝ) • v i := by
  rw [powerShapingOp_def, spectralMap_apply_of_orthonormalBasis H hH _ v μ hv x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← sum_abs_rpow_eq_of_orthonormalBasis H hH p v μ hv, powerShapingWeight_def]

/-- `powerShapingOp H hH p` is self-adjoint. -/
theorem isSelfAdjoint_powerShapingOp (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (p : ℝ) :
    IsSelfAdjoint (powerShapingOp H hH p) := isSelfAdjoint_spectralMap H hH _

/-- `powerShapingOp H hH p` is positive semidefinite for every `p : ℝ`. -/
theorem inner_powerShapingOp_nonneg (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (p : ℝ) (x : E) :
    0 ≤ ⟪x, powerShapingOp H hH p x⟫_ℝ :=
  inner_spectralMap_nonneg H hH (fun t ↦ div_nonneg (Real.rpow_nonneg (abs_nonneg t) p)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)) x

/-- `powerShapingOp H hH p` satisfies `⟪x, powerShapingOp H hH p x⟫_ℝ ≤ ‖x‖ ^ 2` for every
`p : ℝ`. -/
theorem inner_powerShapingOp_le_norm_sq (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (p : ℝ) (x : E) :
    ⟪x, powerShapingOp H hH p x⟫_ℝ ≤ ‖x‖ ^ 2 := by
  rw [powerShapingOp_def, inner_spectralMap_eq_sum_of_orthonormalBasis H hH _
      (hH.isSymmetric.eigenvectorBasis rfl) (hH.isSymmetric.eigenvalues rfl)
      (hH.isSymmetric.apply_eigenvectorBasis rfl) x, norm_sq_eq_sum_eigenbasis H hH x]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [powerShapingWeight_def, one_mul] using mul_le_mul_of_nonneg_right
    (powerShapingWeight_le_one p (hH.isSymmetric.eigenvalues rfl) i) (sq_nonneg _)

/-- Whenever `H ≠ 0`, `powerShapingOp H hH p` has unit trace for every `p : ℝ`. -/
theorem trace_powerShapingOp (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (p : ℝ) (hH_ne : H ≠ 0) :
    LinearMap.trace ℝ E (powerShapingOp H hH p).toLinearMap = 1 := by
  set b := hH.isSymmetric.eigenvectorBasis rfl; set lam := hH.isSymmetric.eigenvalues rfl
  have hsymm := (hH.isSymmetric.apply_eigenvectorBasis rfl)
  rw [powerShapingOp_def, trace_spectralMap H hH _ b lam hsymm]
  exact sum_powerShapingWeight p (sum_abs_rpow_pos_of_exists_ne_zero p
    ((exists_eigenvalue_ne_zero_iff H b lam hsymm).mpr hH_ne))

/-- Exact Fréchet gradient of `x ↦ (1 / 2) * ⟪x, H x⟫_ℝ` for self-adjoint `H` is `H x`. -/
theorem hasGradientAt_half_inner_self {H : E →L[ℝ] E} (hH : IsSelfAdjoint H) (x : E) :
    HasGradientAt (fun y : E ↦ (1 / 2 : ℝ) * ⟪y, H y⟫_ℝ) (H x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h2 := ((hasFDerivAt_id x).inner ℝ H.hasFDerivAt).const_mul (1 / 2 : ℝ)
  have hderiv : InnerProductSpace.toDual ℝ E (H x) =
      (1 / 2 : ℝ) • ((fderivInnerCLM ℝ (x, H x)).comp ((ContinuousLinearMap.id ℝ E).prod H)) := by
    ext d; have hsymm : ⟪x, H d⟫_ℝ = ⟪H x, d⟫_ℝ := (hH.isSymmetric x d).symm
    simp only [InnerProductSpace.toDual_apply_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      smul_eq_mul]
    rw [hsymm, real_inner_comm d (H x)]; ring
  rwa [hderiv]

/-- Single-step modal multiplier under power-shaped gradient descent on `(1 / 2) * ⟪x, H x⟫_ℝ`. -/
theorem inner_powerShaping_step_eigenvector {ι : Type*} [Fintype ι]
    (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (p : ℝ) (v : OrthonormalBasis ι ℝ E) (μ : ι → ℝ)
    (hv : ∀ i, H (v i) = μ i • v i) (η : ℝ) (x : E) (i : ι) :
    ⟪v i, x - η • powerShapingOp H hH p (H x)⟫_ℝ =
      (1 - η * powerShapingWeight p μ i * μ i) * ⟪v i, x⟫_ℝ := by
  have hP_symm : ⟪v i, powerShapingOp H hH p (H x)⟫_ℝ = ⟪powerShapingOp H hH p (v i), H x⟫_ℝ :=
    ((isSelfAdjoint_powerShapingOp H hH p).isSymmetric (v i) (H x)).symm
  have hH_symm : ⟪v i, H x⟫_ℝ = ⟪H (v i), x⟫_ℝ := (hH.isSymmetric (v i) x).symm
  rw [inner_sub_right, real_inner_smul_right, hP_symm,
    powerShapingOp_apply_eigenvector H hH p v μ hv i, real_inner_smul_left, hH_symm, hv i,
    real_inner_smul_left]; ring

/-- One-step modal recurrence for `x (k + 1) = x k - η k • powerShapingOp H hH p (H (x k))`. -/
theorem inner_powerShaping_succ_eq {ι : Type*} [Fintype ι]
    (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (p : ℝ) (v : OrthonormalBasis ι ℝ E) (μ : ι → ℝ)
    (hv : ∀ i, H (v i) = μ i • v i) {η : ℕ → ℝ} {x : ℕ → E}
    (hx : ∀ k, x (k + 1) = x k - η k • powerShapingOp H hH p (H (x k))) (i : ι) (k : ℕ) :
    ⟪v i, x (k + 1)⟫_ℝ = (1 - η k * powerShapingWeight p μ i * μ i) * ⟪v i, x k⟫_ℝ := by
  rw [hx k]; exact inner_powerShaping_step_eigenvector H hH p v μ hv (η k) (x k) i

/-- Closed-form multi-step modal product formula for power-shaped quadratic descent: negative
eigenvalues (`μ i < 0`) receive amplification factors `> 1` whenever `η j > 0` and `w_i > 0`. -/
theorem inner_powerShaping_iter_eq_prod {ι : Type*} [Fintype ι]
    (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (p : ℝ) (v : OrthonormalBasis ι ℝ E) (μ : ι → ℝ)
    (hv : ∀ i, H (v i) = μ i • v i) {η : ℕ → ℝ} {x : ℕ → E}
    (hx : ∀ k, x (k + 1) = x k - η k • powerShapingOp H hH p (H (x k))) (i : ι) (k : ℕ) :
    ⟪v i, x k⟫_ℝ =
      (∏ j ∈ Finset.range k, (1 - η j * powerShapingWeight p μ i * μ i)) * ⟪v i, x 0⟫_ℝ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [inner_powerShaping_succ_eq H hH p v μ hv hx i k, ih, Finset.prod_range_succ]; ring

end PowerShapingOp

/-! ### Effective spectral condition number and asymptotic shaping limits -/

section EffectiveCondNumber

private lemma tendsto_finset_sup' {ι α : Type*} {l : Filter α} (s : Finset ι) (hs : s.Nonempty)
    {F : α → ι → ℝ} {L : ι → ℝ} (hF : ∀ i ∈ s, Filter.Tendsto (fun x ↦ F x i) l (𝓝 (L i))) :
    Filter.Tendsto (fun x ↦ s.sup' hs (F x)) l (𝓝 (s.sup' hs L)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hF i (Finset.mem_singleton_self i)
  | cons i t _ ht ih =>
    simp_rw [Finset.sup'_cons ht]
    exact (hF i (Finset.mem_cons_self i t)).max (ih fun j hj ↦ hF j (Finset.mem_cons_of_mem hj))

private lemma tendsto_finset_inf' {ι α : Type*} {l : Filter α} (s : Finset ι) (hs : s.Nonempty)
    {F : α → ι → ℝ} {L : ι → ℝ} (hF : ∀ i ∈ s, Filter.Tendsto (fun x ↦ F x i) l (𝓝 (L i))) :
    Filter.Tendsto (fun x ↦ s.inf' hs (F x)) l (𝓝 (s.inf' hs L)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hF i (Finset.mem_singleton_self i)
  | cons i t _ ht ih =>
    simp_rw [Finset.inf'_cons ht]
    exact (hF i (Finset.mem_cons_self i t)).min (ih fun j hj ↦ hF j (Finset.mem_cons_of_mem hj))

private lemma map_sup'_of_monotoneOn {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) {g : ℝ → ℝ} (hg : MonotoneOn g (Set.Ici 0)) :
    s.sup' hs (fun i ↦ g (f i)) = g (s.sup' hs f) := by
  have ⟨i₀, hi₀⟩ := hs
  have hsup_nn : 0 ≤ s.sup' hs f := (hf i₀ hi₀).trans (Finset.le_sup' f hi₀)
  refine le_antisymm (Finset.sup'_le hs _ fun i hi ↦ hg (hf i hi) hsup_nn (Finset.le_sup' f hi)) ?_
  obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup' hs f
  exact hmax ▸ Finset.le_sup' (fun i ↦ g (f i)) hj

private lemma map_inf'_of_monotoneOn {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) {g : ℝ → ℝ} (hg : MonotoneOn g (Set.Ici 0)) :
    s.inf' hs (fun i ↦ g (f i)) = g (s.inf' hs f) := by
  have hinf_nn : 0 ≤ s.inf' hs f := Finset.le_inf' hs f hf
  refine le_antisymm ?_ (Finset.le_inf' hs _ fun i hi ↦ hg hinf_nn (hf i hi) (Finset.inf'_le f hi))
  obtain ⟨j, hj, hmin⟩ := Finset.exists_mem_eq_inf' hs f
  exact hmin ▸ Finset.inf'_le (fun i ↦ g (f i)) hj

variable {ι : Type*} [Fintype ι]

/-- Active (nonzero) spectral modes `{i | ν i ≠ 0}` of a finite eigenvalue tuple `ν : ι → ℝ`. -/
noncomputable def activeModes (ν : ι → ℝ) : Finset ι :=
  @Finset.filter ι (fun i ↦ ν i ≠ 0) (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Definitional unfolding of `activeModes` for any `DecidablePred`. -/
theorem activeModes_def (ν : ι → ℝ) [DecidablePred fun i ↦ ν i ≠ 0] :
    activeModes ν = Finset.univ.filter (fun i ↦ ν i ≠ 0) := by ext i; simp [activeModes]

/-- Membership characterization of `activeModes`: `i ∈ activeModes ν ↔ ν i ≠ 0`. -/
@[simp, grind =] theorem mem_activeModes (ν : ι → ℝ) (i : ι) : i ∈ activeModes ν ↔ ν i ≠ 0 := by
  simp [activeModes]

/-- Nonemptiness of `activeModes ν` holds iff at least one entry of `ν` is nonzero. -/
@[grind =] theorem activeModes_nonempty_iff (ν : ι → ℝ) :
    (activeModes ν).Nonempty ↔ ∃ i, ν i ≠ 0 := by simp [Finset.Nonempty, mem_activeModes]

/-- The zero eigenvalue tuple has empty active mode set. -/
@[simp] theorem activeModes_zero : activeModes (0 : ι → ℝ) = ∅ := by ext i; simp

/-- Effective spectral condition number `max_{ν_i ≠ 0} |ν_i| / min_{ν_i ≠ 0} |ν_i|`, or `1` if all
modes vanish. -/
noncomputable def effectiveCondNumber (ν : ι → ℝ) : ℝ :=
  if h : (activeModes ν).Nonempty then
    (activeModes ν).sup' h (fun i ↦ |ν i|) / (activeModes ν).inf' h (fun i ↦ |ν i|) else 1

/-- Definitional unfolding of `effectiveCondNumber`. -/
theorem effectiveCondNumber_def (ν : ι → ℝ) :
    effectiveCondNumber ν = if h : (activeModes ν).Nonempty then
      (activeModes ν).sup' h (fun i ↦ |ν i|) / (activeModes ν).inf' h (fun i ↦ |ν i|)
    else 1 := by rfl

/-- Explicit max-to-min formula for `effectiveCondNumber ν` when `(activeModes ν).Nonempty`. -/
theorem effectiveCondNumber_of_nonempty {ν : ι → ℝ} (h : (activeModes ν).Nonempty) :
    effectiveCondNumber ν =
      (activeModes ν).sup' h (fun i ↦ |ν i|) / (activeModes ν).inf' h (fun i ↦ |ν i|) := by
  simp [effectiveCondNumber_def, h]

/-- Default value `effectiveCondNumber ν = 1` when `activeModes ν` is empty. -/
theorem effectiveCondNumber_of_not_nonempty {ν : ι → ℝ} (h : ¬(activeModes ν).Nonempty) :
    effectiveCondNumber ν = 1 := by simp [effectiveCondNumber_def, h]

/-- The effective spectral condition number of the zero tuple is `1`. -/
@[simp] theorem effectiveCondNumber_zero : effectiveCondNumber (0 : ι → ℝ) = 1 := by
  simp [effectiveCondNumber_def]

/-- On a nonempty active-mode set, the minimum nonzero magnitude is strictly positive. -/
theorem inf'_abs_activeModes_pos {ν : ι → ℝ} (h : (activeModes ν).Nonempty) :
    0 < (activeModes ν).inf' h (fun i ↦ |ν i|) :=
  (Finset.lt_inf'_iff h).mpr fun i hi ↦ abs_pos.mpr ((mem_activeModes ν i).mp hi)

/-- The effective spectral condition number is always at least `1`. -/
theorem one_le_effectiveCondNumber (ν : ι → ℝ) : 1 ≤ effectiveCondNumber ν := by
  by_cases h : (activeModes ν).Nonempty
  · rw [effectiveCondNumber_of_nonempty h, one_le_div (inf'_abs_activeModes_pos h)]
    obtain ⟨i₀, hi₀⟩ := h; exact (Finset.inf'_le _ hi₀).trans (Finset.le_sup' (fun i ↦ |ν i|) hi₀)
  · rw [effectiveCondNumber_of_not_nonempty h]

/-- `effectiveCondNumber ν = 1` iff all nonzero modes have identical magnitude. -/
theorem effectiveCondNumber_eq_one_iff (ν : ι → ℝ) :
    effectiveCondNumber ν = 1 ↔ ∀ i ∈ activeModes ν, ∀ j ∈ activeModes ν, |ν i| = |ν j| := by
  by_cases h : (activeModes ν).Nonempty
  · rw [effectiveCondNumber_of_nonempty h, div_eq_one_iff_eq (inf'_abs_activeModes_pos h).ne']
    refine ⟨fun heq i hi j hj ↦ ?_, fun hall ↦ ?_⟩
    · linarith [Finset.le_sup' (fun k ↦ |ν k|) hi, Finset.inf'_le (fun k ↦ |ν k|) hi,
        Finset.le_sup' (fun k ↦ |ν k|) hj, Finset.inf'_le (fun k ↦ |ν k|) hj]
    · have ⟨i₀, hi₀⟩ := h
      linarith [Finset.sup'_le h (fun k ↦ |ν k|) fun k hk ↦ (hall k hk i₀ hi₀).le,
        Finset.le_inf' h (fun k ↦ |ν k|) fun k hk ↦ (hall i₀ hi₀ k hk).le,
        Finset.inf'_le (fun k ↦ |ν k|) hi₀, Finset.le_sup' (fun k ↦ |ν k|) hi₀]
  · rw [effectiveCondNumber_of_not_nonempty h]; exact ⟨fun _ i hi ↦ (h ⟨i, hi⟩).elim, fun _ ↦ rfl⟩

/-- Scale invariance of `effectiveCondNumber` under multiplication by any `c > 0`. -/
theorem effectiveCondNumber_const_mul_of_pos {c : ℝ} (hc : 0 < c) (ν : ι → ℝ) :
    effectiveCondNumber (fun i ↦ c * ν i) = effectiveCondNumber ν := by
  have hact : activeModes (fun i ↦ c * ν i) = activeModes ν := by
    ext i; simp [mem_activeModes, hc.ne']
  by_cases h : (activeModes ν).Nonempty
  · have hc_act : (activeModes (fun i ↦ c * ν i)).Nonempty := hact ▸ h
    have hmono : MonotoneOn (fun t : ℝ ↦ c * t) (Set.Ici 0) :=
      fun _ _ _ _ hab ↦ mul_le_mul_of_nonneg_left hab hc.le
    rw [effectiveCondNumber_of_nonempty hc_act, effectiveCondNumber_of_nonempty h]
    have hsup : (activeModes (fun i ↦ c * ν i)).sup' hc_act (fun i ↦ |c * ν i|) =
        c * (activeModes ν).sup' h (fun i ↦ |ν i|) := by
      rw [Finset.sup'_congr hc_act hact fun i _ ↦ by rw [abs_mul, abs_of_pos hc]]
      exact map_sup'_of_monotoneOn _ h (fun _ _ ↦ abs_nonneg _) hmono
    have hinf : (activeModes (fun i ↦ c * ν i)).inf' hc_act (fun i ↦ |c * ν i|) =
        c * (activeModes ν).inf' h (fun i ↦ |ν i|) := by
      rw [Finset.inf'_congr hc_act hact fun i _ ↦ by rw [abs_mul, abs_of_pos hc]]
      exact map_inf'_of_monotoneOn _ h (fun _ _ ↦ abs_nonneg _) hmono
    rw [hsup, hinf, mul_div_mul_left _ _ hc.ne']
  · rw [effectiveCondNumber_of_not_nonempty (hact ▸ h), effectiveCondNumber_of_not_nonempty h]

/-- Spectral-band bound when `(activeModes ν).Nonempty` and all active `|ν i| ∈ [m_ν, M_ν]`. -/
theorem effectiveCondNumber_le_of_mem_Icc {ν : ι → ℝ} {m_ν M_ν : ℝ}
    (hm : 0 < m_ν) (hne : (activeModes ν).Nonempty)
    (hband : ∀ i ∈ activeModes ν, m_ν ≤ |ν i| ∧ |ν i| ≤ M_ν) :
    effectiveCondNumber ν ≤ M_ν / m_ν := by
  rw [effectiveCondNumber_of_nonempty hne]
  have hsup := Finset.sup'_le hne (fun i ↦ |ν i|) fun i hi ↦ (hband i hi).2
  have hinf := Finset.le_inf' hne (fun i ↦ |ν i|) fun i hi ↦ (hband i hi).1; have ⟨i₀, hi₀⟩ := hne
  have hM_nn : 0 ≤ M_ν := hm.le.trans ((hband i₀ hi₀).1.trans (hband i₀ hi₀).2)
  exact (div_le_div_of_nonneg_right hsup (inf'_abs_activeModes_pos hne).le).trans
    (div_le_div_of_nonneg_left hM_nn hm hinf)

/-- Spectral-band bound for shaped eigenvalues `φ (μ i) * μ i` when `0 < m_φ ≤ M_φ`. -/
theorem effectiveCondNumber_shaped_le_div (φ : ℝ → ℝ) (μ : ι → ℝ) {m_φ M_φ : ℝ}
    (hm : 0 < m_φ) (hmM : m_φ ≤ M_φ)
    (hband : ∀ i ∈ activeModes (fun i ↦ φ (μ i) * μ i),
      m_φ ≤ |φ (μ i) * μ i| ∧ |φ (μ i) * μ i| ≤ M_φ) :
    effectiveCondNumber (fun i ↦ φ (μ i) * μ i) ≤ M_φ / m_φ := by
  by_cases hne : (activeModes (fun i ↦ φ (μ i) * μ i)).Nonempty
  · exact effectiveCondNumber_le_of_mem_Icc hm hne hband
  · rw [effectiveCondNumber_of_not_nonempty hne, one_le_div hm]; exact hmM

private lemma effectiveCondNumber_mul_of_not_nonempty {μ : ι → ℝ} (h : ¬(activeModes μ).Nonempty)
    (ψ : ℝ → ℝ) : effectiveCondNumber (fun i ↦ ψ (μ i) * μ i) = 1 :=
  effectiveCondNumber_of_not_nonempty fun ⟨i, hi⟩ ↦
    h ⟨i, (mem_activeModes μ i).mpr fun h0 ↦ (mem_activeModes _ i).mp hi (by simp [h0])⟩

private lemma tendsto_effectiveCondNumber_of_rescaled {α : Type*} {l : Filter α}
    (s : Finset ι) (hs : s.Nonempty) {G : α → ι → ℝ} {L : ι → ℝ}
    (hact : ∀ᶠ x in l, activeModes (G x) = s)
    (hlim : ∀ i ∈ s, Filter.Tendsto (fun x ↦ |G x i|) l (𝓝 (L i))) (hpos : ∀ i ∈ s, 0 < L i) :
    Filter.Tendsto (fun x ↦ effectiveCondNumber (G x)) l (𝓝 (s.sup' hs L / s.inf' hs L)) := by
  have hinf_pos : 0 < s.inf' hs L := (Finset.lt_inf'_iff hs).mpr hpos
  have hdiv : Filter.Tendsto (fun x ↦ s.sup' hs (fun i ↦ |G x i|) / s.inf' hs (fun i ↦ |G x i|)) l
      (𝓝 (s.sup' hs L / s.inf' hs L)) :=
    (tendsto_finset_sup' s hs hlim).div (tendsto_finset_inf' s hs hlim) hinf_pos.ne'
  refine hdiv.congr' ?_; filter_upwards [hact] with x hx
  rw [effectiveCondNumber_of_nonempty (hx ▸ hs)]
  congr 1 <;> [exact Finset.sup'_congr hs hx.symm fun _ _ ↦ rfl;
    exact Finset.inf'_congr hs hx.symm fun _ _ ↦ rfl]

/-! #### Regularized power shaper `φ_{p, δ}(λ) = |λ|^p / (|λ|^p + δ)` -/

/-- Regularized `p`-power spectral shaper `φ_{p, δ}(lam) = |lam| ^ p / (|lam| ^ p + δ)`. -/
noncomputable def powerRegShaper (p δ lam : ℝ) : ℝ := |lam| ^ p / (|lam| ^ p + δ)

/-- Definitional unfolding of `powerRegShaper`. -/
theorem powerRegShaper_def (p δ lam : ℝ) :
    powerRegShaper p δ lam = |lam| ^ p / (|lam| ^ p + δ) := by rfl

/-- For any `p : ℝ` and `0 < δ`, `powerRegShaper p δ lam` lies in `[0, 1]`. -/
theorem powerRegShaper_mem_Icc (p : ℝ) {δ : ℝ} (hδ : 0 < δ) (lam : ℝ) :
    powerRegShaper p δ lam ∈ Set.Icc 0 1 := by
  have hr : 0 ≤ |lam| ^ p := Real.rpow_nonneg (abs_nonneg lam) p
  have hden : 0 < |lam| ^ p + δ := by linarith
  exact ⟨div_nonneg hr hden.le, (div_le_one hden).mpr (by linarith)⟩

/-- For `0 < p` and `0 < δ`, `powerRegShaper p δ lam` is strictly positive iff `lam ≠ 0`. -/
@[simp, grind =] theorem powerRegShaper_pos_iff {p δ : ℝ} (hp : 0 < p) (hδ : 0 < δ) (lam : ℝ) :
    0 < powerRegShaper p δ lam ↔ lam ≠ 0 := by
  rw [powerRegShaper_def]; refine ⟨fun hpos h0 ↦ ?_, fun hne ↦ ?_⟩
  · rw [h0, abs_zero, Real.zero_rpow hp.ne', zero_div] at hpos; exact lt_irrefl 0 hpos
  · have hr : 0 < |lam| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hne) p
    exact div_pos hr (by linarith)

/-- For any `p : ℝ` and `0 < δ`, `powerRegShaper p δ lam * lam ≠ 0 ↔ lam ≠ 0`. -/
@[grind =] theorem powerRegShaper_mul_ne_zero_iff (p : ℝ) {δ : ℝ} (hδ : 0 < δ) (lam : ℝ) :
    powerRegShaper p δ lam * lam ≠ 0 ↔ lam ≠ 0 := by
  refine ⟨fun h h0 ↦ h (by simp [h0]), fun hne ↦ mul_ne_zero ?_ hne⟩
  have hr : 0 < |lam| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hne) p
  exact (div_pos hr (by linarith)).ne'

private lemma tendsto_const_add_div_atTop_one (c : ℝ) :
    Filter.Tendsto (fun δ : ℝ ↦ δ / (c + δ)) Filter.atTop (𝓝 1) := by
  have hinv : Filter.Tendsto (fun δ : ℝ ↦ c / δ + 1) Filter.atTop (𝓝 (0 + 1)) :=
    (tendsto_const_nhds.div_atTop Filter.tendsto_id).add tendsto_const_nhds
  rw [zero_add] at hinv; have h1 := hinv.inv₀ one_ne_zero; rw [inv_one] at h1
  refine h1.congr' ?_; filter_upwards [Filter.eventually_gt_atTop (max 0 (-c))] with δ hδ
  have hδ0 : 0 < δ := (le_max_left 0 (-c)).trans_lt hδ
  have hcδ : 0 < c + δ := by linarith [(le_max_right 0 (-c)).trans_lt hδ]
  field_simp [hδ0.ne', hcδ.ne']

/-- Exact `δ → ∞` limit of the effective condition number under `powerRegShaper` (`0 < p`): for
any `μ` with `(activeModes μ).Nonempty`, the shaped condition number converges to
`effectiveCondNumber μ ^ (p + 1)`. -/
theorem tendsto_effectiveCondNumber_powerRegShaper {p : ℝ} (hp : 0 < p) {μ : ι → ℝ}
    (h : (activeModes μ).Nonempty) :
    Filter.Tendsto (fun δ : ℝ ↦ effectiveCondNumber (fun i ↦ powerRegShaper p δ (μ i) * μ i))
      Filter.atTop (𝓝 (effectiveCondNumber μ ^ (p + 1))) := by
  set s := activeModes μ; set G : ℝ → ι → ℝ := fun δ i ↦ δ * (powerRegShaper p δ (μ i) * μ i)
  have hmono : MonotoneOn (fun t : ℝ ↦ t ^ (p + 1)) (Set.Ici 0) :=
    fun _ ha _ _ hab ↦ Real.rpow_le_rpow ha hab (by linarith)
  have hact : ∀ᶠ δ : ℝ in Filter.atTop, activeModes (G δ) = s := by
    filter_upwards [Filter.eventually_gt_atTop 0] with δ hδ; ext i
    rw [mem_activeModes, mem_activeModes, mul_ne_zero_iff, and_iff_right hδ.ne',
      powerRegShaper_mul_ne_zero_iff p hδ]
  have hlim : ∀ i ∈ s, Filter.Tendsto (fun δ ↦ |G δ i|) Filter.atTop (𝓝 (|μ i| ^ (p + 1))) := by
    intro i hi; have hμi : 0 < |μ i| := abs_pos.mpr ((mem_activeModes μ i).mp hi)
    have hmul := (tendsto_const_add_div_atTop_one (|μ i| ^ p)).const_mul (|μ i| ^ (p + 1))
    rw [mul_one] at hmul; refine hmul.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with δ hδ
    have hr : 0 ≤ |μ i| ^ p := Real.rpow_nonneg hμi.le p
    have hden : 0 < |μ i| ^ p + δ := by linarith
    simp only [G, powerRegShaper_def, abs_mul, abs_of_pos hδ, abs_of_nonneg (div_nonneg hr hden.le)]
    rw [Real.rpow_add hμi p 1, Real.rpow_one]; ring
  have hpos : ∀ i ∈ s, 0 < |μ i| ^ (p + 1) := fun i hi ↦
    Real.rpow_pos_of_pos (abs_pos.mpr ((mem_activeModes μ i).mp hi)) (p + 1)
  have hG_lim := tendsto_effectiveCondNumber_of_rescaled s h hact hlim hpos; have ⟨i₀, hi₀⟩ := h
  have hval : s.sup' h (fun i ↦ |μ i| ^ (p + 1)) / s.inf' h (fun i ↦ |μ i| ^ (p + 1)) =
      effectiveCondNumber μ ^ (p + 1) := by
    rw [map_sup'_of_monotoneOn s h (fun _ _ ↦ abs_nonneg _) hmono,
      map_inf'_of_monotoneOn s h (fun _ _ ↦ abs_nonneg _) hmono,
      ← Real.div_rpow ((abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |μ i|) hi₀))
        (inf'_abs_activeModes_pos h).le (p + 1), effectiveCondNumber_of_nonempty h]
  rw [hval] at hG_lim; refine hG_lim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with δ hδ
  exact effectiveCondNumber_const_mul_of_pos hδ _

/-- Characterization of asymptotic flattening under `powerRegShaper` (`0 < p`): the `δ → ∞` limit
equals `1` if and only if `effectiveCondNumber μ = 1`. -/
theorem tendsto_effectiveCondNumber_powerRegShaper_one_iff {p : ℝ} (hp : 0 < p) (μ : ι → ℝ) :
    Filter.Tendsto (fun δ : ℝ ↦ effectiveCondNumber (fun i ↦ powerRegShaper p δ (μ i) * μ i))
      Filter.atTop (𝓝 1) ↔ effectiveCondNumber μ = 1 := by
  by_cases h : (activeModes μ).Nonempty
  · have hlim := tendsto_effectiveCondNumber_powerRegShaper hp h
    refine ⟨fun h1 ↦ ?_, fun heq ↦ by rwa [heq, Real.one_rpow] at hlim⟩
    have hrpow_eq : effectiveCondNumber μ ^ (p + 1) = 1 := tendsto_nhds_unique hlim h1
    by_contra hne; have hgt := lt_of_le_of_ne (one_le_effectiveCondNumber μ) (Ne.symm hne)
    have hrpow_gt := Real.rpow_lt_rpow zero_le_one hgt (by linarith : 0 < p + 1)
    rw [Real.one_rpow, hrpow_eq] at hrpow_gt; exact lt_irrefl 1 hrpow_gt
  · simp [effectiveCondNumber_of_not_nonempty h, effectiveCondNumber_mul_of_not_nonempty h]

/-- Whenever `μ` has two nonzero eigenvalues of distinct magnitudes and `0 < p`, the
`powerRegShaper` effective condition number never converges to `1` as `δ → ∞`. -/
theorem not_tendsto_effectiveCondNumber_powerRegShaper_one {p : ℝ} (hp : 0 < p) {μ : ι → ℝ}
    (hdist : ∃ i j, μ i ≠ 0 ∧ μ j ≠ 0 ∧ |μ i| ≠ |μ j|) :
    ¬Filter.Tendsto (fun δ : ℝ ↦ effectiveCondNumber (fun i ↦ powerRegShaper p δ (μ i) * μ i))
      Filter.atTop (𝓝 1) := by
  rw [tendsto_effectiveCondNumber_powerRegShaper_one_iff hp, effectiveCondNumber_eq_one_iff]
  obtain ⟨i, j, hi, hj, hne⟩ := hdist
  exact fun hall ↦ hne (hall i ((mem_activeModes μ i).mpr hi) j ((mem_activeModes μ j).mpr hj))

/-! #### Inverse-saturation spectral flattener `ψ_δ(λ) = δ / (|λ| + δ)` -/

/-- Inverse-saturation spectral shaper `ψ_δ(lam) = δ / (|lam| + δ)`. -/
noncomputable def invSatShaper (δ lam : ℝ) : ℝ := δ / (|lam| + δ)

/-- Definitional unfolding of `invSatShaper`. -/
theorem invSatShaper_def (δ lam : ℝ) : invSatShaper δ lam = δ / (|lam| + δ) := by rfl

/-- For `0 < δ`, `invSatShaper δ lam` is strictly positive. -/
theorem invSatShaper_pos {δ : ℝ} (hδ : 0 < δ) (lam : ℝ) : 0 < invSatShaper δ lam := by
  have habs : 0 ≤ |lam| := abs_nonneg lam; exact div_pos hδ (by linarith)

/-- For `0 < δ`, `invSatShaper δ lam` lies in `(0, 1]`. -/
theorem invSatShaper_mem_Ioc {δ : ℝ} (hδ : 0 < δ) (lam : ℝ) :
    invSatShaper δ lam ∈ Set.Ioc 0 1 := by
  have habs : 0 ≤ |lam| := abs_nonneg lam; have hden : 0 < |lam| + δ := by linarith
  exact ⟨invSatShaper_pos hδ lam, (div_le_one hden).mpr (by linarith)⟩

/-- For `0 < δ`, `invSatShaper δ lam` lies in `[0, 1]`. -/
theorem invSatShaper_mem_Icc {δ : ℝ} (hδ : 0 < δ) (lam : ℝ) :
    invSatShaper δ lam ∈ Set.Icc 0 1 :=
  Set.Ioc_subset_Icc_self (invSatShaper_mem_Ioc hδ lam)

/-- For `0 < δ`, `invSatShaper δ lam * lam ≠ 0 ↔ lam ≠ 0`. -/
@[grind =] theorem invSatShaper_mul_ne_zero_iff {δ : ℝ} (hδ : 0 < δ) (lam : ℝ) :
    invSatShaper δ lam * lam ≠ 0 ↔ lam ≠ 0 := by
  refine ⟨fun h h0 ↦ h (by simp [h0]), fun hne ↦ mul_ne_zero ?_ hne⟩
  have habs : 0 ≤ |lam| := abs_nonneg lam; exact (div_pos hδ (by linarith)).ne'

/-- Universal `δ → 0⁺` spectral flattening under `invSatShaper`: for EVERY finite spectrum `μ`,
as `δ → 0⁺` (`𝓝[>] 0`), `effectiveCondNumber (fun i ↦ invSatShaper δ (μ i) * μ i) → 1`. -/
theorem tendsto_effectiveCondNumber_invSatShaper (μ : ι → ℝ) :
    Filter.Tendsto (fun δ : ℝ ↦ effectiveCondNumber (fun i ↦ invSatShaper δ (μ i) * μ i))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
  by_cases h : (activeModes μ).Nonempty
  · set s := activeModes μ; set G : ℝ → ι → ℝ := fun δ i ↦ δ⁻¹ * (invSatShaper δ (μ i) * μ i)
    have hact : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), activeModes (G δ) = s := by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ); ext i
      rw [mem_activeModes, mem_activeModes, mul_ne_zero_iff,
        and_iff_right (inv_ne_zero hδ.ne'), invSatShaper_mul_ne_zero_iff hδ]
    have hlim : ∀ i ∈ s,
        Filter.Tendsto (fun δ ↦ |G δ i|) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := fun i hi ↦ by
      have hμi : 0 < |μ i| := abs_pos.mpr ((mem_activeModes μ i).mp hi)
      have hcont : Filter.Tendsto (fun δ : ℝ ↦ |μ i| / (|μ i| + δ)) (𝓝 0)
          (𝓝 (|μ i| / (|μ i| + 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add Filter.tendsto_id) (by linarith)
      rw [add_zero, div_self hμi.ne'] at hcont
      refine (tendsto_nhdsWithin_of_tendsto_nhds hcont).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      have hden : 0 < |μ i| + δ := by linarith
      simp only [G, invSatShaper_def, abs_mul, abs_inv, abs_of_pos hδ, abs_of_pos (div_pos hδ hden)]
      field_simp [hδ.ne', hden.ne']
    have hG_lim := tendsto_effectiveCondNumber_of_rescaled s h hact hlim fun _ _ ↦ one_pos
    rw [Finset.sup'_const h 1, Finset.inf'_const h 1, div_one] at hG_lim
    refine hG_lim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact effectiveCondNumber_const_mul_of_pos (inv_pos.mpr hδ) _
  · simp [effectiveCondNumber_mul_of_not_nonempty h]

end EffectiveCondNumber

/-! ### Empirical Gram operator and top-eigenspace alignment -/

section EmpiricalGramGeneral
variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype κ]

/-- Empirical Gram operator `x ↦ ∑ j : κ, ⟪g j, x⟫_ℝ • g j` of a finite family `g : κ → E`. -/
noncomputable def empiricalGram (g : κ → E) : E →L[ℝ] E :=
  ∑ j : κ, InnerProductSpace.rankOne ℝ (g j) (g j)

/-- Definitional unfolding of `empiricalGram`. -/
theorem empiricalGram_def (g : κ → E) :
    empiricalGram g = ∑ j : κ, InnerProductSpace.rankOne ℝ (g j) (g j) := by rfl

/-- Pointwise expansion of `empiricalGram g x`. -/
@[simp, grind =] theorem empiricalGram_apply (g : κ → E) (x : E) :
    empiricalGram g x = ∑ j : κ, ⟪g j, x⟫_ℝ • g j := by simp [empiricalGram_def]

/-- The empirical Gram operator of the zero family vanishes. -/
@[simp] theorem empiricalGram_zero : empiricalGram (0 : κ → E) = (0 : E →L[ℝ] E) := by
  simp [empiricalGram_def]

/-- Exact quadratic form: `⟪x, empiricalGram g x⟫_ℝ = ∑ j, ⟪g j, x⟫_ℝ ^ 2`. -/
theorem inner_empiricalGram_eq_sum (g : κ → E) (x : E) :
    ⟪x, empiricalGram g x⟫_ℝ = ∑ j : κ, ⟪g j, x⟫_ℝ ^ 2 := by
  rw [empiricalGram_apply, inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_right, real_inner_comm x (g j), sq]

/-- `empiricalGram g` is positive semidefinite. -/
theorem inner_empiricalGram_nonneg (g : κ → E) (x : E) : 0 ≤ ⟪x, empiricalGram g x⟫_ℝ := by
  rw [inner_empiricalGram_eq_sum]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Single-sample energy bound: `⟪g j₀, x⟫_ℝ ^ 2 ≤ ⟪x, empiricalGram g x⟫_ℝ`. -/
theorem sq_inner_le_inner_empiricalGram (g : κ → E) (j₀ : κ) (x : E) :
    ⟪g j₀, x⟫_ℝ ^ 2 ≤ ⟪x, empiricalGram g x⟫_ℝ := by
  rw [inner_empiricalGram_eq_sum]
  exact Finset.single_le_sum (f := fun j : κ ↦ ⟪g j, x⟫_ℝ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀)

/-- On any complete real Hilbert space, `empiricalGram g` is self-adjoint. -/
theorem isSelfAdjoint_empiricalGram [CompleteSpace E] (g : κ → E) :
    IsSelfAdjoint (empiricalGram g) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
  simp only [ContinuousLinearMap.coe_coe, empiricalGram_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [real_inner_comm x (g j)]; ring

end EmpiricalGramGeneral

section EmpiricalGramFiniteDim
variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype κ]

/-- The trace of `empiricalGram g` equals the total squared norm `∑ j : κ, ‖g j‖ ^ 2`. -/
theorem trace_empiricalGram (g : κ → E) :
    LinearMap.trace ℝ E (empiricalGram g).toLinearMap = ∑ j : κ, ‖g j‖ ^ 2 := by
  classical
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  have hdiag : ∀ i, Matrix.diag (LinearMap.toMatrix b.toBasis b.toBasis
      (empiricalGram g).toLinearMap) i = ∑ j : κ, ⟪b i, g j⟫_ℝ ^ 2 := fun i ↦ by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, inner_empiricalGram_eq_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm (g j) (b i)]
  calc ∑ i, Matrix.diag (LinearMap.toMatrix b.toBasis b.toBasis (empiricalGram g).toLinearMap) i
      = ∑ i, ∑ j : κ, ⟪b i, g j⟫_ℝ ^ 2 := Finset.sum_congr rfl fun i _ ↦ hdiag i
    _ = ∑ j : κ, ∑ i, ⟪b i, g j⟫_ℝ ^ 2 := Finset.sum_comm
    _ = ∑ j : κ, ‖g j‖ ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
        simpa [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right (g j)

private lemma norm_starProjection_orthogonal_span_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : OrthonormalBasis ι ℝ E) (J : Finset ι) (x : E) :
    ‖(Submodule.span ℝ (v '' (J : Set ι)))ᗮ.starProjection x‖ ^ 2 =
      ∑ i ∈ Finset.univ \ J, ⟪v i, x⟫_ℝ ^ 2 := by
  have h := v.norm_starProjection_orthogonal_spanIndices_sq J x
  rw [v.spanIndices_eq_span, Finset.compl_eq_univ_sdiff] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

/-- Residual projection bound for `empiricalGram g`: for any orthonormal eigenbasis `(v, μ)` of
`empiricalGram g`, retained modes `J : Finset ι`, and EVERY `j₀ : κ`,
`‖S_Jᗮ.starProjection (g j₀)‖ ^ 2 ≤ ∑ i ∈ Finset.univ \ J, μ i`. -/
theorem norm_starProjection_orthogonal_empiricalGram_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : κ → E) (v : OrthonormalBasis ι ℝ E) (μ : ι → ℝ)
    (hv : ∀ i, empiricalGram g (v i) = μ i • v i) (J : Finset ι) (j₀ : κ) :
    ‖(Submodule.span ℝ (v '' (J : Set ι)))ᗮ.starProjection (g j₀)‖ ^ 2 ≤
      ∑ i ∈ Finset.univ \ J, μ i := by
  rw [norm_starProjection_orthogonal_span_sq v J (g j₀)]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle := sq_inner_le_inner_empiricalGram g j₀ (v i)
  have heig : ⟪v i, empiricalGram g (v i)⟫_ℝ = μ i := by
    rw [hv i, real_inner_smul_right, real_inner_self_eq_norm_sq, v.orthonormal.1 i]; ring
  rw [real_inner_comm (v i) (g j₀), heig] at hle; exact hle

/-- Retained-subspace alignment lower bound for `empiricalGram g`: for every `j₀ : κ`,
`‖g j₀‖ ^ 2 - ∑ i ∈ Finset.univ \ J, μ i ≤ ‖S_J.starProjection (g j₀)‖ ^ 2`. -/
theorem sub_sum_le_norm_starProjection_empiricalGram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : κ → E) (v : OrthonormalBasis ι ℝ E) (μ : ι → ℝ)
    (hv : ∀ i, empiricalGram g (v i) = μ i • v i) (J : Finset ι) (j₀ : κ) :
    ‖g j₀‖ ^ 2 - ∑ i ∈ Finset.univ \ J, μ i ≤
      ‖(Submodule.span ℝ (v '' (J : Set ι))).starProjection (g j₀)‖ ^ 2 := by
  set S := Submodule.span ℝ (v '' (J : Set ι))
  have horth : ⟪S.starProjection (g j₀), Sᗮ.starProjection (g j₀)⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem S (g j₀))
      (Submodule.starProjection_apply_mem Sᗮ (g j₀))
  have hpyth : ‖S.starProjection (g j₀)‖ ^ 2 + ‖Sᗮ.starProjection (g j₀)‖ ^ 2 = ‖g j₀‖ ^ 2 := by
    calc ‖S.starProjection (g j₀)‖ ^ 2 + ‖Sᗮ.starProjection (g j₀)‖ ^ 2
        = ‖S.starProjection (g j₀) + Sᗮ.starProjection (g j₀)‖ ^ 2 := by
          rw [norm_add_sq_real, horth]; ring
      _ = ‖g j₀‖ ^ 2 := by rw [Submodule.starProjection_add_starProjection_orthogonal (g j₀)]
  linarith [norm_starProjection_orthogonal_empiricalGram_le g v μ hv J j₀]

/-- Exact capture when `activeModes μ ⊆ J`: every sample vector `g j₀` has zero projection loss. -/
theorem norm_starProjection_empiricalGram_eq_of_activeModes_subset {ι : Type*} [Fintype ι]
    (g : κ → E) (v : OrthonormalBasis ι ℝ E) (μ : ι → ℝ)
    (hv : ∀ i, empiricalGram g (v i) = μ i • v i) {J : Finset ι}
    (hJ : activeModes μ ⊆ J) (j₀ : κ) :
    ‖(Submodule.span ℝ (v '' (J : Set ι))).starProjection (g j₀)‖ ^ 2 = ‖g j₀‖ ^ 2 := by
  classical
  set S := Submodule.span ℝ (v '' (J : Set ι))
  have htail : ∑ i ∈ Finset.univ \ J, μ i = 0 := Finset.sum_eq_zero fun i hi ↦ by
    by_contra hne; exact (Finset.mem_sdiff.mp hi).2 (hJ ((mem_activeModes μ i).mpr hne))
  have hlow := sub_sum_le_norm_starProjection_empiricalGram g v μ hv J j₀
  rw [htail, sub_zero] at hlow; exact le_antisymm
    (pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le S (g j₀)) 2) hlow

/-- Exact subspace membership when `activeModes μ ⊆ J`: every sample vector `g j₀` belongs to
`Submodule.span ℝ (v '' (J : Set ι))`. -/
theorem mem_span_empiricalGram_of_activeModes_subset {ι : Type*} [Fintype ι]
    (g : κ → E) (v : OrthonormalBasis ι ℝ E) (μ : ι → ℝ)
    (hv : ∀ i, empiricalGram g (v i) = μ i • v i) {J : Finset ι}
    (hJ : activeModes μ ⊆ J) (j₀ : κ) :
    g j₀ ∈ Submodule.span ℝ (v '' (J : Set ι)) := by
  classical
  set S := Submodule.span ℝ (v '' (J : Set ι))
  have htail : ∑ i ∈ Finset.univ \ J, μ i = 0 := Finset.sum_eq_zero fun i hi ↦ by
    by_contra hne; exact (Finset.mem_sdiff.mp hi).2 (hJ ((mem_activeModes μ i).mpr hne))
  have hle := norm_starProjection_orthogonal_empiricalGram_le g v μ hv J j₀
  rw [htail] at hle
  have hnorm0 : ‖Sᗮ.starProjection (g j₀)‖ = 0 := by
    nlinarith [norm_nonneg (Sᗮ.starProjection (g j₀))]
  have horth0 : Sᗮ.starProjection (g j₀) = 0 := norm_eq_zero.mp hnorm0
  have hproj : S.starProjection (g j₀) = g j₀ := by
    have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := S) (g j₀)
    rwa [horth0, add_zero] at hsum
  exact Submodule.starProjection_eq_self_iff.mp hproj

/-- When `Fintype.card κ ≤ m`, every sorted eigenvalue of `empiricalGram g` for `m ≤ i` vanishes. -/
theorem eigenvalues_empiricalGram_eq_zero_of_card_le (g : κ → E) {m : ℕ}
    (hcard : Fintype.card κ ≤ m) (i : Fin (Module.finrank ℝ E)) (hi : m ≤ (i : ℕ)) :
    (isSelfAdjoint_empiricalGram g).isSymmetric.eigenvalues rfl i = 0 := by
  set hG := (isSelfAdjoint_empiricalGram g).isSymmetric
  set b := hG.eigenvectorBasis rfl; set μ := hG.eigenvalues rfl
  have hbk : ∀ k, empiricalGram g (b k) = μ k • b k := fun k ↦ hG.apply_eigenvectorBasis rfl k
  have hμ_nn : ∀ k, 0 ≤ μ k := fun k ↦ by
    have heig : ⟪b k, empiricalGram g (b k)⟫_ℝ = μ k := by
      rw [hbk k, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 k]; ring
    exact heig ▸ inner_empiricalGram_nonneg g (b k)
  by_contra hne; have hpos_i : 0 < μ i := lt_of_le_of_ne (hμ_nn i) (Ne.symm hne)
  let I : Finset (Fin (Module.finrank ℝ E)) := Finset.Iic i
  have hsub_range : Submodule.span ℝ (Set.range fun k : I ↦ b k.1) ≤
      LinearMap.range (empiricalGram g).toLinearMap := by
    rw [Submodule.span_le]; rintro y ⟨k, rfl⟩
    have hk_pos : 0 < μ k.1 :=
      hpos_i.trans_le (hG.eigenvalues_antitone rfl (Finset.mem_Iic.mp k.2))
    refine ⟨(μ k.1)⁻¹ • b k.1, ?_⟩
    rw [ContinuousLinearMap.coe_coe, map_smul, hbk k.1, smul_smul,
      inv_mul_cancel₀ hk_pos.ne', one_smul]
  have hrange_le : LinearMap.range (empiricalGram g).toLinearMap ≤
      Submodule.span ℝ (Set.range g) := by
    rintro y ⟨x, rfl⟩; rw [ContinuousLinearMap.coe_coe, empiricalGram_apply]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hlin := b.orthonormal.linearIndependent.comp (Subtype.val : I → _) Subtype.val_injective
  have hdim : I.card ≤ Fintype.card κ := by
    have hcard_span : Module.finrank ℝ (Submodule.span ℝ (Set.range fun k : I ↦ b k.1)) = I.card :=
      (finrank_span_eq_card hlin).trans (Fintype.card_coe I)
    exact hcard_span ▸ (Submodule.finrank_mono (hsub_range.trans hrange_le)).trans
      (finrank_range_le_card g)
  rw [Fin.card_Iic] at hdim; omega

/-- Top-`m` eigenspace exact capture when `Fintype.card κ ≤ m`: for the top `m` ordered
eigenvectors `J = {i | (i : ℕ) < m}` of `empiricalGram g`, every `g j₀` has zero projection loss. -/
theorem norm_starProjection_topModes_empiricalGram_eq_of_card_le (g : κ → E) {m : ℕ}
    (hcard : Fintype.card κ ≤ m) (j₀ : κ) :
    let hG := (isSelfAdjoint_empiricalGram g).isSymmetric; let b := hG.eigenvectorBasis rfl
    let J : Finset (Fin (Module.finrank ℝ E)) := Finset.univ.filter (fun i ↦ (i : ℕ) < m)
    ‖(Submodule.span ℝ (b '' (J : Set (Fin (Module.finrank ℝ E))))).starProjection (g j₀)‖ ^ 2 =
      ‖g j₀‖ ^ 2 := by
  intro hG b _
  refine norm_starProjection_empiricalGram_eq_of_activeModes_subset g b (hG.eigenvalues rfl)
    (hG.apply_eigenvectorBasis rfl) (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩) j₀
  by_contra hnot_lt; exact ((mem_activeModes _ i).mp hi)
    (eigenvalues_empiricalGram_eq_zero_of_card_le g hcard i (Nat.le_of_not_lt hnot_lt))

/-- Top-`m` eigenspace membership when `Fintype.card κ ≤ m`: for the top `m` ordered
eigenvectors `J = {i | (i : ℕ) < m}` of `empiricalGram g`, every `g j₀` belongs to
`Submodule.span ℝ (b '' (J : Set (Fin (Module.finrank ℝ E))))`. -/
theorem mem_span_topModes_empiricalGram_of_card_le (g : κ → E) {m : ℕ}
    (hcard : Fintype.card κ ≤ m) (j₀ : κ) :
    let hG := (isSelfAdjoint_empiricalGram g).isSymmetric; let b := hG.eigenvectorBasis rfl
    let J : Finset (Fin (Module.finrank ℝ E)) := Finset.univ.filter (fun i ↦ (i : ℕ) < m)
    g j₀ ∈ Submodule.span ℝ (b '' (J : Set (Fin (Module.finrank ℝ E)))) := by
  intro hG b _
  refine mem_span_empiricalGram_of_activeModes_subset g b (hG.eigenvalues rfl)
    (hG.apply_eigenvectorBasis rfl) (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩) j₀
  by_contra hnot_lt; exact ((mem_activeModes _ i).mp hi)
    (eigenvalues_empiricalGram_eq_zero_of_card_le g hcard i (Nat.le_of_not_lt hnot_lt))

end EmpiricalGramFiniteDim

/-! ### Concrete nontrivial witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section ConcreteWitnesses

/-- Eigenvalue pair `(-1, 2)` of a prototype indefinite 2D saddle Hessian. -/
private def saddleEigenvaluesTwo : Fin 2 → ℝ := ![-1, 2]

private theorem saddleEigenvaluesTwo_def : saddleEigenvaluesTwo = ![-1, 2] := by rfl

private theorem saddleEigenvaluesTwo_zero : saddleEigenvaluesTwo 0 = -1 := by rfl

private theorem saddleEigenvaluesTwo_one : saddleEigenvaluesTwo 1 = 2 := by rfl

/-- Concrete indefinite self-adjoint saddle operator `diag(-1, 2)` on `EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def saddleDiagTwo :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ∑ i : Fin 2, saddleEigenvaluesTwo i • InnerProductSpace.rankOne ℝ
    (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i)

private theorem saddleDiagTwo_def :
    saddleDiagTwo = ∑ i : Fin 2, saddleEigenvaluesTwo i • InnerProductSpace.rankOne ℝ
      (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i) := by rfl

/-- `saddleDiagTwo` acts diagonally on the standard basis with eigenvalues `(-1, 2)`. -/
private theorem saddleDiagTwo_apply_basisFun (i : Fin 2) :
    saddleDiagTwo (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      saddleEigenvaluesTwo i • EuclideanSpace.basisFun (Fin 2) ℝ i := by
  set e := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [saddleDiagTwo_def, sum_apply, Finset.sum_eq_single i]
  · rw [smul_apply, InnerProductSpace.rankOne_apply, real_inner_self_eq_norm_sq,
      e.orthonormal.1 i, one_pow, one_smul]
  · intro j _ hji
    have horth : ⟪EuclideanSpace.basisFun (Fin 2) ℝ j, e i⟫_ℝ = 0 := e.orthonormal.2 hji
    rw [smul_apply, InnerProductSpace.rankOne_apply, horth, zero_smul, smul_zero]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

/-- `saddleDiagTwo` is self-adjoint. -/
private theorem isSelfAdjoint_saddleDiagTwo : IsSelfAdjoint saddleDiagTwo := by
  set e := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
  simp only [ContinuousLinearMap.coe_coe, saddleDiagTwo_def, sum_apply, smul_apply,
    InnerProductSpace.rankOne_apply, smul_smul, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [real_inner_comm x (e i)]; ring

/-- The effective spectral condition number of `diag(-1, 2)` equals `2`. -/
private theorem effectiveCondNumber_saddleEigenvaluesTwo :
    effectiveCondNumber saddleEigenvaluesTwo = 2 := by
  have hact : activeModes saddleEigenvaluesTwo = Finset.univ := by
    ext i; fin_cases i <;>
      simp [mem_activeModes, saddleEigenvaluesTwo_zero, saddleEigenvaluesTwo_one]
  have hne : (activeModes saddleEigenvaluesTwo).Nonempty := hact ▸ Finset.univ_nonempty
  rw [effectiveCondNumber_of_nonempty hne]
  have hsup : (activeModes saddleEigenvaluesTwo).sup' hne
      (fun i ↦ |saddleEigenvaluesTwo i|) = 2 := by
    refine le_antisymm (Finset.sup'_le hne _ fun i _ ↦ by
      fin_cases i <;> norm_num [saddleEigenvaluesTwo_zero, saddleEigenvaluesTwo_one]) ?_
    have h1 : (1 : Fin 2) ∈ activeModes saddleEigenvaluesTwo := by simp [hact]
    have hle := Finset.le_sup' (fun i ↦ |saddleEigenvaluesTwo i|) h1
    norm_num [saddleEigenvaluesTwo_one] at hle ⊢
  have hinf : (activeModes saddleEigenvaluesTwo).inf' hne
      (fun i ↦ |saddleEigenvaluesTwo i|) = 1 := by
    refine le_antisymm ?_ (Finset.le_inf' hne _ fun i _ ↦ by
      fin_cases i <;> norm_num [saddleEigenvaluesTwo_zero, saddleEigenvaluesTwo_one])
    have h0 : (0 : Fin 2) ∈ activeModes saddleEigenvaluesTwo := by simp [hact]
    have hle := Finset.inf'_le (fun i ↦ |saddleEigenvaluesTwo i|) h0
    norm_num [saddleEigenvaluesTwo_zero] at hle ⊢
  rw [hsup, hinf, div_one]

/-- Concrete 2D saddle witness (`H = diag(-1, 2)`) demonstrating indefiniteness,
`effectiveCondNumber = 2`, the `powerRegShaper` limit `2 ^ (p + 1) > 1` as `δ → ∞` (non-flattening
sharpness witness), and the `invSatShaper` limit `1` as `δ → 0⁺`. -/
private theorem saddleDiagTwo_shaping_limits_witness {p : ℝ} (hp : 0 < p) :
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    ⟪e 0, saddleDiagTwo (e 0)⟫_ℝ = -1 ∧ ⟪e 1, saddleDiagTwo (e 1)⟫_ℝ = 2 ∧
    effectiveCondNumber saddleEigenvaluesTwo = 2 ∧ 1 < (2 : ℝ) ^ (p + 1) ∧
    Filter.Tendsto (fun δ : ℝ ↦ effectiveCondNumber
        (fun i ↦ powerRegShaper p δ (saddleEigenvaluesTwo i) * saddleEigenvaluesTwo i))
      Filter.atTop (𝓝 ((2 : ℝ) ^ (p + 1))) ∧
    ¬Filter.Tendsto (fun δ : ℝ ↦ effectiveCondNumber
        (fun i ↦ powerRegShaper p δ (saddleEigenvaluesTwo i) * saddleEigenvaluesTwo i))
      Filter.atTop (𝓝 1) ∧
    Filter.Tendsto (fun δ : ℝ ↦ effectiveCondNumber
        (fun i ↦ invSatShaper δ (saddleEigenvaluesTwo i) * saddleEigenvaluesTwo i))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
  intro e
  have he0 : ⟪e 0, saddleDiagTwo (e 0)⟫_ℝ = -1 := by
    rw [saddleDiagTwo_apply_basisFun 0, saddleEigenvaluesTwo_zero, real_inner_smul_right,
      real_inner_self_eq_norm_sq, e.orthonormal.1 0]; norm_num
  have he1 : ⟪e 1, saddleDiagTwo (e 1)⟫_ℝ = 2 := by
    rw [saddleDiagTwo_apply_basisFun 1, saddleEigenvaluesTwo_one, real_inner_smul_right,
      real_inner_self_eq_norm_sq, e.orthonormal.1 1]; norm_num
  have hne : (activeModes saddleEigenvaluesTwo).Nonempty :=
    ⟨0, (mem_activeModes _ 0).mpr (by norm_num [saddleEigenvaluesTwo_zero])⟩
  have hgt : 1 < (2 : ℝ) ^ (p + 1) := by
    simpa using Real.rpow_lt_rpow zero_le_one one_lt_two (by linarith : 0 < p + 1)
  have hlim_pow := tendsto_effectiveCondNumber_powerRegShaper hp hne
  rw [effectiveCondNumber_saddleEigenvaluesTwo] at hlim_pow
  exact ⟨he0, he1, effectiveCondNumber_saddleEigenvaluesTwo, hgt, hlim_pow,
    not_tendsto_effectiveCondNumber_powerRegShaper_one hp (μ := saddleEigenvaluesTwo)
      ⟨0, 1, by norm_num [saddleEigenvaluesTwo_zero], by norm_num [saddleEigenvaluesTwo_one],
        by norm_num [saddleEigenvaluesTwo_zero, saddleEigenvaluesTwo_one]⟩,
    tendsto_effectiveCondNumber_invSatShaper saddleEigenvaluesTwo⟩

/-- Concrete 2D empirical Gram alignment witness: orthogonal gradients `2 • e 0` and `e 1` have
exact top-1 residual `‖S_1ᗮ.starProjection (g 1)‖ ^ 2 = 1` (attaining `∑_{i ∉ {0}} μ_i = 1`) and
exact zero loss when retaining `m = 2` modes. -/
private theorem empiricalGram_two_alignment_witness :
    ∃ g : Fin 2 → EuclideanSpace ℝ (Fin 2), let e := EuclideanSpace.basisFun (Fin 2) ℝ
      let S₁ := Submodule.span ℝ (e '' (({0} : Finset (Fin 2)) : Set (Fin 2)))
      let S₂ := Submodule.span ℝ (e '' ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)))
      (∀ i, empiricalGram g (e i) = (![4, 1] i : ℝ) • e i) ∧ ‖S₁ᗮ.starProjection (g 1)‖ ^ 2 = 1 ∧
      (∀ j, ‖S₂.starProjection (g j)‖ ^ 2 = ‖g j‖ ^ 2) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun j ↦ if j = 0 then (2 : ℝ) • e 0 else e 1
  have hg0 : g 0 = (2 : ℝ) • e 0 := rfl; have hg1 : g 1 = e 1 := rfl
  have heig : ∀ i : Fin 2, empiricalGram g (e i) = (![4, 1] i : ℝ) • e i := fun i ↦ by
    rw [empiricalGram_apply, Fin.sum_univ_two, hg0, hg1]; fin_cases i
    · have h01 : ⟪e 1, e 0⟫_ℝ = 0 := e.orthonormal.2 (by decide)
      simp [real_inner_smul_left, e.orthonormal.1 0, h01, smul_smul]; norm_num
    · have h10 : ⟪e 0, e 1⟫_ℝ = 0 := e.orthonormal.2 (by decide)
      simp [real_inner_smul_left, e.orthonormal.1 1, h10]
  refine ⟨g, heig, ?_, fun j ↦ norm_starProjection_empiricalGram_eq_of_activeModes_subset g e
    ![4, 1] heig (Finset.subset_univ _) j⟩
  rw [norm_starProjection_orthogonal_span_sq e {0} (g 1), hg1,
    (by decide : (Finset.univ \ ({0} : Finset (Fin 2))) = {1}), Finset.sum_singleton,
    real_inner_self_eq_norm_sq, e.orthonormal.1 1]; norm_num

end ConcreteWitnesses

end PaperLib.Optimization
