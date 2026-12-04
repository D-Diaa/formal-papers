/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.Analysis.Spectral.DiagonalFredholm

import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# Hilbert-Basis Diagonal Extensions and Spherical Harmonic Spectral Multipliers

Extends the canonical real Hilbert-basis diagonal operator `HilbertBasis.diagonalCLM`
(`PaperLib.Analysis.Spectral.DiagonalFredholm`) with extensionality on a `HilbertBasis`,
scalar-multiple and partial-orthogonality identities, invariant-submodule restriction
`PaperLib.HilbertBasis.diagonalSubmoduleCLM`, operator-norm bounds
`PaperLib.ContinuousLinearMap.opNorm_restrict_le`, compactness on closed invariant submodules, and
invariance of orthogonal complements `(Submodule.span ℝ (b '' S))ᗮ`.

Specializing `HilbertBasis.diagonalCLM` to the pure-degree orthonormal bases
`MvPolynomial.sphericalHarmonicHilbertBasis` and
`MvPolynomial.sphericalHarmonicToSphereHilbertBasis` on $S^{n-1} \subset \mathbb{R}^n$ ($n \ge 2$)
yields pure-degree modal multiplier operators on $L^2(\nu)$ and $L^2(\mu_{S^{n-1}})$, including
the compact self-adjoint Laplace–Beltrami resolvent $(I - \Delta)^{-1}$ and the zero-mean inverse
Laplacian $\Delta^{-1}$ on $L^2(S^{n-1})$.

## Main declarations

* `PaperLib.ContinuousLinearMap.opNorm_restrict_le`,
  `PaperLib.HilbertBasis.ext_of_hilbertBasis`, `PaperLib.HilbertBasis.bddAbove_abs_smul`,
  `PaperLib.HilbertBasis.smul_diagonalCLM`,
  `PaperLib.HilbertBasis.diagonalCLM_eq_smul_of_eq_or_inner_eq_zero`.
* `PaperLib.HilbertBasis.diagonalSubmoduleCLM`,
  `PaperLib.HilbertBasis.diagonalSubmoduleCLM_def`,
  `PaperLib.HilbertBasis.coe_diagonalSubmoduleCLM_apply`,
  `PaperLib.HilbertBasis.norm_diagonalSubmoduleCLM_le`,
  `PaperLib.HilbertBasis.isCompactOperator_diagonalSubmoduleCLM`,
  `PaperLib.HilbertBasis.mapsTo_diagonalCLM_orthogonal_span`.
* `PaperLib.MvPolynomial.sphericalHarmonicDiagOp`,
  `PaperLib.MvPolynomial.sphericalHarmonicDiagOp_def`,
  `PaperLib.MvPolynomial.norm_sphericalHarmonicDiagOp_le`,
  `PaperLib.MvPolynomial.sphericalHarmonicDiagOp_apply_basis`,
  `PaperLib.MvPolynomial.sphericalHarmonicDiagOp_apply_of_mem`,
  `PaperLib.MvPolynomial.isSelfAdjoint_sphericalHarmonicDiagOp`,
  `PaperLib.MvPolynomial.sphericalHarmonicDiagOp_comp`,
  `PaperLib.MvPolynomial.sphericalHarmonicDiagOp_congr`,
  `PaperLib.MvPolynomial.sphericalHarmonicDiagOp_smul`,
  `PaperLib.MvPolynomial.isCompactOperator_sphericalHarmonicDiagOp`.
* `PaperLib.MvPolynomial.sphericalHarmonicToSphereDiagOp`,
  `PaperLib.MvPolynomial.sphericalHarmonicToSphereDiagOp_def`,
  `PaperLib.MvPolynomial.norm_sphericalHarmonicToSphereDiagOp_le`,
  `PaperLib.MvPolynomial.sphericalHarmonicToSphereDiagOp_apply_basis`,
  `PaperLib.MvPolynomial.sphericalHarmonicToSphereDiagOp_apply_of_mem`,
  `PaperLib.MvPolynomial.isSelfAdjoint_sphericalHarmonicToSphereDiagOp`,
  `PaperLib.MvPolynomial.sphericalHarmonicToSphereDiagOp_comp`,
  `PaperLib.MvPolynomial.sphericalHarmonicToSphereDiagOp_congr`,
  `PaperLib.MvPolynomial.sphericalHarmonicToSphereDiagOp_smul`,
  `PaperLib.MvPolynomial.isCompactOperator_sphericalHarmonicToSphereDiagOp`.
* `PaperLib.MvPolynomial.sphereResolventDiagOp`,
  `PaperLib.MvPolynomial.sphereResolventDiagOp_def`,
  `PaperLib.MvPolynomial.norm_sphereResolventDiagOp_le`,
  `PaperLib.MvPolynomial.isSelfAdjoint_sphereResolventDiagOp`,
  `PaperLib.MvPolynomial.isCompactOperator_sphereResolventDiagOp`,
  `PaperLib.MvPolynomial.sphereLaplaceInvOp`,
  `PaperLib.MvPolynomial.sphereLaplaceInvOp_def`,
  `PaperLib.MvPolynomial.norm_sphereLaplaceInvOp_le`,
  `PaperLib.MvPolynomial.isSelfAdjoint_sphereLaplaceInvOp`,
  `PaperLib.MvPolynomial.isCompactOperator_sphereLaplaceInvOp`.
* Infinite-dimensionality and sharpness:
  `PaperLib.MvPolynomial.not_finiteDimensional_lp_sphere`,
  `PaperLib.MvPolynomial.not_isCompactOperator_sphericalHarmonicToSphereDiagOp_one`.

## References

* John B. Conway, *A Course in Functional Analysis*, 2nd ed., Grad. Texts Math. 96,
  Springer, 1990 (ISBN 0-387-97245-5).
* Kendall Atkinson and Weimin Han, *Spherical Harmonics and Approximations on the Unit Sphere:
  An Introduction*, Lecture Notes in Math., Springer, 2012
  (DOI: 10.1007/978-3-642-25983-8).
* Feng Dai and Yuan Xu, *Approximation Theory and Harmonic Analysis on Spheres and Balls*,
  CMS Books in Mathematics, Springer, 2013 (DOI: 10.1007/978-1-4614-6660-4).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace lp

namespace PaperLib

namespace ContinuousLinearMap

section SubmoduleRestrict

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Restricting a continuous linear endomorphism to an invariant submodule does not increase its
operator norm. -/
theorem opNorm_restrict_le {M : Submodule 𝕜 E} (T : E →L[𝕜] E) (hM : ∀ x ∈ M, T x ∈ M) :
    ‖T.restrict hM‖ ≤ ‖T‖ :=
  _root_.ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ T.le_opNorm x.1

end SubmoduleRestrict

end ContinuousLinearMap

namespace HilbertBasis

section Ext

variable {𝕜 ι H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Two bounded linear operators on `H` agreeing on all vectors of a `HilbertBasis` are equal. -/
theorem ext_of_hilbertBasis (b : _root_.HilbertBasis ι 𝕜 H) {S₁ S₂ : H →L[𝕜] H}
    (h : ∀ i, S₁ (b i) = S₂ (b i)) : S₁ = S₂ := by
  refine _root_.ContinuousLinearMap.ext fun x ↦ ?_
  refine ((b.hasSum_repr x).map S₁ S₁.continuous).unique
    (((b.hasSum_repr x).map S₂ S₂.continuous).congr_fun fun i ↦ ?_)
  simp only [Function.comp_apply, map_smul, h i]

end Ext

section RealDiagonalExtensions

/-- Scaling a bounded real multiplier by `c : ℝ` preserves boundedness of absolute values. -/
theorem bddAbove_abs_smul {ι : Type*} (c : ℝ) {μ : ι → ℝ}
    (hμ : BddAbove (Set.range fun i ↦ |μ i|)) : BddAbove (Set.range fun i ↦ |c * μ i|) := by
  obtain ⟨C, hC⟩ := hμ
  refine ⟨|c| * max C 0, ?_⟩
  rintro _ ⟨i, rfl⟩
  change |c * μ i| ≤ |c| * max C 0
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((hC ⟨i, rfl⟩).trans (le_max_left _ _)) (abs_nonneg c)

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Scalar multiplication of `HilbertBasis.diagonalCLM` multiplies diagonal weights by `c`. -/
theorem smul_diagonalCLM (b : _root_.HilbertBasis ι ℝ H) (c : ℝ) {μ : ι → ℝ}
    (hμ : BddAbove (Set.range fun i ↦ |μ i|)) (hcμ : BddAbove (Set.range fun i ↦ |c * μ i|)) :
    c • b.diagonalCLM μ hμ = b.diagonalCLM (fun i ↦ c * μ i) hcμ := by
  refine ext_of_hilbertBasis b fun i ↦ ?_
  rw [smul_apply, _root_.HilbertBasis.diagonalCLM_basis,
    _root_.HilbertBasis.diagonalCLM_basis, smul_smul]

/-- If `x` has zero inner product against every basis vector where `μ i ≠ c`, then
`b.diagonalCLM μ hμ x = c • x`. -/
theorem diagonalCLM_eq_smul_of_eq_or_inner_eq_zero (b : _root_.HilbertBasis ι ℝ H) {μ : ι → ℝ}
    (hμ : BddAbove (Set.range fun i ↦ |μ i|)) {c : ℝ} {x : H}
    (hx : ∀ i, μ i = c ∨ ⟪b i, x⟫_ℝ = 0) :
    b.diagonalCLM μ hμ x = c • x := by
  refine b.repr.injective ?_
  ext i
  rw [_root_.HilbertBasis.repr_diagonalCLM_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul]
  rcases hx i with h | h
  · rw [h]
  · rw [b.repr_apply_apply, h, mul_zero, mul_zero]

/-- Restriction of `HilbertBasis.diagonalCLM b μ hμ` to an invariant submodule `M ≤ H`. -/
def diagonalSubmoduleCLM (b : _root_.HilbertBasis ι ℝ H) (μ : ι → ℝ)
    (hμ : BddAbove (Set.range fun i ↦ |μ i|)) {M : Submodule ℝ H}
    (hM : ∀ x ∈ M, b.diagonalCLM μ hμ x ∈ M) : M →L[ℝ] M :=
  (b.diagonalCLM μ hμ).restrict hM

/-- Definitional unfolding of `PaperLib.HilbertBasis.diagonalSubmoduleCLM`. -/
theorem diagonalSubmoduleCLM_def (b : _root_.HilbertBasis ι ℝ H) (μ : ι → ℝ)
    (hμ : BddAbove (Set.range fun i ↦ |μ i|)) {M : Submodule ℝ H}
    (hM : ∀ x ∈ M, b.diagonalCLM μ hμ x ∈ M) :
    diagonalSubmoduleCLM b μ hμ hM = (b.diagonalCLM μ hμ).restrict hM := by rfl

/-- Underlying vector coercion of `PaperLib.HilbertBasis.diagonalSubmoduleCLM`. -/
@[simp, grind =]
theorem coe_diagonalSubmoduleCLM_apply (b : _root_.HilbertBasis ι ℝ H) (μ : ι → ℝ)
    (hμ : BddAbove (Set.range fun i ↦ |μ i|)) {M : Submodule ℝ H}
    (hM : ∀ x ∈ M, b.diagonalCLM μ hμ x ∈ M) (x : M) :
    (diagonalSubmoduleCLM b μ hμ hM x : H) = b.diagonalCLM μ hμ x.1 := by rfl

/-- Operator-norm bound `‖diagonalSubmoduleCLM b μ hμ hM‖ ≤ C` when `0 ≤ C` and
`∀ i, |μ i| ≤ C`. -/
theorem norm_diagonalSubmoduleCLM_le (b : _root_.HilbertBasis ι ℝ H) (μ : ι → ℝ)
    (hμ : BddAbove (Set.range fun i ↦ |μ i|)) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ i, |μ i| ≤ C)
    {M : Submodule ℝ H} (hM : ∀ x ∈ M, b.diagonalCLM μ hμ x ∈ M) :
    ‖diagonalSubmoduleCLM b μ hμ hM‖ ≤ C :=
  (PaperLib.ContinuousLinearMap.opNorm_restrict_le (b.diagonalCLM μ hμ) hM).trans
    (b.norm_diagonalCLM_le μ hμ hC hbound)

/-- Compactness of `PaperLib.HilbertBasis.diagonalSubmoduleCLM` when weights tend to zero along
`Filter.cofinite`. -/
theorem isCompactOperator_diagonalSubmoduleCLM (b : _root_.HilbertBasis ι ℝ H) {μ : ι → ℝ}
    (hμ : BddAbove (Set.range fun i ↦ |μ i|)) {M : Submodule ℝ H}
    (hM : ∀ x ∈ M, b.diagonalCLM μ hμ x ∈ M) (hM_closed : IsClosed (M : Set H))
    (ht : Tendsto μ cofinite (𝓝 0)) :
    IsCompactOperator (diagonalSubmoduleCLM b μ hμ hM) :=
  (b.isCompactOperator_diagonalCLM ht hμ).restrict (fun x hx ↦ hM x hx) hM_closed

/-- The orthogonal complement of the span of any subset of a real Hilbert basis is invariant under
every diagonal operator along that basis. -/
theorem mapsTo_diagonalCLM_orthogonal_span (b : _root_.HilbertBasis ι ℝ H) (μ : ι → ℝ)
    (hμ : BddAbove (Set.range fun i ↦ |μ i|)) (S : Set ι) :
    ∀ x ∈ (Submodule.span ℝ (b '' S))ᗮ,
      b.diagonalCLM μ hμ x ∈ (Submodule.span ℝ (b '' S))ᗮ := by
  intro x hx
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro y hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨i, hiS, rfl⟩
    rw [← b.inner_diagonalCLM_symm, _root_.HilbertBasis.diagonalCLM_basis, real_inner_smul_left]
    have hix : ⟪b i, x⟫_ℝ = 0 := hx (b i) (Submodule.subset_span ⟨i, hiS, rfl⟩)
    rw [hix, mul_zero]
  | zero => simp
  | add u v _ _ ihu ihv => rw [inner_add_left, ihu, ihv, add_zero]
  | smul c u _ ihu => rw [inner_smul_left, ihu, mul_zero]

end RealDiagonalExtensions

end HilbertBasis

namespace MvPolynomial

open _root_.MvPolynomial

section SphericalHarmonicDiag

variable {σ : Type*} [Fintype σ] [Nonempty σ]

private lemma tendsto_cofinite_sigma_of_tendsto_atTop {m : ℕ → ℕ} {μ : ℕ → ℝ}
    (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun idx : Σ d : ℕ, Fin (m d) ↦ μ idx.1) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds] at hμ ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hμ ε hε)
  refine eventually_cofinite.mpr ?_
  have hsub : {idx : Σ d : ℕ, Fin (m d) | ¬ dist (μ idx.1) 0 < ε} ⊆
      ((Finset.range N).sigma fun d ↦ (Finset.univ : Finset (Fin (m d))) : Set _) := by
    intro idx hidx
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_univ, and_true]
    by_contra hlt
    apply hidx
    have hge : N ≤ idx.1 := not_lt.mp hlt
    simpa [Real.dist_eq, sub_zero] using hN idx.1 hge
  exact ((Finset.range N).sigma fun d ↦ (Finset.univ : Finset (Fin (m d)))).finite_toSet.subset
    hsub

/-- Pure-degree modal multiplier operator on `L²(uniformSphereMeasure)` acting by `μ d` on
degree-`d` spherical harmonics. -/
def sphericalHarmonicDiagOp (μ : ℕ → ℝ) {C : ℝ} (hμ : ∀ d, |μ d| ≤ C) :
    Lp ℝ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ σ)) →L[ℝ]
      Lp ℝ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ σ)) :=
  (sphericalHarmonicHilbertBasis (σ := σ)).diagonalCLM (fun idx ↦ μ idx.1)
    (_root_.HilbertBasis.bddAbove_abs_of_forall_le fun idx ↦ hμ idx.1)

/-- Definitional unfolding of `PaperLib.MvPolynomial.sphericalHarmonicDiagOp`. -/
theorem sphericalHarmonicDiagOp_def (μ : ℕ → ℝ) {C : ℝ} (hμ : ∀ d, |μ d| ≤ C) :
    sphericalHarmonicDiagOp (σ := σ) μ hμ =
      (sphericalHarmonicHilbertBasis (σ := σ)).diagonalCLM (fun idx ↦ μ idx.1)
        (_root_.HilbertBasis.bddAbove_abs_of_forall_le fun idx ↦ hμ idx.1) := by rfl

/-- Operator-norm bound `‖sphericalHarmonicDiagOp μ hμ‖ ≤ C` when `0 ≤ C`. -/
theorem norm_sphericalHarmonicDiagOp_le (μ : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hμ : ∀ d, |μ d| ≤ C) :
    ‖sphericalHarmonicDiagOp (σ := σ) μ hμ‖ ≤ C := by
  rw [sphericalHarmonicDiagOp_def]
  exact _root_.HilbertBasis.norm_diagonalCLM_le _ _ _ hC fun idx ↦ hμ idx.1

/-- Action of `PaperLib.MvPolynomial.sphericalHarmonicDiagOp` on each pure-degree basis vector. -/
@[simp, grind =]
theorem sphericalHarmonicDiagOp_apply_basis (μ : ℕ → ℝ) {C : ℝ} (hμ : ∀ d, |μ d| ≤ C)
    (idx : Σ d : ℕ, Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule σ d))) :
    sphericalHarmonicDiagOp (σ := σ) μ hμ (sphericalHarmonicHilbertBasis idx) =
      μ idx.1 • sphericalHarmonicHilbertBasis idx := by
  rw [sphericalHarmonicDiagOp_def, _root_.HilbertBasis.diagonalCLM_basis]

/-- Exact modal eigenvalue action of `PaperLib.MvPolynomial.sphericalHarmonicDiagOp` on degree-`d`
spherical harmonics in `L²(uniformSphereMeasure)`. -/
theorem sphericalHarmonicDiagOp_apply_of_mem (μ : ℕ → ℝ) {C : ℝ} (hμ : ∀ d, |μ d| ≤ C)
    {d : ℕ} {f : Lp ℝ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ σ))}
    (hf : f ∈ sphericalHarmonicLpSubmodule σ d) :
    sphericalHarmonicDiagOp (σ := σ) μ hμ f = μ d • f := by
  rw [sphericalHarmonicDiagOp_def]
  exact PaperLib.HilbertBasis.diagonalCLM_eq_smul_of_eq_or_inner_eq_zero _ _ fun idx ↦ by
    by_cases heq : idx.1 = d
    · exact Or.inl (congrArg μ heq)
    · exact Or.inr (orthogonalFamily_sphericalHarmonicLpSubmodule (σ := σ) heq
        ⟨_, sphericalHarmonicHilbertBasis_mem idx⟩ ⟨f, hf⟩)

/-- Self-adjointness of `PaperLib.MvPolynomial.sphericalHarmonicDiagOp`. -/
theorem isSelfAdjoint_sphericalHarmonicDiagOp (μ : ℕ → ℝ) {C : ℝ} (hμ : ∀ d, |μ d| ≤ C) :
    IsSelfAdjoint (sphericalHarmonicDiagOp (σ := σ) μ hμ) := by
  rw [sphericalHarmonicDiagOp_def]
  exact _root_.HilbertBasis.isSelfAdjoint_diagonalCLM _ _ _

/-- Composition of pure-degree multipliers on `L²(uniformSphereMeasure)` multiplies weights. -/
theorem sphericalHarmonicDiagOp_comp (μ₁ μ₂ : ℕ → ℝ) {C₁ C₂ : ℝ}
    (hμ₁ : ∀ d, |μ₁ d| ≤ C₁) (hμ₂ : ∀ d, |μ₂ d| ≤ C₂)
    (hμ₁₂ : ∀ d, |μ₁ d * μ₂ d| ≤ C₁ * C₂) :
    (sphericalHarmonicDiagOp (σ := σ) μ₁ hμ₁).comp (sphericalHarmonicDiagOp (σ := σ) μ₂ hμ₂) =
      sphericalHarmonicDiagOp (σ := σ) (fun d ↦ μ₁ d * μ₂ d) hμ₁₂ := by
  rw [sphericalHarmonicDiagOp_def, sphericalHarmonicDiagOp_def, sphericalHarmonicDiagOp_def]
  exact _root_.HilbertBasis.diagonalCLM_comp _ _ _ _

/-- Equality of pure-degree multipliers on `L²(uniformSphereMeasure)` with equal weights. -/
theorem sphericalHarmonicDiagOp_congr (μ₁ μ₂ : ℕ → ℝ) {C₁ C₂ : ℝ}
    (hμ₁ : ∀ d, |μ₁ d| ≤ C₁) (hμ₂ : ∀ d, |μ₂ d| ≤ C₂) (h : ∀ d, μ₁ d = μ₂ d) :
    sphericalHarmonicDiagOp (σ := σ) μ₁ hμ₁ =
      sphericalHarmonicDiagOp (σ := σ) μ₂ hμ₂ := by
  rw [sphericalHarmonicDiagOp_def, sphericalHarmonicDiagOp_def]
  exact _root_.HilbertBasis.diagonalCLM_congr _ _ _ fun idx ↦ h idx.1

/-- Scalar multiplication of a pure-degree multiplier on `L²(uniformSphereMeasure)`. -/
theorem sphericalHarmonicDiagOp_smul (c : ℝ) (μ : ℕ → ℝ) {C : ℝ}
    (hμ : ∀ d, |μ d| ≤ C) (hcμ : ∀ d, |c * μ d| ≤ |c| * C) :
    c • sphericalHarmonicDiagOp (σ := σ) μ hμ =
      sphericalHarmonicDiagOp (σ := σ) (fun d ↦ c * μ d) hcμ := by
  rw [sphericalHarmonicDiagOp_def, sphericalHarmonicDiagOp_def]
  exact PaperLib.HilbertBasis.smul_diagonalCLM _ c _ _

/-- Compactness of `PaperLib.MvPolynomial.sphericalHarmonicDiagOp` when `μ d → 0` as `d → ∞`. -/
theorem isCompactOperator_sphericalHarmonicDiagOp (μ : ℕ → ℝ) {C : ℝ} (hμ : ∀ d, |μ d| ≤ C)
    (ht : Tendsto μ atTop (𝓝 0)) :
    IsCompactOperator (sphericalHarmonicDiagOp (σ := σ) μ hμ) := by
  rw [sphericalHarmonicDiagOp_def]
  exact _root_.HilbertBasis.isCompactOperator_diagonalCLM _
    (tendsto_cofinite_sigma_of_tendsto_atTop ht) _

/-- Pure-degree modal multiplier operator on `L²(volume.toSphere)` acting by `μ d` on degree-`d`
spherical harmonics. -/
def sphericalHarmonicToSphereDiagOp (μ : ℕ → ℝ) {C : ℝ} (hμ : ∀ d, |μ d| ≤ C) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ σ)).toSphere →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ σ)).toSphere :=
  (sphericalHarmonicToSphereHilbertBasis (σ := σ)).diagonalCLM (fun idx ↦ μ idx.1)
    (_root_.HilbertBasis.bddAbove_abs_of_forall_le fun idx ↦ hμ idx.1)

/-- Definitional unfolding of `PaperLib.MvPolynomial.sphericalHarmonicToSphereDiagOp`. -/
theorem sphericalHarmonicToSphereDiagOp_def (μ : ℕ → ℝ) {C : ℝ} (hμ : ∀ d, |μ d| ≤ C) :
    sphericalHarmonicToSphereDiagOp (σ := σ) μ hμ =
      (sphericalHarmonicToSphereHilbertBasis (σ := σ)).diagonalCLM (fun idx ↦ μ idx.1)
        (_root_.HilbertBasis.bddAbove_abs_of_forall_le fun idx ↦ hμ idx.1) := by rfl

/-- Operator-norm bound `‖sphericalHarmonicToSphereDiagOp μ hμ‖ ≤ C` when `0 ≤ C`. -/
theorem norm_sphericalHarmonicToSphereDiagOp_le (μ : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hμ : ∀ d, |μ d| ≤ C) :
    ‖sphericalHarmonicToSphereDiagOp (σ := σ) μ hμ‖ ≤ C := by
  rw [sphericalHarmonicToSphereDiagOp_def]
  exact _root_.HilbertBasis.norm_diagonalCLM_le _ _ _ hC fun idx ↦ hμ idx.1

/-- Action of `PaperLib.MvPolynomial.sphericalHarmonicToSphereDiagOp` on each pure-degree basis
vector. -/
@[simp, grind =]
theorem sphericalHarmonicToSphereDiagOp_apply_basis (μ : ℕ → ℝ) {C : ℝ} (hμ : ∀ d, |μ d| ≤ C)
    (idx : Σ d : ℕ, Fin (Module.finrank ℝ (sphericalHarmonicToSphereLpSubmodule σ d))) :
    sphericalHarmonicToSphereDiagOp (σ := σ) μ hμ (sphericalHarmonicToSphereHilbertBasis idx) =
      μ idx.1 • sphericalHarmonicToSphereHilbertBasis idx := by
  rw [sphericalHarmonicToSphereDiagOp_def, _root_.HilbertBasis.diagonalCLM_basis]

/-- Exact modal eigenvalue action of `PaperLib.MvPolynomial.sphericalHarmonicToSphereDiagOp` on
degree-`d` spherical harmonics in `L²(volume.toSphere)`. -/
theorem sphericalHarmonicToSphereDiagOp_apply_of_mem (μ : ℕ → ℝ) {C : ℝ} (hμ : ∀ d, |μ d| ≤ C)
    {d : ℕ} {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ σ)).toSphere}
    (hf : f ∈ sphericalHarmonicToSphereLpSubmodule σ d) :
    sphericalHarmonicToSphereDiagOp (σ := σ) μ hμ f = μ d • f := by
  rw [sphericalHarmonicToSphereDiagOp_def]
  exact PaperLib.HilbertBasis.diagonalCLM_eq_smul_of_eq_or_inner_eq_zero _ _ fun idx ↦ by
    by_cases heq : idx.1 = d
    · exact Or.inl (congrArg μ heq)
    · exact Or.inr (orthogonalFamily_sphericalHarmonicToSphereLpSubmodule (σ := σ) heq
        ⟨_, sphericalHarmonicToSphereHilbertBasis_mem idx⟩ ⟨f, hf⟩)

/-- Self-adjointness of `PaperLib.MvPolynomial.sphericalHarmonicToSphereDiagOp`. -/
theorem isSelfAdjoint_sphericalHarmonicToSphereDiagOp (μ : ℕ → ℝ) {C : ℝ}
    (hμ : ∀ d, |μ d| ≤ C) :
    IsSelfAdjoint (sphericalHarmonicToSphereDiagOp (σ := σ) μ hμ) := by
  rw [sphericalHarmonicToSphereDiagOp_def]
  exact _root_.HilbertBasis.isSelfAdjoint_diagonalCLM _ _ _

/-- Composition of pure-degree multipliers on `L²(volume.toSphere)` multiplies weights. -/
theorem sphericalHarmonicToSphereDiagOp_comp (μ₁ μ₂ : ℕ → ℝ) {C₁ C₂ : ℝ}
    (hμ₁ : ∀ d, |μ₁ d| ≤ C₁) (hμ₂ : ∀ d, |μ₂ d| ≤ C₂)
    (hμ₁₂ : ∀ d, |μ₁ d * μ₂ d| ≤ C₁ * C₂) :
    (sphericalHarmonicToSphereDiagOp (σ := σ) μ₁ hμ₁).comp
        (sphericalHarmonicToSphereDiagOp (σ := σ) μ₂ hμ₂) =
      sphericalHarmonicToSphereDiagOp (σ := σ) (fun d ↦ μ₁ d * μ₂ d) hμ₁₂ := by
  rw [sphericalHarmonicToSphereDiagOp_def, sphericalHarmonicToSphereDiagOp_def,
    sphericalHarmonicToSphereDiagOp_def]
  exact _root_.HilbertBasis.diagonalCLM_comp _ _ _ _

/-- Equality of pure-degree multipliers on `L²(volume.toSphere)` with equal weights. -/
theorem sphericalHarmonicToSphereDiagOp_congr (μ₁ μ₂ : ℕ → ℝ) {C₁ C₂ : ℝ}
    (hμ₁ : ∀ d, |μ₁ d| ≤ C₁) (hμ₂ : ∀ d, |μ₂ d| ≤ C₂) (h : ∀ d, μ₁ d = μ₂ d) :
    sphericalHarmonicToSphereDiagOp (σ := σ) μ₁ hμ₁ =
      sphericalHarmonicToSphereDiagOp (σ := σ) μ₂ hμ₂ := by
  rw [sphericalHarmonicToSphereDiagOp_def, sphericalHarmonicToSphereDiagOp_def]
  exact _root_.HilbertBasis.diagonalCLM_congr _ _ _ fun idx ↦ h idx.1

/-- Scalar multiplication of a pure-degree multiplier on `L²(volume.toSphere)`. -/
theorem sphericalHarmonicToSphereDiagOp_smul (c : ℝ) (μ : ℕ → ℝ) {C : ℝ}
    (hμ : ∀ d, |μ d| ≤ C) (hcμ : ∀ d, |c * μ d| ≤ |c| * C) :
    c • sphericalHarmonicToSphereDiagOp (σ := σ) μ hμ =
      sphericalHarmonicToSphereDiagOp (σ := σ) (fun d ↦ c * μ d) hcμ := by
  rw [sphericalHarmonicToSphereDiagOp_def, sphericalHarmonicToSphereDiagOp_def]
  exact PaperLib.HilbertBasis.smul_diagonalCLM _ c _ _

/-- Compactness of `PaperLib.MvPolynomial.sphericalHarmonicToSphereDiagOp` when `μ d → 0` as
`d → ∞`. -/
theorem isCompactOperator_sphericalHarmonicToSphereDiagOp (μ : ℕ → ℝ) {C : ℝ}
    (hμ : ∀ d, |μ d| ≤ C) (ht : Tendsto μ atTop (𝓝 0)) :
    IsCompactOperator (sphericalHarmonicToSphereDiagOp (σ := σ) μ hμ) := by
  rw [sphericalHarmonicToSphereDiagOp_def]
  exact _root_.HilbertBasis.isCompactOperator_diagonalCLM _
    (tendsto_cofinite_sigma_of_tendsto_atTop ht) _

end SphericalHarmonicDiag

section SphereLaplacianMultipliers

variable {σ : Type*} [Fintype σ] [Nonempty σ]

omit [Nonempty σ] in
private lemma one_add_laplace_ge_one (hn : 2 ≤ Fintype.card σ) (d : ℕ) :
    1 ≤ 1 + (d : ℝ) * ((d : ℝ) + (Fintype.card σ : ℝ) - 2) := by
  have hn2 : (2 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hn
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

/-- Compact self-adjoint resolvent $(I - \Delta)^{-1}$ on $L^2(\mathbb{S}^{|\sigma|-1})$
(`volume.toSphere`) acting on degree-`d` harmonics by $(1 + d(d + |\sigma| - 2))^{-1}$. -/
def sphereResolventDiagOp (hn : 2 ≤ Fintype.card σ) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ σ)).toSphere →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ σ)).toSphere :=
  sphericalHarmonicToSphereDiagOp (σ := σ)
    (fun d ↦ (1 + (d : ℝ) * ((d : ℝ) + (Fintype.card σ : ℝ) - 2))⁻¹) (C := 1)
    fun d ↦ by
      have hge := one_add_laplace_ge_one hn d
      rw [abs_of_nonneg (inv_nonneg.mpr (by linarith))]
      exact inv_le_one_of_one_le₀ hge

/-- Definitional unfolding of `PaperLib.MvPolynomial.sphereResolventDiagOp`. -/
theorem sphereResolventDiagOp_def (hn : 2 ≤ Fintype.card σ) :
    sphereResolventDiagOp (σ := σ) hn =
      sphericalHarmonicToSphereDiagOp (σ := σ)
        (fun d ↦ (1 + (d : ℝ) * ((d : ℝ) + (Fintype.card σ : ℝ) - 2))⁻¹) (C := 1)
        (fun d ↦ by
          have hn2 : (2 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hn
          have hge : 1 ≤ 1 + (d : ℝ) * ((d : ℝ) + (Fintype.card σ : ℝ) - 2) := by
            nlinarith [Nat.cast_nonneg (α := ℝ) d]
          rw [abs_of_nonneg (inv_nonneg.mpr (by linarith))]
          exact inv_le_one_of_one_le₀ hge) := by rfl

/-- Operator-norm bound `‖sphereResolventDiagOp hn‖ ≤ 1`. -/
theorem norm_sphereResolventDiagOp_le (hn : 2 ≤ Fintype.card σ) :
    ‖sphereResolventDiagOp (σ := σ) hn‖ ≤ 1 := by
  rw [sphereResolventDiagOp_def]
  exact norm_sphericalHarmonicToSphereDiagOp_le _ zero_le_one _

/-- Self-adjointness of `PaperLib.MvPolynomial.sphereResolventDiagOp`. -/
theorem isSelfAdjoint_sphereResolventDiagOp (hn : 2 ≤ Fintype.card σ) :
    IsSelfAdjoint (sphereResolventDiagOp (σ := σ) hn) := by
  rw [sphereResolventDiagOp_def]
  exact isSelfAdjoint_sphericalHarmonicToSphereDiagOp _ _

/-- Compactness of `PaperLib.MvPolynomial.sphereResolventDiagOp` when `2 ≤ Fintype.card σ`. -/
theorem isCompactOperator_sphereResolventDiagOp (hn : 2 ≤ Fintype.card σ) :
    IsCompactOperator (sphereResolventDiagOp (σ := σ) hn) := by
  rw [sphereResolventDiagOp_def]
  refine isCompactOperator_sphericalHarmonicToSphereDiagOp _ _ ?_
  have hle : ∀ d : ℕ, 0 ≤ (1 + (d : ℝ) * ((d : ℝ) + (Fintype.card σ : ℝ) - 2))⁻¹ := fun d ↦
    inv_nonneg.mpr (by linarith [one_add_laplace_ge_one hn d])
  have hup : ∀ d : ℕ,
      (1 + (d : ℝ) * ((d : ℝ) + (Fintype.card σ : ℝ) - 2))⁻¹ ≤ 1 / ((d : ℝ) + 1) := fun d ↦ by
    have hn2 : (2 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hn
    rw [one_div]
    refine inv_anti₀ (by positivity) ?_
    rcases d with _ | k
    · simp
    · have hk : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
      push_cast
      nlinarith
  exact squeeze_zero hle hup tendsto_one_div_add_atTop_nhds_zero_nat

/-- On $\mathbb{S}^{|\sigma|-1} \subset \mathbb{R}^\sigma$ (`2 ≤ Fintype.card σ`), the zero-mean
inverse Laplacian $\Delta^{-1}$ as a compact self-adjoint modal multiplier on `L²(volume.toSphere)`,
with weights `0` at degree `0` and `-(d * (d + Fintype.card σ - 2))⁻¹` at degree `d ≥ 1`. -/
def sphereLaplaceInvOp (hn : 2 ≤ Fintype.card σ) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ σ)).toSphere →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ σ)).toSphere :=
  sphericalHarmonicToSphereDiagOp (σ := σ)
    (fun d ↦ if d = 0 then 0 else -((d : ℝ) * ((d : ℝ) + (Fintype.card σ : ℝ) - 2))⁻¹)
    (C := ((Fintype.card σ : ℝ) - 1)⁻¹)
    fun d ↦ by
      have hn2 : (2 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hn
      by_cases hd : d = 0
      · simp only [hd, ↓reduceIte, abs_zero, inv_nonneg]
        linarith
      · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hd)
        have hge : (Fintype.card σ : ℝ) - 1 ≤
            (d : ℝ) * ((d : ℝ) + (Fintype.card σ : ℝ) - 2) := by nlinarith
        simp only [hd, ↓reduceIte, abs_neg]
        rw [abs_of_nonneg (inv_nonneg.mpr (by nlinarith))]
        exact inv_anti₀ (by linarith) hge

/-- Definitional unfolding of `PaperLib.MvPolynomial.sphereLaplaceInvOp`. -/
theorem sphereLaplaceInvOp_def (hn : 2 ≤ Fintype.card σ) :
    sphereLaplaceInvOp (σ := σ) hn =
      sphericalHarmonicToSphereDiagOp (σ := σ)
        (fun d ↦ if d = 0 then 0 else -((d : ℝ) * ((d : ℝ) + (Fintype.card σ : ℝ) - 2))⁻¹)
        (C := ((Fintype.card σ : ℝ) - 1)⁻¹)
        (fun d ↦ by
          have hn2 : (2 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hn
          by_cases hd : d = 0
          · simp only [hd, ↓reduceIte, abs_zero, inv_nonneg]
            linarith
          · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hd)
            have hge : (Fintype.card σ : ℝ) - 1 ≤
                (d : ℝ) * ((d : ℝ) + (Fintype.card σ : ℝ) - 2) := by nlinarith
            simp only [hd, ↓reduceIte, abs_neg]
            rw [abs_of_nonneg (inv_nonneg.mpr (by nlinarith))]
            exact inv_anti₀ (by linarith) hge) := by rfl

/-- Operator-norm bound `‖sphereLaplaceInvOp hn‖ ≤ (Fintype.card σ - 1)⁻¹`. -/
theorem norm_sphereLaplaceInvOp_le (hn : 2 ≤ Fintype.card σ) :
    ‖sphereLaplaceInvOp (σ := σ) hn‖ ≤ ((Fintype.card σ : ℝ) - 1)⁻¹ := by
  have hn2 : (2 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hn
  rw [sphereLaplaceInvOp_def]
  exact norm_sphericalHarmonicToSphereDiagOp_le _ (inv_nonneg.mpr (by linarith)) _

/-- Self-adjointness of `PaperLib.MvPolynomial.sphereLaplaceInvOp`. -/
theorem isSelfAdjoint_sphereLaplaceInvOp (hn : 2 ≤ Fintype.card σ) :
    IsSelfAdjoint (sphereLaplaceInvOp (σ := σ) hn) := by
  rw [sphereLaplaceInvOp_def]
  exact isSelfAdjoint_sphericalHarmonicToSphereDiagOp _ _

/-- Compactness of `PaperLib.MvPolynomial.sphereLaplaceInvOp`. -/
theorem isCompactOperator_sphereLaplaceInvOp (hn : 2 ≤ Fintype.card σ) :
    IsCompactOperator (sphereLaplaceInvOp (σ := σ) hn) := by
  rw [sphereLaplaceInvOp_def]
  refine isCompactOperator_sphericalHarmonicToSphereDiagOp _ _ ?_
  have hbound : Tendsto (fun d : ℕ ↦ (1 : ℝ) / d) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun d ↦ ?_)
    hbound)
  by_cases hd : d = 0
  · simp [hd]
  · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hd)
    have hn2 : (2 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hn
    simp only [hd, ↓reduceIte, sub_zero, norm_neg, Real.norm_eq_abs]
    rw [abs_of_nonneg (inv_nonneg.mpr (by nlinarith)), one_div]
    exact inv_anti₀ (by linarith) (by nlinarith)

end SphereLaplacianMultipliers

section Sharpness

private lemma finrank_harmonicSubmodule_pos {σ : Type*} [Fintype σ]
    (hn : 2 ≤ Fintype.card σ) (d : ℕ) :
    0 < Module.finrank ℝ (harmonicSubmodule σ ℝ d) := by
  rcases le_or_gt d 1 with hd1 | hd2
  · rw [finrank_harmonicSubmodule_of_le_one hd1]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd1 with rfl | rfl
    · simp
    · simp only [Nat.multichoose_one_right]; omega
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ d)
    rw [finrank_harmonicSubmodule_add_two e, Nat.multichoose_eq, Nat.multichoose_eq]
    have h1 : Fintype.card σ + (e + 2) - 1 = (Fintype.card σ + e - 1) + 2 := by omega
    rw [h1]
    set m := Fintype.card σ + e - 1
    have hm : e + 1 ≤ m := by omega
    have hstep1 : (m + 2).choose (e + 2) = (m + 1).choose (e + 1) + (m + 1).choose (e + 2) :=
      Nat.choose_succ_succ (m + 1) (e + 1)
    have hstep2 : (m + 1).choose (e + 1) = m.choose e + m.choose (e + 1) :=
      Nat.choose_succ_succ m e
    have hpos : 0 < m.choose (e + 1) := Nat.choose_pos hm
    omega

/-- Infinite-dimensionality of `L²(volume.toSphere)` on `EuclideanSpace ℝ σ` whenever
`2 ≤ Fintype.card σ`. -/
theorem not_finiteDimensional_lp_sphere {σ : Type*} [Fintype σ] (hn : 2 ≤ Fintype.card σ) :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ σ)).toSphere) := by
  have : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
  intro hfin
  have hpos : ∀ d : ℕ, 0 < Module.finrank ℝ (sphericalHarmonicToSphereLpSubmodule σ d) := by
    intro d
    have e : sphericalHarmonicSubmodule σ d ≃ₗ[ℝ]
        sphericalHarmonicToSphereLpSubmodule σ d :=
      Submodule.equivMapOfInjective _ (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ)
        (volume : Measure (EuclideanSpace ℝ σ)).toSphere) _
    rw [← e.finrank_eq, finrank_sphericalHarmonicSubmodule]
    exact finrank_harmonicSubmodule_pos hn d
  let v : ℕ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ σ)).toSphere :=
    fun d ↦ sphericalHarmonicToSphereHilbertBasis (σ := σ) ⟨d, ⟨0, hpos d⟩⟩
  have hv_ortho : Orthonormal ℝ v :=
    (sphericalHarmonicToSphereHilbertBasis (σ := σ)).orthonormal.comp _ fun a b hab ↦ by
      simpa using (Sigma.mk.inj_iff.mp hab).1
  have hli : LinearIndependent ℝ v := hv_ortho.linearIndependent
  have hcard := hli.cardinal_lift_le_rank
  rw [Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.aleph0_le_lift] at hcard
  exact not_le_of_gt (Module.rank_lt_aleph0 ℝ _) hcard

/-- Sharpness: the constant-weight `1` diagonal operator (the identity) on `L²(volume.toSphere)`
is bounded and self-adjoint, yet fails to be compact whenever `2 ≤ Fintype.card σ`. -/
theorem not_isCompactOperator_sphericalHarmonicToSphereDiagOp_one
    {σ : Type*} [Fintype σ] [Nonempty σ] (hn : 2 ≤ Fintype.card σ) :
    let h1 : ∀ _ : ℕ, |(1 : ℝ)| ≤ 1 := fun _ ↦ by norm_num
    ¬ IsCompactOperator (sphericalHarmonicToSphereDiagOp (σ := σ) (fun _ ↦ 1) h1) := by
  intro h1 hcomp
  have hid : sphericalHarmonicToSphereDiagOp (σ := σ) (fun _ ↦ 1) h1 =
      _root_.ContinuousLinearMap.id ℝ _ := by
    refine PaperLib.HilbertBasis.ext_of_hilbertBasis
      (sphericalHarmonicToSphereHilbertBasis (σ := σ)) fun i ↦ ?_
    rw [sphericalHarmonicToSphereDiagOp_def, _root_.HilbertBasis.diagonalCLM_basis, one_smul,
      _root_.ContinuousLinearMap.id_apply]
  rw [hid] at hcomp
  exact not_finiteDimensional_lp_sphere hn (FiniteDimensional.of_isCompactOperator_id hcomp)

end Sharpness

end MvPolynomial

end PaperLib

end
