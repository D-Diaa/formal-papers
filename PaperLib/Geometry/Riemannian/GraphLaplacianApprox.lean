module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Graph Discretization of the Laplace–Beltrami Operator on Riemannian Manifolds

This module formalizes the weighted proximity-graph discretization of a Riemannian manifold
`(M, g)`, its combinatorial graph Laplacian, its normalized random-walk transition matrix, and
the spectral approximation error formula of Burago–Ivanov–Kurylev (*J. Spectr. Theory* 4 (2015),
no. 4, 675–714).

## Main declarations

- `RiemannianGraph.approxGraphEdgeWeight`: proximity-graph edge weights `ω_{i,j}` with cutoff
  scale `κ > 0`, dimension `n`, and vertex volume allocations `μ`.
- `RiemannianGraph.approxGraphDegree`: weighted vertex degree `∑ j, ω_{i,j}`.
- `RiemannianGraph.approxGraphLaplacian`: combinatorial graph Laplacian `D - A`, proved symmetric
  and positive semidefinite.
- `RiemannianGraph.approxGraphTransitionMatrix`: row-normalized random-walk transition matrix
  `D⁻¹ A`, proved row-stochastic and spectrally shifted by `1 - λ / d` in the `d`-regular case.
- `RiemannianGraph.IsLaplaceBeltramiEigenvalue`: classical pointwise `C²` Laplace–Beltrami
  eigenfunction predicate `Δ f = -λ f` (compactness and boundary conditions are not built in).
- `RiemannianGraph.laplaceBeltramiApproxError`: Burago–Ivanov–Kurylev spectral approximation
  error expression `C * ((ε / κ + K * κ ^ 2) * lam + κ * lam ^ (3 / 2))`.
-/

public section

open Bundle Manifold Set
open scoped ENNReal Manifold Matrix

namespace RiemannianGraph

section GraphConstruction

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Proximity-graph edge weight `ω_{i,j}` between sampled vertices `v i` and `v j` at kernel
radius `κ` with explicit dimension parameter `n` (typically `Module.finrank ℝ E`) and vertex
volume weights `μ`. -/
noncomputable def approxGraphEdgeWeight (n : ℕ) {N : ℕ} (v : Fin N → M) (μ : Fin N → ℝ)
    (κ : ℝ) (i j : Fin N) : ℝ :=
  if Manifold.riemannianEDist I (v i) (v j) < ENNReal.ofReal κ then
    (2 * ((n : ℝ) + 2) * Real.Gamma (1 + (n : ℝ) / 2)) /
        (Real.pi ^ ((n : ℝ) / 2) * κ ^ (n + 2)) *
      μ i * μ j
  else
    0

theorem approxGraphEdgeWeight_def (n : ℕ) {N : ℕ} (v : Fin N → M) (μ : Fin N → ℝ)
    (κ : ℝ) (i j : Fin N) :
    approxGraphEdgeWeight I n v μ κ i j =
      if Manifold.riemannianEDist I (v i) (v j) < ENNReal.ofReal κ then
        (2 * ((n : ℝ) + 2) * Real.Gamma (1 + (n : ℝ) / 2)) /
            (Real.pi ^ ((n : ℝ) / 2) * κ ^ (n + 2)) *
          μ i * μ j
      else
        0 := by
  rw [approxGraphEdgeWeight]

@[simp]
theorem approxGraphEdgeWeight_of_not_lt (n : ℕ) {N : ℕ} (v : Fin N → M) (μ : Fin N → ℝ)
    {κ : ℝ} {i j : Fin N} (h : ¬ Manifold.riemannianEDist I (v i) (v j) < ENNReal.ofReal κ) :
    approxGraphEdgeWeight I n v μ κ i j = 0 := by
  simp [approxGraphEdgeWeight_def, h]

/-- Symmetry of the proximity-graph edge weights `ω_{i,j} = ω_{j,i}`. -/
theorem approxGraphEdgeWeight_symm (n : ℕ) {N : ℕ} (v : Fin N → M) (μ : Fin N → ℝ)
    (κ : ℝ) (i j : Fin N) :
    approxGraphEdgeWeight I n v μ κ i j = approxGraphEdgeWeight I n v μ κ j i := by
  simp only [approxGraphEdgeWeight_def, Manifold.riemannianEDist_comm]
  split_ifs
  · ring
  · rfl

/-- Nonnegativity of proximity-graph edge weights for `κ > 0` and nonnegative vertex weights. -/
theorem approxGraphEdgeWeight_nonneg (n : ℕ) {N : ℕ} (v : Fin N → M) {μ : Fin N → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) {κ : ℝ} (hκ : 0 < κ) (i j : Fin N) :
    0 ≤ approxGraphEdgeWeight I n v μ κ i j := by
  rw [approxGraphEdgeWeight_def]
  split_ifs
  · have hnum : 0 ≤ 2 * ((n : ℝ) + 2) * Real.Gamma (1 + (n : ℝ) / 2) := by
      have h1 : 0 < (n : ℝ) + 2 := by positivity
      have h2 : 0 < 1 + (n : ℝ) / 2 := by positivity
      exact mul_nonneg (mul_nonneg (by positivity) h1.le) (Real.Gamma_pos_of_pos h2).le
    have hden : 0 < Real.pi ^ ((n : ℝ) / 2) * κ ^ (n + 2) :=
      mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (pow_pos hκ _)
    exact mul_nonneg (mul_nonneg (div_nonneg hnum hden.le) (hμ i)) (hμ j)
  · exact le_rfl

/-- Strict positivity of the diagonal self-loop weight `ω_{i,i}` when `κ > 0` and `μ i > 0`. -/
theorem approxGraphEdgeWeight_self_pos (n : ℕ) {N : ℕ} (v : Fin N → M) {μ : Fin N → ℝ}
    {κ : ℝ} (hκ : 0 < κ) (i : Fin N) (hμi : 0 < μ i) :
    0 < approxGraphEdgeWeight I n v μ κ i i := by
  rw [approxGraphEdgeWeight_def]
  have hdist : Manifold.riemannianEDist I (v i) (v i) < ENNReal.ofReal κ := by
    rw [Manifold.riemannianEDist_self]
    exact ENNReal.ofReal_pos.mpr hκ
  simp only [hdist, ↓reduceIte]
  have hnum : 0 < 2 * ((n : ℝ) + 2) * Real.Gamma (1 + (n : ℝ) / 2) := by
    have h1 : 0 < (n : ℝ) + 2 := by positivity
    have h2 : 0 < 1 + (n : ℝ) / 2 := by positivity
    exact mul_pos (mul_pos (by positivity) h1) (Real.Gamma_pos_of_pos h2)
  have hden : 0 < Real.pi ^ ((n : ℝ) / 2) * κ ^ (n + 2) :=
    mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (pow_pos hκ _)
  exact mul_pos (mul_pos (div_pos hnum hden) hμi) hμi

/-- Weighted vertex degree `d_i = ∑ j, ω_{i,j}` of the proximity graph. -/
noncomputable def approxGraphDegree (n : ℕ) {N : ℕ} (v : Fin N → M) (μ : Fin N → ℝ)
    (κ : ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, approxGraphEdgeWeight I n v μ κ i j

theorem approxGraphDegree_def (n : ℕ) {N : ℕ} (v : Fin N → M) (μ : Fin N → ℝ)
    (κ : ℝ) (i : Fin N) :
    approxGraphDegree I n v μ κ i = ∑ j : Fin N, approxGraphEdgeWeight I n v μ κ i j := by
  rw [approxGraphDegree]

/-- Every vertex degree is strictly positive when `κ > 0` and all vertex weights `μ j > 0`. -/
theorem approxGraphDegree_pos (n : ℕ) {N : ℕ} (v : Fin N → M) {μ : Fin N → ℝ}
    (hμ : ∀ j, 0 < μ j) {κ : ℝ} (hκ : 0 < κ) (i : Fin N) :
    0 < approxGraphDegree I n v μ κ i := by
  rw [approxGraphDegree_def]
  exact lt_of_lt_of_le (approxGraphEdgeWeight_self_pos I n v hκ i (hμ i))
    (Finset.single_le_sum
      (fun j _ ↦ approxGraphEdgeWeight_nonneg I n v (fun k ↦ (hμ k).le) hκ i j)
      (Finset.mem_univ i))

/-- Combinatorial weighted graph Laplacian `L = D - A` of the proximity graph. -/
noncomputable def approxGraphLaplacian (n : ℕ) {N : ℕ} (v : Fin N → M) (μ : Fin N → ℝ)
    (κ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦
    (if i = j then approxGraphDegree I n v μ κ i else 0) -
      approxGraphEdgeWeight I n v μ κ i j

@[simp]
theorem approxGraphLaplacian_apply (n : ℕ) {N : ℕ} (v : Fin N → M) (μ : Fin N → ℝ)
    (κ : ℝ) (i j : Fin N) :
    approxGraphLaplacian I n v μ κ i j =
      (if i = j then approxGraphDegree I n v μ κ i else 0) -
        approxGraphEdgeWeight I n v μ κ i j := by
  rw [approxGraphLaplacian, Matrix.of_apply]

/-- Symmetry of the proximity-graph Laplacian `Lᵀ = L`. -/
theorem approxGraphLaplacian_isSymm (n : ℕ) {N : ℕ} (v : Fin N → M) (μ : Fin N → ℝ)
    (κ : ℝ) :
    (approxGraphLaplacian I n v μ κ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, approxGraphLaplacian_apply]
  by_cases hij : i = j
  · subst hij
    rfl
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji, approxGraphEdgeWeight_symm]

/-- Graph Dirichlet energy identity
`∑ i, ∑ j, L_{i,j} x_i x_j = (1/2) ∑ i, ∑ j, ω_{i,j} (x_i - x_j)^2`. -/
theorem approxGraphLaplacian_quadForm (n : ℕ) {N : ℕ} (v : Fin N → M) (μ : Fin N → ℝ)
    (κ : ℝ) (x : Fin N → ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, approxGraphLaplacian I n v μ κ i j * x i * x j) =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
        approxGraphEdgeWeight I n v μ κ i j * (x i - x j) ^ 2 := by
  have h1 :
      (∑ i : Fin N, ∑ j : Fin N, approxGraphLaplacian I n v μ κ i j * x i * x j) =
        (∑ i : Fin N, approxGraphDegree I n v μ κ i * x i ^ 2) -
          ∑ i : Fin N, ∑ j : Fin N, approxGraphEdgeWeight I n v μ κ i j * x i * x j := by
    simp only [approxGraphLaplacian_apply, sub_mul, Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sq, mul_assoc]
  have hdeg :
      (∑ i : Fin N, approxGraphDegree I n v μ κ i * x i ^ 2) =
        ∑ i : Fin N, ∑ j : Fin N, approxGraphEdgeWeight I n v μ κ i j * x i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [approxGraphDegree_def, Finset.sum_mul]
  have hswap :
      (∑ i : Fin N, ∑ j : Fin N, approxGraphEdgeWeight I n v μ κ i j * x j ^ 2) =
        ∑ i : Fin N, ∑ j : Fin N, approxGraphEdgeWeight I n v μ κ i j * x i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [approxGraphEdgeWeight_symm]
  have hexp :
      (∑ i : Fin N, ∑ j : Fin N, approxGraphEdgeWeight I n v μ κ i j * (x i - x j) ^ 2) =
        (∑ i : Fin N, ∑ j : Fin N, approxGraphEdgeWeight I n v μ κ i j * x i ^ 2) +
          (∑ i : Fin N, ∑ j : Fin N, approxGraphEdgeWeight I n v μ κ i j * x j ^ 2) -
          2 * ∑ i : Fin N, ∑ j : Fin N, approxGraphEdgeWeight I n v μ κ i j * x i * x j := by
    have hterm : ∀ i j : Fin N,
        approxGraphEdgeWeight I n v μ κ i j * (x i - x j) ^ 2 =
          approxGraphEdgeWeight I n v μ κ i j * x i ^ 2 +
            approxGraphEdgeWeight I n v μ κ i j * x j ^ 2 -
            2 * (approxGraphEdgeWeight I n v μ κ i j * x i * x j) := fun i j ↦ by ring
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- Positive semidefiniteness of the proximity-graph Laplacian for `κ > 0` and `μ ≥ 0`. -/
theorem approxGraphLaplacian_quadForm_nonneg (n : ℕ) {N : ℕ} (v : Fin N → M) {μ : Fin N → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) {κ : ℝ} (hκ : 0 < κ) (x : Fin N → ℝ) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, approxGraphLaplacian I n v μ κ i j * x i * x j := by
  rw [approxGraphLaplacian_quadForm]
  refine mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (approxGraphEdgeWeight_nonneg I n v hμ hκ i j) (sq_nonneg _)

/-- Random-walk transition matrix `P = D⁻¹ A` associated to the proximity graph. -/
noncomputable def approxGraphTransitionMatrix (n : ℕ) {N : ℕ} (v : Fin N → M) (μ : Fin N → ℝ)
    (κ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦
    approxGraphEdgeWeight I n v μ κ i j / approxGraphDegree I n v μ κ i

@[simp]
theorem approxGraphTransitionMatrix_apply (n : ℕ) {N : ℕ} (v : Fin N → M) (μ : Fin N → ℝ)
    (κ : ℝ) (i j : Fin N) :
    approxGraphTransitionMatrix I n v μ κ i j =
      approxGraphEdgeWeight I n v μ κ i j / approxGraphDegree I n v μ κ i := by
  rw [approxGraphTransitionMatrix, Matrix.of_apply]

/-- The proximity-graph transition matrix is row-stochastic whenever `κ > 0` and `μ j > 0`. -/
theorem approxGraphTransitionMatrix_mem_rowStochastic (n : ℕ) {N : ℕ} (v : Fin N → M)
    {μ : Fin N → ℝ} (hμ : ∀ j, 0 < μ j) {κ : ℝ} (hκ : 0 < κ) :
    approxGraphTransitionMatrix I n v μ κ ∈ Matrix.rowStochastic ℝ (Fin N) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [approxGraphTransitionMatrix_apply]
    exact div_nonneg (approxGraphEdgeWeight_nonneg I n v (fun k ↦ (hμ k).le) hκ i j)
      (approxGraphDegree_pos I n v hμ hκ i).le
  · simp only [approxGraphTransitionMatrix_apply, ← Finset.sum_div, ← approxGraphDegree_def]
    exact div_self (approxGraphDegree_pos I n v hμ hκ i).ne'

/-- In the `d`-regular case where every vertex degree equals `d ≠ 0`, any real eigenvalue `λ_L`
of `L = D - A` induces the eigenvalue `1 - λ_L / d` of `P = D⁻¹ A`. -/
theorem approxGraphTransitionMatrix_hasEigenvalue_of_regular (n : ℕ) {N : ℕ} (v : Fin N → M)
    (μ : Fin N → ℝ) (κ d : ℝ) (hd : d ≠ 0)
    (hreg : ∀ i : Fin N, approxGraphDegree I n v μ κ i = d)
    {lamL : ℝ}
    (hlamL : Module.End.HasEigenvalue
      (Matrix.toLin' ((approxGraphLaplacian I n v μ κ).map Complex.ofReal)) (lamL : ℂ)) :
    Module.End.HasEigenvalue
      (Matrix.toLin' ((approxGraphTransitionMatrix I n v μ κ).map Complex.ofReal))
      ((1 - lamL / d : ℝ) : ℂ) := by
  obtain ⟨x, hx_eig, hx_ne⟩ := hlamL.exists_hasEigenvector
  have hx_mul :
      ((approxGraphLaplacian I n v μ κ).map Complex.ofReal) *ᵥ x = (lamL : ℂ) • x :=
    Module.End.mem_eigenspace_iff.mp hx_eig
  have hPx :
      ((approxGraphTransitionMatrix I n v μ κ).map Complex.ofReal) *ᵥ x =
        ((1 - lamL / d : ℝ) : ℂ) • x := by
    ext i
    have hiL :
        (((approxGraphLaplacian I n v μ κ).map Complex.ofReal) *ᵥ x) i = (lamL : ℂ) * x i :=
      congr_fun hx_mul i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, approxGraphLaplacian_apply,
      apply_ite Complex.ofReal, Complex.ofReal_sub, Complex.ofReal_zero, sub_mul, ite_mul,
      zero_mul, Finset.sum_sub_distrib, hreg i] at hiL
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hiL
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, approxGraphTransitionMatrix_apply,
      hreg i, Complex.ofReal_div, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_one]
    have hsum_div :
        (∑ j : Fin N, (approxGraphEdgeWeight I n v μ κ i j : ℂ) / (d : ℂ) * x j) =
          (∑ j : Fin N, (approxGraphEdgeWeight I n v μ κ i j : ℂ) * x j) / (d : ℂ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hdc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
    rw [hsum_div, div_eq_iff hdc]
    field_simp [hdc]
    linear_combination -hiL
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr hPx, hx_ne⟩

/-- Real-valued version of `approxGraphTransitionMatrix_hasEigenvalue_of_regular`: in the
`d`-regular case (`d ≠ 0`), any real eigenvalue `lamL` of `L = D - A` induces the real
eigenvalue `1 - lamL / d` of `P = D⁻¹ A`. -/
theorem approxGraphTransitionMatrix_hasEigenvalue_of_regular_real (n : ℕ) {N : ℕ} (v : Fin N → M)
    (μ : Fin N → ℝ) (κ d : ℝ) (hd : d ≠ 0)
    (hreg : ∀ i : Fin N, approxGraphDegree I n v μ κ i = d)
    {lamL : ℝ}
    (hlamL : Module.End.HasEigenvalue (Matrix.toLin' (approxGraphLaplacian I n v μ κ)) lamL) :
    Module.End.HasEigenvalue
      (Matrix.toLin' (approxGraphTransitionMatrix I n v μ κ)) (1 - lamL / d) := by
  obtain ⟨x, hx_eig, hx_ne⟩ := hlamL.exists_hasEigenvector
  have hx_mul : approxGraphLaplacian I n v μ κ *ᵥ x = lamL • x :=
    Module.End.mem_eigenspace_iff.mp hx_eig
  have hPx : approxGraphTransitionMatrix I n v μ κ *ᵥ x = (1 - lamL / d) • x := by
    ext i
    have hiL : (approxGraphLaplacian I n v μ κ *ᵥ x) i = lamL * x i :=
      congr_fun hx_mul i
    simp only [Matrix.mulVec, dotProduct, approxGraphLaplacian_apply, sub_mul, ite_mul,
      zero_mul, Finset.sum_sub_distrib, hreg i] at hiL
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hiL
    simp only [Matrix.mulVec, dotProduct, approxGraphTransitionMatrix_apply, hreg i,
      Pi.smul_apply, smul_eq_mul]
    have hsum_div :
        (∑ j : Fin N, approxGraphEdgeWeight I n v μ κ i j / d * x j) =
          (∑ j : Fin N, approxGraphEdgeWeight I n v μ κ i j * x j) / d := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum_div, div_eq_iff hd]
    field_simp [hd]
    linear_combination -hiL
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr hPx, hx_ne⟩

end GraphConstruction

section SpectralApproximation

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Pointwise `C²` Laplace–Beltrami eigenfunction predicate on `(M, g)`: there exists a nonzero
`C²` function `f : M → ℝ` with `Δ f = -lam * f`. Note that compactness, boundary, and `L²`
conditions are not included in this predicate (for the closed-manifold spectral problem, assume
`[CompactSpace M]` and `[I.Boundaryless]`). -/
def IsLaplaceBeltramiEigenvalue (lam : ℝ) : Prop :=
  ∃ f : M → ℝ, f ≠ 0 ∧ ContMDiff I 𝓘(ℝ) 2 f ∧
    ∀ x : M, TauCeti.Manifold.laplaceBeltrami I f x = -lam * f x

theorem isLaplaceBeltramiEigenvalue_iff (lam : ℝ) :
    IsLaplaceBeltramiEigenvalue I (M := M) lam ↔
      ∃ f : M → ℝ, f ≠ 0 ∧ ContMDiff I 𝓘(ℝ) 2 f ∧
        ∀ x : M, TauCeti.Manifold.laplaceBeltrami I f x = -lam * f x := by
  rw [IsLaplaceBeltramiEigenvalue]

/-- On any nonempty Riemannian manifold, `0` is a Laplace–Beltrami eigenvalue realized by the
constant function `1`. -/
theorem isLaplaceBeltramiEigenvalue_zero [Nonempty M] :
    IsLaplaceBeltramiEigenvalue I (M := M) 0 := by
  refine ⟨fun _ ↦ 1, ?_, contMDiff_const, fun x ↦ ?_⟩
  · intro h
    have h0 : (1 : ℝ) = 0 := congr_fun h (Classical.arbitrary M)
    exact one_ne_zero h0
  · rw [TauCeti.Manifold.laplaceBeltrami_const I 1 x]
    ring

/-- Asymptotic spectral error term `C * ((ε / κ + K * κ ^ 2) * lam + κ * lam ^ (3 / 2))`
bounding `|λ_{L, i} - λ_{M, i}|` in the Burago–Ivanov–Kurylev discretization. -/
noncomputable def laplaceBeltramiApproxError (C ε κ K lam : ℝ) : ℝ :=
  C * ((ε / κ + K * κ ^ 2) * lam + κ * lam ^ ((3 : ℝ) / 2))

theorem laplaceBeltramiApproxError_def (C ε κ K lam : ℝ) :
    laplaceBeltramiApproxError C ε κ K lam =
      C * ((ε / κ + K * κ ^ 2) * lam + κ * lam ^ ((3 : ℝ) / 2)) := by
  rw [laplaceBeltramiApproxError]

@[simp]
theorem laplaceBeltramiApproxError_zero (C ε κ K : ℝ) :
    laplaceBeltramiApproxError C ε κ K 0 = 0 := by
  rw [laplaceBeltramiApproxError_def]
  simp

end SpectralApproximation

end RiemannianGraph
