module

public import PaperLib.NumericalAnalysis.ModelReduction.ReducedBasisProjection

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Orthonormal Riesz Residual Representation and Least-Squares Reduction

This module provides a paper-independent Hilbert-space framework for exact offline-online
evaluation of dual residual norms and affine residual minimization via orthonormal Riesz
subspace projection:

1. **Riesz representative**: `PaperLib.ReducedBasis.rieszRep` identifies a continuous linear
   functional `φ : StrongDual ℝ H` with its Riesz representative in `H`, preserving norms and inner
   products.
2. **Orthonormal Riesz dual-norm identity**:
   `PaperLib.ReducedBasis.dualNorm_eq_euclidean_of_rieszRep_mem` proves that whenever `rieszRep φ`
   lies in the span of an orthonormal family `e : M → H`, the dual norm `‖φ‖` equals the Euclidean
   $\ell^2$-norm `‖[φ (e m)]_{m ∈ M}‖₂`.
3. **Affine residual matrices and least-squares equivalence**:
   `PaperLib.ReducedBasis.rieszResidualMatrix` and `PaperLib.ReducedBasis.rieszResidualRhs`
   compress an affine parameterized residual `f - B (∑ n, c n • b n)` onto `e`, giving exact
   Euclidean evaluation (`PaperLib.ReducedBasis.norm_sub_apply_eq_euclidean_rieszResidual`), affine
   assembly lemmas (`PaperLib.ReducedBasis.rieszResidualMatrix_sum_smul`,
   `PaperLib.ReducedBasis.rieszResidualRhs_sum_smul`), and equivalence between Hilbert residual
   minimization and matrix least squares
   (`PaperLib.ReducedBasis.isResidualMinimizer_iff_isLeastSquaresSol`).
-/

public section

noncomputable section

namespace PaperLib.ReducedBasis

open scoped InnerProductSpace BigOperators Matrix

universe u v w z

section RieszRepresentative

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The Riesz representative $\mathcal{R}_H(\varphi) \in H$ of a continuous linear functional
$\varphi \in H'$ on a real Hilbert space $H$. -/
def rieszRep (φ : StrongDual ℝ H) : H :=
  (InnerProductSpace.toDual ℝ H).symm φ

/-- Definitional unfolding of `PaperLib.ReducedBasis.rieszRep`. -/
theorem rieszRep_def (φ : StrongDual ℝ H) :
    rieszRep φ = (InnerProductSpace.toDual ℝ H).symm φ := by
  rfl

/-- Left inner-product characterization of `PaperLib.ReducedBasis.rieszRep`. -/
@[simp]
theorem inner_rieszRep_left (φ : StrongDual ℝ H) (x : H) :
    ⟪rieszRep φ, x⟫_ℝ = φ x := by
  rw [rieszRep_def, InnerProductSpace.toDual_symm_apply]

/-- Right inner-product characterization of `PaperLib.ReducedBasis.rieszRep`. -/
@[simp]
theorem inner_rieszRep_right (φ : StrongDual ℝ H) (x : H) :
    ⟪x, rieszRep φ⟫_ℝ = φ x := by
  rw [real_inner_comm, inner_rieszRep_left]

/-- The Riesz representative preserves the dual operator norm. -/
@[simp]
theorem norm_rieszRep (φ : StrongDual ℝ H) :
    ‖rieszRep φ‖ = ‖φ‖ := by
  rw [rieszRep_def]
  exact (InnerProductSpace.toDual ℝ H).symm.norm_map φ

/-- Linearity of `PaperLib.ReducedBasis.rieszRep` in addition. -/
theorem rieszRep_add (φ ψ : StrongDual ℝ H) :
    rieszRep (φ + ψ) = rieszRep φ + rieszRep ψ := by
  rw [rieszRep_def, rieszRep_def, rieszRep_def, map_add]

/-- Linearity of `PaperLib.ReducedBasis.rieszRep` in subtraction. -/
theorem rieszRep_sub (φ ψ : StrongDual ℝ H) :
    rieszRep (φ - ψ) = rieszRep φ - rieszRep ψ := by
  rw [rieszRep_def, rieszRep_def, rieszRep_def, map_sub]

/-- Linearity of `PaperLib.ReducedBasis.rieszRep` under scalar multiplication. -/
theorem rieszRep_smul (c : ℝ) (φ : StrongDual ℝ H) :
    rieszRep (c • φ) = c • rieszRep φ := by
  rw [rieszRep_def, rieszRep_def]
  exact (InnerProductSpace.toDual ℝ H).symm.map_smulₛₗ c φ

end RieszRepresentative

section ResidualMatrices

variable {H : Type u} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
variable {M : Type w} {N : Type v}

/-- The Riesz residual matrix $\hat{\mathbb{A}} \in \mathbb{R}^{M \times N}$ associated with a
continuous bilinear form $B$, trial basis $b : N \to H$, and orthonormal Riesz test family
$e : M \to H$, defined by $\hat{\mathbb{A}}_{m,n} := B(b_n, e_m)$. -/
def rieszResidualMatrix (B : H →L[ℝ] H →L[ℝ] ℝ) (b : N → H) (e : M → H) :
    Matrix M N ℝ :=
  Matrix.of fun m n ↦ B (b n) (e m)

/-- Definitional unfolding of `PaperLib.ReducedBasis.rieszResidualMatrix`. -/
theorem rieszResidualMatrix_def (B : H →L[ℝ] H →L[ℝ] ℝ) (b : N → H) (e : M → H) :
    rieszResidualMatrix B b e = Matrix.of fun m n ↦ B (b n) (e m) := by
  rfl

/-- Entrywise formula for `PaperLib.ReducedBasis.rieszResidualMatrix`. -/
@[simp]
theorem rieszResidualMatrix_apply (B : H →L[ℝ] H →L[ℝ] ℝ) (b : N → H) (e : M → H)
    (m : M) (n : N) :
    rieszResidualMatrix B b e m n = B (b n) (e m) := by
  rfl

/-- The Riesz residual right-hand side vector $\hat{\mathbb{F}} \in \mathbb{R}^M$ associated with
a functional $f \in H'$ and orthonormal Riesz family $e : M \to H$, defined by
$\hat{\mathbb{F}}_m := f(e_m)$. -/
def rieszResidualRhs (f : StrongDual ℝ H) (e : M → H) : M → ℝ :=
  fun m ↦ f (e m)

/-- Definitional unfolding of `PaperLib.ReducedBasis.rieszResidualRhs`. -/
theorem rieszResidualRhs_def (f : StrongDual ℝ H) (e : M → H) :
    rieszResidualRhs f e = fun m ↦ f (e m) := by
  rfl

/-- Entrywise formula for `PaperLib.ReducedBasis.rieszResidualRhs`. -/
@[simp]
theorem rieszResidualRhs_apply (f : StrongDual ℝ H) (e : M → H) (m : M) :
    rieszResidualRhs f e m = f (e m) := by
  rfl

/-- Affine linearity of `PaperLib.ReducedBasis.rieszResidualMatrix` under finite parameter-weighted
sums of continuous bilinear forms. -/
theorem rieszResidualMatrix_sum_smul {ι : Type z} [Fintype ι] (θ : ι → ℝ)
    (B₀ : ι → H →L[ℝ] H →L[ℝ] ℝ) (b : N → H) (e : M → H) :
    rieszResidualMatrix (∑ q : ι, θ q • B₀ q) b e =
      ∑ q : ι, θ q • rieszResidualMatrix (B₀ q) b e := by
  ext m n
  simp [rieszResidualMatrix_apply, sum_apply, smul_apply, Matrix.sum_apply, Matrix.smul_apply]

/-- Affine linearity of `PaperLib.ReducedBasis.rieszResidualRhs` under finite parameter-weighted
sums of continuous linear functionals. -/
theorem rieszResidualRhs_sum_smul {ι : Type z} [Fintype ι] (ψ : ι → ℝ)
    (f₀ : ι → StrongDual ℝ H) (e : M → H) :
    rieszResidualRhs (∑ j : ι, ψ j • f₀ j) e =
      ∑ j : ι, ψ j • rieszResidualRhs (f₀ j) e := by
  ext m
  simp [rieszResidualRhs_apply, sum_apply, smul_apply]

end ResidualMatrices

section OrthonormalResidual

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {M : Type w} [Fintype M]

omit [CompleteSpace H] in
private theorem norm_sq_eq_sum_inner_sq_of_mem_span {e : M → H} (he : Orthonormal ℝ e)
    {w : H} (hw : w ∈ Submodule.span ℝ (Set.range e)) :
    ‖w‖ ^ 2 = ∑ m : M, ⟪w, e m⟫_ℝ ^ 2 := by
  classical
  rw [Submodule.mem_span_range_iff_exists_fun] at hw
  rcases hw with ⟨c, rfl⟩
  have hcoord : ∀ k : M, ⟪∑ m : M, c m • e m, e k⟫_ℝ = c k := by
    intro k
    rw [sum_inner, Finset.sum_eq_single k]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he.1 k, one_pow, mul_one]
    · intro m _ hmk
      rw [real_inner_smul_left, he.2 hmk, mul_zero]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  calc
    ⟪c m • e m, ∑ i : M, c i • e i⟫_ℝ
        = c m * ⟪∑ i : M, c i • e i, e m⟫_ℝ := by
          rw [real_inner_smul_left, real_inner_comm]
    _ = ⟪∑ i : M, c i • e i, e m⟫_ℝ ^ 2 := by
          rw [hcoord m, sq]

/-- **Orthonormal Riesz dual-norm identity**: if `e : M → H` is orthonormal and the Riesz
representative `rieszRep φ` lies in `Submodule.span ℝ (Set.range e)`, then the dual operator norm
`‖φ‖` equals the Euclidean $\ell^2$-norm of `[φ (e m)]_{m ∈ M}`. -/
theorem dualNorm_eq_euclidean_of_rieszRep_mem {e : M → H} (he : Orthonormal ℝ e)
    {φ : StrongDual ℝ H} (hφ : rieszRep φ ∈ Submodule.span ℝ (Set.range e)) :
    ‖φ‖ = ‖WithLp.toLp 2 (fun m : M ↦ φ (e m))‖ := by
  have hsq : ‖φ‖ ^ 2 = ‖WithLp.toLp 2 (fun m : M ↦ φ (e m))‖ ^ 2 := by
    rw [← norm_rieszRep φ, norm_sq_eq_sum_inner_sq_of_mem_span he hφ, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [inner_rieszRep_left, Real.norm_eq_abs, sq_abs]
  have hsqrt := congrArg Real.sqrt hsq
  simpa only [Real.sqrt_sq (norm_nonneg _)] using hsqrt

omit [Fintype M] in
/-- Closure of `Submodule.span ℝ (Set.range e)` under Riesz representatives of linear combinations
of `f` and `B (b n)`. -/
theorem rieszRep_sub_sum_smul_mem {N : Type v} [Fintype N] {e : M → H}
    {f : StrongDual ℝ H} {B : H →L[ℝ] H →L[ℝ] ℝ} {b : N → H}
    (hf : rieszRep f ∈ Submodule.span ℝ (Set.range e))
    (hB : ∀ n : N, rieszRep (B (b n)) ∈ Submodule.span ℝ (Set.range e)) (c : N → ℝ) :
    rieszRep (f - B (∑ n : N, c n • b n)) ∈ Submodule.span ℝ (Set.range e) := by
  have hlin : B (∑ n : N, c n • b n) = ∑ n : N, c n • B (b n) := by
    simp only [map_sum, map_smul]
  rw [hlin, rieszRep_sub]
  refine Submodule.sub_mem _ hf ?_
  rw [rieszRep_def, map_sum]
  refine Submodule.sum_mem _ fun n _ ↦ ?_
  change rieszRep (c n • B (b n)) ∈ _
  rw [rieszRep_smul]
  exact Submodule.smul_mem _ (c n) (hB n)

/-- **Exact Euclidean evaluation of the dual residual**: when `e : M → H` is orthonormal and the
Riesz representatives of `f` and `B (b n)` lie in `Submodule.span ℝ (Set.range e)`, the dual norm
of `f - B (∑ n, c n • b n)` equals `‖rieszResidualRhs f e - (rieszResidualMatrix B b e) *ᵥ c‖₂`. -/
theorem norm_sub_apply_eq_euclidean_rieszResidual {N : Type v} [Fintype N] {e : M → H}
    (he : Orthonormal ℝ e) {f : StrongDual ℝ H} {B : H →L[ℝ] H →L[ℝ] ℝ} {b : N → H}
    (hf : rieszRep f ∈ Submodule.span ℝ (Set.range e))
    (hB : ∀ n : N, rieszRep (B (b n)) ∈ Submodule.span ℝ (Set.range e)) (c : N → ℝ) :
    ‖f - B (∑ n : N, c n • b n)‖ =
      ‖WithLp.toLp 2 (rieszResidualRhs f e - (rieszResidualMatrix B b e) *ᵥ c)‖ := by
  rw [dualNorm_eq_euclidean_of_rieszRep_mem he (rieszRep_sub_sum_smul_mem hf hB c)]
  congr 1
  ext m
  simp only [Pi.sub_apply, sub_apply, rieszResidualRhs_apply, Matrix.mulVec, dotProduct,
    rieszResidualMatrix_apply, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, mul_comm]

/-- **Offline-online residual minimization equivalence**: minimizing the dual residual norm
`‖f - B u‖` over `u ∈ Submodule.span ℝ (Set.range b)` is equivalent to solving the Euclidean
least-squares problem `Matrix.IsLeastSquaresSol (rieszResidualMatrix B b e) (rieszResidualRhs f e)
c`. -/
theorem isResidualMinimizer_iff_isLeastSquaresSol {N : Type v} [Fintype N] [DecidableEq N]
    {e : M → H} (he : Orthonormal ℝ e) {f : StrongDual ℝ H} {B : H →L[ℝ] H →L[ℝ] ℝ}
    {b : N → H} (hf : rieszRep f ∈ Submodule.span ℝ (Set.range e))
    (hB : ∀ n : N, rieszRep (B (b n)) ∈ Submodule.span ℝ (Set.range e)) (c : N → ℝ) :
    (∀ d : N → ℝ, ‖f - B (∑ n : N, c n • b n)‖ ≤ ‖f - B (∑ n : N, d n • b n)‖) ↔
      (rieszResidualMatrix B b e).IsLeastSquaresSol
        (WithLp.toLp 2 (rieszResidualRhs f e)) (WithLp.toLp 2 c) := by
  rw [Matrix.isLeastSquaresSol_def]
  have hlin_norm : ∀ d : N → ℝ,
      ‖(rieszResidualMatrix B b e).toEuclideanLin (WithLp.toLp 2 d) -
          WithLp.toLp 2 (rieszResidualRhs f e)‖ =
        ‖WithLp.toLp 2 (rieszResidualRhs f e - (rieszResidualMatrix B b e) *ᵥ d)‖ := by
    intro d
    rw [← norm_neg]
    congr 1
    ext m
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  constructor
  · intro hmin y
    have hy := hmin y.ofLp
    rw [norm_sub_apply_eq_euclidean_rieszResidual he hf hB c,
      norm_sub_apply_eq_euclidean_rieszResidual he hf hB y.ofLp] at hy
    simpa only [hlin_norm c, hlin_norm y.ofLp] using hy
  · intro hls d
    have hy := hls (WithLp.toLp 2 d)
    rw [norm_sub_apply_eq_euclidean_rieszResidual he hf hB c,
      norm_sub_apply_eq_euclidean_rieszResidual he hf hB d]
    simpa only [hlin_norm c, hlin_norm d] using hy

/-- **Subspace residual minimization equivalence**: restatement of
`PaperLib.ReducedBasis.isResidualMinimizer_iff_isLeastSquaresSol` in terms of membership
`v ∈ Submodule.span ℝ (Set.range b)`. -/
theorem isResidualMinimizer_span_iff_isLeastSquaresSol {N : Type v} [Fintype N] [DecidableEq N]
    {e : M → H} (he : Orthonormal ℝ e) {f : StrongDual ℝ H} {B : H →L[ℝ] H →L[ℝ] ℝ}
    {b : N → H} (hf : rieszRep f ∈ Submodule.span ℝ (Set.range e))
    (hB : ∀ n : N, rieszRep (B (b n)) ∈ Submodule.span ℝ (Set.range e)) (c : N → ℝ) :
    (∀ v ∈ Submodule.span ℝ (Set.range b),
        ‖f - B (∑ n : N, c n • b n)‖ ≤ ‖f - B v‖) ↔
      (rieszResidualMatrix B b e).IsLeastSquaresSol
        (WithLp.toLp 2 (rieszResidualRhs f e)) (WithLp.toLp 2 c) := by
  rw [← isResidualMinimizer_iff_isLeastSquaresSol he hf hB c]
  constructor
  · intro h v
    exact h _ (Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨n, rfl⟩))
  · intro h v hv
    rw [Submodule.mem_span_range_iff_exists_fun] at hv
    rcases hv with ⟨d, rfl⟩
    exact h d

end OrthonormalResidual

section NonVacuityWitness

/-- **Joint non-vacuity witness** for `RieszResidual`: on `EuclideanSpace ℝ (Fin 2)` with a
nontrivial orthonormal family `e`, affine bilinear form `B`, trial vector `b`, and linear functional
`f` whose Riesz representatives lie in `span (range e)`, the exact dual residual norm matches the
Euclidean least-squares residual and the minimizer is characterized by `IsLeastSquaresSol` with
`c ≠ 0`. -/
private theorem exists_rieszResidual_fin_two_witness :
    ∃ (e : Fin 1 → EuclideanSpace ℝ (Fin 2)) (b : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (c : Fin 1 → ℝ),
      Orthonormal ℝ e ∧
      rieszRep f ∈ Submodule.span ℝ (Set.range e) ∧
      (∀ n, rieszRep (B (b n)) ∈ Submodule.span ℝ (Set.range e)) ∧
      c ≠ 0 ∧
      ‖f - B (∑ n : Fin 1, c n • b n)‖ =
        ‖WithLp.toLp 2 (rieszResidualRhs f e - (rieszResidualMatrix B b e) *ᵥ c)‖ ∧
      (rieszResidualMatrix B b e).IsLeastSquaresSol
        (WithLp.toLp 2 (rieszResidualRhs f e)) (WithLp.toLp 2 c) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  let e : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
  let f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
  let c : Fin 1 → ℝ := fun _ ↦ 2
  have he : Orthonormal ℝ e := by
    refine ⟨fun _ ↦ ?_, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
    rw [EuclideanSpace.norm_eq]
    simp [e, e₀]
  have hr_proj : rieszRep (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) = e₀ := by
    refine ext_inner_right ℝ fun x ↦ ?_
    rw [inner_rieszRep_left, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [e₀]
  have hf_mem : rieszRep f ∈ Submodule.span ℝ (Set.range e) := by
    change rieszRep ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ∈ _
    rw [rieszRep_smul, hr_proj]
    exact Submodule.smul_mem _ 2 (Submodule.subset_span ⟨0, rfl⟩)
  have hB_mem : ∀ n : Fin 1, rieszRep (B (e n)) ∈ Submodule.span ℝ (Set.range e) := by
    intro _
    have hBe : B e₀ = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := by
      ext x
      simp [B, e₀]
    change rieszRep (B e₀) ∈ _
    rw [hBe, hr_proj]
    exact Submodule.subset_span ⟨0, rfl⟩
  have hnorm :
      ‖f - B (∑ n : Fin 1, c n • e n)‖ =
        ‖WithLp.toLp 2 (rieszResidualRhs f e - (rieszResidualMatrix B e e) *ᵥ c)‖ :=
    norm_sub_apply_eq_euclidean_rieszResidual he hf_mem hB_mem c
  have hres0 : f - B (∑ n : Fin 1, c n • e n) = 0 := by
    ext x
    simp [f, B, c, e, e₀]
  have hls : (rieszResidualMatrix B e e).IsLeastSquaresSol
      (WithLp.toLp 2 (rieszResidualRhs f e)) (WithLp.toLp 2 c) := by
    rw [← isResidualMinimizer_iff_isLeastSquaresSol he hf_mem hB_mem c]
    intro d
    rw [hres0, norm_zero]
    exact norm_nonneg _
  have hc : c ≠ 0 := by
    intro h0
    have h0' := congrFun h0 0
    simp [c] at h0'
  exact ⟨e, e, f, B, c, he, hf_mem, hB_mem, hc, hnorm, hls⟩

end NonVacuityWitness

end PaperLib.ReducedBasis

end

end
