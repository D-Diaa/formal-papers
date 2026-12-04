module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.Basis.SMul
public import TauCeti.Algebra.Module.ZLattice.Determinant
public import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
public import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Covector Dual Lattices, Gram-Determinant Inversion, and Hadamard Distortion

In Gillet–Soulé arithmetic intersection theory and the arithmetic Hilbert–Samuel asymptotic
expansion for ample Hermitian line bundles, passing between Euclidean lattices of integral global
sections and their dualizing frames replaces a basis $b = (b_i)_{i \in \iota}$ of a
finite-dimensional real inner product space $E$ by its biorthogonal *covector basis*
$b^\vee = (b_i^\vee)_{i \in \iota}$ characterized by $\langle b_i^\vee, b_j \rangle = \delta_{ij}$.
While the Gram matrix $G(b^\vee) = G(b)^{-1}$ and the covolume and determinant of the dual
$\mathbb{Z}$-lattice $L^\vee$ invert cleanly via $\mathrm{covol}(L^\vee) = \mathrm{covol}(L)^{-1}$
and $\det(L^\vee) = \det(L)^{-1}$, individual covector norms $\lVert b_i^\vee \rVert$ and their
product $\prod_i \lVert b_i^\vee \rVert$ undergo metric distortion whenever $b$ is non-orthogonal.

This module develops the complete theory of covector bases, Gram-matrix and dual-lattice covolume
inversion, Hadamard's orthogonality defect
$\mathrm{defect}(b) = (\prod_i \lVert b_i \rVert) / \sqrt{\det G(b)}$, pairwise Cauchy–Schwarz
covector lower bounds, perpendicular hyperplane-projection identities on
$(\mathrm{span}_{\mathbb{R}}\{b_j \mid j \neq i\})^\perp$, Cramer–Hadamard single-covector and
product-covector upper distortion bounds, the dual-Hadamard identity and inequality, rank-two
closed-form covector laws, three pairwise non-isometric concrete lattice realizations (standard
orthonormal, hexagonal root lattice $A_2$, and anisotropic diagonal lattices), and an unbounded
unimodular shear family proving sharpness of Hadamard distortion at fixed unit covolume. Every
declaration in this module is proved unconditionally under standard Lean axioms.

## Main declarations

- `covectorBasis`: biorthogonal covector basis $b^\vee$ associated to an $\mathbb{R}$-basis $b$.
- `gram_covectorBasis`, `gram_mul_gram_covectorBasis`, `det_gram_covectorBasis`,
  `det_dual_eq_inv`, `covolume_dual_eq_inv`: Gram-matrix inversion and dual-lattice determinant
  and covolume inversion.
- `basisNormProd`, `covectorNormProd`, `orthogonalityDefect`, `one_le_orthogonalityDefect`,
  `one_le_norm_mul_norm_covectorBasis`: Hadamard orthogonality defect and Cauchy–Schwarz covector
  lower bounds.
- `orthogonal_span_compl_eq_span_covectorBasis`, `norm_covectorBasis_eq_inv_norm_starProjection`,
  `norm_covectorBasis_le_prod_erase_div_sqrt_det`,
  `norm_mul_norm_covectorBasis_le_orthogonalityDefect`,
  `one_le_orthogonalityDefect_mul_covectorBasis`, `orthogonalityDefect_covectorBasis_fin_two`:
  perpendicular hyperplane heights, Cramer–Hadamard upper distortion bounds, dual-Hadamard
  inequality, and rank-two exact covector formulas.
- `stdBasis`, `hexagonalBasis`, `diagBasis`, `shearBasis`,
  `exists_shearBasis_orthogonalityDefect_gt`: concrete non-isometric lattice producers and
  unbounded unimodular shear sharpness.
-/

@[expose] public section

open Module Submodule MeasureTheory
open scoped RealInnerProductSpace Matrix

namespace AlgebraicGeometry.Arakelov.CovectorVolume

/-! ### Part 1: Covector Basis, Biorthogonality, and Dual-Lattice Gram Identities -/

section CovectorBasis

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]

/-- The biorthogonal covector basis $b^\vee$ associated to an $\mathbb{R}$-basis $b$ of a real
inner product space $E$, defined as the bilinear dual basis with respect to `innerₗ E`. -/
noncomputable def covectorBasis (b : Module.Basis ι ℝ E) : Module.Basis ι ℝ E :=
  LinearMap.BilinForm.dualBasis (innerₗ E) TauCeti.nondegenerate_inner b

/-- Unfolding identity expressing `covectorBasis` as `LinearMap.BilinForm.dualBasis`. -/
theorem covectorBasis_def (b : Module.Basis ι ℝ E) :
    covectorBasis b = LinearMap.BilinForm.dualBasis (innerₗ E) TauCeti.nondegenerate_inner b := rfl

/-- Biorthogonality of `covectorBasis b` on the left against `b` on the right. -/
theorem inner_covectorBasis_right (b : Module.Basis ι ℝ E) (i j : ι) :
    ⟪covectorBasis b i, b j⟫ = if i = j then 1 else 0 := by
  have h :=
    LinearMap.BilinForm.apply_dualBasis_left (B := innerₗ E) TauCeti.nondegenerate_inner b i j
  rw [innerₗ_apply_apply, ← covectorBasis_def] at h
  rw [h]
  simp only [eq_comm]

/-- Biorthogonality of `b` on the left against `covectorBasis b` on the right. -/
theorem inner_covectorBasis_left (b : Module.Basis ι ℝ E) (i j : ι) :
    ⟪b i, covectorBasis b j⟫ = if i = j then 1 else 0 := by
  rw [real_inner_comm, inner_covectorBasis_right]
  simp only [eq_comm]

/-- Diagonal biorthogonality $\langle b_i^\vee, b_i \rangle = 1$ at matching index $i$. -/
theorem inner_covectorBasis_self (b : Module.Basis ι ℝ E) (i : ι) :
    ⟪covectorBasis b i, b i⟫ = 1 := by simp [inner_covectorBasis_right]

/-- Symmetric diagonal biorthogonality $\langle b_i, b_i^\vee \rangle = 1$ at matching index $i$. -/
theorem inner_self_covectorBasis (b : Module.Basis ι ℝ E) (i : ι) :
    ⟪b i, covectorBasis b i⟫ = 1 := by simp [inner_covectorBasis_left]

/-- Off-diagonal orthogonality $\langle b_i^\vee, b_j \rangle = 0$ for $i \neq j$. -/
theorem inner_covectorBasis_of_ne (b : Module.Basis ι ℝ E) {i j : ι} (hij : i ≠ j) :
    ⟪covectorBasis b i, b j⟫ = 0 := by simp [inner_covectorBasis_right, hij]

/-- Symmetric off-diagonal orthogonality $\langle b_i, b_j^\vee \rangle = 0$ for $i \neq j$. -/
theorem inner_of_ne_covectorBasis (b : Module.Basis ι ℝ E) {i j : ι} (hij : i ≠ j) :
    ⟪b i, covectorBasis b j⟫ = 0 := by simp [inner_covectorBasis_left, hij]

/-- Pairing $x \in E$ with $b_i^\vee$ extracts its $i$-th coordinate in the basis $b$. -/
theorem inner_covectorBasis_eq_repr (b : Module.Basis ι ℝ E) (i : ι) (x : E) :
    ⟪covectorBasis b i, x⟫ = b.repr x i := b.inner_dualBasis_left i x

/-- The $i$-th coordinate of $x \in E$ in `covectorBasis b` equals $\langle b_i, x \rangle$. -/
theorem covectorBasis_repr_apply (b : Module.Basis ι ℝ E) (i : ι) (x : E) :
    (covectorBasis b).repr x i = ⟪b i, x⟫ := by
  rw [covectorBasis_def, LinearMap.BilinForm.dualBasis_repr_apply, innerₗ_apply_apply,
    real_inner_comm]

/-- Involution law $(b^\vee)^\vee = b$ for the covector basis construction. -/
@[scoped simp]
theorem covectorBasis_covectorBasis (b : Module.Basis ι ℝ E) :
    covectorBasis (covectorBasis b) = b := by
  ext i
  refine InnerProductSpace.ext_inner_right_basis (covectorBasis b) fun j ↦ ?_
  rw [inner_covectorBasis_right, inner_covectorBasis_left]

/-- An orthonormal basis is fixed under `covectorBasis`. -/
@[scoped simp]
theorem covectorBasis_orthonormalBasis (o : OrthonormalBasis ι ℝ E) :
    covectorBasis o.toBasis = o.toBasis := by
  ext i
  refine InnerProductSpace.ext_inner_right_basis o.toBasis fun j ↦ ?_
  rw [inner_covectorBasis_right, OrthonormalBasis.coe_toBasis, o.inner_eq_ite]

/-- Expansion $b_i^\vee = \sum_j (G(b)^{-1})_{ij} b_j$ via the inverse Gram matrix. -/
theorem covectorBasis_apply_eq_sum_gram_inv (b : Module.Basis ι ℝ E) (i : ι) :
    covectorBasis b i = ∑ j, (Matrix.gram ℝ b)⁻¹ i j • b j := b.dualBasis_innerₗ_eq_sum i

private lemma gram_eq_toMatrix_innerₗ (b : Module.Basis ι ℝ E) :
    Matrix.gram ℝ b = LinearMap.BilinForm.toMatrix b (innerₗ E) := by
  ext i j
  simp

/-- The Gram matrix of a basis $b$ of a real inner product space has positive determinant. -/
theorem det_gram_pos (b : Module.Basis ι ℝ E) : 0 < (Matrix.gram ℝ b).det :=
  (Matrix.posDef_gram_of_linearIndependent b.linearIndependent).det_pos

/-- The Gram matrix of `covectorBasis b` is the inverse of the Gram matrix of $b$. -/
theorem gram_covectorBasis (b : Module.Basis ι ℝ E) :
    Matrix.gram ℝ (covectorBasis b) = (Matrix.gram ℝ b)⁻¹ := by
  rw [gram_eq_toMatrix_innerₗ (covectorBasis b), covectorBasis_def,
    LinearMap.BilinForm.toMatrix_dualBasis, ← gram_eq_toMatrix_innerₗ b]
  congr 1
  ext i j
  simp [real_inner_comm]

/-- Right inverse identity $G(b) G(b^\vee) = I$ for the Gram matrices of $b$ and $b^\vee$. -/
theorem gram_mul_gram_covectorBasis (b : Module.Basis ι ℝ E) :
    Matrix.gram ℝ b * Matrix.gram ℝ (covectorBasis b) = 1 := by
  rw [gram_covectorBasis]
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_gram_pos b).ne')

/-- Left inverse identity $G(b^\vee) G(b) = I$ for the Gram matrices of $b^\vee$ and $b$. -/
theorem gram_covectorBasis_mul_gram (b : Module.Basis ι ℝ E) :
    Matrix.gram ℝ (covectorBasis b) * Matrix.gram ℝ b = 1 := by
  rw [gram_covectorBasis]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_gram_pos b).ne')

/-- Gram-determinant inversion $\det G(b^\vee) = (\det G(b))^{-1}$. -/
theorem det_gram_covectorBasis (b : Module.Basis ι ℝ E) :
    (Matrix.gram ℝ (covectorBasis b)).det = ((Matrix.gram ℝ b).det)⁻¹ := by
  have hmul : (Matrix.gram ℝ (covectorBasis b)).det * (Matrix.gram ℝ b).det = 1 := by
    rw [← Matrix.det_mul, gram_covectorBasis_mul_gram, Matrix.det_one]
  exact eq_inv_of_mul_eq_one_left hmul

/-- The dual lattice of the $\mathbb{Z}$-span of $b$ is the $\mathbb{Z}$-span of
`covectorBasis b`. -/
theorem dual_span_eq_span_covectorBasis (b : Module.Basis ι ℝ E) :
    ZLattice.dual (Submodule.span ℤ (Set.range b)) =
      Submodule.span ℤ (Set.range (covectorBasis b)) :=
  ZLattice.dual_span_basis b

end CovectorBasis

section DualLatticeSpanInversion

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype ι] [DecidableEq ι]

/-- The covolume of the $\mathbb{Z}$-lattice spanned by $b$ equals $\sqrt{\det G(b)}$. -/
theorem covolume_span_eq_sqrt_det_gram (b : Module.Basis ι ℝ E) :
    ZLattice.covolume (Submodule.span ℤ (Set.range b)) = Real.sqrt (Matrix.gram ℝ b).det := by
  have hpos : 0 ≤ ZLattice.covolume (Submodule.span ℤ (Set.range b)) :=
    (ZLattice.covolume_pos (Submodule.span ℤ (Set.range b)) volume).le
  rw [← ZLattice.covolume_span_sq_eq_det_gram b, Real.sqrt_sq hpos]

/-- The lattice determinant of the $\mathbb{Z}$-span of $b$ equals $\det G(b)$. -/
theorem det_span_eq_det_gram (b : Module.Basis ι ℝ E) :
    ZLattice.det (Submodule.span ℤ (Set.range b)) = (Matrix.gram ℝ b).det := by
  rw [ZLattice.det_def, ZLattice.covolume_span_sq_eq_det_gram]

/-- Covolume inversion for the $\mathbb{Z}$-lattice spanned by `covectorBasis b`. -/
theorem covolume_span_covectorBasis (b : Module.Basis ι ℝ E) :
    ZLattice.covolume (Submodule.span ℤ (Set.range (covectorBasis b))) =
      (ZLattice.covolume (Submodule.span ℤ (Set.range b)))⁻¹ := by
  rw [covolume_span_eq_sqrt_det_gram, covolume_span_eq_sqrt_det_gram, det_gram_covectorBasis,
    Real.sqrt_inv]

/-- Lattice-determinant inversion for the $\mathbb{Z}$-lattice spanned by `covectorBasis b`. -/
theorem det_span_covectorBasis (b : Module.Basis ι ℝ E) :
    ZLattice.det (Submodule.span ℤ (Set.range (covectorBasis b))) =
      (ZLattice.det (Submodule.span ℤ (Set.range b)))⁻¹ := by
  rw [det_span_eq_det_gram, det_span_eq_det_gram, det_gram_covectorBasis]

end DualLatticeSpanInversion

section GeneralDualLatticeInversion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Dual-lattice determinant inversion $\det(L^\vee) = (\det L)^{-1}$ for any full
$\mathbb{Z}$-lattice $L$, proved via `covectorBasis` and Gram-determinant inversion. -/
theorem det_dual_eq_inv (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ZLattice.det (ZLattice.dual L) = (ZLattice.det L)⁻¹ := by
  obtain ⟨κ, _, _, b, rfl⟩ := ZLattice.exists_basis_span_eq ℝ L
  rw [dual_span_eq_span_covectorBasis, det_span_covectorBasis]

/-- Dual-lattice covolume inversion $\mathrm{covol}(L^\vee) = (\mathrm{covol}(L))^{-1}$ for any
full $\mathbb{Z}$-lattice $L$, proved via `covectorBasis`. -/
theorem covolume_dual_eq_inv (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ZLattice.covolume (ZLattice.dual L) = (ZLattice.covolume L)⁻¹ := by
  obtain ⟨κ, _, _, b, rfl⟩ := ZLattice.exists_basis_span_eq ℝ L
  rw [dual_span_eq_span_covectorBasis, covolume_span_covectorBasis]

end GeneralDualLatticeInversion

/-! ### Part 2: Hadamard Orthogonality Defect and Cauchy–Schwarz Covector Lower Bounds -/

/-- Every vector of a basis $b$ has strictly positive norm. -/
theorem norm_basis_pos {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Module.Basis ι ℝ E) (i : ι) : 0 < ‖b i‖ :=
  norm_pos_iff.mpr (b.ne_zero i)

section BasisNormProd

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- Product $\prod_{i \in \iota} \lVert b_i \rVert$ of the Euclidean norms of $b$. -/
noncomputable def basisNormProd (b : Module.Basis ι ℝ E) : ℝ := ∏ i, ‖b i‖

/-- Unfolding identity for `basisNormProd`. -/
theorem basisNormProd_def (b : Module.Basis ι ℝ E) : basisNormProd b = ∏ i, ‖b i‖ := rfl

/-- Every orthonormal basis has unit `basisNormProd`. -/
@[scoped simp]
theorem basisNormProd_orthonormalBasis (o : OrthonormalBasis ι ℝ E) :
    basisNormProd o.toBasis = 1 := by
  rw [basisNormProd_def]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [OrthonormalBasis.coe_toBasis, o.norm_eq_one]

/-- The product `basisNormProd b` of basis vector norms is strictly positive. -/
theorem basisNormProd_pos (b : Module.Basis ι ℝ E) : 0 < basisNormProd b :=
  Finset.prod_pos fun i _ ↦ norm_basis_pos b i

end BasisNormProd

section HadamardAndCauchySchwarz

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]

/-- Product $\prod_{i \in \iota} \lVert b_i^\vee \rVert$ of the Euclidean norms of $b^\vee$. -/
noncomputable def covectorNormProd (b : Module.Basis ι ℝ E) : ℝ := ∏ i, ‖covectorBasis b i‖

/-- Unfolding identity for `covectorNormProd`. -/
theorem covectorNormProd_def (b : Module.Basis ι ℝ E) :
    covectorNormProd b = ∏ i, ‖covectorBasis b i‖ := rfl

/-- Hadamard orthogonality defect $\mathrm{defect}(b)$ measuring the ratio between `basisNormProd b`
and the parallelotope covolume $\sqrt{\det G(b)}$. -/
noncomputable def orthogonalityDefect (b : Module.Basis ι ℝ E) : ℝ :=
  basisNormProd b / Real.sqrt (Matrix.gram ℝ b).det

/-- Unfolding identity for `orthogonalityDefect`. -/
theorem orthogonalityDefect_def (b : Module.Basis ι ℝ E) :
    orthogonalityDefect b = basisNormProd b / Real.sqrt (Matrix.gram ℝ b).det := rfl

/-- Evaluating `basisNormProd` on `covectorBasis b` yields `covectorNormProd b`. -/
@[scoped simp]
theorem basisNormProd_covectorBasis (b : Module.Basis ι ℝ E) :
    basisNormProd (covectorBasis b) = covectorNormProd b := rfl

/-- Evaluating `covectorNormProd` on `covectorBasis b` recovers `basisNormProd b`. -/
@[scoped simp]
theorem covectorNormProd_covectorBasis (b : Module.Basis ι ℝ E) :
    covectorNormProd (covectorBasis b) = basisNormProd b := by
  rw [covectorNormProd_def, covectorBasis_covectorBasis, basisNormProd_def]

/-- Every orthonormal basis has unit `covectorNormProd`. -/
@[scoped simp]
theorem covectorNormProd_orthonormalBasis (o : OrthonormalBasis ι ℝ E) :
    covectorNormProd o.toBasis = 1 := by
  rw [covectorNormProd_def, covectorBasis_orthonormalBasis, ← basisNormProd_def,
    basisNormProd_orthonormalBasis]

/-- Every orthonormal basis attains minimal Hadamard `orthogonalityDefect` equal to $1$. -/
@[scoped simp]
theorem orthogonalityDefect_orthonormalBasis (o : OrthonormalBasis ι ℝ E) :
    orthogonalityDefect o.toBasis = 1 := by
  have hgram : Matrix.gram ℝ o.toBasis = 1 := by
    rw [OrthonormalBasis.coe_toBasis, Matrix.gram_eq_one_iff_orthonormal]
    exact o.orthonormal
  rw [orthogonalityDefect_def, basisNormProd_orthonormalBasis, hgram, Matrix.det_one,
    Real.sqrt_one, div_one]

/-- Every covector in `covectorBasis b` has strictly positive norm. -/
theorem norm_covectorBasis_pos (b : Module.Basis ι ℝ E) (i : ι) : 0 < ‖covectorBasis b i‖ :=
  norm_basis_pos (covectorBasis b) i

/-- The product `covectorNormProd b` of covector norms is strictly positive. -/
theorem covectorNormProd_pos (b : Module.Basis ι ℝ E) : 0 < covectorNormProd b :=
  basisNormProd_pos (covectorBasis b)

/-- The square root $\sqrt{\det G(b)}$ of the Gram determinant of a basis is strictly positive. -/
theorem sqrt_det_gram_pos (b : Module.Basis ι ℝ E) : 0 < Real.sqrt (Matrix.gram ℝ b).det :=
  Real.sqrt_pos.mpr (det_gram_pos b)

/-- Hadamard's inequality for basis norms: $\sqrt{\det G(b)} \le \prod_i \lVert b_i \rVert$. -/
theorem sqrt_det_gram_le_basisNormProd (b : Module.Basis ι ℝ E) :
    Real.sqrt (Matrix.gram ℝ b).det ≤ basisNormProd b := by
  have hgram : (Matrix.gram ℝ b).det ≤ (basisNormProd b) ^ 2 := by
    calc (Matrix.gram ℝ b).det
        = RCLike.re (Matrix.gram ℝ b).det := rfl
      _ ≤ ∏ i, ‖b i‖ ^ 2 := Matrix.re_det_gram_le_prod_norm_sq b
      _ = (basisNormProd b) ^ 2 := by rw [basisNormProd_def, Finset.prod_pow]
  rw [← Real.sqrt_sq (basisNormProd_pos b).le]
  exact Real.sqrt_le_sqrt hgram

/-- Hadamard defect bound: `1 ≤ orthogonalityDefect b` for every basis $b$. -/
theorem one_le_orthogonalityDefect (b : Module.Basis ι ℝ E) : 1 ≤ orthogonalityDefect b := by
  rw [orthogonalityDefect_def, one_le_div (sqrt_det_gram_pos b)]
  exact sqrt_det_gram_le_basisNormProd b

/-- Strict positivity `0 < orthogonalityDefect b` of the Hadamard orthogonality defect. -/
theorem orthogonalityDefect_pos (b : Module.Basis ι ℝ E) : 0 < orthogonalityDefect b :=
  lt_of_lt_of_le zero_lt_one (one_le_orthogonalityDefect b)

/-- Pairwise Cauchy–Schwarz covector lower bound
$1 \le \lVert b_i \rVert \lVert b_i^\vee \rVert$. -/
theorem one_le_norm_mul_norm_covectorBasis (b : Module.Basis ι ℝ E) (i : ι) :
    1 ≤ ‖b i‖ * ‖covectorBasis b i‖ := by
  calc (1 : ℝ) = |⟪b i, covectorBasis b i⟫| := by rw [inner_self_covectorBasis, abs_one]
    _ ≤ ‖b i‖ * ‖covectorBasis b i‖ := abs_real_inner_le_norm (b i) (covectorBasis b i)

/-- Reciprocal lower bound $\lVert b_i \rVert^{-1} \le \lVert b_i^\vee \rVert$ on covector norms. -/
theorem inv_norm_le_norm_covectorBasis (b : Module.Basis ι ℝ E) (i : ι) :
    (‖b i‖)⁻¹ ≤ ‖covectorBasis b i‖ := by
  rw [inv_eq_one_div, div_le_iff₀' (norm_basis_pos b i)]
  exact one_le_norm_mul_norm_covectorBasis b i

/-- Product Cauchy–Schwarz bound `1 ≤ basisNormProd b * covectorNormProd b`. -/
theorem one_le_basisNormProd_mul_covectorNormProd (b : Module.Basis ι ℝ E) :
    1 ≤ basisNormProd b * covectorNormProd b := by
  rw [basisNormProd_def, covectorNormProd_def, ← Finset.prod_mul_distrib]
  calc (1 : ℝ) = ∏ _i : ι, (1 : ℝ) := by simp
    _ ≤ ∏ i : ι, (‖b i‖ * ‖covectorBasis b i‖) := by
      gcongr with i
      exact one_le_norm_mul_norm_covectorBasis b i

/-- Lower bound `(basisNormProd b)⁻¹ ≤ covectorNormProd b` on the covector norm product. -/
theorem inv_basisNormProd_le_covectorNormProd (b : Module.Basis ι ℝ E) :
    (basisNormProd b)⁻¹ ≤ covectorNormProd b := by
  rw [inv_eq_one_div, div_le_iff₀' (basisNormProd_pos b)]
  exact one_le_basisNormProd_mul_covectorNormProd b

/-- Dual Hadamard covector-product lower bound
$\sqrt{(\det G(b))^{-1}} \le \prod_i \lVert b_i^\vee \rVert$. -/
theorem sqrt_inv_det_gram_le_covectorNormProd (b : Module.Basis ι ℝ E) :
    Real.sqrt (Matrix.gram ℝ b).det⁻¹ ≤ covectorNormProd b := by
  have h := sqrt_det_gram_le_basisNormProd (covectorBasis b)
  rwa [det_gram_covectorBasis, basisNormProd_covectorBasis] at h

/-- Inverse-covolume form $(\sqrt{\det G(b)})^{-1} \le \prod_i \lVert b_i^\vee \rVert$. -/
theorem inv_sqrt_det_gram_le_covectorNormProd (b : Module.Basis ι ℝ E) :
    (Real.sqrt (Matrix.gram ℝ b).det)⁻¹ ≤ covectorNormProd b := by
  rw [← Real.sqrt_inv]
  exact sqrt_inv_det_gram_le_covectorNormProd b

end HadamardAndCauchySchwarz

section DefectCovolumeBridge

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype ι]

/-- Measure-theoretic characterization of `orthogonalityDefect b` via lattice covolume. -/
theorem orthogonalityDefect_eq_basisNormProd_div_covolume [DecidableEq ι]
    (b : Module.Basis ι ℝ E) :
    orthogonalityDefect b =
      basisNormProd b / ZLattice.covolume (Submodule.span ℤ (Set.range b)) := by
  rw [orthogonalityDefect_def, covolume_span_eq_sqrt_det_gram]

/-- Hadamard covolume bound on the $\mathbb{Z}$-lattice spanned by $b$. -/
theorem covolume_span_le_basisNormProd (b : Module.Basis ι ℝ E) :
    ZLattice.covolume (Submodule.span ℤ (Set.range b)) ≤ basisNormProd b := by
  classical
  rw [covolume_span_eq_sqrt_det_gram]
  exact sqrt_det_gram_le_basisNormProd b

end DefectCovolumeBridge

/-! ### Part 3: Hyperplane Projection, Cramer–Hadamard Upper Distortion, and Dual-Hadamard -/

private lemma gram_eq_transpose_toMatrix_mul_gram_mul {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] (b : Module.Basis ι ℝ E) (v : ι → E) :
    Matrix.gram ℝ v = (b.toMatrix v)ᵀ * Matrix.gram ℝ b * b.toMatrix v := by
  classical
  rw [Matrix.mul_assoc]
  ext p q
  rw [Matrix.gram_apply]
  conv_lhs => rw [← b.sum_repr (v q), ← b.sum_repr (v p)]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Module.Basis.toMatrix_apply,
    Matrix.gram_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  ring

section HyperplaneAndCramerHadamard

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]

/-- Inner product $\langle b_i^\vee, b_j^\vee \rangle = (G(b)^{-1})_{ij}$ of two covectors. -/
theorem inner_covectorBasis_covectorBasis (b : Module.Basis ι ℝ E) (i j : ι) :
    ⟪covectorBasis b i, covectorBasis b j⟫ = (Matrix.gram ℝ b)⁻¹ i j := by
  rw [← Matrix.gram_apply, gram_covectorBasis]

/-- Squared norm identity $\lVert b_i^\vee \rVert^2 = (G(b)^{-1})_{ii}$. -/
theorem norm_covectorBasis_sq_eq_gram_inv (b : Module.Basis ι ℝ E) (i : ι) :
    ‖covectorBasis b i‖ ^ 2 = (Matrix.gram ℝ b)⁻¹ i i := by
  rw [← real_inner_self_eq_norm_sq, inner_covectorBasis_covectorBasis]

/-- Exact covector norm formula $\lVert b_i^\vee \rVert = \sqrt{(G(b)^{-1})_{ii}}$. -/
theorem norm_covectorBasis_eq_sqrt_gram_inv (b : Module.Basis ι ℝ E) (i : ι) :
    ‖covectorBasis b i‖ = Real.sqrt ((Matrix.gram ℝ b)⁻¹ i i) := by
  rw [← norm_covectorBasis_sq_eq_gram_inv, Real.sqrt_sq (norm_nonneg _)]

/-- Cramer–adjugate formula $\lVert b_i^\vee \rVert^2 = \mathrm{adj}(G(b))_{ii} / \det G(b)$. -/
theorem norm_covectorBasis_sq_eq_adjugate_div_det (b : Module.Basis ι ℝ E) (i : ι) :
    ‖covectorBasis b i‖ ^ 2 = (Matrix.gram ℝ b).adjugate i i / (Matrix.gram ℝ b).det := by
  rw [norm_covectorBasis_sq_eq_gram_inv, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
    Ring.inverse_eq_inv, inv_mul_eq_div]

/-- The $i$-th covector $b_i^\vee$ lies in $(\mathrm{span}_{\mathbb{R}}(b(\{i\}^c)))^\perp$. -/
theorem covectorBasis_mem_orthogonal_span_compl (b : Module.Basis ι ℝ E) (i : ι) :
    covectorBasis b i ∈ (Submodule.span ℝ (b '' ({i}ᶜ : Set ι)))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro x ⟨j, hj, rfl⟩
    exact inner_of_ne_covectorBasis b (Set.mem_compl_singleton_iff.mp hj)
  · exact inner_zero_left _
  · intro x y _ _ hx hy
    rw [inner_add_left, hx, hy, add_zero]
  · intro r x _ hx
    rw [real_inner_smul_left, hx, mul_zero]

/-- The orthogonal complement $(\mathrm{span}_{\mathbb{R}}(b(\{i\}^c)))^\perp$ is the line spanned
by $b_i^\vee$. -/
theorem orthogonal_span_compl_eq_span_covectorBasis (b : Module.Basis ι ℝ E) (i : ι) :
    (Submodule.span ℝ (b '' ({i}ᶜ : Set ι)))ᗮ = Submodule.span ℝ {covectorBasis b i} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr
    (Set.singleton_subset_iff.mpr (covectorBasis_mem_orthogonal_span_compl b i)))
  intro y hy
  rw [Submodule.mem_span_singleton]
  refine ⟨⟪b i, y⟫, ?_⟩
  conv_rhs => rw [← (covectorBasis b).sum_repr y]
  rw [Finset.sum_eq_single i]
  · rw [covectorBasis_repr_apply]
  · intro j _ hji
    have hbj : b j ∈ Submodule.span ℝ (b '' ({i}ᶜ : Set ι)) :=
      Submodule.subset_span ⟨j, Set.mem_compl_singleton_iff.mpr hji, rfl⟩
    rw [covectorBasis_repr_apply, Submodule.inner_right_of_mem_orthogonal hbj hy, zero_smul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma det_gram_eq_det_sq_mul_det_gram (b : Module.Basis ι ℝ E) (v : ι → E) :
    (Matrix.gram ℝ v).det = (b.det v) ^ 2 * (Matrix.gram ℝ b).det := by
  rw [gram_eq_transpose_toMatrix_mul_gram_mul b v, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Module.Basis.det_apply]
  ring

private lemma toMatrix_update_covectorBasis (b : Module.Basis ι ℝ E) (i : ι) :
    b.toMatrix (Function.update b i (covectorBasis b i)) =
      (1 : Matrix ι ι ℝ).updateCol i (fun k ↦ b.repr (covectorBasis b i) k) := by
  ext k j
  rw [Module.Basis.toMatrix_apply]
  by_cases hji : j = i
  · subst hji
    simp
  · rw [Function.update_of_ne hji, Matrix.updateCol_ne hji, b.repr_self, Finsupp.single_apply,
      Matrix.one_apply]
    simp only [eq_comm]

private lemma basis_det_update_covectorBasis (b : Module.Basis ι ℝ E) (i : ι) :
    b.det (Function.update b i (covectorBasis b i)) = ‖covectorBasis b i‖ ^ 2 := by
  rw [Module.Basis.det_apply, toMatrix_update_covectorBasis, ← Matrix.cramer_apply,
    Matrix.cramer_one, one_apply_eq_self, ← inner_covectorBasis_eq_repr,
    real_inner_self_eq_norm_sq]

/-- Cramer–Hadamard squared single-covector inequality
$\lVert b_i^\vee \rVert^2 \det G(b) \le \prod_{j \neq i} \lVert b_j \rVert^2$. -/
theorem norm_covectorBasis_sq_mul_det_gram_le (b : Module.Basis ι ℝ E) (i : ι) :
    ‖covectorBasis b i‖ ^ 2 * (Matrix.gram ℝ b).det ≤
      ∏ j ∈ Finset.univ.erase i, ‖b j‖ ^ 2 := by
  let v : ι → E := Function.update b i (covectorBasis b i)
  have hdet : (Matrix.gram ℝ v).det = ‖covectorBasis b i‖ ^ 4 * (Matrix.gram ℝ b).det := by
    rw [det_gram_eq_det_sq_mul_det_gram b v, basis_det_update_covectorBasis]
    ring
  have hhad : (Matrix.gram ℝ v).det ≤
      ‖covectorBasis b i‖ ^ 2 * ∏ j ∈ Finset.univ.erase i, ‖b j‖ ^ 2 := by
    calc (Matrix.gram ℝ v).det
        = RCLike.re (Matrix.gram ℝ v).det := rfl
      _ ≤ ∏ j, ‖v j‖ ^ 2 := Matrix.re_det_gram_le_prod_norm_sq v
      _ = ‖v i‖ ^ 2 * ∏ j ∈ Finset.univ.erase i, ‖v j‖ ^ 2 :=
          (Finset.mul_prod_erase Finset.univ (fun j ↦ ‖v j‖ ^ 2) (Finset.mem_univ i)).symm
      _ = ‖covectorBasis b i‖ ^ 2 * ∏ j ∈ Finset.univ.erase i, ‖b j‖ ^ 2 := by
          congr 1
          · simp [v]
          · refine Finset.prod_congr rfl fun j hj ↦ ?_
            simp [v, Finset.ne_of_mem_erase hj]
  rw [hdet] at hhad
  have hpos : 0 < ‖covectorBasis b i‖ ^ 2 := pow_pos (norm_covectorBasis_pos b i) 2
  have hmul :
      ‖covectorBasis b i‖ ^ 2 * (‖covectorBasis b i‖ ^ 2 * (Matrix.gram ℝ b).det) ≤
        ‖covectorBasis b i‖ ^ 2 * ∏ j ∈ Finset.univ.erase i, ‖b j‖ ^ 2 := by linarith
  exact le_of_mul_le_mul_left hmul hpos

/-- Single-covector Cramer–Hadamard upper bound
$\lVert b_i^\vee \rVert \le (\prod_{j \neq i} \lVert b_j \rVert) / \sqrt{\det G(b)}$. -/
theorem norm_covectorBasis_le_prod_erase_div_sqrt_det (b : Module.Basis ι ℝ E) (i : ι) :
    ‖covectorBasis b i‖ ≤
      (∏ j ∈ Finset.univ.erase i, ‖b j‖) / Real.sqrt (Matrix.gram ℝ b).det := by
  rw [le_div_iff₀ (sqrt_det_gram_pos b)]
  have hprod_nonneg : 0 ≤ ∏ j ∈ Finset.univ.erase i, ‖b j‖ :=
    Finset.prod_nonneg fun j _ ↦ norm_nonneg (b j)
  have hsq : (‖covectorBasis b i‖ * Real.sqrt (Matrix.gram ℝ b).det) ^ 2 ≤
      (∏ j ∈ Finset.univ.erase i, ‖b j‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (det_gram_pos b).le, ← Finset.prod_pow]
    exact norm_covectorBasis_sq_mul_det_gram_le b i
  have hleft_nonneg : 0 ≤ ‖covectorBasis b i‖ * Real.sqrt (Matrix.gram ℝ b).det :=
    mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hleft_nonneg, ← Real.sqrt_sq hprod_nonneg]
  exact Real.sqrt_le_sqrt hsq

/-- Single-pair distortion upper bound
$\lVert b_i \rVert \lVert b_i^\vee \rVert \le \mathrm{defect}(b)$. -/
theorem norm_mul_norm_covectorBasis_le_orthogonalityDefect (b : Module.Basis ι ℝ E) (i : ι) :
    ‖b i‖ * ‖covectorBasis b i‖ ≤ orthogonalityDefect b := by
  have hmul := mul_le_mul_of_nonneg_left (norm_covectorBasis_le_prod_erase_div_sqrt_det b i)
    (norm_nonneg (b i))
  have herase : ‖b i‖ * ∏ j ∈ Finset.univ.erase i, ‖b j‖ = basisNormProd b :=
    Finset.mul_prod_erase Finset.univ (fun j ↦ ‖b j‖) (Finset.mem_univ i)
  rw [← mul_div_assoc, herase, ← orthogonalityDefect_def] at hmul
  exact hmul

/-- Two-sided single-pair distortion sandwich
$1 \le \lVert b_i \rVert \lVert b_i^\vee \rVert \le \mathrm{defect}(b)$. -/
theorem norm_mul_norm_covectorBasis_bounds (b : Module.Basis ι ℝ E) (i : ι) :
    1 ≤ ‖b i‖ * ‖covectorBasis b i‖ ∧
      ‖b i‖ * ‖covectorBasis b i‖ ≤ orthogonalityDefect b :=
  ⟨one_le_norm_mul_norm_covectorBasis b i,
    norm_mul_norm_covectorBasis_le_orthogonalityDefect b i⟩

/-- Product distortion upper bound comparing `basisNormProd b * covectorNormProd b` to the
$\lvert \iota \rvert$-th power of `orthogonalityDefect b`. -/
theorem basisNormProd_mul_covectorNormProd_le_pow_orthogonalityDefect (b : Module.Basis ι ℝ E) :
    basisNormProd b * covectorNormProd b ≤ (orthogonalityDefect b) ^ Fintype.card ι := by
  rw [basisNormProd_def, covectorNormProd_def, ← Finset.prod_mul_distrib]
  calc ∏ i : ι, (‖b i‖ * ‖covectorBasis b i‖)
      ≤ ∏ _i : ι, orthogonalityDefect b := by
        gcongr with i
        exact norm_mul_norm_covectorBasis_le_orthogonalityDefect b i
    _ = (orthogonalityDefect b) ^ Fintype.card ι := by simp

/-- Upper bound on `covectorNormProd b` in terms of `orthogonalityDefect b` and
`basisNormProd b`. -/
theorem covectorNormProd_le_pow_orthogonalityDefect_div_basisNormProd (b : Module.Basis ι ℝ E) :
    covectorNormProd b ≤ (orthogonalityDefect b) ^ Fintype.card ι / basisNormProd b := by
  rw [le_div_iff₀ (basisNormProd_pos b), mul_comm]
  exact basisNormProd_mul_covectorNormProd_le_pow_orthogonalityDefect b

/-- Exact dual-Hadamard product identity: the product of the Hadamard defects of $b$ and $b^\vee$
equals `basisNormProd b * covectorNormProd b`. -/
theorem orthogonalityDefect_mul_covectorBasis (b : Module.Basis ι ℝ E) :
    orthogonalityDefect b * orthogonalityDefect (covectorBasis b) =
      basisNormProd b * covectorNormProd b := by
  have hsqrt_ne : Real.sqrt (Matrix.gram ℝ b).det ≠ 0 := (sqrt_det_gram_pos b).ne'
  rw [orthogonalityDefect_def, orthogonalityDefect_def, basisNormProd_covectorBasis,
    det_gram_covectorBasis, Real.sqrt_inv, div_inv_eq_mul]
  field_simp [hsqrt_ne]

/-- Dual-Hadamard inequality $1 \le \mathrm{defect}(b) \mathrm{defect}(b^\vee)$. -/
theorem one_le_orthogonalityDefect_mul_covectorBasis (b : Module.Basis ι ℝ E) :
    1 ≤ orthogonalityDefect b * orthogonalityDefect (covectorBasis b) := by
  rw [orthogonalityDefect_mul_covectorBasis]
  exact one_le_basisNormProd_mul_covectorNormProd b

/-- Upper bound $\mathrm{defect}(b^\vee) \le \mathrm{defect}(b)^{\lvert \iota \rvert - 1}$ in
positive dimension. -/
theorem orthogonalityDefect_covectorBasis_le_pow [Nonempty ι] (b : Module.Basis ι ℝ E) :
    orthogonalityDefect (covectorBasis b) ≤ (orthogonalityDefect b) ^ (Fintype.card ι - 1) := by
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hmul : orthogonalityDefect b * orthogonalityDefect (covectorBasis b) ≤
      orthogonalityDefect b * (orthogonalityDefect b) ^ (Fintype.card ι - 1) := by
    rw [orthogonalityDefect_mul_covectorBasis, ← pow_succ', Nat.sub_add_cancel hcard]
    exact basisNormProd_mul_covectorNormProd_le_pow_orthogonalityDefect b
  exact le_of_mul_le_mul_left hmul (orthogonalityDefect_pos b)

/-- Orthogonal-basis covector rigidity: whenever `orthogonalityDefect b = 1`, every covector has
exact reciprocal norm $\lVert b_i^\vee \rVert = \lVert b_i \rVert^{-1}$. -/
theorem norm_covectorBasis_eq_inv_of_orthogonalityDefect_eq_one {b : Module.Basis ι ℝ E}
    (hdef : orthogonalityDefect b = 1) (i : ι) :
    ‖covectorBasis b i‖ = (‖b i‖)⁻¹ := by
  have hlow := one_le_norm_mul_norm_covectorBasis b i
  have hhigh := norm_mul_norm_covectorBasis_le_orthogonalityDefect b i
  rw [hdef] at hhigh
  exact eq_inv_of_mul_eq_one_right (le_antisymm hhigh hlow)

end HyperplaneAndCramerHadamard

section HyperplaneStarProjection

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι] [DecidableEq ι]

/-- Orthogonal projection of $b_i$ onto $(\mathrm{span}_{\mathbb{R}}(b(\{i\}^c)))^\perp$ equals
$\lVert b_i^\vee \rVert^{-2} b_i^\vee$. -/
theorem starProjection_orthogonal_span_compl_self (b : Module.Basis ι ℝ E) (i : ι) :
    ((Submodule.span ℝ (b '' ({i}ᶜ : Set ι)))ᗮ).starProjection (b i) =
      (‖covectorBasis b i‖ ^ 2)⁻¹ • covectorBasis b i := by
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (Submodule.smul_mem _ _ (covectorBasis_mem_orthogonal_span_compl b i)) ?_
  refine (Submodule.le_orthogonal_orthogonal (K := Submodule.span ℝ (b '' ({i}ᶜ : Set ι)))) ?_
  set w : E := b i - (‖covectorBasis b i‖ ^ 2)⁻¹ • covectorBasis b i
  have hw_repr : b.repr w i = 0 := by
    have hc_ne : ‖covectorBasis b i‖ ^ 2 ≠ 0 := (pow_pos (norm_covectorBasis_pos b i) 2).ne'
    rw [← inner_covectorBasis_eq_repr, inner_sub_right, inner_covectorBasis_self,
      real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_cancel₀ hc_ne, sub_self]
  rw [← b.sum_repr w, ← Finset.add_sum_erase Finset.univ (fun j ↦ b.repr w j • b j)
    (Finset.mem_univ i), hw_repr, zero_smul, zero_add]
  refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  exact Submodule.subset_span ⟨j, Set.mem_compl_singleton_iff.mpr hji, rfl⟩

/-- The perpendicular height $\lVert P_{H_i^\perp}(b_i) \rVert$ above the complementary hyperplane
equals $\lVert b_i^\vee \rVert^{-1}$. -/
theorem norm_starProjection_orthogonal_span_compl_self (b : Module.Basis ι ℝ E) (i : ι) :
    ‖((Submodule.span ℝ (b '' ({i}ᶜ : Set ι)))ᗮ).starProjection (b i)‖ =
      (‖covectorBasis b i‖)⁻¹ := by
  have hc_pos : 0 < ‖covectorBasis b i‖ := norm_covectorBasis_pos b i
  rw [starProjection_orthogonal_span_compl_self, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (pow_pos hc_pos 2)), sq, mul_inv, mul_assoc,
    inv_mul_cancel₀ hc_pos.ne', mul_one]

/-- Perpendicular-height covector norm law expressing $\lVert b_i^\vee \rVert$ as the reciprocal
norm of the orthogonal projection of $b_i$ onto $(\mathrm{span}_{\mathbb{R}}(b(\{i\}^c)))^\perp$. -/
theorem norm_covectorBasis_eq_inv_norm_starProjection (b : Module.Basis ι ℝ E) (i : ι) :
    ‖covectorBasis b i‖ =
      (‖((Submodule.span ℝ (b '' ({i}ᶜ : Set ι)))ᗮ).starProjection (b i)‖)⁻¹ := by
  rw [norm_starProjection_orthogonal_span_compl_self, inv_inv]

end HyperplaneStarProjection

section RankTwoClosedForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Closed-form norm $\lVert b_0^\vee \rVert = \lVert b_1 \rVert / \sqrt{\det G(b)}$ for the first
covector of any rank-two basis $b : \mathrm{Fin}\,2 \to E$. -/
theorem norm_covectorBasis_fin_two_zero (b : Module.Basis (Fin 2) ℝ E) :
    ‖covectorBasis b 0‖ = ‖b 1‖ / Real.sqrt (Matrix.gram ℝ b).det := by
  let v : Fin 2 → E := Function.update b 0 (covectorBasis b 0)
  have hdet1 : (Matrix.gram ℝ v).det = ‖covectorBasis b 0‖ ^ 4 * (Matrix.gram ℝ b).det := by
    rw [det_gram_eq_det_sq_mul_det_gram b v, basis_det_update_covectorBasis]
    ring
  have hdet2 : (Matrix.gram ℝ v).det = ‖covectorBasis b 0‖ ^ 2 * ‖b 1‖ ^ 2 := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hv0 : v 0 = covectorBasis b 0 := Function.update_self 0 (covectorBasis b 0) b
    have hv1 : v 1 = b 1 := Function.update_of_ne h10 (covectorBasis b 0) b
    rw [Matrix.det_fin_two, Matrix.gram_apply, Matrix.gram_apply, Matrix.gram_apply,
      Matrix.gram_apply, hv0, hv1, inner_covectorBasis_of_ne b h01, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    ring
  have hsq_eq : ‖covectorBasis b 0‖ ^ 2 * (Matrix.gram ℝ b).det = ‖b 1‖ ^ 2 := by
    have hc_pos : 0 < ‖covectorBasis b 0‖ ^ 2 := pow_pos (norm_covectorBasis_pos b 0) 2
    have hmul :
        ‖covectorBasis b 0‖ ^ 2 * (‖covectorBasis b 0‖ ^ 2 * (Matrix.gram ℝ b).det) =
          ‖covectorBasis b 0‖ ^ 2 * ‖b 1‖ ^ 2 := by linarith
    exact mul_left_cancel₀ hc_pos.ne' hmul
  rw [eq_div_iff (sqrt_det_gram_pos b).ne']
  have hleft : 0 ≤ ‖covectorBasis b 0‖ * Real.sqrt (Matrix.gram ℝ b).det :=
    mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hleft, ← Real.sqrt_sq (norm_nonneg (b 1)), mul_pow,
    Real.sq_sqrt (det_gram_pos b).le, hsq_eq]

/-- Closed-form norm $\lVert b_1^\vee \rVert = \lVert b_0 \rVert / \sqrt{\det G(b)}$ for the second
covector of any rank-two basis $b : \mathrm{Fin}\,2 \to E$. -/
theorem norm_covectorBasis_fin_two_one (b : Module.Basis (Fin 2) ℝ E) :
    ‖covectorBasis b 1‖ = ‖b 0‖ / Real.sqrt (Matrix.gram ℝ b).det := by
  let v : Fin 2 → E := Function.update b 1 (covectorBasis b 1)
  have hdet1 : (Matrix.gram ℝ v).det = ‖covectorBasis b 1‖ ^ 4 * (Matrix.gram ℝ b).det := by
    rw [det_gram_eq_det_sq_mul_det_gram b v, basis_det_update_covectorBasis]
    ring
  have hdet2 : (Matrix.gram ℝ v).det = ‖b 0‖ ^ 2 * ‖covectorBasis b 1‖ ^ 2 := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hv0 : v 0 = b 0 := Function.update_of_ne h01 (covectorBasis b 1) b
    have hv1 : v 1 = covectorBasis b 1 := Function.update_self 1 (covectorBasis b 1) b
    rw [Matrix.det_fin_two, Matrix.gram_apply, Matrix.gram_apply, Matrix.gram_apply,
      Matrix.gram_apply, hv0, hv1, inner_of_ne_covectorBasis b h01, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    ring
  have hsq_eq : ‖covectorBasis b 1‖ ^ 2 * (Matrix.gram ℝ b).det = ‖b 0‖ ^ 2 := by
    have hc_pos : 0 < ‖covectorBasis b 1‖ ^ 2 := pow_pos (norm_covectorBasis_pos b 1) 2
    have hmul :
        ‖covectorBasis b 1‖ ^ 2 * (‖covectorBasis b 1‖ ^ 2 * (Matrix.gram ℝ b).det) =
          ‖covectorBasis b 1‖ ^ 2 * ‖b 0‖ ^ 2 := by linarith
    exact mul_left_cancel₀ hc_pos.ne' hmul
  rw [eq_div_iff (sqrt_det_gram_pos b).ne']
  have hleft : 0 ≤ ‖covectorBasis b 1‖ * Real.sqrt (Matrix.gram ℝ b).det :=
    mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hleft, ← Real.sqrt_sq (norm_nonneg (b 0)), mul_pow,
    Real.sq_sqrt (det_gram_pos b).le, hsq_eq]

/-- Rank-two covector norm product identity `covectorNormProd b = basisNormProd b / det G(b)`. -/
theorem covectorNormProd_fin_two (b : Module.Basis (Fin 2) ℝ E) :
    covectorNormProd b = basisNormProd b / (Matrix.gram ℝ b).det := by
  rw [covectorNormProd_def, basisNormProd_def, Fin.prod_univ_two, Fin.prod_univ_two,
    norm_covectorBasis_fin_two_zero, norm_covectorBasis_fin_two_one, div_mul_div_comm,
    Real.mul_self_sqrt (det_gram_pos b).le, mul_comm ‖b 1‖ ‖b 0‖]

/-- Rank-two defect symmetry `orthogonalityDefect (covectorBasis b) = orthogonalityDefect b`. -/
theorem orthogonalityDefect_covectorBasis_fin_two (b : Module.Basis (Fin 2) ℝ E) :
    orthogonalityDefect (covectorBasis b) = orthogonalityDefect b := by
  have hdet_pos : 0 < (Matrix.gram ℝ b).det := det_gram_pos b
  have hsqrt_ne : Real.sqrt (Matrix.gram ℝ b).det ≠ 0 := (sqrt_det_gram_pos b).ne'
  rw [orthogonalityDefect_def, orthogonalityDefect_def, basisNormProd_covectorBasis,
    covectorNormProd_fin_two, det_gram_covectorBasis, Real.sqrt_inv, div_inv_eq_mul]
  calc basisNormProd b / (Matrix.gram ℝ b).det * Real.sqrt (Matrix.gram ℝ b).det
      = basisNormProd b * Real.sqrt (Matrix.gram ℝ b).det /
          (Real.sqrt (Matrix.gram ℝ b).det * Real.sqrt (Matrix.gram ℝ b).det) := by
            rw [Real.mul_self_sqrt hdet_pos.le, div_mul_eq_mul_div]
    _ = basisNormProd b / Real.sqrt (Matrix.gram ℝ b).det := by
          rw [mul_div_mul_right _ _ hsqrt_ne]

end RankTwoClosedForm

/-! ### Part 4: Concrete Non-Isometric Lattice Producers and Unbounded Shear Sharpness -/

section StandardAndDiagonalLattices

/-- Producer 1: the standard orthonormal coordinate basis of `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def stdBasis (n : ℕ) : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

/-- Definitional unfolding of `stdBasis n` as `(EuclideanSpace.basisFun (Fin n) ℝ).toBasis`. -/
theorem stdBasis_def (n : ℕ) : stdBasis n = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis := rfl

/-- The standard unimodular integer lattice $\mathbb{Z}^n \subseteq \mathbb{R}^n$ spanned by
`stdBasis n`. -/
noncomputable def stdLattice (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range (stdBasis n))

/-- The standard basis of `EuclideanSpace ℝ (Fin n)` is self-dual under `covectorBasis`. -/
@[scoped simp]
theorem covectorBasis_stdBasis (n : ℕ) : covectorBasis (stdBasis n) = stdBasis n :=
  covectorBasis_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ)

/-- `stdBasis n` has unit basis norm product. -/
@[scoped simp]
theorem basisNormProd_stdBasis (n : ℕ) : basisNormProd (stdBasis n) = 1 :=
  basisNormProd_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ)

/-- `stdBasis n` has unit covector norm product. -/
@[scoped simp]
theorem covectorNormProd_stdBasis (n : ℕ) : covectorNormProd (stdBasis n) = 1 :=
  covectorNormProd_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ)

/-- `stdBasis n` attains minimal Hadamard `orthogonalityDefect` equal to $1$. -/
@[scoped simp]
theorem orthogonalityDefect_stdBasis (n : ℕ) : orthogonalityDefect (stdBasis n) = 1 :=
  orthogonalityDefect_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ)

/-- The Gram matrix of `stdBasis n` is the $n \times n$ identity matrix. -/
theorem gram_stdBasis (n : ℕ) : Matrix.gram ℝ (stdBasis n) = 1 := by
  rw [stdBasis, OrthonormalBasis.coe_toBasis, Matrix.gram_eq_one_iff_orthonormal]
  exact (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal

/-- The Gram determinant of `stdBasis n` equals $1$. -/
theorem det_gram_stdBasis (n : ℕ) : (Matrix.gram ℝ (stdBasis n)).det = 1 := by
  rw [gram_stdBasis, Matrix.det_one]

/-- Self-duality `(stdLattice n)^∨ = stdLattice n` of the standard Euclidean lattice. -/
theorem dual_stdLattice (n : ℕ) : ZLattice.dual (stdLattice n) = stdLattice n := by
  rw [stdLattice, stdBasis, OrthonormalBasis.coe_toBasis]
  exact ZLattice.dual_span_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ)

/-- The standard lattice `stdLattice n` is unimodular. -/
theorem isUnimodular_stdLattice (n : ℕ) : ZLattice.IsUnimodular (stdLattice n) :=
  ZLattice.isUnimodular_iff_eq_dual.mpr (dual_stdLattice n).symm

/-- `stdLattice n` has covolume $1$. -/
theorem covolume_stdLattice (n : ℕ) : ZLattice.covolume (stdLattice n) = 1 := by
  rw [stdLattice, covolume_span_eq_sqrt_det_gram, det_gram_stdBasis, Real.sqrt_one]

/-- `stdLattice n` has determinant $1$. -/
theorem det_stdLattice (n : ℕ) : ZLattice.det (stdLattice n) = 1 := by
  rw [stdLattice, det_span_eq_det_gram, det_gram_stdBasis]

/-- Producer 3: anisotropic diagonal basis of `EuclideanSpace ℝ (Fin n)` with positive weights
$w : \mathrm{Fin}\,n \to \mathbb{R}_{>0}$. -/
noncomputable def diagBasis {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (stdBasis n).unitsSMul fun i ↦ Units.mk0 (w i) (hw i).ne'

/-- Full anisotropic rectangular lattice spanned over $\mathbb{Z}$ by `diagBasis w hw`. -/
noncomputable def diagLattice {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range (diagBasis w hw))

/-- Evaluation of the $i$-th vector of `diagBasis w hw` as $w_i e_i$. -/
theorem diagBasis_apply {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (i : Fin n) :
    diagBasis w hw i = w i • stdBasis n i := by
  rw [diagBasis, Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0]

/-- The Gram matrix of `diagBasis w hw` is the diagonal matrix with diagonal entries $w_i^2$. -/
theorem gram_diagBasis {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    Matrix.gram ℝ (diagBasis w hw) = Matrix.diagonal fun i ↦ (w i) ^ 2 := by
  ext i j
  rw [Matrix.gram_apply, diagBasis_apply, diagBasis_apply, real_inner_smul_left,
    real_inner_smul_right, ← Matrix.gram_apply, gram_stdBasis]
  by_cases hij : i = j
  · subst hij
    simp [sq]
  · simp [hij]

/-- Exact Gram determinant $\det G(\mathrm{diagBasis}(w)) = \prod_i w_i^2$. -/
theorem det_gram_diagBasis {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    (Matrix.gram ℝ (diagBasis w hw)).det = ∏ i, (w i) ^ 2 := by
  rw [gram_diagBasis, Matrix.det_diagonal]

/-- Norm $\lVert (\mathrm{diagBasis}\,w\,hw)_i \rVert = w_i$ of each weighted coordinate vector. -/
theorem norm_diagBasis {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (i : Fin n) :
    ‖diagBasis w hw i‖ = w i := by
  rw [diagBasis_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (hw i), stdBasis,
    OrthonormalBasis.coe_toBasis, (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one, mul_one]

/-- Product of norms `basisNormProd (diagBasis w hw) = ∏ i, w i`. -/
theorem basisNormProd_diagBasis {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    basisNormProd (diagBasis w hw) = ∏ i, w i := by
  rw [basisNormProd_def]
  exact Finset.prod_congr rfl fun i _ ↦ norm_diagBasis w hw i

/-- Every anisotropic diagonal basis attains minimal Hadamard `orthogonalityDefect` equal to $1$. -/
@[scoped simp]
theorem orthogonalityDefect_diagBasis {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    orthogonalityDefect (diagBasis w hw) = 1 := by
  have hprod_pos : 0 < ∏ i, w i := Finset.prod_pos fun i _ ↦ hw i
  rw [orthogonalityDefect_def, basisNormProd_diagBasis, det_gram_diagBasis, Finset.prod_pow,
    Real.sqrt_sq hprod_pos.le, div_self hprod_pos.ne']

/-- The covector basis of `diagBasis w hw` is the reciprocal-weight diagonal basis. -/
theorem covectorBasis_diagBasis {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    covectorBasis (diagBasis w hw) =
      diagBasis (fun i ↦ (w i)⁻¹) (fun i ↦ inv_pos.mpr (hw i)) := by
  refine DFunLike.ext _ _ fun i ↦ ?_
  refine InnerProductSpace.ext_inner_right_basis (diagBasis w hw) fun j ↦ ?_
  rw [inner_covectorBasis_right, diagBasis_apply, diagBasis_apply, real_inner_smul_left,
    real_inner_smul_right, ← Matrix.gram_apply, gram_stdBasis]
  by_cases hij : i = j
  · subst hij
    simp [inv_mul_cancel₀ (hw i).ne']
  · simp [hij]

/-- Exact covector norms $\lVert (\mathrm{diagBasis}\,w\,hw)_i^\vee \rVert = w_i^{-1}$. -/
theorem norm_covectorBasis_diagBasis {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (i : Fin n) :
    ‖covectorBasis (diagBasis w hw) i‖ = (w i)⁻¹ := by
  rw [covectorBasis_diagBasis, norm_diagBasis]

/-- Exact covector norm product `covectorNormProd (diagBasis w hw) = (∏ i, w i)⁻¹`. -/
theorem covectorNormProd_diagBasis {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    covectorNormProd (diagBasis w hw) = (∏ i, w i)⁻¹ := by
  rw [covectorNormProd_def, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ norm_covectorBasis_diagBasis w hw i

/-- Determinant $\det(\mathrm{diagLattice}\,w\,hw) = \prod_i w_i^2$. -/
theorem det_diagLattice {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    ZLattice.det (diagLattice w hw) = ∏ i, (w i) ^ 2 := by
  rw [diagLattice, det_span_eq_det_gram, det_gram_diagBasis]

/-- Covolume $\mathrm{covol}(\mathrm{diagLattice}\,w\,hw) = \prod_i w_i$. -/
theorem covolume_diagLattice {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    ZLattice.covolume (diagLattice w hw) = ∏ i, w i := by
  have hprod_pos : 0 ≤ ∏ i, w i := Finset.prod_nonneg fun i _ ↦ (hw i).le
  rw [diagLattice, covolume_span_eq_sqrt_det_gram, det_gram_diagBasis, Finset.prod_pow,
    Real.sqrt_sq hprod_pos]

/-- Dual lattice of `diagLattice w hw` as the reciprocal-weight diagonal lattice. -/
theorem dual_diagLattice {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    ZLattice.dual (diagLattice w hw) =
      diagLattice (fun i ↦ (w i)⁻¹) (fun i ↦ inv_pos.mpr (hw i)) := by
  rw [diagLattice, dual_span_eq_span_covectorBasis, covectorBasis_diagBasis, diagLattice]

end StandardAndDiagonalLattices

section HexagonalRootLattice

/-- Generating vectors $b_0 = (1, 0)$ and $b_1 = (1/2, \sqrt{3}/2)$ of the hexagonal root lattice
$A_2$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def hexagonalVec : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]]

private lemma gram_hexagonalVec_zero_zero : Matrix.gram ℝ hexagonalVec 0 0 = 1 := by
  rw [Matrix.gram_apply, hexagonalVec, PiLp.inner_apply, Fin.sum_univ_two]
  norm_num

private lemma gram_hexagonalVec_zero_one : Matrix.gram ℝ hexagonalVec 0 1 = 1 / 2 := by
  rw [Matrix.gram_apply, hexagonalVec, PiLp.inner_apply, Fin.sum_univ_two]
  norm_num

private lemma gram_hexagonalVec_one_zero : Matrix.gram ℝ hexagonalVec 1 0 = 1 / 2 := by
  rw [Matrix.gram_apply, hexagonalVec, PiLp.inner_apply, Fin.sum_univ_two]
  norm_num

private lemma gram_hexagonalVec_one_one : Matrix.gram ℝ hexagonalVec 1 1 = 1 := by
  rw [Matrix.gram_apply, hexagonalVec, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    RCLike.inner_apply, conj_trivial]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  linarith

private lemma det_gram_hexagonalVec : (Matrix.gram ℝ hexagonalVec).det = 3 / 4 := by
  rw [Matrix.det_fin_two, gram_hexagonalVec_zero_zero, gram_hexagonalVec_zero_one,
    gram_hexagonalVec_one_zero, gram_hexagonalVec_one_one]
  norm_num

/-- Linear independence over $\mathbb{R}$ of the hexagonal generating vectors $b_0 = (1, 0)$ and
$b_1 = (1/2, \sqrt{3}/2)$ in `EuclideanSpace ℝ (Fin 2)`. -/
theorem linearIndependent_hexagonalVec : LinearIndependent ℝ hexagonalVec := by
  refine Matrix.linearIndependent_of_det_gram_ne_zero ?_
  rw [det_gram_hexagonalVec]
  norm_num

/-- Producer 2: $\mathbb{R}$-basis `hexagonalBasis` of `EuclideanSpace ℝ (Fin 2)` generating the
hexagonal root lattice $A_2$ with $b_0 = (1, 0)$ and $b_1 = (1/2, \sqrt{3}/2)$. -/
noncomputable def hexagonalBasis : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  basisOfLinearIndependentOfCardEqFinrank linearIndependent_hexagonalVec (by simp)

/-- The hexagonal root $\mathbb{Z}$-lattice $A_2 \subseteq \mathbb{R}^2$ spanned by
`hexagonalBasis`. -/
noncomputable def hexagonalLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℤ (Set.range hexagonalBasis)

private lemma coe_hexagonalBasis :
    (hexagonalBasis : Fin 2 → EuclideanSpace ℝ (Fin 2)) = hexagonalVec :=
  coe_basisOfLinearIndependentOfCardEqFinrank linearIndependent_hexagonalVec _

/-- First vector $b_0 = (1, 0)$ of `hexagonalBasis`. -/
theorem hexagonalBasis_zero : hexagonalBasis 0 = WithLp.toLp 2 ![1, 0] := by
  rw [coe_hexagonalBasis, hexagonalVec, Matrix.cons_val_zero]

/-- Second vector $b_1 = (1/2, \sqrt{3}/2)$ of `hexagonalBasis`. -/
theorem hexagonalBasis_one : hexagonalBasis 1 = WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2] := by
  rw [coe_hexagonalBasis, hexagonalVec, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- $(0, 0)$ Gram entry $\langle b_0, b_0 \rangle = 1$ of `hexagonalBasis`. -/
theorem gram_hexagonalBasis_zero_zero : Matrix.gram ℝ hexagonalBasis 0 0 = 1 := by
  rw [coe_hexagonalBasis, gram_hexagonalVec_zero_zero]

/-- $(0, 1)$ Gram entry $\langle b_0, b_1 \rangle = 1/2$ of `hexagonalBasis`. -/
theorem gram_hexagonalBasis_zero_one : Matrix.gram ℝ hexagonalBasis 0 1 = 1 / 2 := by
  rw [coe_hexagonalBasis, gram_hexagonalVec_zero_one]

/-- $(1, 0)$ Gram entry $\langle b_1, b_0 \rangle = 1/2$ of `hexagonalBasis`. -/
theorem gram_hexagonalBasis_one_zero : Matrix.gram ℝ hexagonalBasis 1 0 = 1 / 2 := by
  rw [coe_hexagonalBasis, gram_hexagonalVec_one_zero]

/-- $(1, 1)$ Gram entry $\langle b_1, b_1 \rangle = 1$ of `hexagonalBasis`. -/
theorem gram_hexagonalBasis_one_one : Matrix.gram ℝ hexagonalBasis 1 1 = 1 := by
  rw [coe_hexagonalBasis, gram_hexagonalVec_one_one]

/-- Exact Gram determinant $\det G(\mathrm{hexagonalBasis}) = 3/4$. -/
theorem det_gram_hexagonalBasis : (Matrix.gram ℝ hexagonalBasis).det = 3 / 4 := by
  rw [coe_hexagonalBasis, det_gram_hexagonalVec]

/-- Exact lattice determinant $\det(A_2) = 3/4$ of `hexagonalLattice`. -/
theorem det_hexagonalLattice : ZLattice.det hexagonalLattice = 3 / 4 := by
  rw [hexagonalLattice, det_span_eq_det_gram, det_gram_hexagonalBasis]

private lemma sqrt_three_div_four : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- Exact covolume $\mathrm{covol}(A_2) = \sqrt{3}/2$ of `hexagonalLattice`. -/
theorem covolume_hexagonalLattice : ZLattice.covolume hexagonalLattice = Real.sqrt 3 / 2 := by
  rw [hexagonalLattice, covolume_span_eq_sqrt_det_gram, det_gram_hexagonalBasis,
    sqrt_three_div_four]

/-- Exact dual-lattice covolume $\mathrm{covol}(A_2^\vee) = 2/\sqrt{3}$. -/
theorem covolume_dual_hexagonalLattice :
    ZLattice.covolume (ZLattice.dual hexagonalLattice) = 2 / Real.sqrt 3 := by
  rw [hexagonalLattice, covolume_dual_eq_inv, ← hexagonalLattice, covolume_hexagonalLattice,
    inv_div]

/-- Unit norm $\lVert b_0 \rVert = 1$ of the first hexagonal root vector. -/
theorem norm_hexagonalBasis_zero : ‖hexagonalBasis 0‖ = 1 := by
  have hsq : ‖hexagonalBasis 0‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, ← Matrix.gram_apply, gram_hexagonalBasis_zero_zero]
  nlinarith [norm_nonneg (hexagonalBasis 0)]

/-- Unit norm $\lVert b_1 \rVert = 1$ of the second hexagonal root vector. -/
theorem norm_hexagonalBasis_one : ‖hexagonalBasis 1‖ = 1 := by
  have hsq : ‖hexagonalBasis 1‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, ← Matrix.gram_apply, gram_hexagonalBasis_one_one]
  nlinarith [norm_nonneg (hexagonalBasis 1)]

/-- Unit basis norm product `basisNormProd hexagonalBasis = 1`. -/
theorem basisNormProd_hexagonalBasis : basisNormProd hexagonalBasis = 1 := by
  rw [basisNormProd_def, Fin.prod_univ_two, norm_hexagonalBasis_zero, norm_hexagonalBasis_one,
    mul_one]

/-- Exact Hadamard orthogonality defect $\mathrm{defect}(\mathrm{hexagonalBasis}) = 2/\sqrt{3}$. -/
theorem orthogonalityDefect_hexagonalBasis :
    orthogonalityDefect hexagonalBasis = 2 / Real.sqrt 3 := by
  rw [orthogonalityDefect_def, basisNormProd_hexagonalBasis, det_gram_hexagonalBasis,
    sqrt_three_div_four, one_div_div]

/-- Strict Hadamard inequality `1 < orthogonalityDefect hexagonalBasis` for the $A_2$ basis. -/
theorem one_lt_orthogonalityDefect_hexagonalBasis :
    1 < orthogonalityDefect hexagonalBasis := by
  rw [orthogonalityDefect_hexagonalBasis, one_lt_div (Real.sqrt_pos.mpr (by norm_num))]
  have hlt : Real.sqrt 3 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at hlt

/-- Exact dual covector norm $\lVert b_0^\vee \rVert = 2/\sqrt{3}$ for `hexagonalBasis`. -/
theorem norm_covectorBasis_hexagonalBasis_zero :
    ‖covectorBasis hexagonalBasis 0‖ = 2 / Real.sqrt 3 := by
  rw [norm_covectorBasis_fin_two_zero, norm_hexagonalBasis_one, det_gram_hexagonalBasis,
    sqrt_three_div_four, one_div_div]

/-- Exact dual covector norm $\lVert b_1^\vee \rVert = 2/\sqrt{3}$ for `hexagonalBasis`. -/
theorem norm_covectorBasis_hexagonalBasis_one :
    ‖covectorBasis hexagonalBasis 1‖ = 2 / Real.sqrt 3 := by
  rw [norm_covectorBasis_fin_two_one, norm_hexagonalBasis_zero, det_gram_hexagonalBasis,
    sqrt_three_div_four, one_div_div]

/-- Exact covector norm product `covectorNormProd hexagonalBasis = 4 / 3`. -/
theorem covectorNormProd_hexagonalBasis : covectorNormProd hexagonalBasis = 4 / 3 := by
  rw [covectorNormProd_fin_two, basisNormProd_hexagonalBasis, det_gram_hexagonalBasis]
  norm_num

end HexagonalRootLattice

section NonIsometricProducers

/-- Anisotropic dyadic weight vector $w = (1, 2)$ in dimension $2$. -/
def dyadicWeights : Fin 2 → ℝ := ![1, 2]

/-- Positivity of every entry of `dyadicWeights`. -/
theorem dyadicWeights_pos (i : Fin 2) : 0 < dyadicWeights i := by
  fin_cases i
  · simp [dyadicWeights]
  · simp [dyadicWeights]

/-- Determinant $\det(\mathrm{diagLattice}\,(1, 2)) = 4$ of the dyadic rectangular lattice. -/
theorem det_dyadicDiagLattice :
    ZLattice.det (diagLattice dyadicWeights dyadicWeights_pos) = 4 := by
  rw [det_diagLattice, Fin.prod_univ_two, dyadicWeights]
  norm_num

/-- Metric non-isometry between `stdLattice 2` and `hexagonalLattice`. -/
theorem stdLattice_ne_comap_hexagonalLattice
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ZLattice.comap ℝ hexagonalLattice e.toLinearEquiv.toLinearMap ≠ stdLattice 2 := by
  intro heq
  have hdet := congrArg ZLattice.det heq
  rw [hexagonalLattice, ZLattice.det_comap, ← hexagonalLattice, det_hexagonalLattice,
    det_stdLattice] at hdet
  norm_num at hdet

/-- Metric non-isometry between `stdLattice 2` and `diagLattice dyadicWeights dyadicWeights_pos`. -/
theorem stdLattice_ne_comap_dyadicDiagLattice
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ZLattice.comap ℝ (diagLattice dyadicWeights dyadicWeights_pos)
      e.toLinearEquiv.toLinearMap ≠ stdLattice 2 := by
  intro heq
  have hdet := congrArg ZLattice.det heq
  rw [diagLattice, ZLattice.det_comap, ← diagLattice, det_dyadicDiagLattice,
    det_stdLattice] at hdet
  norm_num at hdet

/-- Metric non-isometry between `hexagonalLattice` and
`diagLattice dyadicWeights dyadicWeights_pos`. -/
theorem hexagonalLattice_ne_comap_dyadicDiagLattice
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ZLattice.comap ℝ (diagLattice dyadicWeights dyadicWeights_pos)
      e.toLinearEquiv.toLinearMap ≠ hexagonalLattice := by
  intro heq
  have hdet := congrArg ZLattice.det heq
  rw [diagLattice, ZLattice.det_comap, ← diagLattice, det_dyadicDiagLattice,
    det_hexagonalLattice] at hdet
  norm_num at hdet

/-- Unit-covolume hyperbolic diagonal weights $w = (2, 1/2)$ in dimension $2$. -/
noncomputable def unitHyperbolicWeights : Fin 2 → ℝ := ![2, 1 / 2]

/-- Positivity of every entry of `unitHyperbolicWeights`. -/
theorem unitHyperbolicWeights_pos (i : Fin 2) : 0 < unitHyperbolicWeights i := by
  fin_cases i
  · simp [unitHyperbolicWeights]
  · simp [unitHyperbolicWeights]

/-- Unit determinant of `diagLattice unitHyperbolicWeights unitHyperbolicWeights_pos`. -/
theorem det_unitHyperbolicDiagLattice :
    ZLattice.det (diagLattice unitHyperbolicWeights unitHyperbolicWeights_pos) = 1 := by
  rw [det_diagLattice, Fin.prod_univ_two, unitHyperbolicWeights]
  norm_num

/-- Non-integrality of the unit-determinant anisotropic lattice with weights $(2, 1/2)$. -/
theorem not_isIntegral_unitHyperbolicDiagLattice :
    ¬ ZLattice.IsIntegral (diagLattice unitHyperbolicWeights unitHyperbolicWeights_pos) := by
  intro hint
  let v : EuclideanSpace ℝ (Fin 2) := diagBasis unitHyperbolicWeights unitHyperbolicWeights_pos 1
  have hv_mem : v ∈ diagLattice unitHyperbolicWeights unitHyperbolicWeights_pos :=
    Submodule.subset_span (Set.mem_range_self 1)
  obtain ⟨m, hm⟩ := ZLattice.isIntegral_iff.mp hint v hv_mem v hv_mem
  have hv_sq : ⟪v, v⟫ = 1 / 4 := by
    rw [real_inner_self_eq_norm_sq, norm_diagBasis, unitHyperbolicWeights]
    norm_num
  rw [hv_sq] at hm
  have h4 : (4 : ℝ) * m = 1 := by linarith
  have h4z : (4 : ℤ) * m = 1 := by exact_mod_cast h4
  omega

/-- Metric non-isometry between `stdLattice 2` and the unit-covolume anisotropic lattice
`diagLattice unitHyperbolicWeights unitHyperbolicWeights_pos`. -/
theorem stdLattice_ne_comap_unitHyperbolicDiagLattice
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ZLattice.comap ℝ (diagLattice unitHyperbolicWeights unitHyperbolicWeights_pos)
      e.toLinearEquiv.toLinearMap ≠ stdLattice 2 := by
  intro heq
  have hint : ZLattice.IsIntegral (ZLattice.comap ℝ
      (diagLattice unitHyperbolicWeights unitHyperbolicWeights_pos)
      e.toLinearEquiv.toLinearMap) := by
    rw [heq]
    exact (isUnimodular_stdLattice 2).isIntegral
  rw [ZLattice.isIntegral_comap_iff] at hint
  exact not_isIntegral_unitHyperbolicDiagLattice hint

end NonIsometricProducers

section UnboundedShearSharpness

/-- Unimodular shear vector pair $b_0 = (1, 0)$, $b_1 = (t, 1)$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def shearVec (t : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![t, 1]]

private lemma det_gram_shearVec (t : ℝ) : (Matrix.gram ℝ (shearVec t)).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.gram_apply, shearVec, PiLp.inner_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply,
    conj_trivial]
  ring

/-- Linear independence over $\mathbb{R}$ of the shear pair $b_0 = (1, 0)$, $b_1 = (t, 1)$. -/
theorem linearIndependent_shearVec (t : ℝ) : LinearIndependent ℝ (shearVec t) := by
  refine Matrix.linearIndependent_of_det_gram_ne_zero ?_
  rw [det_gram_shearVec]
  exact one_ne_zero

/-- Unimodular shear basis `shearBasis t` of `EuclideanSpace ℝ (Fin 2)` with $b_0 = (1, 0)$ and
$b_1 = (t, 1)$. -/
noncomputable def shearBasis (t : ℝ) : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_shearVec t) (by simp)

/-- Full $\mathbb{Z}$-lattice spanned by `shearBasis t`. -/
noncomputable def shearLattice (t : ℝ) : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℤ (Set.range (shearBasis t))

private lemma coe_shearBasis (t : ℝ) :
    (shearBasis t : Fin 2 → EuclideanSpace ℝ (Fin 2)) = shearVec t :=
  coe_basisOfLinearIndependentOfCardEqFinrank (linearIndependent_shearVec t) _

/-- First vector $b_0 = (1, 0)$ of `shearBasis t`. -/
theorem shearBasis_zero (t : ℝ) : shearBasis t 0 = WithLp.toLp 2 ![1, 0] := by
  rw [coe_shearBasis, shearVec, Matrix.cons_val_zero]

/-- Second vector $b_1 = (t, 1)$ of `shearBasis t`. -/
theorem shearBasis_one (t : ℝ) : shearBasis t 1 = WithLp.toLp 2 ![t, 1] := by
  rw [coe_shearBasis, shearVec, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Constant unit Gram determinant `(Matrix.gram ℝ (shearBasis t)).det = 1` for all $t$. -/
theorem det_gram_shearBasis (t : ℝ) : (Matrix.gram ℝ (shearBasis t)).det = 1 := by
  rw [coe_shearBasis, det_gram_shearVec]

/-- Constant unit covolume `ZLattice.covolume (shearLattice t) = 1` for all $t \in \mathbb{R}$. -/
theorem covolume_shearLattice (t : ℝ) : ZLattice.covolume (shearLattice t) = 1 := by
  rw [shearLattice, covolume_span_eq_sqrt_det_gram, det_gram_shearBasis, Real.sqrt_one]

/-- Constant unit determinant `ZLattice.det (shearLattice t) = 1` for all $t \in \mathbb{R}$. -/
theorem det_shearLattice (t : ℝ) : ZLattice.det (shearLattice t) = 1 := by
  rw [shearLattice, det_span_eq_det_gram, det_gram_shearBasis]

/-- Unit norm $\lVert (\mathrm{shearBasis}\,t)_0 \rVert = 1$ of the first shear basis vector. -/
theorem norm_shearBasis_zero (t : ℝ) : ‖shearBasis t 0‖ = 1 := by
  have hsq : ‖shearBasis t 0‖ ^ 2 = 1 := by
    rw [shearBasis_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    norm_num
  nlinarith [norm_nonneg (shearBasis t 0)]

/-- Exact norm $\lVert (\mathrm{shearBasis}\,t)_1 \rVert = \sqrt{1 + t^2}$ of $b_1 = (t, 1)$. -/
theorem norm_shearBasis_one (t : ℝ) : ‖shearBasis t 1‖ = Real.sqrt (1 + t ^ 2) := by
  have hsq : ‖shearBasis t 1‖ ^ 2 = 1 + t ^ 2 := by
    rw [shearBasis_one, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Exact basis norm product `basisNormProd (shearBasis t) = Real.sqrt (1 + t ^ 2)`. -/
theorem basisNormProd_shearBasis (t : ℝ) :
    basisNormProd (shearBasis t) = Real.sqrt (1 + t ^ 2) := by
  rw [basisNormProd_def, Fin.prod_univ_two, norm_shearBasis_zero, norm_shearBasis_one, one_mul]

/-- Exact Hadamard defect `orthogonalityDefect (shearBasis t) = Real.sqrt (1 + t ^ 2)`. -/
theorem orthogonalityDefect_shearBasis (t : ℝ) :
    orthogonalityDefect (shearBasis t) = Real.sqrt (1 + t ^ 2) := by
  rw [orthogonalityDefect_def, basisNormProd_shearBasis, det_gram_shearBasis, Real.sqrt_one,
    div_one]

/-- Exact norm $\lVert (\mathrm{shearBasis}\,t)_0^\vee \rVert = \sqrt{1 + t^2}$ of the first dual
covector in the shear family. -/
theorem norm_covectorBasis_shearBasis_zero (t : ℝ) :
    ‖covectorBasis (shearBasis t) 0‖ = Real.sqrt (1 + t ^ 2) := by
  rw [norm_covectorBasis_fin_two_zero, norm_shearBasis_one, det_gram_shearBasis, Real.sqrt_one,
    div_one]

/-- Exact norm $\lVert (\mathrm{shearBasis}\,t)_1^\vee \rVert = 1$ of the second dual covector in
the shear family. -/
theorem norm_covectorBasis_shearBasis_one (t : ℝ) :
    ‖covectorBasis (shearBasis t) 1‖ = 1 := by
  rw [norm_covectorBasis_fin_two_one, norm_shearBasis_zero, det_gram_shearBasis, Real.sqrt_one,
    div_one]

/-- Exact covector norm product `covectorNormProd (shearBasis t) = Real.sqrt (1 + t ^ 2)`. -/
theorem covectorNormProd_shearBasis (t : ℝ) :
    covectorNormProd (shearBasis t) = Real.sqrt (1 + t ^ 2) := by
  rw [covectorNormProd_fin_two, basisNormProd_shearBasis, det_gram_shearBasis, div_one]

/-- Unbounded distortion sharpness at constant unit covolume: for every prescribed bound
$M \in \mathbb{R}$, there exists $t \in \mathbb{R}$ such that `shearBasis t` has Gram determinant
$1$ and unit lattice covolume $1$, yet both `orthogonalityDefect (shearBasis t)` and
`covectorNormProd (shearBasis t)` strictly exceed $M$. -/
theorem exists_shearBasis_orthogonalityDefect_gt (M : ℝ) :
    ∃ t : ℝ, (Matrix.gram ℝ (shearBasis t)).det = 1 ∧
      ZLattice.covolume (shearLattice t) = 1 ∧
      M < orthogonalityDefect (shearBasis t) ∧
      M < covectorNormProd (shearBasis t) := by
  let t : ℝ := max M 0 + 1
  have ht_pos : 0 < t := by linarith [le_max_right M 0]
  have hMt : M < t := by linarith [le_max_left M 0]
  have ht_lt_sqrt : t < Real.sqrt (1 + t ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq ht_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)
  have hM_lt : M < Real.sqrt (1 + t ^ 2) := lt_trans hMt ht_lt_sqrt
  refine ⟨t, det_gram_shearBasis t, covolume_shearLattice t, ?_, ?_⟩
  · rwa [orthogonalityDefect_shearBasis]
  · rwa [covectorNormProd_shearBasis]

end UnboundedShearSharpness

end AlgebraicGeometry.Arakelov.CovectorVolume
