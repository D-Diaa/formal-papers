module

public import PaperLib.Algebra.Star.Sesquilinear
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Sesquilinear Gram Matrices, Determinant Norm-Classes, Orthogonal Splitting, and Norm-Absorption

This module develops the foundational linear and arithmetic algebra of sesquilinear and Hermitian
forms over arbitrary commutative star rings `(R, star)`, without any hypothesis on `2` being
invertible or on the characteristic of `R`, following R. Jacobowitz (*Amer. J. Math.* **84**
(1962), 441–465, §§1–4) and G. Shimura (*Arithmetic of Quadratic Forms*, 2010, Ch. I):

1. **Gram matrices, Hermitian congruence, and `HermitianIsometric`**:
   for a sesquilinear form `B : M →ₗ⋆[R] M →ₗ[R] R` (conjugate-linear in the first argument and
   `R`-linear in the second) and a finite `R`-basis `b : Module.Basis ι R M`, we define
   `gramMatrix b B : Matrix ι ι R`, prove `B.IsSymm ↔ (gramMatrix b B)ᴴ = gramMatrix b B` and
   self-adjointness of `(gramMatrix b B).det`, establish the change-of-basis congruence law
   `gramMatrix b' B = Pᴴ * gramMatrix b B * P` for `P = b.toMatrix b'` together with
   `(gramMatrix b' B).det = StarAlgebra.starNorm P.det * (gramMatrix b B).det`, and develop the
   isometry equivalence relation `HermitianIsometric` and its compatibility with
   `LinearMap.orthSumSesq`.
2. **Determinant norm-class equivalence and unimodular bases**:
   we define `SameDetModStarNorm R d₁ d₂` (`∃ u : Rˣ, d₂ = StarAlgebra.starNorm (u : R) * d₁`) and
   `IsUnimodularBasis b B` (`B.IsSymm ∧ IsUnit (gramMatrix b B).det`), proving equivalence-relation
   laws, invariance of the determinant norm-class under `HermitianIsometric` across arbitrary
   finite `R`-bases (using invariant basis number for nontrivial commutative rings), basis and
   isometry invariance of unimodularity, ambient nondegeneracy, and orthogonal-sum unimodularity.
3. **Characteristic-free unimodular orthogonal complement splitting (Jacobowitz §3)**:
   given a submodule `N : Submodule R M` with a finite `R`-basis `bN` whose restricted Gram matrix
   `gramMatrix bN (B.domRestrict₁₂ N N)` has unit determinant, we construct the explicit `R`-linear
   orthogonal retraction `unimodularOrthogonalProj bN B : M →ₗ[R] N`, identify its kernel with
   `N.orthogonalBilin B`, deduce `IsCompl N (N.orthogonalBilin B)` and `N.IsNondegenerate B` in all
   characteristics (including characteristic `2` and dyadic rings), and establish the induced
   orthogonal direct sum isometry `(N × N⊥, orthSumSesq (B|_N) (B|_{N⊥})) ≃ (M, B)` whenever `B` is
   reflexive or Hermitian.
4. **Rank-one / diagonal forms and binary & `n`-ary unit norm-absorption**:
   we define `rankOneHermitian`, `diagHermitian`, and the explicit `det = 1` transition matrix
   `binaryNormAbsorbMatrix`, prove `gramMatrix (Pi.basisFun R (Fin n)) (diagHermitian d) =
   Matrix.diagonal d`, prove characteristic-free binary unit norm-absorption
   `HermitianIsometric (diagHermitian ![u₁, u₂]) (diagHermitian ![1, u₁ * u₂])` whenever
   `StarAlgebra.starNorm x + (u₁ * u₂) * StarAlgebra.starNorm y = u₁`, and deduce by induction on
   rank that under binary unit norm-representation every `diagHermitian u` of self-adjoint units is
   isometric to `diagHermitian (Fin.snoc (fun _ ↦ 1) (∏ i, u i))`.
5. **Gaussian integer and `ℤ[√2]` realizations and sharpness of unimodularity**:
   we construct explicit unimodular diagonal and non-diagonal Hermitian forms over `GaussianInt`
   and `Zsqrtd 2`, separate `⟨1, 1⟩` from `⟨1, -1⟩` over `GaussianInt` via determinant norm-classes,
   and prove that on `(GaussianInt², diagHermitian ![1, 1])` the nondegenerate rank-one free
   submodule `gaussianDiagLine` spanned by `![1, 1]` has restricted Gram determinant `2` (a
   non-unit in `GaussianInt`), satisfies `![1, 0] ∉ N ⊔ N⊥`, and fails `N ⊔ N⊥ = ⊤`.

## Main declarations

* `HermitianLattices.UnimodularGram.gramMatrix`,
  `HermitianLattices.UnimodularGram.HermitianIsometric`,
  `HermitianLattices.UnimodularGram.isSymm_iff_conjTranspose_gramMatrix_eq`,
  `HermitianLattices.UnimodularGram.isSelfAdjoint_det_gramMatrix`,
  `HermitianLattices.UnimodularGram.gramMatrix_toMatrix`,
  `HermitianLattices.UnimodularGram.det_gramMatrix_toMatrix`:
  Gram matrices, Hermitian symmetry, change-of-basis congruence, and sesquilinear isometry.
* `HermitianLattices.UnimodularGram.SameDetModStarNorm`,
  `HermitianLattices.UnimodularGram.IsUnimodularBasis`,
  `HermitianLattices.UnimodularGram.HermitianIsometric.sameDetModStarNorm_det`,
  `HermitianLattices.UnimodularGram.IsUnimodularBasis.of_basis`,
  `HermitianLattices.UnimodularGram.IsUnimodularBasis.of_hermitianIsometric`:
  determinant norm-classes modulo unit norms and basis-invariant unimodularity.
* `HermitianLattices.UnimodularGram.unimodularOrthogonalProj`,
  `HermitianLattices.UnimodularGram.isCompl_orthogonalBilin_of_isUnit_det`,
  `HermitianLattices.UnimodularGram.isCompl_orthogonalBilin_of_isUnimodular_restrict`,
  `HermitianLattices.UnimodularGram.hermitianIsometric_orthSum_orthogonalBilin`:
  characteristic-free unimodular orthogonal projection and `N ⊕ N⊥ = M` splitting.
* `HermitianLattices.UnimodularGram.rankOneHermitian`,
  `HermitianLattices.UnimodularGram.diagHermitian`,
  `HermitianLattices.UnimodularGram.binaryNormAbsorbMatrix`,
  `HermitianLattices.UnimodularGram.diag_two_isometric_one_mul`,
  `HermitianLattices.UnimodularGram.diagHermitian_isometric_ones_snoc_prod`:
  diagonal Hermitian forms and characteristic-free `2 × 2` and `n × n` unit norm-absorption.
* `HermitianLattices.UnimodularGram.gaussianOffDiagForm`,
  `HermitianLattices.UnimodularGram.gaussianDiagLine`,
  `HermitianLattices.UnimodularGram.gaussianDiagLineBasis`,
  `HermitianLattices.UnimodularGram.not_mem_sup_orthogonalBilin_gaussianDiagLine`,
  `HermitianLattices.UnimodularGram.not_isCompl_orthogonalBilin_gaussianDiagLine`:
  concrete `GaussianInt` and `Zsqrtd 2` witnesses and sharpness of unimodularity.
-/

@[expose] public section

open scoped Matrix

namespace HermitianLattices.UnimodularGram

/-! ### Gram Matrices, Hermitian Congruence, and Sesquilinear Isometry -/

section GramAndCongruence

variable {R M M₁ M₂ M₃ ι κ : Type*} [CommRing R] [StarRing R]
  [AddCommGroup M] [Module R M]
  [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup M₃] [Module R M₃]

/-- The *Gram matrix* `G_b(B)` of a sesquilinear form `B : M →ₗ⋆[R] M →ₗ[R] R` with respect to a
finite `R`-basis `b : Module.Basis ι R M`, with `(i, j)`-entry `B (b i) (b j)`. -/
noncomputable def gramMatrix [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) (B : M →ₗ⋆[R] M →ₗ[R] R) : Matrix ι ι R :=
  LinearMap.toMatrix₂ b b B

/-- Definitional unfolding of `gramMatrix` as `LinearMap.toMatrix₂ b b B`. -/
theorem gramMatrix_def [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) (B : M →ₗ⋆[R] M →ₗ[R] R) :
    gramMatrix b B = LinearMap.toMatrix₂ b b B :=
  rfl

/-- Entrywise evaluation of `gramMatrix`: `gramMatrix b B i j = B (b i) (b j)`. -/
@[simp]
theorem gramMatrix_apply [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) (B : M →ₗ⋆[R] M →ₗ[R] R) (i j : ι) :
    gramMatrix b B i j = B (b i) (b j) :=
  LinearMap.toMatrix₂_apply b b B i j

/-- Two sesquilinear forms `B₁` on `M₁` and `B₂` on `M₂` are *Hermitian isometric* if there exists
an `R`-linear equivalence `e : M₁ ≃ₗ[R] M₂` preserving all pairings: `B₂ (e x) (e y) = B₁ x y`. -/
def HermitianIsometric (B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R) (B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R) : Prop :=
  ∃ e : M₁ ≃ₗ[R] M₂, ∀ x y : M₁, B₂ (e x) (e y) = B₁ x y

/-- Explicit definitional equality for `HermitianIsometric`. -/
theorem hermitianIsometric_def (B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R) (B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R) :
    HermitianIsometric B₁ B₂ = ∃ e : M₁ ≃ₗ[R] M₂, ∀ x y : M₁, B₂ (e x) (e y) = B₁ x y :=
  rfl

/-- A sesquilinear form `B` is Hermitian (`B.IsSymm`) if and only if `star (B (b i) (b j)) =
B (b j) (b i)` on an `R`-basis `b`. -/
theorem isSymm_iff_basis (b : Module.Basis ι R M) {B : M →ₗ⋆[R] M →ₗ[R] R} :
    B.IsSymm ↔ ∀ i j : ι, star (B (b i) (b j)) = B (b j) (b i) where
  mp h i j := h.eq (b i) (b j)
  mpr h :=
    { eq := fun x y ↦ by
        obtain ⟨fx, tx, ix, -, hx⟩ := Submodule.mem_span_iff_exists_finset_subset.1
          (by simp : x ∈ Submodule.span R (Set.range b))
        obtain ⟨fy, ty, iy, -, hy⟩ := Submodule.mem_span_iff_exists_finset_subset.1
          (by simp : y ∈ Submodule.span R (Set.range b))
        rw [← hx, ← hy]
        simp only [map_sum, LinearMap.map_smulₛₗ, starRingEnd_apply, map_smul,
          LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
          Finset.mul_sum, star_mul, star_star]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₁ h₁ ↦ Finset.sum_congr rfl fun b₂ h₂ ↦ ?_
        obtain ⟨i, rfl⟩ := ix h₁
        obtain ⟨j, rfl⟩ := iy h₂
        rw [h i j]
        ring }

/-- With respect to a finite `R`-basis `b`, `B` is Hermitian (`B.IsSymm`) if and only if its Gram
matrix equals its conjugate transpose: `(gramMatrix b B)ᴴ = gramMatrix b B`. -/
theorem isSymm_iff_conjTranspose_gramMatrix_eq [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) {B : M →ₗ⋆[R] M →ₗ[R] R} :
    B.IsSymm ↔ (gramMatrix b B)ᴴ = gramMatrix b B := by
  rw [isSymm_iff_basis b, ← Matrix.ext_iff, forall_comm]
  simp [Matrix.conjTranspose_apply]

/-- Every diagonal value `B x x` of a Hermitian sesquilinear form is self-adjoint in `R`. -/
theorem isSelfAdjoint_diag_of_isSymm {B : M →ₗ⋆[R] M →ₗ[R] R} (hB : B.IsSymm) (x : M) :
    IsSelfAdjoint (B x x) :=
  hB.eq x x

/-- Whenever `B` is Hermitian (`B.IsSymm`), the Gram determinant `(gramMatrix b B).det` is
self-adjoint in `R`. -/
theorem isSelfAdjoint_det_gramMatrix [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) {B : M →ₗ⋆[R] M →ₗ[R] R} (hB : B.IsSymm) :
    IsSelfAdjoint (gramMatrix b B).det := by
  rw [isSelfAdjoint_iff, ← Matrix.det_conjTranspose,
    (isSymm_iff_conjTranspose_gramMatrix_eq b).mp hB]

/-- Hermitian congruence under change of basis: for finite `R`-bases `b : Module.Basis ι R M` and
`b' : Module.Basis κ R M` with transition matrix `P = b.toMatrix b'`, one has
`gramMatrix b' B = Pᴴ * gramMatrix b B * P`. -/
theorem gramMatrix_toMatrix [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : Module.Basis ι R M) (b' : Module.Basis κ R M) (B : M →ₗ⋆[R] M →ₗ[R] R) :
    gramMatrix b' B = (b.toMatrix b')ᴴ * gramMatrix b B * b.toMatrix b' := by
  ext r s
  simp only [gramMatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  conv_lhs => rw [← b.sum_toMatrix_smul_self b' r, ← b.sum_toMatrix_smul_self b' s]
  simp only [map_sum, LinearMap.map_smulₛₗ, starRingEnd_apply, map_smul,
    LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Determinant change-of-basis formula: for two `ι`-indexed finite `R`-bases `b` and `b'` of `M`,
`(gramMatrix b' B).det = StarAlgebra.starNorm (b.toMatrix b').det * (gramMatrix b B).det`. -/
theorem det_gramMatrix_toMatrix [Fintype ι] [DecidableEq ι]
    (b b' : Module.Basis ι R M) (B : M →ₗ⋆[R] M →ₗ[R] R) :
    (gramMatrix b' B).det = StarAlgebra.starNorm (b.toMatrix b').det * (gramMatrix b B).det := by
  rw [gramMatrix_toMatrix b b' B, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
    StarAlgebra.starNorm_apply]
  ring

/-- Pushing a basis `b` along an `R`-linear equivalence `e : M₁ ≃ₗ[R] M₂` that intertwines `B₁` and
`B₂` preserves the Gram matrix identically. -/
theorem gramMatrix_map [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M₁) {B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R} {B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R}
    (e : M₁ ≃ₗ[R] M₂) (he : ∀ x y : M₁, B₂ (e x) (e y) = B₁ x y) :
    gramMatrix (b.map e) B₂ = gramMatrix b B₁ := by
  ext i j
  simp only [gramMatrix_apply, Module.Basis.map_apply, he]

/-- Reindexing a finite `R`-basis `b` along `σ : ι ≃ κ` acts on `gramMatrix b B` by simultaneous
row and column permutation `submatrix σ.symm σ.symm`. -/
theorem gramMatrix_reindex [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : Module.Basis ι R M) (σ : ι ≃ κ) (B : M →ₗ⋆[R] M →ₗ[R] R) :
    gramMatrix (b.reindex σ) B = (gramMatrix b B).submatrix σ.symm σ.symm := by
  ext i j
  simp [gramMatrix_apply]

/-- Reindexing a finite `R`-basis `b` along a bijection `σ : ι ≃ κ` leaves `(gramMatrix b B).det`
unchanged. -/
@[scoped simp]
theorem det_gramMatrix_reindex [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : Module.Basis ι R M) (σ : ι ≃ κ) (B : M →ₗ⋆[R] M →ₗ[R] R) :
    (gramMatrix (b.reindex σ) B).det = (gramMatrix b B).det := by
  rw [gramMatrix_reindex, Matrix.det_submatrix_equiv_self]

/-- On the product basis `b₁.prod b₂` of `M₁ × M₂`, the Gram matrix of `LinearMap.orthSumSesq B₁ B₂`
is the block-diagonal matrix `Matrix.fromBlocks (gramMatrix b₁ B₁) 0 0 (gramMatrix b₂ B₂)`. -/
theorem gramMatrix_orthSumSesq [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b₁ : Module.Basis ι R M₁) (b₂ : Module.Basis κ R M₂)
    (B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R) (B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R) :
    gramMatrix (b₁.prod b₂) (LinearMap.orthSumSesq B₁ B₂) =
      Matrix.fromBlocks (gramMatrix b₁ B₁) 0 0 (gramMatrix b₂ B₂) := by
  ext i j
  cases i with
  | inl i₁ =>
    cases j with
    | inl j₁ => simp [gramMatrix_apply, Module.Basis.prod_apply]
    | inr j₂ => simp [gramMatrix_apply, Module.Basis.prod_apply]
  | inr i₂ =>
    cases j with
    | inl j₁ => simp [gramMatrix_apply, Module.Basis.prod_apply]
    | inr j₂ => simp [gramMatrix_apply, Module.Basis.prod_apply]

/-- Block-diagonal multiplicativity of Gram determinants on orthogonal direct sums. -/
@[scoped simp]
theorem det_gramMatrix_orthSumSesq [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b₁ : Module.Basis ι R M₁) (b₂ : Module.Basis κ R M₂)
    (B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R) (B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R) :
    (gramMatrix (b₁.prod b₂) (LinearMap.orthSumSesq B₁ B₂)).det =
      (gramMatrix b₁ B₁).det * (gramMatrix b₂ B₂).det := by
  rw [gramMatrix_orthSumSesq, Matrix.det_fromBlocks_zero₂₁]

/-- Reflexivity of `HermitianIsometric`. -/
theorem HermitianIsometric.refl (B : M →ₗ⋆[R] M →ₗ[R] R) : HermitianIsometric B B :=
  ⟨LinearEquiv.refl R M, fun _ _ ↦ rfl⟩

/-- Symmetry of `HermitianIsometric`. -/
theorem HermitianIsometric.symm {B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R} {B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R}
    (h : HermitianIsometric B₁ B₂) : HermitianIsometric B₂ B₁ := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun x y ↦ ?_⟩
  simpa using (he (e.symm x) (e.symm y)).symm

/-- Transitivity of `HermitianIsometric`. -/
theorem HermitianIsometric.trans {B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R} {B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R}
    {B₃ : M₃ →ₗ⋆[R] M₃ →ₗ[R] R}
    (h₁₂ : HermitianIsometric B₁ B₂) (h₂₃ : HermitianIsometric B₂ B₃) :
    HermitianIsometric B₁ B₃ := by
  obtain ⟨e₁, he₁⟩ := h₁₂
  obtain ⟨e₂, he₂⟩ := h₂₃
  exact ⟨e₁.trans e₂, fun x y ↦ (he₂ (e₁ x) (e₁ y)).trans (he₁ x y)⟩

/-- `HermitianIsometric` preserves the Hermitian symmetry property `LinearMap.IsSymm`. -/
theorem HermitianIsometric.isSymm_iff {B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R} {B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R}
    (h : HermitianIsometric B₁ B₂) : B₁.IsSymm ↔ B₂.IsSymm := by
  refine ⟨fun h₁ ↦ ⟨fun x y ↦ ?_⟩, fun h₂ ↦ ⟨fun x y ↦ ?_⟩⟩
  · obtain ⟨e, he⟩ := h.symm
    rw [← he x y, ← he y x]
    exact h₁.eq (e x) (e y)
  · obtain ⟨e, he⟩ := h
    rw [← he x y, ← he y x]
    exact h₂.eq (e x) (e y)

/-- Congruence of `HermitianIsometric` with respect to `LinearMap.orthSumSesq`. -/
theorem HermitianIsometric.orthSumSesq {N₁ N₂ : Type*}
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    {B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R} {B₁' : N₁ →ₗ⋆[R] N₁ →ₗ[R] R}
    {B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R} {B₂' : N₂ →ₗ⋆[R] N₂ →ₗ[R] R}
    (h₁ : HermitianIsometric B₁ B₁') (h₂ : HermitianIsometric B₂ B₂') :
    HermitianIsometric (LinearMap.orthSumSesq B₁ B₂) (LinearMap.orthSumSesq B₁' B₂') := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  refine ⟨e₁.prodCongr e₂, fun x y ↦ ?_⟩
  simp only [LinearMap.orthSumSesq_apply, LinearEquiv.prodCongr_apply, he₁ x.1 y.1, he₂ x.2 y.2]

/-- Every unitary automorphism `g ∈ B.unitaryIsometrySubgroup` witnesses
`HermitianIsometric B B`. -/
theorem HermitianIsometric.of_unitaryIsometry {B : M →ₗ⋆[R] M →ₗ[R] R} {g : M ≃ₗ[R] M}
    (hg : g ∈ B.unitaryIsometrySubgroup) : HermitianIsometric B B :=
  ⟨g, hg⟩

end GramAndCongruence

/-! ### Determinant Norm-Classes and Unimodular Bases -/

section DetNormAndUnimodular

/-- Two elements `d₁, d₂ : R` lie in the *same determinant norm-class* (`SameDetModStarNorm`) if
`d₂ = StarAlgebra.starNorm (u : R) * d₁` for some unit `u : Rˣ`. -/
def SameDetModStarNorm (R : Type*) [CommRing R] [StarRing R] (d₁ d₂ : R) : Prop :=
  ∃ u : Rˣ, d₂ = StarAlgebra.starNorm (u : R) * d₁

/-- Explicit definitional equality for `SameDetModStarNorm`. -/
theorem sameDetModStarNorm_def (R : Type*) [CommRing R] [StarRing R] (d₁ d₂ : R) :
    SameDetModStarNorm R d₁ d₂ = ∃ u : Rˣ, d₂ = StarAlgebra.starNorm (u : R) * d₁ :=
  rfl

/-- Reflexivity of `SameDetModStarNorm`. -/
theorem SameDetModStarNorm.refl {R : Type*} [CommRing R] [StarRing R] (d : R) :
    SameDetModStarNorm R d d :=
  ⟨1, by simp⟩

/-- Symmetry of `SameDetModStarNorm`. -/
theorem SameDetModStarNorm.symm {R : Type*} [CommRing R] [StarRing R] {d₁ d₂ : R}
    (h : SameDetModStarNorm R d₁ d₂) : SameDetModStarNorm R d₂ d₁ := by
  obtain ⟨u, rfl⟩ := h
  refine ⟨u⁻¹, ?_⟩
  rw [← mul_assoc, ← map_mul, Units.coe_mul_symm, map_one, one_mul]
where
  Units.coe_mul_symm (v : Rˣ) : (↑v⁻¹ : R) * (v : R) = 1 := v.inv_mul

/-- Transitivity of `SameDetModStarNorm`. -/
theorem SameDetModStarNorm.trans {R : Type*} [CommRing R] [StarRing R] {d₁ d₂ d₃ : R}
    (h₁₂ : SameDetModStarNorm R d₁ d₂) (h₂₃ : SameDetModStarNorm R d₂ d₃) :
    SameDetModStarNorm R d₁ d₃ := by
  obtain ⟨u₁, rfl⟩ := h₁₂
  obtain ⟨u₂, rfl⟩ := h₂₃
  refine ⟨u₂ * u₁, ?_⟩
  rw [Units.val_mul, map_mul, mul_assoc]

/-- Elements in the same determinant norm-class are simultaneously units or non-units. -/
theorem SameDetModStarNorm.isUnit_iff {R : Type*} [CommRing R] [StarRing R] {d₁ d₂ : R}
    (h : SameDetModStarNorm R d₁ d₂) : IsUnit d₁ ↔ IsUnit d₂ := by
  refine ⟨fun hd₁ ↦ ?_, fun hd₂ ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := h
    rw [StarAlgebra.starNorm_apply]
    exact (u.isUnit.mul u.isUnit.star).mul hd₁
  · obtain ⟨u, hu⟩ := h.symm
    rw [hu, StarAlgebra.starNorm_apply]
    exact (u.isUnit.mul u.isUnit.star).mul hd₂

/-- Elements in the same determinant norm-class are simultaneously self-adjoint. -/
theorem SameDetModStarNorm.isSelfAdjoint_iff {R : Type*} [CommRing R] [StarRing R] {d₁ d₂ : R}
    (h : SameDetModStarNorm R d₁ d₂) : IsSelfAdjoint d₁ ↔ IsSelfAdjoint d₂ := by
  refine ⟨fun hd₁ ↦ ?_, fun hd₂ ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := h
    change star (StarAlgebra.starNorm (u : R) * d₁) = StarAlgebra.starNorm (u : R) * d₁
    rw [star_mul, (StarAlgebra.isSelfAdjoint_starNorm (u : R)).star_eq, hd₁.star_eq, mul_comm]
  · obtain ⟨u, hu⟩ := h.symm
    rw [hu]
    change star (StarAlgebra.starNorm (u : R) * d₂) = StarAlgebra.starNorm (u : R) * d₂
    rw [star_mul, (StarAlgebra.isSelfAdjoint_starNorm (u : R)).star_eq, hd₂.star_eq, mul_comm]

section ModuleInvariants

variable {R M M₁ M₂ ι κ : Type*} [CommRing R] [StarRing R]
  [AddCommGroup M] [Module R M]
  [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂]

/-- For any two `ι`-indexed finite `R`-bases `b` and `b'` of `M`, the Gram determinants of `B` lie
in the same determinant norm-class. -/
theorem sameDetModStarNorm_det_gramMatrix [Fintype ι] [DecidableEq ι]
    (b b' : Module.Basis ι R M) (B : M →ₗ⋆[R] M →ₗ[R] R) :
    SameDetModStarNorm R (gramMatrix b B).det (gramMatrix b' B).det := by
  have hmul : (b.toMatrix b').det * (b'.toMatrix b).det = 1 := by
    rw [← Matrix.det_mul, b.toMatrix_mul_toMatrix_flip b', Matrix.det_one]
  have hu : IsUnit (b.toMatrix b').det := IsUnit.of_mul_eq_one _ hmul
  exact ⟨hu.unit, det_gramMatrix_toMatrix b b' B⟩

/-- **Invariance of the determinant norm-class**: if `B₁` and `B₂` are `HermitianIsometric`, then
for *arbitrary* finite `R`-bases `b₁ : Module.Basis ι R M₁` and `b₂ : Module.Basis κ R M₂`, their
Gram determinants satisfy `SameDetModStarNorm R (gramMatrix b₁ B₁).det (gramMatrix b₂ B₂).det`. -/
theorem HermitianIsometric.sameDetModStarNorm_det
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R} {B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R}
    (h : HermitianIsometric B₁ B₂)
    (b₁ : Module.Basis ι R M₁) (b₂ : Module.Basis κ R M₂) :
    SameDetModStarNorm R (gramMatrix b₁ B₁).det (gramMatrix b₂ B₂).det := by
  by_cases hR : Nontrivial R
  · obtain ⟨e, he⟩ := h
    have hcard : Fintype.card ι = Fintype.card κ :=
      @card_eq_of_linearEquiv R _ (@invariantBasisNumber_of_nontrivial_of_commRing R _ hR)
        ι κ _ _ (b₁.equivFun.symm.trans (e.trans b₂.equivFun))
    let σ : ι ≃ κ := Fintype.equivOfCardEq hcard
    let b₁' : Module.Basis κ R M₂ := (b₁.map e).reindex σ
    have hdet₁ : (gramMatrix b₁' B₂).det = (gramMatrix b₁ B₁).det := by
      rw [det_gramMatrix_reindex (b₁.map e) σ B₂, gramMatrix_map b₁ e he]
    rw [← hdet₁]
    exact sameDetModStarNorm_det_gramMatrix b₁' b₂ B₂
  · rw [not_nontrivial_iff_subsingleton] at hR
    have heq : (gramMatrix b₂ B₂).det = (gramMatrix b₁ B₁).det := Subsingleton.elim _ _
    rw [heq]
    exact SameDetModStarNorm.refl _

/-- A sesquilinear form `B : M →ₗ⋆[R] M →ₗ[R] R` is *unimodular with respect to a finite `R`-basis
`b`* if `B` is Hermitian (`B.IsSymm`) and `(gramMatrix b B).det` is a unit in `R`. -/
def IsUnimodularBasis [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) (B : M →ₗ⋆[R] M →ₗ[R] R) : Prop :=
  B.IsSymm ∧ IsUnit (gramMatrix b B).det

/-- Explicit definitional equality for `IsUnimodularBasis`. -/
theorem isUnimodularBasis_def [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) (B : M →ₗ⋆[R] M →ₗ[R] R) :
    IsUnimodularBasis b B = (B.IsSymm ∧ IsUnit (gramMatrix b B).det) :=
  rfl

/-- Characterization of `IsUnimodularBasis` by `B.IsSymm ∧ IsUnit (gramMatrix b B).det`. -/
@[simp]
theorem isUnimodularBasis_iff [Fintype ι] [DecidableEq ι]
    {b : Module.Basis ι R M} {B : M →ₗ⋆[R] M →ₗ[R] R} :
    IsUnimodularBasis b B ↔ B.IsSymm ∧ IsUnit (gramMatrix b B).det :=
  Iff.rfl

/-- Unimodularity of `(M, B)` is independent of the choice of finite `R`-basis. -/
theorem IsUnimodularBasis.of_basis [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {b : Module.Basis ι R M} {B : M →ₗ⋆[R] M →ₗ[R] R}
    (h : IsUnimodularBasis b B) (b' : Module.Basis κ R M) :
    IsUnimodularBasis b' B :=
  ⟨h.1, ((HermitianIsometric.refl B).sameDetModStarNorm_det b b').isUnit_iff.mp h.2⟩

/-- Unimodularity is invariant under `HermitianIsometric` across arbitrary finite `R`-bases. -/
theorem IsUnimodularBasis.of_hermitianIsometric
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R} {B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R}
    {b₁ : Module.Basis ι R M₁} (b₂ : Module.Basis κ R M₂)
    (hiso : HermitianIsometric B₁ B₂) (h₁ : IsUnimodularBasis b₁ B₁) :
    IsUnimodularBasis b₂ B₂ :=
  ⟨(hiso.isSymm_iff).mp h₁.1, (hiso.sameDetModStarNorm_det b₁ b₂).isUnit_iff.mp h₁.2⟩

/-- Every unimodular Hermitian module `(M, B)` has trivial ambient orthogonal radical
(`(⊤ : Submodule R M).IsNondegenerate B`). -/
theorem IsUnimodularBasis.isNondegenerate_top [Fintype ι] [DecidableEq ι]
    {b : Module.Basis ι R M} {B : M →ₗ⋆[R] M →ₗ[R] R} (h : IsUnimodularBasis b B) :
    (⊤ : Submodule R M).IsNondegenerate B := by
  rw [Submodule.isNondegenerate_iff, Submodule.orthogonalRadical_def, top_inf_eq, eq_bot_iff]
  intro y hy
  rw [Submodule.mem_bot]
  have hzero : gramMatrix b B *ᵥ b.repr y = 0 := by
    ext i
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, gramMatrix_apply]
    have hbi : B (b i) y = 0 := hy (b i) trivial
    rw [← b.sum_repr y] at hbi
    simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using hbi
  have hrepr : (b.repr y : ι → R) = 0 := by
    calc (b.repr y : ι → R)
        = (1 : Matrix ι ι R) *ᵥ b.repr y := (Matrix.one_mulVec _).symm
      _ = ((gramMatrix b B)⁻¹ * gramMatrix b B) *ᵥ b.repr y := by
          rw [Matrix.nonsing_inv_mul _ h.2]
      _ = (gramMatrix b B)⁻¹ *ᵥ (gramMatrix b B *ᵥ b.repr y) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hzero, Matrix.mulVec_zero]
  exact (LinearEquiv.map_eq_zero_iff b.repr).mp (Finsupp.ext fun i ↦ congrFun hrepr i)

/-- The orthogonal direct sum of two unimodular Hermitian modules is unimodular. -/
theorem IsUnimodularBasis.orthSumSesq [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {b₁ : Module.Basis ι R M₁} {b₂ : Module.Basis κ R M₂}
    {B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R} {B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R}
    (h₁ : IsUnimodularBasis b₁ B₁) (h₂ : IsUnimodularBasis b₂ B₂) :
    IsUnimodularBasis (b₁.prod b₂) (LinearMap.orthSumSesq B₁ B₂) := by
  refine ⟨h₁.1.orthSumSesq h₂.1, ?_⟩
  rw [det_gramMatrix_orthSumSesq]
  exact h₁.2.mul h₂.2

/-- `LinearMap.orthSumSesq B₁ B₂` is unimodular on `b₁.prod b₂` if and only if both `B₁` and `B₂`
are unimodular on `b₁` and `b₂`. -/
theorem isUnimodularBasis_orthSumSesq_iff [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {b₁ : Module.Basis ι R M₁} {b₂ : Module.Basis κ R M₂}
    {B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R} {B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R} :
    IsUnimodularBasis (b₁.prod b₂) (LinearMap.orthSumSesq B₁ B₂) ↔
      IsUnimodularBasis b₁ B₁ ∧ IsUnimodularBasis b₂ B₂ := by
  rw [isUnimodularBasis_iff, isUnimodularBasis_iff, isUnimodularBasis_iff,
    LinearMap.isSymm_orthSumSesq_iff, det_gramMatrix_orthSumSesq, IsUnit.mul_iff]
  tauto

end ModuleInvariants

end DetNormAndUnimodular

/-! ### Characteristic-Free Unimodular Orthogonal Splitting (Jacobowitz §3) -/

section UnimodularSplitting

variable {R M ι : Type*} [CommRing R] [StarRing R] [AddCommGroup M] [Module R M]
  [Fintype ι] [DecidableEq ι]

/-- The explicit `R`-linear orthogonal projection `M →ₗ[R] N` onto a submodule `N : Submodule R M`
equipped with a finite `R`-basis `bN : Module.Basis ι R N` whose restricted Gram matrix has unit
determinant `hdet`. -/
noncomputable def unimodularOrthogonalProj {N : Submodule R M}
    (bN : Module.Basis ι R N) (B : M →ₗ⋆[R] M →ₗ[R] R)
    (hdet : IsUnit (gramMatrix bN (B.domRestrict₁₂ N N)).det) : M →ₗ[R] N :=
  bN.equivFun.symm.toLinearMap.comp
    ((Matrix.mulVecLin ((gramMatrix bN (B.domRestrict₁₂ N N)).nonsingInvUnit hdet).inv).comp
      (LinearMap.pi fun i ↦ B (bN i : M)))

/-- Explicit definitional formula for `unimodularOrthogonalProj`. -/
theorem unimodularOrthogonalProj_def {N : Submodule R M}
    (bN : Module.Basis ι R N) (B : M →ₗ⋆[R] M →ₗ[R] R)
    (hdet : IsUnit (gramMatrix bN (B.domRestrict₁₂ N N)).det) :
    unimodularOrthogonalProj bN B hdet =
      bN.equivFun.symm.toLinearMap.comp
        ((Matrix.mulVecLin ((gramMatrix bN (B.domRestrict₁₂ N N)).nonsingInvUnit hdet).inv).comp
          (LinearMap.pi fun i ↦ B (bN i : M))) :=
  rfl

/-- `unimodularOrthogonalProj bN B hdet` acts as the identity on every `x : N`. -/
theorem unimodularOrthogonalProj_apply_mem {N : Submodule R M}
    (bN : Module.Basis ι R N) (B : M →ₗ⋆[R] M →ₗ[R] R)
    (hdet : IsUnit (gramMatrix bN (B.domRestrict₁₂ N N)).det) (x : N) :
    unimodularOrthogonalProj bN B hdet (x : M) = x := by
  let G : Matrix ι ι R := gramMatrix bN (B.domRestrict₁₂ N N)
  have hv : (fun i : ι ↦ B (bN i : M) (x : M)) = G *ᵥ bN.equivFun x := by
    ext i
    simp only [Matrix.mulVec, dotProduct, G, gramMatrix_apply, LinearMap.domRestrict₁₂_apply,
      Module.Basis.equivFun_apply]
    conv_lhs => rw [← bN.sum_repr x]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul, smul_eq_mul,
      mul_comm]
  have hinv_mul : (G.nonsingInvUnit hdet).inv * G = 1 := (G.nonsingInvUnit hdet).inv_val
  change bN.equivFun.symm ((G.nonsingInvUnit hdet).inv *ᵥ (fun i : ι ↦ B (bN i : M) (x : M))) = x
  rw [hv, Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec, LinearEquiv.symm_apply_apply]

/-- The kernel of `unimodularOrthogonalProj bN B hdet` is the orthogonal complement
`N.orthogonalBilin B`. -/
theorem ker_unimodularOrthogonalProj {N : Submodule R M}
    (bN : Module.Basis ι R N) (B : M →ₗ⋆[R] M →ₗ[R] R)
    (hdet : IsUnit (gramMatrix bN (B.domRestrict₁₂ N N)).det) :
    LinearMap.ker (unimodularOrthogonalProj bN B hdet) = N.orthogonalBilin B := by
  let G : Matrix ι ι R := gramMatrix bN (B.domRestrict₁₂ N N)
  have hmul_inv : G * (G.nonsingInvUnit hdet).inv = 1 := (G.nonsingInvUnit hdet).val_inv
  ext m
  simp only [LinearMap.mem_ker, Submodule.mem_orthogonalBilin, unimodularOrthogonalProj_def,
    LinearMap.comp_apply, LinearEquiv.coe_coe, EmbeddingLike.map_eq_zero_iff,
    Matrix.mulVecLin_apply]
  change (G.nonsingInvUnit hdet).inv *ᵥ (fun i : ι ↦ B (bN i : M) m) = 0 ↔ ∀ x ∈ N, B x m = 0
  refine ⟨fun hm x hx ↦ ?_, fun hm ↦ ?_⟩
  · have hv : (fun i : ι ↦ B (bN i : M) m) = 0 := by
      calc (fun i : ι ↦ B (bN i : M) m)
          = (1 : Matrix ι ι R) *ᵥ (fun i : ι ↦ B (bN i : M) m) := (Matrix.one_mulVec _).symm
        _ = (G * (G.nonsingInvUnit hdet).inv) *ᵥ (fun i : ι ↦ B (bN i : M) m) := by
            rw [hmul_inv]
        _ = G *ᵥ ((G.nonsingInvUnit hdet).inv *ᵥ (fun i : ι ↦ B (bN i : M) m)) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hm, Matrix.mulVec_zero]
    have hx_sum : (⟨x, hx⟩ : N) = ∑ i : ι, bN.repr ⟨x, hx⟩ i • bN i := (bN.sum_repr ⟨x, hx⟩).symm
    have hcoe : x = ∑ i : ι, bN.repr ⟨x, hx⟩ i • (bN i : M) := by
      have hsub := congrArg (N.subtype : N →ₗ[R] M) hx_sum
      simpa only [Submodule.coe_subtype, map_sum, map_smul] using hsub
    rw [hcoe]
    simp only [map_sum, LinearMap.map_smulₛₗ, starRingEnd_apply, LinearMap.coe_sum,
      Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul, congrFun hv, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero]
  · have hv : (fun i : ι ↦ B (bN i : M) m) = 0 := funext fun i ↦ hm (bN i : M) (bN i).2
    rw [hv, Matrix.mulVec_zero]

/-- For every `m : M`, subtracting `unimodularOrthogonalProj bN B hdet m` produces a vector in
`N.orthogonalBilin B`. -/
theorem sub_unimodularOrthogonalProj_mem_orthogonalBilin {N : Submodule R M}
    (bN : Module.Basis ι R N) (B : M →ₗ⋆[R] M →ₗ[R] R)
    (hdet : IsUnit (gramMatrix bN (B.domRestrict₁₂ N N)).det) (m : M) :
    m - (unimodularOrthogonalProj bN B hdet m : M) ∈ N.orthogonalBilin B := by
  rw [← ker_unimodularOrthogonalProj bN B hdet, LinearMap.mem_ker, map_sub,
    unimodularOrthogonalProj_apply_mem bN B hdet, sub_self]

/-- **Characteristic-free orthogonal complement splitting** (Jacobowitz 1962, §3): if `N ≤ M` has a
finite `R`-basis `bN` whose restricted Gram matrix has unit determinant, then `IsCompl N
(N.orthogonalBilin B)` holds over any commutative star ring `R` (including characteristic `2`). -/
theorem isCompl_orthogonalBilin_of_isUnit_det {N : Submodule R M}
    (bN : Module.Basis ι R N) (B : M →ₗ⋆[R] M →ₗ[R] R)
    (hdet : IsUnit (gramMatrix bN (B.domRestrict₁₂ N N)).det) :
    IsCompl N (N.orthogonalBilin B) := by
  rw [← ker_unimodularOrthogonalProj bN B hdet]
  exact LinearMap.isCompl_of_proj (unimodularOrthogonalProj_apply_mem bN B hdet)

/-- Any submodule `N ≤ M` admitting a finite `R`-basis `bN` with unit restricted Gram determinant is
nondegenerate (`N.IsNondegenerate B`). -/
theorem isNondegenerate_of_isUnit_det {N : Submodule R M}
    (bN : Module.Basis ι R N) (B : M →ₗ⋆[R] M →ₗ[R] R)
    (hdet : IsUnit (gramMatrix bN (B.domRestrict₁₂ N N)).det) :
    N.IsNondegenerate B :=
  (isCompl_orthogonalBilin_of_isUnit_det bN B hdet).inf_eq_bot

/-- Unimodular restriction form of Jacobowitz's characteristic-free orthogonal complement splitting:
`IsUnimodularBasis bN (B.domRestrict₁₂ N N)` implies `IsCompl N (N.orthogonalBilin B)`. -/
theorem isCompl_orthogonalBilin_of_isUnimodular_restrict {N : Submodule R M}
    (bN : Module.Basis ι R N) (B : M →ₗ⋆[R] M →ₗ[R] R)
    (hunim : IsUnimodularBasis bN (B.domRestrict₁₂ N N)) :
    IsCompl N (N.orthogonalBilin B) :=
  isCompl_orthogonalBilin_of_isUnit_det bN B hunim.2

/-- When `B` is reflexive (in particular, when `B.IsSymm`) and `N ≤ M` has a finite `R`-basis `bN`
with unit restricted Gram determinant, `(N × N.orthogonalBilin B, orthSumSesq (B|_N) (B|_{N⊥}))` is
`HermitianIsometric` to `(M, B)` via `(n, y) ↦ (n : M) + (y : M)`. -/
theorem hermitianIsometric_orthSum_orthogonalBilin {N : Submodule R M}
    (bN : Module.Basis ι R N) {B : M →ₗ⋆[R] M →ₗ[R] R} (hB : B.IsRefl)
    (hdet : IsUnit (gramMatrix bN (B.domRestrict₁₂ N N)).det) :
    HermitianIsometric
      (LinearMap.orthSumSesq (B.domRestrict₁₂ N N)
        (B.domRestrict₁₂ (N.orthogonalBilin B) (N.orthogonalBilin B)))
      B := by
  have hCompl : IsCompl N (N.orthogonalBilin B) :=
    isCompl_orthogonalBilin_of_isUnit_det bN B hdet
  refine ⟨Submodule.prodEquivOfIsCompl N (N.orthogonalBilin B) hCompl, fun x y ↦ ?_⟩
  simp only [Submodule.coe_prodEquivOfIsCompl', LinearMap.orthSumSesq_apply,
    LinearMap.domRestrict₁₂_apply, map_add, LinearMap.add_apply]
  have h₁ : B (x.1 : M) (y.2 : M) = 0 := y.2.2 x.1 x.1.2
  have h₂ : B (x.2 : M) (y.1 : M) = 0 := hB (y.1 : M) (x.2 : M) (x.2.2 y.1 y.1.2)
  rw [h₁, h₂, add_zero, zero_add]

end UnimodularSplitting

/-! ### Diagonal Forms and Characteristic-Free Binary & `n`-ary Unit Norm-Absorption -/

section DiagonalAndNormAbsorption

variable {R : Type*} [CommRing R] [StarRing R]

/-- The *rank-one sesquilinear form* `⟨a⟩` on `R`, sending `(x, y)` to `star x * a * y`. -/
def rankOneHermitian (a : R) : R →ₗ⋆[R] R →ₗ[R] R :=
  LinearMap.mk₂'ₛₗ (starRingEnd R) (RingHom.id R)
    (fun x y ↦ star x * a * y)
    (fun x₁ x₂ y ↦ by
      simp only [star_add]
      ring)
    (fun c x y ↦ by
      simp only [smul_eq_mul, star_mul, starRingEnd_apply]
      ring)
    (fun x y₁ y₂ ↦ by ring)
    (fun c x y ↦ by
      simp only [smul_eq_mul, RingHom.id_apply]
      ring)

/-- Explicit pointwise definition of `rankOneHermitian`. -/
theorem rankOneHermitian_def (a x y : R) :
    rankOneHermitian a x y = star x * a * y :=
  rfl

/-- Evaluation of `rankOneHermitian`: `rankOneHermitian a x y = star x * a * y`. -/
@[simp]
theorem rankOneHermitian_apply (a x y : R) :
    rankOneHermitian a x y = star x * a * y :=
  rfl

/-- `rankOneHermitian a` is Hermitian (`IsSymm`) if and only if `a` is self-adjoint. -/
@[scoped simp]
theorem isSymm_rankOneHermitian_iff {a : R} :
    (rankOneHermitian a).IsSymm ↔ IsSelfAdjoint a := by
  refine ⟨fun h ↦ ?_, fun ha ↦ ⟨fun x y ↦ ?_⟩⟩
  · have h1 := h.eq 1 1
    simpa [isSelfAdjoint_iff, starRingEnd_apply] using h1
  · simp only [rankOneHermitian_apply, starRingEnd_apply, star_mul, star_star, ha.star_eq]
    ring

/-- On the canonical singleton basis of `R` indexed by `PUnit`, the `(default, default)` Gram entry
of `rankOneHermitian a` is `a`. -/
theorem gramMatrix_singleton_rankOneHermitian (a : R) :
    gramMatrix (Module.Basis.singleton PUnit R) (rankOneHermitian a) default default = a := by
  simp [gramMatrix_apply, Module.Basis.singleton_apply]

/-- Whenever `a` is a self-adjoint unit in `R`, `rankOneHermitian a` is unimodular on
`Module.Basis.singleton PUnit R`. -/
theorem isUnimodularBasis_rankOneHermitian {a : R} (ha_sa : IsSelfAdjoint a) (ha_u : IsUnit a) :
    IsUnimodularBasis (Module.Basis.singleton PUnit R) (rankOneHermitian a) := by
  refine ⟨isSymm_rankOneHermitian_iff.mpr ha_sa, ?_⟩
  rw [Matrix.det_unique, gramMatrix_singleton_rankOneHermitian]
  exact ha_u

/-- The *diagonal sesquilinear form* `⟨d₀, …, d_{n-1}⟩` on `Fin n → R`, sending `(x, y)` to
`∑ i, star (x i) * d i * y i`. -/
def diagHermitian {n : ℕ} (d : Fin n → R) : (Fin n → R) →ₗ⋆[R] (Fin n → R) →ₗ[R] R :=
  LinearMap.mk₂'ₛₗ (starRingEnd R) (RingHom.id R)
    (fun x y ↦ ∑ i : Fin n, star (x i) * d i * y i)
    (fun x₁ x₂ y ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.add_apply, star_add]
      ring)
    (fun c x y ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, star_mul, starRingEnd_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring)
    (fun x y₁ y₂ ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.add_apply]
      ring)
    (fun c x y ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring)

/-- Explicit pointwise formula for `diagHermitian`. -/
theorem diagHermitian_def {n : ℕ} (d : Fin n → R) (x y : Fin n → R) :
    diagHermitian d x y = ∑ i : Fin n, star (x i) * d i * y i :=
  rfl

/-- Evaluation formula for `diagHermitian`: `diagHermitian d x y = ∑ i, star (x i) * d i * y i`. -/
@[simp]
theorem diagHermitian_apply {n : ℕ} (d : Fin n → R) (x y : Fin n → R) :
    diagHermitian d x y = ∑ i : Fin n, star (x i) * d i * y i :=
  rfl

/-- With respect to the standard basis `Pi.basisFun R (Fin n)`, the Gram matrix of
`diagHermitian d` is `Matrix.diagonal d`. -/
@[simp]
theorem gramMatrix_diagHermitian {n : ℕ} (d : Fin n → R) :
    gramMatrix (Pi.basisFun R (Fin n)) (diagHermitian d) = Matrix.diagonal d := by
  ext i j
  simp only [gramMatrix_apply, Pi.basisFun_apply, diagHermitian_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  · intro k _ hki
    simp [Pi.single_eq_of_ne hki]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- The Gram determinant of `diagHermitian d` in the standard basis equals `∏ i, d i`. -/
theorem det_gramMatrix_diagHermitian {n : ℕ} (d : Fin n → R) :
    (gramMatrix (Pi.basisFun R (Fin n)) (diagHermitian d)).det = ∏ i : Fin n, d i := by
  rw [gramMatrix_diagHermitian, Matrix.det_diagonal]

/-- `diagHermitian d` is Hermitian if and only if every entry `d i` is self-adjoint. -/
@[scoped simp]
theorem isSymm_diagHermitian_iff {n : ℕ} {d : Fin n → R} :
    (diagHermitian d).IsSymm ↔ ∀ i : Fin n, IsSelfAdjoint (d i) := by
  rw [isSymm_iff_conjTranspose_gramMatrix_eq (Pi.basisFun R (Fin n)), gramMatrix_diagHermitian,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_eq_diagonal_iff]
  simp [isSelfAdjoint_iff]

/-- Constructor form of `isSymm_diagHermitian_iff`. -/
theorem isSymm_diagHermitian {n : ℕ} {d : Fin n → R} (hd : ∀ i : Fin n, IsSelfAdjoint (d i)) :
    (diagHermitian d).IsSymm :=
  isSymm_diagHermitian_iff.mpr hd

/-- If every entry `d i` is a self-adjoint unit, `diagHermitian d` is unimodular on the standard
basis `Pi.basisFun R (Fin n)`. -/
theorem isUnimodularBasis_diagHermitian {n : ℕ} {d : Fin n → R}
    (hsa : ∀ i : Fin n, IsSelfAdjoint (d i)) (hu : ∀ i : Fin n, IsUnit (d i)) :
    IsUnimodularBasis (Pi.basisFun R (Fin n)) (diagHermitian d) := by
  refine ⟨isSymm_diagHermitian hsa, ?_⟩
  rw [det_gramMatrix_diagHermitian]
  exact Finset.prod_induction _ _ (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun i _ ↦ hu i

/-- Appending a coordinate via `Fin.snoc d a` identifies `diagHermitian (Fin.snoc d a)` with the
orthogonal direct sum `LinearMap.orthSumSesq (diagHermitian d) (rankOneHermitian a)`. -/
theorem diagHermitian_snoc_isometric_orthSum {n : ℕ} (d : Fin n → R) (a : R) :
    HermitianIsometric (diagHermitian (Fin.snoc d a))
      (LinearMap.orthSumSesq (diagHermitian d) (rankOneHermitian a)) := by
  let e : (Fin (n + 1) → R) ≃ₗ[R] (Fin n → R) × R :=
    { toFun := fun v ↦ (Fin.init v, v (Fin.last n))
      map_add' := fun u v ↦ Prod.ext (funext fun i ↦ rfl) rfl
      map_smul' := fun c v ↦ Prod.ext (funext fun i ↦ rfl) rfl
      invFun := fun p ↦ Fin.snoc p.1 p.2
      left_inv := fun v ↦ Fin.snoc_init_self v
      right_inv := fun p ↦ Prod.ext (funext fun i ↦ by simp [Fin.init, Fin.snoc_castSucc])
        (by simp [Fin.snoc_last]) }
  refine ⟨e, fun x y ↦ ?_⟩
  simp only [LinearMap.orthSumSesq_apply, diagHermitian_apply, rankOneHermitian_apply, e,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fin.sum_univ_castSucc]
  simp [Fin.init, Fin.snoc_castSucc, Fin.snoc_last]

/-- Congruence of `diagHermitian (Fin.snoc · a)` in the prefix tuple `d`. -/
theorem HermitianIsometric.diagHermitian_snoc_left {n : ℕ} {d₁ d₂ : Fin n → R} (a : R)
    (hd : HermitianIsometric (diagHermitian d₁) (diagHermitian d₂)) :
    HermitianIsometric (diagHermitian (Fin.snoc d₁ a)) (diagHermitian (Fin.snoc d₂ a)) :=
  (diagHermitian_snoc_isometric_orthSum d₁ a).trans
    ((hd.orthSumSesq (HermitianIsometric.refl (rankOneHermitian a))).trans
      (diagHermitian_snoc_isometric_orthSum d₂ a).symm)

/-- Congruence of `diagHermitian (Fin.snoc (Fin.snoc d a) b)` in the trailing pair `(a, b)`. -/
theorem HermitianIsometric.diagHermitian_snoc_two_right {n : ℕ} (d : Fin n → R)
    {a₁ b₁ a₂ b₂ : R}
    (hc : HermitianIsometric (diagHermitian ![a₁, b₁]) (diagHermitian ![a₂, b₂])) :
    HermitianIsometric (diagHermitian (Fin.snoc (Fin.snoc d a₁) b₁))
      (diagHermitian (Fin.snoc (Fin.snoc d a₂) b₂)) := by
  let splitTwo (a b : R) :
      HermitianIsometric (diagHermitian (Fin.snoc (Fin.snoc d a) b))
        (LinearMap.orthSumSesq (diagHermitian d) (diagHermitian ![a, b])) := by
    let e : (Fin (n + 2) → R) ≃ₗ[R] (Fin n → R) × (Fin 2 → R) :=
      { toFun := fun v ↦ (fun i ↦ v i.castSucc.castSucc,
          ![v (Fin.last n).castSucc, v (Fin.last (n + 1))])
        map_add' := fun u v ↦ by
          refine Prod.ext (funext fun _ ↦ rfl) (funext fun j ↦ ?_)
          fin_cases j
          · rfl
          · rfl
        map_smul' := fun r v ↦ by
          refine Prod.ext (funext fun _ ↦ rfl) (funext fun j ↦ ?_)
          fin_cases j
          · rfl
          · rfl
        invFun := fun p ↦ Fin.snoc (Fin.snoc p.1 (p.2 0)) (p.2 1)
        left_inv := fun v ↦ by
          dsimp only
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          have h₁ : Fin.snoc (fun i : Fin n ↦ v i.castSucc.castSucc) (v (Fin.last n).castSucc) =
              Fin.init v :=
            Fin.snoc_init_self (Fin.init v)
          rw [h₁]
          exact Fin.snoc_init_self v
        right_inv := fun p ↦ by
          refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
          · simp [Fin.snoc_castSucc]
          · fin_cases j
            · simp [Fin.snoc_castSucc, Fin.snoc_last]
            · simp [Fin.snoc_last] }
    refine ⟨e, fun x y ↦ ?_⟩
    simp only [LinearMap.orthSumSesq_apply, diagHermitian_apply, e, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last, add_assoc]
  exact (splitTwo a₁ b₁).trans (((HermitianIsometric.refl (diagHermitian d)).orthSumSesq hc).trans
    (splitTwo a₂ b₂).symm)

/-- The explicit `2 × 2` *binary norm-absorption matrix*
`Matrix.of ![![x, -u₂ * star y], ![y, star x * v₁]]` associated with an inverse `v₁` of `u₁` and
scalars `u₂, x, y : R`. -/
def binaryNormAbsorbMatrix (v₁ u₂ x y : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![x, -u₂ * star y], ![y, star x * v₁]]

/-- Explicit definitional formula for `binaryNormAbsorbMatrix`. -/
theorem binaryNormAbsorbMatrix_def (v₁ u₂ x y : R) :
    binaryNormAbsorbMatrix v₁ u₂ x y = Matrix.of ![![x, -u₂ * star y], ![y, star x * v₁]] :=
  rfl

/-- Whenever `u₁ * v₁ = 1` and `StarAlgebra.starNorm x + (u₁ * u₂) * StarAlgebra.starNorm y = u₁`,
the matrix `binaryNormAbsorbMatrix v₁ u₂ x y` has determinant `1`. -/
theorem det_binaryNormAbsorbMatrix {u₁ v₁ u₂ x y : R} (huv : u₁ * v₁ = 1)
    (hrep : StarAlgebra.starNorm x + (u₁ * u₂) * StarAlgebra.starNorm y = u₁) :
    (binaryNormAbsorbMatrix v₁ u₂ x y).det = 1 := by
  rw [binaryNormAbsorbMatrix_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [StarAlgebra.starNorm_apply, StarAlgebra.starNorm_apply] at hrep
  trans (x * star x + u₁ * u₂ * (y * star y)) * v₁ + u₂ * (y * star y) * (1 - u₁ * v₁)
  · ring
  · rw [hrep, huv]
    ring

/-- Hermitian congruence identity for `binaryNormAbsorbMatrix`: when `u₁ * v₁ = 1`, `u₁` and `u₂`
are self-adjoint, and `StarAlgebra.starNorm x + (u₁ * u₂) * StarAlgebra.starNorm y = u₁`, one has
`Aᴴ * Matrix.diagonal ![1, u₁ * u₂] * A = Matrix.diagonal ![u₁, u₂]`. -/
theorem conjTranspose_mul_diag_binaryNormAbsorbMatrix {u₁ v₁ u₂ x y : R}
    (huv : u₁ * v₁ = 1) (hsa₁ : IsSelfAdjoint u₁) (hsa₂ : IsSelfAdjoint u₂)
    (hrep : StarAlgebra.starNorm x + (u₁ * u₂) * StarAlgebra.starNorm y = u₁) :
    (binaryNormAbsorbMatrix v₁ u₂ x y)ᴴ * Matrix.diagonal ![1, u₁ * u₂] *
        binaryNormAbsorbMatrix v₁ u₂ x y =
      Matrix.diagonal ![u₁, u₂] := by
  have hv₁_sa : star v₁ = v₁ := by
    have hstar : u₁ * star v₁ = 1 := by
      have h := congrArg star huv
      rwa [star_mul, hsa₁.star_eq, star_one, mul_comm] at h
    calc star v₁ = (u₁ * v₁) * star v₁ := by rw [huv, one_mul]
      _ = v₁ * (u₁ * star v₁) := by ring
      _ = v₁ := by rw [hstar, mul_one]
  rw [StarAlgebra.starNorm_apply, StarAlgebra.starNorm_apply] at hrep
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i
  · fin_cases j
    · simp only [binaryNormAbsorbMatrix_def, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, Fin.zero_eta,
        zero_ne_one, one_ne_zero, ↓reduceIte]
      trans x * star x + u₁ * u₂ * (y * star y)
      · ring
      · exact hrep
    · simp only [binaryNormAbsorbMatrix_def, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        zero_ne_one, one_ne_zero, ↓reduceIte]
      trans (-1 + u₁ * v₁) * (u₂ * star x * star y)
      · ring
      · rw [huv]
        ring
  · fin_cases j
    · simp only [binaryNormAbsorbMatrix_def, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        zero_ne_one, one_ne_zero, ↓reduceIte, star_mul, star_neg, star_star, hsa₂.star_eq, hv₁_sa]
      trans (-1 + u₁ * v₁) * (u₂ * x * y)
      · ring
      · rw [huv]
        ring
    · simp only [binaryNormAbsorbMatrix_def, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, Fin.mk_one,
        zero_ne_one, one_ne_zero, ↓reduceIte, star_mul, star_neg, star_star, hsa₂.star_eq, hv₁_sa]
      trans u₂ * ((x * star x + u₁ * u₂ * (y * star y)) * v₁ +
          u₂ * (y * star y) * (1 - u₁ * v₁) + x * star x * v₁ * (u₁ * v₁ - 1))
      · ring
      · rw [hrep, huv]
        ring

/-- **Characteristic-free `2 × 2` unitary norm-absorption**: for self-adjoint `u₁, u₂ : R` with
`IsUnit u₁`, if `∃ x y : R, StarAlgebra.starNorm x + (u₁ * u₂) * StarAlgebra.starNorm y = u₁`, then
`diagHermitian ![u₁, u₂]` is `HermitianIsometric` to `diagHermitian ![1, u₁ * u₂]`. -/
theorem diag_two_isometric_one_mul {u₁ u₂ : R} (hu₁ : IsUnit u₁)
    (hsa₁ : IsSelfAdjoint u₁) (hsa₂ : IsSelfAdjoint u₂)
    (hrep : ∃ x y : R, StarAlgebra.starNorm x + (u₁ * u₂) * StarAlgebra.starNorm y = u₁) :
    HermitianIsometric (diagHermitian ![u₁, u₂]) (diagHermitian ![1, u₁ * u₂]) := by
  obtain ⟨x, y, hxy⟩ := hrep
  let v₁ : R := ↑hu₁.unit⁻¹
  have huv : u₁ * v₁ = 1 := hu₁.unit.mul_inv
  let A : Matrix (Fin 2) (Fin 2) R := binaryNormAbsorbMatrix v₁ u₂ x y
  have hdetA : IsUnit A.det := by
    rw [det_binaryNormAbsorbMatrix huv hxy]
    exact isUnit_one
  let e : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R) :=
    LinearEquiv.ofLinearMap (Matrix.mulVecLin A) (Matrix.mulVecLin A⁻¹)
      (LinearMap.ext fun z ↦ by
        simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdetA])
      (LinearMap.ext fun z ↦ by
        simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdetA])
  have hcong : Aᴴ * Matrix.diagonal ![1, u₁ * u₂] * A = Matrix.diagonal ![u₁, u₂] :=
    conjTranspose_mul_diag_binaryNormAbsorbMatrix huv hsa₁ hsa₂ hxy
  refine ⟨e, fun v w ↦ ?_⟩
  have hquad (d : Fin 2 → R) (p q : Fin 2 → R) :
      diagHermitian d p q = (star p) ⬝ᵥ (Matrix.diagonal d *ᵥ q) := by
    simp only [diagHermitian_apply, Fin.sum_univ_two, dotProduct, Matrix.mulVec_diagonal,
      Pi.star_apply]
    ring
  rw [hquad, hquad]
  have he (z : Fin 2 → R) : e z = A *ᵥ z := rfl
  rw [he v, he w, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec (star v) Aᴴ,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcong]

/-- In any commutative star ring `R`, a finite product of self-adjoint elements is self-adjoint. -/
theorem isSelfAdjoint_prod {ι : Type*} (s : Finset ι) {f : ι → R}
    (hf : ∀ i ∈ s, IsSelfAdjoint (f i)) : IsSelfAdjoint (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsSelfAdjoint.one R
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, isSelfAdjoint_iff, star_mul,
      (hf a (Finset.mem_insert_self a s)).star_eq,
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).star_eq]
    exact mul_comm _ _

/-- **Iterated `n`-ary diagonal unit norm-absorption**: if every pair of self-adjoint units in `R`
satisfies binary unit representation, then for every `m : ℕ` and every tuple
`u : Fin (m + 1) → R` of self-adjoint units, `diagHermitian u` is `HermitianIsometric` to
`diagHermitian (Fin.snoc (fun _ ↦ 1) (∏ i, u i))`. -/
theorem diagHermitian_isometric_ones_snoc_prod
    (hrep : ∀ a b : R, IsUnit a → IsUnit b → IsSelfAdjoint a → IsSelfAdjoint b →
      ∃ x y : R, StarAlgebra.starNorm x + (a * b) * StarAlgebra.starNorm y = a)
    {m : ℕ} (u : Fin (m + 1) → R)
    (hu : ∀ i : Fin (m + 1), IsUnit (u i))
    (hsa : ∀ i : Fin (m + 1), IsSelfAdjoint (u i)) :
    HermitianIsometric (diagHermitian u)
      (diagHermitian (Fin.snoc (fun _ : Fin m ↦ (1 : R)) (∏ i : Fin (m + 1), u i))) := by
  induction m with
  | zero =>
    have heq : u = Fin.snoc (fun _ : Fin 0 ↦ (1 : R)) (∏ i : Fin 1, u i) := by
      ext i
      fin_cases i
      simp [Fin.snoc]
    exact congrArg diagHermitian heq ▸ HermitianIsometric.refl (diagHermitian u)
  | succ m ih =>
    let uInit : Fin (m + 1) → R := Fin.init u
    let b : R := u (Fin.last (m + 1))
    let P : R := ∏ i : Fin (m + 1), uInit i
    have hu_eq : u = Fin.snoc uInit b := (Fin.snoc_init_self u).symm
    have ih_step : HermitianIsometric (diagHermitian uInit)
        (diagHermitian (Fin.snoc (fun _ : Fin m ↦ (1 : R)) P)) :=
      ih uInit (fun i ↦ hu i.castSucc) (fun i ↦ hsa i.castSucc)
    have step1 : HermitianIsometric (diagHermitian u)
        (diagHermitian (Fin.snoc (Fin.snoc (fun _ : Fin m ↦ (1 : R)) P) b)) :=
      congrArg diagHermitian hu_eq ▸ ih_step.diagHermitian_snoc_left b
    have hP_unit : IsUnit P :=
      Finset.prod_induction _ _ (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
        fun (i : Fin (m + 1)) _ ↦ hu i.castSucc
    have hP_sa : IsSelfAdjoint P :=
      isSelfAdjoint_prod Finset.univ fun i _ ↦ hsa i.castSucc
    have hb_unit : IsUnit b := hu (Fin.last (m + 1))
    have hb_sa : IsSelfAdjoint b := hsa (Fin.last (m + 1))
    have hbin : HermitianIsometric (diagHermitian ![P, b]) (diagHermitian ![1, P * b]) :=
      diag_two_isometric_one_mul hP_unit hP_sa hb_sa (hrep P b hP_unit hb_unit hP_sa hb_sa)
    have step2 : HermitianIsometric
        (diagHermitian (Fin.snoc (Fin.snoc (fun _ : Fin m ↦ (1 : R)) P) b))
        (diagHermitian (Fin.snoc (Fin.snoc (fun _ : Fin m ↦ (1 : R)) 1) (P * b))) :=
      HermitianIsometric.diagHermitian_snoc_two_right (fun _ : Fin m ↦ (1 : R)) hbin
    have htail : (Fin.snoc (Fin.snoc (fun _ : Fin m ↦ (1 : R)) 1) (P * b) : Fin (m + 2) → R) =
        Fin.snoc (fun _ : Fin (m + 1) ↦ (1 : R)) (∏ i : Fin (m + 2), u i) := by
      have hones : (Fin.snoc (fun _ : Fin m ↦ (1 : R)) (1 : R) : Fin (m + 1) → R) =
          fun _ : Fin (m + 1) ↦ (1 : R) := by
        ext j
        cases j using Fin.lastCases with
        | last => simp [Fin.snoc_last]
        | cast j => simp [Fin.snoc_castSucc]
      have hprod : P * b = ∏ i : Fin (m + 2), u i :=
        (Fin.prod_univ_castSucc u).symm
      rw [hones, hprod]
    exact congrArg diagHermitian htail ▸ step1.trans step2

end DiagonalAndNormAbsorption

/-! ### Concrete `GaussianInt` & `Zsqrtd 2` Witnesses and Sharpness of Unimodularity -/

section GaussianSharpness

/-- The explicit non-diagonal unimodular Hermitian `2 × 2` matrix
`Matrix.of ![![1, i], ![-i, 2]]` over `GaussianInt`. -/
def gaussianOffDiagMatrix : Matrix (Fin 2) (Fin 2) GaussianInt :=
  Matrix.of ![![1, ⟨0, 1⟩], ![⟨0, -1⟩, 2]]

/-- `gaussianOffDiagMatrix` equals its conjugate transpose. -/
@[scoped simp]
theorem conjTranspose_gaussianOffDiagMatrix :
    gaussianOffDiagMatrixᴴ = gaussianOffDiagMatrix := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i
  · fin_cases j
    · decide
    · decide
  · fin_cases j
    · decide
    · decide

/-- The determinant of `gaussianOffDiagMatrix` equals `1`. -/
@[scoped simp]
theorem det_gaussianOffDiagMatrix : Matrix.det gaussianOffDiagMatrix = 1 := by
  rw [gaussianOffDiagMatrix, Matrix.det_fin_two]
  decide

/-- The non-diagonal unimodular sesquilinear form on `Fin 2 → GaussianInt` with standard Gram
matrix `gaussianOffDiagMatrix`. -/
noncomputable def gaussianOffDiagForm :
    (Fin 2 → GaussianInt) →ₗ⋆[GaussianInt] (Fin 2 → GaussianInt) →ₗ[GaussianInt] GaussianInt :=
  Matrix.toLinearMapₛₗ₂ (starRingEnd GaussianInt)
    (Pi.basisFun GaussianInt (Fin 2)) (Pi.basisFun GaussianInt (Fin 2)) gaussianOffDiagMatrix

/-- The standard Gram matrix of `gaussianOffDiagForm` is `gaussianOffDiagMatrix`. -/
@[simp]
theorem gramMatrix_gaussianOffDiagForm :
    gramMatrix (Pi.basisFun GaussianInt (Fin 2)) gaussianOffDiagForm = gaussianOffDiagMatrix :=
  LinearMap.toMatrix₂_toLinearMapₛₗ₂ _ _ _

/-- `gaussianOffDiagForm` is Hermitian (`IsSymm`). -/
theorem isSymm_gaussianOffDiagForm : gaussianOffDiagForm.IsSymm := by
  rw [isSymm_iff_conjTranspose_gramMatrix_eq (Pi.basisFun GaussianInt (Fin 2)),
    gramMatrix_gaussianOffDiagForm, conjTranspose_gaussianOffDiagMatrix]

/-- `gaussianOffDiagForm` is unimodular on `Pi.basisFun GaussianInt (Fin 2)` (with determinant
`1`). -/
theorem isUnimodularBasis_gaussianOffDiagForm :
    IsUnimodularBasis (Pi.basisFun GaussianInt (Fin 2)) gaussianOffDiagForm := by
  refine ⟨isSymm_gaussianOffDiagForm, ?_⟩
  rw [gramMatrix_gaussianOffDiagForm, det_gaussianOffDiagMatrix]
  exact isUnit_one

/-- `diagHermitian ![(1 : GaussianInt), 1]` is unimodular on `Pi.basisFun GaussianInt (Fin 2)`. -/
theorem isUnimodularBasis_gaussianDiagOne :
    IsUnimodularBasis (Pi.basisFun GaussianInt (Fin 2))
      (diagHermitian ![(1 : GaussianInt), 1]) := by
  refine isUnimodularBasis_diagHermitian (fun i ↦ ?_) (fun i ↦ ?_)
  · fin_cases i
    · exact IsSelfAdjoint.one GaussianInt
    · exact IsSelfAdjoint.one GaussianInt
  · fin_cases i
    · exact isUnit_one
    · exact isUnit_one

/-- `gaussianOffDiagForm` is `HermitianIsometric` to `diagHermitian ![(1 : GaussianInt), 1]` via
the upper-triangular shear `Matrix.of ![![1, i], ![0, 1]]`. -/
theorem hermitianIsometric_gaussianOffDiagForm_diagOne :
    HermitianIsometric gaussianOffDiagForm (diagHermitian ![(1 : GaussianInt), 1]) := by
  let Q : Matrix (Fin 2) (Fin 2) GaussianInt := Matrix.of ![![1, ⟨0, 1⟩], ![0, 1]]
  let P : Matrix (Fin 2) (Fin 2) GaussianInt := Matrix.of ![![1, ⟨0, -1⟩], ![0, 1]]
  have hQP : Q * P = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i
    · fin_cases j
      · decide
      · decide
    · fin_cases j
      · decide
      · decide
  have hPQ : P * Q = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i
    · fin_cases j
      · decide
      · decide
    · fin_cases j
      · decide
      · decide
  let e : (Fin 2 → GaussianInt) ≃ₗ[GaussianInt] (Fin 2 → GaussianInt) :=
    LinearEquiv.ofLinearMap (Matrix.mulVecLin Q) (Matrix.mulVecLin P)
      (LinearMap.ext fun z ↦ by simp [Matrix.mulVec_mulVec, hQP])
      (LinearMap.ext fun z ↦ by simp [Matrix.mulVec_mulVec, hPQ])
  refine ⟨e, fun v w ↦ ?_⟩
  have he (z : Fin 2 → GaussianInt) : e z = Q *ᵥ z := rfl
  rw [he v, he w]
  have hform (a b : Fin 2 → GaussianInt) :
      gaussianOffDiagForm a b = star (a 0) * b 0 + star (a 0) * (⟨0, 1⟩ : GaussianInt) * b 1 +
        star (a 1) * (⟨0, -1⟩ : GaussianInt) * b 0 + star (a 1) * 2 * b 1 := by
    simp only [gaussianOffDiagForm, Matrix.toLinearMapₛₗ₂_apply, Fin.sum_univ_two,
      Pi.basisFun_repr, starRingEnd_apply, smul_eq_mul, gaussianOffDiagMatrix,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hform, diagHermitian_apply, Fin.sum_univ_two]
  simp only [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, zero_add]
  ext
  · simp
    ring
  · simp
    ring

/-- Binary norm-absorption over `GaussianInt`: `diagHermitian ![(-1 : GaussianInt), 1]` is
`HermitianIsometric` to `diagHermitian ![(1 : GaussianInt), -1]` via `x = 0`, `y = i`. -/
theorem hermitianIsometric_gaussian_diag_neg_one_one :
    HermitianIsometric (diagHermitian ![(-1 : GaussianInt), 1])
      (diagHermitian ![(1 : GaussianInt), -1]) := by
  have h := diag_two_isometric_one_mul (u₁ := (-1 : GaussianInt)) (u₂ := (1 : GaussianInt))
    isUnit_one.neg (IsSelfAdjoint.one GaussianInt).neg (IsSelfAdjoint.one GaussianInt)
    ⟨0, ⟨0, 1⟩, by decide⟩
  simpa using h

/-- Over `GaussianInt`, `1` and `-1` do *not* lie in the same determinant norm-class because every
unit in `GaussianInt` has involutive norm `1`. -/
theorem not_sameDetModStarNorm_gaussian_one_neg_one :
    ¬ SameDetModStarNorm GaussianInt 1 (-1) := by
  rintro ⟨u, hu⟩
  have hnorm_one : Zsqrtd.norm (u : GaussianInt) = 1 :=
    (Zsqrtd.norm_eq_one_iff' (by decide) (u : GaussianInt)).mpr u.isUnit
  have hstar_one : StarAlgebra.starNorm (u : GaussianInt) = 1 := by
    rw [StarAlgebra.starNorm_apply, ← Zsqrtd.norm_eq_mul_conj, hnorm_one, Int.cast_one]
  rw [hstar_one, one_mul] at hu
  revert hu
  decide

/-- Consequently `diagHermitian ![(1 : GaussianInt), 1]` and
`diagHermitian ![(1 : GaussianInt), -1]` are not `HermitianIsometric`. -/
theorem not_hermitianIsometric_gaussian_diag_one_neg_one :
    ¬ HermitianIsometric (diagHermitian ![(1 : GaussianInt), 1])
        (diagHermitian ![(1 : GaussianInt), -1]) := by
  intro hiso
  have hdet := hiso.sameDetModStarNorm_det
    (Pi.basisFun GaussianInt (Fin 2)) (Pi.basisFun GaussianInt (Fin 2))
  simp only [det_gramMatrix_diagHermitian, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul] at hdet
  exact not_sameDetModStarNorm_gaussian_one_neg_one hdet

/-- Over `Zsqrtd 2` (`ℤ[√2]`), the fundamental unit `1 + √2` has involutive norm `-1`, witnessing
`SameDetModStarNorm (Zsqrtd 2) 1 (-1)`. -/
theorem sameDetModStarNorm_zsqrtd_two_one_neg_one :
    SameDetModStarNorm (Zsqrtd 2) 1 (-1) :=
  ⟨⟨⟨1, 1⟩, ⟨-1, 1⟩, by decide, by decide⟩, by decide⟩

/-- Over `Zsqrtd 2`, `diagHermitian ![(-1 : Zsqrtd 2), -1]` is `HermitianIsometric` to
`diagHermitian ![(1 : Zsqrtd 2), 1]` via binary norm-absorption with `x = 1 + √2`, `y = 0`. -/
theorem hermitianIsometric_zsqrtd_two_diag_neg_ones :
    HermitianIsometric (diagHermitian ![(-1 : Zsqrtd 2), -1])
      (diagHermitian ![(1 : Zsqrtd 2), 1]) := by
  have h := diag_two_isometric_one_mul (u₁ := (-1 : Zsqrtd 2)) (u₂ := (-1 : Zsqrtd 2))
    isUnit_one.neg (IsSelfAdjoint.one (Zsqrtd 2)).neg (IsSelfAdjoint.one (Zsqrtd 2)).neg
    ⟨⟨1, 1⟩, 0, by decide⟩
  simpa using h

/-- The rank-one free `GaussianInt`-submodule of `Fin 2 → GaussianInt` spanned by `![1, 1]`. -/
def gaussianDiagLine : Submodule GaussianInt (Fin 2 → GaussianInt) :=
  Submodule.span GaussianInt {![(1 : GaussianInt), 1]}

/-- A vector `x : Fin 2 → GaussianInt` lies in `gaussianDiagLine` if and only if `x 0 = x 1`. -/
@[scoped simp]
theorem mem_gaussianDiagLine_iff {x : Fin 2 → GaussianInt} :
    x ∈ gaussianDiagLine ↔ x 0 = x 1 := by
  rw [gaussianDiagLine, Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hx ↦ ⟨x 0, ?_⟩⟩
  · rw [← hc]
    simp
  · refine funext fun i ↦ ?_
    fin_cases i
    · simp
    · simp [hx]

/-- Explicit free rank-one `GaussianInt`-basis of `gaussianDiagLine` sending `0` to `![1, 1]`. -/
noncomputable def gaussianDiagLineBasis : Module.Basis (Fin 1) GaussianInt gaussianDiagLine :=
  Module.Basis.ofRepr
    ({ toFun := fun z ↦ Finsupp.equivFunOnFinite.symm (fun _ : Fin 1 ↦ z.1 0)
       map_add' := fun z₁ z₂ ↦ Finsupp.ext fun _ ↦ rfl
       map_smul' := fun c z ↦ Finsupp.ext fun _ ↦ rfl
       invFun := fun f ↦ ⟨f 0 • ![(1 : GaussianInt), 1],
         mem_gaussianDiagLine_iff.mpr (by simp)⟩
       left_inv := fun z ↦ Subtype.ext <| funext fun i ↦ by
         fin_cases i
         · simp
         · simpa using (mem_gaussianDiagLine_iff.mp z.2)
       right_inv := fun f ↦ Finsupp.ext fun i ↦ by
         fin_cases i
         simp } : gaussianDiagLine ≃ₗ[GaussianInt] (Fin 1 →₀ GaussianInt))

/-- The basis vector `gaussianDiagLineBasis 0` coerces to `![1, 1]`. -/
@[scoped simp]
theorem gaussianDiagLineBasis_apply_zero :
    (gaussianDiagLineBasis 0 : Fin 2 → GaussianInt) = ![(1 : GaussianInt), 1] := by
  refine funext fun i ↦ ?_
  fin_cases i
  · simp [gaussianDiagLineBasis]
  · simp [gaussianDiagLineBasis]

/-- The restricted Gram determinant of `diagHermitian ![(1 : GaussianInt), 1]` on
`gaussianDiagLineBasis` equals `2 : GaussianInt`. -/
theorem det_gramMatrix_gaussianDiagLine :
    (gramMatrix gaussianDiagLineBasis
      ((diagHermitian ![(1 : GaussianInt), 1]).domRestrict₁₂
        gaussianDiagLine gaussianDiagLine)).det = 2 := by
  rw [Matrix.det_fin_one, gramMatrix_apply, LinearMap.domRestrict₁₂_apply,
    gaussianDiagLineBasis_apply_zero, diagHermitian_apply, Fin.sum_univ_two]
  decide

/-- The restricted Gram determinant `2 : GaussianInt` of `gaussianDiagLine` is *not* a unit in
`GaussianInt`. -/
theorem not_isUnit_det_gramMatrix_gaussianDiagLine :
    ¬ IsUnit (gramMatrix gaussianDiagLineBasis
      ((diagHermitian ![(1 : GaussianInt), 1]).domRestrict₁₂
        gaussianDiagLine gaussianDiagLine)).det := by
  rw [det_gramMatrix_gaussianDiagLine, Zsqrtd.isUnit_iff_norm_isUnit]
  have hn : Zsqrtd.norm (2 : GaussianInt) = 4 := by decide
  rw [hn, Int.isUnit_iff]
  decide

/-- Consequently `gaussianDiagLineBasis` is *not* unimodular for the restriction of
`diagHermitian ![(1 : GaussianInt), 1]`. -/
theorem not_isUnimodularBasis_gaussianDiagLine :
    ¬ IsUnimodularBasis gaussianDiagLineBasis
        ((diagHermitian ![(1 : GaussianInt), 1]).domRestrict₁₂
          gaussianDiagLine gaussianDiagLine) :=
  fun h ↦ not_isUnit_det_gramMatrix_gaussianDiagLine h.2

/-- Despite being non-unimodular, `gaussianDiagLine` is nondegenerate (`N ⊓ N⊥ = ⊥`) inside
`(Fin 2 → GaussianInt, diagHermitian ![(1 : GaussianInt), 1])`. -/
theorem isNondegenerate_gaussianDiagLine :
    gaussianDiagLine.IsNondegenerate (diagHermitian ![(1 : GaussianInt), 1]) := by
  rw [Submodule.isNondegenerate_iff, Submodule.orthogonalRadical_def, eq_bot_iff]
  rintro z ⟨hz_mem, hz_orth⟩
  rw [Submodule.mem_bot]
  have hz_eq : z 0 = z 1 := mem_gaussianDiagLine_iff.mp hz_mem
  have hv_mem : ![(1 : GaussianInt), 1] ∈ gaussianDiagLine :=
    mem_gaussianDiagLine_iff.mpr rfl
  have hz_sum : z 0 + z 1 = 0 := by
    have h0 := hz_orth ![(1 : GaussianInt), 1] hv_mem
    simpa [diagHermitian_apply, Fin.sum_univ_two] using h0
  rw [← hz_eq, ← two_mul] at hz_sum
  have hz0 : z 0 = 0 := (mul_eq_zero.mp hz_sum).resolve_left (by decide)
  refine funext fun i ↦ ?_
  fin_cases i
  · exact hz0
  · exact hz_eq.symm.trans hz0

/-- **Sharpness of unimodularity**: the standard basis vector `![1, 0]` does not belong to
`gaussianDiagLine ⊔ gaussianDiagLine.orthogonalBilin (diagHermitian ![1, 1])`. -/
theorem not_mem_sup_orthogonalBilin_gaussianDiagLine :
    ![(1 : GaussianInt), 0] ∉
      gaussianDiagLine ⊔
        gaussianDiagLine.orthogonalBilin (diagHermitian ![(1 : GaussianInt), 1]) := by
  intro hmem
  rw [Submodule.mem_sup] at hmem
  obtain ⟨p, hp, q, hq, hpq⟩ := hmem
  have hp_eq : p 0 = p 1 := mem_gaussianDiagLine_iff.mp hp
  have hv_mem : ![(1 : GaussianInt), 1] ∈ gaussianDiagLine :=
    mem_gaussianDiagLine_iff.mpr rfl
  have hq_sum : q 0 + q 1 = 0 := by
    have h0 := hq ![(1 : GaussianInt), 1] hv_mem
    simpa [diagHermitian_apply, Fin.sum_univ_two] using h0
  have hsum : (p + q) 0 + (p + q) 1 = 2 * p 0 := by
    calc (p 0 + q 0) + (p 1 + q 1)
        = (p 0 + p 1) + (q 0 + q 1) := by ring
      _ = 2 * p 0 := by
          rw [← hp_eq, hq_sum]
          ring
  rw [hpq] at hsum
  have hre : ((![(1 : GaussianInt), 0] : Fin 2 → GaussianInt) 0 +
      (![(1 : GaussianInt), 0] : Fin 2 → GaussianInt) 1).re = (2 * p 0).re :=
    congrArg Zsqrtd.re hsum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_zero,
    Zsqrtd.re_one, Zsqrtd.re_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat] at hre
  omega

/-- Therefore `gaussianDiagLine ⊔ gaussianDiagLine.orthogonalBilin (diagHermitian ![1, 1]) ≠ ⊤`. -/
theorem sup_orthogonalBilin_gaussianDiagLine_ne_top :
    gaussianDiagLine ⊔
      gaussianDiagLine.orthogonalBilin (diagHermitian ![(1 : GaussianInt), 1]) ≠ ⊤ := by
  intro htop
  apply not_mem_sup_orthogonalBilin_gaussianDiagLine
  rw [htop]
  exact Submodule.mem_top

/-- Consequently `gaussianDiagLine` is *not* complementary to its orthogonal complement under
`diagHermitian ![(1 : GaussianInt), 1]`, demonstrating that unit Gram determinant cannot be
weakened to nondegeneracy in `isCompl_orthogonalBilin_of_isUnit_det`. -/
theorem not_isCompl_orthogonalBilin_gaussianDiagLine :
    ¬ IsCompl gaussianDiagLine
        (gaussianDiagLine.orthogonalBilin (diagHermitian ![(1 : GaussianInt), 1])) :=
  fun h ↦ sup_orthogonalBilin_gaussianDiagLine_ne_top h.sup_eq_top

end GaussianSharpness

end HermitianLattices.UnimodularGram
