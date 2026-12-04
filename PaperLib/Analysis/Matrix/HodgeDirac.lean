module

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.SpectralFunction
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Discrete Hodge–Laplacians, Block Dirac Operators, Kronecker Decoupling, and SVD Modes

Discrete three-term cochain-complex Hodge–Laplacians and block Dirac matrices for
`B₁ : Matrix ι₀ ι₁ R` and `B₂ : Matrix ι₁ ι₂ R`, including block-square factorization, orthogonal
Hodge and Dirac decompositions in `EuclideanSpace`, Kronecker sector invariance, SVD modal
decoupling for `Matrix.CompactSVD` and `Matrix.FullSVD` (including coupled delay systems), and a
concrete `Fin 4 × Fin 5 × Fin 1` mixed-cell witness.

## Main declarations

* `Matrix.hodgeLaplacianZero`, `Matrix.hodgeLaplacianMid`, `Matrix.hodgeLaplacianTop`,
  `Matrix.diracSectorOne`, `Matrix.diracSectorTwo`, `Matrix.diracBlock`: Hodge–Laplacian and
  chiral Dirac matrices with `_def`/`_apply` APIs, Hermiticity, positive semidefiniteness,
  `D₁ * D₂ = 0`, `D₂ * D₁ = 0`, `Matrix.transpose_mul_self_mul_self_mul_transpose`, and
  `diracBlock_sq`.
* `Matrix.existsUnique_hodge_decomposition`, `Matrix.existsUnique_dirac_decomposition`: orthogonal
  three-way Hodge and Dirac decompositions in `EuclideanSpace` when `B₁ * B₂ = 0`.
* `Matrix.sumProdThreeEquiv`, `Matrix.kroneckerBlockDiag`,
  `Matrix.kronecker_one_mul_kronecker_one`, `Matrix.existsUnique_dirac_kronecker_decomposition`,
  `Matrix.map_dirac_sectors_kroneckerBlockDiag_le`: Kronecker-lift Dirac decomposition and sector
  invariance under `(1 ⊗ₖ J)` and `(Dₖ ⊗ₖ J)`.
* `Matrix.chiralSwapFinTwo`, `Matrix.CompactSVD.IsCompactSVD.blockDilation_mulVec_modalPair`,
  `Matrix.CompactSVD.IsCompactSVD.diracBlock_mulVec_sectorOne_col`,
  `Matrix.CompactSVD.IsCompactSVD.diracBlock_mulVec_sectorTwo_col`,
  `Matrix.eq_mulVec_iff_transpose_mulVec_eq_of_mem_orthogonalGroup`,
  `Matrix.eq_sum_dotProduct_smul_col_of_mem_orthogonalGroup`,
  `Matrix.FullSVD.IsFullSVD.hasDerivAt_kronecker_delay_iff`: SVD modal decoupling and expansions.
* `Matrix.mixedCellB₁`, `Matrix.mixedCellB₂`, `Matrix.mixedCellHarmVec`, `Matrix.mixedCellB₂SVD`,
  `Matrix.exists_nontrivial_dirac_decomposition_mixedCell`: concrete `Fin 4 × Fin 5 × Fin 1`
  witness with nontrivial Dirac components and a rational `CompactSVD`.
-/

public section

open scoped InnerProductSpace Kronecker Matrix

namespace Matrix

section PrivateHelpers

private lemma toEuclideanLin_mul {l m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  ext x i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm
private lemma toEuclideanLin_transpose_eq_adjoint {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    Aᵀ.toEuclideanLin = A.toEuclideanLin.adjoint := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
private lemma toEuclideanLin_isSelfAdjoint_of_isSymm {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : Aᵀ = A) : A.toEuclideanLin.adjoint = A.toEuclideanLin := by
  rw [← toEuclideanLin_transpose_eq_adjoint, hA]
private lemma submodule_orthogonal_sup {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U V : Submodule ℝ E) : (U ⊔ V)ᗮ = Uᗮ ⊓ Vᗮ := by
  ext x; simp only [Submodule.mem_orthogonal, Submodule.mem_inf, Submodule.mem_sup]
  refine ⟨fun h ↦ ⟨fun u hu ↦ by simpa using h (u + 0) ⟨u, hu, 0, zero_mem V, rfl⟩,
    fun v hv ↦ by simpa using h (0 + v) ⟨0, zero_mem U, v, hv, rfl⟩⟩, ?_⟩
  rintro ⟨hU, hV⟩ _ ⟨u, hu, v, hv, rfl⟩; rw [inner_add_left, hU u hu, hV v hv, add_zero]
private lemma isOrtho_range_of_mul_eq_zero {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq l] [DecidableEq n] {A : Matrix l m ℝ} {B : Matrix m n ℝ} (h : A * B = 0) :
    LinearMap.range Aᵀ.toEuclideanLin ⟂ LinearMap.range B.toEuclideanLin := by
  classical
  rw [Submodule.isOrtho_iff_le, LinearMap.orthogonal_range, ← toEuclideanLin_transpose_eq_adjoint]
  rintro _ ⟨y, rfl⟩; rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← toEuclideanLin_mul,
    ← Matrix.transpose_mul, h, Matrix.transpose_zero, map_zero, LinearMap.zero_apply]

private lemma existsUnique_three_ortho_decomposition {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U V H : Submodule ℝ E} (hUV : U ⟂ V) (hUH : U ⟂ H) (hVH : V ⟂ H)
    (htop : U ⊔ V ⊔ H = ⊤) (x : E) :
    ∃! t : U × V × H, x = (t.1 : E) + (t.2.1 : E) + (t.2.2 : E) := by
  have hUVH : (U ⊔ V) ⟂ H := Submodule.isOrtho_sup_left.mpr ⟨hUH, hVH⟩
  obtain ⟨uv, huv, h, hh, hsum⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top (x := x))
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp huv
  refine ⟨(⟨u, hu⟩, ⟨v, hv⟩, ⟨h, hh⟩), hsum.symm, ?_⟩
  rintro ⟨⟨u', hu'⟩, ⟨v', hv'⟩, ⟨h', hh'⟩⟩ hx'
  have heq : (u + v) + h = (u' + v') + h' := hsum.trans hx'
  have hsub1 : (u + v) - (u' + v') = h' - h :=
    sub_eq_sub_iff_add_eq_add.mpr (heq.trans (add_comm _ _))
  have hz1 : (u + v) - (u' + v') = 0 := (Submodule.mem_bot ℝ).mp (hUVH.disjoint.le_bot
    ⟨Submodule.sub_mem _ (Submodule.add_mem_sup hu hv) (Submodule.add_mem_sup hu' hv'),
      hsub1 ▸ Submodule.sub_mem _ hh' hh⟩)
  have hsub2 : u - u' = v' - v :=
    sub_eq_sub_iff_add_eq_add.mpr ((sub_eq_zero.mp hz1).trans (add_comm _ _))
  have hz2 : u - u' = 0 := (Submodule.mem_bot ℝ).mp (hUV.disjoint.le_bot
    ⟨Submodule.sub_mem _ hu hu', hsub2 ▸ Submodule.sub_mem _ hv' hv⟩)
  exact Prod.ext (Subtype.ext (sub_eq_zero.mp hz2).symm) (Prod.ext
    (Subtype.ext (sub_eq_zero.mp (hsub2.symm.trans hz2)))
    (Subtype.ext (sub_eq_zero.mp (hsub1.symm.trans hz1))))

private lemma norm_sq_add_three_of_ortho {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v h : E} (huv : ⟪u, v⟫_ℝ = 0) (huh : ⟪u, h⟫_ℝ = 0)
    (hvh : ⟪v, h⟫_ℝ = 0) : ‖u + v + h‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖h‖ ^ 2 := by
  have huvh : ⟪u + v, h⟫_ℝ = 0 := by rw [inner_add_left, huh, hvh, add_zero]
  rw [norm_add_sq_real (u + v) h, huvh, mul_zero, add_zero, norm_add_sq_real u v, huv,
    mul_zero, add_zero]
private lemma isOrtho_pair_of_symm_mul_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁ᵀ = S₁) (hmul : S₁ * S₂ = 0) :
    LinearMap.range S₁.toEuclideanLin ⟂ LinearMap.range S₂.toEuclideanLin := by
  have h : S₁ᵀ * S₂ = 0 := by rw [hS₁, hmul]
  simpa only [Matrix.transpose_transpose] using isOrtho_range_of_mul_eq_zero h
private lemma ker_add_eq_inf_of_ortho {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S₁ S₂ : Matrix ι ι ℝ}
    (hO : LinearMap.range S₁.toEuclideanLin ⟂ LinearMap.range S₂.toEuclideanLin) :
    LinearMap.ker (S₁ + S₂).toEuclideanLin =
      LinearMap.ker S₁.toEuclideanLin ⊓ LinearMap.ker S₂.toEuclideanLin := by
  ext x; simp only [Submodule.mem_inf, LinearMap.mem_ker]
  refine ⟨fun hx ↦ ?_, fun ⟨h₁, h₂⟩ ↦ by rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero]⟩
  have hn := norm_add_sq_real (S₁.toEuclideanLin x) (S₂.toEuclideanLin x)
  rw [hO.inner_eq (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ x), mul_zero,
    add_zero, ← LinearMap.add_apply, ← map_add, hx, norm_zero, zero_pow two_ne_zero] at hn
  have ha := sq_nonneg ‖S₁.toEuclideanLin x‖; have hb := sq_nonneg ‖S₂.toEuclideanLin x‖
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))⟩
private lemma ker_add_eq_orthogonal_inf_of_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁ᵀ = S₁) (hS₂ : S₂ᵀ = S₂) (hmul : S₁ * S₂ = 0) :
    LinearMap.ker (S₁ + S₂).toEuclideanLin =
      (LinearMap.range S₁.toEuclideanLin)ᗮ ⊓ (LinearMap.range S₂.toEuclideanLin)ᗮ := by
  rw [ker_add_eq_inf_of_ortho (isOrtho_pair_of_symm_mul_zero hS₁ hmul),
    LinearMap.orthogonal_range, LinearMap.orthogonal_range,
    toEuclideanLin_isSelfAdjoint_of_isSymm hS₁, toEuclideanLin_isSelfAdjoint_of_isSymm hS₂]
private lemma existsUnique_three_ortho_of_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁ᵀ = S₁) (hS₂ : S₂ᵀ = S₂) (hmul : S₁ * S₂ = 0)
    (x : EuclideanSpace ℝ ι) :
    ∃! t : LinearMap.range S₁.toEuclideanLin × LinearMap.range S₂.toEuclideanLin ×
      LinearMap.ker (S₁ + S₂).toEuclideanLin, x = (t.1 : EuclideanSpace ℝ ι) +
        (t.2.1 : EuclideanSpace ℝ ι) + (t.2.2 : EuclideanSpace ℝ ι) := by
  have hk := ker_add_eq_orthogonal_inf_of_symm hS₁ hS₂ hmul
  exact existsUnique_three_ortho_decomposition (isOrtho_pair_of_symm_mul_zero hS₁ hmul)
    (by rw [Submodule.isOrtho_comm, Submodule.isOrtho_iff_le, hk]; exact inf_le_left)
    (by rw [Submodule.isOrtho_comm, Submodule.isOrtho_iff_le, hk]; exact inf_le_right)
    (by rw [hk, ← submodule_orthogonal_sup]
        exact Submodule.sup_orthogonal_of_hasOrthogonalProjection) x

private lemma fromBlocks_mul_fromCols_zero {a b c R : Type*} [Fintype b] [Fintype c]
    [NonUnitalNonAssocSemiring R] (X : Matrix a b R) (Y : Matrix b c R) (Z : Matrix c b R)
    (W : Matrix c c R) : fromCols X (0 : Matrix a c R) * fromBlocks (0 : Matrix b b R) Y Z W =
      fromCols (0 : Matrix a b R) (X * Y) := by
  ext i (j | k) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
private lemma fromBlocks_mul_fromRows_zero {a b c R : Type*} [Fintype b] [Fintype c]
    [NonUnitalNonAssocSemiring R] (Y : Matrix b c R) (Z : Matrix c b R) (W : Matrix c c R)
    (X : Matrix b a R) : fromBlocks (0 : Matrix b b R) Y Z W * fromRows X (0 : Matrix c a R) =
      fromRows (0 : Matrix b a R) (Z * X) := by
  ext (i | k) j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
private lemma reindex_mul {ι κ R : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid R] [Mul R]
    (e : ι ≃ κ) (A B : Matrix ι ι R) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) :=
  Matrix.submatrix_mul_equiv A B e.symm e.symm e.symm
private lemma map_range_le_of_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A K M : Matrix ι ι ℝ} (hmul : M * A = A * K) :
    Submodule.map M.toEuclideanLin (LinearMap.range A.toEuclideanLin) ≤
      LinearMap.range A.toEuclideanLin := by
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨K.toEuclideanLin x, by
    rw [← LinearMap.comp_apply, ← toEuclideanLin_mul, ← hmul, toEuclideanLin_mul,
      LinearMap.comp_apply]⟩
private lemma map_range_eq_bot_of_mul_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A M : Matrix ι ι ℝ} (hmul : M * A = 0) :
    Submodule.map M.toEuclideanLin (LinearMap.range A.toEuclideanLin) = ⊥ := by
  rw [eq_bot_iff]; rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  rw [Submodule.mem_bot, ← LinearMap.comp_apply, ← toEuclideanLin_mul, hmul, map_zero,
    LinearMap.zero_apply]
private lemma map_ker_le_of_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A J : Matrix ι ι ℝ} (hcomm : J * A = A * J) :
    Submodule.map J.toEuclideanLin (LinearMap.ker A.toEuclideanLin) ≤
      LinearMap.ker A.toEuclideanLin := by
  rintro _ ⟨x, hx, rfl⟩; rw [SetLike.mem_coe, LinearMap.mem_ker] at hx
  rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← toEuclideanLin_mul, ← hcomm,
    toEuclideanLin_mul, LinearMap.comp_apply, hx, map_zero]
private lemma map_ker_eq_bot_of_ker_le_ker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A M : Matrix ι ι ℝ}
    (hker : LinearMap.ker A.toEuclideanLin ≤ LinearMap.ker M.toEuclideanLin) :
    Submodule.map M.toEuclideanLin (LinearMap.ker A.toEuclideanLin) = ⊥ :=
  eq_bot_iff.mpr fun _ ⟨_, hx, h⟩ ↦ h ▸ (Submodule.mem_bot ℝ).mpr (LinearMap.mem_ker.mp (hker hx))
private lemma one_kronecker_mul_kronecker_one_aux {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [CommSemiring R] (A : Matrix ι ι R) (J : Matrix κ κ R) :
    ((1 : Matrix ι ι R) ⊗ₖ J) * (A ⊗ₖ (1 : Matrix κ κ R)) = A ⊗ₖ J ∧
    (A ⊗ₖ (1 : Matrix κ κ R)) * ((1 : Matrix ι ι R) ⊗ₖ J) = A ⊗ₖ J := by
  constructor <;> rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

end PrivateHelpers

/-! ### 1. Discrete Hodge–Laplacians and Block Dirac Matrices -/

section HodgeDiracDefs

variable {ι₀ ι₁ ι₂ R : Type*}

/-- The degree-0 Hodge–Laplacian `L₀(B₁) = B₁ * B₁ᵀ` on `ι₀`. -/
def hodgeLaplacianZero [Fintype ι₁] [Mul R] [AddCommMonoid R] (B₁ : Matrix ι₀ ι₁ R) :
    Matrix ι₀ ι₀ R := B₁ * B₁ᵀ
theorem hodgeLaplacianZero_def [Fintype ι₁] [Mul R] [AddCommMonoid R] (B₁ : Matrix ι₀ ι₁ R) :
    hodgeLaplacianZero B₁ = B₁ * B₁ᵀ := by rfl
@[simp, grind =] theorem hodgeLaplacianZero_apply [Fintype ι₁] [Mul R] [AddCommMonoid R]
    (B₁ : Matrix ι₀ ι₁ R) (i j : ι₀) :
    hodgeLaplacianZero B₁ i j = ∑ k : ι₁, B₁ i k * B₁ j k := by rfl

/-- The degree-1 Hodge–Laplacian `L₁(B₁, B₂) = B₁ᵀ * B₁ + B₂ * B₂ᵀ` on `ι₁`. -/
def hodgeLaplacianMid [Fintype ι₀] [Fintype ι₂] [Mul R] [AddCommMonoid R]
    (B₁ : Matrix ι₀ ι₁ R) (B₂ : Matrix ι₁ ι₂ R) : Matrix ι₁ ι₁ R := B₁ᵀ * B₁ + B₂ * B₂ᵀ
theorem hodgeLaplacianMid_def [Fintype ι₀] [Fintype ι₂] [Mul R] [AddCommMonoid R]
    (B₁ : Matrix ι₀ ι₁ R) (B₂ : Matrix ι₁ ι₂ R) :
    hodgeLaplacianMid B₁ B₂ = B₁ᵀ * B₁ + B₂ * B₂ᵀ := by rfl
@[simp, grind =] theorem hodgeLaplacianMid_apply [Fintype ι₀] [Fintype ι₂] [Mul R]
    [AddCommMonoid R] (B₁ : Matrix ι₀ ι₁ R) (B₂ : Matrix ι₁ ι₂ R) (i j : ι₁) :
    hodgeLaplacianMid B₁ B₂ i j =
      (∑ a : ι₀, B₁ a i * B₁ a j) + ∑ b : ι₂, B₂ i b * B₂ j b := by rfl

/-- The degree-2 Hodge–Laplacian `L₂(B₂) = B₂ᵀ * B₂` on `ι₂`. -/
def hodgeLaplacianTop [Fintype ι₁] [Mul R] [AddCommMonoid R] (B₂ : Matrix ι₁ ι₂ R) :
    Matrix ι₂ ι₂ R := B₂ᵀ * B₂
theorem hodgeLaplacianTop_def [Fintype ι₁] [Mul R] [AddCommMonoid R] (B₂ : Matrix ι₁ ι₂ R) :
    hodgeLaplacianTop B₂ = B₂ᵀ * B₂ := by rfl
@[simp, grind =] theorem hodgeLaplacianTop_apply [Fintype ι₁] [Mul R] [AddCommMonoid R]
    (B₂ : Matrix ι₁ ι₂ R) (i j : ι₂) :
    hodgeLaplacianTop B₂ i j = ∑ k : ι₁, B₂ k i * B₂ k j := by rfl

/-- First chiral Dirac sector `D₁(B₁)` on `ι₀ ⊕ ι₁ ⊕ ι₂` with `(0, 1) = B₁`, `(1, 0) = B₁ᵀ`. -/
def diracSectorOne [Zero R] (B₁ : Matrix ι₀ ι₁ R) (ι₂ : Type*) :
    Matrix (ι₀ ⊕ ι₁ ⊕ ι₂) (ι₀ ⊕ ι₁ ⊕ ι₂) R :=
  Matrix.fromBlocks (0 : Matrix ι₀ ι₀ R) (Matrix.fromCols B₁ (0 : Matrix ι₀ ι₂ R))
    (Matrix.fromRows B₁ᵀ (0 : Matrix ι₂ ι₀ R)) 0
theorem diracSectorOne_def [Zero R] (B₁ : Matrix ι₀ ι₁ R) (ι₂ : Type*) :
    diracSectorOne B₁ ι₂ = Matrix.fromBlocks (0 : Matrix ι₀ ι₀ R)
      (Matrix.fromCols B₁ (0 : Matrix ι₀ ι₂ R))
      (Matrix.fromRows B₁ᵀ (0 : Matrix ι₂ ι₀ R)) 0 := by rfl
@[simp, grind =] theorem diracSectorOne_apply_inl_inl [Zero R] (B₁ : Matrix ι₀ ι₁ R)
    (ι₂ : Type*) (i j : ι₀) : diracSectorOne B₁ ι₂ (Sum.inl i) (Sum.inl j) = 0 := by rfl
@[simp, grind =] theorem diracSectorOne_apply_inl_inr_inl [Zero R] (B₁ : Matrix ι₀ ι₁ R)
    (ι₂ : Type*) (i : ι₀) (j : ι₁) :
    diracSectorOne B₁ ι₂ (Sum.inl i) (Sum.inr (Sum.inl j)) = B₁ i j := by rfl
@[simp, grind =] theorem diracSectorOne_apply_inl_inr_inr [Zero R] (B₁ : Matrix ι₀ ι₁ R)
    (ι₂ : Type*) (i : ι₀) (j : ι₂) :
    diracSectorOne B₁ ι₂ (Sum.inl i) (Sum.inr (Sum.inr j)) = 0 := by rfl
@[simp, grind =] theorem diracSectorOne_apply_inr_inl_inl [Zero R] (B₁ : Matrix ι₀ ι₁ R)
    (ι₂ : Type*) (i : ι₁) (j : ι₀) :
    diracSectorOne B₁ ι₂ (Sum.inr (Sum.inl i)) (Sum.inl j) = B₁ j i := by rfl
@[simp, grind =] theorem diracSectorOne_apply_inr_inr_inl [Zero R] (B₁ : Matrix ι₀ ι₁ R)
    (ι₂ : Type*) (i : ι₂) (j : ι₀) :
    diracSectorOne B₁ ι₂ (Sum.inr (Sum.inr i)) (Sum.inl j) = 0 := by rfl
@[simp, grind =] theorem diracSectorOne_apply_inr_inr [Zero R] (B₁ : Matrix ι₀ ι₁ R)
    (ι₂ : Type*) (i j : ι₁ ⊕ ι₂) :
    diracSectorOne B₁ ι₂ (Sum.inr i) (Sum.inr j) = 0 := by rfl

/-- Second chiral Dirac sector `D₂(B₂)` on `ι₀ ⊕ ι₁ ⊕ ι₂` with `(1, 2) = B₂`, `(2, 1) = B₂ᵀ`. -/
def diracSectorTwo [Zero R] (ι₀ : Type*) (B₂ : Matrix ι₁ ι₂ R) :
    Matrix (ι₀ ⊕ ι₁ ⊕ ι₂) (ι₀ ⊕ ι₁ ⊕ ι₂) R :=
  Matrix.fromBlocks (0 : Matrix ι₀ ι₀ R) 0 0 (Matrix.fromBlocks (0 : Matrix ι₁ ι₁ R) B₂ B₂ᵀ 0)
theorem diracSectorTwo_def [Zero R] (ι₀ : Type*) (B₂ : Matrix ι₁ ι₂ R) :
    diracSectorTwo ι₀ B₂ = Matrix.fromBlocks (0 : Matrix ι₀ ι₀ R) 0 0
      (Matrix.fromBlocks (0 : Matrix ι₁ ι₁ R) B₂ B₂ᵀ 0) := by rfl
@[simp, grind =] theorem diracSectorTwo_apply_inl_inl [Zero R] (ι₀ : Type*) (B₂ : Matrix ι₁ ι₂ R)
    (i j : ι₀) : diracSectorTwo ι₀ B₂ (Sum.inl i) (Sum.inl j) = 0 := by rfl
@[simp, grind =] theorem diracSectorTwo_apply_inl_inr [Zero R] (ι₀ : Type*) (B₂ : Matrix ι₁ ι₂ R)
    (i : ι₀) (j : ι₁ ⊕ ι₂) : diracSectorTwo ι₀ B₂ (Sum.inl i) (Sum.inr j) = 0 := by rfl
@[simp, grind =] theorem diracSectorTwo_apply_inr_inl [Zero R] (ι₀ : Type*) (B₂ : Matrix ι₁ ι₂ R)
    (i : ι₁ ⊕ ι₂) (j : ι₀) : diracSectorTwo ι₀ B₂ (Sum.inr i) (Sum.inl j) = 0 := by rfl
@[simp, grind =] theorem diracSectorTwo_apply_inr_inl_inr_inl [Zero R] (ι₀ : Type*)
    (B₂ : Matrix ι₁ ι₂ R) (i j : ι₁) :
    diracSectorTwo ι₀ B₂ (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) = 0 := by rfl
@[simp, grind =] theorem diracSectorTwo_apply_inr_inl_inr_inr [Zero R] (ι₀ : Type*)
    (B₂ : Matrix ι₁ ι₂ R) (i : ι₁) (j : ι₂) :
    diracSectorTwo ι₀ B₂ (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) = B₂ i j := by rfl
@[simp, grind =] theorem diracSectorTwo_apply_inr_inr_inr_inl [Zero R] (ι₀ : Type*)
    (B₂ : Matrix ι₁ ι₂ R) (i : ι₂) (j : ι₁) :
    diracSectorTwo ι₀ B₂ (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) = B₂ j i := by rfl
@[simp, grind =] theorem diracSectorTwo_apply_inr_inr_inr_inr [Zero R] (ι₀ : Type*)
    (B₂ : Matrix ι₁ ι₂ R) (i j : ι₂) :
    diracSectorTwo ι₀ B₂ (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) = 0 := by rfl

/-- Full discrete Hodge–Dirac block matrix `D(B₁, B₂) = D₁(B₁) + D₂(B₂)` on `ι₀ ⊕ ι₁ ⊕ ι₂`. -/
def diracBlock [AddZeroClass R] (B₁ : Matrix ι₀ ι₁ R) (B₂ : Matrix ι₁ ι₂ R) :
    Matrix (ι₀ ⊕ ι₁ ⊕ ι₂) (ι₀ ⊕ ι₁ ⊕ ι₂) R :=
  diracSectorOne B₁ ι₂ + diracSectorTwo ι₀ B₂
theorem diracBlock_def [AddZeroClass R] (B₁ : Matrix ι₀ ι₁ R) (B₂ : Matrix ι₁ ι₂ R) :
    diracBlock B₁ B₂ = diracSectorOne B₁ ι₂ + diracSectorTwo ι₀ B₂ := by rfl
@[simp, grind =] theorem diracBlock_apply [AddZeroClass R] (B₁ : Matrix ι₀ ι₁ R)
    (B₂ : Matrix ι₁ ι₂ R) (i j : ι₀ ⊕ ι₁ ⊕ ι₂) :
    diracBlock B₁ B₂ i j = diracSectorOne B₁ ι₂ i j + diracSectorTwo ι₀ B₂ i j := by rfl
theorem diracBlock_eq_fromBlocks [AddMonoid R] (B₁ : Matrix ι₀ ι₁ R) (B₂ : Matrix ι₁ ι₂ R) :
    diracBlock B₁ B₂ =
      Matrix.fromBlocks (0 : Matrix ι₀ ι₀ R) (Matrix.fromCols B₁ (0 : Matrix ι₀ ι₂ R))
        (Matrix.fromRows B₁ᵀ (0 : Matrix ι₂ ι₀ R))
        (Matrix.fromBlocks (0 : Matrix ι₁ ι₁ R) B₂ B₂ᵀ 0) := by
  rw [diracBlock_def, diracSectorOne_def, diracSectorTwo_def, fromBlocks_add, add_zero,
    add_zero, add_zero, zero_add]

end HodgeDiracDefs

section SymmetryAndAlgebra

variable {ι₀ ι₁ ι₂ R : Type*}

@[simp] theorem diracSectorOne_transpose [Zero R] (B₁ : Matrix ι₀ ι₁ R) (ι₂ : Type*) :
    (diracSectorOne B₁ ι₂)ᵀ = diracSectorOne B₁ ι₂ := by
  ext (i₀ | i₁ | i₂) (j₀ | j₁ | j₂) <;> simp
@[simp] theorem diracSectorTwo_transpose [Zero R] (ι₀ : Type*) (B₂ : Matrix ι₁ ι₂ R) :
    (diracSectorTwo ι₀ B₂)ᵀ = diracSectorTwo ι₀ B₂ := by
  ext (i₀ | i₁ | i₂) (j₀ | j₁ | j₂) <;> simp
@[simp] theorem diracBlock_transpose [AddMonoid R] (B₁ : Matrix ι₀ ι₁ R) (B₂ : Matrix ι₁ ι₂ R) :
    (diracBlock B₁ B₂)ᵀ = diracBlock B₁ B₂ := by
  rw [diracBlock_def, transpose_add, diracSectorOne_transpose, diracSectorTwo_transpose]

theorem diracSectorOne_isHermitian [Zero R] [Star R] [TrivialStar R]
    (B₁ : Matrix ι₀ ι₁ R) (ι₂ : Type*) : (diracSectorOne B₁ ι₂).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, diracSectorOne_transpose]
theorem diracSectorTwo_isHermitian [Zero R] [Star R] [TrivialStar R]
    (ι₀ : Type*) (B₂ : Matrix ι₁ ι₂ R) : (diracSectorTwo ι₀ B₂).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, diracSectorTwo_transpose]
theorem diracBlock_isHermitian [AddMonoid R] [Star R] [TrivialStar R]
    (B₁ : Matrix ι₀ ι₁ R) (B₂ : Matrix ι₁ ι₂ R) : (diracBlock B₁ B₂).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, diracBlock_transpose]

theorem hodgeLaplacianZero_isHermitian [Fintype ι₁] [CommSemiring R] [Star R] [TrivialStar R]
    (B₁ : Matrix ι₀ ι₁ R) : (hodgeLaplacianZero B₁).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hodgeLaplacianZero_def, transpose_mul,
    transpose_transpose]
theorem hodgeLaplacianMid_isHermitian [Fintype ι₀] [Fintype ι₂] [CommSemiring R] [Star R]
    [TrivialStar R] (B₁ : Matrix ι₀ ι₁ R) (B₂ : Matrix ι₁ ι₂ R) :
    (hodgeLaplacianMid B₁ B₂).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hodgeLaplacianMid_def, transpose_add,
    transpose_mul, transpose_mul, transpose_transpose, transpose_transpose]
theorem hodgeLaplacianTop_isHermitian [Fintype ι₁] [CommSemiring R] [Star R] [TrivialStar R]
    (B₂ : Matrix ι₁ ι₂ R) : (hodgeLaplacianTop B₂).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hodgeLaplacianTop_def, transpose_mul,
    transpose_transpose]

theorem hodgeLaplacianZero_posSemidef [Finite ι₀] [Fintype ι₁] [Ring R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [TrivialStar R] (B₁ : Matrix ι₀ ι₁ R) :
    (hodgeLaplacianZero B₁).PosSemidef := by
  rw [hodgeLaplacianZero_def, ← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_self_mul_conjTranspose B₁
theorem hodgeLaplacianTop_posSemidef [Fintype ι₁] [Finite ι₂] [Ring R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [TrivialStar R] (B₂ : Matrix ι₁ ι₂ R) :
    (hodgeLaplacianTop B₂).PosSemidef := by
  rw [hodgeLaplacianTop_def, ← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_conjTranspose_mul_self B₂
theorem hodgeLaplacianMid_posSemidef [Fintype ι₀] [Finite ι₁] [Fintype ι₂] [Ring R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] [TrivialStar R] [AddLeftMono R]
    (B₁ : Matrix ι₀ ι₁ R) (B₂ : Matrix ι₁ ι₂ R) : (hodgeLaplacianMid B₁ B₂).PosSemidef := by
  rw [hodgeLaplacianMid_def, ← conjTranspose_eq_transpose_of_trivial B₁,
    ← conjTranspose_eq_transpose_of_trivial B₂]
  exact (posSemidef_conjTranspose_mul_self B₁).add (posSemidef_self_mul_conjTranspose B₂)

section ComplexAlgebra

variable [Fintype ι₀] [Fintype ι₁] [Fintype ι₂]

/-- Cochain annihilation in sector order `(1, 2)`: when `B₁ * B₂ = 0`, `D₁ * D₂ = 0`. -/
theorem diracSectorOne_mul_diracSectorTwo [NonUnitalNonAssocSemiring R]
    {B₁ : Matrix ι₀ ι₁ R} {B₂ : Matrix ι₁ ι₂ R} (hB : B₁ * B₂ = 0) :
    diracSectorOne B₁ ι₂ * diracSectorTwo ι₀ B₂ = 0 := by
  rw [diracSectorOne_def, diracSectorTwo_def, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
    fromBlocks_mul_fromCols_zero, hB]
  ext (i₀ | i₁ | i₂) (j₀ | j₁ | j₂) <;> simp

/-- Cochain annihilation in sector order `(2, 1)`: when `B₁ * B₂ = 0`, `D₂ * D₁ = 0`. -/
theorem diracSectorTwo_mul_diracSectorOne [CommSemiring R]
    {B₁ : Matrix ι₀ ι₁ R} {B₂ : Matrix ι₁ ι₂ R} (hB : B₁ * B₂ = 0) :
    diracSectorTwo ι₀ B₂ * diracSectorOne B₁ ι₂ = 0 := by
  rw [diracSectorTwo_def, diracSectorOne_def, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, fromBlocks_mul_fromRows_zero,
    ← Matrix.transpose_mul, hB, Matrix.transpose_zero, fromRows_zero, fromBlocks_zero]

theorem transpose_mul_self_mul_self_mul_transpose [Semiring R] {B₁ : Matrix ι₀ ι₁ R}
    {B₂ : Matrix ι₁ ι₂ R} (hB : B₁ * B₂ = 0) : (B₁ᵀ * B₁) * (B₂ * B₂ᵀ) = 0 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc B₁ B₂, hB, Matrix.zero_mul, Matrix.mul_zero]

theorem self_mul_transpose_mul_transpose_mul_self [CommSemiring R] {B₁ : Matrix ι₀ ι₁ R}
    {B₂ : Matrix ι₁ ι₂ R} (hB : B₁ * B₂ = 0) : (B₂ * B₂ᵀ) * (B₁ᵀ * B₁) = 0 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc B₂ᵀ B₁ᵀ, ← Matrix.transpose_mul, hB,
    Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero]

theorem mul_hodgeLaplacianMid [Semiring R] {B₁ : Matrix ι₀ ι₁ R} {B₂ : Matrix ι₁ ι₂ R}
    (hB : B₁ * B₂ = 0) : B₁ * hodgeLaplacianMid B₁ B₂ = hodgeLaplacianZero B₁ * B₁ := by
  rw [hodgeLaplacianMid_def, hodgeLaplacianZero_def, Matrix.mul_add, ← Matrix.mul_assoc B₁ B₂,
    hB, Matrix.zero_mul, add_zero, Matrix.mul_assoc]

theorem hodgeLaplacianMid_mul [Semiring R] {B₁ : Matrix ι₀ ι₁ R} {B₂ : Matrix ι₁ ι₂ R}
    (hB : B₁ * B₂ = 0) : hodgeLaplacianMid B₁ B₂ * B₂ = B₂ * hodgeLaplacianTop B₂ := by
  rw [hodgeLaplacianMid_def, hodgeLaplacianTop_def, Matrix.add_mul, Matrix.mul_assoc, hB,
    Matrix.mul_zero, zero_add, Matrix.mul_assoc]

variable [DecidableEq ι₀] [DecidableEq ι₁] [DecidableEq ι₂]

theorem diracSectorOne_sq [Semiring R] (B₁ : Matrix ι₀ ι₁ R) :
    diracSectorOne B₁ ι₂ ^ 2 = Matrix.fromBlocks (hodgeLaplacianZero B₁) 0 0
      (Matrix.fromBlocks (B₁ᵀ * B₁) 0 0 (0 : Matrix ι₂ ι₂ R)) := by
  rw [sq, diracSectorOne_def, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, fromCols_mul_fromRows,
    hodgeLaplacianZero_def, fromRows_mul_fromCols]

theorem diracSectorTwo_sq [Semiring R] (B₂ : Matrix ι₁ ι₂ R) :
    diracSectorTwo ι₀ B₂ ^ 2 = Matrix.fromBlocks (0 : Matrix ι₀ ι₀ R) 0 0
      (Matrix.fromBlocks (B₂ * B₂ᵀ) 0 0 (hodgeLaplacianTop B₂)) := by
  rw [sq, diracSectorTwo_def, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, fromBlocks_multiply,
    hodgeLaplacianTop_def]

/-- Block-diagonal Hodge–Laplacian factorization `D(B₁, B₂)^2 = diag(L₀, L₁, L₂)` when
`B₁ * B₂ = 0`. -/
theorem diracBlock_sq [CommSemiring R] {B₁ : Matrix ι₀ ι₁ R} {B₂ : Matrix ι₁ ι₂ R}
    (hB : B₁ * B₂ = 0) :
    diracBlock B₁ B₂ ^ 2 = Matrix.fromBlocks (hodgeLaplacianZero B₁) 0 0
      (Matrix.fromBlocks (hodgeLaplacianMid B₁ B₂) 0 0 (hodgeLaplacianTop B₂)) := by
  rw [diracBlock_def, sq, add_mul, mul_add, mul_add, diracSectorOne_mul_diracSectorTwo hB,
    diracSectorTwo_mul_diracSectorOne hB, add_zero, zero_add, ← sq, ← sq, diracSectorOne_sq,
    diracSectorTwo_sq, fromBlocks_add]
  simp only [add_zero, zero_add, fromBlocks_add, hodgeLaplacianMid_def]

theorem diracBlock_mul_diracSectorOne [CommSemiring R] {B₁ : Matrix ι₀ ι₁ R}
    {B₂ : Matrix ι₁ ι₂ R} (hB : B₁ * B₂ = 0) :
    diracBlock B₁ B₂ * diracSectorOne B₁ ι₂ = diracSectorOne B₁ ι₂ ^ 2 := by
  rw [diracBlock_def, add_mul, diracSectorTwo_mul_diracSectorOne hB, add_zero, sq]
theorem diracSectorOne_mul_diracBlock [CommSemiring R] {B₁ : Matrix ι₀ ι₁ R}
    {B₂ : Matrix ι₁ ι₂ R} (hB : B₁ * B₂ = 0) :
    diracSectorOne B₁ ι₂ * diracBlock B₁ B₂ = diracSectorOne B₁ ι₂ ^ 2 := by
  rw [diracBlock_def, mul_add, diracSectorOne_mul_diracSectorTwo hB, add_zero, sq]
theorem diracBlock_mul_diracSectorTwo [CommSemiring R] {B₁ : Matrix ι₀ ι₁ R}
    {B₂ : Matrix ι₁ ι₂ R} (hB : B₁ * B₂ = 0) :
    diracBlock B₁ B₂ * diracSectorTwo ι₀ B₂ = diracSectorTwo ι₀ B₂ ^ 2 := by
  rw [diracBlock_def, add_mul, diracSectorOne_mul_diracSectorTwo hB, zero_add, sq]
theorem diracSectorTwo_mul_diracBlock [CommSemiring R] {B₁ : Matrix ι₀ ι₁ R}
    {B₂ : Matrix ι₁ ι₂ R} (hB : B₁ * B₂ = 0) :
    diracSectorTwo ι₀ B₂ * diracBlock B₁ B₂ = diracSectorTwo ι₀ B₂ ^ 2 := by
  rw [diracBlock_def, mul_add, diracSectorTwo_mul_diracSectorOne hB, zero_add, sq]

end ComplexAlgebra

end SymmetryAndAlgebra

/-! ### 2. Orthogonal Hodge and Dirac Decompositions in `EuclideanSpace` -/

section HodgeAndDiracDecomposition

variable {ι₀ ι₁ ι₂ : Type*}

/-- Quadratic form of `L₁`: `⟪L₁ x, x⟫ = ‖B₁ x‖ ^ 2 + ‖B₂ᵀ x‖ ^ 2`. -/
theorem inner_toEuclideanLin_hodgeLaplacianMid_self [Fintype ι₀] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] (B₁ : Matrix ι₀ ι₁ ℝ) (B₂ : Matrix ι₁ ι₂ ℝ) (x : EuclideanSpace ℝ ι₁) :
    ⟪(hodgeLaplacianMid B₁ B₂).toEuclideanLin x, x⟫_ℝ =
      ‖B₁.toEuclideanLin x‖ ^ 2 + ‖B₂ᵀ.toEuclideanLin x‖ ^ 2 := by
  classical
  rw [hodgeLaplacianMid_def, map_add, LinearMap.add_apply, inner_add_left, toEuclideanLin_mul,
    toEuclideanLin_mul, LinearMap.comp_apply, LinearMap.comp_apply,
    toEuclideanLin_transpose_eq_adjoint B₁, LinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
    ← toEuclideanLin_transpose_eq_adjoint B₂, real_inner_self_eq_norm_sq]

theorem ker_toEuclideanLin_hodgeLaplacianZero [Fintype ι₀] [Fintype ι₁] [DecidableEq ι₀]
    (B₁ : Matrix ι₀ ι₁ ℝ) :
    LinearMap.ker (hodgeLaplacianZero B₁).toEuclideanLin = LinearMap.ker B₁ᵀ.toEuclideanLin := by
  classical
  ext x; simp only [LinearMap.mem_ker]
  refine ⟨fun hx ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp ?_), fun hx ↦ ?_⟩
  · rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left,
      ← toEuclideanLin_transpose_eq_adjoint, Matrix.transpose_transpose, ← LinearMap.comp_apply,
      ← toEuclideanLin_mul, ← hodgeLaplacianZero_def, hx, inner_zero_left]
  · rw [hodgeLaplacianZero_def, toEuclideanLin_mul, LinearMap.comp_apply, hx, map_zero]

theorem ker_toEuclideanLin_hodgeLaplacianMid [Fintype ι₀] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] (B₁ : Matrix ι₀ ι₁ ℝ) (B₂ : Matrix ι₁ ι₂ ℝ) :
    LinearMap.ker (hodgeLaplacianMid B₁ B₂).toEuclideanLin =
      LinearMap.ker B₁.toEuclideanLin ⊓ LinearMap.ker B₂ᵀ.toEuclideanLin := by
  classical
  ext x; simp only [Submodule.mem_inf, LinearMap.mem_ker]
  refine ⟨fun hx ↦ ?_, fun ⟨hx₁, hx₂⟩ ↦ by
    rw [hodgeLaplacianMid_def, map_add, LinearMap.add_apply, toEuclideanLin_mul,
      toEuclideanLin_mul, LinearMap.comp_apply, LinearMap.comp_apply, hx₁, hx₂, map_zero,
      map_zero, add_zero]⟩
  have hsum := inner_toEuclideanLin_hodgeLaplacianMid_self B₁ B₂ x
  rw [hx, inner_zero_left] at hsum
  have ha := sq_nonneg ‖B₁.toEuclideanLin x‖; have hb := sq_nonneg ‖B₂ᵀ.toEuclideanLin x‖
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))⟩

theorem ker_toEuclideanLin_hodgeLaplacianTop [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (B₂ : Matrix ι₁ ι₂ ℝ) :
    LinearMap.ker (hodgeLaplacianTop B₂).toEuclideanLin = LinearMap.ker B₂.toEuclideanLin := by
  classical
  ext x; simp only [LinearMap.mem_ker]
  refine ⟨fun hx ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp ?_), fun hx ↦ ?_⟩
  · rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left,
      ← toEuclideanLin_transpose_eq_adjoint, ← LinearMap.comp_apply, ← toEuclideanLin_mul,
      ← hodgeLaplacianTop_def, hx, inner_zero_left]
  · rw [hodgeLaplacianTop_def, toEuclideanLin_mul, LinearMap.comp_apply, hx, map_zero]

theorem ker_toEuclideanLin_hodgeLaplacianMid_eq_orthogonal_inf [Fintype ι₀] [Fintype ι₁]
    [Fintype ι₂] [DecidableEq ι₀] [DecidableEq ι₁] [DecidableEq ι₂]
    (B₁ : Matrix ι₀ ι₁ ℝ) (B₂ : Matrix ι₁ ι₂ ℝ) :
    LinearMap.ker (hodgeLaplacianMid B₁ B₂).toEuclideanLin =
      (LinearMap.range B₁ᵀ.toEuclideanLin)ᗮ ⊓ (LinearMap.range B₂.toEuclideanLin)ᗮ := by
  rw [ker_toEuclideanLin_hodgeLaplacianMid, LinearMap.orthogonal_range,
    LinearMap.orthogonal_range, ← toEuclideanLin_transpose_eq_adjoint,
    ← toEuclideanLin_transpose_eq_adjoint, Matrix.transpose_transpose]

theorem range_toEuclideanLin_le_ker_toEuclideanLin [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    [DecidableEq ι₂] {B₁ : Matrix ι₀ ι₁ ℝ} {B₂ : Matrix ι₁ ι₂ ℝ} (hB : B₁ * B₂ = 0) :
    LinearMap.range B₂.toEuclideanLin ≤ LinearMap.ker B₁.toEuclideanLin := by
  rintro _ ⟨y, rfl⟩; rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← toEuclideanLin_mul, hB,
    map_zero, LinearMap.zero_apply]

theorem isOrtho_range_toEuclideanLin_transpose_range_toEuclideanLin [Fintype ι₀] [Fintype ι₁]
    [Fintype ι₂] [DecidableEq ι₀] [DecidableEq ι₂] {B₁ : Matrix ι₀ ι₁ ℝ}
    {B₂ : Matrix ι₁ ι₂ ℝ} (hB : B₁ * B₂ = 0) :
    LinearMap.range B₁ᵀ.toEuclideanLin ⟂ LinearMap.range B₂.toEuclideanLin :=
  isOrtho_range_of_mul_eq_zero hB

theorem isOrtho_range_toEuclideanLin_transpose_ker_hodgeLaplacianMid [Fintype ι₀] [Fintype ι₁]
    [Fintype ι₂] [DecidableEq ι₀] [DecidableEq ι₁] (B₁ : Matrix ι₀ ι₁ ℝ) (B₂ : Matrix ι₁ ι₂ ℝ) :
    LinearMap.range B₁ᵀ.toEuclideanLin ⟂
      LinearMap.ker (hodgeLaplacianMid B₁ B₂).toEuclideanLin := by
  classical rw [Submodule.isOrtho_comm, Submodule.isOrtho_iff_le,
    ker_toEuclideanLin_hodgeLaplacianMid_eq_orthogonal_inf]; exact inf_le_left
theorem isOrtho_range_toEuclideanLin_ker_hodgeLaplacianMid [Fintype ι₀] [Fintype ι₁]
    [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] (B₁ : Matrix ι₀ ι₁ ℝ) (B₂ : Matrix ι₁ ι₂ ℝ) :
    LinearMap.range B₂.toEuclideanLin ⟂
      LinearMap.ker (hodgeLaplacianMid B₁ B₂).toEuclideanLin := by
  classical rw [Submodule.isOrtho_comm, Submodule.isOrtho_iff_le,
    ker_toEuclideanLin_hodgeLaplacianMid_eq_orthogonal_inf]; exact inf_le_right

section HodgeAndDiracSpan

variable [Fintype ι₀] [Fintype ι₁] [Fintype ι₂]
variable [DecidableEq ι₀] [DecidableEq ι₁] [DecidableEq ι₂]

private lemma toEuclideanLin_diracSectorOne_apply (B₁ : Matrix ι₀ ι₁ ℝ)
    (x : EuclideanSpace ℝ (ι₀ ⊕ ι₁ ⊕ ι₂)) :
    (diracSectorOne B₁ ι₂).toEuclideanLin x = WithLp.toLp 2 (Sum.elim
      (B₁.toEuclideanLin (WithLp.toLp 2 fun j ↦ x.ofLp (Sum.inr (Sum.inl j)))).ofLp
      (Sum.elim (B₁ᵀ.toEuclideanLin (WithLp.toLp 2 fun i ↦ x.ofLp (Sum.inl i))).ofLp
        (0 : ι₂ → ℝ))) := by
  ext (i | j | k) <;> simp [toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type]
private lemma toEuclideanLin_diracSectorTwo_apply (B₂ : Matrix ι₁ ι₂ ℝ)
    (x : EuclideanSpace ℝ (ι₀ ⊕ ι₁ ⊕ ι₂)) :
    (diracSectorTwo ι₀ B₂).toEuclideanLin x = WithLp.toLp 2 (Sum.elim (0 : ι₀ → ℝ) (Sum.elim
      (B₂.toEuclideanLin (WithLp.toLp 2 fun k ↦ x.ofLp (Sum.inr (Sum.inr k)))).ofLp
      (B₂ᵀ.toEuclideanLin (WithLp.toLp 2 fun j ↦ x.ofLp (Sum.inr (Sum.inl j)))).ofLp)) := by
  ext (i | j | k) <;> simp [toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type]

/-- Total three-way Hodge span on `EuclideanSpace ℝ ι₁`: `im(B₁ᵀ) ⊔ im(B₂) ⊔ ker(L₁) = ⊤`. -/
theorem sup_hodge_subspaces_eq_top (B₁ : Matrix ι₀ ι₁ ℝ) (B₂ : Matrix ι₁ ι₂ ℝ) :
    LinearMap.range B₁ᵀ.toEuclideanLin ⊔ LinearMap.range B₂.toEuclideanLin ⊔
      LinearMap.ker (hodgeLaplacianMid B₁ B₂).toEuclideanLin = ⊤ := by
  rw [ker_toEuclideanLin_hodgeLaplacianMid_eq_orthogonal_inf, ← submodule_orthogonal_sup]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

/-- **Unique orthogonal Hodge decomposition** on `EuclideanSpace ℝ ι₁`. -/
theorem existsUnique_hodge_decomposition {B₁ : Matrix ι₀ ι₁ ℝ} {B₂ : Matrix ι₁ ι₂ ℝ}
    (hB : B₁ * B₂ = 0) (x : EuclideanSpace ℝ ι₁) :
    ∃! t : LinearMap.range B₁ᵀ.toEuclideanLin × LinearMap.range B₂.toEuclideanLin ×
      LinearMap.ker (hodgeLaplacianMid B₁ B₂).toEuclideanLin, x = (t.1 : EuclideanSpace ℝ ι₁) +
        (t.2.1 : EuclideanSpace ℝ ι₁) + (t.2.2 : EuclideanSpace ℝ ι₁) :=
  existsUnique_three_ortho_decomposition
    (isOrtho_range_toEuclideanLin_transpose_range_toEuclideanLin hB)
    (isOrtho_range_toEuclideanLin_transpose_ker_hodgeLaplacianMid B₁ B₂)
    (isOrtho_range_toEuclideanLin_ker_hodgeLaplacianMid B₁ B₂)
    (sup_hodge_subspaces_eq_top B₁ B₂) x

theorem norm_sq_eq_add_of_hodge_decomposition {B₁ : Matrix ι₀ ι₁ ℝ} {B₂ : Matrix ι₁ ι₂ ℝ}
    (hB : B₁ * B₂ = 0) {x₁ x₂ xh : EuclideanSpace ℝ ι₁}
    (hx₁ : x₁ ∈ LinearMap.range B₁ᵀ.toEuclideanLin)
    (hx₂ : x₂ ∈ LinearMap.range B₂.toEuclideanLin)
    (hxh : xh ∈ LinearMap.ker (hodgeLaplacianMid B₁ B₂).toEuclideanLin) :
    ‖x₁ + x₂ + xh‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 + ‖xh‖ ^ 2 :=
  norm_sq_add_three_of_ortho
    ((isOrtho_range_toEuclideanLin_transpose_range_toEuclideanLin hB).inner_eq hx₁ hx₂)
    ((isOrtho_range_toEuclideanLin_transpose_ker_hodgeLaplacianMid B₁ B₂).inner_eq hx₁ hxh)
    ((isOrtho_range_toEuclideanLin_ker_hodgeLaplacianMid B₁ B₂).inner_eq hx₂ hxh)

theorem isOrtho_range_diracSectorOne_range_diracSectorTwo {B₁ : Matrix ι₀ ι₁ ℝ}
    {B₂ : Matrix ι₁ ι₂ ℝ} (hB : B₁ * B₂ = 0) :
    LinearMap.range (diracSectorOne B₁ ι₂).toEuclideanLin ⟂
      LinearMap.range (diracSectorTwo ι₀ B₂).toEuclideanLin :=
  isOrtho_pair_of_symm_mul_zero (diracSectorOne_transpose B₁ ι₂)
    (diracSectorOne_mul_diracSectorTwo hB)

theorem norm_sq_toEuclideanLin_diracBlock {B₁ : Matrix ι₀ ι₁ ℝ} {B₂ : Matrix ι₁ ι₂ ℝ}
    (hB : B₁ * B₂ = 0) (x : EuclideanSpace ℝ (ι₀ ⊕ ι₁ ⊕ ι₂)) :
    ‖(diracBlock B₁ B₂).toEuclideanLin x‖ ^ 2 =
      ‖(diracSectorOne B₁ ι₂).toEuclideanLin x‖ ^ 2 +
        ‖(diracSectorTwo ι₀ B₂).toEuclideanLin x‖ ^ 2 := by
  rw [diracBlock_def, map_add, LinearMap.add_apply, norm_add_sq_real,
    (isOrtho_range_diracSectorOne_range_diracSectorTwo hB).inner_eq
      (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ x), mul_zero, add_zero]

theorem ker_toEuclideanLin_diracBlock {B₁ : Matrix ι₀ ι₁ ℝ} {B₂ : Matrix ι₁ ι₂ ℝ}
    (hB : B₁ * B₂ = 0) :
    LinearMap.ker (diracBlock B₁ B₂).toEuclideanLin =
      LinearMap.ker (diracSectorOne B₁ ι₂).toEuclideanLin ⊓
        LinearMap.ker (diracSectorTwo ι₀ B₂).toEuclideanLin :=
  ker_add_eq_inf_of_ortho (isOrtho_range_diracSectorOne_range_diracSectorTwo hB)
theorem ker_toEuclideanLin_diracBlock_eq_orthogonal_inf {B₁ : Matrix ι₀ ι₁ ℝ}
    {B₂ : Matrix ι₁ ι₂ ℝ} (hB : B₁ * B₂ = 0) :
    LinearMap.ker (diracBlock B₁ B₂).toEuclideanLin =
      (LinearMap.range (diracSectorOne B₁ ι₂).toEuclideanLin)ᗮ ⊓
        (LinearMap.range (diracSectorTwo ι₀ B₂).toEuclideanLin)ᗮ :=
  ker_add_eq_orthogonal_inf_of_symm (diracSectorOne_transpose B₁ ι₂)
    (diracSectorTwo_transpose ι₀ B₂) (diracSectorOne_mul_diracSectorTwo hB)

theorem isOrtho_range_diracSectorOne_ker_diracBlock {B₁ : Matrix ι₀ ι₁ ℝ}
    {B₂ : Matrix ι₁ ι₂ ℝ} (hB : B₁ * B₂ = 0) :
    LinearMap.range (diracSectorOne B₁ ι₂).toEuclideanLin ⟂
      LinearMap.ker (diracBlock B₁ B₂).toEuclideanLin := by
  rw [Submodule.isOrtho_comm, Submodule.isOrtho_iff_le,
    ker_toEuclideanLin_diracBlock_eq_orthogonal_inf hB]; exact inf_le_left
theorem isOrtho_range_diracSectorTwo_ker_diracBlock {B₁ : Matrix ι₀ ι₁ ℝ}
    {B₂ : Matrix ι₁ ι₂ ℝ} (hB : B₁ * B₂ = 0) :
    LinearMap.range (diracSectorTwo ι₀ B₂).toEuclideanLin ⟂
      LinearMap.ker (diracBlock B₁ B₂).toEuclideanLin := by
  rw [Submodule.isOrtho_comm, Submodule.isOrtho_iff_le,
    ker_toEuclideanLin_diracBlock_eq_orthogonal_inf hB]; exact inf_le_right

theorem range_diracBlock_eq_sup {B₁ : Matrix ι₀ ι₁ ℝ} {B₂ : Matrix ι₁ ι₂ ℝ} (hB : B₁ * B₂ = 0) :
    LinearMap.range (diracBlock B₁ B₂).toEuclideanLin =
      LinearMap.range (diracSectorOne B₁ ι₂).toEuclideanLin ⊔
        LinearMap.range (diracSectorTwo ι₀ B₂).toEuclideanLin := by
  have horth : (LinearMap.range (diracBlock B₁ B₂).toEuclideanLin)ᗮ =
      (LinearMap.range (diracSectorOne B₁ ι₂).toEuclideanLin ⊔
        LinearMap.range (diracSectorTwo ι₀ B₂).toEuclideanLin)ᗮ := by
    rw [LinearMap.orthogonal_range,
      toEuclideanLin_isSelfAdjoint_of_isSymm (diracBlock_transpose _ _),
      ker_toEuclideanLin_diracBlock_eq_orthogonal_inf hB, submodule_orthogonal_sup]
  simpa only [Submodule.orthogonal_orthogonal] using congrArg Submodule.orthogonal horth

theorem sup_dirac_subspaces_eq_top {B₁ : Matrix ι₀ ι₁ ℝ} {B₂ : Matrix ι₁ ι₂ ℝ}
    (hB : B₁ * B₂ = 0) :
    LinearMap.range (diracSectorOne B₁ ι₂).toEuclideanLin ⊔
      LinearMap.range (diracSectorTwo ι₀ B₂).toEuclideanLin ⊔
      LinearMap.ker (diracBlock B₁ B₂).toEuclideanLin = ⊤ := by
  rw [ker_toEuclideanLin_diracBlock_eq_orthogonal_inf hB, ← submodule_orthogonal_sup]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

/-- **Unique orthogonal Dirac decomposition** on `EuclideanSpace ℝ (ι₀ ⊕ ι₁ ⊕ ι₂)`. -/
theorem existsUnique_dirac_decomposition {B₁ : Matrix ι₀ ι₁ ℝ} {B₂ : Matrix ι₁ ι₂ ℝ}
    (hB : B₁ * B₂ = 0) (x : EuclideanSpace ℝ (ι₀ ⊕ ι₁ ⊕ ι₂)) :
    ∃! t : LinearMap.range (diracSectorOne B₁ ι₂).toEuclideanLin ×
      LinearMap.range (diracSectorTwo ι₀ B₂).toEuclideanLin ×
      LinearMap.ker (diracBlock B₁ B₂).toEuclideanLin,
      x = (t.1 : EuclideanSpace ℝ (ι₀ ⊕ ι₁ ⊕ ι₂)) + (t.2.1 : EuclideanSpace ℝ (ι₀ ⊕ ι₁ ⊕ ι₂)) +
        (t.2.2 : EuclideanSpace ℝ (ι₀ ⊕ ι₁ ⊕ ι₂)) :=
  existsUnique_three_ortho_of_symm (diracSectorOne_transpose B₁ ι₂)
    (diracSectorTwo_transpose ι₀ B₂) (diracSectorOne_mul_diracSectorTwo hB) x

theorem norm_sq_eq_add_of_dirac_decomposition {B₁ : Matrix ι₀ ι₁ ℝ} {B₂ : Matrix ι₁ ι₂ ℝ}
    (hB : B₁ * B₂ = 0) {x₁ x₂ xh : EuclideanSpace ℝ (ι₀ ⊕ ι₁ ⊕ ι₂)}
    (hx₁ : x₁ ∈ LinearMap.range (diracSectorOne B₁ ι₂).toEuclideanLin)
    (hx₂ : x₂ ∈ LinearMap.range (diracSectorTwo ι₀ B₂).toEuclideanLin)
    (hxh : xh ∈ LinearMap.ker (diracBlock B₁ B₂).toEuclideanLin) :
    ‖x₁ + x₂ + xh‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 + ‖xh‖ ^ 2 :=
  norm_sq_add_three_of_ortho
    ((isOrtho_range_diracSectorOne_range_diracSectorTwo hB).inner_eq hx₁ hx₂)
    ((isOrtho_range_diracSectorOne_ker_diracBlock hB).inner_eq hx₁ hxh)
    ((isOrtho_range_diracSectorTwo_ker_diracBlock hB).inner_eq hx₂ hxh)

/-- Blockwise characterization of `ker(D)` via `ker(L₀)`, `ker(L₁)`, and `ker(L₂)`. -/
theorem mem_ker_toEuclideanLin_diracBlock_iff {B₁ : Matrix ι₀ ι₁ ℝ} {B₂ : Matrix ι₁ ι₂ ℝ}
    (hB : B₁ * B₂ = 0) (z : EuclideanSpace ℝ (ι₀ ⊕ ι₁ ⊕ ι₂)) :
    z ∈ LinearMap.ker (diracBlock B₁ B₂).toEuclideanLin ↔
      (WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inl i)) ∈
          LinearMap.ker (hodgeLaplacianZero B₁).toEuclideanLin) ∧
        (WithLp.toLp 2 (fun j ↦ z.ofLp (Sum.inr (Sum.inl j))) ∈
          LinearMap.ker (hodgeLaplacianMid B₁ B₂).toEuclideanLin) ∧
        (WithLp.toLp 2 (fun k ↦ z.ofLp (Sum.inr (Sum.inr k))) ∈
          LinearMap.ker (hodgeLaplacianTop B₂).toEuclideanLin) := by
  let z₀ : EuclideanSpace ℝ ι₀ := WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inl i))
  let z₁ : EuclideanSpace ℝ ι₁ := WithLp.toLp 2 (fun j ↦ z.ofLp (Sum.inr (Sum.inl j)))
  let z₂ : EuclideanSpace ℝ ι₂ := WithLp.toLp 2 (fun k ↦ z.ofLp (Sum.inr (Sum.inr k)))
  have h1 : (diracSectorOne B₁ ι₂).toEuclideanLin z = 0 ↔
      B₁.toEuclideanLin z₁ = 0 ∧ B₁ᵀ.toEuclideanLin z₀ = 0 := by
    rw [toEuclideanLin_diracSectorOne_apply]
    refine ⟨fun hz ↦ ⟨PiLp.ext fun i ↦ congrFun (congrArg WithLp.ofLp hz) (.inl i),
      PiLp.ext fun j ↦ congrFun (congrArg WithLp.ofLp hz) (.inr (.inl j))⟩, fun ⟨h₁, h₀⟩ ↦ ?_⟩
    ext (i | j | k); exacts [congrArg (·.ofLp i) h₁, congrArg (·.ofLp j) h₀, rfl]
  have h2 : (diracSectorTwo ι₀ B₂).toEuclideanLin z = 0 ↔
      B₂.toEuclideanLin z₂ = 0 ∧ B₂ᵀ.toEuclideanLin z₁ = 0 := by
    rw [toEuclideanLin_diracSectorTwo_apply]
    refine ⟨fun hz ↦ ⟨PiLp.ext fun j ↦ congrFun (congrArg WithLp.ofLp hz) (.inr (.inl j)),
      PiLp.ext fun k ↦ congrFun (congrArg WithLp.ofLp hz) (.inr (.inr k))⟩, fun ⟨h₂, h₁⟩ ↦ ?_⟩
    ext (i | j | k); exacts [rfl, congrArg (·.ofLp j) h₂, congrArg (·.ofLp k) h₁]
  rw [ker_toEuclideanLin_diracBlock hB, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker,
    h1, h2, ker_toEuclideanLin_hodgeLaplacianZero, ker_toEuclideanLin_hodgeLaplacianMid,
    ker_toEuclideanLin_hodgeLaplacianTop, Submodule.mem_inf, LinearMap.mem_ker,
    LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.mem_ker]; tauto

/-- Exact dimension formula for the first Dirac sector: `dim(im D₁) = 2 * rank(B₁)`. -/
theorem finrank_range_toEuclideanLin_diracSectorOne (B₁ : Matrix ι₀ ι₁ ℝ) :
    Module.finrank ℝ (LinearMap.range (diracSectorOne B₁ ι₂).toEuclideanLin) = 2 * B₁.rank := by
  let e : LinearMap.range (diracSectorOne B₁ ι₂).toEuclideanLin ≃ₗ[ℝ]
      LinearMap.range B₁.toEuclideanLin × LinearMap.range B₁ᵀ.toEuclideanLin :=
    { toFun := fun ⟨y, hy⟩ ↦
        (⟨WithLp.toLp 2 (fun i ↦ y.ofLp (Sum.inl i)), by
            rcases hy with ⟨x, rfl⟩; rw [toEuclideanLin_diracSectorOne_apply]; exact ⟨_, rfl⟩⟩,
         ⟨WithLp.toLp 2 (fun j ↦ y.ofLp (Sum.inr (Sum.inl j))), by
            rcases hy with ⟨x, rfl⟩; rw [toEuclideanLin_diracSectorOne_apply]; exact ⟨_, rfl⟩⟩)
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ rfl, map_smul' := fun _ ⟨_, _⟩ ↦ rfl
      invFun := fun ⟨y₀, y₁⟩ ↦
        ⟨WithLp.toLp 2 (Sum.elim y₀.1.ofLp (Sum.elim y₁.1.ofLp (0 : ι₂ → ℝ))), by
          rcases y₀.2 with ⟨x₁, hx₁⟩; rcases y₁.2 with ⟨x₀, hx₀⟩
          refine ⟨WithLp.toLp 2 (Sum.elim x₀.ofLp (Sum.elim x₁.ofLp 0)), ?_⟩
          rw [toEuclideanLin_diracSectorOne_apply]; ext (i | j | k)
          exacts [congrArg (·.ofLp i) hx₁, congrArg (·.ofLp j) hx₀, rfl]⟩
      left_inv := fun ⟨_, ⟨x, rfl⟩⟩ ↦ Subtype.ext <| by
        dsimp only; ext (i | j | k)
        exacts [rfl, rfl, by rw [toEuclideanLin_diracSectorOne_apply]; rfl]
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_prod, ← Matrix.rank_eq_finrank_range_toEuclideanLin B₁,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin B₁ᵀ, Matrix.rank_transpose, two_mul]

/-- Exact dimension formula for the second Dirac sector: `dim(im D₂) = 2 * rank(B₂)`. -/
theorem finrank_range_toEuclideanLin_diracSectorTwo (B₂ : Matrix ι₁ ι₂ ℝ) :
    Module.finrank ℝ (LinearMap.range (diracSectorTwo ι₀ B₂).toEuclideanLin) = 2 * B₂.rank := by
  let e : LinearMap.range (diracSectorTwo ι₀ B₂).toEuclideanLin ≃ₗ[ℝ]
      LinearMap.range B₂.toEuclideanLin × LinearMap.range B₂ᵀ.toEuclideanLin :=
    { toFun := fun ⟨y, hy⟩ ↦
        (⟨WithLp.toLp 2 (fun j ↦ y.ofLp (Sum.inr (Sum.inl j))), by
            rcases hy with ⟨x, rfl⟩; rw [toEuclideanLin_diracSectorTwo_apply]; exact ⟨_, rfl⟩⟩,
         ⟨WithLp.toLp 2 (fun k ↦ y.ofLp (Sum.inr (Sum.inr k))), by
            rcases hy with ⟨x, rfl⟩; rw [toEuclideanLin_diracSectorTwo_apply]; exact ⟨_, rfl⟩⟩)
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ rfl, map_smul' := fun _ ⟨_, _⟩ ↦ rfl
      invFun := fun ⟨y₁, y₂⟩ ↦
        ⟨WithLp.toLp 2 (Sum.elim (0 : ι₀ → ℝ) (Sum.elim y₁.1.ofLp y₂.1.ofLp)), by
          rcases y₁.2 with ⟨x₂, hx₂⟩; rcases y₂.2 with ⟨x₁, hx₁⟩
          refine ⟨WithLp.toLp 2 (Sum.elim 0 (Sum.elim x₁.ofLp x₂.ofLp)), ?_⟩
          rw [toEuclideanLin_diracSectorTwo_apply]; ext (i | j | k)
          exacts [rfl, congrArg (·.ofLp j) hx₂, congrArg (·.ofLp k) hx₁]⟩
      left_inv := fun ⟨_, ⟨x, rfl⟩⟩ ↦ Subtype.ext <| by
        dsimp only; ext (i | j | k)
        exacts [by rw [toEuclideanLin_diracSectorTwo_apply]; rfl, rfl, rfl]
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_prod, ← Matrix.rank_eq_finrank_range_toEuclideanLin B₂,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin B₂ᵀ, Matrix.rank_transpose, two_mul]

end HodgeAndDiracSpan

end HodgeAndDiracDecomposition

/-! ### 3. Kronecker Invariant-Subspace Decoupling -/

section KroneckerDecoupling

variable {ι₀ ι₁ ι₂ ιd R : Type*}

/-- Canonical bijection `(ι₀ ⊕ ι₁ ⊕ ι₂) × ιd ≃ (ι₀ × ιd) ⊕ (ι₁ × ιd) ⊕ (ι₂ × ιd)`. -/
def sumProdThreeEquiv (ι₀ ι₁ ι₂ ιd : Type*) :
    (ι₀ ⊕ ι₁ ⊕ ι₂) × ιd ≃ (ι₀ × ιd) ⊕ (ι₁ × ιd) ⊕ (ι₂ × ιd) :=
  (Equiv.sumProdDistrib ι₀ (ι₁ ⊕ ι₂) ιd).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumProdDistrib ι₁ ι₂ ιd))
theorem sumProdThreeEquiv_def (ι₀ ι₁ ι₂ ιd : Type*) :
    sumProdThreeEquiv ι₀ ι₁ ι₂ ιd = (Equiv.sumProdDistrib ι₀ (ι₁ ⊕ ι₂) ιd).trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.sumProdDistrib ι₁ ι₂ ιd)) := by rfl
@[simp, grind =] theorem sumProdThreeEquiv_apply_inl (i : ι₀) (r : ιd) :
    sumProdThreeEquiv ι₀ ι₁ ι₂ ιd (Sum.inl i, r) = Sum.inl (i, r) := by rfl
@[simp, grind =] theorem sumProdThreeEquiv_apply_inr_inl (i : ι₁) (r : ιd) :
    sumProdThreeEquiv ι₀ ι₁ ι₂ ιd (Sum.inr (Sum.inl i), r) = Sum.inr (Sum.inl (i, r)) := by rfl
@[simp, grind =] theorem sumProdThreeEquiv_apply_inr_inr (i : ι₂) (r : ιd) :
    sumProdThreeEquiv ι₀ ι₁ ι₂ ιd (Sum.inr (Sum.inr i), r) = Sum.inr (Sum.inr (i, r)) := by rfl
@[simp, grind =] theorem sumProdThreeEquiv_symm_apply_inl (p : ι₀ × ιd) :
    (sumProdThreeEquiv ι₀ ι₁ ι₂ ιd).symm (Sum.inl p) = (Sum.inl p.1, p.2) := by rfl
@[simp, grind =] theorem sumProdThreeEquiv_symm_apply_inr_inl (p : ι₁ × ιd) :
    (sumProdThreeEquiv ι₀ ι₁ ι₂ ιd).symm (Sum.inr (Sum.inl p)) =
      (Sum.inr (Sum.inl p.1), p.2) := by rfl
@[simp, grind =] theorem sumProdThreeEquiv_symm_apply_inr_inr (p : ι₂ × ιd) :
    (sumProdThreeEquiv ι₀ ι₁ ι₂ ιd).symm (Sum.inr (Sum.inr p)) =
      (Sum.inr (Sum.inr p.1), p.2) := by rfl

/-- Block-diagonal Kronecker operator `diag(I_{ι₀} ⊗ J, I_{ι₁} ⊗ J, I_{ι₂} ⊗ J)`. -/
def kroneckerBlockDiag (ι₀ ι₁ ι₂ : Type*) [DecidableEq ι₀] [DecidableEq ι₁] [DecidableEq ι₂]
    [MulZeroOneClass R] (J : Matrix ιd ιd R) :
    Matrix ((ι₀ × ιd) ⊕ (ι₁ × ιd) ⊕ (ι₂ × ιd)) ((ι₀ × ιd) ⊕ (ι₁ × ιd) ⊕ (ι₂ × ιd)) R :=
  Matrix.fromBlocks ((1 : Matrix ι₀ ι₀ R) ⊗ₖ J) 0 0
    (Matrix.fromBlocks ((1 : Matrix ι₁ ι₁ R) ⊗ₖ J) 0 0 ((1 : Matrix ι₂ ι₂ R) ⊗ₖ J))
theorem kroneckerBlockDiag_def (ι₀ ι₁ ι₂ : Type*) [DecidableEq ι₀] [DecidableEq ι₁]
    [DecidableEq ι₂] [MulZeroOneClass R] (J : Matrix ιd ιd R) :
    kroneckerBlockDiag ι₀ ι₁ ι₂ J = Matrix.fromBlocks ((1 : Matrix ι₀ ι₀ R) ⊗ₖ J) 0 0
      (Matrix.fromBlocks ((1 : Matrix ι₁ ι₁ R) ⊗ₖ J) 0 0 ((1 : Matrix ι₂ ι₂ R) ⊗ₖ J)) := by rfl
@[simp, grind =] theorem kroneckerBlockDiag_apply_inl_inl [DecidableEq ι₀] [DecidableEq ι₁]
    [DecidableEq ι₂] [MulZeroOneClass R] (J : Matrix ιd ιd R) (i j : ι₀) (r s : ιd) :
    kroneckerBlockDiag ι₀ ι₁ ι₂ J (Sum.inl (i, r)) (Sum.inl (j, s)) =
      if i = j then J r s else 0 := by simp [kroneckerBlockDiag_def, Matrix.one_apply]
@[simp, grind =] theorem kroneckerBlockDiag_apply_inr_inl_inr_inl [DecidableEq ι₀]
    [DecidableEq ι₁] [DecidableEq ι₂] [MulZeroOneClass R] (J : Matrix ιd ιd R)
    (i j : ι₁) (r s : ιd) :
    kroneckerBlockDiag ι₀ ι₁ ι₂ J (Sum.inr (Sum.inl (i, r))) (Sum.inr (Sum.inl (j, s))) =
      if i = j then J r s else 0 := by simp [kroneckerBlockDiag_def, Matrix.one_apply]
@[simp, grind =] theorem kroneckerBlockDiag_apply_inr_inr_inr_inr [DecidableEq ι₀]
    [DecidableEq ι₁] [DecidableEq ι₂] [MulZeroOneClass R] (J : Matrix ιd ιd R)
    (i j : ι₂) (r s : ιd) :
    kroneckerBlockDiag ι₀ ι₁ ι₂ J (Sum.inr (Sum.inr (i, r))) (Sum.inr (Sum.inr (j, s))) =
      if i = j then J r s else 0 := by simp [kroneckerBlockDiag_def, Matrix.one_apply]

theorem reindex_diracSectorOne_kronecker_one [MulZeroOneClass R] [DecidableEq ιd]
    (B₁ : Matrix ι₀ ι₁ R) :
    Matrix.reindex (sumProdThreeEquiv ι₀ ι₁ ι₂ ιd) (sumProdThreeEquiv ι₀ ι₁ ι₂ ιd)
        (diracSectorOne B₁ ι₂ ⊗ₖ (1 : Matrix ιd ιd R)) =
      diracSectorOne (B₁ ⊗ₖ (1 : Matrix ιd ιd R)) (ι₂ × ιd) := by
  ext (⟨i₀, r⟩ | ⟨i₁, r⟩ | ⟨i₂, r⟩) (⟨j₀, s⟩ | ⟨j₁, s⟩ | ⟨j₂, s⟩) <;>
    simp [Matrix.one_apply, eq_comm]
theorem reindex_diracSectorTwo_kronecker_one [MulZeroOneClass R] [DecidableEq ιd]
    (B₂ : Matrix ι₁ ι₂ R) :
    Matrix.reindex (sumProdThreeEquiv ι₀ ι₁ ι₂ ιd) (sumProdThreeEquiv ι₀ ι₁ ι₂ ιd)
        (diracSectorTwo ι₀ B₂ ⊗ₖ (1 : Matrix ιd ιd R)) =
      diracSectorTwo (ι₀ × ιd) (B₂ ⊗ₖ (1 : Matrix ιd ιd R)) := by
  ext (⟨i₀, r⟩ | ⟨i₁, r⟩ | ⟨i₂, r⟩) (⟨j₀, s⟩ | ⟨j₁, s⟩ | ⟨j₂, s⟩) <;>
    simp [Matrix.one_apply, eq_comm]
theorem reindex_diracBlock_kronecker_one [Semiring R] [DecidableEq ιd]
    (B₁ : Matrix ι₀ ι₁ R) (B₂ : Matrix ι₁ ι₂ R) :
    Matrix.reindex (sumProdThreeEquiv ι₀ ι₁ ι₂ ιd) (sumProdThreeEquiv ι₀ ι₁ ι₂ ιd)
        (diracBlock B₁ B₂ ⊗ₖ (1 : Matrix ιd ιd R)) =
      diracBlock (B₁ ⊗ₖ (1 : Matrix ιd ιd R)) (B₂ ⊗ₖ (1 : Matrix ιd ιd R)) := by
  ext (⟨i₀, r⟩ | ⟨i₁, r⟩ | ⟨i₂, r⟩) (⟨j₀, s⟩ | ⟨j₁, s⟩ | ⟨j₂, s⟩) <;>
    simp [diracBlock_def, Matrix.add_kronecker, Matrix.one_apply, eq_comm]
theorem reindex_one_kronecker [DecidableEq ι₀] [DecidableEq ι₁] [DecidableEq ι₂]
    [MulZeroOneClass R] (J : Matrix ιd ιd R) :
    Matrix.reindex (sumProdThreeEquiv ι₀ ι₁ ι₂ ιd) (sumProdThreeEquiv ι₀ ι₁ ι₂ ιd)
        ((1 : Matrix (ι₀ ⊕ ι₁ ⊕ ι₂) (ι₀ ⊕ ι₁ ⊕ ι₂) R) ⊗ₖ J) =
      kroneckerBlockDiag ι₀ ι₁ ι₂ J := by
  ext (⟨i₀, r⟩ | ⟨i₁, r⟩ | ⟨i₂, r⟩) (⟨j₀, s⟩ | ⟨j₁, s⟩ | ⟨j₂, s⟩) <;>
    simp [kroneckerBlockDiag_def, Matrix.one_apply]

section KroneckerSectorInvariance

/-- Cochain annihilation is preserved under right Kronecker lifting by `1`. -/
theorem kronecker_one_mul_kronecker_one [Fintype ι₁] [Fintype ιd] [CommSemiring R]
    [DecidableEq ιd] {B₁ : Matrix ι₀ ι₁ R} {B₂ : Matrix ι₁ ι₂ R} (hB : B₁ * B₂ = 0) :
    (B₁ ⊗ₖ (1 : Matrix ιd ιd R)) * (B₂ ⊗ₖ (1 : Matrix ιd ιd R)) = 0 := by
  rw [← Matrix.mul_kronecker_mul, hB, Matrix.zero_kronecker]

private lemma diracSectorOne_kronecker_one_mul_diracSectorTwo [Fintype ι₀] [Fintype ι₁]
    [Fintype ι₂] [Fintype ιd] [DecidableEq ιd] {B₁ : Matrix ι₀ ι₁ ℝ} {B₂ : Matrix ι₁ ι₂ ℝ}
    (hB : B₁ * B₂ = 0) :
    (diracSectorOne B₁ ι₂ ⊗ₖ (1 : Matrix ιd ιd ℝ)) *
        (diracSectorTwo ι₀ B₂ ⊗ₖ (1 : Matrix ιd ιd ℝ)) = 0 := by
  rw [← Matrix.mul_kronecker_mul, diracSectorOne_mul_diracSectorTwo hB, Matrix.zero_kronecker]

variable [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] [Fintype ιd]
variable [DecidableEq ι₀] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ιd]

theorem one_kronecker_mul_diracSectorOne_kronecker_one [CommSemiring R]
    (B₁ : Matrix ι₀ ι₁ R) (J : Matrix ιd ιd R) :
    ((1 : Matrix (ι₀ ⊕ ι₁ ⊕ ι₂) (ι₀ ⊕ ι₁ ⊕ ι₂) R) ⊗ₖ J) *
        (diracSectorOne B₁ ι₂ ⊗ₖ (1 : Matrix ιd ιd R)) = diracSectorOne B₁ ι₂ ⊗ₖ J ∧
    (diracSectorOne B₁ ι₂ ⊗ₖ (1 : Matrix ιd ιd R)) *
        ((1 : Matrix (ι₀ ⊕ ι₁ ⊕ ι₂) (ι₀ ⊕ ι₁ ⊕ ι₂) R) ⊗ₖ J) = diracSectorOne B₁ ι₂ ⊗ₖ J :=
  one_kronecker_mul_kronecker_one_aux (diracSectorOne B₁ ι₂) J
theorem one_kronecker_mul_diracSectorTwo_kronecker_one [CommSemiring R]
    (B₂ : Matrix ι₁ ι₂ R) (J : Matrix ιd ιd R) :
    ((1 : Matrix (ι₀ ⊕ ι₁ ⊕ ι₂) (ι₀ ⊕ ι₁ ⊕ ι₂) R) ⊗ₖ J) *
        (diracSectorTwo ι₀ B₂ ⊗ₖ (1 : Matrix ιd ιd R)) = diracSectorTwo ι₀ B₂ ⊗ₖ J ∧
    (diracSectorTwo ι₀ B₂ ⊗ₖ (1 : Matrix ιd ιd R)) *
        ((1 : Matrix (ι₀ ⊕ ι₁ ⊕ ι₂) (ι₀ ⊕ ι₁ ⊕ ι₂) R) ⊗ₖ J) = diracSectorTwo ι₀ B₂ ⊗ₖ J :=
  one_kronecker_mul_kronecker_one_aux (diracSectorTwo ι₀ B₂) J
theorem one_kronecker_mul_diracBlock_kronecker_one [CommSemiring R]
    (B₁ : Matrix ι₀ ι₁ R) (B₂ : Matrix ι₁ ι₂ R) (J : Matrix ιd ιd R) :
    ((1 : Matrix (ι₀ ⊕ ι₁ ⊕ ι₂) (ι₀ ⊕ ι₁ ⊕ ι₂) R) ⊗ₖ J) *
        (diracBlock B₁ B₂ ⊗ₖ (1 : Matrix ιd ιd R)) = diracBlock B₁ B₂ ⊗ₖ J ∧
    (diracBlock B₁ B₂ ⊗ₖ (1 : Matrix ιd ιd R)) *
        ((1 : Matrix (ι₀ ⊕ ι₁ ⊕ ι₂) (ι₀ ⊕ ι₁ ⊕ ι₂) R) ⊗ₖ J) = diracBlock B₁ B₂ ⊗ₖ J :=
  one_kronecker_mul_kronecker_one_aux (diracBlock B₁ B₂) J

theorem kroneckerBlockDiag_mul_diracSectorOne [CommSemiring R] (B₁ : Matrix ι₀ ι₁ R)
    (J : Matrix ιd ιd R) :
    kroneckerBlockDiag ι₀ ι₁ ι₂ J * diracSectorOne (B₁ ⊗ₖ (1 : Matrix ιd ιd R)) (ι₂ × ιd) =
      diracSectorOne (B₁ ⊗ₖ (1 : Matrix ιd ιd R)) (ι₂ × ιd) * kroneckerBlockDiag ι₀ ι₁ ι₂ J := by
  rw [← reindex_one_kronecker, ← reindex_diracSectorOne_kronecker_one, reindex_mul, reindex_mul,
    (one_kronecker_mul_diracSectorOne_kronecker_one B₁ J).1,
    (one_kronecker_mul_diracSectorOne_kronecker_one B₁ J).2]
theorem kroneckerBlockDiag_mul_diracSectorTwo [CommSemiring R] (B₂ : Matrix ι₁ ι₂ R)
    (J : Matrix ιd ιd R) :
    kroneckerBlockDiag ι₀ ι₁ ι₂ J * diracSectorTwo (ι₀ × ιd) (B₂ ⊗ₖ (1 : Matrix ιd ιd R)) =
      diracSectorTwo (ι₀ × ιd) (B₂ ⊗ₖ (1 : Matrix ιd ιd R)) * kroneckerBlockDiag ι₀ ι₁ ι₂ J := by
  rw [← reindex_one_kronecker, ← reindex_diracSectorTwo_kronecker_one, reindex_mul, reindex_mul,
    (one_kronecker_mul_diracSectorTwo_kronecker_one B₂ J).1,
    (one_kronecker_mul_diracSectorTwo_kronecker_one B₂ J).2]

theorem isOrtho_range_diracSectorOne_kronecker_one_range_diracSectorTwo_kronecker_one
    {B₁ : Matrix ι₀ ι₁ ℝ} {B₂ : Matrix ι₁ ι₂ ℝ} (hB : B₁ * B₂ = 0) :
    LinearMap.range (diracSectorOne B₁ ι₂ ⊗ₖ (1 : Matrix ιd ιd ℝ)).toEuclideanLin ⟂
      LinearMap.range (diracSectorTwo ι₀ B₂ ⊗ₖ (1 : Matrix ιd ιd ℝ)).toEuclideanLin :=
  isOrtho_pair_of_symm_mul_zero
    (by rw [Matrix.transpose_kronecker, diracSectorOne_transpose, Matrix.transpose_one])
    (diracSectorOne_kronecker_one_mul_diracSectorTwo hB)

theorem ker_toEuclideanLin_diracBlock_kronecker_one
    {B₁ : Matrix ι₀ ι₁ ℝ} {B₂ : Matrix ι₁ ι₂ ℝ} (hB : B₁ * B₂ = 0) :
    LinearMap.ker (diracBlock B₁ B₂ ⊗ₖ (1 : Matrix ιd ιd ℝ)).toEuclideanLin =
      LinearMap.ker (diracSectorOne B₁ ι₂ ⊗ₖ (1 : Matrix ιd ιd ℝ)).toEuclideanLin ⊓
        LinearMap.ker (diracSectorTwo ι₀ B₂ ⊗ₖ (1 : Matrix ιd ιd ℝ)).toEuclideanLin := by
  rw [diracBlock_def, Matrix.add_kronecker]
  exact ker_add_eq_inf_of_ortho
    (isOrtho_range_diracSectorOne_kronecker_one_range_diracSectorTwo_kronecker_one hB)

/-- **Unique Kronecker-lifted orthogonal Dirac decomposition** when `B₁ * B₂ = 0`. -/
theorem existsUnique_dirac_kronecker_decomposition
    {B₁ : Matrix ι₀ ι₁ ℝ} {B₂ : Matrix ι₁ ι₂ ℝ} (hB : B₁ * B₂ = 0)
    (x : EuclideanSpace ℝ ((ι₀ ⊕ ι₁ ⊕ ι₂) × ιd)) :
    ∃! t : LinearMap.range (diracSectorOne B₁ ι₂ ⊗ₖ (1 : Matrix ιd ιd ℝ)).toEuclideanLin ×
      LinearMap.range (diracSectorTwo ι₀ B₂ ⊗ₖ (1 : Matrix ιd ιd ℝ)).toEuclideanLin ×
      LinearMap.ker (diracBlock B₁ B₂ ⊗ₖ (1 : Matrix ιd ιd ℝ)).toEuclideanLin,
      x = (t.1 : EuclideanSpace ℝ ((ι₀ ⊕ ι₁ ⊕ ι₂) × ιd)) +
        (t.2.1 : EuclideanSpace ℝ ((ι₀ ⊕ ι₁ ⊕ ι₂) × ιd)) +
        (t.2.2 : EuclideanSpace ℝ ((ι₀ ⊕ ι₁ ⊕ ι₂) × ιd)) := by
  rw [diracBlock_def, Matrix.add_kronecker]
  exact existsUnique_three_ortho_of_symm
    (by rw [Matrix.transpose_kronecker, diracSectorOne_transpose, Matrix.transpose_one])
    (by rw [Matrix.transpose_kronecker, diracSectorTwo_transpose, Matrix.transpose_one])
    (diracSectorOne_kronecker_one_mul_diracSectorTwo hB) x

theorem map_range_diracSectorOne_kronecker_one_le_of_one_kronecker (B₁ : Matrix ι₀ ι₁ ℝ)
    (J : Matrix ιd ιd ℝ) :
    Submodule.map ((1 : Matrix (ι₀ ⊕ ι₁ ⊕ ι₂) (ι₀ ⊕ ι₁ ⊕ ι₂) ℝ) ⊗ₖ J).toEuclideanLin
        (LinearMap.range (diracSectorOne B₁ ι₂ ⊗ₖ (1 : Matrix ιd ιd ℝ)).toEuclideanLin) ≤
      LinearMap.range (diracSectorOne B₁ ι₂ ⊗ₖ (1 : Matrix ιd ιd ℝ)).toEuclideanLin :=
  map_range_le_of_mul_eq ((one_kronecker_mul_diracSectorOne_kronecker_one B₁ J).1.trans
    (one_kronecker_mul_diracSectorOne_kronecker_one B₁ J).2.symm)
theorem map_range_diracSectorOne_kronecker_one_le_of_diracSectorOne_kronecker
    (B₁ : Matrix ι₀ ι₁ ℝ) (J : Matrix ιd ιd ℝ) :
    Submodule.map (diracSectorOne B₁ ι₂ ⊗ₖ J).toEuclideanLin
        (LinearMap.range (diracSectorOne B₁ ι₂ ⊗ₖ (1 : Matrix ιd ιd ℝ)).toEuclideanLin) ≤
      LinearMap.range (diracSectorOne B₁ ι₂ ⊗ₖ (1 : Matrix ιd ιd ℝ)).toEuclideanLin :=
  map_range_le_of_mul_eq (K := diracSectorOne B₁ ι₂ ⊗ₖ J) (by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul])
theorem map_range_diracSectorOne_kronecker_one_of_diracSectorTwo_kronecker
    {B₁ : Matrix ι₀ ι₁ ℝ} {B₂ : Matrix ι₁ ι₂ ℝ} (hB : B₁ * B₂ = 0) (J : Matrix ιd ιd ℝ) :
    Submodule.map (diracSectorTwo ι₀ B₂ ⊗ₖ J).toEuclideanLin
        (LinearMap.range (diracSectorOne B₁ ι₂ ⊗ₖ (1 : Matrix ιd ιd ℝ)).toEuclideanLin) = ⊥ :=
  map_range_eq_bot_of_mul_eq_zero (by
    rw [← Matrix.mul_kronecker_mul, diracSectorTwo_mul_diracSectorOne hB, Matrix.zero_kronecker])

theorem map_range_diracSectorTwo_kronecker_one_le_of_one_kronecker (B₂ : Matrix ι₁ ι₂ ℝ)
    (J : Matrix ιd ιd ℝ) :
    Submodule.map ((1 : Matrix (ι₀ ⊕ ι₁ ⊕ ι₂) (ι₀ ⊕ ι₁ ⊕ ι₂) ℝ) ⊗ₖ J).toEuclideanLin
        (LinearMap.range (diracSectorTwo ι₀ B₂ ⊗ₖ (1 : Matrix ιd ιd ℝ)).toEuclideanLin) ≤
      LinearMap.range (diracSectorTwo ι₀ B₂ ⊗ₖ (1 : Matrix ιd ιd ℝ)).toEuclideanLin :=
  map_range_le_of_mul_eq ((one_kronecker_mul_diracSectorTwo_kronecker_one B₂ J).1.trans
    (one_kronecker_mul_diracSectorTwo_kronecker_one B₂ J).2.symm)
theorem map_range_diracSectorTwo_kronecker_one_le_of_diracSectorTwo_kronecker
    (B₂ : Matrix ι₁ ι₂ ℝ) (J : Matrix ιd ιd ℝ) :
    Submodule.map (diracSectorTwo ι₀ B₂ ⊗ₖ J).toEuclideanLin
        (LinearMap.range (diracSectorTwo ι₀ B₂ ⊗ₖ (1 : Matrix ιd ιd ℝ)).toEuclideanLin) ≤
      LinearMap.range (diracSectorTwo ι₀ B₂ ⊗ₖ (1 : Matrix ιd ιd ℝ)).toEuclideanLin :=
  map_range_le_of_mul_eq (K := diracSectorTwo ι₀ B₂ ⊗ₖ J) (by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul])
theorem map_range_diracSectorTwo_kronecker_one_of_diracSectorOne_kronecker
    {B₁ : Matrix ι₀ ι₁ ℝ} {B₂ : Matrix ι₁ ι₂ ℝ} (hB : B₁ * B₂ = 0) (J : Matrix ιd ιd ℝ) :
    Submodule.map (diracSectorOne B₁ ι₂ ⊗ₖ J).toEuclideanLin
        (LinearMap.range (diracSectorTwo ι₀ B₂ ⊗ₖ (1 : Matrix ιd ιd ℝ)).toEuclideanLin) = ⊥ :=
  map_range_eq_bot_of_mul_eq_zero (by
    rw [← Matrix.mul_kronecker_mul, diracSectorOne_mul_diracSectorTwo hB, Matrix.zero_kronecker])

theorem map_ker_diracBlock_kronecker_one_le_of_one_kronecker (B₁ : Matrix ι₀ ι₁ ℝ)
    (B₂ : Matrix ι₁ ι₂ ℝ) (J : Matrix ιd ιd ℝ) :
    Submodule.map ((1 : Matrix (ι₀ ⊕ ι₁ ⊕ ι₂) (ι₀ ⊕ ι₁ ⊕ ι₂) ℝ) ⊗ₖ J).toEuclideanLin
        (LinearMap.ker (diracBlock B₁ B₂ ⊗ₖ (1 : Matrix ιd ιd ℝ)).toEuclideanLin) ≤
      LinearMap.ker (diracBlock B₁ B₂ ⊗ₖ (1 : Matrix ιd ιd ℝ)).toEuclideanLin :=
  map_ker_le_of_commute ((one_kronecker_mul_diracBlock_kronecker_one B₁ B₂ J).1.trans
    (one_kronecker_mul_diracBlock_kronecker_one B₁ B₂ J).2.symm)
theorem map_ker_diracBlock_kronecker_one_of_diracSector_kronecker
    {B₁ : Matrix ι₀ ι₁ ℝ} {B₂ : Matrix ι₁ ι₂ ℝ} (hB : B₁ * B₂ = 0) (J : Matrix ιd ιd ℝ) :
    Submodule.map (diracSectorOne B₁ ι₂ ⊗ₖ J).toEuclideanLin
        (LinearMap.ker (diracBlock B₁ B₂ ⊗ₖ (1 : Matrix ιd ιd ℝ)).toEuclideanLin) = ⊥ ∧
    Submodule.map (diracSectorTwo ι₀ B₂ ⊗ₖ J).toEuclideanLin
        (LinearMap.ker (diracBlock B₁ B₂ ⊗ₖ (1 : Matrix ιd ιd ℝ)).toEuclideanLin) = ⊥ := by
  have hD₁ := (one_kronecker_mul_diracSectorOne_kronecker_one (ι₂ := ι₂) B₁ J).1.symm
  have hD₂ := (one_kronecker_mul_diracSectorTwo_kronecker_one (ι₀ := ι₀) B₂ J).1.symm
  constructor <;> refine map_ker_eq_bot_of_ker_le_ker fun x hx ↦ ?_
  · rw [ker_toEuclideanLin_diracBlock_kronecker_one hB, Submodule.mem_inf] at hx
    rw [LinearMap.mem_ker, hD₁, toEuclideanLin_mul, LinearMap.comp_apply, hx.1, map_zero]
  · rw [ker_toEuclideanLin_diracBlock_kronecker_one hB, Submodule.mem_inf] at hx
    rw [LinearMap.mem_ker, hD₂, toEuclideanLin_mul, LinearMap.comp_apply, hx.2, map_zero]

/-- Invariance of all three lifted sectors of `diracBlock (B₁ ⊗ₖ 1) (B₂ ⊗ₖ 1)` under
`kroneckerBlockDiag ι₀ ι₁ ι₂ J`. -/
theorem map_dirac_sectors_kroneckerBlockDiag_le (B₁ : Matrix ι₀ ι₁ ℝ) (B₂ : Matrix ι₁ ι₂ ℝ)
    (J : Matrix ιd ιd ℝ) :
    Submodule.map (kroneckerBlockDiag ι₀ ι₁ ι₂ J).toEuclideanLin
        (LinearMap.range (diracSectorOne (B₁ ⊗ₖ (1 : Matrix ιd ιd ℝ)) (ι₂ × ιd)).toEuclideanLin) ≤
      LinearMap.range (diracSectorOne (B₁ ⊗ₖ (1 : Matrix ιd ιd ℝ)) (ι₂ × ιd)).toEuclideanLin ∧
    Submodule.map (kroneckerBlockDiag ι₀ ι₁ ι₂ J).toEuclideanLin
        (LinearMap.range (diracSectorTwo (ι₀ × ιd) (B₂ ⊗ₖ (1 : Matrix ιd ιd ℝ))).toEuclideanLin) ≤
      LinearMap.range (diracSectorTwo (ι₀ × ιd) (B₂ ⊗ₖ (1 : Matrix ιd ιd ℝ))).toEuclideanLin ∧
    Submodule.map (kroneckerBlockDiag ι₀ ι₁ ι₂ J).toEuclideanLin
        (LinearMap.ker (diracBlock (B₁ ⊗ₖ (1 : Matrix ιd ιd ℝ))
          (B₂ ⊗ₖ (1 : Matrix ιd ιd ℝ))).toEuclideanLin) ≤
      LinearMap.ker (diracBlock (B₁ ⊗ₖ (1 : Matrix ιd ιd ℝ))
        (B₂ ⊗ₖ (1 : Matrix ιd ιd ℝ))).toEuclideanLin :=
  ⟨map_range_le_of_mul_eq (K := kroneckerBlockDiag ι₀ ι₁ ι₂ J)
      (kroneckerBlockDiag_mul_diracSectorOne B₁ J),
    map_range_le_of_mul_eq (K := kroneckerBlockDiag ι₀ ι₁ ι₂ J)
      (kroneckerBlockDiag_mul_diracSectorTwo B₂ J),
    map_ker_le_of_commute (by
      rw [diracBlock_def, Matrix.mul_add, Matrix.add_mul,
        kroneckerBlockDiag_mul_diracSectorOne B₁ J, kroneckerBlockDiag_mul_diracSectorTwo B₂ J])⟩

end KroneckerSectorInvariance

end KroneckerDecoupling

/-! ### 4. SVD Modal Decoupling for Rectangular Matrices, Dirac Sectors, and Delay Systems -/

section SVDModalDecoupling

/-- The `2 × 2` chiral swap matrix `[[0, 1], [1, 0]]`. -/
def chiralSwapFinTwo {R : Type*} [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0
theorem chiralSwapFinTwo_def {R : Type*} [Zero R] [One R] :
    (chiralSwapFinTwo : Matrix (Fin 2) (Fin 2) R) =
      Matrix.of fun | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0 := by rfl
@[simp, grind =] theorem chiralSwapFinTwo_zero_zero {R : Type*} [Zero R] [One R] :
    (chiralSwapFinTwo : Matrix (Fin 2) (Fin 2) R) 0 0 = 0 := by rfl
@[simp, grind =] theorem chiralSwapFinTwo_zero_one {R : Type*} [Zero R] [One R] :
    (chiralSwapFinTwo : Matrix (Fin 2) (Fin 2) R) 0 1 = 1 := by rfl
@[simp, grind =] theorem chiralSwapFinTwo_one_zero {R : Type*} [Zero R] [One R] :
    (chiralSwapFinTwo : Matrix (Fin 2) (Fin 2) R) 1 0 = 1 := by rfl
@[simp, grind =] theorem chiralSwapFinTwo_one_one {R : Type*} [Zero R] [One R] :
    (chiralSwapFinTwo : Matrix (Fin 2) (Fin 2) R) 1 1 = 0 := by rfl
private lemma chiralSwapFinTwo_smul_mulVec_zero (s : ℝ) (c : Fin 2 → ℝ) :
    ((s • chiralSwapFinTwo) *ᵥ c) 0 = c 1 * s := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
private lemma chiralSwapFinTwo_smul_mulVec_one (s : ℝ) (c : Fin 2 → ℝ) :
    ((s • chiralSwapFinTwo) *ᵥ c) 1 = c 0 * s := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

section CompactSVDModal

private lemma compactSVD_mulVec_col_V {m n r : ℕ} {D : CompactSVD m n r}
    {B : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD B) (α : Fin r) :
    B *ᵥ D.V.col α = D.s α • D.U.col α := hD.mulVec_col_V α
private lemma compactSVD_transpose_mulVec_col_U {m n r : ℕ} {D : CompactSVD m n r}
    {B : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD B) (α : Fin r) :
    Bᵀ *ᵥ D.U.col α = D.s α • D.V.col α := hD.transpose_mulVec_col_U α

theorem CompactSVD.IsCompactSVD.hodgeLaplacianZero_mulVec_col_U {m n r : ℕ}
    {D : CompactSVD m n r} {B : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD B) (α : Fin r) :
    hodgeLaplacianZero B *ᵥ D.U.col α = (D.s α ^ 2) • D.U.col α := by
  rw [hodgeLaplacianZero_def]; exact hD.mul_transpose_mulVec_col_U α
theorem CompactSVD.IsCompactSVD.hodgeLaplacianTop_mulVec_col_V {m n r : ℕ}
    {D : CompactSVD m n r} {B : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD B) (α : Fin r) :
    hodgeLaplacianTop B *ᵥ D.V.col α = (D.s α ^ 2) • D.V.col α := by
  rw [hodgeLaplacianTop_def]; exact hD.transpose_mul_self_mulVec_col_V α
theorem CompactSVD.IsCompactSVD.blockDilation_mulVec_sumElim_col {m n r : ℕ}
    {D : CompactSVD m n r} {B : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD B) (α : Fin r)
    (c₀ c₁ : ℝ) :
    blockDilation B *ᵥ Sum.elim (c₀ • D.U.col α) (c₁ • D.V.col α) =
      Sum.elim ((c₁ * D.s α) • D.U.col α) ((c₀ * D.s α) • D.V.col α) := by
  rw [blockDilation_def, fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, zero_add,
    add_zero, Matrix.conjTranspose_eq_transpose_of_trivial, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.mulVec_smul, Matrix.mulVec_smul, compactSVD_mulVec_col_V hD α,
    compactSVD_transpose_mulVec_col_U hD α, smul_smul, smul_smul]
theorem CompactSVD.IsCompactSVD.blockDilation_mulVec_modalPair {m n r : ℕ}
    {D : CompactSVD m n r} {B : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD B) (α : Fin r)
    (c : Fin 2 → ℝ) :
    blockDilation B *ᵥ Sum.elim (c 0 • D.U.col α) (c 1 • D.V.col α) =
      Sum.elim (((D.s α • chiralSwapFinTwo) *ᵥ c) 0 • D.U.col α)
        (((D.s α • chiralSwapFinTwo) *ᵥ c) 1 • D.V.col α) := by
  rw [hD.blockDilation_mulVec_sumElim_col α (c 0) (c 1), chiralSwapFinTwo_smul_mulVec_zero,
    chiralSwapFinTwo_smul_mulVec_one]
theorem CompactSVD.IsCompactSVD.blockDilation_mulVec_chiral_add {m n r : ℕ}
    {D : CompactSVD m n r} {B : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD B) (α : Fin r) :
    blockDilation B *ᵥ Sum.elim (D.U.col α) (D.V.col α) =
      D.s α • Sum.elim (D.U.col α) (D.V.col α) := by
  have h := hD.blockDilation_mulVec_sumElim_col α 1 1
  ext (i | j); exacts [by simpa using congrFun h (.inl i), by simpa using congrFun h (.inr j)]
theorem CompactSVD.IsCompactSVD.blockDilation_mulVec_chiral_sub {m n r : ℕ}
    {D : CompactSVD m n r} {B : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD B) (α : Fin r) :
    blockDilation B *ᵥ Sum.elim (D.U.col α) (-D.V.col α) =
      (-D.s α) • Sum.elim (D.U.col α) (-D.V.col α) := by
  have h := hD.blockDilation_mulVec_sumElim_col α 1 (-1)
  ext (i | j)
  exacts [by simpa using congrFun h (.inl i), by simpa [neg_mul] using congrFun h (.inr j)]
theorem CompactSVD.IsCompactSVD.mem_span_blockDilation_mulVec_of_mem_span {m n r : ℕ}
    {D : CompactSVD m n r} {B : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD B) (α : Fin r)
    {z : Fin m ⊕ Fin n → ℝ}
    (hz : z ∈ Submodule.span ℝ {Sum.elim (D.U.col α) (0 : Fin n → ℝ),
      Sum.elim (0 : Fin m → ℝ) (D.V.col α)}) :
    blockDilation B *ᵥ z ∈ Submodule.span ℝ {Sum.elim (D.U.col α) (0 : Fin n → ℝ),
      Sum.elim (0 : Fin m → ℝ) (D.V.col α)} := by
  rw [Submodule.mem_span_pair] at hz ⊢; rcases hz with ⟨c₀, c₁, rfl⟩
  rw [show c₀ • Sum.elim (D.U.col α) (0 : Fin n → ℝ) + c₁ • Sum.elim (0 : Fin m → ℝ) (D.V.col α) =
      Sum.elim (c₀ • D.U.col α) (c₁ • D.V.col α) by ext (i | j) <;> simp,
    hD.blockDilation_mulVec_sumElim_col α c₀ c₁]
  exact ⟨c₁ * D.s α, c₀ * D.s α, by ext (i | j) <;> simp⟩
theorem CompactSVD.IsCompactSVD.diracSectorOne_mulVec_col {m₀ m₁ r : ℕ}
    {D₁ : CompactSVD m₀ m₁ r} {B₁ : Matrix (Fin m₀) (Fin m₁) ℝ} (hD₁ : D₁.IsCompactSVD B₁)
    (ι₂ : Type*) [Fintype ι₂] (α : Fin r) (c₀ c₁ : ℝ) :
    diracSectorOne B₁ ι₂ *ᵥ
        Sum.elim (c₀ • D₁.U.col α) (Sum.elim (c₁ • D₁.V.col α) (0 : ι₂ → ℝ)) =
      Sum.elim ((c₁ * D₁.s α) • D₁.U.col α)
        (Sum.elim ((c₀ * D₁.s α) • D₁.V.col α) (0 : ι₂ → ℝ)) := by
  rw [diracSectorOne_def, fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, zero_add,
    add_zero, Sum.elim_comp_inl, Sum.elim_comp_inr, fromCols_mulVec_sumElim, Matrix.zero_mulVec,
    add_zero, fromRows_mulVec, Matrix.zero_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul,
    compactSVD_mulVec_col_V hD₁ α, compactSVD_transpose_mulVec_col_U hD₁ α, smul_smul, smul_smul]
theorem CompactSVD.IsCompactSVD.diracSectorTwo_mulVec_col {m₁ m₂ r : ℕ}
    {D₂ : CompactSVD m₁ m₂ r} {B₂ : Matrix (Fin m₁) (Fin m₂) ℝ} (hD₂ : D₂.IsCompactSVD B₂)
    (ι₀ : Type*) [Fintype ι₀] (β : Fin r) (c₁ c₂ : ℝ) :
    diracSectorTwo ι₀ B₂ *ᵥ
        Sum.elim (0 : ι₀ → ℝ) (Sum.elim (c₁ • D₂.U.col β) (c₂ • D₂.V.col β)) =
      Sum.elim (0 : ι₀ → ℝ)
        (Sum.elim ((c₂ * D₂.s β) • D₂.U.col β) ((c₁ * D₂.s β) • D₂.V.col β)) := by
  rw [diracSectorTwo_def, fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec,
    Matrix.zero_mulVec, zero_add, zero_add, Sum.elim_comp_inr, fromBlocks_mulVec,
    Matrix.zero_mulVec, Matrix.zero_mulVec, zero_add, add_zero, Sum.elim_comp_inl,
    Sum.elim_comp_inr, Matrix.mulVec_smul, Matrix.mulVec_smul, compactSVD_mulVec_col_V hD₂ β,
    compactSVD_transpose_mulVec_col_U hD₂ β, smul_smul, smul_smul]
theorem CompactSVD.IsCompactSVD.transpose_mulVec_col_V_eq_zero_of_mul_eq_zero {m₀ m₁ r : ℕ}
    {ι₂ : Type*} {D₁ : CompactSVD m₀ m₁ r} {B₁ : Matrix (Fin m₀) (Fin m₁) ℝ}
    {B₂ : Matrix (Fin m₁) ι₂ ℝ} (hD₁ : D₁.IsCompactSVD B₁) (hB : B₁ * B₂ = 0)
    {α : Fin r} (hs : D₁.s α ≠ 0) : B₂ᵀ *ᵥ D₁.V.col α = 0 := by
  have h2 : D₁.s α • (B₂ᵀ *ᵥ D₁.V.col α) = 0 := by
    rw [← Matrix.mulVec_smul, ← compactSVD_transpose_mulVec_col_U hD₁ α, Matrix.mulVec_mulVec,
      ← Matrix.transpose_mul, hB, Matrix.transpose_zero, Matrix.zero_mulVec]
  exact (smul_eq_zero.mp h2).resolve_left hs
theorem CompactSVD.IsCompactSVD.mulVec_col_U_eq_zero_of_mul_eq_zero {ι₀ : Type*} {m₁ m₂ r : ℕ}
    {D₂ : CompactSVD m₁ m₂ r} {B₁ : Matrix ι₀ (Fin m₁) ℝ}
    {B₂ : Matrix (Fin m₁) (Fin m₂) ℝ} (hD₂ : D₂.IsCompactSVD B₂) (hB : B₁ * B₂ = 0)
    {β : Fin r} (hs : D₂.s β ≠ 0) : B₁ *ᵥ D₂.U.col β = 0 := by
  have h2 : D₂.s β • (B₁ *ᵥ D₂.U.col β) = 0 := by
    rw [← Matrix.mulVec_smul, ← compactSVD_mulVec_col_V hD₂ β, Matrix.mulVec_mulVec, hB,
      Matrix.zero_mulVec]
  exact (smul_eq_zero.mp h2).resolve_left hs

/-- Full Dirac decoupling on sector-1 modes when `B₁ * B₂ = 0` and `D₁.s α ≠ 0`. -/
theorem CompactSVD.IsCompactSVD.diracBlock_mulVec_sectorOne_col {m₀ m₁ r : ℕ} {ι₂ : Type*}
    [Fintype ι₂] {D₁ : CompactSVD m₀ m₁ r} {B₁ : Matrix (Fin m₀) (Fin m₁) ℝ}
    {B₂ : Matrix (Fin m₁) ι₂ ℝ} (hD₁ : D₁.IsCompactSVD B₁) (hB : B₁ * B₂ = 0)
    {α : Fin r} (hs : D₁.s α ≠ 0) (c : Fin 2 → ℝ) :
    diracBlock B₁ B₂ *ᵥ
        Sum.elim (c 0 • D₁.U.col α) (Sum.elim (c 1 • D₁.V.col α) (0 : ι₂ → ℝ)) =
      Sum.elim (((D₁.s α • chiralSwapFinTwo) *ᵥ c) 0 • D₁.U.col α)
        (Sum.elim (((D₁.s α • chiralSwapFinTwo) *ᵥ c) 1 • D₁.V.col α) (0 : ι₂ → ℝ)) := by
  have h2zero : diracSectorTwo (Fin m₀) B₂ *ᵥ
      Sum.elim (c 0 • D₁.U.col α) (Sum.elim (c 1 • D₁.V.col α) (0 : ι₂ → ℝ)) = 0 := by
    have hv : B₂ᵀ *ᵥ (c 1 • D₁.V.col α) = 0 := by
      rw [Matrix.mulVec_smul, hD₁.transpose_mulVec_col_V_eq_zero_of_mul_eq_zero hB hs, smul_zero]
    ext (i | j | k); · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using congrFun hv k
  rw [diracBlock_def, Matrix.add_mulVec, h2zero, add_zero, hD₁.diracSectorOne_mulVec_col ι₂ α,
    chiralSwapFinTwo_smul_mulVec_zero, chiralSwapFinTwo_smul_mulVec_one]

/-- Full Dirac decoupling on sector-2 modes when `B₁ * B₂ = 0` and `D₂.s β ≠ 0`. -/
theorem CompactSVD.IsCompactSVD.diracBlock_mulVec_sectorTwo_col {ι₀ : Type*} {m₁ m₂ r : ℕ}
    [Fintype ι₀] {D₂ : CompactSVD m₁ m₂ r} {B₁ : Matrix ι₀ (Fin m₁) ℝ}
    {B₂ : Matrix (Fin m₁) (Fin m₂) ℝ} (hD₂ : D₂.IsCompactSVD B₂) (hB : B₁ * B₂ = 0)
    {β : Fin r} (hs : D₂.s β ≠ 0) (c : Fin 2 → ℝ) :
    diracBlock B₁ B₂ *ᵥ
        Sum.elim (0 : ι₀ → ℝ) (Sum.elim (c 0 • D₂.U.col β) (c 1 • D₂.V.col β)) =
      Sum.elim (0 : ι₀ → ℝ) (Sum.elim (((D₂.s β • chiralSwapFinTwo) *ᵥ c) 0 • D₂.U.col β)
        (((D₂.s β • chiralSwapFinTwo) *ᵥ c) 1 • D₂.V.col β)) := by
  have h1zero : diracSectorOne B₁ (Fin m₂) *ᵥ
      Sum.elim (0 : ι₀ → ℝ) (Sum.elim (c 0 • D₂.U.col β) (c 1 • D₂.V.col β)) = 0 := by
    have hu : B₁ *ᵥ (c 0 • D₂.U.col β) = 0 := by
      rw [Matrix.mulVec_smul, hD₂.mulVec_col_U_eq_zero_of_mul_eq_zero hB hs, smul_zero]
    ext (i | j | k)
    · simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using congrFun hu i
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [diracBlock_def, Matrix.add_mulVec, h1zero, zero_add, hD₂.diracSectorTwo_mulVec_col ι₀ β,
    chiralSwapFinTwo_smul_mulVec_zero, chiralSwapFinTwo_smul_mulVec_one]

end CompactSVDModal

section FullSVDModal

private lemma mulVec_transpose_mulVec_of_mem_orthogonalGroup {m : ℕ}
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (x : Fin m → ℝ) : Q *ᵥ (Qᵀ *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hQ, Matrix.one_mulVec]
private lemma transpose_mulVec_mulVec_of_mem_orthogonalGroup {m : ℕ}
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (xHat : Fin m → ℝ) : Qᵀ *ᵥ (Q *ᵥ xHat) = xHat := by
  rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hQ, Matrix.one_mulVec]
theorem eq_mulVec_iff_transpose_mulVec_eq_of_mem_orthogonalGroup {m : ℕ}
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (x xHat : Fin m → ℝ) : x = Q *ᵥ xHat ↔ xHat = Qᵀ *ᵥ x :=
  ⟨fun h ↦ h ▸ (transpose_mulVec_mulVec_of_mem_orthogonalGroup hQ xHat).symm,
    fun h ↦ h ▸ (mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ x).symm⟩
theorem eq_sum_dotProduct_smul_col_of_mem_orthogonalGroup {m : ℕ}
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (x : Fin m → ℝ) : x = ∑ k : Fin m, dotProduct (Q.col k) x • Q.col k := by
  conv_lhs => rw [← mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ x]
  ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
theorem FullSVD.IsFullSVD.transpose_U_mulVec_mul {m n : ℕ} {D : FullSVD m n}
    {B : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD B) (y : Fin n → ℝ) :
    D.Uᵀ *ᵥ (B *ᵥ y) = D.sigmaMatrix *ᵥ (D.Vᵀ *ᵥ y) := by
  have hU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hD.1
  rw [hD.2.2.2.2, FullSVD.eval_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc D.U D.sigmaMatrix, ← Matrix.mul_assoc D.Uᵀ D.U, hU, Matrix.one_mul,
    ← Matrix.mulVec_mulVec]
theorem FullSVD.IsFullSVD.transpose_V_mulVec_transpose_mul {m n : ℕ} {D : FullSVD m n}
    {B : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD B) (x : Fin m → ℝ) :
    D.Vᵀ *ᵥ (Bᵀ *ᵥ x) = D.sigmaMatrixᵀ *ᵥ (D.Uᵀ *ᵥ x) := by
  simpa only [FullSVD.transpose_U, FullSVD.transpose_V, FullSVD.transpose_sigmaMatrix] using
    hD.transpose.transpose_U_mulVec_mul x
theorem FullSVD.IsFullSVD.transpose_U_kronecker_mulVec_kronecker {m n : ℕ} {ιd : Type*}
    [Fintype ιd] [DecidableEq ιd] {D : FullSVD m n} {B : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsFullSVD B) (J_h : Matrix ιd ιd ℝ) (y : Fin n × ιd → ℝ) :
    (D.Uᵀ ⊗ₖ (1 : Matrix ιd ιd ℝ)) *ᵥ ((B ⊗ₖ J_h) *ᵥ y) =
      (D.sigmaMatrix ⊗ₖ J_h) *ᵥ ((D.Vᵀ ⊗ₖ (1 : Matrix ιd ιd ℝ)) *ᵥ y) := by
  have hU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hD.1
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hD.2.2.2.2, FullSVD.eval_def,
    Matrix.mul_assoc D.U D.sigmaMatrix, ← Matrix.mul_assoc D.Uᵀ D.U, hU, Matrix.one_mul]
theorem FullSVD.IsFullSVD.transpose_V_kronecker_mulVec_transpose_kronecker {m n : ℕ} {ιd : Type*}
    [Fintype ιd] [DecidableEq ιd] {D : FullSVD m n} {B : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsFullSVD B) (J_h : Matrix ιd ιd ℝ) (x : Fin m × ιd → ℝ) :
    (D.Vᵀ ⊗ₖ (1 : Matrix ιd ιd ℝ)) *ᵥ ((Bᵀ ⊗ₖ J_h) *ᵥ x) =
      (D.sigmaMatrixᵀ ⊗ₖ J_h) *ᵥ ((D.Uᵀ ⊗ₖ (1 : Matrix ιd ιd ℝ)) *ᵥ x) := by
  simpa only [FullSVD.transpose_U, FullSVD.transpose_V, FullSVD.transpose_sigmaMatrix] using
    hD.transpose.transpose_U_kronecker_mulVec_kronecker J_h x
private lemma sigmaMatrix_kronecker_mulVec_apply {m n : ℕ} {ιd : Type*} [Fintype ιd]
    (D : FullSVD m n) (J_h : Matrix ιd ιd ℝ) (v : Fin n × ιd → ℝ) (i : Fin m) (r : ιd) :
    ((D.sigmaMatrix ⊗ₖ J_h) *ᵥ v) (i, r) = if hi : i.1 < n then
      D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ * (J_h *ᵥ (fun s ↦ v (⟨i.1, hi⟩, s))) r else 0 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]; split_ifs with hi
  · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
    · simp only [Matrix.kronecker_apply, FullSVD.sigmaMatrix_apply, ↓reduceDIte, Matrix.mulVec,
        dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    · intro j _ hj
      simp [FullSVD.sigmaMatrix_apply, show i.1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun s _ ↦ by
      simp [FullSVD.sigmaMatrix_apply, show i.1 ≠ j.1 from fun h ↦ hi (h ▸ j.2)]
private lemma sigmaMatrix_transpose_kronecker_mulVec_apply {m n : ℕ} {ιd : Type*} [Fintype ιd]
    (D : FullSVD m n) (J_h : Matrix ιd ιd ℝ) (u : Fin m × ιd → ℝ) (j : Fin n) (r : ιd) :
    ((D.sigmaMatrixᵀ ⊗ₖ J_h) *ᵥ u) (j, r) = if hj : j.1 < m then
      D.s ⟨j.1, Nat.lt_min.2 ⟨hj, j.2⟩⟩ * (J_h *ᵥ (fun s ↦ u (⟨j.1, hj⟩, s))) r else 0 := by
  have h := sigmaMatrix_kronecker_mulVec_apply D.transpose J_h u j r
  split_ifs at h ⊢ with hj <;>
    simpa [FullSVD.transpose_sigmaMatrix, FullSVD.transpose_s, hj] using h
private lemma one_kronecker_mulVec_apply {m : ℕ} {ιd : Type*} [Fintype ιd]
    (J_f : Matrix ιd ιd ℝ) (v : Fin m × ιd → ℝ) (i : Fin m) (r : ιd) :
    (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ J_f) *ᵥ v) (i, r) = (J_f *ᵥ (fun s ↦ v (i, s))) r := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [Matrix.mulVec, dotProduct]
  · intro j _ hj; simp [hj.symm]
  · exact fun h ↦ absurd (Finset.mem_univ _) h
private lemma kronecker_delay_coupled_ite {m n : ℕ} {ιd : Type*} [Fintype ιd]
    (s_vec : Fin (min m n) → ℝ) (J_h : Matrix ιd ιd ℝ) (v : Fin n × ιd → ℝ)
    (α : Fin (min m n)) (k : ℕ) (hk_m : k < m) (hk_eq : k = α.1) (r : ιd) :
    (if hin : k < n then
        s_vec ⟨k, Nat.lt_min.2 ⟨hk_m, hin⟩⟩ * (J_h *ᵥ fun s ↦ v (⟨k, hin⟩, s)) r
      else 0) = s_vec α * (J_h *ᵥ fun s ↦ v (Fin.castLE (min_le_right m n) α, s)) r := by
  subst hk_eq; have hin : (α : ℕ) < n := lt_of_lt_of_le α.isLt (min_le_right _ _); split_ifs; rfl
private lemma kronecker_delay_coupled_ite_symm {m n : ℕ} {ιd : Type*} [Fintype ιd]
    (s_vec : Fin (min m n) → ℝ) (J_h : Matrix ιd ιd ℝ) (u : Fin m × ιd → ℝ)
    (α : Fin (min m n)) (k : ℕ) (hk_n : k < n) (hk_eq : k = α.1) (r : ιd) :
    (if hjm : k < m then
        s_vec ⟨k, Nat.lt_min.2 ⟨hjm, hk_n⟩⟩ * (J_h *ᵥ fun s ↦ u (⟨k, hjm⟩, s)) r
      else 0) = s_vec α * (J_h *ᵥ fun s ↦ u (Fin.castLE (min_le_left m n) α, s)) r := by
  subst hk_eq; have hjm : (α : ℕ) < m := lt_of_lt_of_le α.isLt (min_le_left _ _); split_ifs; rfl
private lemma hasDerivAt_orthogonal_kronecker_iff {m : ℕ} {ιd : Type*} [Fintype ιd]
    [DecidableEq ιd] {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) (x : ℝ → Fin m × ιd → ℝ)
    {rhs rhsHat : Fin m × ιd → ℝ}
    (hrhs : (Qᵀ ⊗ₖ (1 : Matrix ιd ιd ℝ)) *ᵥ rhs = rhsHat) (t : ℝ) :
    HasDerivAt x rhs t ↔ HasDerivAt (fun s ↦ (Qᵀ ⊗ₖ (1 : Matrix ιd ιd ℝ)) *ᵥ x s) rhsHat t := by
  let L_Qt := (Qᵀ ⊗ₖ (1 : Matrix ιd ιd ℝ)).mulVecLin.toContinuousLinearMap
  let L_Q := (Q ⊗ₖ (1 : Matrix ιd ιd ℝ)).mulVecLin.toContinuousLinearMap
  have hQ_inv : (Q ⊗ₖ (1 : Matrix ιd ιd ℝ)) * (Qᵀ ⊗ₖ (1 : Matrix ιd ιd ℝ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hQ,
      Matrix.mul_one, Matrix.one_kronecker_one]
  have hid : ∀ w, (Q ⊗ₖ (1 : Matrix ιd ιd ℝ)) *ᵥ ((Qᵀ ⊗ₖ (1 : Matrix ιd ιd ℝ)) *ᵥ w) = w :=
    fun w ↦ by rw [Matrix.mulVec_mulVec, hQ_inv, Matrix.one_mulVec]
  refine ⟨fun hx ↦ hrhs ▸ L_Qt.hasFDerivAt.comp_hasDerivAt t hx, fun hxHat ↦ ?_⟩
  have hL := L_Q.hasFDerivAt.comp_hasDerivAt t hxHat
  rwa [show (⇑L_Q ∘ fun s ↦ (Qᵀ ⊗ₖ (1 : Matrix ιd ιd ℝ)) *ᵥ x s) = x from
      funext fun s ↦ hid (x s),
    show L_Q rhsHat = rhs from hrhs ▸ hid rhs] at hL

/-- **Full-SVD modal decoupling for coupled Kronecker LTI/delay differential systems**. -/
theorem FullSVD.IsFullSVD.hasDerivAt_kronecker_delay_iff {m n : ℕ} {ιd : Type*}
    [Fintype ιd] [DecidableEq ιd] {D : FullSVD m n} {B : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsFullSVD B) (J_f J_h : Matrix ιd ιd ℝ) (x : ℝ → Fin m × ιd → ℝ)
    (y : ℝ → Fin n × ιd → ℝ) (τ t : ℝ) :
    (HasDerivAt x (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ J_f) *ᵥ x t - (B ⊗ₖ J_h) *ᵥ y (t - τ)) t ∧
      HasDerivAt y
        (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ J_f) *ᵥ y t - (Bᵀ ⊗ₖ J_h) *ᵥ x (t - τ)) t) ↔
      (∀ α : Fin (min m n),
        let αm : Fin m := Fin.castLE (min_le_left m n) α
        let αn : Fin n := Fin.castLE (min_le_right m n) α
        let xHat := fun s ↦ (D.Uᵀ ⊗ₖ (1 : Matrix ιd ιd ℝ)) *ᵥ x s
        let yHat := fun s ↦ (D.Vᵀ ⊗ₖ (1 : Matrix ιd ιd ℝ)) *ᵥ y s
        HasDerivAt (fun s r ↦ xHat s (αm, r)) (J_f *ᵥ (fun r ↦ xHat t (αm, r)) -
          D.s α • (J_h *ᵥ (fun r ↦ yHat (t - τ) (αn, r)))) t ∧
        HasDerivAt (fun s r ↦ yHat s (αn, r)) (J_f *ᵥ (fun r ↦ yHat t (αn, r)) -
          D.s α • (J_h *ᵥ (fun r ↦ xHat (t - τ) (αm, r)))) t) ∧
      (∀ i : Fin m, min m n ≤ (i : ℕ) →
        let xHat := fun s ↦ (D.Uᵀ ⊗ₖ (1 : Matrix ιd ιd ℝ)) *ᵥ x s
        HasDerivAt (fun s r ↦ xHat s (i, r)) (J_f *ᵥ (fun r ↦ xHat t (i, r))) t) ∧
      (∀ j : Fin n, min m n ≤ (j : ℕ) →
        let yHat := fun s ↦ (D.Vᵀ ⊗ₖ (1 : Matrix ιd ιd ℝ)) *ᵥ y s
        HasDerivAt (fun s r ↦ yHat s (j, r)) (J_f *ᵥ (fun r ↦ yHat t (j, r))) t) := by
  have hrhs_x : (D.Uᵀ ⊗ₖ (1 : Matrix ιd ιd ℝ)) *ᵥ
      (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ J_f) *ᵥ x t - (B ⊗ₖ J_h) *ᵥ y (t - τ)) =
      ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ J_f) *ᵥ ((D.Uᵀ ⊗ₖ (1 : Matrix ιd ιd ℝ)) *ᵥ x t) -
        (D.sigmaMatrix ⊗ₖ J_h) *ᵥ ((D.Vᵀ ⊗ₖ (1 : Matrix ιd ιd ℝ)) *ᵥ y (t - τ)) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, (one_kronecker_mul_kronecker_one_aux D.Uᵀ J_f).2,
      ← (one_kronecker_mul_kronecker_one_aux D.Uᵀ J_f).1, ← Matrix.mulVec_mulVec,
      hD.transpose_U_kronecker_mulVec_kronecker J_h (y (t - τ))]
  have hrhs_y : (D.Vᵀ ⊗ₖ (1 : Matrix ιd ιd ℝ)) *ᵥ
      (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ J_f) *ᵥ y t - (Bᵀ ⊗ₖ J_h) *ᵥ x (t - τ)) =
      ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ J_f) *ᵥ ((D.Vᵀ ⊗ₖ (1 : Matrix ιd ιd ℝ)) *ᵥ y t) -
        (D.sigmaMatrixᵀ ⊗ₖ J_h) *ᵥ ((D.Uᵀ ⊗ₖ (1 : Matrix ιd ιd ℝ)) *ᵥ x (t - τ)) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, (one_kronecker_mul_kronecker_one_aux D.Vᵀ J_f).2,
      ← (one_kronecker_mul_kronecker_one_aux D.Vᵀ J_f).1, ← Matrix.mulVec_mulVec,
      hD.transpose_V_kronecker_mulVec_transpose_kronecker J_h (x (t - τ))]
  rw [hasDerivAt_orthogonal_kronecker_iff hD.1 x hrhs_x t,
    hasDerivAt_orthogonal_kronecker_iff hD.2.1 y hrhs_y t, hasDerivAt_pi, hasDerivAt_pi]
  simp only [Prod.forall, Pi.sub_apply, one_kronecker_mulVec_apply,
    sigmaMatrix_kronecker_mulVec_apply, sigmaMatrix_transpose_kronecker_mulVec_apply,
    hasDerivAt_pi, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun ⟨hx_all, hy_all⟩ ↦ ⟨fun α ↦ ⟨fun r ↦ ?_, fun r ↦ ?_⟩, fun i hi r ↦ ?_,
    fun j hj r ↦ ?_⟩, fun ⟨hcoupled, hker_x, hker_y⟩ ↦ ⟨fun i r ↦ ?_, fun j r ↦ ?_⟩⟩
  · have hx := hx_all (Fin.castLE (min_le_left m n) α) r
    rwa [kronecker_delay_coupled_ite _ _ _ α _ (Fin.castLE _ α).isLt (Fin.val_castLE _ α)] at hx
  · have hy := hy_all (Fin.castLE (min_le_right m n) α) r
    rwa [kronecker_delay_coupled_ite_symm _ _ _ α _ (Fin.castLE _ α).isLt
      (Fin.val_castLE _ α)] at hy
  · have hx := hx_all i r; rwa [dite_eq_right_iff.mpr fun h ↦ by omega, sub_zero] at hx
  · have hy := hy_all j r; rwa [dite_eq_right_iff.mpr fun h ↦ by omega, sub_zero] at hy
  · by_cases hi : (i : ℕ) < min m n
    · rw [kronecker_delay_coupled_ite _ _ _ ⟨i, hi⟩ _ i.2 rfl]; exact (hcoupled ⟨i, hi⟩).1 r
    · rw [dite_eq_right_iff.mpr fun h ↦ by omega, sub_zero]; exact hker_x i (not_lt.mp hi) r
  · by_cases hj : (j : ℕ) < min m n
    · rw [kronecker_delay_coupled_ite_symm _ _ _ ⟨j, hj⟩ _ j.2 rfl]
      exact (hcoupled ⟨j, hj⟩).2 r
    · rw [dite_eq_right_iff.mpr fun h ↦ by omega, sub_zero]; exact hker_y j (not_lt.mp hj) r

end FullSVDModal

end SVDModalDecoupling

/-! ### 5. Concrete `Fin 4 × Fin 5 × Fin 1` Mixed-Cell Witness -/

section ConcreteWitness

/-- Weighted `4 × 5` incidence matrix on 4 vertices and 5 edges satisfying `B₁ * B₂ = 0`. -/
def mixedCellB₁ : Matrix (Fin 4) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ match i with
    | 0 => ![-2, 0, -1, 0, -1] j | 1 => ![2, -1, 0, 0, 0] j
    | 2 => ![0, 1, 1, -1, 0] j | 3 => ![0, 0, 0, 1, 1] j
@[simp, grind =] theorem mixedCellB₁_apply (i : Fin 4) (j : Fin 5) :
    mixedCellB₁ i j = (match i with
      | 0 => ![-2, 0, -1, 0, -1] j | 1 => ![2, -1, 0, 0, 0] j
      | 2 => ![0, 1, 1, -1, 0] j | 3 => ![0, 0, 0, 1, 1] j) := by rfl

/-- Edge-to-face boundary matrix `mixedCellB₂ : Matrix (Fin 5) (Fin 1) ℝ` with singular value
`3`. -/
def mixedCellB₂ : Matrix (Fin 5) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![1, 2, -2, 0, 0] i
@[simp, grind =] theorem mixedCellB₂_apply (i : Fin 5) (j : Fin 1) :
    mixedCellB₂ i j = ![1, 2, -2, 0, 0] i := by rfl

/-- Explicit nonzero harmonic 1-cochain `![2, 4, 5, 9, -9]` in
`ker(L₁(mixedCellB₁, mixedCellB₂))`. -/
def mixedCellHarmVec : Fin 5 → ℝ := ![2, 4, 5, 9, -9]
@[simp, grind =] theorem mixedCellHarmVec_apply (j : Fin 5) :
    mixedCellHarmVec j = ![2, 4, 5, 9, -9] j := by rfl

/-- Explicit rational rank-1 `CompactSVD 5 1 1` for `mixedCellB₂` with singular value `3`. -/
noncomputable def mixedCellB₂SVD : CompactSVD 5 1 1 :=
  ⟨Matrix.of fun i _ ↦ ![1 / 3, 2 / 3, -2 / 3, 0, 0] i, fun _ ↦ 3, 1⟩
@[simp, grind =] theorem mixedCellB₂SVD_U_apply (i : Fin 5) (k : Fin 1) :
    mixedCellB₂SVD.U i k = ![1 / 3, 2 / 3, -2 / 3, 0, 0] i := by rfl
@[simp, grind =] theorem mixedCellB₂SVD_s_apply (k : Fin 1) : mixedCellB₂SVD.s k = 3 := by rfl
@[simp, grind =] theorem mixedCellB₂SVD_V_apply (i k : Fin 1) :
    mixedCellB₂SVD.V i k = (1 : Matrix (Fin 1) (Fin 1) ℝ) i k := by rfl

theorem mixedCellB₁_mul_mixedCellB₂ : mixedCellB₁ * mixedCellB₂ = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five]
theorem isCompactSVD_mixedCellB₂ : mixedCellB₂SVD.IsCompactSVD mixedCellB₂ := by
  rw [CompactSVD.isCompactSVD_iff]; refine ⟨?_, ?_, fun _ ↦ by norm_num, ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp only [Matrix.mul_apply, Matrix.transpose_apply,
      mixedCellB₂SVD_U_apply, Matrix.one_apply, ↓reduceIte, Fin.sum_univ_five]; norm_num
  · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, transpose_apply]
  · ext i j; rw [CompactSVD.eval_apply]; fin_cases j; fin_cases i <;> simp

/-- Explicit non-degenerate witness verifying `D₁ * D₂ = 0`, `D ^ 2 = blockDiag(L₀, L₁, L₂)`,
nontrivial components in all three Dirac sectors, and `CompactSVD` 2D modal decoupling. -/
theorem exists_nontrivial_dirac_decomposition_mixedCell :
    diracSectorOne mixedCellB₁ (Fin 1) * diracSectorTwo (Fin 4) mixedCellB₂ = 0 ∧
    diracBlock mixedCellB₁ mixedCellB₂ ^ 2 =
      Matrix.fromBlocks (hodgeLaplacianZero mixedCellB₁) 0 0
        (Matrix.fromBlocks (hodgeLaplacianMid mixedCellB₁ mixedCellB₂) 0 0
          (hodgeLaplacianTop mixedCellB₂)) ∧
    (∃ z x₁ x₂ xh : EuclideanSpace ℝ (Fin 4 ⊕ Fin 5 ⊕ Fin 1),
      x₁ ∈ LinearMap.range (diracSectorOne mixedCellB₁ (Fin 1)).toEuclideanLin ∧
      x₂ ∈ LinearMap.range (diracSectorTwo (Fin 4) mixedCellB₂).toEuclideanLin ∧
      xh ∈ LinearMap.ker (diracBlock mixedCellB₁ mixedCellB₂).toEuclideanLin ∧
      x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ xh ≠ 0 ∧ z = x₁ + x₂ + xh) ∧
    (∀ c : Fin 2 → ℝ,
      blockDilation mixedCellB₂ *ᵥ
          Sum.elim (c 0 • mixedCellB₂SVD.U.col 0) (c 1 • mixedCellB₂SVD.V.col 0) =
        Sum.elim ((((3 : ℝ) • chiralSwapFinTwo) *ᵥ c) 0 • mixedCellB₂SVD.U.col 0)
          ((((3 : ℝ) • chiralSwapFinTwo) *ᵥ c) 1 • mixedCellB₂SVD.V.col 0)) := by
  refine ⟨diracSectorOne_mul_diracSectorTwo mixedCellB₁_mul_mixedCellB₂,
    diracBlock_sq mixedCellB₁_mul_mixedCellB₂, ?_, fun c ↦ by
      simpa only [mixedCellB₂SVD_s_apply] using
        isCompactSVD_mixedCellB₂.blockDilation_mulVec_modalPair 0 c⟩
  let e₀ : EuclideanSpace ℝ (Fin 4 ⊕ Fin 5 ⊕ Fin 1) :=
    WithLp.toLp 2 (Sum.elim ![1, 0, 0, 0] (Sum.elim 0 0))
  let e₂ : EuclideanSpace ℝ (Fin 4 ⊕ Fin 5 ⊕ Fin 1) :=
    WithLp.toLp 2 (Sum.elim 0 (Sum.elim 0 ![1]))
  let x₁ := (diracSectorOne mixedCellB₁ (Fin 1)).toEuclideanLin e₀
  let x₂ := (diracSectorTwo (Fin 4) mixedCellB₂).toEuclideanLin e₂
  let xh : EuclideanSpace ℝ (Fin 4 ⊕ Fin 5 ⊕ Fin 1) :=
    WithLp.toLp 2 (Sum.elim ![1, 1, 1, 1] (Sum.elim mixedCellHarmVec 0))
  have hcoord : ∀ {w : EuclideanSpace ℝ (Fin 4 ⊕ Fin 5 ⊕ Fin 1)},
      w.ofLp (Sum.inr (Sum.inl 0)) ≠ 0 → w ≠ 0 :=
    fun hne h ↦ hne (congrArg (·.ofLp (.inr (.inl 0))) h)
  refine ⟨x₁ + x₂ + xh, x₁, x₂, xh, LinearMap.mem_range_self _ e₀,
    LinearMap.mem_range_self _ e₂, ?_, hcoord (by
      simp [x₁, e₀, toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_four]),
    hcoord (by simp [x₂, e₂, toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type]),
    hcoord (by simp [xh]), rfl⟩
  rw [mem_ker_toEuclideanLin_diracBlock_iff mixedCellB₁_mul_mixedCellB₂,
    ker_toEuclideanLin_hodgeLaplacianZero, ker_toEuclideanLin_hodgeLaplacianMid,
    ker_toEuclideanLin_hodgeLaplacianTop, Submodule.mem_inf]
  refine ⟨LinearMap.mem_ker.mpr ?_, ⟨LinearMap.mem_ker.mpr ?_, LinearMap.mem_ker.mpr ?_⟩,
    LinearMap.mem_ker.mpr ?_⟩
  · ext j; fin_cases j <;> simp [xh, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_four]
  · ext i; fin_cases i <;>
      simp [xh, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_five] <;> norm_num
  · ext k; fin_cases k
    simp [xh, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_five]; norm_num
  · ext j; fin_cases j <;> simp [xh, toLpLin_apply, mulVec, dotProduct]

end ConcreteWitness

end Matrix
