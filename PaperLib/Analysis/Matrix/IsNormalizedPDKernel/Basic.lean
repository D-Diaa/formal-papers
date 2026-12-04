module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Analysis.Matrix.Entropy
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Count
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Normalized Positive Semidefinite Kernels, Kernel Covariances, Vendi and RKE Scores

General theory of normalized positive semidefinite kernels on arbitrary spaces, their finite-sample
Gram and normalized kernel matrices, Hilbert and finite-dimensional Euclidean feature maps,
empirical and population kernel covariance matrices, spectral equivalence via von Neumann entropy,
and the associated Vendi and order-2 Rényi Kernel Entropy (RKE) diversity scores. All results are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Sections and Declarations

- **Normalized Positive Semidefinite Kernels and Gram Matrices**:
  `Matrix.IsNormalizedPDKernel`, `Matrix.IsNormalizedPDKernel.comp`,
  `Matrix.IsNormalizedPDKernel.posSemidef_sampleGramMatrix`, `Matrix.sampleGramMatrix`,
  `Matrix.normalizedKernelMatrix`, `Matrix.trace_normalizedKernelMatrix`,
  `Matrix.sq_kernel_le_one`, `Matrix.abs_kernel_le_one`.
- **Feature-Map Representation and Empirical Kernel Covariance**:
  `Matrix.HasFeatureMap`, `Matrix.isNormalizedPDKernel_of_hasFeatureMap`,
  `Matrix.gramSqrtFeature`, `Matrix.hasFeatureMap_gramSqrtFeature`,
  `Matrix.featureMatrix`, `Matrix.empiricalKernelCovariance`,
  `Matrix.vonNeumannEntropy_conjTranspose_mul_self_eq`,
  `Matrix.vonNeumannEntropy_normalizedKernelMatrix_eq_empiricalKernelCovariance`.
- **Population Kernel Covariance Operator**:
  `Matrix.IsNormalizedPDKernel.instMatrixContinuousENorm`, `Matrix.populationKernelCovariance`,
  `Matrix.integrable_vecMulVec_feature`, `Matrix.populationKernelCovariance_posSemidef`,
  `Matrix.trace_populationKernelCovariance`.
- **Vendi Diversity Scores**:
  `Matrix.sampleLogVendi`, `Matrix.sampleVendi`,
  `Matrix.sampleLogVendi_eq_empiricalKernelCovariance`, `Matrix.one_le_sampleVendi`,
  `Matrix.sampleVendi_le_card`, `Matrix.populationLogVendi`, `Matrix.populationVendi`,
  `Matrix.one_le_populationVendi`, `Matrix.populationVendi_le_card`.
- **Order-2 RKE Diversity Scores**:
  `Matrix.sampleInverseRKE`, `Matrix.sampleRKE`, `Matrix.populationInverseRKE`,
  `Matrix.populationRKE`, `Matrix.one_le_sampleRKE`, `Matrix.sampleRKE_le_card`,
  `Matrix.sampleInverseRKE_eq_populationInverseRKE_uniform`,
  `Matrix.sampleRKE_eq_populationRKE_uniform`.
- **Non-Vacuity and Sharpness Witnesses**:
  `Matrix.isNormalizedPDKernel_boolDelta`, `Matrix.sampleLogVendi_boolDelta_two`,
  `Matrix.sampleVendi_boolDelta_two`, `Matrix.sampleRKE_boolDelta_two`,
  `Matrix.not_isNormalizedPDKernel_boolTwoOffDiag`.

-/

namespace Matrix

open scoped Matrix Matrix.Norms.Elementwise RealInnerProductSpace

public section

/-! ### Normalized Positive Semidefinite Kernels and Gram Matrices -/

/-- A symmetric kernel `k : X → X → ℝ` with unit diagonal and positive semidefinite finite sample
Gram matrices. -/
structure IsNormalizedPDKernel {X : Type*} (k : X → X → ℝ) : Prop where
  /-- Symmetry of the kernel. -/
  symmetric : ∀ x y, k x y = k y x
  /-- Unit diagonal normalization `k(x, x) = 1`. -/
  diag_one : ∀ x, k x x = 1
  /-- Positive semidefiniteness of the Gram matrix for every finite sample tuple. -/
  posSemidef : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j => k (x i) (x j)).PosSemidef

/-- Pullback of a normalized positive semidefinite kernel along any map `f : Y → X`. -/
theorem IsNormalizedPDKernel.comp {X Y : Type*} {k : X → X → ℝ} (hk : IsNormalizedPDKernel k)
    (f : Y → X) : IsNormalizedPDKernel (fun a b => k (f a) (f b)) where
  symmetric a b := hk.symmetric (f a) (f b)
  diag_one a := hk.diag_one (f a)
  posSemidef n y := hk.posSemidef n (f ∘ y)

/-- The sample Gram matrix `K_{ij} = k(x_i, x_j)` indexed by `ι`. -/
@[expose] def sampleGramMatrix {X ι : Type*} (k : X → X → ℝ) (x : ι → X) : Matrix ι ι ℝ :=
  Matrix.of fun i j => k (x i) (x j)

/-- Defining formula for `sampleGramMatrix`. -/
theorem sampleGramMatrix_def {X ι : Type*} (k : X → X → ℝ) (x : ι → X) :
    sampleGramMatrix k x = Matrix.of fun i j => k (x i) (x j) := rfl

/-- Entrywise evaluation of `sampleGramMatrix`. -/
@[simp] theorem sampleGramMatrix_apply {X ι : Type*} (k : X → X → ℝ) (x : ι → X) (i j : ι) :
    sampleGramMatrix k x i j = k (x i) (x j) := rfl

/-- For any finite index type `ι`, the sample Gram matrix of a normalized positive semidefinite
kernel is positive semidefinite. -/
theorem IsNormalizedPDKernel.posSemidef_sampleGramMatrix {X ι : Type*} [Finite ι]
    {k : X → X → ℝ} (hk : IsNormalizedPDKernel k) (x : ι → X) :
    (sampleGramMatrix k x).PosSemidef := by
  have := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hsub : sampleGramMatrix k x =
      (Matrix.of fun a b : Fin (Fintype.card ι) => k (x (e.symm a)) (x (e.symm b))).submatrix
        e e := by
    ext i j
    simp [sampleGramMatrix_apply]
  rw [hsub]
  exact (hk.posSemidef (Fintype.card ι) (fun a => x (e.symm a))).submatrix e

/-- The sample Gram matrix of a normalized positive semidefinite kernel is positive semidefinite. -/
theorem sampleGramMatrix_posSemidef {X ι : Type*} [Finite ι] {k : X → X → ℝ}
    (hk : IsNormalizedPDKernel k) (x : ι → X) : (sampleGramMatrix k x).PosSemidef :=
  hk.posSemidef_sampleGramMatrix x

/-- The sample Gram matrix of a normalized positive semidefinite kernel is Hermitian. -/
theorem sampleGramMatrix_isHermitian {X ι : Type*} {k : X → X → ℝ}
    (hk : IsNormalizedPDKernel k) (x : ι → X) : (sampleGramMatrix k x).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, hk.symmetric]

/-- For a normalized kernel, `(sampleGramMatrix k x).trace = Fintype.card ι`. -/
theorem trace_sampleGramMatrix {X ι : Type*} [Fintype ι] {k : X → X → ℝ}
    (hk : IsNormalizedPDKernel k) (x : ι → X) :
    (sampleGramMatrix k x).trace = Fintype.card ι := by
  simp [Matrix.trace, hk.diag_one]

/-- The normalized kernel matrix `(Fintype.card ι)⁻¹ • K`. -/
@[expose] noncomputable def normalizedKernelMatrix {X ι : Type*} [Fintype ι] (k : X → X → ℝ)
    (x : ι → X) : Matrix ι ι ℝ :=
  ((Fintype.card ι : ℝ)⁻¹) • sampleGramMatrix k x

/-- Defining formula for `normalizedKernelMatrix`. -/
theorem normalizedKernelMatrix_def {X ι : Type*} [Fintype ι] (k : X → X → ℝ) (x : ι → X) :
    normalizedKernelMatrix k x = ((Fintype.card ι : ℝ)⁻¹) • sampleGramMatrix k x := rfl

/-- Entrywise evaluation of `normalizedKernelMatrix`. -/
@[simp] theorem normalizedKernelMatrix_apply {X ι : Type*} [Fintype ι] (k : X → X → ℝ)
    (x : ι → X) (i j : ι) :
    normalizedKernelMatrix k x i j = (Fintype.card ι : ℝ)⁻¹ * k (x i) (x j) := rfl

/-- The normalized kernel matrix is positive semidefinite. -/
theorem normalizedKernelMatrix_posSemidef {X ι : Type*} [Fintype ι] {k : X → X → ℝ}
    (hk : IsNormalizedPDKernel k) (x : ι → X) : (normalizedKernelMatrix k x).PosSemidef := by
  rw [normalizedKernelMatrix_def]
  exact (sampleGramMatrix_posSemidef hk x).smul (inv_nonneg.2 (Nat.cast_nonneg _))

/-- The normalized kernel matrix is Hermitian. -/
theorem normalizedKernelMatrix_isHermitian {X ι : Type*} [Fintype ι] {k : X → X → ℝ}
    (hk : IsNormalizedPDKernel k) (x : ι → X) : (normalizedKernelMatrix k x).IsHermitian :=
  (normalizedKernelMatrix_posSemidef hk x).1

/-- For `1 ≤ Fintype.card ι`, `(normalizedKernelMatrix k x).trace = 1`. -/
theorem trace_normalizedKernelMatrix {X ι : Type*} [Fintype ι] {k : X → X → ℝ}
    (hk : IsNormalizedPDKernel k) (hι : 1 ≤ Fintype.card ι) (x : ι → X) :
    (normalizedKernelMatrix k x).trace = 1 := by
  have hcard0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [normalizedKernelMatrix_def, Matrix.trace_smul, trace_sampleGramMatrix hk, smul_eq_mul,
    inv_mul_cancel₀ hcard0]

/-- The trace of the normalized kernel matrix is always at most `1`. -/
theorem trace_normalizedKernelMatrix_le_one {X ι : Type*} [Fintype ι] {k : X → X → ℝ}
    (hk : IsNormalizedPDKernel k) (x : ι → X) : (normalizedKernelMatrix k x).trace ≤ 1 := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
    simp [normalizedKernelMatrix_def, Matrix.trace]
  · exact (trace_normalizedKernelMatrix hk hpos x).le

/-- All eigenvalues of the normalized kernel matrix are nonnegative. -/
theorem normalizedKernelMatrix_eigenvalues_nonneg {X ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : X → X → ℝ} (hk : IsNormalizedPDKernel k) (x : ι → X) (i : ι) :
    0 ≤ (normalizedKernelMatrix_posSemidef hk x).1.eigenvalues i :=
  (normalizedKernelMatrix_posSemidef hk x).eigenvalues_nonneg i

/-- For `1 ≤ Fintype.card ι`, the eigenvalues of the normalized kernel matrix sum to `1`. -/
theorem sum_normalizedKernelMatrix_eigenvalues {X ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : X → X → ℝ} (hk : IsNormalizedPDKernel k) (hι : 1 ≤ Fintype.card ι) (x : ι → X) :
    ∑ i, (normalizedKernelMatrix_posSemidef hk x).1.eigenvalues i = 1 := by
  rw [← trace_normalizedKernelMatrix hk hι x,
    (normalizedKernelMatrix_isHermitian hk x).trace_eq_sum_eigenvalues]
  simp

/-- Every entry of a normalized positive semidefinite kernel satisfies `k(a, b)^2 ≤ 1`. -/
theorem sq_kernel_le_one {X : Type*} {k : X → X → ℝ} (hk : IsNormalizedPDKernel k) (a b : X) :
    k a b ^ 2 ≤ 1 := by
  let x : Fin 2 → X := ![a, b]
  let v : Fin 2 → ℝ := ![1, -k a b]
  have hx0 : x 0 = a := rfl
  have hx1 : x 1 = b := rfl
  have hv0 : v 0 = 1 := rfl
  have hv1 : v 1 = -k a b := rfl
  have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.1 (sampleGramMatrix_posSemidef hk x)).2 v
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.mulVec, sampleGramMatrix_apply,
    hx0, hx1, hv0, hv1, hk.diag_one, hk.symmetric b a] at hpsd
  nlinarith

/-- Every entry of a normalized positive semidefinite kernel satisfies `|k(a, b)| ≤ 1`. -/
theorem abs_kernel_le_one {X : Type*} {k : X → X → ℝ} (hk : IsNormalizedPDKernel k) (a b : X) :
    |k a b| ≤ 1 := by
  have h := sq_kernel_le_one hk a b
  nlinarith [sq_abs (k a b), abs_nonneg (k a b)]

/-! ### Feature-Map Representation and Empirical Kernel Covariance -/

/-- A map `φ : X → H` into a real inner product space `H` is a feature map for `k` when
`k x y = ⟪φ x, φ y⟫` for all `x, y : X`. -/
@[expose] def HasFeatureMap {X H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (k : X → X → ℝ) (φ : X → H) : Prop :=
  ∀ x y, k x y = ⟪φ x, φ y⟫

/-- Defining equation for `HasFeatureMap`. -/
theorem hasFeatureMap_def {X H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (k : X → X → ℝ) (φ : X → H) : HasFeatureMap k φ = (∀ x y, k x y = ⟪φ x, φ y⟫) := rfl

/-- Characterization of `HasFeatureMap`. -/
theorem hasFeatureMap_iff {X H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k : X → X → ℝ} {φ : X → H} : HasFeatureMap k φ ↔ (∀ x y, k x y = ⟪φ x, φ y⟫) := Iff.rfl

/-- Any kernel admitting a unit-norm feature map into a real inner product space `H` is a
normalized positive semidefinite kernel. -/
theorem isNormalizedPDKernel_of_hasFeatureMap {X H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {k : X → X → ℝ} {φ : X → H} (hφ : HasFeatureMap k φ)
    (hnorm : ∀ x, ‖φ x‖ = 1) : IsNormalizedPDKernel k where
  symmetric x y := by rw [hφ x y, hφ y x, real_inner_comm]
  diag_one x := by rw [hφ x x, real_inner_self_eq_norm_sq, hnorm x, one_pow]
  posSemidef n x := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext i j
      simp [Matrix.conjTranspose_apply, hφ (x i) (x j), hφ (x j) (x i), real_inner_comm]
    · have hquad : star v ⬝ᵥ (Matrix.of fun i j => k (x i) (x j)).mulVec v =
          ‖∑ i : Fin n, v i • φ (x i)‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, dotProduct,
          Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hφ (x i) (x j), real_inner_comm (φ (x j)) (φ (x i))]
        ring
      rw [hquad]
      exact sq_nonneg _

/-- Local Euclidean feature map on `ι` extracted from the rows of the Hermitian square root
`cfc Real.sqrt K` of a positive semidefinite matrix `K`. -/
@[expose] noncomputable def gramSqrtFeature {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (i : ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun r => cfc Real.sqrt K i r)

/-- Defining formula for `gramSqrtFeature`. -/
theorem gramSqrtFeature_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (i : ι) :
    gramSqrtFeature K i = WithLp.toLp 2 (fun r => cfc Real.sqrt K i r) := rfl

private theorem cfc_sqrt_mul_transpose_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef) : cfc Real.sqrt K * (cfc Real.sqrt K)ᵀ = K := by
  have hsqrt_herm : (cfc Real.sqrt K).IsHermitian := by
    rw [hK.1.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    let U : Matrix ι ι ℝ := hK.1.eigenvectorUnitary
    let D : Matrix ι ι ℝ := Matrix.diagonal (fun i => Real.sqrt (hK.1.eigenvalues i))
    have hD : D.PosSemidef := Matrix.PosSemidef.diagonal fun i => Real.sqrt_nonneg _
    change (U * D * star U).IsHermitian
    rw [Matrix.star_eq_conjTranspose]
    exact (hD.mul_mul_conjTranspose_same U).1
  have htr : (cfc Real.sqrt K)ᵀ = cfc Real.sqrt K := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hsqrt_herm.eq
  rw [htr, ← cfc_mul Real.sqrt Real.sqrt K]
  calc cfc (fun x => Real.sqrt x * Real.sqrt x) K
      = cfc (fun x : ℝ => x) K := by
        rw [hK.1.cfc_eq, hK.1.cfc_eq, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc]
        congr 2
        ext i
        exact Real.mul_self_sqrt (hK.eigenvalues_nonneg i)
    _ = K := cfc_id' ℝ K hK.1.isSelfAdjoint

/-- For any positive semidefinite matrix `K`, the row vectors `gramSqrtFeature K` satisfy
`⟪gramSqrtFeature K i, gramSqrtFeature K j⟫ = K i j`. -/
theorem inner_gramSqrtFeature {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ}
    (hK : K.PosSemidef) (i j : ι) : ⟪gramSqrtFeature K i, gramSqrtFeature K j⟫ = K i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have hmul : (cfc Real.sqrt K * (cfc Real.sqrt K)ᵀ) i j = K i j := by
    rw [cfc_sqrt_mul_transpose_self hK]
  simpa [gramSqrtFeature, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, mul_comm] using
    hmul

/-- Every positive semidefinite matrix `K` on `ι` admits `gramSqrtFeature K` as an exact
Euclidean feature map for `(i, j) ↦ K i j`. -/
theorem hasFeatureMap_gramSqrtFeature {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ}
    (hK : K.PosSemidef) : HasFeatureMap (fun i j : ι => K i j) (gramSqrtFeature K) :=
  fun i j => (inner_gramSqrtFeature hK i j).symm

/-- The feature matrix `Φ` with rows `φ(x_i)ᵀ`. -/
@[expose] def featureMatrix {X ι κ : Type*} (φ : X → EuclideanSpace ℝ κ) (x : ι → X) :
    Matrix ι κ ℝ :=
  Matrix.of fun i j => φ (x i) j

/-- Defining formula for `featureMatrix`. -/
theorem featureMatrix_def {X ι κ : Type*} (φ : X → EuclideanSpace ℝ κ) (x : ι → X) :
    featureMatrix φ x = Matrix.of fun i j => φ (x i) j := rfl

/-- Entrywise evaluation of `featureMatrix`. -/
@[simp] theorem featureMatrix_apply {X ι κ : Type*} (φ : X → EuclideanSpace ℝ κ) (x : ι → X)
    (i : ι) (j : κ) : featureMatrix φ x i j = φ (x i) j := rfl

/-- The empirical kernel covariance matrix `(Fintype.card ι)⁻¹ • (Φᵀ * Φ)`. -/
@[expose] noncomputable def empiricalKernelCovariance {X ι κ : Type*} [Fintype ι]
    (φ : X → EuclideanSpace ℝ κ) (x : ι → X) : Matrix κ κ ℝ :=
  ((Fintype.card ι : ℝ)⁻¹) • ((featureMatrix φ x)ᵀ * featureMatrix φ x)

/-- Defining formula for `empiricalKernelCovariance`. -/
theorem empiricalKernelCovariance_def {X ι κ : Type*} [Fintype ι]
    (φ : X → EuclideanSpace ℝ κ) (x : ι → X) :
    empiricalKernelCovariance φ x =
      ((Fintype.card ι : ℝ)⁻¹) • ((featureMatrix φ x)ᵀ * featureMatrix φ x) := rfl

/-- Entrywise evaluation of `empiricalKernelCovariance`. -/
@[simp] theorem empiricalKernelCovariance_apply {X ι κ : Type*} [Fintype ι]
    (φ : X → EuclideanSpace ℝ κ) (x : ι → X) (r c : κ) :
    empiricalKernelCovariance φ x r c =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, φ (x i) r * φ (x i) c := by
  simp [empiricalKernelCovariance_def, Matrix.mul_apply, Matrix.transpose_apply]

/-- Every feature vector of a normalized kernel has squared norm `1`. -/
theorem norm_feature_sq_eq_one {X H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k : X → X → ℝ} (hk : IsNormalizedPDKernel k) {φ : X → H} (hφ : HasFeatureMap k φ)
    (x : X) : ‖φ x‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, ← hφ x x, hk.diag_one]

/-- Every feature vector of a normalized kernel has norm `1`. -/
theorem norm_feature_eq_one {X H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k : X → X → ℝ} (hk : IsNormalizedPDKernel k) {φ : X → H} (hφ : HasFeatureMap k φ)
    (x : X) : ‖φ x‖ = 1 := by
  have hsq := norm_feature_sq_eq_one hk hφ x
  nlinarith [norm_nonneg (φ x)]

/-- The sample Gram matrix factors as `K = Φ * Φᵀ`. -/
theorem sampleGramMatrix_eq_mul_transpose {X ι κ : Type*} [Fintype κ] {k : X → X → ℝ}
    {φ : X → EuclideanSpace ℝ κ} (hφ : HasFeatureMap k φ) (x : ι → X) :
    sampleGramMatrix k x = featureMatrix φ x * (featureMatrix φ x)ᵀ := by
  ext i j
  rw [sampleGramMatrix_apply, hφ (x i) (x j), EuclideanSpace.inner_eq_star_dotProduct]
  simp [Matrix.mul_apply, dotProduct, mul_comm]

/-- The normalized kernel matrix factors as `(Fintype.card ι)⁻¹ • (Φ * Φᵀ)`. -/
theorem normalizedKernelMatrix_eq_mul_transpose {X ι κ : Type*} [Fintype ι] [Fintype κ]
    {k : X → X → ℝ} {φ : X → EuclideanSpace ℝ κ} (hφ : HasFeatureMap k φ) (x : ι → X) :
    normalizedKernelMatrix k x =
      ((Fintype.card ι : ℝ)⁻¹) • (featureMatrix φ x * (featureMatrix φ x)ᵀ) := by
  rw [normalizedKernelMatrix_def, sampleGramMatrix_eq_mul_transpose hφ x]

/-- The empirical kernel covariance equals the sample average of rank-one outer products
`vecMulVec (φ (x i)) (φ (x i))`. -/
theorem empiricalKernelCovariance_eq_avg_vecMulVec {X ι κ : Type*} [Fintype ι]
    (φ : X → EuclideanSpace ℝ κ) (x : ι → X) :
    empiricalKernelCovariance φ x =
      ((Fintype.card ι : ℝ)⁻¹) • ∑ i : ι, Matrix.vecMulVec (φ (x i)) (φ (x i)) := by
  ext r c
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- The empirical kernel covariance matrix is positive semidefinite. -/
theorem empiricalKernelCovariance_posSemidef {X ι κ : Type*} [Fintype ι]
    (φ : X → EuclideanSpace ℝ κ) (x : ι → X) :
    (empiricalKernelCovariance φ x).PosSemidef := by
  rw [empiricalKernelCovariance_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.posSemidef_conjTranspose_mul_self (featureMatrix φ x)).smul
    (inv_nonneg.2 (Nat.cast_nonneg _))

/-- The empirical kernel covariance matrix is Hermitian. -/
theorem empiricalKernelCovariance_isHermitian {X ι κ : Type*} [Fintype ι]
    (φ : X → EuclideanSpace ℝ κ) (x : ι → X) :
    (empiricalKernelCovariance φ x).IsHermitian := by
  ext r c
  simp [Matrix.conjTranspose_apply, empiricalKernelCovariance_apply, mul_comm]

/-- For a normalized kernel and `1 ≤ Fintype.card ι`,
`(empiricalKernelCovariance φ x).trace = 1`. -/
theorem trace_empiricalKernelCovariance {X ι κ : Type*} [Fintype ι] [Fintype κ] {k : X → X → ℝ}
    (hk : IsNormalizedPDKernel k) {φ : X → EuclideanSpace ℝ κ} (hφ : HasFeatureMap k φ)
    (hι : 1 ≤ Fintype.card ι) (x : ι → X) : (empiricalKernelCovariance φ x).trace = 1 := by
  have hcard0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hsum : ∑ i : ι, ∑ j : κ, φ (x i) j * φ (x i) j = Fintype.card ι := by
    have hterm : ∀ i : ι, ∑ j : κ, φ (x i) j * φ (x i) j = 1 := fun i => by
      have hinner : ⟪φ (x i), φ (x i)⟫ = 1 := by rw [← hφ (x i) (x i), hk.diag_one]
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
      simpa [dotProduct, mul_comm] using hinner
    simp [hterm]
  simp only [Matrix.trace, Matrix.diag_apply, empiricalKernelCovariance_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm, hsum, inv_mul_cancel₀ hcard0]

private theorem sum_negMulLog_multiset_filter (s : Multiset ℝ) :
    ((s.filter (· ≠ 0)).map Real.negMulLog).sum = (s.map Real.negMulLog).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => by_cases ha : a = 0 <;> simp [ha, ih]

/-- For any rectangular matrix `A`, `Aᴴ * A` and `A * Aᴴ` have identical von Neumann entropy. -/
theorem vonNeumannEntropy_conjTranspose_mul_self_eq {𝕜 : Type*} [RCLike 𝕜] {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ 𝕜) :
    (Aᴴ * A).vonNeumannEntropy = (A * Aᴴ).vonNeumannEntropy := by
  have h1 := (Matrix.isHermitian_conjTranspose_mul_self A).vonNeumannEntropy_eq_sum_negMulLog
  have h2 := (Matrix.isHermitian_mul_conjTranspose_self A).vonNeumannEntropy_eq_sum_negMulLog
  have hm1 : (Finset.univ.val.map fun i => Real.negMulLog
      ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i)) =
      (Finset.univ.val.map (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues).map
        Real.negMulLog := (Multiset.map_map Real.negMulLog _ _).symm
  have hm2 : (Finset.univ.val.map fun i => Real.negMulLog
      ((Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues i)) =
      (Finset.univ.val.map (Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues).map
        Real.negMulLog := (Multiset.map_map Real.negMulLog _ _).symm
  rw [h1, h2, Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum, hm1, hm2]
  conv_lhs => rw [← sum_negMulLog_multiset_filter]
  conv_rhs => rw [← sum_negMulLog_multiset_filter]
  rw [Matrix.filter_map_eigenvalues_conjTranspose_mul_self A]

/-- Spectral equivalence between the normalized kernel matrix and the empirical kernel covariance:
both have identical von Neumann entropy. -/
theorem vonNeumannEntropy_normalizedKernelMatrix_eq_empiricalKernelCovariance {X ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {k : X → X → ℝ}
    {φ : X → EuclideanSpace ℝ κ} (hφ : HasFeatureMap k φ) (x : ι → X) :
    (normalizedKernelMatrix k x).vonNeumannEntropy =
      (empiricalKernelCovariance φ x).vonNeumannEntropy := by
  let A : Matrix ι κ ℝ := Real.sqrt (Fintype.card ι : ℝ)⁻¹ • featureMatrix φ x
  have hs : (Real.sqrt (Fintype.card ι : ℝ))⁻¹ * (Real.sqrt (Fintype.card ι : ℝ))⁻¹ =
      (Fintype.card ι : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hAA : A * Aᴴ = normalizedKernelMatrix k x := by
    rw [normalizedKernelMatrix_eq_mul_transpose hφ x]
    simp [A, Matrix.conjTranspose_eq_transpose_of_trivial, smul_smul, hs]
  have hAA' : Aᴴ * A = empiricalKernelCovariance φ x := by
    rw [empiricalKernelCovariance_def]
    simp [A, Matrix.conjTranspose_eq_transpose_of_trivial, smul_smul, hs]
  rw [← hAA, ← hAA', vonNeumannEntropy_conjTranspose_mul_self_eq A]

/-! ### Population Kernel Covariance Operator -/

section PopulationCovariance

namespace IsNormalizedPDKernel

/-- Scoped `ContinuousENorm` instance on real matrices aligned with the elementwise sup-norm
(`Matrix.Norms.Elementwise`), enabling Bochner integrability and integral lemmas for
`populationKernelCovariance` in downstream modules via `open scoped Matrix.IsNormalizedPDKernel`. -/
scoped instance instMatrixContinuousENorm {m n : Type*} [Fintype m] [Fintype n] :
    ContinuousENorm (Matrix m n ℝ) :=
  @ESeminormedAddMonoid.toContinuousENorm (Matrix m n ℝ)
    Matrix.seminormedAddCommGroup.toUniformSpace.toTopologicalSpace
    (@SeminormedAddGroup.toESeminormedAddMonoid (Matrix m n ℝ)
      Matrix.seminormedAddCommGroup.toSeminormedAddGroup)

end IsNormalizedPDKernel

open scoped Matrix.IsNormalizedPDKernel

/-- The population kernel covariance matrix `∫ ω, vecMulVec (φ (Xrv ω)) (φ (Xrv ω)) ∂P`. -/
@[expose] noncomputable def populationKernelCovariance {Ω X κ : Type*} [MeasurableSpace Ω]
    [Fintype κ] (P : MeasureTheory.Measure Ω) (Xrv : Ω → X) (φ : X → EuclideanSpace ℝ κ) :
    Matrix κ κ ℝ :=
  ∫ ω, Matrix.vecMulVec (φ (Xrv ω)) (φ (Xrv ω)) ∂P

/-- Defining formula for `populationKernelCovariance`. -/
theorem populationKernelCovariance_def {Ω X κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    (P : MeasureTheory.Measure Ω) (Xrv : Ω → X) (φ : X → EuclideanSpace ℝ κ) :
    populationKernelCovariance P Xrv φ =
      ∫ ω, Matrix.vecMulVec (φ (Xrv ω)) (φ (Xrv ω)) ∂P := rfl

private def vecMulVecContinuousMap (κ : Type*) :
    C(EuclideanSpace ℝ κ, Matrix κ κ ℝ) where
  toFun v := Matrix.vecMulVec v v
  continuous_toFun := continuous_pi fun i => continuous_pi fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous

private def matrixEntryCLM (κ : Type*) (i j : κ) : Matrix κ κ ℝ →L[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  cont := (continuous_apply j).comp (continuous_apply i)

private def matrixTraceCLM (κ : Type*) [Fintype κ] : Matrix κ κ ℝ →L[ℝ] ℝ where
  toLinearMap := Matrix.traceLinearMap κ ℝ ℝ
  cont := by
    classical
    change Continuous fun A : Matrix κ κ ℝ => ∑ i : κ, A i i
    refine Finset.univ.induction_on continuous_const fun i s hi ih => ?_
    simp only [Finset.sum_insert hi]
    exact ((continuous_apply i).comp (continuous_apply i) :
      Continuous fun A : Matrix κ κ ℝ => A i i).add ih

/-- Bochner integrability of the rank-one feature outer product under a finite measure. -/
theorem integrable_vecMulVec_feature {Ω X κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure P] {Xrv : Ω → X}
    {k : X → X → ℝ} (hk : IsNormalizedPDKernel k) {φ : X → EuclideanSpace ℝ κ}
    (hφ : HasFeatureMap k φ)
    (hmeas : MeasureTheory.AEStronglyMeasurable (fun ω => φ (Xrv ω)) P) :
    MeasureTheory.Integrable (fun ω => Matrix.vecMulVec (φ (Xrv ω)) (φ (Xrv ω))) P := by
  have haes := (vecMulVecContinuousMap κ).continuous.comp_aestronglyMeasurable hmeas
  refine MeasureTheory.Integrable.of_bound haes 1 (Filter.Eventually.of_forall fun ω => ?_)
  rw [Matrix.norm_le_iff zero_le_one]
  intro i j
  have hnorm : ‖φ (Xrv ω)‖ = 1 := norm_feature_eq_one hk hφ (Xrv ω)
  have hi : |φ (Xrv ω) i| ≤ 1 := by simpa [hnorm] using PiLp.norm_apply_le (φ (Xrv ω)) i
  have hj : |φ (Xrv ω) j| ≤ 1 := by simpa [hnorm] using PiLp.norm_apply_le (φ (Xrv ω)) j
  rw [Matrix.vecMulVec_apply, Real.norm_eq_abs, abs_mul]
  nlinarith [abs_nonneg (φ (Xrv ω) i), abs_nonneg (φ (Xrv ω) j)]

/-- Entrywise Bochner integral representation of `populationKernelCovariance`. -/
theorem populationKernelCovariance_apply {Ω X κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : MeasureTheory.Measure Ω} {Xrv : Ω → X} {φ : X → EuclideanSpace ℝ κ}
    (hint : MeasureTheory.Integrable (fun ω => Matrix.vecMulVec (φ (Xrv ω)) (φ (Xrv ω))) P)
    (i j : κ) :
    populationKernelCovariance P Xrv φ i j = ∫ ω, φ (Xrv ω) i * φ (Xrv ω) j ∂P := by
  rw [populationKernelCovariance_def]
  exact ((matrixEntryCLM κ i j).integral_comp_comm hint).symm

private theorem integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) P) :
    MeasureTheory.Integrable (fun ω => ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hsum, MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset P s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private theorem integral_sum_univ {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : MeasureTheory.Measure Ω) (f : ι → Ω → ℝ)
    (hf : ∀ i, MeasureTheory.Integrable (f i) P) :
    ∫ ω, ∑ i : ι, f i ω ∂P = ∑ i : ι, ∫ ω, f i ω ∂P :=
  integral_sum_finset P Finset.univ f fun i _ => hf i

/-- The population kernel covariance is positive semidefinite whenever the outer product field is
integrable. -/
theorem populationKernelCovariance_posSemidef_of_integrable {Ω X κ : Type*} [MeasurableSpace Ω]
    [Fintype κ] {P : MeasureTheory.Measure Ω} {Xrv : Ω → X} {φ : X → EuclideanSpace ℝ κ}
    (hint : MeasureTheory.Integrable (fun ω => Matrix.vecMulVec (φ (Xrv ω)) (φ (Xrv ω))) P) :
    (populationKernelCovariance P Xrv φ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, populationKernelCovariance_apply hint,
      mul_comm]
  · have hquad : star v ⬝ᵥ (populationKernelCovariance P Xrv φ).mulVec v =
        ∫ ω, (∑ i : κ, v i * φ (Xrv ω) i) ^ 2 ∂P := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, populationKernelCovariance_apply hint]
      have hint_entry : ∀ i j : κ,
          MeasureTheory.Integrable (fun ω => φ (Xrv ω) i * φ (Xrv ω) j) P := fun i j =>
        (matrixEntryCLM κ i j).integrable_comp hint
      have h1 : ∀ i : κ, v i * ∑ j : κ, (∫ ω, φ (Xrv ω) i * φ (Xrv ω) j ∂P) * v j =
          ∫ ω, v i * ∑ j : κ, φ (Xrv ω) i * φ (Xrv ω) j * v j ∂P := fun i => by
        have hsum : ∑ j : κ, (∫ ω, φ (Xrv ω) i * φ (Xrv ω) j ∂P) * v j =
            ∫ ω, ∑ j : κ, φ (Xrv ω) i * φ (Xrv ω) j * v j ∂P := by
          rw [integral_sum_univ P _ (fun j => (hint_entry i j).mul_const _)]
          exact Finset.sum_congr rfl fun j _ => (MeasureTheory.integral_mul_const _ _).symm
        rw [hsum, ← MeasureTheory.integral_const_mul]
      simp_rw [h1]
      rw [← integral_sum_univ P _ (fun i => MeasureTheory.Integrable.const_mul
        (integrable_sum_finset P _ _ fun j _ => (hint_entry i j).mul_const _) _)]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      dsimp only
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hquad]
    exact MeasureTheory.integral_nonneg fun ω => sq_nonneg _

/-- Under a normalized kernel and probability measure `P`, `populationKernelCovariance` is positive
semidefinite. -/
theorem populationKernelCovariance_posSemidef {Ω X κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {Xrv : Ω → X}
    {k : X → X → ℝ} (hk : IsNormalizedPDKernel k) {φ : X → EuclideanSpace ℝ κ}
    (hφ : HasFeatureMap k φ)
    (hmeas : MeasureTheory.AEStronglyMeasurable (fun ω => φ (Xrv ω)) P) :
    (populationKernelCovariance P Xrv φ).PosSemidef :=
  populationKernelCovariance_posSemidef_of_integrable (integrable_vecMulVec_feature hk hφ hmeas)

/-- Under a normalized kernel and probability measure `P`, `populationKernelCovariance` has
unit trace. -/
theorem trace_populationKernelCovariance {Ω X κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {Xrv : Ω → X}
    {k : X → X → ℝ} (hk : IsNormalizedPDKernel k) {φ : X → EuclideanSpace ℝ κ}
    (hφ : HasFeatureMap k φ)
    (hmeas : MeasureTheory.AEStronglyMeasurable (fun ω => φ (Xrv ω)) P) :
    (populationKernelCovariance P Xrv φ).trace = 1 := by
  have hint := integrable_vecMulVec_feature hk hφ hmeas
  rw [populationKernelCovariance_def]
  have htr : (∫ ω, Matrix.vecMulVec (φ (Xrv ω)) (φ (Xrv ω)) ∂P).trace =
      ∫ ω, (Matrix.vecMulVec (φ (Xrv ω)) (φ (Xrv ω))).trace ∂P := by
    have hcomm : ∫ ω, (matrixTraceCLM κ) (Matrix.vecMulVec (φ (Xrv ω)) (φ (Xrv ω))) ∂P =
        (matrixTraceCLM κ) (∫ ω, Matrix.vecMulVec (φ (Xrv ω)) (φ (Xrv ω)) ∂P) :=
      (matrixTraceCLM κ).integral_comp_comm hint
    simpa [matrixTraceCLM] using hcomm.symm
  rw [htr]
  have hintegrand : (fun ω => (Matrix.vecMulVec (φ (Xrv ω)) (φ (Xrv ω))).trace) = fun _ => 1 := by
    ext ω
    have hinner : ⟪φ (Xrv ω), φ (Xrv ω)⟫ = 1 := by rw [← hφ (Xrv ω) (Xrv ω), hk.diag_one]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simpa [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct, mul_comm] using
      hinner
  rw [hintegrand]
  simp

end PopulationCovariance

/-! ### Vendi Diversity Scores -/

/-- The logarithmic Vendi score of a finite sample `x` under kernel `k`. -/
@[expose] noncomputable def sampleLogVendi {X ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (x : ι → X) : ℝ :=
  (normalizedKernelMatrix k x).vonNeumannEntropy

/-- Defining formula for `sampleLogVendi`. -/
theorem sampleLogVendi_def {X ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (x : ι → X) :
    sampleLogVendi k x = (normalizedKernelMatrix k x).vonNeumannEntropy := rfl

/-- The Vendi score `exp(H((Fintype.card ι)⁻¹ K))` of a finite sample `x`. -/
@[expose] noncomputable def sampleVendi {X ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (x : ι → X) : ℝ :=
  Real.exp (sampleLogVendi k x)

/-- Defining formula for `sampleVendi`. -/
theorem sampleVendi_def {X ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (x : ι → X) :
    sampleVendi k x = Real.exp (sampleLogVendi k x) := rfl

/-- `sampleLogVendi k x` equals the von Neumann entropy of `empiricalKernelCovariance φ x`. -/
theorem sampleLogVendi_eq_empiricalKernelCovariance {X ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {k : X → X → ℝ} {φ : X → EuclideanSpace ℝ κ}
    (hφ : HasFeatureMap k φ) (x : ι → X) :
    sampleLogVendi k x = (empiricalKernelCovariance φ x).vonNeumannEntropy :=
  vonNeumannEntropy_normalizedKernelMatrix_eq_empiricalKernelCovariance hφ x

/-- `sampleVendi k x = Real.exp (empiricalKernelCovariance φ x).vonNeumannEntropy`. -/
theorem sampleVendi_eq_exp_empiricalKernelCovariance {X ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {k : X → X → ℝ} {φ : X → EuclideanSpace ℝ κ}
    (hφ : HasFeatureMap k φ) (x : ι → X) :
    sampleVendi k x = Real.exp (empiricalKernelCovariance φ x).vonNeumannEntropy := by
  rw [sampleVendi_def, sampleLogVendi_eq_empiricalKernelCovariance hφ x]

/-- For a normalized positive semidefinite kernel, `0 ≤ sampleLogVendi k x`. -/
theorem sampleLogVendi_nonneg {X ι : Type*} [Fintype ι] [DecidableEq ι] {k : X → X → ℝ}
    (hk : IsNormalizedPDKernel k) (x : ι → X) : 0 ≤ sampleLogVendi k x :=
  (normalizedKernelMatrix_posSemidef hk x).vonNeumannEntropy_nonneg
    (by simpa using trace_normalizedKernelMatrix_le_one hk x)

/-- For a normalized positive semidefinite kernel, `1 ≤ sampleVendi k x`. -/
theorem one_le_sampleVendi {X ι : Type*} [Fintype ι] [DecidableEq ι] {k : X → X → ℝ}
    (hk : IsNormalizedPDKernel k) (x : ι → X) : 1 ≤ sampleVendi k x := by
  rw [sampleVendi_def]
  exact Real.one_le_exp (sampleLogVendi_nonneg hk x)

/-- For `1 ≤ Fintype.card ι`, `sampleLogVendi k x ≤ Real.log (Fintype.card ι)`. -/
theorem sampleLogVendi_le_log {X ι : Type*} [Fintype ι] [DecidableEq ι] {k : X → X → ℝ}
    (hk : IsNormalizedPDKernel k) (hι : 1 ≤ Fintype.card ι) (x : ι → X) :
    sampleLogVendi k x ≤ Real.log (Fintype.card ι) := by
  simpa [sampleLogVendi_def] using
    (normalizedKernelMatrix_posSemidef hk x).vonNeumannEntropy_le_log_card
      (trace_normalizedKernelMatrix hk hι x)

/-- For `1 ≤ Fintype.card ι`, `sampleVendi k x ≤ Fintype.card ι`. -/
theorem sampleVendi_le_card {X ι : Type*} [Fintype ι] [DecidableEq ι] {k : X → X → ℝ}
    (hk : IsNormalizedPDKernel k) (hι : 1 ≤ Fintype.card ι) (x : ι → X) :
    sampleVendi k x ≤ Fintype.card ι := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (by omega)
  rw [sampleVendi_def]
  calc Real.exp (sampleLogVendi k x) ≤ Real.exp (Real.log (Fintype.card ι)) :=
        Real.exp_le_exp.2 (sampleLogVendi_le_log hk hι x)
    _ = Fintype.card ι := Real.exp_log hpos

/-- The population logarithmic Vendi score `H(C̃_X)`. -/
@[expose] noncomputable def populationLogVendi {Ω X κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    [DecidableEq κ] (P : MeasureTheory.Measure Ω) (Xrv : Ω → X)
    (φ : X → EuclideanSpace ℝ κ) : ℝ :=
  (populationKernelCovariance P Xrv φ).vonNeumannEntropy

/-- Defining formula for `populationLogVendi`. -/
theorem populationLogVendi_def {Ω X κ : Type*} [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ]
    (P : MeasureTheory.Measure Ω) (Xrv : Ω → X) (φ : X → EuclideanSpace ℝ κ) :
    populationLogVendi P Xrv φ = (populationKernelCovariance P Xrv φ).vonNeumannEntropy := rfl

/-- The population Vendi score `exp(H(C̃_X))`. -/
@[expose] noncomputable def populationVendi {Ω X κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    [DecidableEq κ] (P : MeasureTheory.Measure Ω) (Xrv : Ω → X)
    (φ : X → EuclideanSpace ℝ κ) : ℝ :=
  Real.exp (populationLogVendi P Xrv φ)

/-- Defining formula for `populationVendi`. -/
theorem populationVendi_def {Ω X κ : Type*} [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ]
    (P : MeasureTheory.Measure Ω) (Xrv : Ω → X) (φ : X → EuclideanSpace ℝ κ) :
    populationVendi P Xrv φ = Real.exp (populationLogVendi P Xrv φ) := rfl

/-- For a normalized kernel on a probability space, `0 ≤ populationLogVendi P Xrv φ`. -/
theorem populationLogVendi_nonneg {Ω X κ : Type*} [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {Xrv : Ω → X}
    {k : X → X → ℝ} (hk : IsNormalizedPDKernel k) {φ : X → EuclideanSpace ℝ κ}
    (hφ : HasFeatureMap k φ)
    (hmeas : MeasureTheory.AEStronglyMeasurable (fun ω => φ (Xrv ω)) P) :
    0 ≤ populationLogVendi P Xrv φ :=
  (populationKernelCovariance_posSemidef hk hφ hmeas).vonNeumannEntropy_nonneg
    (by simp [trace_populationKernelCovariance hk hφ hmeas])

/-- For a normalized kernel on a probability space, `1 ≤ populationVendi P Xrv φ`. -/
theorem one_le_populationVendi {Ω X κ : Type*} [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {Xrv : Ω → X}
    {k : X → X → ℝ} (hk : IsNormalizedPDKernel k) {φ : X → EuclideanSpace ℝ κ}
    (hφ : HasFeatureMap k φ)
    (hmeas : MeasureTheory.AEStronglyMeasurable (fun ω => φ (Xrv ω)) P) :
    1 ≤ populationVendi P Xrv φ := by
  rw [populationVendi_def]
  exact Real.one_le_exp (populationLogVendi_nonneg hk hφ hmeas)

/-- For `1 ≤ Fintype.card κ`, `populationVendi P Xrv φ ≤ Fintype.card κ`. -/
theorem populationVendi_le_card {Ω X κ : Type*} [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {Xrv : Ω → X}
    (hκ : 1 ≤ Fintype.card κ) {k : X → X → ℝ} (hk : IsNormalizedPDKernel k)
    {φ : X → EuclideanSpace ℝ κ} (hφ : HasFeatureMap k φ)
    (hmeas : MeasureTheory.AEStronglyMeasurable (fun ω => φ (Xrv ω)) P) :
    populationVendi P Xrv φ ≤ Fintype.card κ := by
  have hpos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 (by omega)
  have hle : populationLogVendi P Xrv φ ≤ Real.log (Fintype.card κ) := by
    simpa [populationLogVendi_def] using
      (populationKernelCovariance_posSemidef hk hφ hmeas).vonNeumannEntropy_le_log_card
        (trace_populationKernelCovariance hk hφ hmeas)
  rw [populationVendi_def]
  calc Real.exp (populationLogVendi P Xrv φ) ≤ Real.exp (Real.log (Fintype.card κ)) :=
        Real.exp_le_exp.2 hle
    _ = Fintype.card κ := Real.exp_log hpos

/-! ### Order-2 RKE Diversity Scores -/

/-- The inverse empirical order-2 RKE score `∑ i, ∑ j, (normalizedKernelMatrix k x i j)^2`. -/
@[expose] noncomputable def sampleInverseRKE {X ι : Type*} [Fintype ι] (k : X → X → ℝ)
    (x : ι → X) : ℝ :=
  ∑ i, ∑ j, (normalizedKernelMatrix k x i j) ^ 2

/-- Defining formula for `sampleInverseRKE`. -/
theorem sampleInverseRKE_def {X ι : Type*} [Fintype ι] (k : X → X → ℝ) (x : ι → X) :
    sampleInverseRKE k x = ∑ i, ∑ j, (normalizedKernelMatrix k x i j) ^ 2 := rfl

/-- The empirical order-2 RKE score `(sampleInverseRKE k x)⁻¹`. -/
@[expose] noncomputable def sampleRKE {X ι : Type*} [Fintype ι] (k : X → X → ℝ) (x : ι → X) : ℝ :=
  (sampleInverseRKE k x)⁻¹

/-- Defining formula for `sampleRKE`. -/
theorem sampleRKE_def {X ι : Type*} [Fintype ι] (k : X → X → ℝ) (x : ι → X) :
    sampleRKE k x = (sampleInverseRKE k x)⁻¹ := rfl

/-- The population inverse order-2 RKE score `∫ p, k(X(p.1), X(p.2))^2 ∂(P ⊗ P)`. -/
@[expose] noncomputable def populationInverseRKE {Ω X : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (Xrv : Ω → X) (k : X → X → ℝ) : ℝ :=
  ∫ p, (k (Xrv p.1) (Xrv p.2)) ^ 2 ∂(P.prod P)

/-- Defining formula for `populationInverseRKE`. -/
theorem populationInverseRKE_def {Ω X : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (Xrv : Ω → X) (k : X → X → ℝ) :
    populationInverseRKE P Xrv k = ∫ p, (k (Xrv p.1) (Xrv p.2)) ^ 2 ∂(P.prod P) := rfl

/-- The population order-2 RKE score `(populationInverseRKE P Xrv k)⁻¹`. -/
@[expose] noncomputable def populationRKE {Ω X : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (Xrv : Ω → X) (k : X → X → ℝ) : ℝ :=
  (populationInverseRKE P Xrv k)⁻¹

/-- Defining formula for `populationRKE`. -/
theorem populationRKE_def {Ω X : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (Xrv : Ω → X) (k : X → X → ℝ) :
    populationRKE P Xrv k = (populationInverseRKE P Xrv k)⁻¹ := rfl

/-- `sampleInverseRKE k x = ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, k (x i) (x j) ^ 2`. -/
theorem sampleInverseRKE_eq_avg_sq {X ι : Type*} [Fintype ι] (k : X → X → ℝ) (x : ι → X) :
    sampleInverseRKE k x = ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, k (x i) (x j) ^ 2 := by
  simp only [sampleInverseRKE_def, normalizedKernelMatrix_apply, mul_pow, ← Finset.mul_sum]
  ring

private theorem card_le_sum_sq_kernel {X ι : Type*} [Fintype ι] {k : X → X → ℝ}
    (hk : IsNormalizedPDKernel k) (x : ι → X) :
    (Fintype.card ι : ℝ) ≤ ∑ i, ∑ j, k (x i) (x j) ^ 2 := by
  have h1 : ∑ i : ι, k (x i) (x i) ^ 2 = Fintype.card ι := by simp [hk.diag_one]
  have h2 : ∑ i : ι, k (x i) (x i) ^ 2 ≤ ∑ i : ι, ∑ j : ι, k (x i) (x j) ^ 2 :=
    Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (fun j _ => sq_nonneg (k (x i) (x j))) (Finset.mem_univ i)
  linarith

/-- For a normalized kernel and `1 ≤ Fintype.card ι`, `0 < sampleInverseRKE k x`. -/
theorem sampleInverseRKE_pos {X ι : Type*} [Fintype ι] {k : X → X → ℝ}
    (hk : IsNormalizedPDKernel k) (hι : 1 ≤ Fintype.card ι) (x : ι → X) :
    0 < sampleInverseRKE k x := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (by omega)
  rw [sampleInverseRKE_eq_avg_sq]
  exact mul_pos (inv_pos.2 (sq_pos_of_pos hpos))
    (lt_of_lt_of_le hpos (card_le_sum_sq_kernel hk x))

/-- For a normalized positive semidefinite kernel, `sampleInverseRKE k x ≤ 1`. -/
theorem sampleInverseRKE_le_one {X ι : Type*} [Fintype ι] {k : X → X → ℝ}
    (hk : IsNormalizedPDKernel k) (x : ι → X) : sampleInverseRKE k x ≤ 1 := by
  rw [sampleInverseRKE_eq_avg_sq]
  have hsum : ∑ i : ι, ∑ j : ι, k (x i) (x j) ^ 2 ≤ (Fintype.card ι : ℝ) ^ 2 := by
    calc ∑ i : ι, ∑ j : ι, k (x i) (x j) ^ 2
        ≤ ∑ _i : ι, ∑ _j : ι, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => sq_kernel_le_one hk (x i) (x j)
      _ = (Fintype.card ι : ℝ) ^ 2 := by simp [sq]
  calc ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, k (x i) (x j) ^ 2
      ≤ ((Fintype.card ι : ℝ) ^ 2)⁻¹ * (Fintype.card ι : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (sq_nonneg _))
    _ ≤ 1 := inv_mul_le_one

/-- For a normalized positive semidefinite kernel and `1 ≤ Fintype.card ι`, `1 ≤ sampleRKE k x`. -/
theorem one_le_sampleRKE {X ι : Type*} [Fintype ι] {k : X → X → ℝ}
    (hk : IsNormalizedPDKernel k) (hι : 1 ≤ Fintype.card ι) (x : ι → X) :
    1 ≤ sampleRKE k x := by
  rw [sampleRKE_def]
  exact (one_le_inv₀ (sampleInverseRKE_pos hk hι x)).2 (sampleInverseRKE_le_one hk x)

/-- For a normalized positive semidefinite kernel and `1 ≤ Fintype.card ι`,
`sampleRKE k x ≤ Fintype.card ι`. -/
theorem sampleRKE_le_card {X ι : Type*} [Fintype ι] {k : X → X → ℝ}
    (hk : IsNormalizedPDKernel k) (hι : 1 ≤ Fintype.card ι) (x : ι → X) :
    sampleRKE k x ≤ Fintype.card ι := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (by omega)
  have hinv_ge : (Fintype.card ι : ℝ)⁻¹ ≤ sampleInverseRKE k x := by
    rw [sampleInverseRKE_eq_avg_sq]
    calc (Fintype.card ι : ℝ)⁻¹ = ((Fintype.card ι : ℝ) ^ 2)⁻¹ * (Fintype.card ι : ℝ) := by
          field_simp [hpos.ne']
      _ ≤ ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, k (x i) (x j) ^ 2 :=
          mul_le_mul_of_nonneg_left (card_le_sum_sq_kernel hk x) (inv_nonneg.2 (sq_nonneg _))
  rw [sampleRKE_def]
  calc (sampleInverseRKE k x)⁻¹ ≤ ((Fintype.card ι : ℝ)⁻¹)⁻¹ :=
        inv_anti₀ (inv_pos.2 hpos) hinv_ge
    _ = Fintype.card ι := inv_inv (Fintype.card ι : ℝ)

private theorem isProbabilityMeasure_normalizedCount {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] (hι : 1 ≤ Fintype.card ι) :
    MeasureTheory.IsProbabilityMeasure
      ((ENNReal.ofReal (Fintype.card ι : ℝ)⁻¹) • (MeasureTheory.Measure.count :
        MeasureTheory.Measure ι)) where
  measure_univ := by
    have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (by omega)
    simp only [smul_apply, MeasureTheory.Measure.count_univ,
      ENat.card_eq_coe_fintype_card, smul_eq_mul, ENat.toENNReal_coe]
    rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_natCast,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (by omega)) (ENNReal.natCast_ne_top _)]

/-- `sampleInverseRKE k x` coincides with `populationInverseRKE` under the uniform counting
probability measure on `ι`. -/
theorem sampleInverseRKE_eq_populationInverseRKE_uniform {X ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (k : X → X → ℝ)
    (hι : 1 ≤ Fintype.card ι) (x : ι → X) :
    sampleInverseRKE k x =
      populationInverseRKE
        ((ENNReal.ofReal (Fintype.card ι : ℝ)⁻¹) • MeasureTheory.Measure.count) x k := by
  let μ : MeasureTheory.Measure ι :=
    (ENNReal.ofReal (Fintype.card ι : ℝ)⁻¹) • MeasureTheory.Measure.count
  have : MeasureTheory.IsProbabilityMeasure μ := isProbabilityMeasure_normalizedCount hι
  have hnonneg : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  change sampleInverseRKE k x = populationInverseRKE μ x k
  rw [populationInverseRKE_def, MeasureTheory.integral_fintype
    (MeasureTheory.Integrable.of_finite), sampleInverseRKE_eq_avg_sq]
  have hreal : ∀ p : ι × ι, (μ.prod μ).real {p} = ((Fintype.card ι : ℝ) ^ 2)⁻¹ := fun p => by
    rw [← Set.singleton_prod_singleton, MeasureTheory.measureReal_def,
      MeasureTheory.Measure.prod_prod]
    simp only [μ, smul_apply, MeasureTheory.Measure.count_singleton,
      mul_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal hnonneg, smul_eq_mul]
    ring
  simp_rw [hreal, smul_eq_mul, ← Finset.mul_sum, Fintype.sum_prod_type]

/-- `sampleRKE k x` coincides with `populationRKE` under the uniform counting probability
measure on `ι`. -/
theorem sampleRKE_eq_populationRKE_uniform {X ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (k : X → X → ℝ) (hι : 1 ≤ Fintype.card ι) (x : ι → X) :
    sampleRKE k x =
      populationRKE
        ((ENNReal.ofReal (Fintype.card ι : ℝ)⁻¹) • MeasureTheory.Measure.count) x k := by
  rw [sampleRKE_def, populationRKE_def, sampleInverseRKE_eq_populationInverseRKE_uniform k hι x]

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- The Kronecker delta kernel on `Bool` is a normalized positive semidefinite kernel. -/
theorem isNormalizedPDKernel_boolDelta :
    IsNormalizedPDKernel (fun a b : Bool => if a = b then (1 : ℝ) else 0) := by
  let φ : Bool → EuclideanSpace ℝ Bool := fun a =>
    WithLp.toLp 2 (fun c : Bool => if a = c then (1 : ℝ) else 0)
  have hφ : HasFeatureMap (fun a b : Bool => if a = b then (1 : ℝ) else 0) φ := by
    intro a b
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    cases a <;> cases b <;> simp [φ, dotProduct]
  have hnorm : ∀ a : Bool, ‖φ a‖ = 1 := fun a => by
    have hsq : ‖φ a‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, ← hφ a a]
      simp
    nlinarith [norm_nonneg (φ a)]
  exact isNormalizedPDKernel_of_hasFeatureMap hφ hnorm

/-- On the balanced two-element sample `(false, true)` under the Kronecker delta kernel on `Bool`,
`sampleLogVendi` attains the maximum `Real.log 2`. -/
theorem sampleLogVendi_boolDelta_two :
    sampleLogVendi (fun a b : Bool => if a = b then (1 : ℝ) else 0)
      (fun i : Fin 2 => decide (i = 1)) = Real.log 2 := by
  have hmat : normalizedKernelMatrix (fun a b : Bool => if a = b then (1 : ℝ) else 0)
      (fun i : Fin 2 => decide (i = 1)) = ((2 : ℝ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [normalizedKernelMatrix_apply]
  rw [sampleLogVendi_def, hmat, Matrix.isHermitian_one.vonNeumannEntropy_smul]
  simp [Real.negMulLog, Matrix.trace_one, Fintype.card_fin]
  ring

/-- On the balanced two-element sample `(false, true)` under the Kronecker delta kernel on `Bool`,
`sampleVendi` attains the maximum `2`. -/
theorem sampleVendi_boolDelta_two :
    sampleVendi (fun a b : Bool => if a = b then (1 : ℝ) else 0)
      (fun i : Fin 2 => decide (i = 1)) = 2 := by
  rw [sampleVendi_def, sampleLogVendi_boolDelta_two, Real.exp_log (by norm_num)]

/-- On the balanced two-element sample `(false, true)` under the Kronecker delta kernel on `Bool`,
`sampleRKE` attains the maximum `2`. -/
theorem sampleRKE_boolDelta_two :
    sampleRKE (fun a b : Bool => if a = b then (1 : ℝ) else 0)
      (fun i : Fin 2 => decide (i = 1)) = 2 := by
  have hinv : sampleInverseRKE (fun a b : Bool => if a = b then (1 : ℝ) else 0)
      (fun i : Fin 2 => decide (i = 1)) = (2 : ℝ)⁻¹ := by
    rw [sampleInverseRKE_eq_avg_sq]
    simp only [Fintype.card_fin, Fin.sum_univ_two]
    norm_num
  rw [sampleRKE_def, hinv, inv_inv]

/-- Sharpness witness: the symmetric unit-diagonal kernel on `Bool` with off-diagonal entry `2`
fails to be positive semidefinite and hence is not an `IsNormalizedPDKernel`. -/
theorem not_isNormalizedPDKernel_boolTwoOffDiag :
    ¬ IsNormalizedPDKernel (fun a b : Bool => if a = b then (1 : ℝ) else 2) := by
  intro hk
  have h := sq_kernel_le_one hk false true
  norm_num at h

end

end Matrix
