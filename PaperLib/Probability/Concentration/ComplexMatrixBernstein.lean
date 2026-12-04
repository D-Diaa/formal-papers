module

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import PaperLib.Probability.RandomMatrix.Hermitization
public import TauCeti.LinearAlgebra.Matrix.Realify

import PaperLib.Probability.Concentration.MatrixBernstein.Covariance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Complex Rectangular Matrix Bernstein Inequalities

For complex rectangular random matrices `Matrix d₁ d₂ ℂ` under the Euclidean (`ℓ²`) operator norm
`Matrix.Norms.L2Operator`, this module establishes Tropp's rectangular complex Matrix Bernstein
inequality with ambient dimension prefactor `Fintype.card d₁ + Fintype.card d₂` (matching the
real square prefactor without an extra factor of `2` from complex-to-real embedding):

1. **Euclidean isometry of `Matrix.realify`**: using the complex-to-real block embedding
   `Matrix.realify : Matrix m n ℂ → Matrix (m ⊕ m) (n ⊕ n) ℝ`, constructs the canonical
   real-linear isometric equivalence
   `Matrix.realifyEuclideanEquiv : EuclideanSpace ℂ m ≃ₗᵢ[ℝ] EuclideanSpace ℝ (m ⊕ m)`
   (`realifyEuclideanEquiv_apply_inl`, `realifyEuclideanEquiv_apply_inr`,
   `realifyEuclideanEquiv_symm_apply`), and proves Euclidean operator intertwining
   `realifyEuclideanEquiv_toEuclideanLin` (complementing the `ℓ²` operator-norm preservation
   `Matrix.l2_opNorm_realify` from
   `PaperLib.Probability.Concentration.MatrixBernstein.Covariance`).
2. **Multiplicity-2 trace lower bound and chiral spectral symmetry**:
   * Using the complex structure `J = (Complex.I • (1 : Matrix m m ℂ)).realify` satisfying
     `Jᵀ * J = 1`, `Jᵀ = -J`, and `J * H.realify = H.realify * J`, every Hermitian matrix
     `H : Matrix m m ℂ` (`[Nonempty m]`) has a two-dimensional orthonormal eigenspace for
     `H.realify.lambdaMax`, yielding the doubled trace-exponential lower bound
     `2 * Real.exp (θ * H.realify.lambdaMax) ≤ (NormedSpace.exp (θ • H.realify)).trace`
     (`trace_exp_smul_realify_ge_two_mul_exp`).
   * Using `C = (chiralGrading d₁ d₂ ℂ).realify`, the realified Girko hermitization
     `(hermitize A).realify` on `(d₁ ⊕ d₂) ⊕ (d₁ ⊕ d₂)` anticommutes with `C`
     (`C * M = -(M * C)`, `C * C = 1`), giving chiral spectral symmetry
     `lambdaMax_neg_realify_hermitize` and
     `lambdaMax_realify_hermitize : (hermitize A).realify.lambdaMax = ‖A‖`.
3. **Rectangular complex Matrix Bernstein inequalities**:
   * `Matrix.complex_matrix_bernstein_norm`: for independent centered bounded complex random
     matrices `X i : Ω → Matrix d₁ d₂ ℂ` (`‖X i ω‖ ≤ R` a.e., `[Nonempty (d₁ ⊕ d₂)]`) with
     `‖∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᴴ ∂μ‖ ≤ v` and
     `‖∑ i ∈ s, ∫ ω, (X i ω)ᴴ * X i ω ∂μ‖ ≤ v`,
     `μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤ (card d₁ + card d₂) * exp (-(t^2 / 2) / (v + R*t/3))`.
   * `Matrix.complex_matrix_bernstein_norm_eq`: direct specialization with
     `v = max ‖∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᴴ ∂μ‖ ‖∑ i ∈ s, ∫ ω, (X i ω)ᴴ * X i ω ∂μ‖`.
   * `Matrix.complex_matrix_bernstein_norm_of_pos`: empty-dimension-safe `0 < t` variant.
4. **Concrete positive and boundary sharpness witnesses**:
   * `Matrix.complex_matrix_bernstein_witness`: `Fin 1 × Fin 2` independent complex phase
     matrices verifying nontrivial sub-unit tail concentration.
   * `Matrix.not_complex_matrix_bernstein_isEmpty_zero_threshold`: sharpness of
     `[Nonempty (d₁ ⊕ d₂)]` (or `0 < t`) on `Empty ⊕ Empty` at `t = 0`.

## Main declarations

* `Matrix.realifyEuclideanEquiv`, `Matrix.realifyEuclideanEquiv_apply_inl`,
  `Matrix.realifyEuclideanEquiv_apply_inr`, `Matrix.realifyEuclideanEquiv_symm_apply`,
  `Matrix.realifyEuclideanEquiv_toEuclideanLin`
* `Matrix.trace_exp_smul_realify_ge_two_mul_exp`, `Matrix.lambdaMax_neg_realify_hermitize`,
  `Matrix.lambdaMax_realify_hermitize`
* `Matrix.complex_matrix_bernstein_norm`, `Matrix.complex_matrix_bernstein_norm_eq`,
  `Matrix.complex_matrix_bernstein_norm_of_pos`
* `Matrix.complex_matrix_bernstein_witness`,
  `Matrix.not_complex_matrix_bernstein_isEmpty_zero_threshold`
-/

public section

noncomputable section

open Finset MeasureTheory NormedSpace PaperLib.Matrix ProbabilityTheory Set
open scoped ComplexOrder ENNReal InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Euclidean Isometry of `Matrix.realify` -/

section Realify

/-- Canonical `ℝ`-linear isometric equivalence between `EuclideanSpace ℂ m` and
`EuclideanSpace ℝ (m ⊕ m)`, splitting each complex coordinate into its real and imaginary
components across the two summands of `m ⊕ m`. -/
def realifyEuclideanEquiv (m : Type*) [Fintype m] :
    EuclideanSpace ℂ m ≃ₗᵢ[ℝ] EuclideanSpace ℝ (m ⊕ m) where
  toFun y := WithLp.toLp 2 (Sum.elim (fun j ↦ (y.ofLp j).re) (fun j ↦ (y.ofLp j).im))
  invFun z := WithLp.toLp 2 fun j : m ↦ ⟨z.ofLp (Sum.inl j), z.ofLp (Sum.inr j)⟩
  left_inv y := by ext j; simp
  right_inv z := by ext (j | j) <;> simp
  map_add' x y := by ext (j | j) <;> simp
  map_smul' r x := by ext (j | j) <;> simp
  norm_map' y := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]

/-- Evaluation of `Matrix.realifyEuclideanEquiv` on a left summand `Sum.inl j`. -/
@[simp, grind =]
theorem realifyEuclideanEquiv_apply_inl {m : Type*} [Fintype m]
    (y : EuclideanSpace ℂ m) (j : m) :
    realifyEuclideanEquiv m y (Sum.inl j) = (y j).re := by
  rfl

/-- Evaluation of `Matrix.realifyEuclideanEquiv` on a right summand `Sum.inr j`. -/
@[simp, grind =]
theorem realifyEuclideanEquiv_apply_inr {m : Type*} [Fintype m]
    (y : EuclideanSpace ℂ m) (j : m) :
    realifyEuclideanEquiv m y (Sum.inr j) = (y j).im := by
  rfl

/-- Evaluation of `(Matrix.realifyEuclideanEquiv m).symm` at coordinate `j`. -/
@[simp, grind =]
theorem realifyEuclideanEquiv_symm_apply {m : Type*} [Fintype m]
    (z : EuclideanSpace ℝ (m ⊕ m)) (j : m) :
    (realifyEuclideanEquiv m).symm z j = ⟨z (Sum.inl j), z (Sum.inr j)⟩ := by
  rfl

/-- `Matrix.realifyEuclideanEquiv` intertwines the complex Euclidean linear map of `A` with the
real Euclidean linear map of `A.realify`. -/
theorem realifyEuclideanEquiv_toEuclideanLin {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) (y : EuclideanSpace ℂ n) :
    realifyEuclideanEquiv m (A.toEuclideanLin y) =
      A.realify.toEuclideanLin (realifyEuclideanEquiv n y) := by
  ext (i | i)
  · change ((A *ᵥ y.ofLp) i).re = (A.realify *ᵥ (realifyEuclideanEquiv n y).ofLp) (Sum.inl i)
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, realify_apply_inl_inl,
      realify_apply_inl_inr, RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, Complex.re_sum,
      Complex.mul_re]
    change ∑ x, ((A i x).re * (y x).re - (A i x).im * (y x).im) =
      (∑ x, (A i x).re * realifyEuclideanEquiv n y (Sum.inl x)) +
        ∑ x, -(A i x).im * realifyEuclideanEquiv n y (Sum.inr x)
    simp only [realifyEuclideanEquiv_apply_inl, realifyEuclideanEquiv_apply_inr, neg_mul,
      ← Finset.sum_add_distrib, sub_eq_add_neg]
  · change ((A *ᵥ y.ofLp) i).im = (A.realify *ᵥ (realifyEuclideanEquiv n y).ofLp) (Sum.inr i)
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, realify_apply_inr_inl,
      realify_apply_inr_inr, RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, Complex.im_sum,
      Complex.mul_im]
    change ∑ x, ((A i x).re * (y x).im + (A i x).im * (y x).re) =
      (∑ x, (A i x).im * realifyEuclideanEquiv n y (Sum.inl x)) +
        ∑ x, (A i x).re * realifyEuclideanEquiv n y (Sum.inr x)
    simp only [realifyEuclideanEquiv_apply_inl, realifyEuclideanEquiv_apply_inr,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ add_comm _ _

private lemma l2_opNorm_toEuclideanLin_le {m n 𝕜 : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [RCLike 𝕜] (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  have h : A.toEuclideanLin x = WithLp.toLp 2 (A *ᵥ x.ofLp) := rfl
  rw [h]
  exact A.l2_opNorm_mulVec x

end Realify

/-! ### 2. Multiplicity-2 Trace Lower Bound and Chiral Spectral Symmetry -/

section SpectralSymmetry

private lemma trace_exp_smul_real_eq_sum {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (exp (c • A)).trace = ∑ i : d, Real.exp (c * hA.eigenvalues i) := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  have hcA : (c • A).IsHermitian := by rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]
  rw [← CFC.real_exp_eq_normedSpace_exp hcA.isSelfAdjoint,
    ← cfc_comp_smul c Real.exp A Real.continuous_exp.continuousOn hA.isSelfAdjoint, hA.trace_cfc]
  rfl

private lemma bessel_pair_sq_le_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u₁ u₂ : E} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₁₂ : ⟪u₁, u₂⟫_ℝ = 0)
    {x : E} (hx : ‖x‖ = 1) :
    ⟪x, u₁⟫_ℝ ^ 2 + ⟪x, u₂⟫_ℝ ^ 2 ≤ 1 := by
  have h11 : ⟪u₁, u₁⟫_ℝ = 1 := by simp only [real_inner_self_eq_norm_sq, hu₁, one_pow]
  have h22 : ⟪u₂, u₂⟫_ℝ = 1 := by simp only [real_inner_self_eq_norm_sq, hu₂, one_pow]
  have hxx : ⟪x, x⟫_ℝ = 1 := by simp only [real_inner_self_eq_norm_sq, hx, one_pow]
  have h21 : ⟪u₂, u₁⟫_ℝ = 0 := by rw [real_inner_comm, hu₁₂]
  have h1x : ⟪u₁, x⟫_ℝ = ⟪x, u₁⟫_ℝ := (real_inner_comm u₁ x).symm
  have h2x : ⟪u₂, x⟫_ℝ = ⟪x, u₂⟫_ℝ := (real_inner_comm u₂ x).symm
  have hnonneg : 0 ≤ ⟪x - ⟪x, u₁⟫_ℝ • u₁ - ⟪x, u₂⟫_ℝ • u₂,
      x - ⟪x, u₁⟫_ℝ • u₁ - ⟪x, u₂⟫_ℝ • u₂⟫_ℝ := real_inner_self_nonneg
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, h11, h22, hxx, hu₁₂, h21, h1x, h2x] at hnonneg
  nlinarith only [hnonneg]

private lemma norm_eq_one_of_dotProduct_eq_one {d : Type*} [Fintype d]
    (v : EuclideanSpace ℝ d) (hv : v.ofLp ⬝ᵥ v.ofLp = 1) : ‖v‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  have hi := (inner_self_eq_norm_sq_to_K (𝕜 := ℝ) v).symm
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hi
  simpa only [one_pow, RCLike.ofReal_real_eq_id, id_eq, star_trivial, hv] using hi

/-- **Multiplicity-2 trace-exponential lower bound** for realified Hermitian complex matrices:
if `H : Matrix m m ℂ` is Hermitian with `[Nonempty m]`, then for every `θ : ℝ`,
`2 * Real.exp (θ * H.realify.lambdaMax) ≤ (NormedSpace.exp (θ • H.realify)).trace`. -/
theorem trace_exp_smul_realify_ge_two_mul_exp {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) (θ : ℝ) :
    2 * Real.exp (θ * H.realify.lambdaMax) ≤ (exp (θ • H.realify)).trace := by
  set RH : Matrix (m ⊕ m) (m ⊕ m) ℝ := H.realify
  have hRH : RH.IsHermitian := isHermitian_iff_isSymm.mpr hH.isSymm_realify
  set J : Matrix (m ⊕ m) (m ⊕ m) ℝ := (Complex.I • (1 : Matrix m m ℂ)).realify
  have hJ_mul : Jᵀ * J = 1 := by
    have hI : (Complex.I • (1 : Matrix m m ℂ))ᴴ * (Complex.I • (1 : Matrix m m ℂ)) = 1 := by
      ext i j
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    rw [← realify_conjTranspose, ← realify_mul, hI, realify_one]
  have hJ_skew : Jᵀ = -J := by
    have hI : (Complex.I • (1 : Matrix m m ℂ))ᴴ = -(Complex.I • (1 : Matrix m m ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, eq_comm]
    rw [← realify_conjTranspose, hI, realify_neg]
  have hJ_comm : J * RH = RH * J := by
    have hI : (Complex.I • (1 : Matrix m m ℂ)) * H = H * (Complex.I • (1 : Matrix m m ℂ)) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    rw [← realify_mul, hI, realify_mul]
  let b := hRH.eigenvectorBasis
  obtain ⟨i₀, hi₀⟩ := hRH.exists_eigenvalues_eq_lambdaMax
  obtain ⟨u₁, hu₁_eq⟩ : ∃ u₁ : EuclideanSpace ℝ (m ⊕ m), u₁ = b i₀ := ⟨b i₀, rfl⟩
  have hu₁_norm : ‖u₁‖ = 1 := hu₁_eq ▸ b.norm_eq_one i₀
  have hu₁_self : u₁.ofLp ⬝ᵥ u₁.ofLp = 1 := by
    have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℝ) u₁
    rw [EuclideanSpace.inner_eq_star_dotProduct, hu₁_norm] at hi
    simpa only [one_pow, RCLike.ofReal_real_eq_id, id_eq, star_trivial] using hi
  let u₂ : EuclideanSpace ℝ (m ⊕ m) := WithLp.toLp 2 (J *ᵥ u₁.ofLp)
  have hu₂_self : u₂.ofLp ⬝ᵥ u₂.ofLp = 1 := by
    change (J *ᵥ u₁.ofLp) ⬝ᵥ (J *ᵥ u₁.ofLp) = 1
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hJ_mul, one_mulVec, hu₁_self]
  have hu₂_norm : ‖u₂‖ = 1 := norm_eq_one_of_dotProduct_eq_one u₂ hu₂_self
  have hu₁₂ : ⟪u₁, u₂⟫_ℝ = 0 := by
    have hneg : ⟪u₁, u₂⟫_ℝ = -⟪u₁, u₂⟫_ℝ := by
      calc ⟪u₁, u₂⟫_ℝ
          = u₁.ofLp ⬝ᵥ (J *ᵥ u₁.ofLp) := by
              simp [u₂, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        _ = u₁.ofLp ⬝ᵥ (Jᵀ *ᵥ u₁.ofLp) := by
            rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
        _ = u₁.ofLp ⬝ᵥ ((-J) *ᵥ u₁.ofLp) := by rw [hJ_skew]
        _ = -(u₁.ofLp ⬝ᵥ (J *ᵥ u₁.ofLp)) := by rw [neg_mulVec, dotProduct_neg]
        _ = -⟪u₁, u₂⟫_ℝ := by
              simp [u₂, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    linarith only [hneg]
  have hu₁_eig : RH *ᵥ u₁.ofLp = RH.lambdaMax • u₁.ofLp := by
    rw [hu₁_eq, ← hi₀]
    simpa only [RCLike.real_smul_eq_coe_smul] using hRH.mulVec_eigenvectorBasis i₀
  have hu₂_eig : RH *ᵥ u₂.ofLp = RH.lambdaMax • u₂.ofLp := by
    change RH *ᵥ (J *ᵥ u₁.ofLp) = RH.lambdaMax • (J *ᵥ u₁.ofLp)
    calc RH *ᵥ (J *ᵥ u₁.ofLp)
        = (RH * J) *ᵥ u₁.ofLp := mulVec_mulVec u₁.ofLp RH J
      _ = (J * RH) *ᵥ u₁.ofLp := by rw [hJ_comm]
      _ = J *ᵥ (RH *ᵥ u₁.ofLp) := (mulVec_mulVec u₁.ofLp J RH).symm
      _ = J *ᵥ (RH.lambdaMax • u₁.ofLp) := by rw [hu₁_eig]
      _ = RH.lambdaMax • (J *ᵥ u₁.ofLp) := mulVec_smul J RH.lambdaMax u₁.ofLp
  let w : m ⊕ m → ℝ := fun k ↦ ⟪b k, u₁⟫_ℝ ^ 2 + ⟪b k, u₂⟫_ℝ ^ 2
  have hw_le : ∀ k : m ⊕ m, w k ≤ 1 := fun k ↦
    bessel_pair_sq_le_one hu₁_norm hu₂_norm hu₁₂ (b.norm_eq_one k)
  have hw_vanish : ∀ k : m ⊕ m, hRH.eigenvalues k ≠ RH.lambdaMax → w k = 0 := by
    intro k hne
    have hk1 : ⟪b k, u₁⟫_ℝ = 0 := by
      have hki : k ≠ i₀ := fun h ↦ hne (h ▸ hi₀)
      simpa only [hu₁_eq, real_inner_comm] using b.orthonormal.2 hki
    have hk2 : ⟪b k, u₂⟫_ℝ = 0 := by
      have hsymm : ⟪RH.toEuclideanLin (b k), u₂⟫_ℝ = ⟪b k, RH.toEuclideanLin u₂⟫_ℝ := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, star_trivial]
        rw [dotProduct_mulVec, ← mulVec_transpose, hRH.isSymm.eq]
      have h1 : ⟪RH.toEuclideanLin (b k), u₂⟫_ℝ = hRH.eigenvalues k * ⟪b k, u₂⟫_ℝ := by
        have hbk : RH.toEuclideanLin (b k) = hRH.eigenvalues k • b k := by
          apply WithLp.ofLp_injective 2
          simpa only [toLpLin_apply, WithLp.ofLp_smul, RCLike.real_smul_eq_coe_smul] using
            hRH.mulVec_eigenvectorBasis k
        rw [hbk, inner_smul_left, RCLike.conj_to_real]
      have h2 : ⟪b k, RH.toEuclideanLin u₂⟫_ℝ = RH.lambdaMax * ⟪b k, u₂⟫_ℝ := by
        have hbu : RH.toEuclideanLin u₂ = RH.lambdaMax • u₂ := by
          apply WithLp.ofLp_injective 2
          simpa only [toLpLin_apply, WithLp.ofLp_smul] using hu₂_eig
        rw [hbu, inner_smul_right]
      have hmul : (hRH.eigenvalues k - RH.lambdaMax) * ⟪b k, u₂⟫_ℝ = 0 := by
        rw [sub_mul, ← h1, ← h2, hsymm, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
    simp [w, hk1, hk2]
  have hsum_sq : ∀ u : EuclideanSpace ℝ (m ⊕ m),
      ∑ k : m ⊕ m, ⟪b k, u⟫_ℝ ^ 2 = ‖u‖ ^ 2 := by
    intro u
    rw [← b.repr.norm_map u]
    simp only [EuclideanSpace.norm_sq_eq, OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs,
      sq_abs]
  have hw_sum : ∑ k : m ⊕ m, w k = 2 := by
    simp only [w, Finset.sum_add_distrib, hsum_sq u₁, hsum_sq u₂, hu₁_norm, hu₂_norm, one_pow]
    norm_num
  rw [trace_exp_smul_real_eq_sum hRH θ]
  calc 2 * Real.exp (θ * RH.lambdaMax)
      = (∑ k : m ⊕ m, w k) * Real.exp (θ * RH.lambdaMax) := by rw [hw_sum]
    _ = ∑ k : m ⊕ m, w k * Real.exp (θ * RH.lambdaMax) := Finset.sum_mul _ _ _
    _ ≤ ∑ k : m ⊕ m, Real.exp (θ * hRH.eigenvalues k) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hkeq : hRH.eigenvalues k = RH.lambdaMax
        · rw [hkeq]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (hw_le k)
        · rw [hw_vanish k hkeq, zero_mul]
          exact (Real.exp_pos _).le

private lemma lambdaMax_neg_realify_hermitize_le {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] (A : Matrix d₁ d₂ ℂ) :
    (-(hermitize A).realify).lambdaMax ≤ (hermitize A).realify.lambdaMax := by
  by_cases hd : Nonempty ((d₁ ⊕ d₂) ⊕ (d₁ ⊕ d₂))
  · have _ : Nonempty ((d₁ ⊕ d₂) ⊕ (d₁ ⊕ d₂)) := hd
    let M := (hermitize A).realify
    let C := (chiralGrading d₁ d₂ ℂ).realify
    have hM : M.IsSymm := (isHermitian_hermitize A).isSymm_realify
    have hC_symm : Cᵀ = C := by
      rw [← realify_conjTranspose, (isHermitian_chiralGrading d₁ d₂ ℂ).eq]
    have hC_sq : C * C = 1 := by
      rw [← realify_mul, chiralGrading_mul_self, realify_one]
    have hC_anti : C * M = -(M * C) := by
      rw [← realify_mul, chiralGrading_mul_hermitize, realify_neg, realify_mul]
    have hle :
        M ≤ M.lambdaMax • (1 : Matrix ((d₁ ⊕ d₂) ⊕ (d₁ ⊕ d₂)) ((d₁ ⊕ d₂) ⊕ (d₁ ⊕ d₂)) ℝ) :=
      (hM.lambdaMax_le_iff_le_smul_one M.lambdaMax).mp le_rfl
    have hpsd : (Cᴴ *
        (M.lambdaMax • (1 : Matrix ((d₁ ⊕ d₂) ⊕ (d₁ ⊕ d₂)) ((d₁ ⊕ d₂) ⊕ (d₁ ⊕ d₂)) ℝ) - M) *
        C).PosSemidef :=
      (Matrix.le_iff.mp hle).conjTranspose_mul_mul_same C
    have hconj : Cᴴ *
        (M.lambdaMax • (1 : Matrix ((d₁ ⊕ d₂) ⊕ (d₁ ⊕ d₂)) ((d₁ ⊕ d₂) ⊕ (d₁ ⊕ d₂)) ℝ) - M) *
        C = M.lambdaMax • 1 - (-M) := by
      rw [conjTranspose_eq_transpose_of_trivial, hC_symm, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hC_sq, hC_anti, Matrix.neg_mul,
        Matrix.mul_assoc, hC_sq, Matrix.mul_one]
    rw [hconj, ← Matrix.le_iff, ← hM.neg.lambdaMax_le_iff_le_smul_one] at hpsd
    exact hpsd
  · have _ : IsEmpty ((d₁ ⊕ d₂) ⊕ (d₁ ⊕ d₂)) := not_nonempty_iff.mp hd
    simp

/-- Chiral spectral symmetry for realified Girko hermitizations:
`(-(hermitize A).realify).lambdaMax = (hermitize A).realify.lambdaMax`. -/
theorem lambdaMax_neg_realify_hermitize {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] (A : Matrix d₁ d₂ ℂ) :
    (-(hermitize A).realify).lambdaMax = (hermitize A).realify.lambdaMax := by
  refine le_antisymm (lambdaMax_neg_realify_hermitize_le A) ?_
  have hneg := lambdaMax_neg_realify_hermitize_le (-A)
  rwa [hermitize_neg, realify_neg, neg_neg] at hneg

/-- The largest real eigenvalue of `(PaperLib.Matrix.hermitize A).realify` equals the Euclidean
operator norm `‖A‖`. -/
@[simp]
theorem lambdaMax_realify_hermitize {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] (A : Matrix d₁ d₂ ℂ) :
    (hermitize A).realify.lambdaMax = ‖A‖ := by
  have hsymm : (hermitize A).realify.IsSymm := (isHermitian_hermitize A).isSymm_realify
  calc (hermitize A).realify.lambdaMax
      = max (hermitize A).realify.lambdaMax (-(hermitize A).realify).lambdaMax := by
          rw [lambdaMax_neg_realify_hermitize, max_self]
    _ = ‖(hermitize A).realify‖ := hsymm.l2_opNorm_eq_max_lambdaMax.symm
    _ = ‖hermitize A‖ := l2_opNorm_realify (hermitize A)
    _ = ‖A‖ := l2_opNorm_hermitize A

end SpectralSymmetry

/-! ### 3. Rectangular Complex Matrix Bernstein Inequalities -/

section ComplexMatrixBernstein

private lemma continuous_hMul_complexMatrix {l m n : Type*} [Fintype m] :
    Continuous (fun p : Matrix l m ℂ × Matrix m n ℂ ↦ p.1 * p.2) := by
  refine continuous_matrix fun i j ↦ ?_
  change Continuous fun p : Matrix l m ℂ × Matrix m n ℂ ↦ ∑ k : m, p.1 i k * p.2 k j
  fun_prop

private lemma continuous_conjTranspose_complexMatrix {m n : Type*} :
    Continuous (conjTranspose : Matrix m n ℂ → Matrix n m ℂ) :=
  continuous_matrix fun i j ↦ continuous_star.comp (continuous_apply_apply j i)

private lemma continuous_trace_real_local {d : Type*} [Fintype d] :
    Continuous (Matrix.trace : Matrix d d ℝ → ℝ) := by
  change Continuous fun M : Matrix d d ℝ ↦ ∑ i : d, M i i
  fun_prop

private lemma continuous_exp_real_local {d : Type*} [Fintype d] [DecidableEq d] :
    Continuous (exp : Matrix d d ℝ → Matrix d d ℝ) := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ (Matrix d d ℝ)
  exact NormedSpace.exp_continuous

private lemma norm_exp_le_of_symm_local {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsSymm) {r : ℝ} (hAr : ‖A‖ ≤ r) : ‖exp A‖ ≤ Real.exp r := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  have hH := isHermitian_iff_isSymm.mpr hA
  rw [← CFC.real_exp_eq_normedSpace_exp hH.isSelfAdjoint]
  refine norm_cfc_le (Real.exp_nonneg r) fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg x)]
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  have hle : hH.eigenvalues i ≤ ‖A‖ :=
    (le_abs_self _).trans (by
      rw [hH.l2_opNorm_eq_norm_eigenvalues]
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i)
  exact Real.exp_le_exp.mpr (hle.trans hAr)

private lemma aemeasurable_finsetSum_real {d ι Ω : Type*} [Finite d] [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ι → Ω → Matrix d d ℝ} (hZm : ∀ i, AEMeasurable (Z i) μ) (s : Finset ι) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, Z i ω) μ := by
  classical
  let _ : Fintype d := Fintype.ofFinite d
  induction s using Finset.induction with
  | empty => exact aemeasurable_const
  | @insert a s' ha ih => simp_rw [Finset.sum_insert ha]; exact (hZm a).add ih

private lemma isSymm_integral_real {d Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → Matrix d d ℝ} (hf_int : Integrable f μ)
    (hf_symm : ∀ᵐ ω ∂μ, (f ω).IsSymm) : (∫ ω, f ω ∂μ).IsSymm := by
  let T : Matrix d d ℝ →L[ℝ] Matrix d d ℝ := LinearMap.toContinuousLinearMap
    { toFun := transpose, map_add' := transpose_add, map_smul' := transpose_smul }
  have hT : (∫ ω, f ω ∂μ)ᵀ = ∫ ω, (f ω)ᵀ ∂μ := (T.integral_comp_comm hf_int).symm
  change (∫ ω, f ω ∂μ)ᵀ = ∫ ω, f ω ∂μ
  rw [hT]
  exact integral_congr_ae hf_symm

private lemma l2_opNorm_fromBlocks_diag_le {d₁ d₂ 𝕜 : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] [RCLike 𝕜] (B₁ : Matrix d₁ d₁ 𝕜) (B₂ : Matrix d₂ d₂ 𝕜) :
    ‖fromBlocks B₁ 0 0 B₂‖ ≤ max ‖B₁‖ ‖B₂‖ := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg B₁)) fun w ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hnorm_sum (x : EuclideanSpace 𝕜 (d₁ ⊕ d₂)) :
      ‖x‖ ^ 2 = ‖WithLp.toLp 2 (x.ofLp ∘ Sum.inl)‖ ^ 2 +
        ‖WithLp.toLp 2 (x.ofLp ∘ Sum.inr)‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Function.comp_apply]
  let u : EuclideanSpace 𝕜 d₁ := WithLp.toLp 2 (w.ofLp ∘ Sum.inl)
  let v : EuclideanSpace 𝕜 d₂ := WithLp.toLp 2 (w.ofLp ∘ Sum.inr)
  have hw_apply : ((fromBlocks B₁ 0 0 B₂).toEuclideanLin w).ofLp =
      Sum.elim (B₁ *ᵥ u.ofLp) (B₂ *ᵥ v.ofLp) := by
    simp [u, v, toLpLin_apply, fromBlocks_mulVec]
  have hBw : ‖(fromBlocks B₁ 0 0 B₂).toEuclideanLin w‖ ^ 2 =
      ‖B₁.toEuclideanLin u‖ ^ 2 + ‖B₂.toEuclideanLin v‖ ^ 2 := by
    rw [hnorm_sum, hw_apply]
    simp [u, v, toLpLin_apply, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hu : ‖B₁.toEuclideanLin u‖ ^ 2 ≤ max ‖B₁‖ ‖B₂‖ ^ 2 * ‖u‖ ^ 2 := by
    calc ‖B₁.toEuclideanLin u‖ ^ 2
        ≤ (‖B₁‖ * ‖u‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_toEuclideanLin_le B₁ u) 2
      _ = ‖B₁‖ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ _
      _ ≤ max ‖B₁‖ ‖B₂‖ ^ 2 * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2) (sq_nonneg _)
  have hv : ‖B₂.toEuclideanLin v‖ ^ 2 ≤ max ‖B₁‖ ‖B₂‖ ^ 2 * ‖v‖ ^ 2 := by
    calc ‖B₂.toEuclideanLin v‖ ^ 2
        ≤ (‖B₂‖ * ‖v‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_toEuclideanLin_le B₂ v) 2
      _ = ‖B₂‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ _
      _ ≤ max ‖B₁‖ ‖B₂‖ ^ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2) (sq_nonneg _)
  change ‖(fromBlocks B₁ 0 0 B₂).toEuclideanLin w‖ ^ 2 ≤ (max ‖B₁‖ ‖B₂‖ * ‖w‖) ^ 2
  calc ‖(fromBlocks B₁ 0 0 B₂).toEuclideanLin w‖ ^ 2
      = ‖B₁.toEuclideanLin u‖ ^ 2 + ‖B₂.toEuclideanLin v‖ ^ 2 := hBw
    _ ≤ max ‖B₁‖ ‖B₂‖ ^ 2 * ‖u‖ ^ 2 + max ‖B₁‖ ‖B₂‖ ^ 2 * ‖v‖ ^ 2 := add_le_add hu hv
    _ = max ‖B₁‖ ‖B₂‖ ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by ring
    _ = (max ‖B₁‖ ‖B₂‖ * ‖w‖) ^ 2 := by rw [← hnorm_sum w, mul_pow]

private lemma integrable_trace_exp_smul_real {d Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → Matrix d d ℝ} (hYm : AEMeasurable Y μ) (hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm)
    {B : ℝ} (hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ B) {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun ω ↦ (exp (θ • Y ω)).trace) μ := by
  have hc : Continuous fun M : Matrix d d ℝ ↦ (exp (θ • M)).trace :=
    (continuous_trace_real_local (d := d)).comp
      ((continuous_exp_real_local (d := d)).comp (continuous_const_smul θ))
  refine Integrable.of_bound (hc.measurable.comp_aemeasurable hYm).aestronglyMeasurable
    ((Fintype.card d : ℝ) * Real.exp (θ * B)) ?_
  filter_upwards [hYs, hYb] with ω hs hb
  refine (norm_trace_le_card_mul_l2_opNorm _).trans (mul_le_mul_of_nonneg_left
    (norm_exp_le_of_symm_local (hs.smul θ) ?_) (Nat.cast_nonneg _))
  simpa only [norm_smul, Real.norm_of_nonneg hθ] using mul_le_mul_of_nonneg_left hb hθ

private lemma trace_exp_smul_real_le_card_mul_exp {d : Type*} [Fintype d] [DecidableEq d]
    {V : Matrix d d ℝ} (hV : V.IsSymm) {g : ℝ} (hg : 0 ≤ g) :
    (exp (g • V)).trace ≤ (Fintype.card d : ℝ) * Real.exp (g * ‖V‖) := by
  have hH : V.IsHermitian := isHermitian_iff_isSymm.mpr hV
  rw [trace_exp_smul_real_eq_sum hH g]
  refine (sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ((hH.le_lambdaMax_eigenvalues i).trans hV.lambdaMax_le_norm)
      hg)).trans_eq ?_
  simp [sum_const, nsmul_eq_mul]

/-- **Rectangular Complex Matrix Bernstein Inequality (Tropp)**:
for mutually independent, a.e. measurable, centered, bounded complex random matrices
`X i : Ω → Matrix d₁ d₂ ℂ` (`i ∈ s`, `‖X i ω‖ ≤ R` a.e.) on a probability space `(Ω, μ)` with
`[Nonempty (d₁ ⊕ d₂)]` and matrix variance bounds
`‖∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᴴ ∂μ‖ ≤ v` and
`‖∑ i ∈ s, ∫ ω, (X i ω)ᴴ * X i ω ∂μ‖ ≤ v`, for every `t ≥ 0`:
`μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤ (card d₁ + card d₂) * exp (-(t^2 / 2) / (v + R * t / 3))`. -/
theorem complex_matrix_bernstein_norm
    {d₁ d₂ ι Ω : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    [Nonempty (d₁ ⊕ d₂)] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → Matrix d₁ d₂ ℂ} (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι} {R : ℝ} (hR : 0 ≤ R)
    (hX_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ R)
    {v : ℝ}
    (hv_left : ‖∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᴴ ∂μ‖ ≤ v)
    (hv_right : ‖∑ i ∈ s, ∫ ω, (X i ω)ᴴ * X i ω ∂μ‖ ≤ v)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
      ((Fintype.card d₁ + Fintype.card d₂ : ℕ) : ℝ) *
        Real.exp (-(t ^ 2 / 2) / (v + R * t / 3)) := by
  let d := (d₁ ⊕ d₂) ⊕ (d₁ ⊕ d₂)
  let φLM : Matrix d₁ d₂ ℂ →ₗ[ℝ] Matrix d d ℝ :=
    { toFun := fun A ↦ (hermitize A).realify
      map_add' := fun A B ↦ by rw [hermitize_add, realify_add]
      map_smul' := fun r A ↦ by rw [hermitize_real_smul, realify_smul, RingHom.id_apply] }
  let φ : Matrix d₁ d₂ ℂ →L[ℝ] Matrix d d ℝ := φLM.mkContinuous 1 fun A ↦ by
    change ‖(hermitize A).realify‖ ≤ 1 * ‖A‖
    rw [l2_opNorm_realify, l2_opNorm_hermitize, one_mul]
  let Z : ι → Ω → Matrix d d ℝ := fun i ω ↦ φ (X i ω)
  have hZ_ind : iIndepFun Z μ := hX_ind.comp (fun _ ↦ φ) (fun _ ↦ φ.continuous.measurable)
  have hZ_meas : ∀ i, AEMeasurable (Z i) μ :=
    fun i ↦ φ.continuous.measurable.comp_aemeasurable (hX_meas i)
  have hZ_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm :=
    fun _ _ ↦ Filter.Eventually.of_forall fun ω ↦ (isHermitian_hermitize (X _ ω)).isSymm_realify
  have hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0 := by
    intro i hi
    have hXi_int : Integrable (X i) μ :=
      Integrable.of_bound (hX_meas i).aestronglyMeasurable R (hX_bdd i hi)
    change ∫ ω, φ (X i ω) ∂μ = 0
    rw [φ.integral_comp_comm hXi_int, hX_mean i hi, map_zero]
  have hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ R := by
    intro i hi
    filter_upwards [hX_bdd i hi] with ω hω
    have hnorm : ‖Z i ω‖ = ‖X i ω‖ := (l2_opNorm_realify _).trans (l2_opNorm_hermitize _)
    exact hnorm.le.trans hω
  let Sleft : Matrix d₁ d₁ ℂ := ∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᴴ ∂μ
  let Sright : Matrix d₂ d₂ ℂ := ∑ i ∈ s, ∫ ω, (X i ω)ᴴ * X i ω ∂μ
  let V : Matrix d d ℝ := (fromBlocks Sleft 0 0 Sright).realify
  have hV_eq : ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ = V := by
    let ψ₁LM : Matrix d₁ d₁ ℂ →ₗ[ℝ] Matrix d d ℝ :=
      { toFun := fun A₁ ↦ (fromBlocks A₁ 0 0 0).realify
        map_add' := fun A₁ B₁ ↦ by
          change (fromBlocks (A₁ + B₁) 0 0 0).realify =
            (fromBlocks A₁ 0 0 0).realify + (fromBlocks B₁ 0 0 0).realify
          rw [← realify_add, fromBlocks_add]
          simp only [add_zero]
        map_smul' := fun r A₁ ↦ by
          change (fromBlocks (r • A₁) 0 0 0).realify = r • (fromBlocks A₁ 0 0 0).realify
          rw [← realify_smul, fromBlocks_smul]
          simp only [smul_zero] }
    let ψ₂LM : Matrix d₂ d₂ ℂ →ₗ[ℝ] Matrix d d ℝ :=
      { toFun := fun A₂ ↦ (fromBlocks 0 0 0 A₂).realify
        map_add' := fun A₂ B₂ ↦ by
          change (fromBlocks 0 0 0 (A₂ + B₂)).realify =
            (fromBlocks 0 0 0 A₂).realify + (fromBlocks 0 0 0 B₂).realify
          rw [← realify_add, fromBlocks_add]
          simp only [add_zero]
        map_smul' := fun r A₂ ↦ by
          change (fromBlocks 0 0 0 (r • A₂)).realify = r • (fromBlocks 0 0 0 A₂).realify
          rw [← realify_smul, fromBlocks_smul]
          simp only [smul_zero] }
    let ψ₁ : Matrix d₁ d₁ ℂ →L[ℝ] Matrix d d ℝ := ψ₁LM.mkContinuous 1 fun A₁ ↦ by
      change ‖(fromBlocks A₁ 0 0 0).realify‖ ≤ 1 * ‖A₁‖
      rw [l2_opNorm_realify, one_mul]
      exact (l2_opNorm_fromBlocks_diag_le A₁ (0 : Matrix d₂ d₂ ℂ)).trans (by simp)
    let ψ₂ : Matrix d₂ d₂ ℂ →L[ℝ] Matrix d d ℝ := ψ₂LM.mkContinuous 1 fun A₂ ↦ by
      change ‖(fromBlocks 0 0 0 A₂).realify‖ ≤ 1 * ‖A₂‖
      rw [l2_opNorm_realify, one_mul]
      exact (l2_opNorm_fromBlocks_diag_le (0 : Matrix d₁ d₁ ℂ) A₂).trans (by simp)
    have hterm : ∀ i ∈ s,
        ∫ ω, (Z i ω) ^ 2 ∂μ =
          ψ₁ (∫ ω, X i ω * (X i ω)ᴴ ∂μ) + ψ₂ (∫ ω, (X i ω)ᴴ * X i ω ∂μ) := by
      intro i hi
      have hX_conj : AEMeasurable (fun ω ↦ (X i ω)ᴴ) μ :=
        continuous_conjTranspose_complexMatrix.measurable.comp_aemeasurable (hX_meas i)
      have hL_meas : AEMeasurable (fun ω ↦ X i ω * (X i ω)ᴴ) μ :=
        continuous_hMul_complexMatrix.measurable.comp_aemeasurable ((hX_meas i).prodMk hX_conj)
      have hR_meas : AEMeasurable (fun ω ↦ (X i ω)ᴴ * X i ω) μ :=
        continuous_hMul_complexMatrix.measurable.comp_aemeasurable (hX_conj.prodMk (hX_meas i))
      have hL_int : Integrable (fun ω ↦ X i ω * (X i ω)ᴴ) μ := by
        refine Integrable.of_bound hL_meas.aestronglyMeasurable (R * R) ?_
        filter_upwards [hX_bdd i hi] with ω hω
        calc ‖X i ω * (X i ω)ᴴ‖
            ≤ ‖X i ω‖ * ‖(X i ω)ᴴ‖ := l2_opNorm_mul _ _
          _ = ‖X i ω‖ * ‖X i ω‖ := by rw [l2_opNorm_conjTranspose]
          _ ≤ R * R := mul_le_mul hω hω (norm_nonneg _) hR
      have hR_int : Integrable (fun ω ↦ (X i ω)ᴴ * X i ω) μ := by
        refine Integrable.of_bound hR_meas.aestronglyMeasurable (R * R) ?_
        filter_upwards [hX_bdd i hi] with ω hω
        calc ‖(X i ω)ᴴ * X i ω‖
            ≤ ‖(X i ω)ᴴ‖ * ‖X i ω‖ := l2_opNorm_mul _ _
          _ = ‖X i ω‖ * ‖X i ω‖ := by rw [l2_opNorm_conjTranspose]
          _ ≤ R * R := mul_le_mul hω hω (norm_nonneg _) hR
      have hZsq : ∀ ω, (Z i ω) ^ 2 = ψ₁ (X i ω * (X i ω)ᴴ) + ψ₂ ((X i ω)ᴴ * X i ω) := by
        intro ω
        change ((hermitize (X i ω)).realify) ^ 2 =
          (fromBlocks (X i ω * (X i ω)ᴴ) 0 0 0).realify +
            (fromBlocks 0 0 0 ((X i ω)ᴴ * X i ω)).realify
        rw [sq, ← realify_mul, ← sq, hermitize_sq, ← realify_add, fromBlocks_add]
        simp only [add_zero, zero_add]
      simp_rw [hZsq]
      rw [integral_add (ψ₁.integrable_comp hL_int) (ψ₂.integrable_comp hR_int),
        ψ₁.integral_comp_comm hL_int, ψ₂.integral_comp_comm hR_int]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← map_sum, ← map_sum]
    change (fromBlocks Sleft 0 0 0).realify + (fromBlocks 0 0 0 Sright).realify = V
    rw [← realify_add, fromBlocks_add]
    simp only [add_zero, zero_add, V]
  have hV_norm : ‖V‖ ≤ v := by
    calc ‖V‖
        = ‖fromBlocks Sleft 0 0 Sright‖ := l2_opNorm_realify _
      _ ≤ max ‖Sleft‖ ‖Sright‖ := l2_opNorm_fromBlocks_diag_le Sleft Sright
      _ ≤ v := max_le hv_left hv_right
  have hv_nn : 0 ≤ v := (norm_nonneg _).trans hv_left
  have hV_symm : V.IsSymm := by
    rw [← hV_eq]
    refine Finset.sum_induction _ Matrix.IsSymm (fun _ _ h₁ h₂ ↦ h₁.add h₂) isSymm_zero
      fun i hi ↦ ?_
    have hZsq_int : Integrable (fun ω ↦ (Z i ω) ^ 2) μ := Integrable.of_bound
      ((hZ_meas i).pow_const 2).aestronglyMeasurable (R ^ 2) (by
        filter_upwards [hZ_bdd i hi] with ω hω
        exact (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2))
    refine isSymm_integral_real hZsq_int ?_
    filter_upwards [hZ_symm i hi] with ω hω
    rw [sq, IsSymm, transpose_mul, hω.eq]
  let Y : Ω → Matrix d d ℝ := fun ω ↦ ∑ i ∈ s, Z i ω
  have hY_eq : ∀ ω, Y ω = (hermitize (∑ i ∈ s, X i ω)).realify := fun ω ↦ by
    change ∑ i ∈ s, φ (X i ω) = φ (∑ i ∈ s, X i ω)
    rw [← map_sum]
  have hYm : AEMeasurable Y μ := aemeasurable_finsetSum_real hZ_meas s
  have hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm :=
    Filter.Eventually.of_forall fun ω ↦ hY_eq ω ▸ (isHermitian_hermitize _).isSymm_realify
  have hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ (s.card : ℝ) * R := by
    filter_upwards [(ae_ball_iff s.countable_toSet).mpr hZ_bdd] with ω hω
    exact (norm_sum_le s fun i ↦ Z i ω).trans ((Finset.sum_le_sum hω).trans (by simp))
  have hevent : {ω | t ≤ ‖∑ i ∈ s, X i ω‖} = {ω | t ≤ (Y ω).lambdaMax} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hY_eq ω, lambdaMax_realify_hermitize]
  rw [hevent]
  have hmarkov {θ : ℝ} (hθ : 0 ≤ θ) (hθR : θ * R < 3) :
      μ.real {ω | t ≤ (Y ω).lambdaMax} ≤
        ((Fintype.card d₁ + Fintype.card d₂ : ℕ) : ℝ) *
          Real.exp ((θ ^ 2 / (2 * (1 - θ * R / 3))) * v - θ * t) := by
    set g : ℝ := θ ^ 2 / (2 * (1 - θ * R / 3))
    have hg : 0 ≤ g := div_nonneg (sq_nonneg θ) (by linarith)
    have hexp_int : Integrable (fun ω ↦ (exp (θ • Y ω)).trace) μ :=
      integrable_trace_exp_smul_real hYm hYs hYb hθ
    have hsub : {ω | t ≤ (Y ω).lambdaMax} ⊆
        {ω | 2 * Real.exp (θ * t) ≤ (exp (θ • Y ω)).trace} := fun ω hω ↦ by
      rw [Set.mem_ofPred_eq] at hω ⊢
      rw [hY_eq ω] at hω ⊢
      exact (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hθ)) zero_le_two).trans
        (trace_exp_smul_realify_ge_two_mul_exp (isHermitian_hermitize _) θ)
    have hnn : ∀ᵐ ω ∂μ, 0 ≤ (exp (θ • Y ω)).trace := by
      filter_upwards [hYs] with ω hω
      rw [trace_exp_smul_real_eq_sum (isHermitian_iff_isSymm.mpr hω) θ]
      exact Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le
    have hmeas : (2 * Real.exp (θ * t)) * μ.real {ω | t ≤ (Y ω).lambdaMax} ≤
        ∫ ω, (exp (θ • Y ω)).trace ∂μ :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)).trans
        (mul_meas_ge_le_integral_of_nonneg hnn hexp_int (2 * Real.exp (θ * t)))
    have htr_eq : ∫ ω, (exp (θ • Y ω) - 1).trace ∂μ =
        (∫ ω, (exp (θ • Y ω)).trace ∂μ) - (1 : Matrix d d ℝ).trace := by
      simp_rw [trace_sub]
      rw [integral_sub hexp_int (integrable_const _), integral_const, probReal_univ, one_smul]
    have hmgf_add : ∫ ω, (exp (θ • Y ω)).trace ∂μ ≤ (exp (g • V)).trace := by
      have hm := integral_trace_exp_sum_sub_one_le hZ_ind hZ_meas hZ_symm hZ_mean hZ_bdd
        hV_eq.le hθ hθR
      rw [htr_eq, trace_sub] at hm
      linarith
    have hcard_d : (Fintype.card d : ℝ) =
        2 * ((Fintype.card d₁ + Fintype.card d₂ : ℕ) : ℝ) := by
      simp only [d, Fintype.card_sum, Nat.cast_add]
      ring
    have htrace_v : (exp (g • V)).trace ≤
        2 * ((Fintype.card d₁ + Fintype.card d₂ : ℕ) : ℝ) * Real.exp (g * v) := by
      calc (exp (g • V)).trace
          ≤ (Fintype.card d : ℝ) * Real.exp (g * ‖V‖) :=
              trace_exp_smul_real_le_card_mul_exp hV_symm hg
        _ = 2 * ((Fintype.card d₁ + Fintype.card d₂ : ℕ) : ℝ) * Real.exp (g * ‖V‖) := by
              rw [hcard_d]
        _ ≤ 2 * ((Fintype.card d₁ + Fintype.card d₂ : ℕ) : ℝ) * Real.exp (g * v) :=
              mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hV_norm hg)) (by positivity)
    have hprod : 2 * Real.exp (θ * t) * μ.real {ω | t ≤ (Y ω).lambdaMax} ≤
        2 * (((Fintype.card d₁ + Fintype.card d₂ : ℕ) : ℝ) * Real.exp (g * v)) := by
      simpa only [mul_assoc] using hmeas.trans (hmgf_add.trans htrace_v)
    have hprod' : Real.exp (θ * t) * μ.real {ω | t ≤ (Y ω).lambdaMax} ≤
        ((Fintype.card d₁ + Fintype.card d₂ : ℕ) : ℝ) * Real.exp (g * v) := by
      linarith
    rw [Real.exp_sub, mul_div_assoc', le_div_iff₀ (Real.exp_pos (θ * t)), mul_comm _ (Real.exp _)]
    exact hprod'
  have hcard1 : (1 : ℝ) ≤ ((Fintype.card d₁ + Fintype.card d₂ : ℕ) : ℝ) := by
    rw [← Fintype.card_sum]
    exact Nat.one_le_cast.mpr Fintype.card_pos
  rcases ht.eq_or_lt with rfl | htpos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      mul_zero, add_zero, Real.exp_zero, mul_one]
    exact (measureReal_le_one).trans hcard1
  · rcases hv_nn.eq_or_lt with rfl | hvpos
    · rcases hR.eq_or_lt with rfl | hRpos
      · simp only [zero_mul, zero_div, add_zero, div_zero, Real.exp_zero, mul_one]
        exact (measureReal_le_one).trans hcard1
      · set θ : ℝ := 3 / (2 * R)
        have hθ : 0 ≤ θ := by positivity
        have hθR : θ * R < 3 := by
          rw [show θ * R = 3 / 2 by simp only [θ]; field_simp [hRpos.ne']]
          norm_num
        have hm := hmarkov hθ hθR
        rwa [mul_zero, zero_sub,
          show -(θ * t) = -(t ^ 2 / 2) / (0 + R * t / 3) by
            rw [zero_add]
            simp only [θ]
            field_simp [hRpos.ne', htpos.ne']] at hm
    · set denom : ℝ := v + R * t / 3
      have hdenom : 0 < denom := by positivity
      set θ : ℝ := t / denom
      have hθ : 0 ≤ θ := by positivity
      have hθR : θ * R < 3 := by
        rw [show θ * R = t * R / denom by simp only [θ, div_mul_eq_mul_div], div_lt_iff₀ hdenom]
        simp only [denom]
        linarith
      have h1sub : 1 - θ * R / 3 = v / denom := by
        simp only [θ, denom]
        field_simp [hdenom.ne']
        ring
      have hm := hmarkov hθ hθR
      rwa [show (θ ^ 2 / (2 * (1 - θ * R / 3))) * v - θ * t = -(t ^ 2 / 2) / denom by
        rw [h1sub]
        simp only [θ, denom]
        field_simp [hdenom.ne', hvpos.ne']
        ring] at hm

/-- Direct variance specialization of `Matrix.complex_matrix_bernstein_norm`, taking
`v = max ‖∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᴴ ∂μ‖ ‖∑ i ∈ s, ∫ ω, (X i ω)ᴴ * X i ω ∂μ‖`. -/
theorem complex_matrix_bernstein_norm_eq
    {d₁ d₂ ι Ω : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    [Nonempty (d₁ ⊕ d₂)] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → Matrix d₁ d₂ ℂ} (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι} {R : ℝ} (hR : 0 ≤ R)
    (hX_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ R)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
      ((Fintype.card d₁ + Fintype.card d₂ : ℕ) : ℝ) *
        Real.exp (-(t ^ 2 / 2) /
          (max ‖∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᴴ ∂μ‖
            ‖∑ i ∈ s, ∫ ω, (X i ω)ᴴ * X i ω ∂μ‖ + R * t / 3)) :=
  complex_matrix_bernstein_norm hX_ind hX_meas hR hX_mean hX_bdd
    (le_max_left _ _) (le_max_right _ _) ht

/-- Empty-dimension-safe rectangular complex Matrix Bernstein inequality assuming `0 < t`. -/
theorem complex_matrix_bernstein_norm_of_pos
    {d₁ d₂ ι Ω : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → Matrix d₁ d₂ ℂ} (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι} {R : ℝ} (hR : 0 ≤ R)
    (hX_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ R)
    {v : ℝ}
    (hv_left : ‖∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᴴ ∂μ‖ ≤ v)
    (hv_right : ‖∑ i ∈ s, ∫ ω, (X i ω)ᴴ * X i ω ∂μ‖ ≤ v)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
      ((Fintype.card d₁ + Fintype.card d₂ : ℕ) : ℝ) *
        Real.exp (-(t ^ 2 / 2) / (v + R * t / 3)) := by
  by_cases hd : Nonempty (d₁ ⊕ d₂)
  · exact complex_matrix_bernstein_norm hX_ind hX_meas hR hX_mean hX_bdd hv_left hv_right ht.le
  · have _ : IsEmpty (d₁ ⊕ d₂) := not_nonempty_iff.mp hd
    have _ : IsEmpty d₁ := Function.isEmpty (Sum.inl : d₁ → d₁ ⊕ d₂)
    have _ : IsEmpty d₂ := Function.isEmpty (Sum.inr : d₂ → d₁ ⊕ d₂)
    have h0 : ∀ ω, ∑ i ∈ s, X i ω = 0 := fun _ ↦ Subsingleton.elim _ _
    simp [h0, not_le.mpr ht]

end ComplexMatrixBernstein

/-! ### 4. Concrete Positive and Boundary Sharpness Witnesses -/

section Witnesses

private def rademacherSign (b : Fin 2) : ℝ :=
  if b = 0 then 1 else -1

private lemma rademacherSign_sq (b : Fin 2) : rademacherSign b ^ 2 = 1 := by
  fin_cases b <;> norm_num [rademacherSign]

private lemma abs_rademacherSign (b : Fin 2) : |rademacherSign b| = 1 := by
  fin_cases b <;> norm_num [rademacherSign]

/-- Positive `Fin 1 × Fin 2` witness with independent complex phase matrices
`X i ω = (±1) • !![3 / 5, (4 / 5) * I]` (`i : Fin 4`) under the uniform product measure on
`Fin 4 → Fin 2`, demonstrating positive exceedance probability `≥ 1 / 16` and nontrivial sub-unit
Matrix Bernstein tail bound `3 * exp (-3 / 2) < 1` at `t = 4`. -/
theorem complex_matrix_bernstein_witness :
    ∃ (μ : Measure (Fin 4 → Fin 2)) (X : Fin 4 → (Fin 4 → Fin 2) → Matrix (Fin 1) (Fin 2) ℂ),
      IsProbabilityMeasure μ ∧
      iIndepFun X μ ∧
      (∀ i, AEMeasurable (X i) μ) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 4)), ∫ ω, X i ω ∂μ = 0) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 4)), ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (1 : ℝ)) ∧
      ‖∑ i ∈ (Finset.univ : Finset (Fin 4)), ∫ ω, X i ω * (X i ω)ᴴ ∂μ‖ ≤ (4 : ℝ) ∧
      ‖∑ i ∈ (Finset.univ : Finset (Fin 4)), ∫ ω, (X i ω)ᴴ * X i ω ∂μ‖ ≤ (4 : ℝ) ∧
      (1 : ℝ) / 16 ≤ μ.real {ω | (4 : ℝ) ≤ ‖∑ i ∈ (Finset.univ : Finset (Fin 4)), X i ω‖} ∧
      μ.real {ω | (4 : ℝ) ≤ ‖∑ i ∈ (Finset.univ : Finset (Fin 4)), X i ω‖} ≤
        ((Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℕ) : ℝ) *
          Real.exp (-((4 : ℝ) ^ 2 / 2) / (4 + 1 * 4 / 3)) ∧
      ((Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℕ) : ℝ) *
        Real.exp (-((4 : ℝ) ^ 2 / 2) / (4 + 1 * 4 / 3)) < 1 := by
  let ν : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
  let μ : Measure (Fin 4 → Fin 2) := Measure.pi fun _ : Fin 4 ↦ ν
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  let A : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![(3 / 5 : ℂ), (4 / 5 : ℂ) * Complex.I]]
  let X : Fin 4 → (Fin 4 → Fin 2) → Matrix (Fin 1) (Fin 2) ℂ :=
    fun i ω ↦ rademacherSign (ω i) • A
  have hAAH : A * Aᴴ = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    fin_cases i
    fin_cases j
    apply Complex.ext <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two, map_div₀, map_ofNat]; norm_num
  have hone : ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    simp
  have hnormA : ‖A‖ = 1 := by
    have hsq : ‖A‖ ^ 2 = 1 ^ 2 := by
      calc ‖A‖ ^ 2
          = ‖Aᴴ‖ * ‖Aᴴ‖ := by rw [l2_opNorm_conjTranspose, sq]
        _ = ‖Aᴴᴴ * Aᴴ‖ := (l2_opNorm_conjTranspose_mul_self Aᴴ).symm
        _ = ‖A * Aᴴ‖ := by rw [conjTranspose_conjTranspose]
        _ = ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ := by rw [hAAH]
        _ = 1 ^ 2 := by rw [hone, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg A) zero_le_one).mp hsq
  have hnormAHA : ‖Aᴴ * A‖ = 1 := by
    rw [l2_opNorm_conjTranspose_mul_self, hnormA, mul_one]
  have hind : iIndepFun X μ := by
    let f : Fin 4 → Fin 2 → Matrix (Fin 1) (Fin 2) ℂ := fun _ b ↦ rademacherSign b • A
    exact (iIndepFun_pi (X := fun (_ : Fin 4) ↦ (id : Fin 2 → Fin 2))
      (fun _ ↦ aemeasurable_id)).comp f (fun _ ↦ measurable_of_finite _)
  have hmeas : ∀ i, AEMeasurable (X i) μ := fun i ↦ (measurable_of_finite (X i)).aemeasurable
  have hmean : ∀ i ∈ (Finset.univ : Finset (Fin 4)), ∫ ω, X i ω ∂μ = 0 := by
    intro i _
    have hp : MeasurePreserving (Function.eval i) μ ν := measurePreserving_eval (fun _ ↦ ν) i
    have hcomp : ∫ ω, (fun b : Fin 2 ↦ rademacherSign b • A) (Function.eval i ω) ∂μ =
        ∫ b : Fin 2, rademacherSign b • A ∂ν := by
      rw [← hp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
        (measurable_of_finite _).aestronglyMeasurable]
    change ∫ ω, (fun b : Fin 2 ↦ rademacherSign b • A) (Function.eval i ω) ∂μ = 0
    rw [hcomp, integral_fintype Integrable.of_finite, Fin.sum_univ_two]
    simp [ν, rademacherSign]
  have hbdd : ∀ i ∈ (Finset.univ : Finset (Fin 4)), ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (1 : ℝ) := by
    refine fun i _ ↦ Filter.Eventually.of_forall fun ω ↦ ?_
    simp only [X, norm_smul, Real.norm_eq_abs, abs_rademacherSign, hnormA, mul_one, le_refl]
  have hX_mul_const : ∀ (i : Fin 4) (ω : Fin 4 → Fin 2), X i ω * (X i ω)ᴴ = A * Aᴴ := by
    intro i ω
    have hr : star (rademacherSign (ω i)) * rademacherSign (ω i) = 1 := by
      simpa only [star_trivial, ← sq] using rademacherSign_sq (ω i)
    simp only [X, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hr, one_smul]
  have hX_conj_mul_const : ∀ (i : Fin 4) (ω : Fin 4 → Fin 2), (X i ω)ᴴ * X i ω = Aᴴ * A := by
    intro i ω
    have hr : rademacherSign (ω i) * star (rademacherSign (ω i)) = 1 := by
      simpa only [star_trivial, ← sq] using rademacherSign_sq (ω i)
    simp only [X, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hr, one_smul]
  have hv_left : ‖∑ i ∈ (Finset.univ : Finset (Fin 4)), ∫ ω, X i ω * (X i ω)ᴴ ∂μ‖ ≤ (4 : ℝ) := by
    simp_rw [hX_mul_const, integral_const, probReal_univ, one_smul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num), hAAH, hone]
    norm_num
  have hv_right : ‖∑ i ∈ (Finset.univ : Finset (Fin 4)), ∫ ω, (X i ω)ᴴ * X i ω ∂μ‖ ≤ (4 : ℝ) := by
    simp_rw [hX_conj_mul_const, integral_const, probReal_univ, one_smul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num), hnormAHA]
    norm_num
  have hbound := complex_matrix_bernstein_norm hind hmeas zero_le_one hmean hbdd hv_left hv_right
    (by norm_num : (0 : ℝ) ≤ 4)
  have hprob : (1 : ℝ) / 16 ≤
      μ.real {ω | (4 : ℝ) ≤ ‖∑ i ∈ (Finset.univ : Finset (Fin 4)), X i ω‖} := by
    let ω₀ : Fin 4 → Fin 2 := fun _ ↦ 0
    have hmem : ω₀ ∈ {ω | (4 : ℝ) ≤ ‖∑ i ∈ (Finset.univ : Finset (Fin 4)), X i ω‖} := by
      rw [Set.mem_ofPred_eq]
      have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 4)), X i ω₀ = (4 : ℝ) • A := by
        simp [X, ω₀, rademacherSign, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [hsum, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), hnormA, mul_one]
    have hpi : μ {ω₀} = (1 / 16 : ℝ≥0∞) := by
      have hset :
          ({ω₀} : Set (Fin 4 → Fin 2)) = Set.univ.pi fun _ : Fin 4 ↦ ({0} : Set (Fin 2)) := by
        ext ω
        simp [ω₀, funext_iff]
      rw [hset, Measure.pi_pi]
      simp only [ν, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.inv_pow]
      norm_num
    calc (1 : ℝ) / 16
        = μ.real {ω₀} := by simp [Measure.real, hpi]
      _ ≤ μ.real {ω | (4 : ℝ) ≤ ‖∑ i ∈ (Finset.univ : Finset (Fin 4)), X i ω‖} :=
          measureReal_mono (Set.singleton_subset_iff.mpr hmem)
  have hlt_one : ((Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℕ) : ℝ) *
      Real.exp (-((4 : ℝ) ^ 2 / 2) / (4 + 1 * 4 / 3)) < 1 := by
    have hexp_gt : (3 : ℝ) < Real.exp (3 / 2 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      linarith
    have hinv : Real.exp (-(3 / 2 : ℝ)) < 1 / 3 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) hexp_gt
    have hrhs : ((Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℕ) : ℝ) *
        Real.exp (-((4 : ℝ) ^ 2 / 2) / (4 + 1 * 4 / 3)) = 3 * Real.exp (-(3 / 2 : ℝ)) := by
      norm_num
    rw [hrhs]
    linarith
  exact ⟨μ, X, hμ_prob, hind, hmeas, hmean, hbdd, hv_left, hv_right, hprob, hbound, hlt_one⟩

/-- Negative sharpness witness on `Empty ⊕ Empty` at `t = 0`: every hypothesis of
`complex_matrix_bernstein_norm` except `[Nonempty (d₁ ⊕ d₂)]` (or `0 < t`) holds, yet the LHS
probability equals `1` while the RHS bound equals `0`. -/
theorem not_complex_matrix_bernstein_isEmpty_zero_threshold :
    let μ : Measure Unit := Measure.dirac ()
    let X : Fin 1 → Unit → Matrix Empty Empty ℂ := fun _ _ ↦ 0
    IsProbabilityMeasure μ ∧
      iIndepFun X μ ∧
      (∀ i, AEMeasurable (X i) μ) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, X i ω ∂μ = 0) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 1)), ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (0 : ℝ)) ∧
      ‖∑ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, X i ω * (X i ω)ᴴ ∂μ‖ ≤ (0 : ℝ) ∧
      ‖∑ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, (X i ω)ᴴ * X i ω ∂μ‖ ≤ (0 : ℝ) ∧
      μ.real {ω : Unit | (0 : ℝ) ≤ ‖∑ i ∈ (Finset.univ : Finset (Fin 1)), X i ω‖} = 1 ∧
      ((Fintype.card Empty + Fintype.card Empty : ℕ) : ℝ) *
        Real.exp (-((0 : ℝ) ^ 2 / 2) / (0 + 0 * 0 / 3)) = 0 ∧
      ¬ (μ.real {ω : Unit | (0 : ℝ) ≤ ‖∑ i ∈ (Finset.univ : Finset (Fin 1)), X i ω‖} ≤
        ((Fintype.card Empty + Fintype.card Empty : ℕ) : ℝ) *
          Real.exp (-((0 : ℝ) ^ 2 / 2) / (0 + 0 * 0 / 3))) := by
  let μ : Measure Unit := Measure.dirac ()
  let X : Fin 1 → Unit → Matrix Empty Empty ℂ := fun _ _ ↦ 0
  have hind : iIndepFun X μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    · have hS1 : S = {0} := by
        ext i
        simp only [Finset.mem_singleton]
        exact ⟨fun _ ↦ Fin.eq_zero i, fun hi ↦ by
          obtain ⟨j, hj⟩ := hSne
          rwa [hi, ← Fin.eq_zero j]⟩
      subst hS1
      simp
  have hlhs : μ.real {ω : Unit | (0 : ℝ) ≤ ‖∑ i ∈ (Finset.univ : Finset (Fin 1)), X i ω‖} = 1 := by
    simp [probReal_univ]
  refine ⟨inferInstance, hind, fun _ ↦ aemeasurable_const,
    fun _ _ ↦ by simp, fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp,
    by simp, by simp, hlhs, by simp, by rw [hlhs]; simp⟩

end Witnesses

end Matrix
