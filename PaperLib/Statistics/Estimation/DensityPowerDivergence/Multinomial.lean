module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Multinomial.Basic

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Multinomial.Moments
import TauCeti.Probability.Distributions.Multinomial.Sampling
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Multinomial Empirical Fluctuations, DPD Score Matrices, and Linear Constraint Projections

This module develops the finite-dimensional matrix algebra and asymptotic distribution theory for
parametric multinomial models under the density power divergence (DPD) and linear constraints:

1. **Empirical probability vectors and multinomial covariance (`multinomialEmpiricalProb`,
   `multinomialSimplexVec`, `multinomialCovMatrix`)**: Euclidean frequency/simplex embeddings and
   the centered quadratic form, positive semidefiniteness, and constant-vector kernel of
   $\mathrm{diag}(\pi) - \pi \pi^\top$.
2. **Multinomial central limit theorem and weak law of large numbers**: `√N`-scaled Gaussian
   fluctuations of `multinomialEmpiricalProb N (counts N ω) - multinomialSimplexVec p` and
   norm/coordinatewise consistency under `TauCeti.Probability.multinomialMeasure N p`.
3. **Parametric DPD score and matrices (`dpdScoreVec`, `dpdInfoMatrix`, `dpdScoreCovMatrix`)**:
   congruence factorization of $K_\beta$, Fisher reduction $K_0 = J_0$ at $\beta = 0$, strict
   positive definiteness of $J_\beta$ and $K_\beta$, and the `√N` score CLT.
4. **Linear constraint projections (`dpdConstraintQ`, `dpdConstraintP`, `dpdRestrictedCov`)**:
   projection identities $m^\top Q = 1$, $P m = 0$, $J P + m Q^\top = I$, $P J P = P$, positive
   semidefiniteness of $\Sigma = P K P$, strict positivity of $Q^\top K Q$, KKT solver, and a
   concrete witness on `ι = Fin 3`, `I₀ = Fin 2`.

## Main declarations

* `PaperLib.ProbabilityTheory.multinomialEmpiricalProb`,
  `PaperLib.ProbabilityTheory.multinomialSimplexVec`,
  `PaperLib.ProbabilityTheory.multinomialCovMatrix`,
  `PaperLib.ProbabilityTheory.dotProduct_mulVec_multinomialCovMatrix`,
  `PaperLib.ProbabilityTheory.posSemidef_multinomialCovMatrix`,
  `PaperLib.ProbabilityTheory.dotProduct_mulVec_multinomialCovMatrix_eq_zero_iff`.
* `PaperLib.ProbabilityTheory.tendstoInDistribution_sqrt_smul_multinomialEmpiricalProb_sub`,
  `PaperLib.ProbabilityTheory.tendsto_measureReal_norm_multinomialEmpiricalProb_sub_ge`,
  `PaperLib.ProbabilityTheory.tendsto_measureReal_abs_multinomialEmpiricalProb_sub_ge`.
* `PaperLib.ProbabilityTheory.dpdScoreVec`, `PaperLib.ProbabilityTheory.dpdInfoMatrix`,
  `PaperLib.ProbabilityTheory.dpdScoreCovMatrix`,
  `PaperLib.ProbabilityTheory.dpdScoreCovMatrix_eq_congruence`,
  `PaperLib.ProbabilityTheory.dpdScoreCovMatrix_zero_eq_dpdInfoMatrix`,
  `PaperLib.ProbabilityTheory.posDef_dpdInfoMatrix`,
  `PaperLib.ProbabilityTheory.posDef_dpdScoreCovMatrix`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_sqrt_smul_dpdScoreVec`.
* `PaperLib.ProbabilityTheory.dpdConstraintQ`, `PaperLib.ProbabilityTheory.dpdConstraintP`,
  `PaperLib.ProbabilityTheory.dpdRestrictedCov`,
  `PaperLib.ProbabilityTheory.inner_inv_pos_of_posDef`,
  `PaperLib.ProbabilityTheory.inner_dpdConstraintQ_eq_one`,
  `PaperLib.ProbabilityTheory.dpdConstraintP_toEuclideanLin_self`,
  `PaperLib.ProbabilityTheory.mul_dpdConstraintP_add_vecMulVec`,
  `PaperLib.ProbabilityTheory.dpdConstraintP_mul_mul_self`,
  `PaperLib.ProbabilityTheory.posSemidef_dpdRestrictedCov`,
  `PaperLib.ProbabilityTheory.inner_dpdConstraintQ_pos`,
  `PaperLib.ProbabilityTheory.eq_dpdConstraintP_and_neg_inner_dpdConstraintQ_of_kkt`.

## References

* A. Basu, I. R. Harris, N. L. Hjort, and M. C. Jones, *Robust and efficient estimation by
  minimising a density power divergence*, Biometrika **85** (1998), 549–559.
  DOI: `10.1093/biomet/85.3.549`.
* A. Basu, A. Mandal, N. Martín, and L. Pardo, *Testing statistical hypotheses based on the
  density power divergence*, Ann. Inst. Statist. Math. **65** (2012), 319–348.
  DOI: `10.1007/s10463-012-0372-y`.
* A. Basu, A. Mandal, N. Martín, and L. Pardo, *A generalized likelihood ratio test for testing
  composite null hypotheses based on the density power divergence*, Sankhya B **80** (2018),
  222–262. DOI: `10.1007/s13571-017-0143-0`.
* J. N. K. Rao and A. J. Scott, *On chi-squared tests for multiway contingency tables with cell
  proportions estimated from survey data*, Ann. Statist. **12** (1984), 46–60.
  DOI: `10.1214/aos/1176346391`.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998.
  DOI: `10.1017/cbo9780511802256`.
-/

public section

open Convexity Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Empirical Probability Vector and Multinomial Covariance -/

section EmpiricalProb

variable {ι : Type*}

/-- Empirical probability vector in `EuclideanSpace ℝ ι` with coordinates `(counts j : ℝ) / N`.
At `N = 0`, real division by zero returns the zero vector. -/
noncomputable def multinomialEmpiricalProb (N : ℕ) (counts : ι → ℕ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun j ↦ (counts j : ℝ) / (N : ℝ))

/-- Defining formula for `PaperLib.ProbabilityTheory.multinomialEmpiricalProb`. -/
theorem multinomialEmpiricalProb_def (N : ℕ) (counts : ι → ℕ) :
    multinomialEmpiricalProb N counts = WithLp.toLp 2 (fun j ↦ (counts j : ℝ) / (N : ℝ)) := by rfl

@[simp, grind =]
theorem multinomialEmpiricalProb_apply (N : ℕ) (counts : ι → ℕ) (j : ι) :
    multinomialEmpiricalProb N counts j = (counts j : ℝ) / (N : ℝ) := by rfl

/-- Embedding of a standard probability simplex point `p : Convexity.StdSimplex ℝ≥0 ι` into
`EuclideanSpace ℝ ι`. -/
noncomputable def multinomialSimplexVec (p : Convexity.StdSimplex ℝ≥0 ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun j ↦ (p.weights j : ℝ))

/-- Defining formula for `PaperLib.ProbabilityTheory.multinomialSimplexVec`. -/
theorem multinomialSimplexVec_def (p : Convexity.StdSimplex ℝ≥0 ι) :
    multinomialSimplexVec p = WithLp.toLp 2 (fun j ↦ (p.weights j : ℝ)) := by rfl

@[simp, grind =]
theorem multinomialSimplexVec_apply (p : Convexity.StdSimplex ℝ≥0 ι) (j : ι) :
    multinomialSimplexVec p j = (p.weights j : ℝ) := by rfl

/-- At `N = 0`, `multinomialEmpiricalProb 0 counts` vanishes identically. -/
@[simp, grind =]
theorem multinomialEmpiricalProb_zero (counts : ι → ℕ) :
    multinomialEmpiricalProb 0 counts = 0 := by ext j; simp

/-- `multinomialEmpiricalProb N counts` is `(N : ℝ)⁻¹` times the Euclidean count vector
`TauCeti.Probability.multinomialToEuclidean counts`. -/
theorem multinomialEmpiricalProb_eq_inv_smul_multinomialToEuclidean (N : ℕ) (counts : ι → ℕ) :
    multinomialEmpiricalProb N counts =
      (N : ℝ)⁻¹ • TauCeti.Probability.multinomialToEuclidean counts := by
  ext j; simp [div_eq_inv_mul]

/-- Every coordinate of `multinomialEmpiricalProb N counts` is nonnegative. -/
theorem multinomialEmpiricalProb_nonneg (N : ℕ) (counts : ι → ℕ) (j : ι) :
    0 ≤ multinomialEmpiricalProb N counts j := by rw [multinomialEmpiricalProb_apply]; positivity

/-- When `0 < N` and the category counts sum to `N`, the coordinates of
`multinomialEmpiricalProb N counts` sum to `1`. -/
theorem sum_multinomialEmpiricalProb_eq_one [Fintype ι] {N : ℕ} {counts : ι → ℕ}
    (hN : 0 < N) (hsum : ∑ j, counts j = N) :
    ∑ j, multinomialEmpiricalProb N counts j = 1 := by
  simp_rw [multinomialEmpiricalProb_apply, ← Finset.sum_div]
  have hsum' : (∑ j, (counts j : ℝ)) = (N : ℝ) := by exact_mod_cast hsum
  rw [hsum', div_self (Nat.cast_ne_zero.mpr hN.ne')]

end EmpiricalProb

section MultinomialCovMatrix

/-- Single-trial multinomial covariance matrix `Matrix.diagonal π - Matrix.vecMulVec π π`
associated to a weight vector `π : ι → ℝ`. -/
noncomputable def multinomialCovMatrix {ι : Type*} [DecidableEq ι] (π : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal π - Matrix.vecMulVec π π

/-- Defining formula for `PaperLib.ProbabilityTheory.multinomialCovMatrix`. -/
theorem multinomialCovMatrix_def {ι : Type*} [DecidableEq ι] (π : ι → ℝ) :
    multinomialCovMatrix π = Matrix.diagonal π - Matrix.vecMulVec π π := by rfl

@[simp, grind =]
theorem multinomialCovMatrix_apply {ι : Type*} [DecidableEq ι] (π : ι → ℝ) (i j : ι) :
    multinomialCovMatrix π i j = (if i = j then π i else 0) - π i * π j := by
  simp [multinomialCovMatrix, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

/-- `multinomialCovMatrix π` is symmetric for any `π : ι → ℝ`. -/
@[simp]
theorem isSymm_multinomialCovMatrix {ι : Type*} [DecidableEq ι] (π : ι → ℝ) :
    (multinomialCovMatrix π).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [multinomialCovMatrix_apply, hij, Ne.symm hij, mul_comm]

/-- Centered variance decomposition of the multinomial covariance quadratic form: whenever
`∑ j, π j = 1`, `y ⬝ᵥ (multinomialCovMatrix π).mulVec y = ∑ j, π j * (y j - ∑ l, π l * y l) ^ 2`. -/
theorem dotProduct_mulVec_multinomialCovMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {π : ι → ℝ} (hsum : ∑ j, π j = 1) (y : ι → ℝ) :
    y ⬝ᵥ (multinomialCovMatrix π).mulVec y = ∑ j, π j * (y j - ∑ l, π l * y l) ^ 2 := by
  let c : ℝ := ∑ l, π l * y l
  have hdiag : y ⬝ᵥ (Matrix.diagonal π).mulVec y = ∑ j, π j * y j ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hvec : y ⬝ᵥ (Matrix.vecMulVec π π).mulVec y = c ^ 2 := by
    have hmul : (Matrix.vecMulVec π π).mulVec y = fun j ↦ π j * c := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, c, Finset.mul_sum, mul_assoc]
    rw [hmul]
    simp only [dotProduct]
    calc
      ∑ j, y j * (π j * c) = (∑ j, π j * y j) * c := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = c ^ 2 := by rw [sq]
  have hrhs : ∑ j, π j * (y j - c) ^ 2 = (∑ j, π j * y j ^ 2) - c ^ 2 := by
    have hexp : ∀ j : ι,
        π j * (y j - c) ^ 2 = π j * y j ^ 2 - 2 * c * (π j * y j) + c ^ 2 * π j := fun j ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (∑ j, π j * y j ^ 2) - 2 * c * c + c ^ 2 * ∑ j, π j = _
    rw [hsum]; ring
  rw [multinomialCovMatrix_def, Matrix.sub_mulVec, dotProduct_sub, hdiag, hvec, ← hrhs]

/-- For nonnegative weights `π` summing to `1`, `multinomialCovMatrix π` is positive
semidefinite. -/
theorem posSemidef_multinomialCovMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {π : ι → ℝ}
    (hπ_nonneg : ∀ j, 0 ≤ π j) (hπ_sum : ∑ j, π j = 1) :
    (multinomialCovMatrix π).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun y ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]; exact isSymm_multinomialCovMatrix π
  · simp only [star_trivial]
    rw [dotProduct_mulVec_multinomialCovMatrix hπ_sum y]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hπ_nonneg j) (sq_nonneg _)

/-- When all cell weights `π j` are strictly positive and sum to `1`, the quadratic form of
`multinomialCovMatrix π` vanishes at `y` if and only if `y` is constant across all categories. -/
theorem dotProduct_mulVec_multinomialCovMatrix_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {π : ι → ℝ} (hπ_pos : ∀ j, 0 < π j) (hπ_sum : ∑ j, π j = 1) (y : ι → ℝ) :
    y ⬝ᵥ (multinomialCovMatrix π).mulVec y = 0 ↔ ∃ c : ℝ, ∀ j, y j = c := by
  rw [dotProduct_mulVec_multinomialCovMatrix hπ_sum y]
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j (_ : j ∈ Finset.univ) ↦
      mul_nonneg (hπ_pos j).le (sq_nonneg (y j - ∑ l, π l * y l))).mp h0
    refine ⟨∑ l, π l * y l, fun j ↦ ?_⟩
    rcases mul_eq_zero.mp (hterm j (Finset.mem_univ j)) with hπ0 | hsq0
    · exact absurd hπ0 (hπ_pos j).ne'
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · rintro ⟨c, hc⟩
    have hmean : ∑ l, π l * y l = c := by simp_rw [hc, ← Finset.sum_mul, hπ_sum, one_mul]
    simp_rw [hmean, hc, sub_self, sq, mul_zero, Finset.sum_const_zero]

end MultinomialCovMatrix

/-! ### 2. Multinomial Central Limit Theorem and Weak Law of Large Numbers -/

private lemma multinomialToEuclidean_finset_sum {ι J : Type*} (s : Finset J) (z : J → ι → ℕ) :
    TauCeti.Probability.multinomialToEuclidean (∑ m ∈ s, z m) =
      ∑ m ∈ s, TauCeti.Probability.multinomialToEuclidean (z m) := by
  ext j; simp [TauCeti.Probability.multinomialToEuclidean_apply]

private lemma sqrt_smul_multinomialEmpiricalProb_sub_eq {ι : Type*}
    (p : Convexity.StdSimplex ℝ≥0 ι) (N : ℕ) (k : ι → ℕ) :
    Real.sqrt (N : ℝ) • (multinomialEmpiricalProb N k - multinomialSimplexVec p) =
      (Real.sqrt (N : ℝ))⁻¹ •
        (TauCeti.Probability.multinomialToEuclidean k - (N : ℝ) • multinomialSimplexVec p) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    have h1 : Real.sqrt (N : ℝ) * (N : ℝ)⁻¹ = (Real.sqrt (N : ℝ))⁻¹ := by
      apply mul_left_cancel₀ hsqrt_ne
      rw [← mul_assoc, Real.mul_self_sqrt hN_pos.le, mul_inv_cancel₀ hN_pos.ne',
        mul_inv_cancel₀ hsqrt_ne]
    have h2 : (Real.sqrt (N : ℝ))⁻¹ * (N : ℝ) = Real.sqrt (N : ℝ) := by
      apply mul_left_cancel₀ hsqrt_ne
      rw [← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul, Real.mul_self_sqrt hN_pos.le]
    rw [multinomialEmpiricalProb_eq_inv_smul_multinomialToEuclidean, smul_sub, smul_sub,
      smul_smul, smul_smul, h1, h2]

section MultinomialCLT

/-- **Multinomial central limit theorem**: if `counts N` has law
`TauCeti.Probability.multinomialMeasure N p` under `P N` for every `N : ℕ`, then
`√N • (multinomialEmpiricalProb N (counts N ω) - multinomialSimplexVec p)` converges in distribution
as `N → ∞` to `multivariateGaussian 0 (multinomialCovMatrix (fun j ↦ (p.weights j : ℝ)))`. -/
theorem tendstoInDistribution_sqrt_smul_multinomialEmpiricalProb_sub
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Convexity.StdSimplex ℝ≥0 ι} {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {counts : (N : ℕ) → Ω N → ι → ℕ}
    (hcounts : ∀ N, HasLaw (counts N) (TauCeti.Probability.multinomialMeasure N p) (P N)) :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) •
        (multinomialEmpiricalProb N (counts N ω) - multinomialSimplexVec p))
      atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) P
      (multivariateGaussian 0 (multinomialCovMatrix (fun j ↦ (p.weights j : ℝ)))) := by
  let μ₁ : Measure (ι → ℕ) := TauCeti.Probability.multinomialMeasure 1 p
  let _ : IsProbabilityMeasure μ₁ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure 1 p
  let P₀ : Measure (ℕ → ι → ℕ) := Measure.infinitePi fun _ : ℕ ↦ μ₁
  let coord : ℕ → (ℕ → ι → ℕ) → ι → ℕ := fun m z ↦ z m
  let X : ℕ → (ℕ → ι → ℕ) → EuclideanSpace ℝ ι :=
    fun m z ↦ TauCeti.Probability.multinomialToEuclidean (z m)
  have hcoord_indep : iIndepFun coord P₀ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ₁) (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  have hcoord_law (m : ℕ) : HasLaw (coord m) μ₁ P₀ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ₁) m).hasLaw
  have hX_indep : iIndepFun X P₀ :=
    hcoord_indep.comp (fun _ ↦ TauCeti.Probability.multinomialToEuclidean)
      (fun _ ↦ TauCeti.Probability.measurable_multinomialToEuclidean)
  have hX_law (m : ℕ) :
      HasLaw (X m) (μ₁.map TauCeti.Probability.multinomialToEuclidean) P₀ := by
    refine ⟨(TauCeti.Probability.measurable_multinomialToEuclidean.comp
      (measurable_pi_apply m)).aemeasurable, ?_⟩
    change P₀.map (TauCeti.Probability.multinomialToEuclidean ∘ coord m) = _
    rw [← Measure.map_map TauCeti.Probability.measurable_multinomialToEuclidean
      (measurable_pi_apply m), (hcoord_law m).map_eq]
  have hX_ident (m : ℕ) : IdentDistrib (X m) (X 0) P₀ P₀ :=
    { aemeasurable_fst := (hX_law m).aemeasurable
      aemeasurable_snd := (hX_law 0).aemeasurable
      map_eq := (hX_law m).map_eq.trans (hX_law 0).map_eq.symm }
  have hX_Lp : MemLp (X 0) 2 P₀ := by
    have hid := TauCeti.Probability.memLp_id_map_multinomialToEuclidean_multinomialMeasure 1 p
    rw [(hX_law 0).map_eq.symm] at hid
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hX_law 0).aemeasurable).mp hid
  have hX_mean : ∫ z, X 0 z ∂P₀ = multinomialSimplexVec p := by
    have hmap_int : ∫ z, X 0 z ∂P₀ = ∫ x, x ∂(P₀.map (X 0)) :=
      (integral_map (hX_law 0).aemeasurable aestronglyMeasurable_id).symm
    rw [hmap_int, (hX_law 0).map_eq,
      TauCeti.Probability.integral_id_map_multinomialToEuclidean_multinomialMeasure 1 p]
    ext j; simp
  have hX_cov : TauCeti.covMatrix (P₀.map (X 0)) =
      multinomialCovMatrix (fun j ↦ (p.weights j : ℝ)) := by
    ext i j
    rw [(hX_law 0).map_eq,
      TauCeti.Probability.covMatrix_map_multinomialToEuclidean_multinomialMeasure 1 p]
    simp [multinomialCovMatrix_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
  have hiid := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (P' := multivariateGaussian 0 (multinomialCovMatrix (fun j ↦ (p.weights j : ℝ))))
    (Z := id) hX_indep hX_ident hX_Lp (hX_cov ▸ HasLaw.id)
  let Φ (N : ℕ) (k : ι → ℕ) : EuclideanSpace ℝ ι :=
    Real.sqrt (N : ℝ) • (multinomialEmpiricalProb N k - multinomialSimplexVec p)
  have hΦ_meas (N : ℕ) : Measurable (Φ N) := by
    have hsub : Measurable (fun k : ι → ℕ ↦
        multinomialEmpiricalProb N k - multinomialSimplexVec p) := by
      simp_rw [multinomialEmpiricalProb_eq_inv_smul_multinomialToEuclidean]
      exact ((measurable_const_smul (N : ℝ)⁻¹).comp
        TauCeti.Probability.measurable_multinomialToEuclidean).sub_const _
    exact (measurable_const_smul (Real.sqrt (N : ℝ))).comp hsub
  refine ⟨fun N ↦ (hΦ_meas N).comp_aemeasurable (hcounts N).aemeasurable, aemeasurable_id,
    hiid.tendsto.congr fun N ↦ ProbabilityMeasure.toMeasure_injective ?_⟩
  dsimp only [ProbabilityMeasure.coe_mk]
  have hsum_law : HasLaw (fun z : ℕ → ι → ℕ ↦ ∑ m ∈ Finset.range N, z m)
      (TauCeti.Probability.multinomialMeasure N p) P₀ := by
    have hconv := hcoord_indep.hasLaw_finset_sum_convolutionPower hcoord_law (Finset.range N)
    rw [Finset.card_range, TauCeti.Probability.convolutionPower_multinomialMeasure_one] at hconv
    exact hconv.congr (Eventually.of_forall fun z ↦ by simp [coord])
  have hpt : (fun z : ℕ → ι → ℕ ↦ (Real.sqrt (N : ℝ))⁻¹ •
        (∑ m ∈ Finset.range N, X m z - (N : ℝ) • ∫ z', X 0 z' ∂P₀)) =
      Φ N ∘ (fun z ↦ ∑ m ∈ Finset.range N, z m) := by
    ext z j
    rw [Function.comp_apply, hX_mean, ← multinomialToEuclidean_finset_sum,
      ← sqrt_smul_multinomialEmpiricalProb_sub_eq]
  rw [hpt, ← AEMeasurable.map_map_of_aemeasurable (hΦ_meas N).aemeasurable hsum_law.aemeasurable,
    hsum_law.map_eq, ← (hcounts N).map_eq,
    AEMeasurable.map_map_of_aemeasurable (hΦ_meas N).aemeasurable (hcounts N).aemeasurable]
  rfl

/-- **Multinomial weak law of large numbers (Euclidean norm form)**: if `counts N` has law
`TauCeti.Probability.multinomialMeasure N p` under `P N` for every `N : ℕ`, then
`(P N).real {ω | ε ≤ ‖multinomialEmpiricalProb N (counts N ω) - multinomialSimplexVec p‖} → 0`
as `N → ∞` for every `ε > 0`. -/
theorem tendsto_measureReal_norm_multinomialEmpiricalProb_sub_ge
    {ι : Type*} [Fintype ι]
    {p : Convexity.StdSimplex ℝ≥0 ι} {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {counts : (N : ℕ) → Ω N → ι → ℕ}
    (hcounts : ∀ N, HasLaw (counts N) (TauCeti.Probability.multinomialMeasure N p) (P N))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ (P N).real
      {ω | ε ≤ ‖multinomialEmpiricalProb N (counts N ω) - multinomialSimplexVec p‖})
      atTop (𝓝 0) := by
  classical
  have hr : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  exact MeasureTheory.tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr
    (tendstoInDistribution_sqrt_smul_multinomialEmpiricalProb_sub hcounts) hε

/-- **Coordinatewise multinomial weak law of large numbers**: for every category `j : ι` and
`ε > 0`, `(P N).real {ω | ε ≤ |multinomialEmpiricalProb N (counts N ω) j - p.weights j|} → 0`
as `N → ∞`. -/
theorem tendsto_measureReal_abs_multinomialEmpiricalProb_sub_ge
    {ι : Type*} [Fintype ι]
    {p : Convexity.StdSimplex ℝ≥0 ι} {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {counts : (N : ℕ) → Ω N → ι → ℕ}
    (hcounts : ∀ N, HasLaw (counts N) (TauCeti.Probability.multinomialMeasure N p) (P N))
    (j : ι) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ (P N).real
      {ω | ε ≤ |multinomialEmpiricalProb N (counts N ω) j - multinomialSimplexVec p j|})
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ measureReal_mono fun ω hω ↦ ?_)
    (tendsto_measureReal_norm_multinomialEmpiricalProb_sub_ge hcounts hε)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hcoord : |multinomialEmpiricalProb N (counts N ω) j - multinomialSimplexVec p j| ≤
      ‖multinomialEmpiricalProb N (counts N ω) - multinomialSimplexVec p‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le (multinomialEmpiricalProb N (counts N ω) - multinomialSimplexVec p) j
  exact hω.trans hcoord

end MultinomialCLT

/-! ### 3. Parametric Multinomial DPD Score and Matrices $J_\beta, K_\beta$ -/

section DPDScoreAndMatrices

/-- Parametric multinomial density-power-divergence score vector
`Wᵀ diag(π)^(β - 1) (pHat - π)` in `EuclideanSpace ℝ I₀`. -/
noncomputable def dpdScoreVec {ι I₀ : Type*} [Fintype ι] (β : ℝ) (π : ι → ℝ)
    (W : Matrix ι I₀ ℝ) (pHat : ι → ℝ) : EuclideanSpace ℝ I₀ :=
  WithLp.toLp 2 (W.transpose.mulVec (fun j ↦ π j ^ (β - 1) * (pHat j - π j)))

/-- Defining formula for `PaperLib.ProbabilityTheory.dpdScoreVec`. -/
theorem dpdScoreVec_def {ι I₀ : Type*} [Fintype ι] (β : ℝ) (π : ι → ℝ)
    (W : Matrix ι I₀ ℝ) (pHat : ι → ℝ) :
    dpdScoreVec β π W pHat =
      WithLp.toLp 2 (W.transpose.mulVec (fun j ↦ π j ^ (β - 1) * (pHat j - π j))) := by rfl

@[simp, grind =]
theorem dpdScoreVec_apply {ι I₀ : Type*} [Fintype ι] (β : ℝ) (π : ι → ℝ)
    (W : Matrix ι I₀ ℝ) (pHat : ι → ℝ) (r : I₀) :
    dpdScoreVec β π W pHat r = ∑ j, W j r * (π j ^ (β - 1) * (pHat j - π j)) := by
  simp [dpdScoreVec, Matrix.mulVec, dotProduct]

/-- At `pHat = π`, the DPD score vector vanishes identically. -/
@[simp, grind =]
theorem dpdScoreVec_self {ι I₀ : Type*} [Fintype ι] (β : ℝ) (π : ι → ℝ) (W : Matrix ι I₀ ℝ) :
    dpdScoreVec β π W π = 0 := by ext r; simp

/-- Representation of `dpdScoreVec β π W pHat` as a linear operator applied to the Euclidean
residual `WithLp.toLp 2 pHat - WithLp.toLp 2 π`. -/
theorem dpdScoreVec_eq_toEuclideanLin_sub {ι I₀ : Type*} [Fintype ι] [DecidableEq ι]
    (β : ℝ) (π : ι → ℝ) (W : Matrix ι I₀ ℝ) (pHat : ι → ℝ) :
    dpdScoreVec β π W pHat =
      (W.transpose * Matrix.diagonal (fun j ↦ π j ^ (β - 1))).toEuclideanLin
        (WithLp.toLp 2 pHat - WithLp.toLp 2 π) := by
  ext r
  simp only [dpdScoreVec_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_diagonal, Matrix.transpose_apply, PiLp.sub_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Additivity of `dpdScoreVec` in the perturbation `pHat - π`. -/
theorem dpdScoreVec_add_sub {ι I₀ : Type*} [Fintype ι] (β : ℝ) (π : ι → ℝ)
    (W : Matrix ι I₀ ℝ) (u v : ι → ℝ) :
    dpdScoreVec β π W (fun j ↦ π j + (u j + v j)) =
      dpdScoreVec β π W (fun j ↦ π j + u j) + dpdScoreVec β π W (fun j ↦ π j + v j) := by
  ext r
  simp only [dpdScoreVec_apply, PiLp.add_apply, add_sub_cancel_left, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Homogeneity of `dpdScoreVec` with respect to scaling the residual `pHat - π`. -/
theorem smul_dpdScoreVec {ι I₀ : Type*} [Fintype ι] (c β : ℝ) (π : ι → ℝ)
    (W : Matrix ι I₀ ℝ) (pHat : ι → ℝ) :
    c • dpdScoreVec β π W pHat =
      dpdScoreVec β π W (fun j ↦ π j + c * (pHat j - π j)) := by
  ext r
  simp only [PiLp.smul_apply, smul_eq_mul, dpdScoreVec_apply, add_sub_cancel_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Parametric multinomial DPD sensitivity/information matrix `J_β = Wᵀ diag(π ^ (β - 1)) W`. -/
noncomputable def dpdInfoMatrix {ι I₀ : Type*} [Fintype ι] [DecidableEq ι] (β : ℝ) (π : ι → ℝ)
    (W : Matrix ι I₀ ℝ) : Matrix I₀ I₀ ℝ :=
  W.transpose * Matrix.diagonal (fun j ↦ π j ^ (β - 1)) * W

/-- Defining formula for `PaperLib.ProbabilityTheory.dpdInfoMatrix`. -/
theorem dpdInfoMatrix_def {ι I₀ : Type*} [Fintype ι] [DecidableEq ι] (β : ℝ) (π : ι → ℝ)
    (W : Matrix ι I₀ ℝ) :
    dpdInfoMatrix β π W = W.transpose * Matrix.diagonal (fun j ↦ π j ^ (β - 1)) * W := by rfl

@[simp, grind =]
theorem dpdInfoMatrix_apply {ι I₀ : Type*} [Fintype ι] [DecidableEq ι] (β : ℝ) (π : ι → ℝ)
    (W : Matrix ι I₀ ℝ) (r s : I₀) :
    dpdInfoMatrix β π W r s = ∑ j, W j r * π j ^ (β - 1) * W j s := by
  have h : W.transpose * Matrix.diagonal (fun j ↦ π j ^ (β - 1)) =
      Matrix.of fun r j ↦ W j r * π j ^ (β - 1) := by ext a b; simp [Matrix.mul_diagonal]
  rw [dpdInfoMatrix_def, h, Matrix.mul_apply]; simp

/-- `dpdInfoMatrix β π W` is symmetric. -/
@[simp]
theorem isSymm_dpdInfoMatrix {ι I₀ : Type*} [Fintype ι] [DecidableEq ι] (β : ℝ) (π : ι → ℝ)
    (W : Matrix ι I₀ ℝ) : (dpdInfoMatrix β π W).IsSymm := by
  ext r s; simp only [Matrix.transpose_apply, dpdInfoMatrix_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Parametric multinomial DPD score covariance matrix
`K_β = Wᵀ (diag(π ^ (2β - 1)) - π^β (π^β)ᵀ) W`. -/
noncomputable def dpdScoreCovMatrix {ι I₀ : Type*} [Fintype ι] [DecidableEq ι] (β : ℝ) (π : ι → ℝ)
    (W : Matrix ι I₀ ℝ) : Matrix I₀ I₀ ℝ :=
  W.transpose * (Matrix.diagonal (fun j ↦ π j ^ (2 * β - 1)) -
    Matrix.vecMulVec (fun j ↦ π j ^ β) (fun j ↦ π j ^ β)) * W

/-- Defining formula for `PaperLib.ProbabilityTheory.dpdScoreCovMatrix`. -/
theorem dpdScoreCovMatrix_def {ι I₀ : Type*} [Fintype ι] [DecidableEq ι] (β : ℝ) (π : ι → ℝ)
    (W : Matrix ι I₀ ℝ) :
    dpdScoreCovMatrix β π W = W.transpose * (Matrix.diagonal (fun j ↦ π j ^ (2 * β - 1)) -
      Matrix.vecMulVec (fun j ↦ π j ^ β) (fun j ↦ π j ^ β)) * W := by rfl

@[simp, grind =]
theorem dpdScoreCovMatrix_apply {ι I₀ : Type*} [Fintype ι] [DecidableEq ι] (β : ℝ) (π : ι → ℝ)
    (W : Matrix ι I₀ ℝ) (r s : I₀) :
    dpdScoreCovMatrix β π W r s = ∑ j, (∑ i, W i r *
      ((if i = j then π i ^ (2 * β - 1) else 0) - π i ^ β * π j ^ β)) * W j s := by
  simp [dpdScoreCovMatrix, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

/-- `dpdScoreCovMatrix β π W` is symmetric. -/
@[simp]
theorem isSymm_dpdScoreCovMatrix {ι I₀ : Type*} [Fintype ι] [DecidableEq ι] (β : ℝ) (π : ι → ℝ)
    (W : Matrix ι I₀ ℝ) : (dpdScoreCovMatrix β π W).IsSymm := by
  have hvmv : (Matrix.vecMulVec (fun j ↦ π j ^ β) (fun j ↦ π j ^ β)).transpose =
      Matrix.vecMulVec (fun j ↦ π j ^ β) (fun j ↦ π j ^ β) := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  rw [Matrix.IsSymm, dpdScoreCovMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_sub, Matrix.diagonal_transpose, hvmv,
    Matrix.mul_assoc]

/-- **Congruence factorization of $K_\beta$**: when every cell weight `π j` is strictly positive,
`dpdScoreCovMatrix β π W` factors as `(D W)ᵀ (multinomialCovMatrix π) (D W)` where
`D = Matrix.diagonal (fun j ↦ π j ^ (β - 1))`. -/
theorem dpdScoreCovMatrix_eq_congruence {ι I₀ : Type*} [Fintype ι] [DecidableEq ι]
    (β : ℝ) {π : ι → ℝ} (W : Matrix ι I₀ ℝ) (hπ : ∀ j, 0 < π j) :
    dpdScoreCovMatrix β π W =
      (Matrix.diagonal (fun j ↦ π j ^ (β - 1)) * W).transpose * multinomialCovMatrix π *
        (Matrix.diagonal (fun j ↦ π j ^ (β - 1)) * W) := by
  let D : Matrix ι ι ℝ := Matrix.diagonal (fun j ↦ π j ^ (β - 1))
  have hpow1 (j : ι) : π j ^ (β - 1) * π j = π j ^ β := by
    calc π j ^ (β - 1) * π j = π j ^ (β - 1) * π j ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = π j ^ (β - 1 + 1) := (Real.rpow_add (hπ j) (β - 1) 1).symm
      _ = π j ^ β := by ring_nf
  have hpow2 (j : ι) : π j ^ β * π j ^ (β - 1) = π j ^ (2 * β - 1) := by
    rw [← Real.rpow_add (hπ j)]; ring_nf
  have hmid : D * multinomialCovMatrix π * D = Matrix.diagonal (fun j ↦ π j ^ (2 * β - 1)) -
      Matrix.vecMulVec (fun j ↦ π j ^ β) (fun j ↦ π j ^ β) := by
    ext i j
    simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal, multinomialCovMatrix_apply,
      Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      calc (π i ^ (β - 1) * (π i - π i * π i)) * π i ^ (β - 1)
          = (π i ^ (β - 1) * π i) * π i ^ (β - 1) -
              (π i ^ (β - 1) * π i) * (π i ^ (β - 1) * π i) := by ring
        _ = π i ^ (2 * β - 1) - π i ^ β * π i ^ β := by rw [hpow1 i, hpow2 i]
    · simp only [hij, ↓reduceIte, zero_sub]
      calc (π i ^ (β - 1) * -(π i * π j)) * π j ^ (β - 1)
          = -((π i ^ (β - 1) * π i) * (π j ^ (β - 1) * π j)) := by ring
        _ = -(π i ^ β * π j ^ β) := by rw [hpow1 i, hpow1 j]
  rw [dpdScoreCovMatrix_def, ← hmid]
  simp only [D, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- At `β = 0` (the Kullback–Leibler / maximum-likelihood limit), `dpdScoreCovMatrix 0 π W`
coincides with the Fisher information matrix `dpdInfoMatrix 0 π W` whenever `∀ j, 0 < π j` and
every column of `W` sums to zero. -/
theorem dpdScoreCovMatrix_zero_eq_dpdInfoMatrix {ι I₀ : Type*} [Fintype ι] [DecidableEq ι]
    {π : ι → ℝ} {W : Matrix ι I₀ ℝ} (hπ : ∀ j, 0 < π j) (hW : ∀ r : I₀, ∑ j, W j r = 0) :
    dpdScoreCovMatrix 0 π W = dpdInfoMatrix 0 π W := by
  rw [dpdScoreCovMatrix_eq_congruence 0 W hπ]
  let D : Matrix ι ι ℝ := Matrix.diagonal (fun j ↦ π j ^ ((0 : ℝ) - 1))
  have hinv (j : ι) : π j ^ ((0 : ℝ) - 1) * π j = 1 := by
    rw [zero_sub, Real.rpow_neg_one, inv_mul_cancel₀ (hπ j).ne']
  have hcol (r : I₀) : ∑ j, π j * (D * W) j r = 0 := by
    simp only [D, Matrix.diagonal_mul]
    calc ∑ j, π j * (π j ^ ((0 : ℝ) - 1) * W j r)
        = ∑ j, (π j ^ ((0 : ℝ) - 1) * π j) * W j r := Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ j, W j r := by simp_rw [hinv, one_mul]
      _ = 0 := hW r
  have hD3 : D * Matrix.diagonal π * D = D := by
    ext i j; by_cases hij : i = j
    · subst hij; simp only [D, Matrix.mul_diagonal, Matrix.diagonal_apply_eq]; rw [hinv i, one_mul]
    · simp [D, Matrix.diagonal_apply_ne _ hij]
  have hfirst : (D * W).transpose * Matrix.diagonal π * (D * W) = dpdInfoMatrix 0 π W := by
    calc (D * W).transpose * Matrix.diagonal π * (D * W)
        = W.transpose * (D * Matrix.diagonal π * D) * W := by
          simp only [D, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = dpdInfoMatrix 0 π W := by rw [hD3, dpdInfoMatrix_def]
  have hsecond : (D * W).transpose * Matrix.vecMulVec π π * (D * W) = 0 := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
    calc ∑ i, (∑ j, (D * W) j r * (π j * π i)) * (D * W) i s
        = (∑ j, π j * (D * W) j r) * (∑ i, π i * (D * W) i s) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [hcol r, zero_mul]
  change (D * W).transpose * multinomialCovMatrix π * (D * W) = dpdInfoMatrix 0 π W
  rw [multinomialCovMatrix_def, Matrix.mul_sub, Matrix.sub_mul, hfirst, hsecond, sub_zero]

/-- **Strict positive definiteness of $J_\beta$**: if all cell probabilities `π j` are strictly
positive and `W` has full column rank (`Function.Injective W.mulVec`), then `dpdInfoMatrix β π W`
is strictly positive definite for every `β : ℝ`. -/
theorem posDef_dpdInfoMatrix {ι I₀ : Type*} [Fintype ι] [DecidableEq ι] [Fintype I₀]
    (β : ℝ) {π : ι → ℝ} {W : Matrix ι I₀ ℝ} (hπ : ∀ j, 0 < π j)
    (hW_inj : Function.Injective W.mulVec) :
    (dpdInfoMatrix β π W).PosDef := by
  have hD : (Matrix.diagonal (fun j ↦ π j ^ (β - 1))).PosDef :=
    Matrix.PosDef.diagonal fun j ↦ Real.rpow_pos_of_pos (hπ j) (β - 1)
  simpa only [dpdInfoMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hD.conjTranspose_mul_mul_same hW_inj

/-- **Strict positive definiteness of $K_\beta$**: if `π` has strictly positive coordinates summing
to `1`, every column of `W` sums to `0`, and `W` has full column rank
(`Function.Injective W.mulVec`), then `dpdScoreCovMatrix β π W` is strictly positive definite for
every `β : ℝ`. -/
theorem posDef_dpdScoreCovMatrix {ι I₀ : Type*} [Fintype ι] [DecidableEq ι] [Fintype I₀]
    (β : ℝ) {π : ι → ℝ} {W : Matrix ι I₀ ℝ} (hπ : ∀ j, 0 < π j) (hπ_sum : ∑ j, π j = 1)
    (hW_sum : ∀ r : I₀, ∑ j, W j r = 0) (hW_inj : Function.Injective W.mulVec) :
    (dpdScoreCovMatrix β π W).PosDef := by
  let A : Matrix ι I₀ ℝ := Matrix.diagonal (fun j ↦ π j ^ (β - 1)) * W
  have hsymm : (dpdScoreCovMatrix β π W).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_dpdScoreCovMatrix β π W)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  simp only [star_trivial]
  rw [dpdScoreCovMatrix_eq_congruence β W hπ]
  change 0 < x ⬝ᵥ (A.transpose * multinomialCovMatrix π * A).mulVec x
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hpsd := posSemidef_multinomialCovMatrix (fun j ↦ (hπ j).le) hπ_sum
  have hnonneg : 0 ≤ (A.mulVec x) ⬝ᵥ (multinomialCovMatrix π).mulVec (A.mulVec x) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg (A.mulVec x)
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hx ?_
  obtain ⟨c, hc⟩ :=
    (dotProduct_mulVec_multinomialCovMatrix_eq_zero_iff hπ hπ_sum (A.mulVec x)).mp hzero.symm
  have hAx (j : ι) : A.mulVec x j = π j ^ (β - 1) * W.mulVec x j := by
    change ((Matrix.diagonal (fun k ↦ π k ^ (β - 1)) * W).mulVec x) j = _
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  have hWx (j : ι) : W.mulVec x j = c * (π j ^ (β - 1))⁻¹ := by
    have hpos : π j ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos (hπ j) (β - 1)).ne'
    apply mul_left_cancel₀ hpos
    rw [← hAx j, hc j, ← mul_assoc, mul_comm (π j ^ (β - 1)) c, mul_assoc,
      mul_inv_cancel₀ hpos, mul_one]
  have hsum_Wx : ∑ j, W.mulVec x j = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hW_sum, zero_mul, Finset.sum_const_zero]
  have huniv_ne : (Finset.univ : Finset ι).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hπ_sum
    exact zero_ne_one hπ_sum
  have hsum_inv_pos : 0 < ∑ j : ι, (π j ^ (β - 1))⁻¹ :=
    Finset.sum_pos (fun j _ ↦ inv_pos.mpr (Real.rpow_pos_of_pos (hπ j) (β - 1))) huniv_ne
  have hc0 : c = 0 := by
    have hcsum : c * ∑ j : ι, (π j ^ (β - 1))⁻¹ = 0 := by
      rw [Finset.mul_sum, ← hsum_Wx]
      exact Finset.sum_congr rfl fun j _ ↦ (hWx j).symm
    exact (mul_eq_zero.mp hcsum).resolve_right hsum_inv_pos.ne'
  refine hW_inj (funext fun j ↦ ?_)
  rw [hWx j, hc0, zero_mul, Matrix.mulVec_zero, Pi.zero_apply]

/-- **DPD score central limit theorem**: under `HasLaw (counts N) (multinomialMeasure N p) (P N)`
and strictly positive cell probabilities `∀ j, 0 < (p.weights j : ℝ)`, the `√N`-scaled DPD score
vector at the true probability vector converges in distribution as `N → ∞` to
`multivariateGaussian 0 (dpdScoreCovMatrix β (fun j ↦ (p.weights j : ℝ)) W)`. -/
theorem tendstoInDistribution_sqrt_smul_dpdScoreVec
    {ι I₀ : Type*} [Fintype ι] [DecidableEq ι] [Fintype I₀] [DecidableEq I₀]
    {p : Convexity.StdSimplex ℝ≥0 ι} {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {counts : (N : ℕ) → Ω N → ι → ℕ}
    (β : ℝ) (W : Matrix ι I₀ ℝ)
    (hcounts : ∀ N, HasLaw (counts N) (TauCeti.Probability.multinomialMeasure N p) (P N))
    (hp_pos : ∀ j, 0 < (p.weights j : ℝ)) :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) •
        dpdScoreVec β (fun j ↦ (p.weights j : ℝ)) W
          (fun j ↦ multinomialEmpiricalProb N (counts N ω) j))
      atTop (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀) P
      (multivariateGaussian 0 (dpdScoreCovMatrix β (fun j ↦ (p.weights j : ℝ)) W)) := by
  let π : ι → ℝ := fun j ↦ (p.weights j : ℝ)
  let L : Matrix I₀ ι ℝ := (Matrix.diagonal (fun j ↦ π j ^ (β - 1)) * W).transpose
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ I₀ :=
    L.toEuclideanLin.toContinuousLinearMap
  have hL_eq : L = W.transpose * Matrix.diagonal (fun j ↦ π j ^ (β - 1)) := by
    simp [L, Matrix.transpose_mul, Matrix.diagonal_transpose]
  have hclt :=
    (tendstoInDistribution_sqrt_smul_multinomialEmpiricalProb_sub hcounts).continuous_comp
      T.continuous
  have hpt (N : ℕ) (ω : Ω N) :
      Real.sqrt (N : ℝ) • dpdScoreVec β π W (fun j ↦ multinomialEmpiricalProb N (counts N ω) j) =
        T (Real.sqrt (N : ℝ) •
          (multinomialEmpiricalProb N (counts N ω) - multinomialSimplexVec p)) := by
    rw [dpdScoreVec_eq_toEuclideanLin_sub, ← hL_eq, ← map_smul]; rfl
  have hπ_sum : ∑ j, π j = 1 := by
    dsimp [π]; exact_mod_cast p.total_of_fintype
  have hS : (multinomialCovMatrix π).PosSemidef :=
    posSemidef_multinomialCovMatrix (fun j ↦ (hp_pos j).le) hπ_sum
  have hmap : (multivariateGaussian 0 (multinomialCovMatrix π)).map (T ∘ id) =
      multivariateGaussian 0 (dpdScoreCovMatrix β π W) := by
    have hT_aff : (T ∘ id) = fun z : EuclideanSpace ℝ ι ↦ L.toEuclideanLin z + 0 := by
      ext z r; dsimp [T]; rw [add_zero]
    have hcov : L * multinomialCovMatrix π * L.transpose = dpdScoreCovMatrix β π W := by
      simpa only [L, Matrix.transpose_transpose] using
        (dpdScoreCovMatrix_eq_congruence β W hp_pos).symm
    rw [hT_aff, TauCeti.Probability.map_affine_multivariateGaussian 0 hS L 0, map_zero, add_zero,
      hcov]
  have hpm :
      (⟨(multivariateGaussian 0 (multinomialCovMatrix π)).map (T ∘ id), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ I₀)) =
      ⟨(multivariateGaussian 0 (dpdScoreCovMatrix β π W)).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hmap.trans Measure.map_id.symm)
  have hfun : (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) •
        dpdScoreVec β (fun j ↦ (p.weights j : ℝ)) W
          (fun j ↦ multinomialEmpiricalProb N (counts N ω) j)) =
      fun (N : ℕ) ω ↦ T (Real.sqrt (N : ℝ) •
        (multinomialEmpiricalProb N (counts N ω) - multinomialSimplexVec p)) :=
    funext fun N ↦ funext fun ω ↦ hpt N ω
  rw [hfun]
  exact ⟨hclt.forall_aemeasurable, aemeasurable_id, hpm ▸ hclt.tendsto⟩

end DPDScoreAndMatrices

/-! ### 4. Linear Constraint Projection Vectors and Matrices $Q_\beta, P_\beta, \Sigma_\beta$ -/

private lemma vecMulVec_mulVec_apply {I₀ : Type*} [Fintype I₀] (u v x : I₀ → ℝ) (r : I₀) :
    (Matrix.vecMulVec u v).mulVec x r = (v ⬝ᵥ x) * u r := by
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

private lemma mul_vecMulVec_eq {I₀ : Type*} [Fintype I₀] (A : Matrix I₀ I₀ ℝ) (u v : I₀ → ℝ) :
    A * Matrix.vecMulVec u v = Matrix.vecMulVec (A.mulVec u) v := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

section ConstraintProjections

variable {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]

private lemma inner_toEuclideanLin_eq_dotProduct_mulVec (A : Matrix I₀ I₀ ℝ)
    (x y : EuclideanSpace ℝ I₀) :
    ⟪x, A.toEuclideanLin y⟫ = x.ofLp ⬝ᵥ A.mulVec y.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, mul_comm]

private lemma isSymm_inv_of_posDef {J : Matrix I₀ I₀ ℝ} (hJ : J.PosDef) : J⁻¹.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hJ.inv.isHermitian

/-- Linear constraint dual vector `Q = (mᵀ J⁻¹ m)⁻¹ J⁻¹ m` in `EuclideanSpace ℝ I₀`. -/
noncomputable def dpdConstraintQ (J : Matrix I₀ I₀ ℝ) (m : EuclideanSpace ℝ I₀) :
    EuclideanSpace ℝ I₀ :=
  (⟪m, J⁻¹.toEuclideanLin m⟫)⁻¹ • (J⁻¹.toEuclideanLin m)

/-- Defining formula for `PaperLib.ProbabilityTheory.dpdConstraintQ`. -/
theorem dpdConstraintQ_def (J : Matrix I₀ I₀ ℝ) (m : EuclideanSpace ℝ I₀) :
    dpdConstraintQ J m = (⟪m, J⁻¹.toEuclideanLin m⟫)⁻¹ • (J⁻¹.toEuclideanLin m) := by rfl

@[simp, grind =]
theorem dpdConstraintQ_apply (J : Matrix I₀ I₀ ℝ) (m : EuclideanSpace ℝ I₀) (r : I₀) :
    dpdConstraintQ J m r = (⟪m, J⁻¹.toEuclideanLin m⟫)⁻¹ * (J⁻¹.toEuclideanLin m r) := by rfl

/-- Linearly constrained inverse-information projection matrix `P = J⁻¹ - Q mᵀ J⁻¹` (written with
`J⁻¹.transpose.mulVec m.ofLp` for general `J`, coinciding with `J⁻¹ m` when `J` is symmetric). -/
noncomputable def dpdConstraintP (J : Matrix I₀ I₀ ℝ) (m : EuclideanSpace ℝ I₀) : Matrix I₀ I₀ ℝ :=
  J⁻¹ - Matrix.vecMulVec (dpdConstraintQ J m).ofLp (J⁻¹.transpose.mulVec m.ofLp)

/-- Defining formula for `PaperLib.ProbabilityTheory.dpdConstraintP`. -/
theorem dpdConstraintP_def (J : Matrix I₀ I₀ ℝ) (m : EuclideanSpace ℝ I₀) :
    dpdConstraintP J m =
      J⁻¹ - Matrix.vecMulVec (dpdConstraintQ J m).ofLp (J⁻¹.transpose.mulVec m.ofLp) := by rfl

@[simp, grind =]
theorem dpdConstraintP_apply (J : Matrix I₀ I₀ ℝ) (m : EuclideanSpace ℝ I₀) (r s : I₀) :
    dpdConstraintP J m r s =
      J⁻¹ r s - dpdConstraintQ J m r * (J⁻¹.transpose.mulVec m.ofLp s) := by rfl

/-- Asymptotic covariance matrix `Σ = P K P` of the restricted minimum-DPD estimator under the
linear constraint `mᵀ θ = d`. -/
noncomputable def dpdRestrictedCov (J K : Matrix I₀ I₀ ℝ) (m : EuclideanSpace ℝ I₀) :
    Matrix I₀ I₀ ℝ :=
  dpdConstraintP J m * K * dpdConstraintP J m

/-- Defining formula for `PaperLib.ProbabilityTheory.dpdRestrictedCov`. -/
theorem dpdRestrictedCov_def (J K : Matrix I₀ I₀ ℝ) (m : EuclideanSpace ℝ I₀) :
    dpdRestrictedCov J K m = dpdConstraintP J m * K * dpdConstraintP J m := by rfl

@[simp, grind =]
theorem dpdRestrictedCov_apply (J K : Matrix I₀ I₀ ℝ) (m : EuclideanSpace ℝ I₀) (r s : I₀) :
    dpdRestrictedCov J K m r s =
      ∑ a, (∑ b, dpdConstraintP J m r b * K b a) * dpdConstraintP J m a s := by
  simp [dpdRestrictedCov, Matrix.mul_apply]

/-- For positive definite `J` and nonzero constraint vector `m`, the quadratic form
`⟪m, J⁻¹.toEuclideanLin m⟫` is strictly positive. -/
theorem inner_inv_pos_of_posDef {J : Matrix I₀ I₀ ℝ} {m : EuclideanSpace ℝ I₀}
    (hJ : J.PosDef) (hm : m ≠ 0) : 0 < ⟪m, J⁻¹.toEuclideanLin m⟫ := by
  rw [inner_toEuclideanLin_eq_dotProduct_mulVec]
  simpa only [star_trivial] using
    hJ.inv.dotProduct_mulVec_pos fun h0 ↦ hm (WithLp.ofLp_injective 2 h0)

/-- Normalization identity `⟪m, dpdConstraintQ J m⟫ = 1` for positive definite `J` and `m ≠ 0`. -/
theorem inner_dpdConstraintQ_eq_one {J : Matrix I₀ I₀ ℝ} {m : EuclideanSpace ℝ I₀}
    (hJ : J.PosDef) (hm : m ≠ 0) : ⟪m, dpdConstraintQ J m⟫ = 1 := by
  rw [dpdConstraintQ_def, real_inner_smul_right,
    inv_mul_cancel₀ (inner_inv_pos_of_posDef hJ hm).ne']

/-- For positive definite `J` and `m ≠ 0`, `dpdConstraintQ J m` is nonzero. -/
theorem dpdConstraintQ_ne_zero {J : Matrix I₀ I₀ ℝ} {m : EuclideanSpace ℝ I₀}
    (hJ : J.PosDef) (hm : m ≠ 0) : dpdConstraintQ J m ≠ 0 := fun h0 ↦ by
  have h1 := inner_dpdConstraintQ_eq_one hJ hm
  rw [h0, inner_zero_right] at h1; exact zero_ne_one h1

/-- When `J` is positive definite, `dpdConstraintP J m` is symmetric. -/
theorem isSymm_dpdConstraintP {J : Matrix I₀ I₀ ℝ} (hJ : J.PosDef) (m : EuclideanSpace ℝ I₀) :
    (dpdConstraintP J m).IsSymm := by
  have hJinv_symm : J⁻¹.transpose = J⁻¹ := isSymm_inv_of_posDef hJ
  ext r s
  simp only [Matrix.transpose_apply, dpdConstraintP_apply, hJinv_symm, dpdConstraintQ_apply,
    Matrix.toLpLin_apply]
  have hentry : J⁻¹ s r = J⁻¹ r s := congr_fun (congr_fun hJinv_symm r) s
  rw [hentry]; ring

/-- `dpdConstraintP J m` annihilates the constraint normal vector `m`. -/
theorem dpdConstraintP_toEuclideanLin_self {J : Matrix I₀ I₀ ℝ} (hJ : J.PosDef)
    (m : EuclideanSpace ℝ I₀) :
    (dpdConstraintP J m).toEuclideanLin m = 0 := by
  by_cases hm : m = 0
  · rw [hm, map_zero]
  · have hJinv_symm : J⁻¹.transpose = J⁻¹ := isSymm_inv_of_posDef hJ
    have hdot : (J⁻¹.transpose.mulVec m.ofLp) ⬝ᵥ m.ofLp = ⟪m, J⁻¹.toEuclideanLin m⟫ := by
      rw [hJinv_symm, dotProduct_comm, inner_toEuclideanLin_eq_dotProduct_mulVec]
    have hpos : ⟪m, J⁻¹.toEuclideanLin m⟫ ≠ 0 := (inner_inv_pos_of_posDef hJ hm).ne'
    ext r
    simp only [Matrix.toLpLin_apply, dpdConstraintP_def, Matrix.sub_mulVec, Pi.sub_apply,
      PiLp.zero_apply, vecMulVec_mulVec_apply, hdot]
    change J⁻¹.mulVec m.ofLp r -
      ⟪m, J⁻¹.toEuclideanLin m⟫ * ((⟪m, J⁻¹.toEuclideanLin m⟫)⁻¹ * J⁻¹.mulVec m.ofLp r) = 0
    rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul, sub_self]

/-- Every vector in the range of `(dpdConstraintP J m).toEuclideanLin` is orthogonal to `m`. -/
theorem inner_left_dpdConstraintP_toEuclideanLin {J : Matrix I₀ I₀ ℝ} (hJ : J.PosDef)
    (m u : EuclideanSpace ℝ I₀) : ⟪m, (dpdConstraintP J m).toEuclideanLin u⟫ = 0 := by
  have hsymm : (dpdConstraintP J m)ᴴ = dpdConstraintP J m := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact isSymm_dpdConstraintP hJ m
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hsymm,
    dpdConstraintP_toEuclideanLin_self hJ m, inner_zero_left]

/-- **Complementary projection identity**: `J * dpdConstraintP J m + m Qᵀ = 1` for `J.PosDef`. -/
theorem mul_dpdConstraintP_add_vecMulVec {J : Matrix I₀ I₀ ℝ} (hJ : J.PosDef)
    (m : EuclideanSpace ℝ I₀) :
    J * dpdConstraintP J m + Matrix.vecMulVec m.ofLp (dpdConstraintQ J m).ofLp = 1 := by
  have hJ_inv : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J (J.isUnit_iff_isUnit_det.mp hJ.isUnit)
  have hJinv_symm : J⁻¹.transpose = J⁻¹ := isSymm_inv_of_posDef hJ
  have hJQ : J.mulVec (dpdConstraintQ J m).ofLp = (⟪m, J⁻¹.toEuclideanLin m⟫)⁻¹ • m.ofLp := by
    change J.mulVec ((⟪m, J⁻¹.toEuclideanLin m⟫)⁻¹ • J⁻¹.mulVec m.ofLp) = _
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hJ_inv, Matrix.one_mulVec]
  have hprod : J * Matrix.vecMulVec (dpdConstraintQ J m).ofLp (J⁻¹.transpose.mulVec m.ofLp) =
      Matrix.vecMulVec m.ofLp (dpdConstraintQ J m).ofLp := by
    rw [mul_vecMulVec_eq, hJQ, hJinv_symm]; ext r s
    simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, dpdConstraintQ_apply,
      Matrix.toLpLin_apply]; ring
  rw [dpdConstraintP_def, Matrix.mul_sub, hJ_inv, hprod, sub_add_cancel]

/-- **Generalized-inverse idempotence**: `P * J * P = P` for positive definite `J`. -/
theorem dpdConstraintP_mul_mul_self {J : Matrix I₀ I₀ ℝ} (hJ : J.PosDef)
    (m : EuclideanSpace ℝ I₀) :
    dpdConstraintP J m * J * dpdConstraintP J m = dpdConstraintP J m := by
  have hJP := eq_sub_of_add_eq (mul_dpdConstraintP_add_vecMulVec hJ m)
  have hPm : (dpdConstraintP J m).mulVec m.ofLp = 0 := by
    simpa only [Matrix.toLpLin_apply, WithLp.toLp_eq_zero] using
      dpdConstraintP_toEuclideanLin_self hJ m
  have hann : dpdConstraintP J m * Matrix.vecMulVec m.ofLp (dpdConstraintQ J m).ofLp = 0 := by
    rw [mul_vecMulVec_eq, hPm]; ext r s; simp [Matrix.vecMulVec_apply]
  rw [Matrix.mul_assoc, hJP, Matrix.mul_sub, Matrix.mul_one, hann, sub_zero]

/-- When `J` is positive definite and `K` is positive semidefinite, the restricted asymptotic
covariance matrix `dpdRestrictedCov J K m = P * K * P` is positive semidefinite. -/
theorem posSemidef_dpdRestrictedCov {J K : Matrix I₀ I₀ ℝ} (hJ : J.PosDef) (hK : K.PosSemidef)
    (m : EuclideanSpace ℝ I₀) : (dpdRestrictedCov J K m).PosSemidef := by
  have hcov : dpdRestrictedCov J K m = dpdConstraintP J m * K * (dpdConstraintP J m)ᴴ := by
    rw [dpdRestrictedCov_def, Matrix.conjTranspose_eq_transpose_of_trivial,
      (isSymm_dpdConstraintP hJ m).eq]
  rw [hcov]; exact hK.mul_mul_conjTranspose_same (dpdConstraintP J m)

/-- When both `J` and `K` are strictly positive definite and `m ≠ 0`, the scalar Rao-statistic
denominator `⟪dpdConstraintQ J m, K.toEuclideanLin (dpdConstraintQ J m)⟫` is strictly positive. -/
theorem inner_dpdConstraintQ_pos {J K : Matrix I₀ I₀ ℝ} {m : EuclideanSpace ℝ I₀}
    (hJ : J.PosDef) (hK : K.PosDef) (hm : m ≠ 0) :
    0 < ⟪dpdConstraintQ J m, K.toEuclideanLin (dpdConstraintQ J m)⟫ := by
  rw [inner_toEuclideanLin_eq_dotProduct_mulVec]
  simpa only [star_trivial] using
    hK.dotProduct_mulVec_pos fun h0 ↦ dpdConstraintQ_ne_zero hJ hm (WithLp.ofLp_injective 2 h0)

/-- **KKT saddle-point linear system solver**: for positive definite `J` and `m ≠ 0`, if `δ`, `u`,
and Lagrange multiplier `μ` satisfy `-J δ + μ • m = -u` and `⟪m, δ⟫ = 0`, then
`δ = (dpdConstraintP J m).toEuclideanLin u` and `μ = -⟪dpdConstraintQ J m, u⟫`. -/
theorem eq_dpdConstraintP_and_neg_inner_dpdConstraintQ_of_kkt
    {J : Matrix I₀ I₀ ℝ} {m δ u : EuclideanSpace ℝ I₀} {μ : ℝ} (hJ : J.PosDef) (hm : m ≠ 0)
    (hkkt : -J.toEuclideanLin δ + μ • m = -u) (horth : ⟪m, δ⟫ = 0) :
    δ = (dpdConstraintP J m).toEuclideanLin u ∧ μ = -⟪dpdConstraintQ J m, u⟫ := by
  have hinv_J : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J (J.isUnit_iff_isUnit_det.mp hJ.isUnit)
  have hJδ : J.toEuclideanLin δ = u + μ • m := by
    ext r; have hr := congr_arg (fun z : EuclideanSpace ℝ I₀ ↦ z r) hkkt
    simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at hr ⊢; linarith
  have hδ_expr : δ = J⁻¹.toEuclideanLin u + μ • J⁻¹.toEuclideanLin m := by
    have h := congr_arg J⁻¹.toEuclideanLin hJδ
    rw [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hinv_J] at h
    simpa only [Matrix.toLpLin_one, LinearMap.id_apply, map_add, map_smul] using h
  have hinner_symm : ⟪m, J⁻¹.toEuclideanLin u⟫ = ⟪J⁻¹.toEuclideanLin m, u⟫ := by
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hJ.inv.isHermitian]
  have hc_pos : 0 < ⟪m, J⁻¹.toEuclideanLin m⟫ := inner_inv_pos_of_posDef hJ hm
  have hμ : μ = -⟪dpdConstraintQ J m, u⟫ := by
    have h0 : ⟪m, J⁻¹.toEuclideanLin u⟫ + μ * ⟪m, J⁻¹.toEuclideanLin m⟫ = 0 := by
      have h := horth; rw [hδ_expr, inner_add_right, real_inner_smul_right] at h; exact h
    have hμ_calc : μ = -(⟪m, J⁻¹.toEuclideanLin m⟫)⁻¹ * ⟪m, J⁻¹.toEuclideanLin u⟫ := by
      apply mul_right_cancel₀ hc_pos.ne'
      calc μ * ⟪m, J⁻¹.toEuclideanLin m⟫ = -⟪m, J⁻¹.toEuclideanLin u⟫ :=
            eq_neg_of_add_eq_zero_right h0
        _ = (-(⟪m, J⁻¹.toEuclideanLin m⟫)⁻¹ * ⟪m, J⁻¹.toEuclideanLin u⟫) *
              ⟪m, J⁻¹.toEuclideanLin m⟫ := by
            rw [mul_right_comm, neg_mul, inv_mul_cancel₀ hc_pos.ne', neg_one_mul]
    rw [hμ_calc, hinner_symm, dpdConstraintQ_def, real_inner_smul_left, neg_mul]
  refine ⟨?_, hμ⟩
  rw [hδ_expr, hμ]
  have hJinv_tr : J⁻¹.transpose = J⁻¹ := isSymm_inv_of_posDef hJ
  have hPu : (dpdConstraintP J m).toEuclideanLin u =
      J⁻¹.toEuclideanLin u - ⟪J⁻¹.toEuclideanLin m, u⟫ • dpdConstraintQ J m := by
    ext r
    have hdot : (J⁻¹.mulVec m.ofLp) ⬝ᵥ u.ofLp = ⟪J⁻¹.toEuclideanLin m, u⟫ := by
      simp [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm]
    change ((dpdConstraintP J m).mulVec u.ofLp) r =
      (J⁻¹.mulVec u.ofLp) r - ⟪J⁻¹.toEuclideanLin m, u⟫ * (dpdConstraintQ J m).ofLp r
    rw [dpdConstraintP_def, Matrix.sub_mulVec, Pi.sub_apply, hJinv_tr, vecMulVec_mulVec_apply,
      hdot]
  rw [hPu, dpdConstraintQ_def, real_inner_smul_left, sub_eq_add_neg, smul_smul, ← neg_smul]
  congr 2; ring

/-- Concrete non-vacuity witness on `ι = Fin 3` and `I₀ = Fin 2`: there exist a strictly positive
3-cell probability vector `p`, a `3 × 2` Jacobian matrix `W` with zero column sums and injective
`W.mulVec`, and a nonzero constraint vector `m : EuclideanSpace ℝ (Fin 2)` such that for every
tuning parameter `β : ℝ`, `J_β` and `K_β` are strictly positive definite, `⟪m, Q_β⟫ = 1`,
`P_β m = 0`, `Σ_β` is positive semidefinite and nonzero, and `0 < ⟪Q_β, K_β Q_β⟫`. -/
private theorem exists_dpd_matrices_posDef_and_projection_witness :
    ∃ (p : Convexity.StdSimplex ℝ≥0 (Fin 3)) (W : Matrix (Fin 3) (Fin 2) ℝ)
      (m : EuclideanSpace ℝ (Fin 2)),
      (∀ j : Fin 3, 0 < (p.weights j : ℝ)) ∧ (∀ r : Fin 2, ∑ j : Fin 3, W j r = 0) ∧
      Function.Injective W.mulVec ∧ m ≠ 0 ∧
      ∀ β : ℝ,
        let π := fun j : Fin 3 ↦ (p.weights j : ℝ)
        let J := dpdInfoMatrix β π W
        let K := dpdScoreCovMatrix β π W
        J.PosDef ∧ K.PosDef ∧ ⟪m, dpdConstraintQ J m⟫ = 1 ∧
          (dpdConstraintP J m).toEuclideanLin m = 0 ∧ (dpdRestrictedCov J K m).PosSemidef ∧
          dpdRestrictedCov J K m ≠ 0 ∧
          0 < ⟪dpdConstraintQ J m, K.toEuclideanLin (dpdConstraintQ J m)⟫ := by
  let wFun : Fin 3 → ℝ≥0 := ![1 / 4, 1 / 4, 1 / 2]
  let p : Convexity.StdSimplex ℝ≥0 (Fin 3) :=
    { weights := Finsupp.equivFunOnFinite.symm wFun
      nonneg := fun _ ↦ bot_le
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
        simp only [Finsupp.coe_equivFunOnFinite_symm, wFun, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; ext; push_cast; norm_num }
  let W : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun j r ↦
    match j, r with
    | 0, 0 => 1 | 1, 0 => -1 | 2, 0 => 0
    | 0, 1 => 0 | 1, 1 => 1  | 2, 1 => -1
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hp_pos : ∀ j : Fin 3, 0 < (p.weights j : ℝ) := fun j ↦ by fin_cases j <;> simp [p, wFun]
  have hp_sum : ∑ j : Fin 3, (p.weights j : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
  have hW_sum : ∀ r : Fin 2, ∑ j : Fin 3, W j r = 0 := fun r ↦ by
    rw [Fin.sum_univ_three]; fin_cases r <;> simp [W]
  have hW_inj : Function.Injective W.mulVec := fun x y hxy ↦ by
    have h0 := congr_fun hxy 0; have h2 := congr_fun hxy 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, W, Matrix.of_apply] at h0 h2
    exact funext (Fin.forall_fin_two.mpr ⟨by linarith, by linarith⟩)
  have hm : m ≠ 0 := fun h0 ↦ by
    simpa [m] using congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
  refine ⟨p, W, m, hp_pos, hW_sum, hW_inj, hm, fun β ↦ ?_⟩
  dsimp only
  let π : Fin 3 → ℝ := fun j ↦ (p.weights j : ℝ)
  let J : Matrix (Fin 2) (Fin 2) ℝ := dpdInfoMatrix β π W
  let K : Matrix (Fin 2) (Fin 2) ℝ := dpdScoreCovMatrix β π W
  have hJ : J.PosDef := posDef_dpdInfoMatrix β hp_pos hW_inj
  have hK : K.PosDef := posDef_dpdScoreCovMatrix β hp_pos hp_sum hW_sum hW_inj
  have hSigma_ne : dpdRestrictedCov J K m ≠ 0 := fun h0 ↦ by
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    have hPv_ne : (dpdConstraintP J m).toEuclideanLin v ≠ 0 := fun hPv ↦ by
      have hPv_mul : (dpdConstraintP J m).mulVec v.ofLp = 0 := by
        simpa only [Matrix.toLpLin_apply, WithLp.toLp_eq_zero] using hPv
      have hid := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.mulVec v.ofLp)
        (mul_dpdConstraintP_add_vecMulVec hJ m)
      simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.one_mulVec] at hid
      rw [hPv_mul, Matrix.mulVec_zero, zero_add] at hid
      have h0_eq := congr_fun hid 0; have h1_eq := congr_fun hid 1
      simp only [vecMulVec_mulVec_apply, m, v, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h0_eq h1_eq
      linarith
    have hpos := hK.dotProduct_mulVec_pos fun hc ↦ hPv_ne (WithLp.ofLp_injective 2 hc)
    simp only [star_trivial] at hpos
    have hsymm : (dpdConstraintP J m).transpose = dpdConstraintP J m := isSymm_dpdConstraintP hJ m
    have hquad : v.ofLp ⬝ᵥ (dpdRestrictedCov J K m).mulVec v.ofLp =
        ((dpdConstraintP J m).toEuclideanLin v).ofLp ⬝ᵥ
          K.mulVec ((dpdConstraintP J m).toEuclideanLin v).ofLp := by
      rw [dpdRestrictedCov_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm]; rfl
    rw [h0, Matrix.zero_mulVec, dotProduct_zero] at hquad
    exact hpos.ne' hquad.symm
  exact ⟨hJ, hK, inner_dpdConstraintQ_eq_one hJ hm, dpdConstraintP_toEuclideanLin_self hJ m,
    posSemidef_dpdRestrictedCov hJ hK.posSemidef m, hSigma_ne, inner_dpdConstraintQ_pos hJ hK hm⟩

end ConstraintProjections

end PaperLib.ProbabilityTheory
