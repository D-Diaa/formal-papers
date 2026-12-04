module

public import PaperLib.Optimization.Nonconvex.StiefelConsensus.ConsensusPotential

import PaperLib.Analysis.Matrix.StiefelCanonicalGrad
import PaperLib.Optimization.Nonconvex.StiefelConsensus.PolarPerturbation

/-!
# Restricted Secant Inequality and Local Linear Consensus Rate on the Stiefel Manifold

This module establishes the Restricted Secant Inequality (RSI), local consensus-region invariance,
and Q-linear consensus convergence rates for unperturbed and tangent-perturbed Decentralized
Riemannian Consensus on the Stiefel manifold (DRCS) inside
`namespace PaperLib.Optimization.StiefelConsensus`, proved under standard Lean axioms.

Building on `PaperLib.Optimization.Nonconvex.StiefelConsensus.ConsensusPotential`, we prove the
Restricted Secant Inequality (RSI) on `stiefelConsensusRegion`, parameterized modulus and
contraction-margin bounds, strict contraction properties of `stiefelConsensusRate` on the
canonical domain `4 * r * δ₁ ^ 2 < 1` (or `≤ 1`) and `δ₂ ^ 2 < 2` (or `≤ 2`), one-step
contraction, parameterized polar IAM shift and `ℓ_∞` gradient-step bounds, consensus-region
invariance under bounded tangent perturbations, and multi-step unrolled and cumulative
squared-error estimates for DRCS and perturbed DRCS trajectories.

## Main declarations

* Restricted Secant Inequality: `stiefelConsensusPhi`, `stiefelConsensusPhi_nonneg`,
  `stiefelConsensusPhi_pos`, `stiefelConsensusGamma`, `stiefelConsensusGamma_nonneg`,
  `stiefelConsensusGamma_pos`, `stiefelConsensusGamma_le_consensusSpectralGap`,
  `mul_consensusSpectralGap_le_stiefelConsensusGamma`,
  `mul_one_sub_mixingSigma2_pow_le_stiefelConsensusGamma`,
  `stiefelConsensusRSI_of_sq_lt_two`, `stiefelConsensusRSI`.
* Local Q-linear contraction, region invariance, and multi-step bounds:
  `stiefelConsensusRate`, `stiefelConsensusRate_half`, `stiefelConsensusRate_sq`,
  `stiefelConsensusRate_le_one`, `stiefelConsensusRate_mem_Ico`, `stiefelConsensusRate_mem_Ioo`,
  `one_sub_stiefelConsensusRate_eq_div`,
  `mul_stiefelConsensusGamma_le_one_sub_stiefelConsensusRate`,
  `half_mul_stiefelConsensusGamma_le_one_sub_stiefelConsensusRate_half`,
  `sqrt_sum_sq_sub_alpha_grad_le`, `sqrt_sum_sq_perturbedDRCS_le_of_mem_stiefelIAMSet`,
  `sqrt_sum_sq_perturbedDRCS_le`, `norm_stiefelPolarIAM_sub_perturbedDRCSStep_le`,
  `norm_grad_step_sub_stiefelPolarIAM_le`, `perturbedDRCSStep_mem_stiefelConsensusRegion`,
  `drcsSeq_mem_stiefelConsensusRegion`, `drcsSeq_linear_rate`, `drcsSeq_pow_rate`,
  `perturbedDRCSSeq_mem_stiefelConsensusRegion`, `perturbedDRCSSeq_unroll`,
  `perturbedDRCSSeq_sum_sq_le`.

## References

* A. Sarlette and R. Sepulchre, *Consensus optimization on manifolds*, SIAM J. Control Optim.
  48 (2009), 56--76.
* A. Edelman, T. A. Arias, and S. T. Smith, *The geometry of algorithms with orthogonality
  constraints*, SIAM J. Matrix Anal. Appl. 20 (1998), 303--353.
* S. Chen, S. Ma, A. M.-C. So, and T. Zhang, *Proximal gradient method for nonsmooth
  optimization over the Stiefel manifold*, SIAM J. Optim. 30 (2020), 210--239.
* H. Karimi, J. Nutini, and M. Schmidt, *Linear convergence of gradient and proximal-gradient
  methods under the Polyak--Łojasiewicz condition*, ECML PKDD 2016, 795--811.
* N. Boumal, *An Introduction to Optimization on Smooth Manifolds*, Cambridge University Press,
  2023.
-/

public section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace

namespace PaperLib.Optimization.StiefelConsensus

open Matrix

/-! ### Private Frobenius helpers -/

section PrivateHelpers

private lemma real_frobenius_inner_eq_trace {d r : Type*} [Fintype d] [Fintype r]
    (A B : Matrix d r ℝ) : ⟪A, B⟫ = (Aᵀ * B).trace := by
  simpa [conjTranspose_eq_transpose_of_trivial] using
    frobenius_inner_eq_trace_conjTranspose_mul A B

private lemma real_frobenius_inner_smul_right {d r : Type*} [Fintype d] [Fintype r]
    (c : ℝ) (A B : Matrix d r ℝ) : ⟪A, c • B⟫ = c * ⟪A, B⟫ := by
  rw [real_frobenius_inner_eq_trace, real_frobenius_inner_eq_trace, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]

private lemma smul_add_smul_mem_stiefelTangentSubspace {d r : Type*} [Fintype d] [Fintype r]
    {X U V : Matrix d r ℝ} (a b : ℝ)
    (hU : U ∈ stiefelTangentSubspace X) (hV : V ∈ stiefelTangentSubspace X) :
    a • U + b • V ∈ stiefelTangentSubspace X := by
  rw [mem_stiefelTangentSubspace_iff] at hU hV ⊢
  calc (a • U + b • V)ᵀ * X + Xᵀ * (a • U + b • V)
      = a • (Uᵀ * X + Xᵀ * U) + b • (Vᵀ * X + Xᵀ * V) := by
        simp only [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
          Matrix.mul_smul, smul_add]; abel
    _ = 0 := by rw [hU, hV, smul_zero, smul_zero, add_zero]

private lemma frobenius_norm_sq_eq_sum_sq {d r : Type*} [Fintype d] [Fintype r]
    (A : Matrix d r ℝ) : ‖A‖ ^ 2 = ∑ a : d, ∑ b : r, (A a b) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

private lemma frobenius_norm_transpose_mul_self_le {d r : Type*} [Fintype d] [Fintype r]
    (A : Matrix d r ℝ) : ‖Aᵀ * A‖ ≤ ‖A‖ ^ 2 := by
  refine (sq_le_sq₀ (norm_nonneg _) (sq_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  have hrow (b₁ b₂ : r) : ((Aᵀ * A) b₁ b₂) ^ 2 ≤
      (∑ a : d, A a b₁ ^ 2) * (∑ a : d, A a b₂ ^ 2) := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset d) (fun a ↦ A a b₁) (fun a ↦ A a b₂)
  calc ∑ b₁ : r, ∑ b₂ : r, ((Aᵀ * A) b₁ b₂) ^ 2
      ≤ ∑ b₁ : r, ∑ b₂ : r, (∑ a : d, A a b₁ ^ 2) * (∑ a : d, A a b₂ ^ 2) :=
        Finset.sum_le_sum fun b₁ _ ↦ Finset.sum_le_sum fun b₂ _ ↦ hrow b₁ b₂
    _ = (∑ b : r, ∑ a : d, A a b ^ 2) ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    _ = (∑ a : d, ∑ b : r, A a b ^ 2) ^ 2 := by rw [Finset.sum_comm]

private lemma trace_gram_mul_gram_le {d r : Type*} [Fintype d] [Fintype r]
    (A B : Matrix d r ℝ) : ((Aᵀ * A) * (Bᵀ * B)).trace ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  have htr : ((Aᵀ * A) * (Bᵀ * B)).trace = ‖A * Bᵀ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, real_frobenius_inner_eq_trace, transpose_mul,
      transpose_transpose, Matrix.mul_assoc B Aᵀ, Matrix.trace_mul_comm B, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc]
  rw [htr, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  have hcs (a₁ a₂ : d) : ((A * Bᵀ) a₁ a₂) ^ 2 ≤
      (∑ b : r, A a₁ b ^ 2) * (∑ b : r, B a₂ b ^ 2) := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset r) (fun b ↦ A a₁ b) (fun b ↦ B a₂ b)
  calc ∑ a₁ : d, ∑ a₂ : d, ((A * Bᵀ) a₁ a₂) ^ 2
      ≤ ∑ a₁ : d, ∑ a₂ : d, (∑ b : r, A a₁ b ^ 2) * (∑ b : r, B a₂ b ^ 2) :=
        Finset.sum_le_sum fun a₁ _ ↦ Finset.sum_le_sum fun a₂ _ ↦ hcs a₁ a₂
    _ = (∑ a₁ : d, ∑ b : r, A a₁ b ^ 2) * (∑ a₂ : d, ∑ b : r, B a₂ b ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

private lemma sqrt_sum_norm_add_sq_le {ι d r : Type*} [Fintype ι] [Fintype d] [Fintype r]
    (A B : ι → Matrix d r ℝ) :
    Real.sqrt (∑ i, ‖A i + B i‖ ^ 2) ≤
      Real.sqrt (∑ i, ‖A i‖ ^ 2) + Real.sqrt (∑ i, ‖B i‖ ^ 2) := by
  have hA : 0 ≤ ∑ i, ‖A i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB : 0 ≤ ∑ i, ‖B i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hcs : ∑ i, ‖A i‖ * ‖B i‖ ≤
      Real.sqrt (∑ i, ‖A i‖ ^ 2) * Real.sqrt (∑ i, ‖B i‖ ^ 2) := by
    rw [← Real.sqrt_mul hA]
    exact Real.le_sqrt_of_sq_le <|
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖A i‖) (fun i ↦ ‖B i‖)
  have hstep : ∑ i, ‖A i + B i‖ ^ 2 ≤
      (∑ i, ‖A i‖ ^ 2) + 2 * (∑ i, ‖A i‖ * ‖B i‖) + (∑ i, ‖B i‖ ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have htri := norm_add_le (A i) (B i)
    nlinarith [norm_nonneg (A i), norm_nonneg (B i), norm_nonneg (A i + B i)]
  have hsq : (Real.sqrt (∑ i, ‖A i‖ ^ 2) + Real.sqrt (∑ i, ‖B i‖ ^ 2)) ^ 2 =
      (∑ i, ‖A i‖ ^ 2) + 2 * (Real.sqrt (∑ i, ‖A i‖ ^ 2) * Real.sqrt (∑ i, ‖B i‖ ^ 2)) +
        (∑ i, ‖B i‖ ^ 2) := by
    rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]; ring
  linarith

end PrivateHelpers

/-! ### 1. Restricted Secant Inequality (RSI) -/

section RestrictedSecantInequality

/-- Curvature factor `Φ(δ₂) = 2 - δ₂ ^ 2` in the Stiefel Restricted Secant Inequality. -/
def stiefelConsensusPhi (δ₂ : ℝ) : ℝ := 2 - δ₂ ^ 2

theorem stiefelConsensusPhi_def (δ₂ : ℝ) : stiefelConsensusPhi δ₂ = 2 - δ₂ ^ 2 := by rfl

@[simp]
theorem stiefelConsensusPhi_zero : stiefelConsensusPhi 0 = 2 := by
  simp [stiefelConsensusPhi_def]

theorem stiefelConsensusPhi_nonneg {δ₂ : ℝ} (hδ₂ : δ₂ ^ 2 ≤ 2) :
    0 ≤ stiefelConsensusPhi δ₂ := by
  rw [stiefelConsensusPhi_def]; linarith

theorem stiefelConsensusPhi_pos {δ₂ : ℝ} (hδ₂ : δ₂ ^ 2 < 2) :
    0 < stiefelConsensusPhi δ₂ := by
  rw [stiefelConsensusPhi_def]; linarith

/-- Local RSI strong-convexity modulus
`γ_t = (1 - 4 * r * δ₁ ^ 2) * (1 - δ₂ ^ 2 / 2) * consensusSpectralGap W t`. -/
noncomputable def stiefelConsensusGamma {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (t r : ℕ) (δ₁ δ₂ : ℝ) : ℝ :=
  (1 - 4 * (r : ℝ) * δ₁ ^ 2) * (1 - δ₂ ^ 2 / 2) * consensusSpectralGap W t

theorem stiefelConsensusGamma_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (t r : ℕ) (δ₁ δ₂ : ℝ) :
    stiefelConsensusGamma W t r δ₁ δ₂ =
      (1 - 4 * (r : ℝ) * δ₁ ^ 2) * (1 - δ₂ ^ 2 / 2) * consensusSpectralGap W t := by rfl

@[simp]
theorem stiefelConsensusGamma_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (t r : ℕ) :
    stiefelConsensusGamma W t r 0 0 = consensusSpectralGap W t := by
  simp [stiefelConsensusGamma_def]

private lemma consensusSpectralGap_nonneg_of_mem_doublyStochastic {ι : Type*} [Fintype ι]
    [DecidableEq ι] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    (hcard : 2 ≤ Fintype.card ι) (t : ℕ) : 0 ≤ consensusSpectralGap W t := by
  have hpow : mixingSigma2 W ^ t ≤ 1 :=
    pow_le_one₀ (mixingSigma2_nonneg W) (mixingSigma2_le_one_of_mem_doublyStochastic hW)
  linarith [one_sub_mixingSigma2_pow_le_consensusSpectralGap hW hcard t]

/-- Parameterized spectral-gap lower bound for `stiefelConsensusGamma`: whenever
`c ≤ (1 - 4 * r * δ₁ ^ 2) * (1 - δ₂ ^ 2 / 2)`, we have
`c * consensusSpectralGap W t ≤ stiefelConsensusGamma W t r δ₁ δ₂`. -/
theorem mul_consensusSpectralGap_le_stiefelConsensusGamma {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) (hcard : 2 ≤ Fintype.card ι)
    (t r : ℕ) (c : ℝ) {δ₁ δ₂ : ℝ} (hc : c ≤ (1 - 4 * (r : ℝ) * δ₁ ^ 2) * (1 - δ₂ ^ 2 / 2)) :
    c * consensusSpectralGap W t ≤ stiefelConsensusGamma W t r δ₁ δ₂ := by
  rw [stiefelConsensusGamma_def]
  exact mul_le_mul_of_nonneg_right hc
    (consensusSpectralGap_nonneg_of_mem_doublyStochastic hW hcard t)

/-- Parameterized lower bound for `stiefelConsensusGamma` in terms of `1 - mixingSigma2 W ^ t`:
whenever `0 ≤ c ≤ (1 - 4 * r * δ₁ ^ 2) * (1 - δ₂ ^ 2 / 2)`, we have
`c * (1 - mixingSigma2 W ^ t) ≤ stiefelConsensusGamma W t r δ₁ δ₂`. -/
theorem mul_one_sub_mixingSigma2_pow_le_stiefelConsensusGamma {ι : Type*} [Fintype ι]
    [DecidableEq ι] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    (hcard : 2 ≤ Fintype.card ι) (t r : ℕ) (c : ℝ) {δ₁ δ₂ : ℝ} (hc₀ : 0 ≤ c)
    (hc : c ≤ (1 - 4 * (r : ℝ) * δ₁ ^ 2) * (1 - δ₂ ^ 2 / 2)) :
    c * (1 - mixingSigma2 W ^ t) ≤ stiefelConsensusGamma W t r δ₁ δ₂ :=
  (mul_le_mul_of_nonneg_left
      (one_sub_mixingSigma2_pow_le_consensusSpectralGap hW hcard t) hc₀).trans
    (mul_consensusSpectralGap_le_stiefelConsensusGamma hW hcard t r c hc)

/-- Nonnegativity of `stiefelConsensusGamma` on the canonical domain `4 * r * δ₁ ^ 2 ≤ 1` and
`δ₂ ^ 2 ≤ 2`. -/
theorem stiefelConsensusGamma_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) (hcard : 2 ≤ Fintype.card ι)
    (t r : ℕ) {δ₁ δ₂ : ℝ} (hδ₁ : 4 * (r : ℝ) * δ₁ ^ 2 ≤ 1) (hδ₂ : δ₂ ^ 2 ≤ 2) :
    0 ≤ stiefelConsensusGamma W t r δ₁ δ₂ := by
  rw [stiefelConsensusGamma_def]
  exact mul_nonneg (mul_nonneg (by linarith) (by linarith))
    (consensusSpectralGap_nonneg_of_mem_doublyStochastic hW hcard t)

/-- Strict positivity of `stiefelConsensusGamma` for a connected mixing matrix and `1 ≤ t` on
the canonical open domain `4 * r * δ₁ ^ 2 < 1` and `δ₂ ^ 2 < 2`. -/
theorem stiefelConsensusGamma_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : IsConnectedMixingMatrix W) {t r : ℕ} (ht : 1 ≤ t)
    {δ₁ δ₂ : ℝ} (hδ₁ : 4 * (r : ℝ) * δ₁ ^ 2 < 1) (hδ₂ : δ₂ ^ 2 < 2) :
    0 < stiefelConsensusGamma W t r δ₁ δ₂ := by
  rw [stiefelConsensusGamma_def]
  exact mul_pos (mul_pos (by linarith) (by linarith)) (consensusSpectralGap_pos hW ht)

/-- Upper bound `stiefelConsensusGamma W t r δ₁ δ₂ ≤ consensusSpectralGap W t` on the canonical
domain `4 * r * δ₁ ^ 2 ≤ 1` and `δ₂ ^ 2 ≤ 2`. -/
theorem stiefelConsensusGamma_le_consensusSpectralGap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) (hcard : 2 ≤ Fintype.card ι)
    {t r : ℕ} {δ₁ δ₂ : ℝ} (hδ₁ : 4 * (r : ℝ) * δ₁ ^ 2 ≤ 1) (hδ₂ : δ₂ ^ 2 ≤ 2) :
    stiefelConsensusGamma W t r δ₁ δ₂ ≤ consensusSpectralGap W t := by
  have h1 : 1 - 4 * (r : ℝ) * δ₁ ^ 2 ≤ 1 := by nlinarith [sq_nonneg δ₁]
  have h2 : 1 - δ₂ ^ 2 / 2 ≤ 1 := by nlinarith [sq_nonneg δ₂]
  have h2_nn : 0 ≤ 1 - δ₂ ^ 2 / 2 := by linarith [hδ₂]
  have hprod : (1 - 4 * (r : ℝ) * δ₁ ^ 2) * (1 - δ₂ ^ 2 / 2) ≤ 1 := by
    nlinarith [sub_nonneg.mpr hδ₁, h2_nn]
  rw [stiefelConsensusGamma_def]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hprod
    (consensusSpectralGap_nonneg_of_mem_doublyStochastic hW hcard t)

/-- **Restricted Secant Inequality (general radius form)** for `δ₁ ^ 2 < 2` and `δ₂ ^ 2 ≤ 2`. -/
theorem stiefelConsensusRSI_of_sq_lt_two {ι d r : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype d] [Fintype r] [DecidableEq d] [DecidableEq r]
    {W : Matrix ι ι ℝ} (hW : IsConnectedMixingMatrix W) {t : ℕ} (ht : 1 ≤ t)
    {δ₁ δ₂ ν : ℝ} (hδ₁ : δ₁ ^ 2 < 2) (hδ₂ : δ₂ ^ 2 ≤ 2)
    {X : ι → Matrix d r ℝ} (hX : X ∈ stiefelConsensusRegion δ₁ δ₂) (hν : ν ∈ Set.Icc 0 1) :
    ν * (stiefelConsensusPhi δ₂ / (2 * consensusLipConst W t)) *
        (∑ i, ‖stiefelConsensusRiemannianGrad W t X i‖ ^ 2) +
      (1 - ν) * stiefelConsensusGamma W t (Fintype.card r) δ₁ δ₂ *
        (∑ i, ‖X i - stiefelPolarIAM X‖ ^ 2) ≤
      ∑ i, ⟪X i - stiefelPolarIAM X, stiefelConsensusRiemannianGrad W t X i⟫ := by
  have : Nonempty ι := hW.nonempty
  obtain ⟨hN1, hN2⟩ := mem_stiefelConsensusRegion_iff.mp hX
  have hX_mem : ∀ i, X i ∈ stiefelMatrixSet d r := hN1.1
  have hdist_lt2 : stiefelConsensusDistSq X < 2 := lt_of_le_of_lt hN1.2 hδ₁
  have hxBar_mem : stiefelPolarIAM X ∈ stiefelMatrixSet d r :=
    stiefelPolarIAM_mem_stiefelMatrixSet hX_mem hdist_lt2
  have hxBar_iam : stiefelPolarIAM X ∈ stiefelIAMSet X := by
    rw [stiefelIAMSet_eq_singleton_stiefelPolarIAM hX_mem hdist_lt2]; exact Set.mem_singleton _
  have hWt := pow_mem_doublyStochastic hW.mem_doublyStochastic t
  have hphi_pot : stiefelConsensusPhi δ₂ * stiefelConsensusPotential W t X ≤
      ∑ i, ⟪X i - stiefelPolarIAM X, stiefelConsensusRiemannianGrad W t X i⟫ := by
    rw [sum_inner_stiefelConsensusRiemannianGrad_eq hW.mem_doublyStochastic t hX_mem hxBar_mem,
      stiefelConsensusPhi_def, stiefelConsensusPotential_def]
    have htr_le : ∑ i, ∑ j, (W ^ t) i j *
        (((X i - stiefelPolarIAM X)ᵀ * (X i - stiefelPolarIAM X)) *
          ((X i - X j)ᵀ * (X i - X j))).trace ≤
        δ₂ ^ 2 * ∑ i, ∑ j, (W ^ t) i j * ‖X i - X j‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hXi_le : ‖X i - stiefelPolarIAM X‖ ^ 2 ≤ δ₂ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hN2.2 (stiefelPolarIAM X) hxBar_iam i) 2
      have h1 := trace_gram_mul_gram_le (X i - stiefelPolarIAM X) (X i - X j)
      have h2 := mul_le_mul_of_nonneg_right hXi_le (sq_nonneg ‖X i - X j‖)
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2)
        (nonneg_of_mem_doublyStochastic hWt (i := i) (j := j))
      linarith
    linarith
  have hL_pos : 0 < consensusLipConst W t := consensusLipConst_pos hW ht
  have hPhi_nn : 0 ≤ stiefelConsensusPhi δ₂ := stiefelConsensusPhi_nonneg hδ₂
  have hbound1 : (stiefelConsensusPhi δ₂ / (2 * consensusLipConst W t)) *
      (∑ i, ‖stiefelConsensusRiemannianGrad W t X i‖ ^ 2) ≤
      stiefelConsensusPhi δ₂ * stiefelConsensusPotential W t X := by
    have hgrad := sum_norm_sq_stiefelConsensusRiemannianGrad_le_two_mul_potential
      hW.isSymm hW.mem_doublyStochastic t hX_mem
    have hmul := mul_le_mul_of_nonneg_left hgrad
      (div_nonneg hPhi_nn (mul_nonneg zero_le_two hL_pos.le))
    have heq : (stiefelConsensusPhi δ₂ / (2 * consensusLipConst W t)) *
        (2 * consensusLipConst W t * stiefelConsensusPotential W t X) =
        stiefelConsensusPhi δ₂ * stiefelConsensusPotential W t X := by
      field_simp [hL_pos.ne']
    linarith
  have hbound2 : stiefelConsensusGamma W t (Fintype.card r) δ₁ δ₂ *
      (∑ i, ‖X i - stiefelPolarIAM X‖ ^ 2) ≤
      stiefelConsensusPhi δ₂ * stiefelConsensusPotential W t X := by
    by_cases hr0 : Fintype.card r = 0
    · have : IsEmpty r := Fintype.card_eq_zero_iff.mp hr0
      have hsum0 : ∑ i, ‖X i - stiefelPolarIAM X‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hzero : X i - stiefelPolarIAM X = 0 := by ext a b; exact isEmptyElim b
        simp [hzero]
      rw [hsum0, mul_zero]
      exact mul_nonneg hPhi_nn (stiefelConsensusPotential_nonneg hW.mem_doublyStochastic t X)
    · have hr1 : (1 : ℝ) ≤ (Fintype.card r : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr0
      have hvar_sharp := mul_sum_norm_sub_sq_le_sum_norm_sub_stiefelTupleMean_sq hN1 hxBar_iam
      have hcoef_le : 1 - 4 * (Fintype.card r : ℝ) * δ₁ ^ 2 ≤ 1 - δ₁ ^ 2 / 4 := by
        nlinarith [sq_nonneg δ₁]
      have hsum_nn : 0 ≤ ∑ i, ‖X i - stiefelPolarIAM X‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hvar : (1 - 4 * (Fintype.card r : ℝ) * δ₁ ^ 2) *
            ∑ i, ‖X i - stiefelPolarIAM X‖ ^ 2 ≤
          ∑ i, ‖X i - stiefelTupleMean X‖ ^ 2 :=
        (mul_le_mul_of_nonneg_right hcoef_le hsum_nn).trans hvar_sharp
      have hpoinc := consensusSpectralGap_mul_sum_sub_mean_sq_le_two_mul_potential
        hW.mem_doublyStochastic t X
      have h1 := mul_le_mul_of_nonneg_left hvar (consensusSpectralGap_pos hW ht).le
      have h2 := mul_le_mul_of_nonneg_left (h1.trans hpoinc) (show 0 ≤ 1 - δ₂ ^ 2 / 2 by linarith)
      rw [stiefelConsensusGamma_def, stiefelConsensusPhi_def]
      calc ((1 - 4 * (Fintype.card r : ℝ) * δ₁ ^ 2) * (1 - δ₂ ^ 2 / 2) *
              consensusSpectralGap W t) * (∑ i, ‖X i - stiefelPolarIAM X‖ ^ 2)
          = (1 - δ₂ ^ 2 / 2) * (consensusSpectralGap W t *
              ((1 - 4 * (Fintype.card r : ℝ) * δ₁ ^ 2) *
                ∑ i, ‖X i - stiefelPolarIAM X‖ ^ 2)) := by ring
        _ ≤ (1 - δ₂ ^ 2 / 2) * (2 * stiefelConsensusPotential W t X) := h2
        _ = (2 - δ₂ ^ 2) * stiefelConsensusPotential W t X := by ring
  have hcomb : ν * ((stiefelConsensusPhi δ₂ / (2 * consensusLipConst W t)) *
        ∑ i, ‖stiefelConsensusRiemannianGrad W t X i‖ ^ 2) +
      (1 - ν) * (stiefelConsensusGamma W t (Fintype.card r) δ₁ δ₂ *
        ∑ i, ‖X i - stiefelPolarIAM X‖ ^ 2) ≤
      stiefelConsensusPhi δ₂ * stiefelConsensusPotential W t X := by
    have h1 := mul_le_mul_of_nonneg_left hbound1 hν.1
    have h2 := mul_le_mul_of_nonneg_left hbound2 (sub_nonneg.mpr hν.2)
    linarith
  linarith

/-- **Restricted Secant Inequality (RSI)** on `stiefelConsensusRegion δ₁ δ₂` over the canonical
domain `4 * (Fintype.card r : ℝ) * δ₁ ^ 2 ≤ 1` and `δ₂ ^ 2 ≤ 2`. -/
theorem stiefelConsensusRSI {ι d r : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype d] [Fintype r] [DecidableEq d] [DecidableEq r]
    {W : Matrix ι ι ℝ} (hW : IsConnectedMixingMatrix W) {t : ℕ} (ht : 1 ≤ t)
    {δ₁ δ₂ ν : ℝ} (hδ₁ : 4 * (Fintype.card r : ℝ) * δ₁ ^ 2 ≤ 1) (hδ₂ : δ₂ ^ 2 ≤ 2)
    {X : ι → Matrix d r ℝ} (hX : X ∈ stiefelConsensusRegion δ₁ δ₂) (hν : ν ∈ Set.Icc 0 1) :
    ν * (stiefelConsensusPhi δ₂ / (2 * consensusLipConst W t)) *
        (∑ i, ‖stiefelConsensusRiemannianGrad W t X i‖ ^ 2) +
      (1 - ν) * stiefelConsensusGamma W t (Fintype.card r) δ₁ δ₂ *
        (∑ i, ‖X i - stiefelPolarIAM X‖ ^ 2) ≤
      ∑ i, ⟪X i - stiefelPolarIAM X, stiefelConsensusRiemannianGrad W t X i⟫ := by
  by_cases hr0 : Fintype.card r = 0
  · have : IsEmpty r := Fintype.card_eq_zero_iff.mp hr0
    have hsub : ∀ A : Matrix d r ℝ, A = 0 := fun A ↦ by ext a b; exact isEmptyElim b
    simp [hsub]
  · have hr1 : (1 : ℝ) ≤ (Fintype.card r : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr0
    have hδ₁_lt2 : δ₁ ^ 2 < 2 := by nlinarith [sq_nonneg δ₁]
    exact stiefelConsensusRSI_of_sq_lt_two hW ht hδ₁_lt2 hδ₂ hX hν

end RestrictedSecantInequality

/-! ### 2. Local Q-linear contraction, region invariance, and multi-step bounds -/

section LinearContractionAndInvariance

section RateProperties

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Local Q-linear consensus contraction factor
`ρ_t = Real.sqrt (1 - 2 * (1 - ν) * α * stiefelConsensusGamma W t r δ₁ δ₂)`. -/
noncomputable def stiefelConsensusRate (W : Matrix ι ι ℝ) (t r : ℕ) (δ₁ δ₂ ν α : ℝ) : ℝ :=
  Real.sqrt (1 - 2 * (1 - ν) * α * stiefelConsensusGamma W t r δ₁ δ₂)

theorem stiefelConsensusRate_def (W : Matrix ι ι ℝ) (t r : ℕ) (δ₁ δ₂ ν α : ℝ) :
    stiefelConsensusRate W t r δ₁ δ₂ ν α =
      Real.sqrt (1 - 2 * (1 - ν) * α * stiefelConsensusGamma W t r δ₁ δ₂) := by rfl

@[simp]
theorem stiefelConsensusRate_zero_alpha (W : Matrix ι ι ℝ) (t r : ℕ) (δ₁ δ₂ ν : ℝ) :
    stiefelConsensusRate W t r δ₁ δ₂ ν 0 = 1 := by
  simp [stiefelConsensusRate_def]

@[simp]
theorem stiefelConsensusRate_one_nu (W : Matrix ι ι ℝ) (t r : ℕ) (δ₁ δ₂ α : ℝ) :
    stiefelConsensusRate W t r δ₁ δ₂ 1 α = 1 := by
  simp [stiefelConsensusRate_def]

theorem stiefelConsensusRate_nonneg (W : Matrix ι ι ℝ) (t r : ℕ) (δ₁ δ₂ ν α : ℝ) :
    0 ≤ stiefelConsensusRate W t r δ₁ δ₂ ν α := Real.sqrt_nonneg _

/-- Explicit formula for `stiefelConsensusRate` at `ν = 1 / 2`: `√(1 - α * γ_t)`. -/
theorem stiefelConsensusRate_half (W : Matrix ι ι ℝ) (t r : ℕ) (δ₁ δ₂ α : ℝ) :
    stiefelConsensusRate W t r δ₁ δ₂ (1 / 2) α =
      Real.sqrt (1 - α * stiefelConsensusGamma W t r δ₁ δ₂) := by
  rw [stiefelConsensusRate_def]; congr 1; ring

private lemma two_mul_one_sub_mul_alpha_gamma_le_sq {W : Matrix ι ι ℝ}
    (hW : IsConnectedMixingMatrix W) {t r : ℕ} (ht : 1 ≤ t) {δ₁ δ₂ ν α : ℝ}
    (hδ₁ : 4 * (r : ℝ) * δ₁ ^ 2 ≤ 1) (hδ₂ : δ₂ ^ 2 ≤ 2) (hν : ν ∈ Set.Icc 0 1)
    (hα₁ : α ≤ ν * stiefelConsensusPhi δ₂ / consensusLipConst W t) :
    2 * (1 - ν) * α * stiefelConsensusGamma W t r δ₁ δ₂ ≤ (1 - δ₂ ^ 2 / 2) ^ 2 := by
  have hcard := two_le_card_of_isConnectedMixingMatrix hW
  have hγ_nn := stiefelConsensusGamma_nonneg hW.mem_doublyStochastic hcard t r hδ₁ hδ₂
  have hL_pos := consensusLipConst_pos hW ht
  have hμ_le_L := consensusSpectralGap_le_consensusLipConst W hcard t
  have hμ_pos := consensusSpectralGap_pos hW ht
  have hstep1 : 2 * (1 - ν) * α * stiefelConsensusGamma W t r δ₁ δ₂ ≤
      (2 * ν * (1 - ν)) * (2 * (1 - δ₂ ^ 2 / 2) ^ 2) *
        ((1 - 4 * (r : ℝ) * δ₁ ^ 2) * (consensusSpectralGap W t / consensusLipConst W t)) := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hα₁ (show 0 ≤ 2 * (1 - ν) by linarith [hν.2])) hγ_nn
    have hrew : 2 * (1 - ν) * (ν * stiefelConsensusPhi δ₂ / consensusLipConst W t) *
        stiefelConsensusGamma W t r δ₁ δ₂ =
        (2 * ν * (1 - ν)) * (2 * (1 - δ₂ ^ 2 / 2) ^ 2) *
          ((1 - 4 * (r : ℝ) * δ₁ ^ 2) * (consensusSpectralGap W t / consensusLipConst W t)) := by
      rw [stiefelConsensusGamma_def, stiefelConsensusPhi_def]; ring
    linarith
  have hν_prod : 2 * ν * (1 - ν) ≤ 1 / 2 := by nlinarith [sq_nonneg (1 - 2 * ν)]
  have h4r_le : 1 - 4 * (r : ℝ) * δ₁ ^ 2 ≤ 1 := by nlinarith [sq_nonneg δ₁]
  have hratio : consensusSpectralGap W t / consensusLipConst W t ≤ 1 :=
    (div_le_one hL_pos).mpr hμ_le_L
  have hratio_nn : 0 ≤ consensusSpectralGap W t / consensusLipConst W t :=
    div_nonneg hμ_pos.le hL_pos.le
  set B := (1 - 4 * (r : ℝ) * δ₁ ^ 2) * (consensusSpectralGap W t / consensusLipConst W t)
  have hB_nn : 0 ≤ B := mul_nonneg (by linarith) hratio_nn
  have hB_le1 : B ≤ 1 := by simp only [B]; nlinarith
  have hA_le : (2 * ν * (1 - ν)) * (2 * (1 - δ₂ ^ 2 / 2) ^ 2) ≤ (1 - δ₂ ^ 2 / 2) ^ 2 := by
    nlinarith [sq_nonneg (1 - δ₂ ^ 2 / 2)]
  nlinarith [sq_nonneg (1 - δ₂ ^ 2 / 2)]

/-- Squared contraction factor equals `1 - 2 * (1 - ν) * α * stiefelConsensusGamma W t r δ₁ δ₂`
across the canonical domain `4 * r * δ₁ ^ 2 ≤ 1`, `δ₂ ^ 2 ≤ 2`, `ν ∈ Set.Icc 0 1`, and
`α ≤ ν * Φ(δ₂) / L_t`. -/
theorem stiefelConsensusRate_sq {W : Matrix ι ι ℝ} (hW : IsConnectedMixingMatrix W) {t r : ℕ}
    (ht : 1 ≤ t) {δ₁ δ₂ ν α : ℝ} (hδ₁ : 4 * (r : ℝ) * δ₁ ^ 2 ≤ 1) (hδ₂ : δ₂ ^ 2 ≤ 2)
    (hν : ν ∈ Set.Icc 0 1) (hα₁ : α ≤ ν * stiefelConsensusPhi δ₂ / consensusLipConst W t) :
    stiefelConsensusRate W t r δ₁ δ₂ ν α ^ 2 =
      1 - 2 * (1 - ν) * α * stiefelConsensusGamma W t r δ₁ δ₂ := by
  have hsq := two_mul_one_sub_mul_alpha_gamma_le_sq hW ht hδ₁ hδ₂ hν hα₁
  rw [stiefelConsensusRate_def, Real.sq_sqrt]
  nlinarith [sq_nonneg δ₂]

/-- Upper bound `stiefelConsensusRate W t r δ₁ δ₂ ν α ≤ 1` for `0 ≤ α` on `4 * r * δ₁ ^ 2 ≤ 1`,
`δ₂ ^ 2 ≤ 2`. -/
theorem stiefelConsensusRate_le_one {W : Matrix ι ι ℝ} (hW : IsConnectedMixingMatrix W) {t r : ℕ}
    {δ₁ δ₂ ν α : ℝ} (hδ₁ : 4 * (r : ℝ) * δ₁ ^ 2 ≤ 1) (hδ₂ : δ₂ ^ 2 ≤ 2)
    (hν : ν ∈ Set.Icc 0 1) (hα₀ : 0 ≤ α) :
    stiefelConsensusRate W t r δ₁ δ₂ ν α ≤ 1 := by
  have hγ_nn := stiefelConsensusGamma_nonneg hW.mem_doublyStochastic
    (two_le_card_of_isConnectedMixingMatrix hW) t r hδ₁ hδ₂
  have hprod_nn : 0 ≤ 2 * (1 - ν) * α * stiefelConsensusGamma W t r δ₁ δ₂ := by
    have : 0 ≤ 1 - ν := sub_nonneg.mpr hν.2
    positivity
  rw [stiefelConsensusRate_def]
  exact Real.sqrt_le_one.mpr (by linarith)

/-- For `4 * r * δ₁ ^ 2 < 1`, `δ₂ ^ 2 < 2`, `ν ∈ (0, 1)`, and `0 < α ≤ ν * Φ / L_t`,
`stiefelConsensusRate` lies in `[0, 1)`. -/
theorem stiefelConsensusRate_mem_Ico {W : Matrix ι ι ℝ} (hW : IsConnectedMixingMatrix W) {t r : ℕ}
    (ht : 1 ≤ t) {δ₁ δ₂ ν α : ℝ} (hδ₁ : 4 * (r : ℝ) * δ₁ ^ 2 < 1) (hδ₂ : δ₂ ^ 2 < 2)
    (hν : ν ∈ Set.Ioo 0 1) (hα₀ : 0 < α)
    (hα₁ : α ≤ ν * stiefelConsensusPhi δ₂ / consensusLipConst W t) :
    stiefelConsensusRate W t r δ₁ δ₂ ν α ∈ Set.Ico 0 1 := by
  have hsq := stiefelConsensusRate_sq hW ht hδ₁.le hδ₂.le (Set.Ioo_subset_Icc_self hν) hα₁
  have hγ_pos := stiefelConsensusGamma_pos hW ht hδ₁ hδ₂
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  have hpos : 0 < 2 * (1 - ν) * α * stiefelConsensusGamma W t r δ₁ δ₂ := by
    have : 0 < 1 - ν := sub_pos.mpr hν.2
    positivity
  have hlt : stiefelConsensusRate W t r δ₁ δ₂ ν α ^ 2 < 1 ^ 2 := by linarith
  nlinarith [stiefelConsensusRate_nonneg W t r δ₁ δ₂ ν α]

/-- For `4 * r * δ₁ ^ 2 < 1`, `δ₂ ≠ 0`, `δ₂ ^ 2 < 2`, `ν ∈ (0, 1)`, and `0 < α ≤ ν * Φ / L_t`,
`stiefelConsensusRate` lies strictly in `(0, 1)`. -/
theorem stiefelConsensusRate_mem_Ioo {W : Matrix ι ι ℝ} (hW : IsConnectedMixingMatrix W) {t r : ℕ}
    (ht : 1 ≤ t) {δ₁ δ₂ ν α : ℝ} (hδ₁ : 4 * (r : ℝ) * δ₁ ^ 2 < 1) (hδ₂_ne : δ₂ ≠ 0)
    (hδ₂ : δ₂ ^ 2 < 2) (hν : ν ∈ Set.Ioo 0 1) (hα₀ : 0 < α)
    (hα₁ : α ≤ ν * stiefelConsensusPhi δ₂ / consensusLipConst W t) :
    stiefelConsensusRate W t r δ₁ δ₂ ν α ∈ Set.Ioo 0 1 := by
  have hIco := stiefelConsensusRate_mem_Ico hW ht hδ₁ hδ₂ hν hα₀ hα₁
  refine ⟨?_, hIco.2⟩
  rw [stiefelConsensusRate_def, Real.sqrt_pos]
  have hsq := two_mul_one_sub_mul_alpha_gamma_le_sq hW ht hδ₁.le hδ₂.le
    (Set.Ioo_subset_Icc_self hν) hα₁
  have hδ₂_sq_pos : 0 < δ₂ ^ 2 := sq_pos_of_ne_zero hδ₂_ne
  nlinarith

/-- Exact algebraic identity for the contraction margin `1 - ρ_t`:
`1 - stiefelConsensusRate W t r δ₁ δ₂ ν α =`
`(2 * (1 - ν) * α * stiefelConsensusGamma W t r δ₁ δ₂) /`
`(1 + stiefelConsensusRate W t r δ₁ δ₂ ν α)`. -/
theorem one_sub_stiefelConsensusRate_eq_div {W : Matrix ι ι ℝ} (hW : IsConnectedMixingMatrix W)
    {t r : ℕ} (ht : 1 ≤ t) {δ₁ δ₂ ν α : ℝ} (hδ₁ : 4 * (r : ℝ) * δ₁ ^ 2 ≤ 1)
    (hδ₂ : δ₂ ^ 2 ≤ 2) (hν : ν ∈ Set.Icc 0 1)
    (hα₁ : α ≤ ν * stiefelConsensusPhi δ₂ / consensusLipConst W t) :
    1 - stiefelConsensusRate W t r δ₁ δ₂ ν α =
      (2 * (1 - ν) * α * stiefelConsensusGamma W t r δ₁ δ₂) /
        (1 + stiefelConsensusRate W t r δ₁ δ₂ ν α) := by
  have hsq := stiefelConsensusRate_sq hW ht hδ₁ hδ₂ hν hα₁
  have hρ_nn := stiefelConsensusRate_nonneg W t r δ₁ δ₂ ν α
  have hden_pos : 0 < 1 + stiefelConsensusRate W t r δ₁ δ₂ ν α := by linarith
  refine eq_div_of_mul_eq hden_pos.ne' ?_
  linarith [show (1 - stiefelConsensusRate W t r δ₁ δ₂ ν α) *
      (1 + stiefelConsensusRate W t r δ₁ δ₂ ν α) =
      1 - stiefelConsensusRate W t r δ₁ δ₂ ν α ^ 2 by ring]

/-- Parameterized algebraic lower bound on the contraction margin `1 - ρ_t` in terms of
`stiefelConsensusGamma`:
`(1 - ν) * α * stiefelConsensusGamma W t r δ₁ δ₂ ≤ 1 - stiefelConsensusRate W t r δ₁ δ₂ ν α`. -/
theorem mul_stiefelConsensusGamma_le_one_sub_stiefelConsensusRate {W : Matrix ι ι ℝ}
    (hW : IsConnectedMixingMatrix W) {t r : ℕ} (ht : 1 ≤ t) {δ₁ δ₂ ν α : ℝ}
    (hδ₁ : 4 * (r : ℝ) * δ₁ ^ 2 ≤ 1) (hδ₂ : δ₂ ^ 2 ≤ 2) (hν : ν ∈ Set.Icc 0 1)
    (hα₁ : α ≤ ν * stiefelConsensusPhi δ₂ / consensusLipConst W t) :
    (1 - ν) * α * stiefelConsensusGamma W t r δ₁ δ₂ ≤
      1 - stiefelConsensusRate W t r δ₁ δ₂ ν α := by
  have hsq := stiefelConsensusRate_sq hW ht hδ₁ hδ₂ hν hα₁
  have hle := two_mul_one_sub_mul_alpha_gamma_le_sq hW ht hδ₁ hδ₂ hν hα₁
  have hρ_nn := stiefelConsensusRate_nonneg W t r δ₁ δ₂ ν α
  have h2y_le1 : 2 * (1 - ν) * α * stiefelConsensusGamma W t r δ₁ δ₂ ≤ 1 := by
    nlinarith [sq_nonneg δ₂]
  have hρ_le : stiefelConsensusRate W t r δ₁ δ₂ ν α ^ 2 ≤
      (1 - (1 - ν) * α * stiefelConsensusGamma W t r δ₁ δ₂) ^ 2 := by
    nlinarith [sq_nonneg ((1 - ν) * α * stiefelConsensusGamma W t r δ₁ δ₂)]
  nlinarith

/-- Parameterized algebraic lower bound on the contraction margin at `ν = 1 / 2`:
`(1 / 2) * α * stiefelConsensusGamma W t r δ₁ δ₂ ≤ 1 - stiefelConsensusRate W t r δ₁ δ₂ (1 / 2) α`.
-/
theorem half_mul_stiefelConsensusGamma_le_one_sub_stiefelConsensusRate_half {W : Matrix ι ι ℝ}
    (hW : IsConnectedMixingMatrix W) {t r : ℕ} (ht : 1 ≤ t) {δ₁ δ₂ α : ℝ}
    (hδ₁ : 4 * (r : ℝ) * δ₁ ^ 2 ≤ 1) (hδ₂ : δ₂ ^ 2 ≤ 2)
    (hα₁ : α ≤ (1 / 2) * stiefelConsensusPhi δ₂ / consensusLipConst W t) :
    (1 / 2 : ℝ) * α * stiefelConsensusGamma W t r δ₁ δ₂ ≤
      1 - stiefelConsensusRate W t r δ₁ δ₂ (1 / 2) α := by
  have h := mul_stiefelConsensusGamma_le_one_sub_stiefelConsensusRate hW ht hδ₁ hδ₂
    ⟨by norm_num, by norm_num⟩ hα₁
  linarith

end RateProperties

section ContractionAndInvariance

variable {ι d r : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [Fintype r]
  [DecidableEq d] [DecidableEq r]

/-- **One-step Euclidean tangent gradient contraction** from RSI over the canonical domain
`4 * (Fintype.card r : ℝ) * δ₁ ^ 2 ≤ 1` and `δ₂ ^ 2 ≤ 2`:
`Real.sqrt (∑ i, ‖X i - α • stiefelConsensusRiemannianGrad W t X i - stiefelPolarIAM X‖ ^ 2) ≤`
`stiefelConsensusRate W t (Fintype.card r) δ₁ δ₂ ν α *`
`Real.sqrt (∑ i, ‖X i - stiefelPolarIAM X‖ ^ 2)`. -/
theorem sqrt_sum_sq_sub_alpha_grad_le {W : Matrix ι ι ℝ} (hW : IsConnectedMixingMatrix W)
    {t : ℕ} (ht : 1 ≤ t) {δ₁ δ₂ ν α : ℝ} (hδ₁ : 4 * (Fintype.card r : ℝ) * δ₁ ^ 2 ≤ 1)
    (hδ₂ : δ₂ ^ 2 ≤ 2) (hν : ν ∈ Set.Icc 0 1) (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ ν * stiefelConsensusPhi δ₂ / consensusLipConst W t)
    {X : ι → Matrix d r ℝ} (hX : X ∈ stiefelConsensusRegion δ₁ δ₂) :
    Real.sqrt (∑ i, ‖X i - α • stiefelConsensusRiemannianGrad W t X i - stiefelPolarIAM X‖ ^ 2) ≤
      stiefelConsensusRate W t (Fintype.card r) δ₁ δ₂ ν α *
        Real.sqrt (∑ i, ‖X i - stiefelPolarIAM X‖ ^ 2) := by
  by_cases hr0 : Fintype.card r = 0
  · have : IsEmpty r := Fintype.card_eq_zero_iff.mp hr0
    have hsub : ∀ A : Matrix d r ℝ, A = 0 := fun A ↦ by ext a b; exact isEmptyElim b
    simp only [hsub, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, Real.sqrt_zero,
      mul_zero, le_refl]
  · set xBar := stiefelPolarIAM X
    set g := stiefelConsensusRiemannianGrad W t X
    have hrsi := stiefelConsensusRSI hW ht hδ₁ hδ₂ hX hν
    have hexp : ∑ i, ‖X i - α • g i - xBar‖ ^ 2 =
        (∑ i, ‖X i - xBar‖ ^ 2) - 2 * α * (∑ i, ⟪X i - xBar, g i⟫) +
          α ^ 2 * (∑ i, ‖g i‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrew : X i - α • g i - xBar = (X i - xBar) - α • g i := by abel
      rw [hrew, norm_sub_sq_real, real_frobenius_inner_smul_right, norm_smul,
        Real.norm_of_nonneg hα₀, mul_pow]; ring
    have hL_pos := consensusLipConst_pos hW ht
    have hcoef : 2 * α * (ν * (stiefelConsensusPhi δ₂ / (2 * consensusLipConst W t))) =
        α * (ν * stiefelConsensusPhi δ₂ / consensusLipConst W t) := by
      field_simp [hL_pos.ne']
    have hsum_g_nn : 0 ≤ ∑ i, ‖g i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hgrad_neg : α * (α - ν * stiefelConsensusPhi δ₂ / consensusLipConst W t) *
        (∑ i, ‖g i‖ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hα₀ (by linarith)) hsum_g_nn
    have hsq_le : ∑ i, ‖X i - α • g i - xBar‖ ^ 2 ≤
        (1 - 2 * (1 - ν) * α * stiefelConsensusGamma W t (Fintype.card r) δ₁ δ₂) *
          (∑ i, ‖X i - xBar‖ ^ 2) := by
      have h2α := mul_le_mul_of_nonneg_left hrsi (by linarith : 0 ≤ 2 * α)
      nlinarith [hexp, hcoef, hgrad_neg]
    have hfac_nn :
        0 ≤ 1 - 2 * (1 - ν) * α * stiefelConsensusGamma W t (Fintype.card r) δ₁ δ₂ := by
      have hsq := two_mul_one_sub_mul_alpha_gamma_le_sq hW ht hδ₁ hδ₂ hν hα₁
      nlinarith [sq_nonneg δ₂]
    calc Real.sqrt (∑ i, ‖X i - α • g i - xBar‖ ^ 2)
        ≤ Real.sqrt ((1 - 2 * (1 - ν) * α * stiefelConsensusGamma W t (Fintype.card r) δ₁ δ₂) *
            ∑ i, ‖X i - xBar‖ ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = stiefelConsensusRate W t (Fintype.card r) δ₁ δ₂ ν α *
            Real.sqrt (∑ i, ‖X i - xBar‖ ^ 2) := by
          rw [Real.sqrt_mul hfac_nn, stiefelConsensusRate_def]

/-- **One-step perturbed DRCS contraction** toward any IAM `xBarNext ∈ stiefelIAMSet Xnext`. -/
theorem sqrt_sum_sq_perturbedDRCS_le_of_mem_stiefelIAMSet {W : Matrix ι ι ℝ}
    (hW : IsConnectedMixingMatrix W) {t : ℕ} (ht : 1 ≤ t) {δ₁ δ₂ ν α : ℝ} (β : ℝ)
    (hδ₁ : 4 * (Fintype.card r : ℝ) * δ₁ ^ 2 ≤ 1) (hδ₂ : δ₂ ^ 2 ≤ 2)
    (hν : ν ∈ Set.Icc 0 1) (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ ν * stiefelConsensusPhi δ₂ / consensusLipConst W t)
    {X u : ι → Matrix d r ℝ} (hX : X ∈ stiefelConsensusRegion δ₁ δ₂)
    (hu : ∀ i, u i ∈ stiefelTangentSubspace (X i)) {xBarNext : Matrix d r ℝ}
    (hxBarNext : xBarNext ∈ stiefelIAMSet (stiefelPerturbedDRCSStep W t α β X u)) :
    Real.sqrt (∑ i, ‖stiefelPerturbedDRCSStep W t α β X u i - xBarNext‖ ^ 2) ≤
      stiefelConsensusRate W t (Fintype.card r) δ₁ δ₂ ν α *
        Real.sqrt (∑ i, ‖X i - stiefelPolarIAM X‖ ^ 2) +
        |β| * Real.sqrt (∑ i, ‖u i‖ ^ 2) := by
  by_cases hr0 : Fintype.card r = 0
  · have : IsEmpty r := Fintype.card_eq_zero_iff.mp hr0
    have hsub : ∀ A : Matrix d r ℝ, A = 0 := fun A ↦ by ext a b; exact isEmptyElim b
    simp only [hsub, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, Real.sqrt_zero,
      mul_zero, add_zero, le_refl]
  · have : Nonempty ι := hW.nonempty
    have hr1 : (1 : ℝ) ≤ (Fintype.card r : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr0
    have hδ₁_lt2 : δ₁ ^ 2 < 2 := by nlinarith [sq_nonneg δ₁]
    set Xnext := stiefelPerturbedDRCSStep W t α β X u
    set xBar := stiefelPolarIAM X
    set g := stiefelConsensusRiemannianGrad W t X
    have hdist_lt2 : stiefelConsensusDistSq X < 2 := lt_of_le_of_lt hX.1.2 hδ₁_lt2
    have hxBar_mem : xBar ∈ stiefelMatrixSet d r :=
      stiefelPolarIAM_mem_stiefelMatrixSet hX.1.1 hdist_lt2
    have h1 : ∑ i, ‖Xnext i - xBarNext‖ ^ 2 ≤ ∑ i, ‖Xnext i - xBar‖ ^ 2 :=
      sum_norm_sub_sq_le_of_mem_stiefelIAMSet hxBarNext hxBar_mem
    have h2 : ∑ i, ‖Xnext i - xBar‖ ^ 2 ≤ ∑ i, ‖(X i - α • g i - xBar) + β • u i‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hD : -α • g i + β • u i ∈ stiefelTangentSubspace (X i) :=
        smul_add_smul_mem_stiefelTangentSubspace (-α) β
          (stiefelConsensusRiemannianGrad_mem_stiefelTangentSubspace W t (hX.1.1 i)) (hu i)
      have hpol := norm_stiefelPolarFactor_add_sub_stiefel_le (hX.1.1 i) hxBar_mem hD
      have hrew : X i + (-α • g i + β • u i) - xBar = (X i - α • g i - xBar) + β • u i := by
        rw [neg_smul]; abel
      rw [hrew] at hpol
      rw [show Xnext i = stiefelPolarFactor (X i + (-α • g i + β • u i)) from
        stiefelPerturbedDRCSStep_def W t α β X u i]
      exact pow_le_pow_left₀ (norm_nonneg _) hpol 2
    have h3 : Real.sqrt (∑ i, ‖(X i - α • g i - xBar) + β • u i‖ ^ 2) ≤
        Real.sqrt (∑ i, ‖X i - α • g i - xBar‖ ^ 2) + Real.sqrt (∑ i, ‖β • u i‖ ^ 2) :=
      sqrt_sum_norm_add_sq_le _ _
    have h4 : Real.sqrt (∑ i, ‖β • u i‖ ^ 2) = |β| * Real.sqrt (∑ i, ‖u i‖ ^ 2) := by
      have hrew : ∑ i, ‖β • u i‖ ^ 2 = |β| ^ 2 * ∑ i, ‖u i‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs, mul_pow]
      rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg β)]
    have h5 := sqrt_sum_sq_sub_alpha_grad_le hW ht hδ₁ hδ₂ hν hα₀ hα₁ hX
    calc Real.sqrt (∑ i, ‖Xnext i - xBarNext‖ ^ 2)
        ≤ Real.sqrt (∑ i, ‖(X i - α • g i - xBar) + β • u i‖ ^ 2) :=
          Real.sqrt_le_sqrt (h1.trans h2)
      _ ≤ Real.sqrt (∑ i, ‖X i - α • g i - xBar‖ ^ 2) + |β| * Real.sqrt (∑ i, ‖u i‖ ^ 2) := by
          linarith [h3, h4]
      _ ≤ stiefelConsensusRate W t (Fintype.card r) δ₁ δ₂ ν α *
            Real.sqrt (∑ i, ‖X i - xBar‖ ^ 2) + |β| * Real.sqrt (∑ i, ‖u i‖ ^ 2) := by
          linarith

/-- **One-step perturbed DRCS consensus contraction**:
`Real.sqrt (∑ i, ‖Xnext i - stiefelPolarIAM Xnext‖ ^ 2) ≤`
`stiefelConsensusRate W t (Fintype.card r) δ₁ δ₂ ν α *`
`Real.sqrt (∑ i, ‖X i - stiefelPolarIAM X‖ ^ 2) + |β| * Real.sqrt (∑ i, ‖u i‖ ^ 2)`. -/
theorem sqrt_sum_sq_perturbedDRCS_le {W : Matrix ι ι ℝ} (hW : IsConnectedMixingMatrix W)
    {t : ℕ} (ht : 1 ≤ t) {δ₁ δ₂ ν α : ℝ} (β : ℝ)
    (hδ₁ : 4 * (Fintype.card r : ℝ) * δ₁ ^ 2 ≤ 1) (hδ₂ : δ₂ ^ 2 ≤ 2)
    (hν : ν ∈ Set.Icc 0 1) (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ ν * stiefelConsensusPhi δ₂ / consensusLipConst W t)
    {X u : ι → Matrix d r ℝ} (hX : X ∈ stiefelConsensusRegion δ₁ δ₂)
    (hu : ∀ i, u i ∈ stiefelTangentSubspace (X i)) :
    Real.sqrt (∑ i, ‖stiefelPerturbedDRCSStep W t α β X u i -
        stiefelPolarIAM (stiefelPerturbedDRCSStep W t α β X u)‖ ^ 2) ≤
      stiefelConsensusRate W t (Fintype.card r) δ₁ δ₂ ν α *
        Real.sqrt (∑ i, ‖X i - stiefelPolarIAM X‖ ^ 2) +
        |β| * Real.sqrt (∑ i, ‖u i‖ ^ 2) := by
  have : Nonempty ι := hW.nonempty
  set Xnext := stiefelPerturbedDRCSStep W t α β X u
  have hXnext_mem : ∀ i, Xnext i ∈ stiefelMatrixSet d r := fun i ↦
    stiefelPerturbedDRCSStep_mem_stiefelMatrixSet W t α β (hX.1.1 i) (hu i)
  obtain ⟨xBarNext, hxBarNext⟩ := stiefelIAMSet_nonempty_of_mem hXnext_mem
  have hle : ∑ i, ‖Xnext i - stiefelPolarIAM Xnext‖ ^ 2 ≤ ∑ i, ‖Xnext i - xBarNext‖ ^ 2 :=
    sum_norm_sub_stiefelPolarIAM_sq_le hXnext_mem
      (stiefelIAMSet_subset_stiefelMatrixSet Xnext hxBarNext)
  exact (Real.sqrt_le_sqrt hle).trans
    (sqrt_sum_sq_perturbedDRCS_le_of_mem_stiefelIAMSet hW ht β hδ₁ hδ₂ hν hα₀ hα₁ hX hu
      hxBarNext)

/-- **Parameterized one-step polar IAM shift bound under perturbed DRCS**: when
`X, Xnext ∈ stiefelL2ConsensusBall δ₁`, `2 * δ₁ ^ 2 < 1`, `0 ≤ α`,
`u i ∈ stiefelTangentSubspace (X i)`, and `‖u i‖ ≤ D` for all `i`,
`‖stiefelPolarIAM X - stiefelPolarIAM Xnext‖ ≤`
`(1 - 2 * δ₁ ^ 2)⁻¹ * ((L_t ^ 2 * α ^ 2 + L_t * α) * δ₁ ^ 2 + |β| * D + (|β| * D) ^ 2)`. -/
theorem norm_stiefelPolarIAM_sub_perturbedDRCSStep_le [Nonempty ι] {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (t : ℕ) {δ₁ α β D : ℝ} (hα₀ : 0 ≤ α)
    (hδ₁ : 2 * δ₁ ^ 2 < 1) {X u : ι → Matrix d r ℝ} (hX : X ∈ stiefelL2ConsensusBall δ₁)
    (hXnext : stiefelPerturbedDRCSStep W t α β X u ∈ stiefelL2ConsensusBall δ₁)
    (hu_tan : ∀ i, u i ∈ stiefelTangentSubspace (X i)) (hu_bound : ∀ i, ‖u i‖ ≤ D) :
    ‖stiefelPolarIAM X - stiefelPolarIAM (stiefelPerturbedDRCSStep W t α β X u)‖ ≤
      (1 - 2 * δ₁ ^ 2)⁻¹ *
        ((consensusLipConst W t ^ 2 * α ^ 2 + consensusLipConst W t * α) * δ₁ ^ 2 +
          |β| * D + (|β| * D) ^ 2) := by
  have hD_nn : 0 ≤ D := (norm_nonneg (u (Classical.arbitrary ι))).trans (hu_bound _)
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hδ₁_lt2 : δ₁ ^ 2 < 2 := by nlinarith [sq_nonneg δ₁]
  have hxBar_iam : stiefelPolarIAM X ∈ stiefelIAMSet X := by
    rw [stiefelIAMSet_eq_singleton_stiefelPolarIAM hX.1 (lt_of_le_of_lt hX.2 hδ₁_lt2)]
    exact Set.mem_singleton _
  have hsh := norm_stiefelPolarIAM_sub_perturbedDRCS_le hW t hα₀ hδ₁ hX hXnext hu_tan
  have hsum_X : (∑ i, ‖X i - stiefelPolarIAM X‖ ^ 2) / n ≤ δ₁ ^ 2 :=
    (div_le_iff₀ hn_pos).mpr
      (by linarith [sum_norm_sub_sq_le_of_mem_stiefelL2ConsensusBall hX hxBar_iam])
  have hcoef_L_nn : 0 ≤ consensusLipConst W t ^ 2 * α ^ 2 + consensusLipConst W t * α := by
    have hL_nn : 0 ≤ consensusLipConst W t := consensusLipConst_nonneg W t
    positivity
  have hterm1 : ((consensusLipConst W t ^ 2 * α ^ 2 + consensusLipConst W t * α) / n) *
      ∑ i, ‖X i - stiefelPolarIAM X‖ ^ 2 ≤
      (consensusLipConst W t ^ 2 * α ^ 2 + consensusLipConst W t * α) * δ₁ ^ 2 := by
    have hrew : ((consensusLipConst W t ^ 2 * α ^ 2 + consensusLipConst W t * α) / n) *
        ∑ i, ‖X i - stiefelPolarIAM X‖ ^ 2 =
        (consensusLipConst W t ^ 2 * α ^ 2 + consensusLipConst W t * α) *
          ((∑ i, ‖X i - stiefelPolarIAM X‖ ^ 2) / n) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hsum_X hcoef_L_nn
  have hterm2 : |β| * ‖stiefelTupleMean u‖ ≤ |β| * D := by
    have hu_mean : ‖stiefelTupleMean u‖ ≤ D := by
      refine (norm_stiefelTupleMean_le u).trans ?_
      have hsum_u : ∑ i : ι, ‖u i‖ ≤ n * D := by
        calc ∑ i : ι, ‖u i‖ ≤ ∑ _i : ι, D := Finset.sum_le_sum fun i _ ↦ hu_bound i
          _ = n * D := by simp [n]
      rw [inv_mul_le_iff₀ hn_pos]; exact hsum_u
    exact mul_le_mul_of_nonneg_left hu_mean (abs_nonneg β)
  have hterm3 : (β ^ 2 / n) * ∑ i, ‖u i‖ ^ 2 ≤ (|β| * D) ^ 2 := by
    have hsum_u2 : (∑ i : ι, ‖u i‖ ^ 2) / n ≤ D ^ 2 := by
      rw [div_le_iff₀ hn_pos]
      calc ∑ i : ι, ‖u i‖ ^ 2
          ≤ ∑ _i : ι, D ^ 2 := Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hu_bound i) 2
        _ = D ^ 2 * n := by simp [n, mul_comm]
    rw [show (β ^ 2 / n) * ∑ i, ‖u i‖ ^ 2 = β ^ 2 * ((∑ i, ‖u i‖ ^ 2) / n) by ring,
      mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left hsum_u2 (sq_nonneg β)
  have hinv_nn : 0 ≤ (1 - 2 * δ₁ ^ 2)⁻¹ := inv_nonneg.mpr (by linarith)
  exact hsh.trans (mul_le_mul_of_nonneg_left (by linarith) hinv_nn)

/-- **One-step Euclidean tangent gradient `ℓ_∞` bound around the polar IAM**: when
`minConsensusSteps (Fintype.card ι) (mixingSigma2 W) ≤ t`, `δ₁ ^ 2 < 2`, `0 ≤ δ₂`,
`0 ≤ α ≤ 1`, and `X ∈ stiefelConsensusRegion δ₁ δ₂`, each agent satisfies
`‖X i - α • stiefelConsensusRiemannianGrad W t X i - stiefelPolarIAM X‖ ≤`
`(1 - α / 2) * δ₂ + α * (δ₁ ^ 2 / 2 + 2 * δ₂ ^ 2)`. -/
theorem norm_grad_step_sub_stiefelPolarIAM_le {W : Matrix ι ι ℝ}
    (hW : IsConnectedMixingMatrix W) {t : ℕ}
    (ht : minConsensusSteps (Fintype.card ι) (mixingSigma2 W) ≤ t)
    {δ₁ δ₂ α : ℝ} (hδ₁ : δ₁ ^ 2 < 2) (hδ₂₀ : 0 ≤ δ₂) (hα₀ : 0 ≤ α) (hα₂ : α ≤ 1)
    {X : ι → Matrix d r ℝ} (hX : X ∈ stiefelConsensusRegion δ₁ δ₂) (i : ι) :
    ‖X i - α • stiefelConsensusRiemannianGrad W t X i - stiefelPolarIAM X‖ ≤
      (1 - α / 2) * δ₂ + α * (δ₁ ^ 2 / 2 + 2 * δ₂ ^ 2) := by
  have : Nonempty ι := hW.nonempty
  set n : ℝ := (Fintype.card ι : ℝ)
  set xBar := stiefelPolarIAM X
  have hxBar_iam : xBar ∈ stiefelIAMSet X := by
    rw [stiefelIAMSet_eq_singleton_stiefelPolarIAM hX.1.1 (lt_of_le_of_lt hX.1.2 hδ₁)]
    exact Set.mem_singleton _
  have hdecomp : X i - α • stiefelConsensusRiemannianGrad W t X i - xBar =
      ((1 - α) • (X i - xBar) + α • (stiefelTupleMean X - xBar)) +
        (α • (∑ j, ((W ^ t) i j - n⁻¹) • X j) +
          (α / 2 : ℝ) • (X i * ∑ j, (W ^ t) i j • ((X i - X j)ᵀ * (X i - X j)))) := by
    rw [stiefelConsensusRiemannianGrad_eq_explicit hW.mem_doublyStochastic t hX.1.1 i]
    simp_rw [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
    rw [stiefelTupleMean_def, one_smul]
    simp only [smul_sub, smul_smul]
    have hhalf : α * (1 / 2 : ℝ) = α / 2 := by ring
    rw [hhalf]; abel
  have hWt := pow_mem_doublyStochastic hW.mem_doublyStochastic t
  have h1 : ‖(1 - α) • (X i - xBar)‖ ≤ (1 - α) * δ₂ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left (hX.2.2 xBar hxBar_iam i) (by linarith)
  have h2 : ‖α • (stiefelTupleMean X - xBar)‖ ≤ α * (δ₁ ^ 2 / 2) := by
    rw [norm_smul, Real.norm_of_nonneg hα₀, norm_sub_rev]
    have hgap := norm_sub_stiefelTupleMean_le_of_mem_stiefelL2ConsensusBall hX.1 hxBar_iam
    exact mul_le_mul_of_nonneg_left hgap hα₀
  have h3 : ‖α • (∑ j, ((W ^ t) i j - n⁻¹) • X j)‖ ≤ (α / 2) * δ₂ := by
    rw [norm_smul, Real.norm_of_nonneg hα₀]
    have hmix := norm_sum_sub_completeConsensus_smul_le_half hW ht hδ₂₀
      (fun j ↦ hX.2.2 xBar hxBar_iam j) i
    nlinarith
  have h4 : ‖(α / 2 : ℝ) • (X i * ∑ j, (W ^ t) i j • ((X i - X j)ᵀ * (X i - X j)))‖ ≤
      2 * α * δ₂ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith),
      (mem_stiefelMatrixSet_iff.mp (hX.1.1 i)).frobenius_norm_mul_left_eq]
    have hsum_le : ‖∑ j, (W ^ t) i j • ((X i - X j)ᵀ * (X i - X j))‖ ≤ 4 * δ₂ ^ 2 := by
      calc ‖∑ j, (W ^ t) i j • ((X i - X j)ᵀ * (X i - X j))‖
          ≤ ∑ j, ‖(W ^ t) i j • ((X i - X j)ᵀ * (X i - X j))‖ := norm_sum_le _ _
        _ = ∑ j, (W ^ t) i j * ‖(X i - X j)ᵀ * (X i - X j)‖ :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [norm_smul, Real.norm_of_nonneg (nonneg_of_mem_doublyStochastic hWt)]
        _ ≤ ∑ j, (W ^ t) i j * (4 * δ₂ ^ 2) := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left ((frobenius_norm_transpose_mul_self_le _).trans (by
              have hdiff : ‖X i - X j‖ ≤ 2 * δ₂ := by
                have htri : ‖X i - X j‖ ≤ ‖X i - xBar‖ + ‖X j - xBar‖ := by
                  simpa [sub_sub_sub_cancel_right] using norm_sub_le (X i - xBar) (X j - xBar)
                linarith [hX.2.2 xBar hxBar_iam i, hX.2.2 xBar hxBar_iam j]
              nlinarith [norm_nonneg (X i - X j)])) (nonneg_of_mem_doublyStochastic hWt)
        _ = 4 * δ₂ ^ 2 := by
            rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hWt i, one_mul]
    nlinarith
  have htri4 : ‖X i - α • stiefelConsensusRiemannianGrad W t X i - xBar‖ ≤
      ‖(1 - α) • (X i - xBar)‖ + ‖α • (stiefelTupleMean X - xBar)‖ +
        ‖α • (∑ j, ((W ^ t) i j - n⁻¹) • X j)‖ +
        ‖(α / 2 : ℝ) • (X i * ∑ j, (W ^ t) i j • ((X i - X j)ᵀ * (X i - X j)))‖ := by
    rw [hdecomp]
    linarith [norm_add_le ((1 - α) • (X i - xBar) + α • (stiefelTupleMean X - xBar))
        (α • (∑ j, ((W ^ t) i j - n⁻¹) • X j) +
          (α / 2 : ℝ) • (X i * ∑ j, (W ^ t) i j • ((X i - X j)ᵀ * (X i - X j)))),
      norm_add_le ((1 - α) • (X i - xBar)) (α • (stiefelTupleMean X - xBar)),
      norm_add_le (α • (∑ j, ((W ^ t) i j - n⁻¹) • X j))
        ((α / 2 : ℝ) • (X i * ∑ j, (W ^ t) i j • ((X i - X j)ᵀ * (X i - X j))))]
  linarith

/-- **One-step invariance of `stiefelConsensusRegion δ₁ δ₂` under perturbed DRCS**: when
`minConsensusSteps (Fintype.card ι) (mixingSigma2 W) ≤ t`, `0 ≤ δ₁`, `4 * r * δ₁ ^ 2 ≤ 1`,
`0 ≤ δ₂`, `δ₂ ^ 2 ≤ 2`, `ν ∈ Set.Icc 0 1`, `0 ≤ α ≤ min (ν * Φ / L_t) 1`, `‖u i‖ ≤ D`,
`|β| * D ≤ (1 - ρ_t) * δ₁`, and the algebraic `ℓ_∞` step-and-shift balance holds, the
perturbed DRCS step maps `stiefelConsensusRegion δ₁ δ₂` into itself. -/
theorem perturbedDRCSStep_mem_stiefelConsensusRegion {W : Matrix ι ι ℝ}
    (hW : IsConnectedMixingMatrix W) {t : ℕ}
    (ht : minConsensusSteps (Fintype.card ι) (mixingSigma2 W) ≤ t)
    {δ₁ δ₂ ν α β D : ℝ} (hδ₁₀ : 0 ≤ δ₁) (hδ₁ : 4 * (Fintype.card r : ℝ) * δ₁ ^ 2 ≤ 1)
    (hδ₂₀ : 0 ≤ δ₂) (hδ₂ : δ₂ ^ 2 ≤ 2) (hν : ν ∈ Set.Icc 0 1) (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ ν * stiefelConsensusPhi δ₂ / consensusLipConst W t) (hα₂ : α ≤ 1)
    {X u : ι → Matrix d r ℝ} (hX : X ∈ stiefelConsensusRegion δ₁ δ₂)
    (hu_tan : ∀ i, u i ∈ stiefelTangentSubspace (X i)) (hu_bound : ∀ i, ‖u i‖ ≤ D)
    (hβ₁ : |β| * D ≤ (1 - stiefelConsensusRate W t (Fintype.card r) δ₁ δ₂ ν α) * δ₁)
    (hβ₂ : α * (δ₁ ^ 2 / 2 + 2 * δ₂ ^ 2) + |β| * D +
        (1 - 2 * δ₁ ^ 2)⁻¹ *
          ((consensusLipConst W t ^ 2 * α ^ 2 + consensusLipConst W t * α) * δ₁ ^ 2 +
            |β| * D + (|β| * D) ^ 2) ≤ (α / 2) * δ₂) :
    stiefelPerturbedDRCSStep W t α β X u ∈ stiefelConsensusRegion δ₁ δ₂ := by
  have : Nonempty ι := hW.nonempty
  set Xnext := stiefelPerturbedDRCSStep W t α β X u
  have hXnext_mem : ∀ i, Xnext i ∈ stiefelMatrixSet d r := fun i ↦
    stiefelPerturbedDRCSStep_mem_stiefelMatrixSet W t α β (hX.1.1 i) (hu_tan i)
  by_cases hr0 : Fintype.card r = 0
  · have : IsEmpty r := Fintype.card_eq_zero_iff.mp hr0
    have hsub : ∀ A : Matrix d r ℝ, A = 0 := fun A ↦ by ext a b; exact isEmptyElim b
    obtain ⟨yNext, hyNext⟩ := stiefelIAMSet_nonempty_of_mem hXnext_mem
    have hN1Next : Xnext ∈ stiefelL2ConsensusBall δ₁ := by
      rw [mem_stiefelL2ConsensusBall_iff, stiefelConsensusDistSq_eq_of_mem_stiefelIAMSet hyNext]
      refine ⟨hXnext_mem, ?_⟩
      simp [hsub, sq_nonneg δ₁]
    refine ⟨hN1Next, mem_stiefelLinfConsensusBall_iff.mpr ⟨hXnext_mem, fun y _ i ↦ ?_⟩⟩
    rw [hsub (Xnext i - y), norm_zero]
    exact hδ₂₀
  · have hr1 : (1 : ℝ) ≤ (Fintype.card r : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr0
    have hδ₁_lt2 : δ₁ ^ 2 < 2 := by nlinarith [sq_nonneg δ₁]
    have h2δ₁_lt1 : 2 * δ₁ ^ 2 < 1 := by nlinarith [sq_nonneg δ₁]
    have hD_nn : 0 ≤ D := (norm_nonneg (u (Classical.arbitrary ι))).trans (hu_bound _)
    have ht1 : 1 ≤ t := (one_le_minConsensusSteps _ _).trans ht
    set n : ℝ := (Fintype.card ι : ℝ)
    have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    set xBar := stiefelPolarIAM X
    set xBarNext := stiefelPolarIAM Xnext
    set g := stiefelConsensusRiemannianGrad W t X
    have hdist_lt2 : stiefelConsensusDistSq X < 2 := lt_of_le_of_lt hX.1.2 hδ₁_lt2
    have hxBar_mem : xBar ∈ stiefelMatrixSet d r :=
      stiefelPolarIAM_mem_stiefelMatrixSet hX.1.1 hdist_lt2
    have hxBar_iam : xBar ∈ stiefelIAMSet X := by
      rw [stiefelIAMSet_eq_singleton_stiefelPolarIAM hX.1.1 hdist_lt2]; exact Set.mem_singleton _
    have hN1Next : Xnext ∈ stiefelL2ConsensusBall δ₁ := by
      obtain ⟨yNext, hyNext⟩ := stiefelIAMSet_nonempty_of_mem hXnext_mem
      have hrec := sqrt_sum_sq_perturbedDRCS_le_of_mem_stiefelIAMSet hW ht1 β hδ₁ hδ₂ hν hα₀
        hα₁ hX hu_tan hyNext
      have hX_sq : Real.sqrt (∑ i, ‖X i - xBar‖ ^ 2) ≤ Real.sqrt n * δ₁ := by
        calc Real.sqrt (∑ i, ‖X i - xBar‖ ^ 2)
            ≤ Real.sqrt (n * δ₁ ^ 2) :=
              Real.sqrt_le_sqrt (sum_norm_sub_sq_le_of_mem_stiefelL2ConsensusBall hX.1 hxBar_iam)
          _ = Real.sqrt n * δ₁ := by rw [Real.sqrt_mul hn_pos.le, Real.sqrt_sq hδ₁₀]
      have hu_sq : Real.sqrt (∑ i, ‖u i‖ ^ 2) ≤ Real.sqrt n * D := by
        have hsum : ∑ i, ‖u i‖ ^ 2 ≤ n * D ^ 2 := by
          calc ∑ i : ι, ‖u i‖ ^ 2
              ≤ ∑ _i : ι, D ^ 2 := Finset.sum_le_sum fun i _ ↦
                pow_le_pow_left₀ (norm_nonneg _) (hu_bound i) 2
            _ = n * D ^ 2 := by simp [n]
        calc Real.sqrt (∑ i, ‖u i‖ ^ 2) ≤ Real.sqrt (n * D ^ 2) := Real.sqrt_le_sqrt hsum
          _ = Real.sqrt n * D := by rw [Real.sqrt_mul hn_pos.le, Real.sqrt_sq hD_nn]
      have htot : Real.sqrt (∑ i, ‖Xnext i - yNext‖ ^ 2) ≤ Real.sqrt n * δ₁ := by
        have h1 := mul_le_mul_of_nonneg_left hX_sq
          (stiefelConsensusRate_nonneg W t (Fintype.card r) δ₁ δ₂ ν α)
        have h2 := mul_le_mul_of_nonneg_left hu_sq (abs_nonneg β)
        have h3 := mul_le_mul_of_nonneg_left hβ₁ (Real.sqrt_nonneg n)
        linarith
      have hsq : ∑ i, ‖Xnext i - yNext‖ ^ 2 ≤ n * δ₁ ^ 2 := by
        have := (Real.sqrt_le_iff.mp htot).2
        rwa [mul_pow, Real.sq_sqrt hn_pos.le] at this
      rw [mem_stiefelL2ConsensusBall_iff, stiefelConsensusDistSq_eq_of_mem_stiefelIAMSet hyNext]
      refine ⟨hXnext_mem, ?_⟩
      rw [inv_mul_le_iff₀ hn_pos]; exact hsq
    have hiamNext : stiefelIAMSet Xnext = {xBarNext} :=
      stiefelIAMSet_eq_singleton_stiefelPolarIAM hXnext_mem (lt_of_le_of_lt hN1Next.2 hδ₁_lt2)
    have hiam_shift := norm_stiefelPolarIAM_sub_perturbedDRCSStep_le hW.mem_doublyStochastic t
      hα₀ h2δ₁_lt1 hX.1 hN1Next hu_tan hu_bound
    refine ⟨hN1Next, mem_stiefelLinfConsensusBall_iff.mpr ⟨hXnext_mem, fun yNext hyNext i ↦ ?_⟩⟩
    rw [hiamNext, Set.mem_singleton_iff] at hyNext; subst hyNext
    have hD_tan : -α • g i + β • u i ∈ stiefelTangentSubspace (X i) :=
      smul_add_smul_mem_stiefelTangentSubspace (-α) β
        (stiefelConsensusRiemannianGrad_mem_stiefelTangentSubspace W t (hX.1.1 i)) (hu_tan i)
    have htri1 : ‖Xnext i - xBarNext‖ ≤
        ‖X i - α • g i - xBar‖ + |β| * D + ‖xBar - xBarNext‖ := by
      have h1 : ‖Xnext i - xBarNext‖ ≤ ‖Xnext i - xBar‖ + ‖xBar - xBarNext‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (Xnext i - xBar) (xBar - xBarNext)
      have h2 : ‖Xnext i - xBar‖ ≤ ‖(X i - α • g i - xBar) + β • u i‖ := by
        have hpol := norm_stiefelPolarFactor_add_sub_stiefel_le (hX.1.1 i) hxBar_mem hD_tan
        simpa [Xnext, stiefelPerturbedDRCSStep_def, neg_smul, sub_eq_add_neg, add_assoc, add_comm,
          add_left_comm] using hpol
      have h3 : ‖(X i - α • g i - xBar) + β • u i‖ ≤ ‖X i - α • g i - xBar‖ + |β| * D := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hu_bound i) (abs_nonneg β)
      linarith
    have hgrad_step := norm_grad_step_sub_stiefelPolarIAM_le hW ht hδ₁_lt2 hδ₂₀ hα₀ hα₂ hX i
    linarith

/-- **Multi-step invariance of `stiefelConsensusRegion δ₁ δ₂` for unperturbed DRCS**. -/
theorem drcsSeq_mem_stiefelConsensusRegion {W : Matrix ι ι ℝ} (hW : IsConnectedMixingMatrix W)
    {t : ℕ} (ht : minConsensusSteps (Fintype.card ι) (mixingSigma2 W) ≤ t)
    {δ₁ δ₂ ν α : ℝ} (hδ₁₀ : 0 ≤ δ₁) (hδ₁ : 4 * (Fintype.card r : ℝ) * δ₁ ^ 2 ≤ 1)
    (hδ₂₀ : 0 ≤ δ₂) (hδ₂ : δ₂ ^ 2 ≤ 2) (hν : ν ∈ Set.Icc 0 1) (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ ν * stiefelConsensusPhi δ₂ / consensusLipConst W t) (hα₂ : α ≤ 1)
    (hreg : α * (δ₁ ^ 2 / 2 + 2 * δ₂ ^ 2) +
        (1 - 2 * δ₁ ^ 2)⁻¹ *
          ((consensusLipConst W t ^ 2 * α ^ 2 + consensusLipConst W t * α) * δ₁ ^ 2) ≤
        (α / 2) * δ₂)
    {X₀ : ι → Matrix d r ℝ} (hX₀ : X₀ ∈ stiefelConsensusRegion δ₁ δ₂) (k : ℕ) :
    drcsSeq W t α X₀ k ∈ stiefelConsensusRegion δ₁ δ₂ := by
  have hρ_le1 : stiefelConsensusRate W t (Fintype.card r) δ₁ δ₂ ν α ≤ 1 :=
    stiefelConsensusRate_le_one hW hδ₁ hδ₂ hν hα₀
  induction k with
  | zero => rw [drcsSeq_zero]; exact hX₀
  | succ k ih =>
    rw [drcsSeq_succ, stiefelDRCSStep_eq_perturbed W t α (drcsSeq W t α X₀ k) 0]
    exact perturbedDRCSStep_mem_stiefelConsensusRegion hW ht hδ₁₀ hδ₁ hδ₂₀ hδ₂ hν hα₀ hα₁
      hα₂ (D := 0) ih (fun _ ↦ Submodule.zero_mem _) (fun _ ↦ by simp)
      (by simp only [abs_zero, mul_zero]; exact mul_nonneg (by linarith) hδ₁₀)
      (by simpa using hreg)

/-- **One-step Q-linear contraction of unperturbed DRCS**. -/
theorem drcsSeq_linear_rate {W : Matrix ι ι ℝ} (hW : IsConnectedMixingMatrix W) {t : ℕ}
    (ht : minConsensusSteps (Fintype.card ι) (mixingSigma2 W) ≤ t)
    {δ₁ δ₂ ν α : ℝ} (hδ₁₀ : 0 ≤ δ₁) (hδ₁ : 4 * (Fintype.card r : ℝ) * δ₁ ^ 2 ≤ 1)
    (hδ₂₀ : 0 ≤ δ₂) (hδ₂ : δ₂ ^ 2 ≤ 2) (hν : ν ∈ Set.Icc 0 1) (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ ν * stiefelConsensusPhi δ₂ / consensusLipConst W t) (hα₂ : α ≤ 1)
    (hreg : α * (δ₁ ^ 2 / 2 + 2 * δ₂ ^ 2) +
        (1 - 2 * δ₁ ^ 2)⁻¹ *
          ((consensusLipConst W t ^ 2 * α ^ 2 + consensusLipConst W t * α) * δ₁ ^ 2) ≤
        (α / 2) * δ₂)
    {X₀ : ι → Matrix d r ℝ} (hX₀ : X₀ ∈ stiefelConsensusRegion δ₁ δ₂) (k : ℕ) :
    Real.sqrt (∑ i, ‖drcsSeq W t α X₀ (k + 1) i -
        stiefelPolarIAM (drcsSeq W t α X₀ (k + 1))‖ ^ 2) ≤
      stiefelConsensusRate W t (Fintype.card r) δ₁ δ₂ ν α *
        Real.sqrt (∑ i, ‖drcsSeq W t α X₀ k i -
          stiefelPolarIAM (drcsSeq W t α X₀ k)‖ ^ 2) := by
  have ht1 : 1 ≤ t := (one_le_minConsensusSteps _ _).trans ht
  have hk := drcsSeq_mem_stiefelConsensusRegion hW ht hδ₁₀ hδ₁ hδ₂₀ hδ₂ hν hα₀ hα₁ hα₂ hreg hX₀ k
  rw [drcsSeq_succ, stiefelDRCSStep_eq_perturbed W t α (drcsSeq W t α X₀ k) 0]
  have hstep := sqrt_sum_sq_perturbedDRCS_le hW ht1 0 hδ₁ hδ₂ hν hα₀ hα₁ hk (u := 0)
    (fun _ ↦ Submodule.zero_mem _)
  simpa only [abs_zero, zero_mul, add_zero] using hstep

/-- **Geometric convergence rate of unperturbed DRCS**. -/
theorem drcsSeq_pow_rate {W : Matrix ι ι ℝ} (hW : IsConnectedMixingMatrix W) {t : ℕ}
    (ht : minConsensusSteps (Fintype.card ι) (mixingSigma2 W) ≤ t)
    {δ₁ δ₂ ν α : ℝ} (hδ₁₀ : 0 ≤ δ₁) (hδ₁ : 4 * (Fintype.card r : ℝ) * δ₁ ^ 2 ≤ 1)
    (hδ₂₀ : 0 ≤ δ₂) (hδ₂ : δ₂ ^ 2 ≤ 2) (hν : ν ∈ Set.Icc 0 1) (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ ν * stiefelConsensusPhi δ₂ / consensusLipConst W t) (hα₂ : α ≤ 1)
    (hreg : α * (δ₁ ^ 2 / 2 + 2 * δ₂ ^ 2) +
        (1 - 2 * δ₁ ^ 2)⁻¹ *
          ((consensusLipConst W t ^ 2 * α ^ 2 + consensusLipConst W t * α) * δ₁ ^ 2) ≤
        (α / 2) * δ₂)
    {X₀ : ι → Matrix d r ℝ} (hX₀ : X₀ ∈ stiefelConsensusRegion δ₁ δ₂) (k : ℕ) :
    Real.sqrt (∑ i, ‖drcsSeq W t α X₀ k i -
        stiefelPolarIAM (drcsSeq W t α X₀ k)‖ ^ 2) ≤
      stiefelConsensusRate W t (Fintype.card r) δ₁ δ₂ ν α ^ k *
        Real.sqrt (∑ i, ‖X₀ i - stiefelPolarIAM X₀‖ ^ 2) := by
  induction k with
  | zero => rw [drcsSeq_zero]; simp
  | succ k ih =>
    calc Real.sqrt (∑ i, ‖drcsSeq W t α X₀ (k + 1) i -
            stiefelPolarIAM (drcsSeq W t α X₀ (k + 1))‖ ^ 2)
        ≤ stiefelConsensusRate W t (Fintype.card r) δ₁ δ₂ ν α *
            Real.sqrt (∑ i, ‖drcsSeq W t α X₀ k i -
              stiefelPolarIAM (drcsSeq W t α X₀ k)‖ ^ 2) :=
          drcsSeq_linear_rate hW ht hδ₁₀ hδ₁ hδ₂₀ hδ₂ hν hα₀ hα₁ hα₂ hreg hX₀ k
      _ ≤ stiefelConsensusRate W t (Fintype.card r) δ₁ δ₂ ν α *
            (stiefelConsensusRate W t (Fintype.card r) δ₁ δ₂ ν α ^ k *
              Real.sqrt (∑ i, ‖X₀ i - stiefelPolarIAM X₀‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left ih
            (stiefelConsensusRate_nonneg W t (Fintype.card r) δ₁ δ₂ ν α)
      _ = stiefelConsensusRate W t (Fintype.card r) δ₁ δ₂ ν α ^ (k + 1) *
            Real.sqrt (∑ i, ‖X₀ i - stiefelPolarIAM X₀‖ ^ 2) := by rw [pow_succ', mul_assoc]

/-- **Multi-step invariance of `stiefelConsensusRegion δ₁ δ₂` for a perturbed DRCS sequence**. -/
theorem perturbedDRCSSeq_mem_stiefelConsensusRegion {W : Matrix ι ι ℝ}
    (hW : IsConnectedMixingMatrix W) {t : ℕ}
    (ht : minConsensusSteps (Fintype.card ι) (mixingSigma2 W) ≤ t)
    {δ₁ δ₂ ν α D : ℝ} (hδ₁₀ : 0 ≤ δ₁) (hδ₁ : 4 * (Fintype.card r : ℝ) * δ₁ ^ 2 ≤ 1)
    (hδ₂₀ : 0 ≤ δ₂) (hδ₂ : δ₂ ^ 2 ≤ 2) (hν : ν ∈ Set.Icc 0 1) (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ ν * stiefelConsensusPhi δ₂ / consensusLipConst W t) (hα₂ : α ≤ 1)
    {X : ℕ → ι → Matrix d r ℝ} {β : ℕ → ℝ} {u : ℕ → ι → Matrix d r ℝ}
    (hstep : ∀ k, X (k + 1) = stiefelPerturbedDRCSStep W t α (β k) (X k) (u k))
    (hX₀ : X 0 ∈ stiefelConsensusRegion δ₁ δ₂)
    (hu_tan : ∀ k i, u k i ∈ stiefelTangentSubspace (X k i))
    (hu_bound : ∀ k i, ‖u k i‖ ≤ D)
    (hβ₁ : ∀ k, |β k| * D ≤ (1 - stiefelConsensusRate W t (Fintype.card r) δ₁ δ₂ ν α) * δ₁)
    (hβ₂ : ∀ k, α * (δ₁ ^ 2 / 2 + 2 * δ₂ ^ 2) + |β k| * D +
        (1 - 2 * δ₁ ^ 2)⁻¹ *
          ((consensusLipConst W t ^ 2 * α ^ 2 + consensusLipConst W t * α) * δ₁ ^ 2 +
            |β k| * D + (|β k| * D) ^ 2) ≤ (α / 2) * δ₂)
    (k : ℕ) :
    X k ∈ stiefelConsensusRegion δ₁ δ₂ := by
  induction k with
  | zero => exact hX₀
  | succ k ih =>
    rw [hstep k]
    exact perturbedDRCSStep_mem_stiefelConsensusRegion hW ht hδ₁₀ hδ₁ hδ₂₀ hδ₂ hν hα₀ hα₁
      hα₂ ih (hu_tan k) (hu_bound k) (hβ₁ k) (hβ₂ k)

/-- **Unrolled consensus-error bound for a perturbed DRCS sequence**. -/
theorem perturbedDRCSSeq_unroll {W : Matrix ι ι ℝ} (hW : IsConnectedMixingMatrix W) {t : ℕ}
    (ht : minConsensusSteps (Fintype.card ι) (mixingSigma2 W) ≤ t)
    {δ₁ δ₂ ν α D : ℝ} (hδ₁₀ : 0 ≤ δ₁) (hδ₁ : 4 * (Fintype.card r : ℝ) * δ₁ ^ 2 ≤ 1)
    (hδ₂₀ : 0 ≤ δ₂) (hδ₂ : δ₂ ^ 2 ≤ 2) (hν : ν ∈ Set.Icc 0 1) (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ ν * stiefelConsensusPhi δ₂ / consensusLipConst W t) (hα₂ : α ≤ 1)
    {X : ℕ → ι → Matrix d r ℝ} {β : ℕ → ℝ} {u : ℕ → ι → Matrix d r ℝ}
    (hstep : ∀ k, X (k + 1) = stiefelPerturbedDRCSStep W t α (β k) (X k) (u k))
    (hX₀ : X 0 ∈ stiefelConsensusRegion δ₁ δ₂)
    (hu_tan : ∀ k i, u k i ∈ stiefelTangentSubspace (X k i))
    (hu_bound : ∀ k i, ‖u k i‖ ≤ D)
    (hβ₁ : ∀ k, |β k| * D ≤ (1 - stiefelConsensusRate W t (Fintype.card r) δ₁ δ₂ ν α) * δ₁)
    (hβ₂ : ∀ k, α * (δ₁ ^ 2 / 2 + 2 * δ₂ ^ 2) + |β k| * D +
        (1 - 2 * δ₁ ^ 2)⁻¹ *
          ((consensusLipConst W t ^ 2 * α ^ 2 + consensusLipConst W t * α) * δ₁ ^ 2 +
            |β k| * D + (|β k| * D) ^ 2) ≤ (α / 2) * δ₂)
    (k : ℕ) :
    Real.sqrt (∑ i, ‖X k i - stiefelPolarIAM (X k)‖ ^ 2) ≤
      stiefelConsensusRate W t (Fintype.card r) δ₁ δ₂ ν α ^ k *
        Real.sqrt (∑ i, ‖X 0 i - stiefelPolarIAM (X 0)‖ ^ 2) +
        ∑ l ∈ Finset.range k,
          stiefelConsensusRate W t (Fintype.card r) δ₁ δ₂ ν α ^ (k - 1 - l) *
            (|β l| * Real.sqrt (∑ i, ‖u l i‖ ^ 2)) := by
  have ht1 : 1 ≤ t := (one_le_minConsensusSteps _ _).trans ht
  refine unroll_contractive_rec (stiefelConsensusRate_nonneg W t (Fintype.card r) δ₁ δ₂ ν α)
    (u := fun m ↦ Real.sqrt (∑ i, ‖X m i - stiefelPolarIAM (X m)‖ ^ 2))
    (w := fun m ↦ |β m| * Real.sqrt (∑ i, ‖u m i‖ ^ 2)) (fun m ↦ ?_) k
  rw [hstep m]
  exact sqrt_sum_sq_perturbedDRCS_le hW ht1 (β m) hδ₁ hδ₂ hν hα₀ hα₁
    (perturbedDRCSSeq_mem_stiefelConsensusRegion hW ht hδ₁₀ hδ₁ hδ₂₀ hδ₂ hν hα₀ hα₁ hα₂
      hstep hX₀ hu_tan hu_bound hβ₁ hβ₂ m) (hu_tan m)

/-- **Cumulative squared consensus-error bound for a perturbed DRCS sequence**. -/
theorem perturbedDRCSSeq_sum_sq_le {W : Matrix ι ι ℝ} (hW : IsConnectedMixingMatrix W) {t : ℕ}
    (ht : minConsensusSteps (Fintype.card ι) (mixingSigma2 W) ≤ t)
    {δ₁ δ₂ ν α D : ℝ} (hδ₁₀ : 0 ≤ δ₁) (hδ₁ : 4 * (Fintype.card r : ℝ) * δ₁ ^ 2 < 1)
    (hδ₂₀ : 0 ≤ δ₂) (hδ₂ : δ₂ ^ 2 < 2) (hν : ν ∈ Set.Ioo 0 1) (hα₀ : 0 < α)
    (hα₁ : α ≤ ν * stiefelConsensusPhi δ₂ / consensusLipConst W t) (hα₂ : α ≤ 1)
    {X : ℕ → ι → Matrix d r ℝ} {β : ℕ → ℝ} {u : ℕ → ι → Matrix d r ℝ}
    (hstep : ∀ k, X (k + 1) = stiefelPerturbedDRCSStep W t α (β k) (X k) (u k))
    (hX₀ : X 0 ∈ stiefelConsensusRegion δ₁ δ₂)
    (hu_tan : ∀ k i, u k i ∈ stiefelTangentSubspace (X k i))
    (hu_bound : ∀ k i, ‖u k i‖ ≤ D)
    (hβ₁ : ∀ k, |β k| * D ≤ (1 - stiefelConsensusRate W t (Fintype.card r) δ₁ δ₂ ν α) * δ₁)
    (hβ₂ : ∀ k, α * (δ₁ ^ 2 / 2 + 2 * δ₂ ^ 2) + |β k| * D +
        (1 - 2 * δ₁ ^ 2)⁻¹ *
          ((consensusLipConst W t ^ 2 * α ^ 2 + consensusLipConst W t * α) * δ₁ ^ 2 +
            |β k| * D + (|β k| * D) ^ 2) ≤ (α / 2) * δ₂)
    (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), ∑ i, ‖X k i - stiefelPolarIAM (X k)‖ ^ 2 ≤
      (2 / (1 - stiefelConsensusRate W t (Fintype.card r) δ₁ δ₂ ν α ^ 2)) *
        (∑ i, ‖X 0 i - stiefelPolarIAM (X 0)‖ ^ 2) +
      (2 / (1 - stiefelConsensusRate W t (Fintype.card r) δ₁ δ₂ ν α) ^ 2) *
        ∑ k ∈ Finset.range (K + 1), β k ^ 2 * ∑ i, ‖u k i‖ ^ 2 := by
  have ht1 : 1 ≤ t := (one_le_minConsensusSteps _ _).trans ht
  have hρ := stiefelConsensusRate_mem_Ico hW ht1 hδ₁ hδ₂ hν hα₀ hα₁
  have hrec := sum_sq_le_two_div_of_contractive_rec hρ.1 hρ.2
    (u := fun m ↦ Real.sqrt (∑ i, ‖X m i - stiefelPolarIAM (X m)‖ ^ 2))
    (w := fun m ↦ |β m| * Real.sqrt (∑ i, ‖u m i‖ ^ 2))
    (fun _ ↦ Real.sqrt_nonneg _) (fun m ↦ by
      rw [hstep m]
      exact sqrt_sum_sq_perturbedDRCS_le hW ht1 (β m) hδ₁.le hδ₂.le
        (Set.Ioo_subset_Icc_self hν) hα₀.le hα₁
        (perturbedDRCSSeq_mem_stiefelConsensusRegion hW ht hδ₁₀ hδ₁.le hδ₂₀ hδ₂.le
          (Set.Ioo_subset_Icc_self hν) hα₀.le hα₁ hα₂ hstep hX₀ hu_tan hu_bound hβ₁ hβ₂ m)
        (hu_tan m)) K
  have hsq_u : ∀ m, (Real.sqrt (∑ i, ‖X m i - stiefelPolarIAM (X m)‖ ^ 2)) ^ 2 =
      ∑ i, ‖X m i - stiefelPolarIAM (X m)‖ ^ 2 := fun m ↦
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsq_w : ∀ m, (|β m| * Real.sqrt (∑ i, ‖u m i‖ ^ 2)) ^ 2 =
      β m ^ 2 * ∑ i, ‖u m i‖ ^ 2 := fun m ↦ by
    rw [mul_pow, sq_abs, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simpa only [hsq_u, hsq_w] using hrec

end ContractionAndInvariance

end LinearContractionAndInvariance

end PaperLib.Optimization.StiefelConsensus
