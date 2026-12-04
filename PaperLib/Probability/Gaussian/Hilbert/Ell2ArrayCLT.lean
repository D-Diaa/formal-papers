module

public import PaperLib.Probability.Gaussian.Hilbert.CovarianceGaussian
public import PaperLib.Probability.Gaussian.Hilbert.WeightedChiSquared
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Gaussian.Hilbert.WeakApproximation
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Coordinate Truncation Operators and Triangular-Array Central Limit Theorems in $\ell^2$

This module develops finite-coordinate projection, isometric embedding, and orthogonal truncation
operators on the real Hilbert space $\ell^2 = \ell^2(\mathbb{N}, \mathbb{R})$
(`lp (fun _ : ℕ ↦ ℝ) 2`), proves a triangular-array central limit theorem in $\ell^2$ under
coordinatewise second-moment convergence, a trace-limsup condition, and finite-dimensional rational
Lindeberg conditions, and derives the i.i.d. central limit theorem in $\ell^2$ together with
uniform squared-norm CDF convergence:

1. **Coordinate truncation operators on $\ell^2$**:
   - `PaperLib.ProbabilityTheory.ell2CoordProj l` ($\gamma_l : \ell^2 \to \mathbb{R}^l$), bounded
     linear restriction to the first $l$ coordinates with
     $\|\gamma_l(x)\|^2 = \sum_{i < l} x_i^2 \le \|x\|^2$;
   - `PaperLib.ProbabilityTheory.ell2CoordEmbed l` ($\rho_l : \mathbb{R}^l \to \ell^2$), linear
     isometric zero-padded inclusion with $\|\rho_l(y)\| = \|y\|$ and $\gamma_l(\rho_l(y)) = y$;
   - `PaperLib.ProbabilityTheory.ell2TruncProj l` ($\pi_l := \rho_l \circ \gamma_l : \ell^2 \to
     \ell^2$), self-adjoint idempotent orthogonal projection onto the first $l$ coordinates,
     converging continuously to the identity whenever $d_n \to \infty$
     (`PaperLib.ProbabilityTheory.tendsto_ell2TruncProj_comp_of_tendsto`), and pushing
     `hilbertGaussian 0 (covKernelOp Γ hΓ)` forward under $\gamma_l$ to
     `multivariateGaussian 0 (Γ_l)`
     (`PaperLib.ProbabilityTheory.map_ell2CoordProj_hilbertGaussian_covKernelOp`).
2. **Triangular-array and i.i.d. central limit theorems in $\ell^2$**:
   - `PaperLib.ProbabilityTheory.tendstoInDistribution_ell2_of_array` and
     `PaperLib.ProbabilityTheory.tendstoInDistribution_ell2_of_array'`: if rowwise i.i.d. centered
     square-integrable arrays $(Z_{n,i})$ satisfy $\Gamma_n(k, l) \to \Gamma(k, l)$,
     $\limsup_n \sum_k \Gamma_n(k, k) \le \sum_k \Gamma(k, k) < \infty$, and rational Lindeberg
     conditions on $\gamma_l(Z_{n,0})$ for every $l \in \mathbb{N}$, then $\Gamma$ is a
     trace-class covariance kernel, $n^{-1/2} \sum_{i < n} Z_{n,i}$ converges in distribution to
     `hilbertGaussian 0 (covKernelOp Γ hΓ)` in $\ell^2$, $\|n^{-1/2} \sum_{i < n} Z_{n,i}\|^2$
     converges in distribution to the weighted chi-squared law
     `weightedChiSqSeriesLaw (ell2CovarianceEigenvalues Γ hΓ)`, and whenever $\Gamma \ne 0$
     Pólya's theorem upgrades this to uniform CDF convergence.
   - `PaperLib.ProbabilityTheory.tendstoInDistribution_ell2_of_iid`: i.i.d. specialization in
     $\ell^2$.
3. **Sharpness witness**:
   - `PaperLib.ProbabilityTheory.exists_not_uniform_cdf_ell2_array_zero_cov`: odd-$n$ scaled
     Rademacher array with $\Gamma = 0$ satisfying conditions (1)--(4) where uniform CDF
     convergence fails with Kolmogorov distance $1$.

## Main declarations

* `PaperLib.ProbabilityTheory.ell2CoordProj`, `PaperLib.ProbabilityTheory.ell2CoordEmbed`,
  `PaperLib.ProbabilityTheory.ell2TruncProj`,
  `PaperLib.ProbabilityTheory.tendsto_ell2TruncProj_comp_of_tendsto`,
  `PaperLib.ProbabilityTheory.map_ell2CoordProj_hilbertGaussian_covKernelOp`: coordinate
  restriction, isometric inclusion, orthogonal truncation projector, continuous convergence, and
  Gaussian marginal.
* `PaperLib.ProbabilityTheory.tendstoInDistribution_multivariate_of_array`: multivariate
  Lindeberg--Feller central limit theorem for rowwise i.i.d. arrays in `EuclideanSpace ℝ (Fin l)`
  under rational Lindeberg conditions.
* `PaperLib.ProbabilityTheory.tendstoInDistribution_ell2_of_array`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_ell2_of_array'`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_norm_sq_ell2_of_array`,
  `PaperLib.ProbabilityTheory.tendsto_sSup_abs_cdf_norm_sq_ell2_of_array`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_ell2_of_iid`: triangular-array and i.i.d.
  central limit theorems in $\ell^2$.
* `PaperLib.ProbabilityTheory.exists_not_uniform_cdf_ell2_array_zero_cov`: zero-covariance
  sharpness counterexample.
-/

public section

open Filter MeasureTheory PaperLib.MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal MatrixOrder NNReal PaperLib.lp ProbabilityTheory RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Coordinate restriction, isometric inclusion, and orthogonal truncation on `ℓ²` -/

section TruncationOperators

private noncomputable def ell2CoordProjLM (l : ℕ) :
    lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] EuclideanSpace ℝ (Fin l) where
  toFun x := WithLp.toLp 2 (fun i : Fin l ↦ x i.1)
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl

private lemma norm_ell2CoordProjLM_le (l : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖ell2CoordProjLM l x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  have hsq : ‖ell2CoordProjLM l x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum := lp.hasSum_norm (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hsum
    have hfin : ∑ i : Fin l, ‖ell2CoordProjLM l x i‖ ^ 2 = ∑ k ∈ Finset.range l, (x k) ^ 2 := by
      have h1 : ∀ i : Fin l, ‖ell2CoordProjLM l x i‖ ^ 2 = (x i.1) ^ 2 := fun i ↦ by
        simp [ell2CoordProjLM, Real.norm_eq_abs, sq_abs]
      simp_rw [h1]
      exact Fin.sum_univ_eq_sum_range (fun k ↦ (x k) ^ 2) l
    rw [← hsum.tsum_eq, hfin]
    exact hsum.summable.sum_le_tsum (Finset.range l) fun _ _ ↦ sq_nonneg _
  nlinarith [norm_nonneg (ell2CoordProjLM l x), norm_nonneg x]

/-- Bounded linear coordinate restriction
`γ_l : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] EuclideanSpace ℝ (Fin l)` projecting onto the first `l`
coordinates. -/
noncomputable def ell2CoordProj (l : ℕ) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] EuclideanSpace ℝ (Fin l) :=
  (ell2CoordProjLM l).mkContinuous 1 (norm_ell2CoordProjLM_le l)

/-- Coordinate evaluation of `PaperLib.ProbabilityTheory.ell2CoordProj`. -/
@[simp, grind =]
theorem ell2CoordProj_apply (l : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) (i : Fin l) :
    ell2CoordProj l x i = x i.1 := by
  rfl

/-- Squared Euclidean norm of `ell2CoordProj l x` equals `∑ i : Fin l, (x i.1) ^ 2`. -/
theorem norm_ell2CoordProj_sq (l : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖ell2CoordProj l x‖ ^ 2 = ∑ i : Fin l, (x i.1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- Contraction bound `‖ell2CoordProj l x‖ ≤ ‖x‖`. -/
theorem norm_ell2CoordProj_le (l : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖ell2CoordProj l x‖ ≤ ‖x‖ :=
  (norm_ell2CoordProjLM_le l x).trans_eq (one_mul _)

/-- Linear isometric coordinate inclusion
`ρ_l : EuclideanSpace ℝ (Fin l) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2` padding a vector in `ℝ^l` by zeros
in coordinates `k ≥ l`. -/
noncomputable def ell2CoordEmbed (l : ℕ) :
    EuclideanSpace ℝ (Fin l) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun y := ∑ i : Fin l, lp.single 2 i.1 (y i)
  map_add' y z := by
    simp only [WithLp.ofLp_add, Pi.add_apply, lp.single_add, Finset.sum_add_distrib]
  map_smul' c y := by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa using lp.single_smul (E := fun _ : ℕ ↦ ℝ) 2 i.1 c (y i)
  cont := by
    have hgen : ∀ s : Finset (Fin l), Continuous fun y : EuclideanSpace ℝ (Fin l) ↦
        ∑ i ∈ s, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 (y i) := by
      intro s
      induction s using Finset.induction with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact ((lp.isometry_single a.1).continuous.comp
            (EuclideanSpace.proj (𝕜 := ℝ) a).continuous).add ih
    exact hgen Finset.univ

/-- Coordinate formula for `PaperLib.ProbabilityTheory.ell2CoordEmbed`. -/
@[simp, grind =]
theorem ell2CoordEmbed_apply (l : ℕ) (y : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    ell2CoordEmbed l y k = if hk : k < l then y ⟨k, hk⟩ else 0 := by
  change (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k)
    (∑ i : Fin l, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 (y i)) = _
  rw [map_sum]
  change ∑ i : Fin l, (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 (y i) : lp (fun _ : ℕ ↦ ℝ) 2) k = _
  simp_rw [lp.single_apply]
  by_cases hk : k < l
  · simp only [hk, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hi
      have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · simp only [hk, ↓reduceDIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : i.1 ≠ k := fun h ↦ hk (h ▸ i.2)
    simp [hne]

/-- `PaperLib.ProbabilityTheory.ell2CoordEmbed l` is an isometry. -/
theorem isometry_ell2CoordEmbed (l : ℕ) : Isometry (ell2CoordEmbed l) := by
  refine AddMonoidHomClass.isometry_of_norm (ell2CoordEmbed l) fun y ↦ ?_
  have hsq : ‖ell2CoordEmbed l y‖ ^ 2 = ‖y‖ ^ 2 := by
    have hsum := lp.hasSum_norm (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (ell2CoordEmbed l y)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hsum
    have hfin : ∑ i : Fin l, ‖y i‖ ^ 2 =
        ∑ k ∈ Finset.range l, (if hk : k < l then y ⟨k, hk⟩ else 0) ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (if hk : k < l then y ⟨k, hk⟩ else 0) ^ 2) l]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2, Real.norm_eq_abs, sq_abs]
    rw [← hsum.tsum_eq, EuclideanSpace.norm_sq_eq, hfin,
      tsum_eq_sum (s := Finset.range l) fun k hk ↦ by rw [Finset.mem_range] at hk; simp [hk]]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [Finset.mem_range] at hk; simp [hk]
  nlinarith [norm_nonneg (ell2CoordEmbed l y), norm_nonneg y]

/-- Norm preservation `‖ell2CoordEmbed l y‖ = ‖y‖`. -/
@[simp, grind =]
theorem norm_ell2CoordEmbed (l : ℕ) (y : EuclideanSpace ℝ (Fin l)) :
    ‖ell2CoordEmbed l y‖ = ‖y‖ :=
  (isometry_ell2CoordEmbed l).norm_map_of_map_zero (map_zero _) y

/-- Left-inverse identity `ell2CoordProj l (ell2CoordEmbed l y) = y`. -/
@[simp, grind =]
theorem ell2CoordProj_ell2CoordEmbed (l : ℕ) (y : EuclideanSpace ℝ (Fin l)) :
    ell2CoordProj l (ell2CoordEmbed l y) = y := by
  ext i; simp [i.2]

/-- Orthogonal truncation projector `π_l := (ell2CoordEmbed l).comp (ell2CoordProj l)` onto the
first `l` coordinates of `lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def ell2TruncProj (l : ℕ) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  (ell2CoordEmbed l).comp (ell2CoordProj l)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.ell2TruncProj`. -/
theorem ell2TruncProj_def (l : ℕ) :
    ell2TruncProj l = (ell2CoordEmbed l).comp (ell2CoordProj l) := by
  rfl

/-- Coordinate evaluation `(ell2TruncProj l x) k = if k < l then x k else 0`. -/
@[simp, grind =]
theorem ell2TruncProj_apply (l : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    ell2TruncProj l x k = if k < l then x k else 0 := by
  simp [ell2TruncProj_def]

/-- Norm identity `‖ell2TruncProj l x‖ = ‖ell2CoordProj l x‖`. -/
theorem norm_ell2TruncProj_eq (l : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖ell2TruncProj l x‖ = ‖ell2CoordProj l x‖ :=
  norm_ell2CoordEmbed l (ell2CoordProj l x)

/-- Contraction bound `‖ell2TruncProj l x‖ ≤ ‖x‖`. -/
theorem norm_ell2TruncProj_le (l : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖ell2TruncProj l x‖ ≤ ‖x‖ :=
  (norm_ell2TruncProj_eq l x).trans_le (norm_ell2CoordProj_le l x)

/-- Idempotence `ell2TruncProj l (ell2TruncProj l x) = ell2TruncProj l x`. -/
@[simp, grind =]
theorem ell2TruncProj_idem (l : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ell2TruncProj l (ell2TruncProj l x) = ell2TruncProj l x := by
  ext k; simp only [ell2TruncProj_apply]; split_ifs <;> rfl

/-- Self-adjointness `⟪ell2TruncProj l x, y⟫ = ⟪x, ell2TruncProj l y⟫` on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem inner_ell2TruncProj_left (l : ℕ) (x y : lp (fun _ : ℕ ↦ ℝ) 2) :
    ⟪ell2TruncProj l x, y⟫ = ⟪x, ell2TruncProj l y⟫ := by
  have h1 := lp.hasSum_inner (𝕜 := ℝ) (G := fun _ : ℕ ↦ ℝ) (ell2TruncProj l x) y
  have h2 := lp.hasSum_inner (𝕜 := ℝ) (G := fun _ : ℕ ↦ ℝ) x (ell2TruncProj l y)
  rw [← h1.tsum_eq, ← h2.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [ell2TruncProj_apply, RCLike.inner_apply, conj_trivial]
  split_ifs <;> ring

/-- Tail-series identity `‖x - ell2TruncProj l x‖ ^ 2 = ∑' k, (x (k + l)) ^ 2`. -/
theorem norm_sub_ell2TruncProj_sq (l : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖x - ell2TruncProj l x‖ ^ 2 = ∑' k : ℕ, (x (k + l)) ^ 2 := by
  have hsum := lp.hasSum_norm (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (x - ell2TruncProj l x)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hsum
  rw [← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add l]
  have hhead : ∑ k ∈ Finset.range l, ((x - ell2TruncProj l x) k) ^ 2 = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by rw [Finset.mem_range] at hk; simp [hk]
  rw [hhead, zero_add]
  exact tsum_congr fun k ↦ by have hge : ¬ (k + l < l) := (by omega); simp [hge]

/-- Strong convergence `ell2TruncProj l x → x` as `l → ∞` for every `x : lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem tendsto_ell2TruncProj (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Tendsto (fun l ↦ ell2TruncProj l x) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have htail_sq : Tendsto (fun l : ℕ ↦ ‖x - ell2TruncProj l x‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [norm_sub_ell2TruncProj_sq]
    exact tendsto_sum_nat_add fun k ↦ (x k) ^ 2
  have hsqrt : Tendsto (fun l : ℕ ↦ √(‖x - ell2TruncProj l x‖ ^ 2)) atTop (𝓝 0) := by
    have h0 : √(0 : ℝ) = 0 := Real.sqrt_zero
    rw [← h0]; exact (Real.continuous_sqrt.tendsto 0).comp htail_sq
  exact hsqrt.congr fun l ↦ by rw [Real.sqrt_sq (norm_nonneg _), norm_sub_rev]

/-- **Continuous convergence of `ell2TruncProj (d n)` to the identity** whenever `d n → ∞`:
if `u n → x` in `lp (fun _ : ℕ ↦ ℝ) 2`, then `ell2TruncProj (d n) (u n) → x`. -/
theorem tendsto_ell2TruncProj_comp_of_tendsto {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) (u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2)
    (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n ↦ ell2TruncProj (d n) (u n)) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound (n : ℕ) :
      ‖ell2TruncProj (d n) (u n) - x‖ ≤ ‖u n - x‖ + ‖ell2TruncProj (d n) x - x‖ := by
    calc
      ‖ell2TruncProj (d n) (u n) - x‖
          = ‖ell2TruncProj (d n) (u n - x) + (ell2TruncProj (d n) x - x)‖ := by
            rw [map_sub]; abel_nf
      _ ≤ ‖ell2TruncProj (d n) (u n - x)‖ + ‖ell2TruncProj (d n) x - x‖ := norm_add_le _ _
      _ ≤ ‖u n - x‖ + ‖ell2TruncProj (d n) x - x‖ :=
            add_le_add (norm_ell2TruncProj_le (d n) (u n - x)) le_rfl
  have hlim_sum :
      Tendsto (fun n ↦ ‖u n - x‖ + ‖ell2TruncProj (d n) x - x‖) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hu).add
      ((tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_ell2TruncProj x)).comp hd)
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim_sum

/-- **Finite-dimensional Gaussian marginal**: pushing `hilbertGaussian 0 (covKernelOp Γ hΓ)`
forward by `ell2CoordProj l` yields the centered `l`-dimensional multivariate Gaussian law
`multivariateGaussian 0 (Matrix.of fun i j : Fin l ↦ Γ i.1 j.1)`. -/
theorem map_ell2CoordProj_hilbertGaussian_covKernelOp (Γ : ℕ → ℕ → ℝ)
    (hΓ : IsTraceClassCovarianceKernel Γ) (l : ℕ) :
    (hilbertGaussian 0 (covKernelOp Γ hΓ)).map (ell2CoordProj l) =
      multivariateGaussian 0 (Matrix.of fun i j : Fin l ↦ Γ i.1 j.1) := by
  let S : Matrix (Fin l) (Fin l) ℝ := Matrix.of fun i j : Fin l ↦ Γ i.1 j.1
  have hS_psd : S.PosSemidef := by
    refine ⟨?_, fun v ↦ ?_⟩
    · ext i j; simp [S, hΓ.symm j.1 i.1]
    · simp only [star_trivial, S, Matrix.of_apply]
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      have hinner_v :
          (∑ i : Fin l, v.sum fun j xj ↦ v i * Γ i.1 j.1 * xj) =
            ∑ i : Fin l, ∑ j : Fin l, v i * Γ i.1 j.1 * v j :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      rw [hinner_v]
      let c : ℕ → ℝ := fun k ↦ if hk : k < l then v ⟨k, hk⟩ else 0
      have hq := hΓ.quadForm_nonneg (Finset.range l) c
      rw [← Fin.sum_univ_eq_sum_range] at hq
      have heq :
          (∑ i : Fin l, ∑ j : Fin l, v i * Γ i.1 j.1 * v j) =
            ∑ i : Fin l, ∑ j ∈ Finset.range l, c i.1 * c j * Γ i.1 j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [c, i.2, j.2, ↓reduceDIte]; ring
      rwa [heq]
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hchar_proj :
      charFun ((hilbertGaussian 0 (covKernelOp Γ hΓ)).map (ell2CoordProj l)) t =
        charFun (hilbertGaussian 0 (covKernelOp Γ hΓ)) ((ell2CoordProj l).adjoint t) := by
    rw [charFun_apply, charFun_apply,
      integral_map (ell2CoordProj l).continuous.measurable.aemeasurable (by fun_prop)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [← ContinuousLinearMap.adjoint_inner_right]
  rw [hchar_proj, charFun_hilbertGaussian 0 (isPositive_covKernelOp Γ hΓ)
    (covKernelOp_mem_traceClass Γ hΓ), charFun_multivariateGaussian hS_psd]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 2
  have hadj : (ell2CoordProj l).adjoint t = ell2CoordEmbed l t := by
    apply ext_inner_left ℝ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right]
    have h1 := lp.hasSum_inner (𝕜 := ℝ) (G := fun _ : ℕ ↦ ℝ) x (ell2CoordEmbed l t)
    have hfin :
        (∑ i : Fin l, ⟪x i.1, ell2CoordEmbed l t i.1⟫) =
          ∑ k ∈ Finset.range l, ⟪x k, ell2CoordEmbed l t k⟫ :=
      Fin.sum_univ_eq_sum_range (fun k ↦ ⟪x k, ell2CoordEmbed l t k⟫) l
    rw [← h1.tsum_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      tsum_eq_sum (s := Finset.range l) fun k hk ↦ by rw [Finset.mem_range] at hk; simp [hk],
      ← hfin]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [i.2, RCLike.inner_apply, conj_trivial]
  have hinner_eq :
      ⟪covKernelOp Γ hΓ ((ell2CoordProj l).adjoint t), (ell2CoordProj l).adjoint t⟫ =
        t.ofLp ⬝ᵥ S.mulVec t.ofLp := by
    rw [hadj]
    have hsum_t : ell2CoordEmbed l t =
        ∑ i : Fin l, t i • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 (1 : ℝ) := by
      change ∑ i : Fin l, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 (t i) = _
      exact Finset.sum_congr rfl fun i _ ↦ by
        simpa using lp.single_smul (E := fun _ : ℕ ↦ ℝ) 2 i.1 (t i) (1 : ℝ)
    rw [hsum_t, map_sum, sum_inner]
    have h1 :
        (∑ i : Fin l, ⟪covKernelOp Γ hΓ (t i • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 (1 : ℝ)),
          ∑ j : Fin l, t j • lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.1 (1 : ℝ)⟫) =
          ∑ i : Fin l, ∑ j : Fin l, t i * t j * Γ i.1 j.1 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right, inner_covKernelOp_single]; ring
    have h2 : t.ofLp ⬝ᵥ S.mulVec t.ofLp = ∑ i : Fin l, ∑ j : Fin l, t i * t j * Γ i.1 j.1 := by
      rw [dotProduct]
      simp_rw [Matrix.mulVec, dotProduct, S, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2]
  simp [hinner_eq]

end TruncationOperators

/-! ### Section 2: Multivariate Lindeberg--Feller CLT and triangular-array CLT in `ℓ²` -/

section ArrayCLT

/-- **Multivariate Lindeberg--Feller CLT for rowwise i.i.d. arrays in `EuclideanSpace ℝ (Fin l)`**:
if for each `n`, `Y n 0, ..., Y n (n - 1)` are mutually independent and identically distributed
with `MemLp (Y n 0) 2 (P n)`, zero mean, entrywise covariance converging to
`S : Matrix (Fin l) (Fin l) ℝ`, and rational Lindeberg condition
`∫_{q √n < ‖Y n 0‖} ‖Y n 0‖ ^ 2 ∂P n → 0` for all `q ∈ ℚ_{>0}`, then `S.PosSemidef` and
`(√n)⁻¹ • ∑ i ∈ Finset.range n, Y n i` converges in distribution to `multivariateGaussian 0 S`. -/
theorem tendstoInDistribution_multivariate_of_array {l : ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Y : (n : ℕ) → ℕ → Ω n → EuclideanSpace ℝ (Fin l)}
    {S : Matrix (Fin l) (Fin l) ℝ}
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (Y n)) (P n))
    (hident : ∀ n, ∀ i < n, IdentDistrib (Y n i) (Y n 0) (P n) (P n))
    (hmem2 : ∀ n, MemLp (Y n 0) 2 (P n))
    (hmean : ∀ n, ∫ ω, Y n 0 ω ∂P n = 0)
    (hcov : ∀ a b : Fin l,
      Tendsto (fun n ↦ ∫ ω, Y n 0 ω a * Y n 0 ω b ∂P n) atTop (𝓝 (S a b)))
    (hlind : ∀ q : ℚ, 0 < q →
      Tendsto (fun n ↦ ∫ ω in {ω | (q : ℝ) * Real.sqrt (n : ℝ) < ‖Y n 0 ω‖},
        ‖Y n 0 ω‖ ^ 2 ∂P n) atTop (𝓝 0)) :
    S.PosSemidef ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Y n i ω)
        atTop id P (multivariateGaussian 0 S) := by
  have hS_psd : S.PosSemidef := by
    refine ⟨?_, fun v ↦ ?_⟩
    · ext a b
      have hsym : S a b = S b a := tendsto_nhds_unique (hcov a b)
        ((hcov b a).congr fun n ↦ integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _))
      exact hsym.symm
    · have hlim :
          Tendsto (fun n ↦ ∫ ω, (∑ a : Fin l, v a * Y n 0 ω a) ^ 2 ∂P n) atTop
            (𝓝 (∑ a : Fin l, ∑ b : Fin l, v a * (S a b * v b))) := by
        have heq (n : ℕ) :
            ∫ ω, (∑ a : Fin l, v a * Y n 0 ω a) ^ 2 ∂P n =
              ∑ a : Fin l, ∑ b : Fin l, v a * (v b * ∫ ω, Y n 0 ω a * Y n 0 ω b ∂P n) := by
          have hint (a b : Fin l) :
              Integrable (fun ω ↦ v a * (v b * (Y n 0 ω a * Y n 0 ω b))) (P n) :=
            (((EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' (hmem2 n)).integrable_mul
              ((EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' (hmem2 n))).const_mul (v a * v b)
              |>.congr (.of_forall fun ω ↦ by
                simp only [Pi.mul_apply, Function.comp_apply, EuclideanSpace.proj,
                  PiLp.proj_apply]
                ring)
          have hinner (a : Fin l) :
              (∑ b : Fin l, v a * (v b * ∫ ω, Y n 0 ω a * Y n 0 ω b ∂P n)) =
                ∫ ω, ∑ b : Fin l, v a * (v b * (Y n 0 ω a * Y n 0 ω b)) ∂P n := by
            simp_rw [← integral_const_mul]
            exact (integral_finsetSum Finset.univ fun b _ ↦ hint a b).symm
          simp_rw [hinner]
          rw [← integral_finsetSum Finset.univ fun a _ ↦
            integrable_finsetSum Finset.univ fun b _ ↦ hint a b]
          refine integral_congr_ae (.of_forall fun ω ↦ ?_)
          dsimp only
          rw [sq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
        simp_rw [heq]
        refine tendsto_finsetSum Finset.univ fun a _ ↦ tendsto_finsetSum Finset.univ fun b _ ↦ ?_
        simpa [mul_assoc, mul_left_comm, mul_comm] using (hcov a b).const_mul (v a * v b)
      simp only [star_trivial]
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      have hinner_v :
          (∑ i : Fin l, v.sum fun j xj ↦ v i * S i j * xj) =
            ∑ a : Fin l, ∑ b : Fin l, v a * (S a b * v b) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hinner_v]
      have hnonneg : 0 ≤ ∑ a : Fin l, ∑ b : Fin l, v a * (S a b * v b) :=
        ge_of_tendsto' hlim fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      simpa only [mul_assoc] using hnonneg
  refine ⟨hS_psd, ?_⟩
  have hmeas_sum (n : ℕ) :
      AEMeasurable (fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Y n i ω) (P n) :=
    (Finset.aemeasurable_fun_sum (Finset.range n) fun i hi ↦
      (hident n i (Finset.mem_range.mp hi)).aemeasurable_fst).const_smul (Real.sqrt (n : ℝ))⁻¹
  refine TendstoInDistribution.of_tendsto_charFun hmeas_sum aemeasurable_id fun t ↦ ?_
  by_cases ht0 : t = 0
  · subst ht0
    simp
  have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  let Z : (n : ℕ) → ℕ → Ω n → ℝ := fun n i ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ⟪t, Y n i ω⟫
  have hZ_ident (n : ℕ) {i : ℕ} (hi : i < n) : IdentDistrib (Z n i) (Z n 0) (P n) (P n) :=
    (hident n i hi).comp (measurable_const.mul (innerSL ℝ t).measurable)
  have hZ0_mem2 (n : ℕ) : MemLp (Z n 0) 2 (P n) :=
    ((innerSL ℝ t).comp_memLp' (hmem2 n)).const_mul (Real.sqrt (n : ℝ))⁻¹
  have hZ_mem2 (n : ℕ) {i : ℕ} (hi : i < n) : MemLp (Z n i) 2 (P n) :=
    (hZ_ident n hi).memLp_iff.mpr (hZ0_mem2 n)
  have hZ_mean (n : ℕ) {i : ℕ} (hi : i < n) : ∫ ω, Z n i ω ∂P n = 0 := by
    rw [(hZ_ident n hi).integral_eq]
    dsimp only [Z]
    rw [integral_const_mul]
    simp_rw [← innerSL_apply_apply ℝ t]
    rw [(innerSL ℝ t).integral_comp_comm ((hmem2 n).integrable one_le_two), hmean n,
      map_zero, mul_zero]
  have hZ_lind : IsLindebergArray Z (fun n ↦ n) P := by
    rw [isLindebergArray_iff]
    refine ⟨fun n i hi ↦ hZ_mem2 n hi, fun ε hε ↦ ?_⟩
    obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn (show 0 < ε / ‖t‖ by positivity)
    have hq_rat : (0 : ℚ) < q := Rat.cast_pos.mp hq_pos
    have hq_mul : (q : ℝ) * ‖t‖ ≤ ε := (lt_div_iff₀ ht_pos).mp hq_lt |>.le
    have hdom : Tendsto (fun n ↦ ‖t‖ ^ 2 *
        ∫ ω in {ω | (q : ℝ) * Real.sqrt (n : ℝ) < ‖Y n 0 ω‖}, ‖Y n 0 ω‖ ^ 2 ∂P n) atTop (𝓝 0) := by
      simpa using (hlind q hq_rat).const_mul (‖t‖ ^ 2)
    refine squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun n ↦ ?_) hdom
    by_cases hn0 : n = 0
    · subst hn0
      simp only [Finset.range_zero, Finset.sum_empty]
      positivity
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))
    have hterm (i : ℕ) (hi : i ∈ Finset.range n) :
        (∫ ω in {ω | ε < |Z n i ω|}, Z n i ω ^ 2 ∂P n) =
          (n : ℝ)⁻¹ * ∫ ω in {ω | ε * Real.sqrt (n : ℝ) < |⟪t, Y n 0 ω⟫|},
            ⟪t, Y n 0 ω⟫ ^ 2 ∂P n := by
      have hid := hZ_ident n (Finset.mem_range.mp hi)
      have hset_eq :
          ∫ ω in {ω | ε < |Z n i ω|}, Z n i ω ^ 2 ∂P n =
            ∫ ω in {ω | ε < |Z n 0 ω|}, Z n 0 ω ^ 2 ∂P n := by
        have hs : MeasurableSet {x : ℝ | ε < |x|} :=
          (isOpen_lt continuous_const continuous_abs).measurableSet
        have hi_map :
            ∫ ω in {ω | ε < |Z n i ω|}, Z n i ω ^ 2 ∂P n =
              ∫ x in {x : ℝ | ε < |x|}, x ^ 2 ∂((P n).map (Z n i)) :=
          (setIntegral_map (f := fun x : ℝ ↦ x ^ 2) hs (by fun_prop)
            (hZ_mem2 n (Finset.mem_range.mp hi)).aemeasurable).symm
        rw [hi_map, hid.map_eq,
          setIntegral_map (f := fun x : ℝ ↦ x ^ 2) hs (by fun_prop) (hZ0_mem2 n).aemeasurable]
        rfl
      rw [hset_eq]
      have hset0 : {ω | ε < |Z n 0 ω|} = {ω | ε * Real.sqrt (n : ℝ) < |⟪t, Y n 0 ω⟫|} := by
        ext ω
        dsimp only [Z, mem_ofPred_eq]
        rw [abs_mul, abs_inv, abs_of_nonneg hsqrt_pos.le, inv_mul_eq_div, lt_div_iff₀ hsqrt_pos]
      rw [hset0]
      have hsq0 : (fun ω ↦ Z n 0 ω ^ 2) = fun ω ↦ (n : ℝ)⁻¹ * ⟪t, Y n 0 ω⟫ ^ 2 := by
        ext ω
        dsimp only [Z]
        rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      simp_rw [hsq0, integral_const_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn0), one_mul]
    have hsub : {ω | ε * Real.sqrt (n : ℝ) < |⟪t, Y n 0 ω⟫|} ⊆
        {ω | (q : ℝ) * Real.sqrt (n : ℝ) < ‖Y n 0 ω‖} := by
      intro ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      have hcs : |⟪t, Y n 0 ω⟫| ≤ ‖t‖ * ‖Y n 0 ω‖ := abs_real_inner_le_norm t (Y n 0 ω)
      have h1 : (q : ℝ) * ‖t‖ * Real.sqrt (n : ℝ) ≤ ε * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_right hq_mul hsqrt_pos.le
      nlinarith
    have hint_t : Integrable (fun ω ↦ ⟪t, Y n 0 ω⟫ ^ 2) (P n) :=
      ((innerSL ℝ t).comp_memLp' (hmem2 n)).integrable_sq
    have hint_maj : Integrable (fun ω ↦ ‖t‖ ^ 2 * ‖Y n 0 ω‖ ^ 2) (P n) :=
      (hmem2 n).norm.integrable_sq.const_mul (‖t‖ ^ 2)
    calc
      ∫ ω in {ω | ε * Real.sqrt (n : ℝ) < |⟪t, Y n 0 ω⟫|}, ⟪t, Y n 0 ω⟫ ^ 2 ∂P n
          ≤ ∫ ω in {ω | (q : ℝ) * Real.sqrt (n : ℝ) < ‖Y n 0 ω‖}, ⟪t, Y n 0 ω⟫ ^ 2 ∂P n :=
            setIntegral_mono_set hint_t.integrableOn (.of_forall fun _ ↦ sq_nonneg _)
              (.of_forall hsub)
      _ ≤ ∫ ω in {ω | (q : ℝ) * Real.sqrt (n : ℝ) < ‖Y n 0 ω‖}, ‖t‖ ^ 2 * ‖Y n 0 ω‖ ^ 2 ∂P n := by
            refine setIntegral_mono_ae hint_t.integrableOn hint_maj.integrableOn
              (.of_forall fun ω ↦ ?_)
            have hcs := abs_real_inner_le_norm t (Y n 0 ω)
            have hcs_sq : ⟪t, Y n 0 ω⟫ ^ 2 ≤ (‖t‖ * ‖Y n 0 ω‖) ^ 2 := by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
            linarith [show (‖t‖ * ‖Y n 0 ω‖) ^ 2 = ‖t‖ ^ 2 * ‖Y n 0 ω‖ ^ 2 by ring]
      _ = ‖t‖ ^ 2 * ∫ ω in {ω | (q : ℝ) * Real.sqrt (n : ℝ) < ‖Y n 0 ω‖}, ‖Y n 0 ω‖ ^ 2 ∂P n :=
            integral_const_mul _ _
  have hinner_quad : ⟪S.toEuclideanLin t, t⟫ = ∑ a : Fin l, ∑ b : Fin l, t a * S a b * t b := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [star_trivial]
    have hmv (a : Fin l) : (S.toEuclideanLin t).ofLp a = ∑ b : Fin l, S a b * t b := rfl
    simp_rw [hmv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hv_nonneg : 0 ≤ ⟪S.toEuclideanLin t, t⟫ := by
    rw [hinner_quad]
    have hq := hS_psd.2 (Finsupp.equivFunOnFinite.symm t.ofLp)
    simp only [star_trivial] at hq
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hq
    have hinner_t :
        (∑ i : Fin l, (Finsupp.equivFunOnFinite.symm t.ofLp).sum fun j xj ↦
          (Finsupp.equivFunOnFinite.symm t.ofLp) i * S i j * xj) =
          ∑ a : Fin l, ∑ b : Fin l, t a * S a b * t b :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; rfl
    rwa [hinner_t] at hq
  let v : ℝ≥0 := ⟨⟪S.toEuclideanLin t, t⟫, hv_nonneg⟩
  have hvar :
      Tendsto (fun n ↦ ∑ i ∈ Finset.range n, ∫ ω, Z n i ω ^ 2 ∂P n) atTop (𝓝 (v : ℝ)) := by
    have hlim_quad :
        Tendsto (fun n ↦ ∫ ω, ⟪t, Y n 0 ω⟫ ^ 2 ∂P n) atTop (𝓝 (v : ℝ)) := by
      change Tendsto (fun n ↦ ∫ ω, ⟪t, Y n 0 ω⟫ ^ 2 ∂P n) atTop (𝓝 ⟪S.toEuclideanLin t, t⟫)
      rw [hinner_quad]
      have heq (n : ℕ) :
          ∫ ω, ⟪t, Y n 0 ω⟫ ^ 2 ∂P n =
            ∑ a : Fin l, ∑ b : Fin l, t a * t b * ∫ ω, Y n 0 ω a * Y n 0 ω b ∂P n := by
        have hint (a b : Fin l) :
            Integrable (fun ω ↦ t a * t b * (Y n 0 ω a * Y n 0 ω b)) (P n) :=
          (((EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' (hmem2 n)).integrable_mul
            ((EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' (hmem2 n))).const_mul (t a * t b)
        have hinner (a : Fin l) :
            (∑ b : Fin l, t a * t b * ∫ ω, Y n 0 ω a * Y n 0 ω b ∂P n) =
              ∫ ω, ∑ b : Fin l, t a * t b * (Y n 0 ω a * Y n 0 ω b) ∂P n := by
          simp_rw [← integral_const_mul]
          exact (integral_finsetSum Finset.univ fun b _ ↦ hint a b).symm
        simp_rw [hinner]
        rw [← integral_finsetSum Finset.univ fun a _ ↦
          integrable_finsetSum Finset.univ fun b _ ↦ hint a b]
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        have hdot : ⟪t, Y n 0 ω⟫ = ∑ a : Fin l, t a * Y n 0 ω a := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          simp [star_trivial, mul_comm]
        simp_rw [hdot, sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      simp_rw [heq]
      refine tendsto_finsetSum Finset.univ fun a _ ↦ tendsto_finsetSum Finset.univ fun b _ ↦ ?_
      simpa [mul_assoc, mul_left_comm, mul_comm] using (hcov a b).const_mul (t a * t b)
    refine hlim_quad.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hterm (i : ℕ) (hi : i ∈ Finset.range n) :
        (∫ ω, Z n i ω ^ 2 ∂P n) = (n : ℝ)⁻¹ * ∫ ω, ⟪t, Y n 0 ω⟫ ^ 2 ∂P n := by
      have hid :=
        ((hZ_ident n (Finset.mem_range.mp hi)).comp (measurable_id.pow_const 2)).integral_eq
      simp only [Function.comp_apply, id_eq] at hid
      have hsq0 : (fun ω ↦ Z n 0 ω ^ 2) = fun ω ↦ (n : ℝ)⁻¹ * ⟪t, Y n 0 ω⟫ ^ 2 := by
        ext ω; dsimp only [Z]; rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      rw [hid]; simp_rw [hsq0, integral_const_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
  have hZ_indep (n : ℕ) : iIndepFun ((Finset.range n).restrict (Z n)) (P n) :=
    (hindep n).comp (fun (_ : Finset.range n) (y : EuclideanSpace ℝ (Fin l)) ↦
      (Real.sqrt (n : ℝ))⁻¹ * ⟪t, y⟫) (fun _ ↦ measurable_const.mul (innerSL ℝ t).measurable)
  have h1d := hZ_lind.tendsto_charFun_sum_exp hZ_indep (fun n i hi ↦ hZ_mean n hi) hvar 1
  have hchar_eq (n : ℕ) :
      charFun ((P n).map (fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Y n i ω)) t =
        charFun ((P n).map (fun ω ↦ ∑ i ∈ Finset.range n, Z n i ω)) 1 := by
    have hZ_sum_meas : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range n, Z n i ω) (P n) :=
      Finset.aemeasurable_fun_sum (Finset.range n) fun i hi ↦
        (hZ_mem2 n (Finset.mem_range.mp hi)).aemeasurable
    rw [charFun_apply, charFun_apply_real,
      integral_map (hmeas_sum n) (by fun_prop), integral_map hZ_sum_meas (by fun_prop)]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only [Z]
    rw [inner_smul_left, sum_inner, RCLike.conj_to_real, Finset.mul_sum]
    push_cast
    simp [real_inner_comm]
  simp_rw [hchar_eq]
  rw [Measure.map_id, charFun_multivariateGaussian hS_psd]
  have hdot_eq : (v : ℝ) = t.ofLp ⬝ᵥ S.mulVec t.ofLp := by
    change ⟪S.toEuclideanLin t, t⟫ = t.ofLp ⬝ᵥ S.mulVec t.ofLp
    rw [hinner_quad, dotProduct]
    simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  simpa [hdot_eq, integral_id_multivariateGaussian, neg_div] using h1d

private lemma integral_row_sum_coord_sq {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {Z₀ : ℕ → Ω₀ → lp (fun _ : ℕ ↦ ℝ) 2} {n : ℕ} (hn : 1 ≤ n)
    (hindep : iIndepFun ((Finset.range n).restrict Z₀) P₀)
    (hident : ∀ i < n, IdentDistrib (Z₀ i) (Z₀ 0) P₀ P₀)
    (hmem2 : ∀ k, MemLp (fun ω ↦ Z₀ 0 ω k) 2 P₀)
    (hmean : ∀ k, ∫ ω, Z₀ 0 ω k ∂P₀ = 0) (k : ℕ) :
    ∫ ω, (((Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Z₀ i ω) k) ^ 2 ∂P₀ =
      ∫ ω, (Z₀ 0 ω k) ^ 2 ∂P₀ := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hk_mem (i : ℕ) (hi : i < n) : MemLp (fun ω ↦ Z₀ i ω k) 2 P₀ :=
    ((hident i hi).comp (PaperLib.lp.measurable_eval k)).memLp_iff.mpr (hmem2 k)
  have hk_mean (i : ℕ) (hi : i < n) : ∫ ω, Z₀ i ω k ∂P₀ = 0 :=
    ((hident i hi).comp (PaperLib.lp.measurable_eval k)).integral_eq.trans (hmean k)
  have hval (ω : Ω₀) :
      (((Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Z₀ i ω) k) ^ 2 =
        (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, Z₀ i ω k) ^ 2 := by
    have hcoord :
        ((Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Z₀ i ω) k =
          (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, Z₀ i ω k := by
      change (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k)
        ((Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Z₀ i ω) = _
      simp only [map_smul, map_sum, smul_eq_mul]; rfl
    rw [hcoord, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  simp_rw [hval, integral_const_mul]
  have hsum_sq :
      ∫ ω, (∑ i ∈ Finset.range n, Z₀ i ω k) ^ 2 ∂P₀ =
        ∑ i ∈ Finset.range n, ∫ ω, (Z₀ i ω k) ^ 2 ∂P₀ := by
    have hint (i j : ℕ) (hi : i ∈ Finset.range n) (hj : j ∈ Finset.range n) :
        Integrable (fun ω ↦ Z₀ i ω k * Z₀ j ω k) P₀ :=
      (hk_mem i (Finset.mem_range.mp hi)).integrable_mul (hk_mem j (Finset.mem_range.mp hj))
    have hdbl :
        (fun ω ↦ (∑ i ∈ Finset.range n, Z₀ i ω k) ^ 2) =
          fun ω ↦ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, Z₀ i ω k * Z₀ j ω k := by
      ext ω; rw [sq, Finset.sum_mul_sum]
    rw [hdbl, integral_finsetSum (Finset.range n) fun i hi ↦
      integrable_finsetSum (Finset.range n) fun j hj ↦ hint i j hi hj]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_finsetSum (Finset.range n) fun j hj ↦ hint i j hi hj,
      Finset.sum_eq_single i _ (fun hni ↦ absurd hi hni)]
    · simp only [sq]
    · intro j hj hij
      have hind_ij : IndepFun (fun ω ↦ Z₀ i ω k) (fun ω ↦ Z₀ j ω k) P₀ :=
        (hindep.comp (fun (_ : Finset.range n) (x : lp (fun _ : ℕ ↦ ℝ) 2) ↦ x k)
          (fun _ ↦ PaperLib.lp.measurable_eval k)).indepFun (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)
          (fun h ↦ hij (Subtype.ext_iff.mp h).symm)
      rw [IndepFun.integral_fun_mul_eq_mul_integral hind_ij
        (hk_mem i (Finset.mem_range.mp hi)).aestronglyMeasurable
        (hk_mem j (Finset.mem_range.mp hj)).aestronglyMeasurable,
        hk_mean i (Finset.mem_range.mp hi), zero_mul]
  rw [hsum_sq]
  have hid_sq (i : ℕ) (hi : i ∈ Finset.range n) :
      ∫ ω, (Z₀ i ω k) ^ 2 ∂P₀ = ∫ ω, (Z₀ 0 ω k) ^ 2 ∂P₀ :=
    ((hident i (Finset.mem_range.mp hi)).comp
      ((measurable_id.pow_const 2).comp (PaperLib.lp.measurable_eval k))).integral_eq
  rw [Finset.sum_congr rfl hid_sq, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]

private lemma memLp_row_sum_coord {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {Z₀ : ℕ → Ω₀ → lp (fun _ : ℕ ↦ ℝ) 2} {n : ℕ}
    (hident : ∀ i < n, IdentDistrib (Z₀ i) (Z₀ 0) P₀ P₀)
    (hmem2 : ∀ m, MemLp (fun ω ↦ Z₀ 0 ω m) 2 P₀) (m : ℕ) :
    MemLp (fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, Z₀ i ω m) 2 P₀ := by
  have hgen : ∀ s : Finset ℕ, (∀ i ∈ s, i < n) → MemLp (fun ω ↦ ∑ i ∈ s, Z₀ i ω m) 2 P₀ := by
    intro s
    induction s using Finset.induction with
    | empty => intro _; simp
    | insert a s ha ih =>
        intro hs
        have h_eq : (fun ω ↦ ∑ i ∈ insert a s, Z₀ i ω m) =
            fun ω ↦ Z₀ a ω m + ∑ i ∈ s, Z₀ i ω m := funext fun _ ↦ Finset.sum_insert ha
        rw [h_eq]
        exact (((hident a (hs a (Finset.mem_insert_self a s))).comp
          (PaperLib.lp.measurable_eval m)).memLp_iff.mpr (hmem2 m)).add
          (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
  exact (hgen (Finset.range n) fun _ hi ↦ Finset.mem_range.mp hi).const_mul _

/-- **Triangular-array central limit theorem in `ℓ²` (`[0, ∞]` trace-limsup form)**:
for rowwise i.i.d. centered random variables `Z n 0, ..., Z n (n - 1)` in
`lp (fun _ : ℕ ↦ ℝ) 2` satisfying coordinatewise second-moment convergence `Γ_n(k, l) → Γ(k, l)`,
`limsup_{n → ∞} ∑' k, ENNReal.ofReal (Γ_n(k, k)) ≤ ENNReal.ofReal (∑' k, Γ(k, k))` with
`Summable (fun k ↦ Γ k k)`, and finite-dimensional rational Lindeberg conditions for every
`l : ℕ`, `Γ` is a trace-class covariance kernel and `(Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, Z n i`
converges in distribution to `hilbertGaussian 0 (covKernelOp Γ hΓ)`. -/
theorem tendstoInDistribution_ell2_of_array
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Z : (n : ℕ) → ℕ → Ω n → lp (fun _ : ℕ ↦ ℝ) 2}
    {Γ : ℕ → ℕ → ℝ}
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (Z n)) (P n))
    (hident : ∀ n, ∀ i < n, IdentDistrib (Z n i) (Z n 0) (P n) (P n))
    (hZ_meas : ∀ n i, Measurable (Z n i))
    (hcoord_mem2 : ∀ n k, MemLp (fun ω ↦ Z n 0 ω k) 2 (P n))
    (hcoord_mean : ∀ n k, ∫ ω, Z n 0 ω k ∂P n = 0)
    (hcov : ∀ k l,
      Tendsto (fun n ↦ ∫ ω, Z n 0 ω k * Z n 0 ω l ∂P n) atTop (𝓝 (Γ k l)))
    (hdiag_sum : Summable (fun k ↦ Γ k k))
    (htrace_limsup :
      Filter.limsup (fun n ↦ ∑' k : ℕ, ENNReal.ofReal (∫ ω, (Z n 0 ω k) ^ 2 ∂P n)) atTop ≤
        ENNReal.ofReal (∑' k : ℕ, Γ k k))
    (hlind : ∀ l : ℕ, ∀ q : ℚ, 0 < q →
      Tendsto (fun n ↦ ∫ ω in {ω | (q : ℝ) * Real.sqrt (n : ℝ) < ‖ell2CoordProj l (Z n 0 ω)‖},
        ‖ell2CoordProj l (Z n 0 ω)‖ ^ 2 ∂P n) atTop (𝓝 0)) :
    ∃ hΓ : IsTraceClassCovarianceKernel Γ,
      TendstoInDistribution (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Z n i ω)
        atTop id P (hilbertGaussian 0 (covKernelOp Γ hΓ)) := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num)
  have hΓ : IsTraceClassCovarianceKernel Γ := by
    rw [isTraceClassCovarianceKernel_iff]
    refine ⟨fun k l ↦ ?_, fun s c ↦ ?_, hdiag_sum⟩
    · exact tendsto_nhds_unique (hcov k l)
        ((hcov l k).congr fun n ↦ integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _))
    have hlim :
        Tendsto (fun n ↦ ∫ ω, (∑ k ∈ s, c k * Z n 0 ω k) ^ 2 ∂P n) atTop
          (𝓝 (∑ k ∈ s, ∑ l ∈ s, c k * c l * Γ k l)) := by
      have heq (n : ℕ) :
          ∫ ω, (∑ k ∈ s, c k * Z n 0 ω k) ^ 2 ∂P n =
            ∑ k ∈ s, ∑ l ∈ s, c k * c l * ∫ ω, Z n 0 ω k * Z n 0 ω l ∂P n := by
        have hint (k l : ℕ) :
            Integrable (fun ω ↦ c k * c l * (Z n 0 ω k * Z n 0 ω l)) (P n) :=
          ((hcoord_mem2 n k).integrable_mul (hcoord_mem2 n l)).const_mul (c k * c l)
        have hinner (k : ℕ) :
            (∑ l ∈ s, c k * c l * ∫ ω, Z n 0 ω k * Z n 0 ω l ∂P n) =
              ∫ ω, ∑ l ∈ s, c k * c l * (Z n 0 ω k * Z n 0 ω l) ∂P n := by
          simp_rw [← integral_const_mul]
          exact (integral_finsetSum s fun l _ ↦ hint k l).symm
        simp_rw [hinner]
        rw [← integral_finsetSum s fun k _ ↦ integrable_finsetSum s fun l _ ↦ hint k l]
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        dsimp only
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      simp_rw [heq]
      exact tendsto_finsetSum s fun k _ ↦ tendsto_finsetSum s fun l _ ↦ (hcov k l).const_mul _
    exact ge_of_tendsto' hlim fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨hΓ, ?_⟩
  let S (n : ℕ) (ω : Ω n) : lp (fun _ : ℕ ↦ ℝ) 2 :=
    (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Z n i ω
  have hS_meas (n : ℕ) : Measurable (S n) := by
    rw [PaperLib.lp.measurable_iff_eval (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
    intro k
    have hev : (fun ω ↦ S n ω k) =
        fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, Z n i ω k := by
      ext ω
      change (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k) (S n ω) = _
      simp only [S, map_smul, map_sum, smul_eq_mul]
      rfl
    rw [hev]
    exact measurable_const.mul
      (Finset.measurable_sum (Finset.range n) fun i _ ↦
        (PaperLib.lp.measurable_eval k).comp (hZ_meas n i))
  have h_row (l : ℕ) :
      TendstoInDistribution (fun n ω ↦ ell2TruncProj l (S n ω)) atTop
        (ell2TruncProj l) P (hilbertGaussian 0 (covKernelOp Γ hΓ)) := by
    let Y (n i : ℕ) (ω : Ω n) : EuclideanSpace ℝ (Fin l) := ell2CoordProj l (Z n i ω)
    have hY_indep (n : ℕ) : iIndepFun ((Finset.range n).restrict (Y n)) (P n) :=
      (hindep n).comp (fun _ ↦ ell2CoordProj l) (fun _ ↦ (ell2CoordProj l).continuous.measurable)
    have hY_ident (n : ℕ) {i : ℕ} (hi : i < n) : IdentDistrib (Y n i) (Y n 0) (P n) (P n) :=
      (hident n i hi).comp (ell2CoordProj l).continuous.measurable
    have hY0_mem2 (n : ℕ) : MemLp (Y n 0) 2 (P n) := by
      refine (memLp_two_iff_integrable_sq_norm
        ((ell2CoordProj l).continuous.measurable.comp (hZ_meas n 0)).aestronglyMeasurable).mpr ?_
      have hsq : (fun x ↦ ‖((ell2CoordProj l) ∘ Z n 0) x‖ ^ 2) =
          fun ω ↦ ∑ a : Fin l, (Z n 0 ω a.1) ^ 2 := by
        ext ω
        exact norm_ell2CoordProj_sq l (Z n 0 ω)
      rw [hsq]
      exact integrable_finsetSum Finset.univ fun a _ ↦ (hcoord_mem2 n a.1).integrable_sq
    have hY0_mean (n : ℕ) : ∫ ω, Y n 0 ω ∂P n = 0 := by
      ext a
      have ha := (EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm
        ((hY0_mem2 n).integrable one_le_two)
      simpa [Y, hcoord_mean n a.1] using ha.symm
    let Sl : Matrix (Fin l) (Fin l) ℝ := Matrix.of fun a b : Fin l ↦ Γ a.1 b.1
    have hSl_conv (a b : Fin l) :
        Tendsto (fun n ↦ ∫ ω, Y n 0 ω a * Y n 0 ω b ∂P n) atTop (𝓝 (Sl a b)) := by
      simpa [Y, Sl] using hcov a.1 b.1
    have hmult := (tendstoInDistribution_multivariate_of_array hY_indep hY_ident hY0_mem2 hY0_mean
      hSl_conv (hlind l)).2
    have hcomp := hmult.continuous_comp (ell2CoordEmbed l).continuous
    have heq_lhs (n : ℕ) (ω : Ω n) :
        ell2CoordEmbed l ((Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Y n i ω) =
          ell2TruncProj l (S n ω) := by
      simp [ell2TruncProj_def, S, Y, map_smul, map_sum]
    have hlim_law :
        (multivariateGaussian 0 Sl).map (ell2CoordEmbed l) =
          (hilbertGaussian 0 (covKernelOp Γ hΓ)).map (ell2TruncProj l) := by
      rw [ell2TruncProj_def, ContinuousLinearMap.coe_comp,
        ← Measure.map_map (ell2CoordEmbed l).continuous.measurable
          (ell2CoordProj l).continuous.measurable,
        map_ell2CoordProj_hilbertGaussian_covKernelOp Γ hΓ l]
    have hlhs_congr (n : ℕ) :
        (⟨(P n).map (fun ω ↦ ell2TruncProj l (S n ω)), inferInstance⟩ :
          ProbabilityMeasure (lp (fun _ : ℕ ↦ ℝ) 2)) =
          ⟨(P n).map (fun ω ↦ ell2CoordEmbed l
            ((Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Y n i ω)), inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective
        (congrArg (P n).map (funext fun ω ↦ (heq_lhs n ω).symm))
    have hrhs_congr :
        (⟨(hilbertGaussian 0 (covKernelOp Γ hΓ)).map (ell2TruncProj l), inferInstance⟩ :
          ProbabilityMeasure (lp (fun _ : ℕ ↦ ℝ) 2)) =
          ⟨(multivariateGaussian 0 Sl).map (ell2CoordEmbed l), inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective hlim_law.symm
    exact ⟨fun n ↦ ((ell2TruncProj l).continuous.measurable.comp (hS_meas n)).aemeasurable,
      (ell2TruncProj l).continuous.measurable.aemeasurable, by
      simp_rw [hlhs_congr, hrhs_congr]; exact hcomp.tendsto⟩
  have h_col :
      TendstoInDistribution
        (fun l : ℕ ↦ (ell2TruncProj l : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2))
        atTop id (fun _ ↦ hilbertGaussian 0 (covKernelOp Γ hΓ))
        (hilbertGaussian 0 (covKernelOp Γ hΓ)) :=
    tendstoInDistribution_of_ae_tendsto
      (fun l ↦ (ell2TruncProj l).continuous.measurable.aemeasurable) aemeasurable_id
      (.of_forall fun x ↦ tendsto_ell2TruncProj x)
  let tr : ℝ := ∑' k : ℕ, Γ k k
  have htr_nonneg : 0 ≤ tr := tsum_nonneg hΓ.diag_nonneg
  have hev_trace :
      ∀ᶠ n in atTop, ∑' k : ℕ, ENNReal.ofReal (∫ ω, (Z n 0 ω k) ^ 2 ∂P n) <
        ENNReal.ofReal (tr + 1) :=
    eventually_lt_of_limsup_lt (htrace_limsup.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (show 0 < tr + 1 by linarith)).mpr (lt_add_one tr)))
  have hsum_of_lt {n : ℕ}
      (hn_tr : ∑' k : ℕ, ENNReal.ofReal (∫ ω, (Z n 0 ω k) ^ 2 ∂P n) < ENNReal.ofReal (tr + 1)) :
      Summable (fun k : ℕ ↦ ∫ ω, (Z n 0 ω k) ^ 2 ∂P n) := by
    refine summable_of_sum_le (c := tr + 1) (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      fun s ↦ ?_
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _]
    exact (_root_.sum_le_tsum s).trans hn_tr.le
  have h_tail : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun l : ℕ ↦ Filter.limsup
        (fun n ↦ (P n).real {ω | δ ≤ dist (S n ω) (ell2TruncProj l (S n ω))}) atTop)
        atTop (𝓝 0) := by
    intro δ hδ
    have h_limsup_le (l : ℕ) :
        Filter.limsup
          (fun n ↦ (P n).real {ω | δ ≤ dist (S n ω) (ell2TruncProj l (S n ω))}) atTop ≤
          (δ ^ 2)⁻¹ * ∑' k : ℕ, Γ (k + l) (k + l) := by
      have hev_markov :
          ∀ᶠ n in atTop,
            (P n).real {ω | δ ≤ dist (S n ω) (ell2TruncProj l (S n ω))} ≤
              (δ ^ 2)⁻¹ * ∑' k : ℕ, ∫ ω, (Z n 0 ω (k + l)) ^ 2 ∂P n := by
        filter_upwards [eventually_ge_atTop 1, hev_trace] with n hn1 hn_tr
        have hsum_shift : Summable (fun k : ℕ ↦ ∫ ω, (Z n 0 ω (k + l)) ^ 2 ∂P n) :=
          (summable_nat_add_iff l).mpr (hsum_of_lt hn_tr)
        have hdiff_meas : Measurable (fun ω ↦ S n ω - ell2TruncProj l (S n ω)) :=
          continuous_sub.measurable.comp ((hS_meas n).prodMk
            ((ell2TruncProj l).continuous.measurable.comp (hS_meas n)))
        have hSk_ev (k : ℕ) : (fun ω ↦ S n ω (k + l)) =
            fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, Z n i ω (k + l) := by
          ext ω
          change (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 (k + l)) (S n ω) = _
          simp only [S, map_smul, map_sum, smul_eq_mul]
          rfl
        have hSk_mem (k : ℕ) : MemLp (fun ω ↦ S n ω (k + l)) 2 (P n) := by
          rw [hSk_ev k]
          exact memLp_row_sum_coord (hident n) (hcoord_mem2 n) (k + l)
        have hterm_k (k : ℕ) :
            ∫⁻ ω, ENNReal.ofReal ((S n ω (k + l)) ^ 2) ∂P n =
              ENNReal.ofReal (∫ ω, (Z n 0 ω (k + l)) ^ 2 ∂P n) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hSk_mem k).integrable_sq
            (.of_forall fun _ ↦ sq_nonneg _),
            integral_row_sum_coord_sq hn1 (hindep n) (hident n) (hcoord_mem2 n)
              (hcoord_mean n) (k + l)]
        have hpt (ω : Ω n) :
            ENNReal.ofReal (∑' k : ℕ, (S n ω (k + l)) ^ 2) =
              ∑' k : ℕ, ENNReal.ofReal ((S n ω (k + l)) ^ 2) := by
          have h_ell2 := lp.hasSum_norm (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (S n ω)
          simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h_ell2
          exact ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
            ((summable_nat_add_iff l).mpr h_ell2.summable)
        have hae_k (k : ℕ) :
            AEMeasurable (fun ω ↦ ENNReal.ofReal ((S n ω (k + l)) ^ 2)) (P n) :=
          (ENNReal.measurable_ofReal.comp
            ((measurable_id.pow_const 2).comp
              ((PaperLib.lp.measurable_eval (k + l)).comp (hS_meas n)))).aemeasurable
        have hlin :
            ∫⁻ ω, ENNReal.ofReal (‖S n ω - ell2TruncProj l (S n ω)‖ ^ 2) ∂P n =
              ENNReal.ofReal (∑' k : ℕ, ∫ ω, (Z n 0 ω (k + l)) ^ 2 ∂P n) := by
          simp_rw [norm_sub_ell2TruncProj_sq, hpt]
          rw [lintegral_tsum hae_k]
          simp_rw [hterm_k]
          exact (ENNReal.ofReal_tsum_of_nonneg
            (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsum_shift).symm
        have hdiff_mem2 : MemLp (fun ω ↦ S n ω - ell2TruncProj l (S n ω)) 2 (P n) := by
          refine (memLp_two_iff_integrable_sq_norm hdiff_meas.aestronglyMeasurable).mpr ?_
          refine ⟨((continuous_norm.pow 2).measurable.comp hdiff_meas).aestronglyMeasurable, ?_⟩
          have hfin :
              ∫⁻ a, ‖‖S n a - ell2TruncProj l (S n a)‖ ^ 2‖ₑ ∂P n =
                ∫⁻ ω, ENNReal.ofReal (‖S n ω - ell2TruncProj l (S n ω)‖ ^ 2) ∂P n :=
            lintegral_congr fun a ↦ by
              rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
          rw [HasFiniteIntegral, hfin, hlin]
          exact ENNReal.ofReal_lt_top
        have hmarkov :=
          mul_meas_ge_le_lintegral₀
            ((hdiff_mem2.aemeasurable.norm.pow_const 2).ennreal_ofReal) (ENNReal.ofReal (δ ^ 2))
        have hsub_set :
            {ω | δ ≤ dist (S n ω) (ell2TruncProj l (S n ω))} ⊆
              {ω | ENNReal.ofReal (δ ^ 2) ≤
                ENNReal.ofReal (‖S n ω - ell2TruncProj l (S n ω)‖ ^ 2)} := by
          intro ω hω
          simp only [mem_ofPred_eq, dist_eq_norm] at hω ⊢
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hδ.le hω 2)
        have h_enn :
            ENNReal.ofReal (δ ^ 2) * (P n) {ω | δ ≤ dist (S n ω) (ell2TruncProj l (S n ω))} ≤
              ENNReal.ofReal (∑' k : ℕ, ∫ ω, (Z n 0 ω (k + l)) ^ 2 ∂P n) :=
          (mul_le_mul_of_nonneg_left (measure_mono hsub_set) zero_le).trans (hmarkov.trans_eq hlin)
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enn
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg δ),
          ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)] at h
        rwa [inv_mul_eq_div, le_div_iff₀' (sq_pos_of_pos hδ)]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let c : ℝ := (δ ^ 2)⁻¹
      have hc_pos : 0 < c := by positivity
      let η : ℝ := ε / (2 * c)
      have hη_pos : 0 < η := by positivity
      have hev_tot :
          ∀ᶠ n in atTop,
            ∑' k : ℕ, ENNReal.ofReal (∫ ω, (Z n 0 ω k) ^ 2 ∂P n) <
              ENNReal.ofReal (tr + η) := by
        have hlt : ENNReal.ofReal tr < ENNReal.ofReal (tr + η) :=
          (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (lt_add_of_pos_right tr hη_pos)
        exact eventually_lt_of_limsup_lt (htrace_limsup.trans_lt hlt)
      have hhead_lim :
          Tendsto (fun n ↦ ∑ k ∈ Finset.range l, ∫ ω, (Z n 0 ω k) ^ 2 ∂P n)
            atTop (𝓝 (∑ k ∈ Finset.range l, Γ k k)) := by
        refine tendsto_finsetSum (Finset.range l) fun k _ ↦ ?_
        simpa [sq] using hcov k k
      have hev_head :
          ∀ᶠ n in atTop,
            (∑ k ∈ Finset.range l, Γ k k) - η ≤
              ∑ k ∈ Finset.range l, ∫ ω, (Z n 0 ω k) ^ 2 ∂P n :=
        (hhead_lim.eventually (lt_mem_nhds (sub_lt_self _ hη_pos))).mono fun _ h ↦ h.le
      refine Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_eventually_le atTop
        (.of_forall fun _ ↦ measureReal_nonneg)) ?_
      filter_upwards [hev_markov, hev_trace, hev_tot, hev_head] with n hm hn_tr hn_tot hn_hd
      have hsum_n := hsum_of_lt hn_tr
      have htot_real : ∑' k : ℕ, ∫ ω, (Z n 0 ω k) ^ 2 ∂P n ≤ tr + η := by
        have h1 :
            ENNReal.ofReal (∑' k : ℕ, ∫ ω, (Z n 0 ω k) ^ 2 ∂P n) < ENNReal.ofReal (tr + η) := by
          rwa [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsum_n]
        exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp h1).le
      have hsplit_n := hsum_n.sum_add_tsum_nat_add l
      have hsplit_g := hdiag_sum.sum_add_tsum_nat_add l
      have htail_le :
          ∑' k : ℕ, ∫ ω, (Z n 0 ω (k + l)) ^ 2 ∂P n ≤
            (∑' k : ℕ, Γ (k + l) (k + l)) + 2 * η := by
        dsimp only [tr] at htot_real
        linarith
      refine hm.trans ((mul_le_mul_of_nonneg_left htail_le hc_pos.le).trans_eq ?_)
      dsimp only [c, η]
      field_simp
    refine squeeze_zero (fun l ↦ le_limsup_of_frequently_le
        (.of_forall fun _ ↦ measureReal_nonneg)
        ⟨1, eventually_map.mpr (.of_forall fun _ ↦ measureReal_le_one)⟩)
      h_limsup_le ?_
    simpa using (tendsto_sum_nat_add fun k ↦ Γ k k).const_mul ((δ ^ 2)⁻¹)
  exact tendstoInDistribution_of_approx_tendsto (fun n ↦ (hS_meas n).aemeasurable)
    (fun n l ↦ ((ell2TruncProj l).continuous.measurable.comp (hS_meas n)).aemeasurable)
    h_row h_col h_tail

/-- Real-valued trace-limsup variant of
`PaperLib.ProbabilityTheory.tendstoInDistribution_ell2_of_array` when each row has summable
coordinate variances `Summable (fun k ↦ ∫ ω, (Z n 0 ω k) ^ 2 ∂P n)` eventually bounded above as
`n → ∞`. -/
theorem tendstoInDistribution_ell2_of_array'
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Z : (n : ℕ) → ℕ → Ω n → lp (fun _ : ℕ ↦ ℝ) 2}
    {Γ : ℕ → ℕ → ℝ}
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (Z n)) (P n))
    (hident : ∀ n, ∀ i < n, IdentDistrib (Z n i) (Z n 0) (P n) (P n))
    (hZ_meas : ∀ n i, Measurable (Z n i))
    (hcoord_mem2 : ∀ n k, MemLp (fun ω ↦ Z n 0 ω k) 2 (P n))
    (hcoord_mean : ∀ n k, ∫ ω, Z n 0 ω k ∂P n = 0)
    (hcov : ∀ k l,
      Tendsto (fun n ↦ ∫ ω, Z n 0 ω k * Z n 0 ω l ∂P n) atTop (𝓝 (Γ k l)))
    (hdiag_sum : Summable (fun k ↦ Γ k k))
    (hrow_sum : ∀ n, Summable (fun k : ℕ ↦ ∫ ω, (Z n 0 ω k) ^ 2 ∂P n))
    (htrace_bdd :
      Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ∑' k : ℕ, ∫ ω, (Z n 0 ω k) ^ 2 ∂P n))
    (htrace_limsup :
      Filter.limsup (fun n ↦ ∑' k : ℕ, ∫ ω, (Z n 0 ω k) ^ 2 ∂P n) atTop ≤ ∑' k : ℕ, Γ k k)
    (hlind : ∀ l : ℕ, ∀ q : ℚ, 0 < q →
      Tendsto (fun n ↦ ∫ ω in {ω | (q : ℝ) * Real.sqrt (n : ℝ) < ‖ell2CoordProj l (Z n 0 ω)‖},
        ‖ell2CoordProj l (Z n 0 ω)‖ ^ 2 ∂P n) atTop (𝓝 0)) :
    ∃ hΓ : IsTraceClassCovarianceKernel Γ,
      TendstoInDistribution (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Z n i ω)
        atTop id P (hilbertGaussian 0 (covKernelOp Γ hΓ)) := by
  refine tendstoInDistribution_ell2_of_array hindep hident hZ_meas hcoord_mem2 hcoord_mean hcov
    hdiag_sum ?_ hlind
  have heq (n : ℕ) :
      (∑' k : ℕ, ENNReal.ofReal (∫ ω, (Z n 0 ω k) ^ 2 ∂P n)) =
        ENNReal.ofReal (∑' k : ℕ, ∫ ω, (Z n 0 ω k) ^ 2 ∂P n) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (hrow_sum n)).symm
  simp_rw [heq]
  have htr_nonneg : 0 ≤ ∑' k : ℕ, Γ k k := tsum_nonneg fun k ↦
    ge_of_tendsto' (by simpa [sq] using hcov k k) fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
  have hlt : Filter.limsup (fun n ↦ ∑' k : ℕ, ∫ ω, (Z n 0 ω k) ^ 2 ∂P n) atTop <
      (∑' k : ℕ, Γ k k) + (ε : ℝ) := htrace_limsup.trans_lt (lt_add_of_pos_right _ hε_pos)
  refine Filter.limsup_le_of_le (hf := by isBoundedDefault) ?_
  filter_upwards [eventually_lt_of_limsup_lt hlt htrace_bdd] with n hn
  exact (ENNReal.ofReal_le_ofReal hn.le).trans_eq
    ((ENNReal.ofReal_add htr_nonneg hε_pos.le).trans (by simp))

/-- **Squared-norm distributional convergence for `ℓ²` triangular arrays**: under the hypotheses
of `PaperLib.ProbabilityTheory.tendstoInDistribution_ell2_of_array`,
`‖(Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, Z n i ω‖ ^ 2` converges in distribution to
`weightedChiSqSeriesLaw (ell2CovarianceEigenvalues Γ hΓ)`. -/
theorem tendstoInDistribution_norm_sq_ell2_of_array
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Z : (n : ℕ) → ℕ → Ω n → lp (fun _ : ℕ ↦ ℝ) 2}
    {Γ : ℕ → ℕ → ℝ} (hΓ : IsTraceClassCovarianceKernel Γ)
    (hclt : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Z n i ω)
      atTop id P (hilbertGaussian 0 (covKernelOp Γ hΓ))) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ ‖(Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Z n i ω‖ ^ 2)
      atTop id P (weightedChiSqSeriesLaw (ell2CovarianceEigenvalues Γ hΓ)) := by
  have hcont := hclt.continuous_comp (g := fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ ‖x‖ ^ 2) (by fun_prop)
  have hlaw :
      (⟨(hilbertGaussian 0 (covKernelOp Γ hΓ)).map (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ ‖x‖ ^ 2),
          inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨(weightedChiSqSeriesLaw (ell2CovarianceEigenvalues Γ hΓ)).map id, inferInstance⟩ := by
    ext s _
    simp [map_norm_sq_hilbertGaussian_covKernelOp Γ hΓ, weightedChiSqSeriesLaw_def,
      natStdGaussianSeqMeasure_def, weightedChiSqSeries_def]
  exact ⟨hcont.forall_aemeasurable, aemeasurable_id, hlaw ▸ hcont.tendsto⟩

/-- **Uniform Pólya CDF convergence for `ℓ²` triangular arrays**: when `Γ ≠ 0` (equivalently
`∃ k, 0 < Γ k k`), the CDF of `‖(Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, Z n i ω‖ ^ 2` converges
uniformly on `ℝ` to `cdf (weightedChiSqSeriesLaw (ell2CovarianceEigenvalues Γ hΓ))`. -/
theorem tendsto_sSup_abs_cdf_norm_sq_ell2_of_array
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Z : (n : ℕ) → ℕ → Ω n → lp (fun _ : ℕ ↦ ℝ) 2}
    {Γ : ℕ → ℕ → ℝ} (hΓ : IsTraceClassCovarianceKernel Γ) (hΓ_ne : Γ ≠ 0)
    (hclt : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Z n i ω)
      atTop id P (hilbertGaussian 0 (covKernelOp Γ hΓ))) :
    Tendsto (fun n ↦ sSup (Set.range fun x : ℝ ↦
      |(P n).real {ω | ‖(Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Z n i ω‖ ^ 2 ≤ x} -
        cdf (weightedChiSqSeriesLaw (ell2CovarianceEigenvalues Γ hΓ)) x|))
      atTop (𝓝 0) := by
  have hpos_eig : ∃ i : ℕ, 0 < ell2CovarianceEigenvalues Γ hΓ i := by
    by_contra! hall
    have htr0 : ∑' i : ℕ, ell2CovarianceEigenvalues Γ hΓ i = 0 :=
      le_antisymm
        (Real.tsum_le_of_sum_le (ell2CovarianceEigenvalues_nonneg Γ hΓ) fun s ↦
          Finset.sum_nonpos fun i _ ↦ hall i)
        (tsum_nonneg (ell2CovarianceEigenvalues_nonneg Γ hΓ))
    rw [tsum_ell2CovarianceEigenvalues] at htr0
    apply hΓ_ne
    ext k l
    simp only [Pi.zero_apply]
    have hdiag0 : Γ k k = 0 := by
      have hle := hΓ.summable_diag.le_tsum k fun j _ ↦ hΓ.diag_nonneg j
      linarith [hΓ.diag_nonneg k]
    have hsq0 : (Γ k l) ^ 2 ≤ 0 := by
      have hcs := hΓ.sq_le_mul_diag k l
      rwa [hdiag0, zero_mul] at hcs
    exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
  have hnull : NullSingletonClass (weightedChiSqSeriesLaw (ell2CovarianceEigenvalues Γ hΓ)) :=
    nullSingletonClass_weightedChiSqSeriesLaw (ell2CovarianceEigenvalues_nonneg Γ hΓ)
      (summable_ell2CovarianceEigenvalues Γ hΓ) hpos_eig
  have hnull_map :
      NullSingletonClass ((weightedChiSqSeriesLaw (ell2CovarianceEigenvalues Γ hΓ)).map id) := by
    rwa [Measure.map_id]
  let _ := hnull_map
  have hnorm := tendstoInDistribution_norm_sq_ell2_of_array hΓ hclt
  have hpolya := (tendstoInDistribution_iff_tendsto_sSup_abs_measureReal_le_sub
    hnorm.forall_aemeasurable aemeasurable_id).mp hnorm
  refine hpolya.congr fun n ↦ ?_
  congr 1; ext x; simp [cdf_eq_real, Set.Iic_def]

/-- **I.i.d. central limit theorem in `ℓ²`**: if `(Z i)_{i ∈ ℕ}` are mutually independent,
identically distributed Borel-measurable random elements in `lp (fun _ : ℕ ↦ ℝ) 2` with
`MemLp (Z 0) 2 P` and `∫ ω, Z 0 ω ∂P = 0`, then `(Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, Z i`
converges in distribution to
`hilbertGaussian 0 (covKernelOp (fun k l ↦ ∫ ω, Z 0 ω k * Z 0 ω l ∂P) _)`. -/
theorem tendstoInDistribution_ell2_of_iid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → lp (fun _ : ℕ ↦ ℝ) 2}
    (hindep : iIndepFun Z P)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (hZ_meas : ∀ i, Measurable (Z i))
    (hmem2 : MemLp (Z 0) 2 P)
    (hmean : ∫ ω, Z 0 ω ∂P = 0) :
    ∃ hΓ : IsTraceClassCovarianceKernel (fun k l ↦ ∫ ω, Z 0 ω k * Z 0 ω l ∂P),
      TendstoInDistribution (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Z i ω)
        atTop id (fun _ ↦ P)
        (hilbertGaussian 0 (covKernelOp (fun k l ↦ ∫ ω, Z 0 ω k * Z 0 ω l ∂P) hΓ)) := by
  have hcoord_mem2 (k : ℕ) : MemLp (fun ω ↦ Z 0 ω k) 2 P :=
    (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k).comp_memLp' hmem2
  have hcoord_mean (k : ℕ) : ∫ ω, Z 0 ω k ∂P = 0 := by
    have hk := (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k).integral_comp_comm
      (hmem2.integrable one_le_two)
    change ∫ ω, (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k) (Z 0 ω) ∂P = 0
    rw [hk, hmean, map_zero]
  have hΓ0 := isTraceClassCovarianceKernel_of_memLp_two hmem2
  have hrow_sum : Summable (fun k : ℕ ↦ ∫ ω, (Z 0 ω k) ^ 2 ∂P) := by
    simpa [sq] using hΓ0.summable_diag
  refine tendstoInDistribution_ell2_of_array
    (Z := fun _ i ω ↦ Z i ω) (P := fun _ ↦ P)
    (fun n ↦ hindep.precomp (g := (Subtype.val : Finset.range n → ℕ)) Subtype.val_injective)
    (fun _ i _ ↦ hident i)
    (fun _ i ↦ hZ_meas i)
    (fun _ k ↦ hcoord_mem2 k)
    (fun _ k ↦ hcoord_mean k)
    (fun _ _ ↦ tendsto_const_nhds)
    hΓ0.summable_diag
    (by
      have heq : (∑' k : ℕ, ENNReal.ofReal (∫ ω, (Z 0 ω k) ^ 2 ∂P)) =
          ENNReal.ofReal (∑' k : ℕ, ∫ ω, (Z 0 ω k) ^ 2 ∂P) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
          hrow_sum).symm
      rw [heq, limsup_const]; simp [sq])
    (fun l q hq ↦ ?_)
  have hq_pos : 0 < (q : ℝ) := Rat.cast_pos.mpr hq
  have hdom_int : Integrable (fun ω ↦ ‖ell2CoordProj l (Z 0 ω)‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm
      ((ell2CoordProj l).continuous.measurable.comp (hZ_meas 0)).aestronglyMeasurable).mp
      ((ell2CoordProj l).comp_memLp' hmem2)
  have hpt : ∀ ω, Tendsto (fun n : ℕ ↦
      ({ω' | (q : ℝ) * Real.sqrt (n : ℝ) < ‖ell2CoordProj l (Z 0 ω')‖}).indicator
        (fun ω' ↦ ‖ell2CoordProj l (Z 0 ω')‖ ^ 2) ω) atTop (𝓝 0) := by
    intro ω
    have hsqrt : Tendsto (fun n : ℕ ↦ (q : ℝ) * Real.sqrt (n : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
      simpa [Real.sqrt_eq_rpow] using h1.const_mul_atTop hq_pos
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsqrt.eventually_ge_atTop ‖ell2CoordProj l (Z 0 ω)‖] with n hn
    have hnot : ω ∉ {ω' | (q : ℝ) * Real.sqrt (n : ℝ) < ‖ell2CoordProj l (Z 0 ω')‖} :=
      not_lt.mpr hn
    rw [Set.indicator_of_notMem hnot]
  have hs_meas (n : ℕ) :
      MeasurableSet {ω | (q : ℝ) * Real.sqrt (n : ℝ) < ‖ell2CoordProj l (Z 0 ω)‖} :=
    ((isOpen_lt continuous_const
      (continuous_norm.comp (ell2CoordProj l).continuous)).measurableSet).preimage (hZ_meas 0)
  have hlim := tendsto_integral_of_dominated_convergence
    (fun ω ↦ ‖ell2CoordProj l (Z 0 ω)‖ ^ 2)
    (fun n ↦ (hdom_int.indicator (hs_meas n)).aestronglyMeasurable)
    hdom_int
    (fun n ↦ .of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
      exact Set.indicator_le_self' (fun _ _ ↦ sq_nonneg _) _)
    (.of_forall hpt)
  rw [integral_zero] at hlim
  exact hlim.congr fun n ↦ integral_indicator (hs_meas n)

end ArrayCLT

/-! ### Section 3: Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Infinite-dimensional i.i.d. Gaussian sequence witness on `(ℕ → lp (fun _ : ℕ ↦ ℝ) 2)`
for `PaperLib.ProbabilityTheory.tendstoInDistribution_ell2_of_iid` with geometric diagonal
covariance `Γ k l = if k = l then (1 / 2) ^ k else 0`. -/
private theorem exists_ell2_iid_clt_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : ℕ → Ω → lp (fun _ : ℕ ↦ ℝ) 2)
      (Γ : ℕ → ℕ → ℝ) (hΓ : IsTraceClassCovarianceKernel Γ),
      Γ ≠ 0 ∧
      iIndepFun Z P ∧
      (∀ i, IdentDistrib (Z i) (Z 0) P P) ∧
      MemLp (Z 0) 2 P ∧
      ∫ ω, Z 0 ω ∂P = 0 ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Z i ω)
        atTop id (fun _ ↦ P) (hilbertGaussian 0 (covKernelOp Γ hΓ)) := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num)
  let Γ₀ : ℕ → ℕ → ℝ := fun k l ↦ if k = l then (1 / 2 : ℝ) ^ k else 0
  let μ₀ : Measure (lp (fun _ : ℕ ↦ ℝ) 2) :=
    hilbertGaussian 0 (covKernelOp Γ₀ isTraceClassCovarianceKernel_ite_half_pow)
  let P : Measure (ℕ → lp (fun _ : ℕ ↦ ℝ) 2) := Measure.infinitePi fun _ : ℕ ↦ μ₀
  let Z : ℕ → (ℕ → lp (fun _ : ℕ ↦ ℝ) 2) → lp (fun _ : ℕ ↦ ℝ) 2 := fun i ω ↦ ω i
  have hZ_meas (i : ℕ) : Measurable (Z i) := measurable_pi_apply i
  have hident (i : ℕ) : IdentDistrib (Z i) (Z 0) P P :=
    Measure.identDistrib_eval_infinitePi μ₀ i 0
  have heval0 : MeasurePreserving (Z 0) P μ₀ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ₀) 0
  have hmem2 : MemLp (Z 0) 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hZ_meas 0).aemeasurable).mp
      (heval0.map_eq ▸ (IsGaussian.memLp_two_id (μ := μ₀)))
  have hmean : ∫ ω, Z 0 ω ∂P = 0 := by
    have hm : ∫ x : lp (fun _ : ℕ ↦ ℝ) 2, x ∂(P.map (Z 0)) = ∫ ω, Z 0 ω ∂P :=
      integral_map (hZ_meas 0).aemeasurable aestronglyMeasurable_id
    rw [← hm, heval0.map_eq, integral_hilbertGaussian]
  obtain ⟨hΓ, hclt⟩ := tendstoInDistribution_ell2_of_iid
    (TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ μ₀)
    hident hZ_meas hmem2 hmean
  have hΓ_ne : (fun k l ↦ ∫ ω, Z 0 ω k * Z 0 ω l ∂P) ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp only [Pi.zero_apply] at h00
    have hint0 : ∫ ω, Z 0 ω 0 * Z 0 ω 0 ∂P = ∫ x : lp (fun _ : ℕ ↦ ℝ) 2, x 0 * x 0 ∂μ₀ := by
      have hm : ∫ x : lp (fun _ : ℕ ↦ ℝ) 2, x 0 * x 0 ∂(P.map (Z 0)) =
          ∫ ω, Z 0 ω 0 * Z 0 ω 0 ∂P :=
        integral_map (hZ_meas 0).aemeasurable
          ((PaperLib.lp.measurable_eval 0).mul
            (PaperLib.lp.measurable_eval 0)).aestronglyMeasurable
      rw [← hm, heval0.map_eq]
    have hcov0 : cov[fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x 0, fun x ↦ x 0; μ₀] = 1 := by
      dsimp only [μ₀]; rw [covariance_coord_hilbertGaussian_covKernelOp]; simp [Γ₀]
    have hm_zero : ∫ x : lp (fun _ : ℕ ↦ ℝ) 2, x 0 ∂μ₀ = 0 := by
      have h := (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0).integral_comp_comm
        ((IsGaussian.memLp_two_id (μ := μ₀)).integrable one_le_two)
      simp only [id_eq] at h
      change ∫ x : lp (fun _ : ℕ ↦ ℝ) 2, (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0) x ∂μ₀ = 0
      rw [h, integral_hilbertGaussian, map_zero]
    have heval_mem := (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0).comp_memLp'
      (IsGaussian.memLp_two_id (μ := μ₀))
    have hcov_sub := covariance_eq_sub heval_mem heval_mem
    change cov[fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x 0, fun x ↦ x 0; μ₀] =
      (∫ x : lp (fun _ : ℕ ↦ ℝ) 2, x 0 * x 0 ∂μ₀) -
        (∫ x : lp (fun _ : ℕ ↦ ℝ) 2, x 0 ∂μ₀) * (∫ x : lp (fun _ : ℕ ↦ ℝ) 2, x 0 ∂μ₀) at hcov_sub
    rw [hcov0, hm_zero, mul_zero, sub_zero] at hcov_sub; rw [hint0] at h00; linarith
  exact ⟨ℕ → lp (fun _ : ℕ ↦ ℝ) 2, inferInstance, P, inferInstance, Z, _, hΓ, hΓ_ne,
    TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ μ₀, hident, hmem2, hmean, hclt⟩

/-- Sharpness witness for
`PaperLib.ProbabilityTheory.tendsto_sSup_abs_cdf_norm_sq_ell2_of_array`:
for the scaled Rademacher array `Z n i ω = (n : ℝ)⁻¹ • (ω i • lp.single 2 0 1)` on `(ℕ → ℝ)`
with `Measure.infinitePi (fun _ ↦ TauCeti.Probability.rademacherMeasure)`, every hypothesis of
`tendstoInDistribution_ell2_of_array` holds with `Γ = 0`, yet for every odd sample size
`n = 2 * m + 1`, `‖(Real.sqrt n)⁻¹ • ∑ i < n, Z n i ω‖ ^ 2 > 0` everywhere so the Kolmogorov
distance to `cdf (weightedChiSqSeriesLaw 0) = cdf (Measure.dirac 0)` equals `1`. -/
theorem exists_not_uniform_cdf_ell2_array_zero_cov :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : ℕ → ℕ → Ω → lp (fun _ : ℕ ↦ ℝ) 2),
      (∀ n, iIndepFun ((Finset.range n).restrict (Z n)) P) ∧
      (∀ n, ∀ i < n, IdentDistrib (Z n i) (Z n 0) P P) ∧
      (∀ n i, Measurable (Z n i)) ∧
      (∀ n k, MemLp (fun ω ↦ Z n 0 ω k) 2 P) ∧
      (∀ n k, ∫ ω, Z n 0 ω k ∂P = 0) ∧
      (∀ k l, Tendsto (fun n ↦ ∫ ω, Z n 0 ω k * Z n 0 ω l ∂P) atTop (𝓝 (0 : ℝ))) ∧
      (∀ n, Summable (fun k : ℕ ↦ ∫ ω, (Z n 0 ω k) ^ 2 ∂P)) ∧
      Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ∑' k : ℕ, ∫ ω, (Z n 0 ω k) ^ 2 ∂P) ∧
      Filter.limsup (fun n ↦ ∑' k : ℕ, ∫ ω, (Z n 0 ω k) ^ 2 ∂P) atTop ≤ ∑' _ : ℕ, (0 : ℝ) ∧
      Filter.limsup (fun n ↦ ∑' k : ℕ, ENNReal.ofReal (∫ ω, (Z n 0 ω k) ^ 2 ∂P)) atTop ≤
        ENNReal.ofReal (∑' _ : ℕ, (0 : ℝ)) ∧
      (∀ l : ℕ, ∀ q : ℚ, 0 < q →
        Tendsto (fun n : ℕ ↦
          ∫ ω in {ω | (q : ℝ) * Real.sqrt (n : ℝ) < ‖ell2CoordProj l (Z n 0 ω)‖},
            ‖ell2CoordProj l (Z n 0 ω)‖ ^ 2 ∂P) atTop (𝓝 0)) ∧
      ¬ Tendsto (fun (n : ℕ) ↦ sSup (Set.range fun x : ℝ ↦
        |P.real {ω | ‖(Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Z n i ω‖ ^ 2 ≤ x} -
          cdf (weightedChiSqSeriesLaw 0) x|)) atTop (𝓝 0) := by
  let μR := TauCeti.Probability.rademacherMeasure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μR
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  let Z : ℕ → ℕ → (ℕ → ℝ) → lp (fun _ : ℕ ↦ ℝ) 2 := fun n i ω ↦ ((n : ℝ)⁻¹ * ω i) • e₀
  have heval_indep := TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ μR
  have heval_ident (i : ℕ) := Measure.identDistrib_eval_infinitePi μR i 0
  have heval_mp (i : ℕ) : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω i) P μR :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μR) i
  have h_ae_rad_coord (i : ℕ) : ∀ᵐ ω : ℕ → ℝ ∂P, ω i = 1 ∨ ω i = -1 :=
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (heval_mp i).map_eq
  have hZ_meas (n i : ℕ) : Measurable (Z n i) :=
    (measurable_const.mul (measurable_pi_apply i)).smul_const e₀
  have hZ_ident (n i : ℕ) : IdentDistrib (Z n i) (Z n 0) P P :=
    (heval_ident i).comp ((measurable_const.mul measurable_id).smul_const e₀)
  have heq_fn (n k : ℕ) : (fun ω : ℕ → ℝ ↦ Z n 0 ω k) = fun ω ↦ ((n : ℝ)⁻¹ * e₀ k) * ω 0 := by
    ext ω; simp only [Z, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
  have hcoord_mem2 (n k : ℕ) : MemLp (fun ω ↦ Z n 0 ω k) 2 P := by
    have h0 : MemLp (fun ω : ℕ → ℝ ↦ ω 0) 2 P :=
      (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply 0).aemeasurable).mp
        ((heval_mp 0).map_eq ▸ (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
          (TauCeti.Probability.integrable_rademacherMeasure _))
    rw [heq_fn]; exact h0.const_mul _
  have hcoord_mean (n k : ℕ) : ∫ ω, Z n 0 ω k ∂P = 0 := by
    have h0 : ∫ ω : ℕ → ℝ, ω 0 ∂P = 0 := by
      have hm : ∫ x : ℝ, x ∂(P.map fun ω : ℕ → ℝ ↦ ω 0) = ∫ ω : ℕ → ℝ, ω 0 ∂P :=
        integral_map (measurable_pi_apply 0).aemeasurable aestronglyMeasurable_id
      rw [← hm, (heval_mp 0).map_eq, TauCeti.Probability.integral_id_rademacherMeasure]
    rw [heq_fn, integral_const_mul, h0, mul_zero]
  have hsq0 : ∫ ω : ℕ → ℝ, ω 0 ^ 2 ∂P = 1 := by
    have hm : ∫ x : ℝ, x ^ 2 ∂(P.map fun ω : ℕ → ℝ ↦ ω 0) = ∫ ω : ℕ → ℝ, ω 0 ^ 2 ∂P :=
      integral_map (measurable_pi_apply 0).aemeasurable (by fun_prop)
    rw [← hm, (heval_mp 0).map_eq, TauCeti.Probability.integral_pow_rademacherMeasure 2]; norm_num
  have hcov_eq (n k l : ℕ) :
      ∫ ω, Z n 0 ω k * Z n 0 ω l ∂P = ((n : ℝ)⁻¹) ^ 2 * (e₀ k * e₀ l) := by
    have hfn :
        (fun ω : ℕ → ℝ ↦ Z n 0 ω k * Z n 0 ω l) =
          fun ω ↦ (((n : ℝ)⁻¹) ^ 2 * (e₀ k * e₀ l)) * ω 0 ^ 2 := by
      ext ω; simp only [Z, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
    rw [hfn, integral_const_mul, hsq0, mul_one]
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_natCast_atTop_atTop (R := ℝ))).pow 2
  have hcov (k l : ℕ) : Tendsto (fun n ↦ ∫ ω, Z n 0 ω k * Z n 0 ω l ∂P) atTop (𝓝 (0 : ℝ)) := by
    simpa [hcov_eq] using hinv.mul_const (e₀ k * e₀ l)
  have hsq_coord (n k : ℕ) :
      ∫ ω, (Z n 0 ω k) ^ 2 ∂P = if k = 0 then ((n : ℝ)⁻¹) ^ 2 else 0 := by
    have h := hcov_eq n k k; simp_rw [← sq] at h
    by_cases hk : k = 0
    · subst hk; simpa [e₀] using h
    · simp [h, hk, e₀, lp.single_apply]
  have hrow_sum (n : ℕ) : Summable (fun k : ℕ ↦ ∫ ω, (Z n 0 ω k) ^ 2 ∂P) :=
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      rw [Finset.mem_singleton] at hk; simp [hsq_coord, hk]
  have htr_tend : Tendsto (fun n : ℕ ↦ ∑' k : ℕ, ∫ ω, (Z n 0 ω k) ^ 2 ∂P) atTop (𝓝 (0 : ℝ)) := by
    simpa [hsq_coord] using hinv
  have htr_enn_tend :
      Tendsto (fun n : ℕ ↦ ∑' k : ℕ, ENNReal.ofReal (∫ ω, (Z n 0 ω k) ^ 2 ∂P)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using (ENNReal.tendsto_ofReal hinv).congr fun n ↦
      ((tsum_eq_single 0 fun k hk ↦ by simp [hsq_coord, hk]).trans (by simp [hsq_coord])).symm
  have hlind (l : ℕ) (q : ℚ) (hq : 0 < q) :
      Tendsto (fun n : ℕ ↦
        ∫ ω in {ω | (q : ℝ) * Real.sqrt (n : ℝ) < ‖ell2CoordProj l (Z n 0 ω)‖},
          ‖ell2CoordProj l (Z n 0 ω)‖ ^ 2 ∂P) atTop (𝓝 0) := by
    have hq_pos : 0 < (q : ℝ) := Rat.cast_pos.mpr hq
    have hsqrt : Tendsto (fun n : ℕ ↦ (q : ℝ) * Real.sqrt (n : ℝ)) atTop atTop :=
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).congr
        fun n : ℕ ↦ (Real.sqrt_eq_rpow (n : ℝ)).symm).const_mul_atTop hq_pos
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hsqrt.eventually_gt_atTop 1] with n hn1 hqn
    have hs : MeasurableSet
        {ω | (q : ℝ) * Real.sqrt (n : ℝ) < ‖ell2CoordProj l (Z n 0 ω)‖} :=
      measurableSet_lt measurable_const
        ((ell2CoordProj l).continuous.measurable.comp (hZ_meas n 0)).norm
    rw [← integral_indicator hs]
    refine (integral_eq_zero_of_ae ?_).symm
    filter_upwards [h_ae_rad_coord 0] with ω hω0
    have hnorm_le : ‖ell2CoordProj l (Z n 0 ω)‖ ≤ 1 := by
      calc ‖ell2CoordProj l (Z n 0 ω)‖ ≤ ‖Z n 0 ω‖ := norm_ell2CoordProj_le l _
        _ = |(n : ℝ)⁻¹ * ω 0| * ‖e₀‖ := norm_smul _ e₀
        _ = (n : ℝ)⁻¹ := by
            rw [abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg n),
              show |ω 0| = 1 by rcases hω0 with h | h <;> simp [h],
              show ‖e₀‖ = 1 by simp [e₀, lp.norm_single], mul_one, mul_one]
        _ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn1)
    simp [not_lt.mpr (hnorm_le.trans hqn.le)]
  refine ⟨ℕ → ℝ, inferInstance, P, inferInstance, Z,
    fun n ↦ (heval_indep.precomp (g := (Subtype.val : Finset.range n → ℕ))
      Subtype.val_injective).comp
      (fun (_ : Finset.range n) (x : ℝ) ↦ ((n : ℝ)⁻¹ * x) • e₀)
      (fun _ ↦ (measurable_const.mul measurable_id).smul_const e₀),
    fun n i _ ↦ hZ_ident n i, hZ_meas, hcoord_mem2, hcoord_mean, hcov, hrow_sum,
    htr_tend.isBoundedUnder_le, (htr_tend.limsup_eq).trans_le (by simp),
    (htr_enn_tend.limsup_eq).trans_le (by simp), hlind, fun hlim ↦ ?_⟩
  have hodd (m : ℕ) :
      1 ≤ sSup (Set.range fun x : ℝ ↦
        |P.real {ω | ‖(Real.sqrt ((2 * m + 1 : ℕ) : ℝ))⁻¹ •
            ∑ i ∈ Finset.range (2 * m + 1), Z (2 * m + 1) i ω‖ ^ 2 ≤ x} -
          cdf (weightedChiSqSeriesLaw 0) x|) := by
    let n : ℕ := 2 * m + 1
    have hn_pos : (0 : ℝ) < n := by positivity
    have h_ae_rad : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range n, ω i = 1 ∨ ω i = -1 := by
      rw [eventually_all_finset]; exact fun i _ ↦ h_ae_rad_coord i
    have h_ae_pos :
        ∀ᵐ ω ∂P, 0 < ‖(Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Z n i ω‖ ^ 2 := by
      filter_upwards [h_ae_rad] with ω hω
      have hodd_sum : (∑ i ∈ Finset.range n, ω i) ≠ 0 := by
        have hgen : ∀ s : Finset ℕ, (∀ i ∈ s, ω i = 1 ∨ ω i = -1) →
            ∃ z : ℤ, ∑ i ∈ s, ω i = (2 * z + (s.card : ℤ) : ℤ) := by
          intro s; induction s using Finset.induction with
          | empty => intro _; exact ⟨0, by simp⟩
          | insert a s ha ih =>
              intro hs; obtain ⟨z, hz⟩ := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
              rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, hz]
              rcases hs a (Finset.mem_insert_self a s) with h1 | hm1
              · exact ⟨z, by rw [h1]; push_cast; ring⟩
              · exact ⟨z - 1, by rw [hm1]; push_cast; ring⟩
        obtain ⟨z, hz⟩ := hgen (Finset.range n) hω
        rw [hz, Finset.card_range,
          show ((2 * z + (n : ℤ) : ℤ) : ℝ) = ((2 * (z + m) + 1 : ℤ) : ℝ) by
            dsimp [n]; push_cast; ring]
        exact_mod_cast (show (2 * (z + m) + 1 : ℤ) ≠ 0 by omega)
      have hvec_ne : (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Z n i ω ≠ 0 := by
        intro h0
        have hcoord0 := congrArg (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0) h0
        have hterm (i : ℕ) : (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0) (Z n i ω) = (n : ℝ)⁻¹ * ω i := by
          change (((n : ℝ)⁻¹ * ω i) • e₀ : lp (fun _ : ℕ ↦ ℝ) 2) 0 = _
          simp [e₀, lp.coeFn_smul, lp.single_apply]
        simp only [map_smul, map_sum, map_zero, hterm, ← Finset.mul_sum, smul_eq_mul,
          mul_eq_zero, inv_eq_zero, Real.sqrt_eq_zero'] at hcoord0
        rcases hcoord0 with hle | hn0 | hsum
        · linarith
        · exact hn_pos.ne' hn0
        · exact hodd_sum hsum
      exact sq_pos_of_pos (norm_pos_iff.mpr hvec_ne)
    have hprob0 :
        P.real {ω | ‖(Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Z n i ω‖ ^ 2 ≤ 0} = 0 := by
      rw [measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
      exact h_ae_pos.mono fun _ hpos hle ↦ not_lt_of_ge hle hpos
    have hcdf0 : cdf (weightedChiSqSeriesLaw 0) 0 = 1 := by
      rw [weightedChiSqSeriesLaw_zero, TauCeti.Probability.cdf_dirac]; simp
    have hbdd :
        BddAbove (Set.range fun x : ℝ ↦
          |P.real {ω | ‖(Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Z n i ω‖ ^ 2 ≤ x} -
            cdf (weightedChiSqSeriesLaw 0) x|) := by
      refine ⟨2, Set.forall_mem_range.mpr fun x ↦ (abs_sub _ _).trans ?_⟩
      rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg (cdf_nonneg _ _)]
      linarith [measureReal_le_one (μ := P)
        (s := {ω | ‖(Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Z n i ω‖ ^ 2 ≤ x}),
        cdf_le_one (weightedChiSqSeriesLaw 0) x]
    exact le_trans (by dsimp; rw [hprob0, hcdf0]; norm_num) (le_csSup hbdd ⟨0, rfl⟩)
  have h2m1 : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  linarith [ge_of_tendsto' (hlim.comp h2m1) hodd]

end Witnesses

end PaperLib.ProbabilityTheory
