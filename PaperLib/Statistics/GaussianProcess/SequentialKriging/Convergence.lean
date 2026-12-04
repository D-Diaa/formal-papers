module

public import PaperLib.Statistics.GaussianProcess.SequentialKriging.RankOneUpdate
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.UniformSpace.Dini

/-!
# Equicontinuity, Polarization, and Deterministic Uniform Convergence of Sequential Kriging

This module proves deterministic equicontinuity, polarization, and uniform convergence on compacta
for sequential Gaussian process conditional covariance and standard deviation:

1. **Equicontinuity Moduli**: `ProbabilityTheory.abs_gpKrigingStd_sub_le` and
   `ProbabilityTheory.abs_gpKrigingCov_diag_sub_le`.
2. **Polarization Decomposition and Pointwise Limits**:
   `ProbabilityTheory.gpKrigingCov_polarization`,
   limiting conditional covariance `ProbabilityTheory.gpLimitCov`, limiting conditional standard
   deviation `ProbabilityTheory.gpLimitStd`, pointwise convergence
   `ProbabilityTheory.tendsto_gpKrigingCov` and `ProbabilityTheory.tendsto_gpKrigingStd`, and
   kernel properties `ProbabilityTheory.gpLimitCov_symm` and
   `ProbabilityTheory.isCovarianceKernel_gpLimitCov`.
3. **Continuity and Uniform Convergence on Compacta**: `ProbabilityTheory.continuous_gpLimitCov`,
   `ProbabilityTheory.continuous_gpLimitStd`,
   `ProbabilityTheory.tendstoUniformlyOn_gpKrigingCov_of_isCompact`, and
   `ProbabilityTheory.tendstoUniformlyOn_gpKrigingStd_of_isCompact`.

## Main declarations

* `ProbabilityTheory.abs_gpKrigingStd_sub_le`, `ProbabilityTheory.abs_gpKrigingCov_diag_sub_le`:
  equicontinuity moduli of sequential kriging standard deviation and variance.
* `ProbabilityTheory.gpKrigingCov_polarization`: polarization decomposition of `gpKrigingCov`.
* `ProbabilityTheory.gpLimitCov`, `ProbabilityTheory.gpLimitStd`: limiting conditional covariance
  and standard deviation along an observation sequence.
* `ProbabilityTheory.continuous_gpLimitCov`, `ProbabilityTheory.continuous_gpLimitStd`,
  `ProbabilityTheory.tendstoUniformlyOn_gpKrigingCov_of_isCompact`,
  `ProbabilityTheory.tendstoUniformlyOn_gpKrigingStd_of_isCompact`: continuity of limits and
  deterministic uniform convergence on compact sets.
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory TopologicalSpace
open scoped RealInnerProductSpace Topology

namespace ProbabilityTheory

section DeterministicUniformConvergence

variable {T : Type*}

/-- Equicontinuity modulus for `gpKrigingStd`:
`|gpKrigingStd K x s - gpKrigingStd K x t| ≤ √(K s s - 2 * K s t + K t t)`. -/
theorem abs_gpKrigingStd_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : T → T → ℝ} (hK : IsCovarianceKernel K) (x : ι → T) (s t : T) :
    |gpKrigingStd K x s - gpKrigingStd K x t| ≤ √(K s s - 2 * K s t + K t t) := by
  obtain ⟨φ, W, _, hinner, _, hcov⟩ :=
    gpKrigingCov_eq_inner_starProjection hK (fun i : Fin 2 ↦ if i = 0 then s else t) x
  have h00 := hcov 0 0
  have h11 := hcov 1 1
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq] at h00 h11
  have hs_norm : ‖Wᗮ.starProjection (φ (Sum.inl 0))‖ = gpKrigingStd K x s := by
    rw [gpKrigingStd_def, ← h00, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have ht_norm : ‖Wᗮ.starProjection (φ (Sum.inl 1))‖ = gpKrigingStd K x t := by
    rw [gpKrigingStd_def, ← h11, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hdiff_norm : ‖φ (Sum.inl 0) - φ (Sum.inl 1)‖ = √(K s s - 2 * K s t + K t t) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq]
    congr 1
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      hinner (Sum.inl 0) (Sum.inl 0), hinner (Sum.inl 0) (Sum.inl 1),
      hinner (Sum.inl 1) (Sum.inl 0), hinner (Sum.inl 1) (Sum.inl 1)]
    simp only [Sum.elim_inl, Fin.isValue, ↓reduceIte, Fin.reduceEq, hK.symm t s]
    ring
  rw [← hs_norm, ← ht_norm, ← hdiff_norm]
  calc
    |‖Wᗮ.starProjection (φ (Sum.inl 0))‖ - ‖Wᗮ.starProjection (φ (Sum.inl 1))‖|
      ≤ ‖Wᗮ.starProjection (φ (Sum.inl 0)) - Wᗮ.starProjection (φ (Sum.inl 1))‖ :=
        abs_norm_sub_norm_le _ _
    _ = ‖Wᗮ.starProjection (φ (Sum.inl 0) - φ (Sum.inl 1))‖ := by rw [map_sub]
    _ ≤ ‖φ (Sum.inl 0) - φ (Sum.inl 1)‖ := Submodule.norm_starProjection_apply_le _ _

/-- Equicontinuity modulus for the diagonal conditional variance:
`|gpKrigingCov K x s s - gpKrigingCov K x t t| ≤`
`(√(K s s) + √(K t t)) * √(K s s - 2 * K s t + K t t)`. -/
theorem abs_gpKrigingCov_diag_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : T → T → ℝ} (hK : IsCovarianceKernel K) (x : ι → T) (s t : T) :
    |gpKrigingCov K x s s - gpKrigingCov K x t t| ≤
      (√(K s s) + √(K t t)) * √(K s s - 2 * K s t + K t t) := by
  have hsq : gpKrigingCov K x s s - gpKrigingCov K x t t =
      (gpKrigingStd K x s - gpKrigingStd K x t) *
        (gpKrigingStd K x s + gpKrigingStd K x t) := by
    rw [← gpKrigingStd_sq hK x s, ← gpKrigingStd_sq hK x t]
    ring
  rw [hsq, abs_mul,
    abs_of_nonneg (add_nonneg (gpKrigingStd_nonneg K x s) (gpKrigingStd_nonneg K x t)), mul_comm]
  refine mul_le_mul (add_le_add (gpKrigingStd_le_prior hK x s) (gpKrigingStd_le_prior hK x t))
    (abs_gpKrigingStd_sub_le hK x s t) (abs_nonneg _)
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- **Polarization decomposition for conditional covariance**: expresses `gpKrigingCov K x s t`
in terms of the diagonal conditional variances at `s` and `t` and the conditional increment
variance of `X s - X t`. -/
theorem gpKrigingCov_polarization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : T → T → ℝ} (hK : IsCovarianceKernel K) (x : ι → T) (s t : T) :
    gpKrigingCov K x s t =
      (gpKrigingCov K x s s + gpKrigingCov K x t t -
        ((K s s - 2 * K s t + K t t) -
          (fun i ↦ K s (x i) - K t (x i)) ⬝ᵥ
            ((kernelGramMatrix K x).covariancePseudoInverse *ᵥ
              fun i ↦ K s (x i) - K t (x i)))) / 2 := by
  let G := kernelGramMatrix K x
  have hGp_symm : G.covariancePseudoInverse.IsSymm :=
    (Matrix.posSemidef_covariancePseudoInverse G).isHermitian.isSymm
  have hsub : (fun i ↦ K s (x i) - K t (x i)) =
      (fun i ↦ K s (x i)) - (fun i ↦ K t (x i)) := rfl
  have hcross : (fun i ↦ K s (x i)) ⬝ᵥ (G.covariancePseudoInverse *ᵥ fun j ↦ K t (x j)) =
      (fun i ↦ K t (x i)) ⬝ᵥ (G.covariancePseudoInverse *ᵥ fun j ↦ K s (x j)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : G.covariancePseudoInverse j i = G.covariancePseudoInverse i j :=
      (hGp_symm.apply j i).symm
    rw [hij]
    ring
  have hquad : (fun i ↦ K s (x i) - K t (x i)) ⬝ᵥ
      (G.covariancePseudoInverse *ᵥ fun i ↦ K s (x i) - K t (x i)) =
      (fun i ↦ K s (x i)) ⬝ᵥ (G.covariancePseudoInverse *ᵥ fun j ↦ K s (x j)) -
        2 * ((fun i ↦ K s (x i)) ⬝ᵥ (G.covariancePseudoInverse *ᵥ fun j ↦ K t (x j))) +
        (fun i ↦ K t (x i)) ⬝ᵥ (G.covariancePseudoInverse *ᵥ fun j ↦ K t (x j)) := by
    rw [hsub, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hcross]
    ring
  rw [hquad, gpKrigingCov_def, gpKrigingCov_def, gpKrigingCov_def]
  have hs' : (fun j ↦ K (x j) t) = fun j ↦ K t (x j) := funext fun j ↦ hK.symm (x j) t
  have hs'' : (fun j ↦ K (x j) s) = fun j ↦ K s (x j) := funext fun j ↦ hK.symm (x j) s
  rw [hs', hs'']
  ring

private noncomputable def gpKrigingDiffVar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : T → T → ℝ) (x : ι → T) (s t : T) : ℝ :=
  (K s s - 2 * K s t + K t t) -
    (fun i ↦ K s (x i) - K t (x i)) ⬝ᵥ
      ((kernelGramMatrix K x).covariancePseudoInverse *ᵥ fun i ↦ K s (x i) - K t (x i))

private lemma gpKrigingDiffVar_eq_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : T → T → ℝ} (hK : IsCovarianceKernel K) (x : ι → T) (s t : T) :
    gpKrigingDiffVar K x s t =
      gpKrigingCov K x s s - 2 * gpKrigingCov K x s t + gpKrigingCov K x t t := by
  have h := gpKrigingCov_polarization hK x s t
  change gpKrigingCov K x s t =
      (gpKrigingCov K x s s + gpKrigingCov K x t t - gpKrigingDiffVar K x s t) / 2
    at h
  linarith

private lemma gpKrigingDiffVar_antitone {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (z : ℕ → T) (s t : T) :
    Antitone (fun n : ℕ ↦ gpKrigingDiffVar K (fun k : Fin n ↦ z k) s t) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [gpKrigingDiffVar_eq_norm_sq hK, gpKrigingDiffVar_eq_norm_sq hK]
  have hsnoc : (fun k : Fin (n + 1) ↦ z k) = Fin.snoc (fun k : Fin n ↦ z k) (z n) := by
    ext k; induction k using Fin.lastCases <;> simp
  rw [hsnoc, gpKrigingCov_snoc hK _ (z n) s s, gpKrigingCov_snoc hK _ (z n) s t,
    gpKrigingCov_snoc hK _ (z n) t t, gpKrigingCov_symm hK _ (z n) t,
    gpKrigingCov_symm hK _ (z n) s]
  set v_s := gpKrigingCov K (fun k : Fin n ↦ z k) s (z n)
  set v_t := gpKrigingCov K (fun k : Fin n ↦ z k) t (z n)
  set d := gpKrigingCov K (fun k : Fin n ↦ z k) (z n) (z n)
  have hd : 0 ≤ d := gpKrigingCov_nonneg hK _ (z n)
  have hsq : 0 ≤ (v_s - v_t) ^ 2 / d := div_nonneg (sq_nonneg _) hd
  have halg : (v_s * v_s) / d - 2 * ((v_s * v_t) / d) + (v_t * v_t) / d = (v_s - v_t) ^ 2 / d := by
    ring
  linarith

private lemma gpKrigingDiffVar_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : T → T → ℝ} (hK : IsCovarianceKernel K) (x : ι → T) (s t : T) :
    0 ≤ gpKrigingDiffVar K x s t := by
  rw [gpKrigingDiffVar_eq_norm_sq hK]
  obtain ⟨φ, W, _, _, _, hcov⟩ :=
    gpKrigingCov_eq_inner_starProjection hK (fun i : Fin 2 ↦ if i = 0 then s else t) x
  have h00 := hcov 0 0
  have h01 := hcov 0 1
  have h11 := hcov 1 1
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq] at h00 h01 h11
  rw [← h00, ← h01, ← h11]
  have hid : ⟪Wᗮ.starProjection (φ (Sum.inl 0)), Wᗮ.starProjection (φ (Sum.inl 0))⟫ -
      2 * ⟪Wᗮ.starProjection (φ (Sum.inl 0)), Wᗮ.starProjection (φ (Sum.inl 1))⟫ +
      ⟪Wᗮ.starProjection (φ (Sum.inl 1)), Wᗮ.starProjection (φ (Sum.inl 1))⟫ =
      ‖Wᗮ.starProjection (φ (Sum.inl 0)) - Wᗮ.starProjection (φ (Sum.inl 1))‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_sub_sq_real]
  rw [hid]
  exact sq_nonneg _

private lemma abs_gpKrigingDiffVar_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : T → T → ℝ} (hK : IsCovarianceKernel K) (x : ι → T) (s t s' t' : T) :
    |gpKrigingDiffVar K x s t - gpKrigingDiffVar K x s' t'| ≤
      (√(K s s - 2 * K s t + K t t) + √(K s' s' - 2 * K s' t' + K t' t')) *
        (√(K s s - 2 * K s s' + K s' s') + √(K t t - 2 * K t t' + K t' t')) := by
  let q : Fin 4 → T
    | 0 => s
    | 1 => t
    | 2 => s'
    | 3 => t'
  obtain ⟨φ, W, _, hinner, _, hcov⟩ := gpKrigingCov_eq_inner_starProjection hK q x
  let Q := Wᗮ.starProjection
  let d₁ := φ (Sum.inl 0) - φ (Sum.inl 1)
  let d₂ := φ (Sum.inl 2) - φ (Sum.inl 3)
  have hd₁_cov : ‖Q d₁‖ ^ 2 = gpKrigingDiffVar K x s t := by
    have h00 := hcov 0 0
    have h01 := hcov 0 1
    have h11 := hcov 1 1
    rw [gpKrigingDiffVar_eq_norm_sq hK, ← h00, ← h01, ← h11, ← real_inner_self_eq_norm_sq]
    simp only [Q, d₁, map_sub, inner_sub_left, inner_sub_right]
    rw [real_inner_comm (Wᗮ.starProjection (φ (Sum.inl 0))) (Wᗮ.starProjection (φ (Sum.inl 1)))]
    ring
  have hd₂_cov : ‖Q d₂‖ ^ 2 = gpKrigingDiffVar K x s' t' := by
    have h22 := hcov 2 2
    have h23 := hcov 2 3
    have h33 := hcov 3 3
    rw [gpKrigingDiffVar_eq_norm_sq hK, ← h22, ← h23, ← h33, ← real_inner_self_eq_norm_sq]
    simp only [Q, d₂, map_sub, inner_sub_left, inner_sub_right]
    rw [real_inner_comm (Wᗮ.starProjection (φ (Sum.inl 2))) (Wᗮ.starProjection (φ (Sum.inl 3)))]
    ring
  have hnorm_pair : ∀ a b : Fin 4, ‖φ (Sum.inl a) - φ (Sum.inl b)‖ =
      √(K (q a) (q a) - 2 * K (q a) (q b) + K (q b) (q b)) := by
    intro a b
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq]
    congr 1
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hinner, hinner, hinner, hinner]
    simp only [Sum.elim_inl, hK.symm (q b) (q a)]
    ring
  have hQd₁_le : ‖Q d₁‖ ≤ √(K s s - 2 * K s t + K t t) :=
    (Submodule.norm_starProjection_apply_le _ d₁).trans_eq (hnorm_pair 0 1)
  have hQd₂_le : ‖Q d₂‖ ≤ √(K s' s' - 2 * K s' t' + K t' t') :=
    (Submodule.norm_starProjection_apply_le _ d₂).trans_eq (hnorm_pair 2 3)
  have hdiff_le : |‖Q d₁‖ - ‖Q d₂‖| ≤
      √(K s s - 2 * K s s' + K s' s') + √(K t t - 2 * K t t' + K t' t') := by
    calc
      |‖Q d₁‖ - ‖Q d₂‖| ≤ ‖Q d₁ - Q d₂‖ := abs_norm_sub_norm_le _ _
      _ = ‖Q (d₁ - d₂)‖ := by rw [← map_sub]
      _ ≤ ‖d₁ - d₂‖ := Submodule.norm_starProjection_apply_le _ _
      _ = ‖(φ (Sum.inl 0) - φ (Sum.inl 2)) - (φ (Sum.inl 1) - φ (Sum.inl 3))‖ := by
          congr 1; simp only [d₁, d₂]; abel
      _ ≤ ‖φ (Sum.inl 0) - φ (Sum.inl 2)‖ + ‖φ (Sum.inl 1) - φ (Sum.inl 3)‖ := norm_sub_le _ _
      _ = √(K s s - 2 * K s s' + K s' s') + √(K t t - 2 * K t t' + K t' t') := by
          rw [hnorm_pair 0 2, hnorm_pair 1 3]
  rw [← hd₁_cov, ← hd₂_cov]
  have hsq : ‖Q d₁‖ ^ 2 - ‖Q d₂‖ ^ 2 = (‖Q d₁‖ - ‖Q d₂‖) * (‖Q d₁‖ + ‖Q d₂‖) := by ring
  rw [hsq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
  exact mul_le_mul (add_le_add hQd₁_le hQd₂_le) hdiff_le (abs_nonneg _)
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Limiting conditional covariance
`gpLimitCov K z s t = lim_{n → ∞} gpKrigingCov K (z_0, ..., z_{n-1}) s t`
along an observation sequence `z : ℕ → T`. -/
noncomputable def gpLimitCov (K : T → T → ℝ) (z : ℕ → T) (s t : T) : ℝ :=
  Filter.limUnder Filter.atTop (fun n ↦ gpKrigingCov K (fun k : Fin n ↦ z k) s t)

/-- Unfolding equation for `ProbabilityTheory.gpLimitCov`. -/
theorem gpLimitCov_def (K : T → T → ℝ) (z : ℕ → T) (s t : T) :
    gpLimitCov K z s t =
      Filter.limUnder Filter.atTop (fun n ↦ gpKrigingCov K (fun k : Fin n ↦ z k) s t) := rfl

/-- Limiting conditional standard deviation `gpLimitStd K z s = √(gpLimitCov K z s s)` along an
observation sequence `z : ℕ → T`. -/
noncomputable def gpLimitStd (K : T → T → ℝ) (z : ℕ → T) (s : T) : ℝ :=
  √(gpLimitCov K z s s)

/-- Unfolding equation for `ProbabilityTheory.gpLimitStd`. -/
theorem gpLimitStd_def (K : T → T → ℝ) (z : ℕ → T) (s : T) :
    gpLimitStd K z s = √(gpLimitCov K z s s) := rfl

/-- Pointwise convergence of sequential conditional covariance `gpKrigingCov K (z ∘ Fin.cast) s t`
to `gpLimitCov K z s t` for every covariance kernel `K` and sequence `z : ℕ → T`. -/
theorem tendsto_gpKrigingCov {K : T → T → ℝ} (hK : IsCovarianceKernel K) (z : ℕ → T) (s t : T) :
    Tendsto (fun n : ℕ ↦ gpKrigingCov K (fun k : Fin n ↦ z k) s t) atTop
      (𝓝 (gpLimitCov K z s t)) := by
  have h1 : Tendsto (fun n : ℕ ↦ gpKrigingCov K (fun k : Fin n ↦ z k) s s) atTop
      (𝓝 (⨅ n : ℕ, gpKrigingCov K (fun k : Fin n ↦ z k) s s)) :=
    tendsto_atTop_ciInf (gpKrigingCov_antitone hK z s)
      ⟨0, fun _ ⟨n, hn⟩ ↦ hn ▸ gpKrigingCov_nonneg hK _ s⟩
  have h2 : Tendsto (fun n : ℕ ↦ gpKrigingCov K (fun k : Fin n ↦ z k) t t) atTop
      (𝓝 (⨅ n : ℕ, gpKrigingCov K (fun k : Fin n ↦ z k) t t)) :=
    tendsto_atTop_ciInf (gpKrigingCov_antitone hK z t)
      ⟨0, fun _ ⟨n, hn⟩ ↦ hn ▸ gpKrigingCov_nonneg hK _ t⟩
  have h3 : Tendsto (fun n : ℕ ↦ gpKrigingDiffVar K (fun k : Fin n ↦ z k) s t) atTop
      (𝓝 (⨅ n : ℕ, gpKrigingDiffVar K (fun k : Fin n ↦ z k) s t)) :=
    tendsto_atTop_ciInf (gpKrigingDiffVar_antitone hK z s t)
      ⟨0, fun _ ⟨n, hn⟩ ↦ hn ▸ gpKrigingDiffVar_nonneg hK _ s t⟩
  have hconv : ∃ L, Tendsto (fun n : ℕ ↦ gpKrigingCov K (fun k : Fin n ↦ z k) s t) atTop (𝓝 L) := by
    refine ⟨((⨅ n : ℕ, gpKrigingCov K (fun k : Fin n ↦ z k) s s) +
        (⨅ n : ℕ, gpKrigingCov K (fun k : Fin n ↦ z k) t t) -
        (⨅ n : ℕ, gpKrigingDiffVar K (fun k : Fin n ↦ z k) s t)) / 2, ?_⟩
    have hlim := ((h1.add h2).sub h3).div_const 2
    refine hlim.congr fun n ↦ ?_
    exact (gpKrigingCov_polarization hK (fun k : Fin n ↦ z k) s t).symm
  rw [gpLimitCov_def]
  exact tendsto_nhds_limUnder hconv

/-- Pointwise convergence of sequential conditional standard deviation to `gpLimitStd K z s`. -/
theorem tendsto_gpKrigingStd {K : T → T → ℝ} (hK : IsCovarianceKernel K) (z : ℕ → T) (s : T) :
    Tendsto (fun n : ℕ ↦ gpKrigingStd K (fun k : Fin n ↦ z k) s) atTop
      (𝓝 (gpLimitStd K z s)) :=
  (tendsto_gpKrigingCov hK z s s).sqrt

/-- `gpLimitStd K z s` is nonnegative. -/
theorem gpLimitStd_nonneg (K : T → T → ℝ) (z : ℕ → T) (s : T) :
    0 ≤ gpLimitStd K z s :=
  Real.sqrt_nonneg _

/-- `gpLimitCov K z s s` is nonnegative. -/
theorem gpLimitCov_nonneg {K : T → T → ℝ} (hK : IsCovarianceKernel K) (z : ℕ → T) (s : T) :
    0 ≤ gpLimitCov K z s s :=
  ge_of_tendsto (tendsto_gpKrigingCov hK z s s)
    (Eventually.of_forall fun _ ↦ gpKrigingCov_nonneg hK _ s)

/-- Squaring `gpLimitStd` recovers `gpLimitCov K z s s`. -/
theorem gpLimitStd_sq {K : T → T → ℝ} (hK : IsCovarianceKernel K) (z : ℕ → T) (s : T) :
    gpLimitStd K z s ^ 2 = gpLimitCov K z s s :=
  Real.sq_sqrt (gpLimitCov_nonneg hK z s)

/-- `gpLimitCov K z s s ≤ K s s`. -/
theorem gpLimitCov_le_prior {K : T → T → ℝ} (hK : IsCovarianceKernel K) (z : ℕ → T) (s : T) :
    gpLimitCov K z s s ≤ K s s :=
  le_of_tendsto (tendsto_gpKrigingCov hK z s s)
    (Eventually.of_forall fun _ ↦ gpKrigingCov_le_prior hK _ s)

/-- `gpLimitCov K z` is symmetric. -/
theorem gpLimitCov_symm {K : T → T → ℝ} (hK : IsCovarianceKernel K) (z : ℕ → T) (s t : T) :
    gpLimitCov K z s t = gpLimitCov K z t s :=
  tendsto_nhds_unique (tendsto_gpKrigingCov hK z s t)
    ((tendsto_gpKrigingCov hK z t s).congr fun _ ↦ gpKrigingCov_symm hK _ t s)

private lemma tendsto_finset_sum_real {α : Type*} (s : Finset α) {f : α → ℕ → ℝ} {g : α → ℝ}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (g a))) :
    Tendsto (fun n ↦ ∑ a ∈ s, f a n) atTop (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- `gpLimitCov K z` is a covariance kernel on `T`. -/
theorem isCovarianceKernel_gpLimitCov {K : T → T → ℝ} (hK : IsCovarianceKernel K) (z : ℕ → T) :
    IsCovarianceKernel (gpLimitCov K z) := by
  intro I
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun i j ↦ (gpLimitCov_symm hK z i j).symm) fun c ↦ ?_
  have htend : Tendsto (fun n : ℕ ↦
      star c ⬝ᵥ ((Matrix.of fun i j : I ↦ gpKrigingCov K (fun k : Fin n ↦ z k) i j) *ᵥ c))
      atTop (𝓝 (star c ⬝ᵥ ((Matrix.of fun i j : I ↦ gpLimitCov K z i j) *ᵥ c))) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
    refine tendsto_finset_sum_real _ fun i _ ↦ tendsto_const_nhds.mul
      (tendsto_finset_sum_real _ fun j _ ↦ (tendsto_gpKrigingCov hK z i j).mul tendsto_const_nhds)
  exact ge_of_tendsto htend (Eventually.of_forall fun n ↦
    (isCovarianceKernel_gpKrigingCov hK (fun k : Fin n ↦ z k) I).dotProduct_mulVec_nonneg c)

private noncomputable def gpLimitDiffVar (K : T → T → ℝ) (z : ℕ → T) (s t : T) : ℝ :=
  Filter.limUnder Filter.atTop (fun n ↦ gpKrigingDiffVar K (fun k : Fin n ↦ z k) s t)

private lemma tendsto_gpKrigingDiffVar {K : T → T → ℝ} (hK : IsCovarianceKernel K) (z : ℕ → T)
    (s t : T) :
    Tendsto (fun n : ℕ ↦ gpKrigingDiffVar K (fun k : Fin n ↦ z k) s t) atTop
      (𝓝 (gpLimitDiffVar K z s t)) := by
  have hconv : ∃ L,
      Tendsto (fun n : ℕ ↦ gpKrigingDiffVar K (fun k : Fin n ↦ z k) s t) atTop (𝓝 L) :=
    ⟨⨅ n : ℕ, gpKrigingDiffVar K (fun k : Fin n ↦ z k) s t,
      tendsto_atTop_ciInf (gpKrigingDiffVar_antitone hK z s t)
        ⟨0, fun _ ⟨n, hn⟩ ↦ hn ▸ gpKrigingDiffVar_nonneg hK _ s t⟩⟩
  rw [gpLimitDiffVar]
  exact tendsto_nhds_limUnder hconv

private lemma gpLimitCov_eq_polarization {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (z : ℕ → T) (s t : T) :
    gpLimitCov K z s t =
      (gpLimitCov K z s s + gpLimitCov K z t t - gpLimitDiffVar K z s t) / 2 := by
  refine tendsto_nhds_unique (tendsto_gpKrigingCov hK z s t) ?_
  have hlim := (((tendsto_gpKrigingCov hK z s s).add (tendsto_gpKrigingCov hK z t t)).sub
    (tendsto_gpKrigingDiffVar hK z s t)).div_const 2
  exact hlim.congr fun n ↦ (gpKrigingCov_polarization hK (fun k : Fin n ↦ z k) s t).symm

section TopologicalUniform

variable [TopologicalSpace T]

private lemma continuous_of_gpKrigingCov_diag_modulus {K : T → T → ℝ}
    (hK_cont : Continuous (Function.uncurry K)) (f : T → ℝ)
    (hmod : ∀ s t, |f s - f t| ≤ (√(K s s) + √(K t t)) * √(K s s - 2 * K s t + K t t)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [Metric.continuousAt_iff']
  intro ε hε
  let M : ℝ := √(K s s) + (√(K s s) + 1) + 1
  have hM : 0 < M := by positivity
  have hcont_K : Continuous (fun t : T ↦ K s s - 2 * K s t + K t t) :=
    continuous_const.sub
      (continuous_const.mul (hK_cont.comp (continuous_const.prodMk continuous_id))) |>.add
      (hK_cont.comp (continuous_id.prodMk continuous_id))
  have hcont_diag : Continuous (fun t : T ↦ √(K t t)) :=
    (hK_cont.comp (continuous_id.prodMk continuous_id)).sqrt
  have h0_K : K s s - 2 * K s s + K s s = 0 := by ring
  have h_ev1 : ∀ᶠ t in 𝓝 s, √(K s s - 2 * K s t + K t t) < ε / M := by
    have ht : Tendsto (fun t : T ↦ √(K s s - 2 * K s t + K t t)) (𝓝 s) (𝓝 0) := by
      have ht0 := hcont_K.sqrt.continuousAt (x := s).tendsto
      change Tendsto (fun t : T ↦ √(K s s - 2 * K s t + K t t)) (𝓝 s)
        (𝓝 (√(K s s - 2 * K s s + K s s))) at ht0
      rwa [h0_K, Real.sqrt_zero] at ht0
    exact ht.eventually (gt_mem_nhds (div_pos hε hM))
  have h_ev2 : ∀ᶠ t in 𝓝 s, √(K t t) < √(K s s) + 1 :=
    hcont_diag.continuousAt.tendsto.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [h_ev1, h_ev2] with t ht1 ht2
  rw [Real.dist_eq, abs_sub_comm]
  have hsum_le : √(K s s) + √(K t t) ≤ M := by linarith
  have hprod_le : (√(K s s) + √(K t t)) * √(K s s - 2 * K s t + K t t) ≤
      M * √(K s s - 2 * K s t + K t t) :=
    mul_le_mul_of_nonneg_right hsum_le (Real.sqrt_nonneg _)
  have hlt : M * √(K s s - 2 * K s t + K t t) < ε := by
    calc
      M * √(K s s - 2 * K s t + K t t) < M * (ε / M) := mul_lt_mul_of_pos_left ht1 hM
      _ = ε := mul_div_cancel₀ _ hM.ne'
  linarith [hmod s t]

private lemma continuous_of_gpKrigingDiffVar_modulus {K : T → T → ℝ}
    (hK_cont : Continuous (Function.uncurry K)) (F : T → T → ℝ)
    (hmod : ∀ s t s' t', |F s t - F s' t'| ≤
      (√(K s s - 2 * K s t + K t t) + √(K s' s' - 2 * K s' t' + K t' t')) *
        (√(K s s - 2 * K s s' + K s' s') + √(K t t - 2 * K t t' + K t' t'))) :
    Continuous (fun p : T × T ↦ F p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨s, t⟩
  rw [Metric.continuousAt_iff']
  intro ε hε
  let A₀ : ℝ := √(K s s - 2 * K s t + K t t)
  let M : ℝ := A₀ + (A₀ + 1) + 1
  have hM : 0 < M := by positivity
  have hcont_diff : Continuous (fun p : T × T ↦ √(K p.1 p.1 - 2 * K p.1 p.2 + K p.2 p.2)) :=
    ((hK_cont.comp (continuous_fst.prodMk continuous_fst)).sub
      (continuous_const.mul hK_cont) |>.add
      (hK_cont.comp (continuous_snd.prodMk continuous_snd))).sqrt
  have hcont_s : Continuous (fun s' : T ↦ √(K s s - 2 * K s s' + K s' s')) :=
    (continuous_const.sub (continuous_const.mul (hK_cont.comp
      (continuous_const.prodMk continuous_id))) |>.add
      (hK_cont.comp (continuous_id.prodMk continuous_id))).sqrt
  have hcont_t : Continuous (fun t' : T ↦ √(K t t - 2 * K t t' + K t' t')) :=
    (continuous_const.sub (continuous_const.mul (hK_cont.comp
      (continuous_const.prodMk continuous_id))) |>.add
      (hK_cont.comp (continuous_id.prodMk continuous_id))).sqrt
  have h0_s : K s s - 2 * K s s + K s s = 0 := by ring
  have h0_t : K t t - 2 * K t t + K t t = 0 := by ring
  have h_ev1 : ∀ᶠ p : T × T in 𝓝 (s, t),
      √(K p.1 p.1 - 2 * K p.1 p.2 + K p.2 p.2) < A₀ + 1 :=
    hcont_diff.continuousAt.tendsto.eventually (gt_mem_nhds (lt_add_one _))
  have h_ev2 : ∀ᶠ p : T × T in 𝓝 (s, t),
      √(K s s - 2 * K s p.1 + K p.1 p.1) < ε / (2 * M) := by
    have ht0 := (hcont_s.comp continuous_fst).continuousAt (x := ((s, t) : T × T)).tendsto
    change Tendsto (fun p : T × T ↦ √(K s s - 2 * K s p.1 + K p.1 p.1)) (𝓝 (s, t))
      (𝓝 (√(K s s - 2 * K s s + K s s))) at ht0
    rw [h0_s, Real.sqrt_zero] at ht0
    exact ht0.eventually (gt_mem_nhds (div_pos hε (by positivity)))
  have h_ev3 : ∀ᶠ p : T × T in 𝓝 (s, t),
      √(K t t - 2 * K t p.2 + K p.2 p.2) < ε / (2 * M) := by
    have ht0 := (hcont_t.comp continuous_snd).continuousAt (x := ((s, t) : T × T)).tendsto
    change Tendsto (fun p : T × T ↦ √(K t t - 2 * K t p.2 + K p.2 p.2)) (𝓝 (s, t))
      (𝓝 (√(K t t - 2 * K t t + K t t))) at ht0
    rw [h0_t, Real.sqrt_zero] at ht0
    exact ht0.eventually (gt_mem_nhds (div_pos hε (by positivity)))
  filter_upwards [h_ev1, h_ev2, h_ev3] with ⟨s', t'⟩ h1 h2 h3
  rw [Real.dist_eq, abs_sub_comm]
  have hsum1 : A₀ + √(K s' s' - 2 * K s' t' + K t' t') ≤ M := by linarith
  have hsum2 : √(K s s - 2 * K s s' + K s' s') + √(K t t - 2 * K t t' + K t' t') < ε / M := by
    have hsum_half : ε / (2 * M) + ε / (2 * M) = ε / M := by
      field_simp [hM.ne']
      ring
    change √(K s s - 2 * K s (s', t').1 + K (s', t').1 (s', t').1) < ε / (2 * M) at h2
    change √(K t t - 2 * K t (s', t').2 + K (s', t').2 (s', t').2) < ε / (2 * M) at h3
    dsimp only at h2 h3
    linarith
  have hprod : (A₀ + √(K s' s' - 2 * K s' t' + K t' t')) *
      (√(K s s - 2 * K s s' + K s' s') + √(K t t - 2 * K t t' + K t' t')) ≤
      M * (√(K s s - 2 * K s s' + K s' s') + √(K t t - 2 * K t t' + K t' t')) :=
    mul_le_mul_of_nonneg_right hsum1 (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hlt : M * (√(K s s - 2 * K s s' + K s' s') + √(K t t - 2 * K t t' + K t' t')) < ε := by
    calc
      M * (√(K s s - 2 * K s s' + K s' s') + √(K t t - 2 * K t t' + K t' t'))
        < M * (ε / M) := mul_lt_mul_of_pos_left hsum2 hM
      _ = ε := mul_div_cancel₀ _ hM.ne'
  linarith [hmod s t s' t']

private lemma continuous_gpLimitCov_diag {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (hK_cont : Continuous (Function.uncurry K)) (z : ℕ → T) :
    Continuous (fun s : T ↦ gpLimitCov K z s s) := by
  refine continuous_of_gpKrigingCov_diag_modulus hK_cont _ fun s t ↦ ?_
  have htend : Tendsto (fun n : ℕ ↦
      |gpKrigingCov K (fun k : Fin n ↦ z k) s s - gpKrigingCov K (fun k : Fin n ↦ z k) t t|)
      atTop (𝓝 |gpLimitCov K z s s - gpLimitCov K z t t|) :=
    ((tendsto_gpKrigingCov hK z s s).sub (tendsto_gpKrigingCov hK z t t)).abs
  exact le_of_tendsto htend (Eventually.of_forall fun _ ↦ abs_gpKrigingCov_diag_sub_le hK _ s t)

private lemma continuous_gpLimitDiffVar {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (hK_cont : Continuous (Function.uncurry K)) (z : ℕ → T) :
    Continuous (fun p : T × T ↦ gpLimitDiffVar K z p.1 p.2) := by
  refine continuous_of_gpKrigingDiffVar_modulus hK_cont _ fun s t s' t' ↦ ?_
  have htend : Tendsto (fun n : ℕ ↦
      |gpKrigingDiffVar K (fun k : Fin n ↦ z k) s t -
        gpKrigingDiffVar K (fun k : Fin n ↦ z k) s' t'|)
      atTop (𝓝 |gpLimitDiffVar K z s t - gpLimitDiffVar K z s' t'|) :=
    ((tendsto_gpKrigingDiffVar hK z s t).sub (tendsto_gpKrigingDiffVar hK z s' t')).abs
  exact le_of_tendsto htend
    (Eventually.of_forall fun _ ↦ abs_gpKrigingDiffVar_sub_le hK _ s t s' t')

/-- Continuity of the limiting conditional covariance `gpLimitCov K z` on `T × T` when `K` is
continuous. -/
theorem continuous_gpLimitCov {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (hK_cont : Continuous (Function.uncurry K)) (z : ℕ → T) :
    Continuous (fun p : T × T ↦ gpLimitCov K z p.1 p.2) := by
  have heq : (fun p : T × T ↦ gpLimitCov K z p.1 p.2) =
      fun p : T × T ↦ (gpLimitCov K z p.1 p.1 + gpLimitCov K z p.2 p.2 -
        gpLimitDiffVar K z p.1 p.2) / 2 :=
    funext fun p ↦ gpLimitCov_eq_polarization hK z p.1 p.2
  rw [heq]
  exact (((continuous_gpLimitCov_diag hK hK_cont z).comp continuous_fst).add
    ((continuous_gpLimitCov_diag hK hK_cont z).comp continuous_snd) |>.sub
    (continuous_gpLimitDiffVar hK hK_cont z)).div_const 2

/-- Continuity of the limiting conditional standard deviation `gpLimitStd K z` on `T` when `K` is
continuous. -/
theorem continuous_gpLimitStd {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (hK_cont : Continuous (Function.uncurry K)) (z : ℕ → T) :
    Continuous (gpLimitStd K z) :=
  (continuous_gpLimitCov_diag hK hK_cont z).sqrt

/-- **Deterministic uniform convergence of sequential kriging conditional covariance on compact
sets**: for any continuous covariance kernel `K`, any sequence `z : ℕ → T`, and any compact set
`C : Set T`, `(s, t) ↦ gpKrigingCov K (z_0, ..., z_{n-1}) s t` converges uniformly on `C ×ˢ C` to
`gpLimitCov K z s t`. -/
theorem tendstoUniformlyOn_gpKrigingCov_of_isCompact {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (hK_cont : Continuous (Function.uncurry K)) (z : ℕ → T) {C : Set T} (hC : IsCompact C) :
    TendstoUniformlyOn
      (fun n : ℕ ↦ fun p : T × T ↦ gpKrigingCov K (fun k : Fin n ↦ z k) p.1 p.2)
      (fun p : T × T ↦ gpLimitCov K z p.1 p.2) atTop (C ×ˢ C) := by
  have hdiag : TendstoUniformlyOn
      (fun n : ℕ ↦ fun s : T ↦ gpKrigingCov K (fun k : Fin n ↦ z k) s s)
      (fun s : T ↦ gpLimitCov K z s s) atTop C :=
    Antitone.tendstoUniformlyOn_of_forall_tendsto hC
      (fun _ ↦ (continuous_of_gpKrigingCov_diag_modulus hK_cont _
        (abs_gpKrigingCov_diag_sub_le hK _)).continuousOn)
      (fun s _ ↦ gpKrigingCov_antitone hK z s)
      (continuous_gpLimitCov_diag hK hK_cont z).continuousOn
      (fun s _ ↦ tendsto_gpKrigingCov hK z s s)
  have hfst : TendstoUniformlyOn
      (fun n : ℕ ↦ fun p : T × T ↦ gpKrigingCov K (fun k : Fin n ↦ z k) p.1 p.1)
      (fun p : T × T ↦ gpLimitCov K z p.1 p.1) atTop (C ×ˢ C) :=
    (hdiag.comp Prod.fst).mono (fun _ hp ↦ hp.1)
  have hsnd : TendstoUniformlyOn
      (fun n : ℕ ↦ fun p : T × T ↦ gpKrigingCov K (fun k : Fin n ↦ z k) p.2 p.2)
      (fun p : T × T ↦ gpLimitCov K z p.2 p.2) atTop (C ×ˢ C) :=
    (hdiag.comp Prod.snd).mono (fun _ hp ↦ hp.2)
  have hdiff : TendstoUniformlyOn
      (fun n : ℕ ↦ fun p : T × T ↦ gpKrigingDiffVar K (fun k : Fin n ↦ z k) p.1 p.2)
      (fun p : T × T ↦ gpLimitDiffVar K z p.1 p.2) atTop (C ×ˢ C) :=
    Antitone.tendstoUniformlyOn_of_forall_tendsto (hC.prod hC)
      (fun _ ↦ (continuous_of_gpKrigingDiffVar_modulus hK_cont _
        (abs_gpKrigingDiffVar_sub_le hK _)).continuousOn)
      (fun p _ ↦ gpKrigingDiffVar_antitone hK z p.1 p.2)
      (continuous_gpLimitDiffVar hK hK_cont z).continuousOn
      (fun p _ ↦ tendsto_gpKrigingDiffVar hK z p.1 p.2)
  rw [Metric.tendstoUniformlyOn_iff] at hfst hsnd hdiff ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hfst (ε / 2) (by positivity))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hsnd (ε / 2) (by positivity))
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.1 (hdiff ε hε)
  refine eventually_atTop.2 ⟨max N₁ (max N₂ N₃), fun n hn p hp ↦ ?_⟩
  have h1 := hN₁ n (le_trans (le_max_left _ _) hn) p hp
  have h2 := hN₂ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn) p hp
  have h3 := hN₃ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn) p hp
  rw [Real.dist_eq] at h1 h2 h3 ⊢
  rw [gpLimitCov_eq_polarization hK z p.1 p.2,
    gpKrigingCov_polarization hK (fun k : Fin n ↦ z k) p.1 p.2]
  change |(gpLimitCov K z p.1 p.1 + gpLimitCov K z p.2 p.2 - gpLimitDiffVar K z p.1 p.2) / 2 -
      (gpKrigingCov K (fun k : Fin n ↦ z k) p.1 p.1 + gpKrigingCov K (fun k : Fin n ↦ z k) p.2 p.2 -
        gpKrigingDiffVar K (fun k : Fin n ↦ z k) p.1 p.2) / 2| < ε
  have htri : |(gpLimitCov K z p.1 p.1 + gpLimitCov K z p.2 p.2 - gpLimitDiffVar K z p.1 p.2) / 2 -
      (gpKrigingCov K (fun k : Fin n ↦ z k) p.1 p.1 +
        gpKrigingCov K (fun k : Fin n ↦ z k) p.2 p.2 -
        gpKrigingDiffVar K (fun k : Fin n ↦ z k) p.1 p.2) / 2| ≤
      (|gpLimitCov K z p.1 p.1 - gpKrigingCov K (fun k : Fin n ↦ z k) p.1 p.1| +
        |gpLimitCov K z p.2 p.2 - gpKrigingCov K (fun k : Fin n ↦ z k) p.2 p.2| +
        |gpLimitDiffVar K z p.1 p.2 - gpKrigingDiffVar K (fun k : Fin n ↦ z k) p.1 p.2|) / 2 := by
    have hsub :
        (gpLimitCov K z p.1 p.1 + gpLimitCov K z p.2 p.2 - gpLimitDiffVar K z p.1 p.2) / 2 -
        (gpKrigingCov K (fun k : Fin n ↦ z k) p.1 p.1 +
          gpKrigingCov K (fun k : Fin n ↦ z k) p.2 p.2 -
          gpKrigingDiffVar K (fun k : Fin n ↦ z k) p.1 p.2) / 2 =
        ((gpLimitCov K z p.1 p.1 - gpKrigingCov K (fun k : Fin n ↦ z k) p.1 p.1) +
          (gpLimitCov K z p.2 p.2 - gpKrigingCov K (fun k : Fin n ↦ z k) p.2 p.2) -
          (gpLimitDiffVar K z p.1 p.2 - gpKrigingDiffVar K (fun k : Fin n ↦ z k) p.1 p.2)) / 2 := by
      ring
    rw [hsub, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    have h12 := abs_add_le
      (gpLimitCov K z p.1 p.1 - gpKrigingCov K (fun k : Fin n ↦ z k) p.1 p.1)
      (gpLimitCov K z p.2 p.2 - gpKrigingCov K (fun k : Fin n ↦ z k) p.2 p.2)
    have h123 := abs_sub_le
      ((gpLimitCov K z p.1 p.1 - gpKrigingCov K (fun k : Fin n ↦ z k) p.1 p.1) +
        (gpLimitCov K z p.2 p.2 - gpKrigingCov K (fun k : Fin n ↦ z k) p.2 p.2))
      0
      (gpLimitDiffVar K z p.1 p.2 - gpKrigingDiffVar K (fun k : Fin n ↦ z k) p.1 p.2)
    simp only [sub_zero, zero_sub, abs_neg] at h123
    linarith
  linarith

/-- **Deterministic uniform convergence of sequential kriging conditional standard deviation on
compact sets**: for any continuous covariance kernel `K`, any sequence `z : ℕ → T`, and any
compact set `C : Set T`, `s ↦ gpKrigingStd K (z_0, ..., z_{n-1}) s` converges uniformly on `C` to
`gpLimitStd K z s`. -/
theorem tendstoUniformlyOn_gpKrigingStd_of_isCompact {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (hK_cont : Continuous (Function.uncurry K)) (z : ℕ → T) {C : Set T} (hC : IsCompact C) :
    TendstoUniformlyOn
      (fun n : ℕ ↦ fun s : T ↦ gpKrigingStd K (fun k : Fin n ↦ z k) s)
      (gpLimitStd K z) atTop C :=
  Antitone.tendstoUniformlyOn_of_forall_tendsto hC
    (fun _ ↦ (continuous_of_gpKrigingCov_diag_modulus hK_cont _
      (abs_gpKrigingCov_diag_sub_le hK _)).sqrt.continuousOn)
    (fun s _ ↦ gpKrigingStd_antitone hK z s)
    (continuous_gpLimitStd hK hK_cont z).continuousOn
    (fun s _ ↦ tendsto_gpKrigingStd hK z s)

end TopologicalUniform

end DeterministicUniformConvergence

end ProbabilityTheory
